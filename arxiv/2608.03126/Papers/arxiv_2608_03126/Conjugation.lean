module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "A note on relativistic
   kinetic Schauder estimates", arXiv:2608.03126 (2026-08-04),
   https://arxiv.org/abs/2608.03126. Original paper copyright (c) 2026 Weinan Wang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2608_03126.CylindersAndHolder

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Exact Conjugation from the Relativistic Kinetic Equation to the Kolmogorov Equation

This module formalizes Section 2 of Weinan Wang's *A note on relativistic kinetic Schauder
estimates*:

1. **Differential operators and PDE predicates on $\mathbb{R} \times \mathbb{R}^3 \times
   \mathbb{R}^3$**: time derivative `timeDeriv`, spatial gradient `spaceGrad`, momentum gradient
   `momGrad`, momentum Hessian `momHessian` (with symmetry for $C^2$ functions and constant-shift
   invariance), the pointwise and cylindrical relativistic PDE predicates `IsRelativisticSolutionAt`
   and `IsRelativisticSolutionOn`, the pointwise Kolmogorov PDE predicate `IsKolmogorovSolutionAt`,
   and the uniform ellipticity predicate `IsUniformlyEllipticCoeffs` instantiated on `(coeffA,
   coeffB)`.
2. **HSTT Lemma 6.3 intermediate formulas**: the contraction factor $q(v) = 1 - \|v\|^2$
   (`hsttQ`), matrix $R(v) = \mathrm{Id} - v \otimes v$ (`hsttR`), and transformed coefficients
   $\widetilde{A}(v)$ (`hsttTildeA`) and $\widetilde{B}(v)$ (`hsttTildeB`), proving
   $\widetilde{A}(v) = \mathrm{Id}$ and $\widetilde{B}(v) = 0$ on $B_1$.
3. **Direct chain-rule identities (`rem:direct`)**: the Jacobian matrix $D\Phi(p) =
   \langle p \rangle^{-1} (\mathrm{Id} - \Phi(p) \otimes \Phi(p))$ (`relVelJacobian`), the
   identities $D\Phi \, A \, (D\Phi)^{\mathsf{T}} = \mathrm{Id}$ (`jacobian_coeffA_mul_transpose`)
   and $(D\Phi \, B)_k + \mathrm{tr}(A \, D_p^2 \Phi_k) = 0$
   (`jacobian_coeffB_add_trace_coeffA_hessian`).
4. **Exact conjugation (`lem:conjugation`)**: $C^2$-equivalence under $\Phi$
   (`contDiffAt_comp_relativisticVelocity_iff`), pointwise PDE equivalence
   (`relativistic_eq_iff_kolmogorov`), and global-to-cylinder implication
   (`isRelativisticSolutionOn_of_kolmogorov`).

## Main declarations

* `Papers.arxiv_2608_03126.E3`, `Papers.arxiv_2608_03126.timeDeriv`,
  `Papers.arxiv_2608_03126.spaceGrad`, `Papers.arxiv_2608_03126.momGrad`,
  `Papers.arxiv_2608_03126.momHessian`
* `Papers.arxiv_2608_03126.IsRelativisticSolutionAt`,
  `Papers.arxiv_2608_03126.IsRelativisticSolutionOn`,
  `Papers.arxiv_2608_03126.IsKolmogorovSolutionAt`,
  `Papers.arxiv_2608_03126.IsUniformlyEllipticCoeffs`,
  `Papers.arxiv_2608_03126.isUniformlyEllipticCoeffs_coeffAB`
* `Papers.arxiv_2608_03126.hsttQ`, `Papers.arxiv_2608_03126.hsttR`,
  `Papers.arxiv_2608_03126.hsttTildeA`, `Papers.arxiv_2608_03126.hsttTildeB`,
  `Papers.arxiv_2608_03126.hsttTildeA_eq_one`,
  `Papers.arxiv_2608_03126.hsttTildeB_eq_zero`
* `Papers.arxiv_2608_03126.relVelJacobian`,
  `Papers.arxiv_2608_03126.jacobian_coeffA_mul_transpose`,
  `Papers.arxiv_2608_03126.relVelCoordHessian`,
  `Papers.arxiv_2608_03126.jacobian_coeffB_add_trace_coeffA_hessian`
* `Papers.arxiv_2608_03126.contDiffAt_comp_relativisticVelocity_iff`,
  `Papers.arxiv_2608_03126.relativistic_eq_iff_kolmogorov`,
  `Papers.arxiv_2608_03126.isRelativisticSolutionOn_of_kolmogorov`

## Source correspondence

Corresponds to `0803.tex` (`arXiv:2608.03126`):

* `\label{lem:conjugation}` (lines 103–113): `contDiffAt_comp_relativisticVelocity_iff`,
  `relativistic_eq_iff_kolmogorov`, `isRelativisticSolutionOn_of_kolmogorov`.
* HSTT Lemma 6.3 formulas (lines 116–170): `hsttQ`, `hsttR`, `hsttTildeA`, `hsttTildeB`,
  `hsttQ_relativisticVelocity`, `hsttR_mul_one_add_outerProd`, `coeffA_relMomentum_eq`,
  `hsttTildeA_eq_one`, `coeffA_relMomentum_toEuclideanLin`, `inner_coeffA_relMomentum_self`,
  `trace_coeffA_relMomentum`, `coeffB_relMomentum_eq`, `hsttTildeB_eq_zero`.
* `\label{rem:direct}` (lines 173–182): `relVelJacobian`, `relVelJacobian_mulVec`,
  `relVelJacobian_isSymm`, `jacobian_coeffA_mul_transpose`, `relVelCoordHessian`,
  `jacobian_coeffB_add_trace_coeffA_hessian`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_03126

open scoped ENNReal InnerProductSpace Laplacian Matrix Matrix.Norms.Frobenius MatrixOrder

/-! ### Section 1: Phase-Space Differential Operators and PDE Predicates -/

section DifferentialOperators

/-- Three-dimensional Euclidean space $\mathbb{R}^3$. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Time partial derivative $\partial_t f(t, x, p)$. -/
def timeDeriv (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) : ℝ :=
  deriv (fun τ ↦ f (τ, x, p)) t

/-- Spatial gradient $\nabla_x f(t, x, p)$. -/
def spaceGrad (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) : E3 :=
  gradient (fun y ↦ f (t, y, p)) x

/-- Momentum gradient $\nabla_p f(t, x, p)$. -/
def momGrad (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) : E3 :=
  gradient (fun q ↦ f (t, x, q)) p

/-- Momentum Hessian matrix $(D_p^2 f(t, x, p))_{ij} = \partial_{p_i}\partial_{p_j} f(t, x, p)$. -/
def momHessian (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ f (t, x, q')) q (EuclideanSpace.single j 1)) p
      (EuclideanSpace.single i 1)

/-- Definitional equality for `timeDeriv`. -/
theorem timeDeriv_def (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    timeDeriv f t x p = deriv (fun τ ↦ f (τ, x, p)) t := rfl

/-- Definitional equality for `spaceGrad`. -/
theorem spaceGrad_def (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    spaceGrad f t x p = gradient (fun y ↦ f (t, y, p)) x := rfl

/-- Definitional equality for `momGrad`. -/
theorem momGrad_def (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    momGrad f t x p = gradient (fun q ↦ f (t, x, q)) p := rfl

/-- Definitional equality for `momHessian`. -/
theorem momHessian_def (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    momHessian f t x p = Matrix.of (fun i j ↦
      fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ f (t, x, q')) q (EuclideanSpace.single j 1)) p
        (EuclideanSpace.single i 1)) := rfl

/-- Entry formula for the momentum Hessian matrix `momHessian`. -/
@[simp, grind =]
theorem momHessian_apply (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) (i j : Fin 3) :
    momHessian f t x p i j =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ f (t, x, q')) q (EuclideanSpace.single j 1)) p
        (EuclideanSpace.single i 1) := rfl

/-- Symmetry of `momHessian` when $f(t, x, \cdot)$ is $C^2$ at $p$. -/
theorem momHessian_isSymm {f : ℝ × E3 × E3 → ℝ} {t : ℝ} {x p : E3}
    (hf : ContDiffAt ℝ 2 (fun q ↦ f (t, x, q)) p) :
    (momHessian f t x p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, momHessian_apply, momHessian_apply]
  exact TauCeti.fderiv_fderiv_apply_comm hf (by simp)
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Constant-shift invariance of `timeDeriv`. -/
@[simp]
theorem timeDeriv_const_add (c : ℝ) (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    timeDeriv (fun z ↦ c + f z) t x p = timeDeriv f t x p := by
  simp [timeDeriv_def, deriv_const_add]

private lemma fderiv_const_add_uncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : E → ℝ) (x : E) :
    fderiv ℝ (fun y ↦ c + g y) x = fderiv ℝ g x := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact (hg.hasFDerivAt.const_add c).fderiv
  · have hng : ¬ DifferentiableAt ℝ (fun y ↦ c + g y) x := fun h ↦
      hg (by simpa using h.const_sub c)
    rw [fderiv_zero_of_not_differentiableAt hg, fderiv_zero_of_not_differentiableAt hng]

private lemma gradient_const_add_uncond {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) (g : E → ℝ) (x : E) :
    gradient (fun y ↦ c + g y) x = gradient g x := by
  rw [gradient, gradient, fderiv_const_add_uncond]

/-- Constant-shift invariance of `spaceGrad`. -/
@[simp]
theorem spaceGrad_const_add (c : ℝ) (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    spaceGrad (fun z ↦ c + f z) t x p = spaceGrad f t x p :=
  gradient_const_add_uncond c (fun y ↦ f (t, y, p)) x

/-- Constant-shift invariance of `momGrad`. -/
@[simp]
theorem momGrad_const_add (c : ℝ) (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    momGrad (fun z ↦ c + f z) t x p = momGrad f t x p :=
  gradient_const_add_uncond c (fun q ↦ f (t, x, q)) p

/-- Constant-shift invariance of `momHessian`. -/
@[simp]
theorem momHessian_const_add (c : ℝ) (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    momHessian (fun z ↦ c + f z) t x p = momHessian f t x p := by
  ext i j
  simp only [momHessian_apply]
  have heq : (fun q ↦ fderiv ℝ (fun q' ↦ c + f (t, x, q')) q (EuclideanSpace.single j 1)) =
      fun q ↦ fderiv ℝ (fun q' ↦ f (t, x, q')) q (EuclideanSpace.single j 1) := by
    funext q
    rw [fderiv_const_add_uncond]
  rw [heq]

/-- Pointwise relativistic kinetic equation at $(t, x, p)$:
$\partial_t f + \Phi(p) \cdot \nabla_x f = \mathrm{tr}(A(p) D_p^2 f) + B(p) \cdot \nabla_p f +
s(t, x, p)$. -/
def IsRelativisticSolutionAt (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (B : E3 → E3)
    (s : ℝ × E3 × E3 → ℝ) (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) : Prop :=
  timeDeriv f t x p + ⟪MeasureTheory.relativisticVelocity p, spaceGrad f t x p⟫_ℝ =
    (A p * momHessian f t x p).trace + ⟪B p, momGrad f t x p⟫_ℝ + s (t, x, p)

/-- Definitional equality for `IsRelativisticSolutionAt`. -/
theorem isRelativisticSolutionAt_def (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (B : E3 → E3)
    (s : ℝ × E3 × E3 → ℝ) (f : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    IsRelativisticSolutionAt A B s f t x p ↔
      timeDeriv f t x p + ⟪MeasureTheory.relativisticVelocity p, spaceGrad f t x p⟫_ℝ =
        (A p * momHessian f t x p).trace + ⟪B p, momGrad f t x p⟫_ℝ + s (t, x, p) := Iff.rfl

/-- Classical solution of the relativistic kinetic equation on the cylinder $\mathcal{Q}_r$. -/
def IsRelativisticSolutionOn (r : ℝ) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (B : E3 → E3)
    (s : ℝ × E3 × E3 → ℝ) (f : ℝ × E3 × E3 → ℝ) : Prop :=
  0 < r ∧ ContDiffOn ℝ ⊤ f (kineticCylinder r) ∧ ContDiffOn ℝ ⊤ s (kineticCylinder r) ∧
    ∀ t x p, (t, x, p) ∈ kineticCylinder r →
      derivWithin (fun τ ↦ f (τ, x, p)) (Set.Ioc (-(r ^ 2)) 0) t +
        ⟪MeasureTheory.relativisticVelocity p, spaceGrad f t x p⟫_ℝ =
        (A p * momHessian f t x p).trace + ⟪B p, momGrad f t x p⟫_ℝ + s (t, x, p)

/-- Definitional equality for `IsRelativisticSolutionOn`. -/
theorem isRelativisticSolutionOn_def (r : ℝ) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (B : E3 → E3)
    (s : ℝ × E3 × E3 → ℝ) (f : ℝ × E3 × E3 → ℝ) :
    IsRelativisticSolutionOn r A B s f ↔
      0 < r ∧ ContDiffOn ℝ ⊤ f (kineticCylinder r) ∧ ContDiffOn ℝ ⊤ s (kineticCylinder r) ∧
        ∀ t x p, (t, x, p) ∈ kineticCylinder r →
          derivWithin (fun τ ↦ f (τ, x, p)) (Set.Ioc (-(r ^ 2)) 0) t +
            ⟪MeasureTheory.relativisticVelocity p, spaceGrad f t x p⟫_ℝ =
            (A p * momHessian f t x p).trace + ⟪B p, momGrad f t x p⟫_ℝ + s (t, x, p) :=
  Iff.rfl

/-- A globally smooth pointwise solution restricts to a classical cylinder solution on
$\mathcal{Q}_r$. -/
theorem isRelativisticSolutionOn_of_isRelativisticSolutionAt {r : ℝ} (hr : 0 < r)
    {A : E3 → Matrix (Fin 3) (Fin 3) ℝ} {B : E3 → E3} {s f : ℝ × E3 × E3 → ℝ}
    (hf : ContDiff ℝ ⊤ f) (hs : ContDiff ℝ ⊤ s)
    (hsol : ∀ t x p, (t, x, p) ∈ kineticCylinder r → IsRelativisticSolutionAt A B s f t x p) :
    IsRelativisticSolutionOn r A B s f := by
  refine ⟨hr, hf.contDiffOn, hs.contDiffOn, fun t x p hz ↦ ?_⟩
  have hmem := (mem_kineticCylinder_iff r (t, x, p)).mp hz
  have ht_mem : t ∈ Set.Ioc (-(r ^ 2)) 0 := hmem.1
  have hu : UniqueDiffWithinAt ℝ (Set.Ioc (-(r ^ 2)) 0) t :=
    uniqueDiffOn_Ioc (-(r ^ 2)) 0 t ht_mem
  have hd : DifferentiableAt ℝ (fun τ ↦ f (τ, x, p)) t := by
    have hcomp : ContDiff ℝ ⊤ (fun τ : ℝ ↦ (f (τ, x, p))) :=
      hf.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))
    exact hcomp.differentiable (by simp) t
  rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin hu]
  exact hsol t x p hz

/-- Pointwise Kolmogorov equation at $(t, x, v)$:
$\partial_t u + v \cdot \nabla_x u = \Delta_v u + s(t, x, v)$. -/
def IsKolmogorovSolutionAt (s : ℝ × E3 × E3 → ℝ) (u : ℝ × E3 × E3 → ℝ)
    (t : ℝ) (x v : E3) : Prop :=
  timeDeriv u t x v + ⟪v, spaceGrad u t x v⟫_ℝ = Δ (fun w ↦ u (t, x, w)) v + s (t, x, v)

/-- Definitional equality for `IsKolmogorovSolutionAt`. -/
theorem isKolmogorovSolutionAt_def (s : ℝ × E3 × E3 → ℝ) (u : ℝ × E3 × E3 → ℝ)
    (t : ℝ) (x v : E3) :
    IsKolmogorovSolutionAt s u t x v ↔
      timeDeriv u t x v + ⟪v, spaceGrad u t x v⟫_ℝ = Δ (fun w ↦ u (t, x, w)) v + s (t, x, v) :=
  Iff.rfl

/-- Uniform ellipticity and smoothness of coefficients $(A, B)$ on a momentum domain $U$. -/
def IsUniformlyEllipticCoeffs (lam Lam : ℝ) (U : Set E3) (A : E3 → Matrix (Fin 3) (Fin 3) ℝ)
    (B : E3 → E3) : Prop :=
  0 < lam ∧ lam ≤ Lam ∧ ContDiffOn ℝ ⊤ A U ∧ ContDiffOn ℝ ⊤ B U ∧
    ∀ p ∈ U, (A p).IsSymm ∧ lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ A p ∧
      A p ≤ Lam • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Definitional equality for `IsUniformlyEllipticCoeffs`. -/
theorem isUniformlyEllipticCoeffs_def (lam Lam : ℝ) (U : Set E3)
    (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (B : E3 → E3) :
    IsUniformlyEllipticCoeffs lam Lam U A B ↔
      0 < lam ∧ lam ≤ Lam ∧ ContDiffOn ℝ ⊤ A U ∧ ContDiffOn ℝ ⊤ B U ∧
        ∀ p ∈ U, (A p).IsSymm ∧ lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ A p ∧
          A p ≤ Lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Iff.rfl

/-- Witness that the conjugation coefficients `(coeffA, coeffB)` are smooth and uniformly elliptic
with constants $(1, 8)$ on the unit momentum ball $B_1$. -/
theorem isUniformlyEllipticCoeffs_coeffAB :
    IsUniformlyEllipticCoeffs 1 8 (Metric.ball 0 1) coeffA coeffB := by
  refine ⟨zero_lt_one, by norm_num, contDiff_coeffA.contDiffOn, contDiff_coeffB.contDiffOn,
    fun p hp ↦ ?_⟩
  have hb := coeffA_loewner_bounds_unit_ball hp
  exact ⟨coeffA_isSymm p, by simpa only [one_smul] using hb.1, hb.2⟩

end DifferentialOperators

/-! ### Section 2: HSTT Lemma 6.3 Intermediate Formulas -/

section HSTTFormulas

/-- Scalar contraction factor $q(v) = 1 - \|v\|^2$. -/
def hsttQ (v : E3) : ℝ := 1 - ‖v‖ ^ 2

/-- Definitional equality for `hsttQ`. -/
theorem hsttQ_def (v : E3) : hsttQ v = 1 - ‖v‖ ^ 2 := rfl

/-- Rank-one projection perturbation $R(v) = \mathrm{Id} - v \otimes v$. -/
def hsttR (v : E3) : Matrix (Fin 3) (Fin 3) ℝ := 1 - outerProd v v

/-- Definitional equality for `hsttR`. -/
theorem hsttR_def (v : E3) : hsttR v = 1 - outerProd v v := rfl

/-- Symmetry of $R(v) = \mathrm{Id} - v \otimes v$. -/
theorem hsttR_isSymm (v : E3) : (hsttR v).IsSymm := by
  rw [hsttR_def, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, outerProd_transpose]

/-- HSTT transformed diffusion matrix $\widetilde{A}(v) = q(v) R(v) A(\Psi(v)) R(v)$. -/
def hsttTildeA (v : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  hsttQ v • (hsttR v * coeffA (relMomentum v) * hsttR v)

/-- Definitional equality for `hsttTildeA`. -/
theorem hsttTildeA_def (v : E3) :
    hsttTildeA v = hsttQ v • (hsttR v * coeffA (relMomentum v) * hsttR v) := rfl

/-- HSTT transformed drift vector $\widetilde{B}(v)$. -/
def hsttTildeB (v : E3) : E3 :=
  Real.sqrt (hsttQ v) • (hsttR v).toEuclideanLin (coeffB (relMomentum v)) +
    hsttQ v •
      ((3 * ⟪v, (coeffA (relMomentum v)).toEuclideanLin v⟫_ℝ - (coeffA (relMomentum v)).trace) • v -
        (2 : ℝ) • (coeffA (relMomentum v)).toEuclideanLin v)

/-- Definitional equality for `hsttTildeB`. -/
theorem hsttTildeB_def (v : E3) :
    hsttTildeB v =
      Real.sqrt (hsttQ v) • (hsttR v).toEuclideanLin (coeffB (relMomentum v)) +
        hsttQ v •
          ((3 * ⟪v, (coeffA (relMomentum v)).toEuclideanLin v⟫_ℝ -
            (coeffA (relMomentum v)).trace) • v -
            (2 : ℝ) • (coeffA (relMomentum v)).toEuclideanLin v) := rfl

private lemma hsttQ_pos {v : E3} (hv : ‖v‖ < 1) : 0 < hsttQ v := by
  rw [hsttQ_def]; nlinarith [norm_nonneg v]

private lemma one_add_norm_relMomentum_sq {v : E3} (hv : ‖v‖ < 1) :
    1 + ‖relMomentum v‖ ^ 2 = (hsttQ v)⁻¹ := by
  have hq : 0 < hsttQ v := hsttQ_pos hv
  have hsq : Real.sqrt (hsttQ v) ^ 2 = hsttQ v := Real.sq_sqrt hq.le
  rw [relMomentum_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, ← hsttQ_def, hsq, show ‖v‖ ^ 2 = 1 - hsttQ v by rw [hsttQ_def]; ring]
  field_simp [hq.ne']; ring

private lemma outerProd_smul_smul (a b : ℝ) (u v : E3) :
    outerProd (a • u) (b • v) = (a * b) • outerProd u v := by
  ext i j; simp only [outerProd_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma outerProd_mul_outerProd (u₁ v₁ u₂ v₂ : E3) :
    outerProd u₁ v₁ * outerProd u₂ v₂ = ⟪v₁, u₂⟫_ℝ • outerProd u₁ v₂ := by
  ext i j
  simp only [Matrix.mul_apply, outerProd_apply, Matrix.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

private lemma outerProd_toEuclideanLin_apply (u v w : E3) :
    (outerProd u v).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, outerProd_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma trace_outerProd (u v : E3) : (outerProd u v).trace = ⟪u, v⟫_ℝ := by
  simp only [Matrix.trace, Matrix.diag, outerProd_apply, PiLp.inner_apply, RCLike.inner_apply,
    starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma toEuclideanLin_one_apply (w : E3) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin w = w := by rw [Matrix.toLpLin_one]; rfl

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ) (w : E3) :
    (A * B).toEuclideanLin w = A.toEuclideanLin (B.toEuclideanLin w) := by
  rw [Matrix.toLpLin_mul_same]; rfl

/-- Identity $q(\Phi(p)) = (1 + \|p\|^2)^{-1} = \langle p \rangle^{-2}$. -/
theorem hsttQ_relativisticVelocity (p : E3) :
    hsttQ (MeasureTheory.relativisticVelocity p) = (1 + ‖p‖ ^ 2)⁻¹ :=
  MeasureTheory.one_sub_norm_relativisticVelocity_sq p

/-- Right-inverse matrix identity $R(\Phi(p)) (\mathrm{Id} + p \otimes p) = \mathrm{Id}$. -/
theorem hsttR_mul_one_add_outerProd (p : E3) :
    hsttR (MeasureTheory.relativisticVelocity p) * (1 + outerProd p p) = 1 := by
  have hγ2 : MeasureTheory.lorentzFactor p ^ 2 = 1 + ‖p‖ ^ 2 :=
    MeasureTheory.sq_lorentzFactor p
  have hv : MeasureTheory.relativisticVelocity p = (MeasureTheory.lorentzFactor p)⁻¹ • p :=
    MeasureTheory.relativisticVelocity_def p
  have hov :
      outerProd (MeasureTheory.relativisticVelocity p) (MeasureTheory.relativisticVelocity p) =
        (1 + ‖p‖ ^ 2)⁻¹ • outerProd p p := by
    rw [hv, outerProd_smul_smul, ← mul_inv, ← sq, hγ2]
  have hp2 : outerProd p p * outerProd p p = ‖p‖ ^ 2 • outerProd p p := by
    rw [outerProd_mul_outerProd, real_inner_self_eq_norm_sq]
  rw [hsttR_def, hov, sub_mul, one_mul, mul_add, mul_one, Matrix.smul_mul, hp2, smul_smul]
  have hpos : 1 + ‖p‖ ^ 2 ≠ 0 := by positivity
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hcoef : (1 : ℝ) - ((1 + ‖p‖ ^ 2)⁻¹ + (1 + ‖p‖ ^ 2)⁻¹ * ‖p‖ ^ 2) = 0 := by
    field_simp [hpos]; ring
  calc (if i = j then (1 : ℝ) else 0) + outerProd p p i j -
        ((1 + ‖p‖ ^ 2)⁻¹ * outerProd p p i j + (1 + ‖p‖ ^ 2)⁻¹ * ‖p‖ ^ 2 * outerProd p p i j)
      = (if i = j then (1 : ℝ) else 0) +
          (1 - ((1 + ‖p‖ ^ 2)⁻¹ + (1 + ‖p‖ ^ 2)⁻¹ * ‖p‖ ^ 2)) * outerProd p p i j := by ring
    _ = if i = j then (1 : ℝ) else 0 := by rw [hcoef, zero_mul, add_zero]

/-- Left-inverse matrix identity $(\mathrm{Id} + p \otimes p) R(\Phi(p)) = \mathrm{Id}$. -/
theorem one_add_outerProd_mul_hsttR (p : E3) :
    (1 + outerProd p p) * hsttR (MeasureTheory.relativisticVelocity p) = 1 := by
  have hT := congrArg Matrix.transpose (hsttR_mul_one_add_outerProd p)
  rw [Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_one, outerProd_transpose,
    (hsttR_isSymm _).eq] at hT
  exact hT

private lemma hsttR_mul_one_add_outerProd_relMomentum {v : E3} (hv : ‖v‖ < 1) :
    hsttR v * (1 + outerProd (relMomentum v) (relMomentum v)) = 1 := by
  simpa [relativisticVelocity_relMomentum hv] using hsttR_mul_one_add_outerProd (relMomentum v)

private lemma one_add_outerProd_relMomentum_mul_hsttR {v : E3} (hv : ‖v‖ < 1) :
    (1 + outerProd (relMomentum v) (relMomentum v)) * hsttR v = 1 := by
  simpa [relativisticVelocity_relMomentum hv] using one_add_outerProd_mul_hsttR (relMomentum v)

/-- Representation $A(\Psi(v)) = q(v)^{-1} R(v)^{-2}$ for $\|v\| < 1$. -/
theorem coeffA_relMomentum_eq {v : E3} (hv : ‖v‖ < 1) :
    coeffA (relMomentum v) = (hsttQ v)⁻¹ • ((hsttR v)⁻¹ ^ 2) := by
  have hmul : hsttR v * (1 + outerProd (relMomentum v) (relMomentum v)) = 1 :=
    hsttR_mul_one_add_outerProd_relMomentum hv
  have hinv : (hsttR v)⁻¹ = 1 + outerProd (relMomentum v) (relMomentum v) :=
    Matrix.inv_eq_right_inv hmul
  rw [coeffA_def, one_add_norm_relMomentum_sq hv, hinv]

/-- Transformed diffusion matrix $\widetilde{A}(v) = \mathrm{Id}$ for $\|v\| < 1$. -/
theorem hsttTildeA_eq_one {v : E3} (hv : ‖v‖ < 1) : hsttTildeA v = 1 := by
  have hq : hsttQ v ≠ 0 := (hsttQ_pos hv).ne'
  have hL := hsttR_mul_one_add_outerProd_relMomentum hv
  have hR := one_add_outerProd_relMomentum_mul_hsttR hv
  rw [hsttTildeA_def, coeffA_def, one_add_norm_relMomentum_sq hv, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hq, one_smul, sq]
  calc hsttR v * ((1 + outerProd (relMomentum v) (relMomentum v)) *
          (1 + outerProd (relMomentum v) (relMomentum v))) * hsttR v
      = (hsttR v * (1 + outerProd (relMomentum v) (relMomentum v))) *
          ((1 + outerProd (relMomentum v) (relMomentum v)) * hsttR v) := by
          simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by rw [hL, hR]
    _ = 1 := one_mul 1

/-- Radial action of $A(\Psi(v))$ on $v$: $A(\Psi(v)) v = q(v)^{-3} v$ for $\|v\| < 1$. -/
theorem coeffA_relMomentum_toEuclideanLin {v : E3} (hv : ‖v‖ < 1) :
    (coeffA (relMomentum v)).toEuclideanLin v = (hsttQ v) ^ (-3 : ℤ) • v := by
  have hq : 0 < hsttQ v := hsttQ_pos hv
  have hq_sqrt : Real.sqrt (hsttQ v) ^ 2 = hsttQ v := Real.sq_sqrt hq.le
  have hnorm_v : ‖v‖ ^ 2 = 1 - hsttQ v := by rw [hsttQ_def]; ring
  have hop : (1 + outerProd (relMomentum v) (relMomentum v)).toEuclideanLin v =
      (hsttQ v)⁻¹ • v := by
    rw [map_add, LinearMap.add_apply, toEuclideanLin_one_apply, outerProd_toEuclideanLin_apply,
      relMomentum_def, real_inner_smul_left, real_inner_self_eq_norm_sq, smul_smul,
      ← hsttQ_def, hnorm_v]
    nth_rw 1 [← one_smul ℝ v]
    rw [← add_smul]
    congr 1
    calc 1 + (Real.sqrt (hsttQ v))⁻¹ * (1 - hsttQ v) * (Real.sqrt (hsttQ v))⁻¹
        = 1 + (1 - hsttQ v) / Real.sqrt (hsttQ v) ^ 2 := by ring
      _ = (hsttQ v)⁻¹ := by rw [hq_sqrt]; field_simp [hq.ne']; ring
  rw [coeffA_def, one_add_norm_relMomentum_sq hv, map_smul, LinearMap.smul_apply, sq,
    toEuclideanLin_mul_apply, hop, map_smul, hop, smul_smul, smul_smul]
  congr 1
  rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
  ring

/-- Quadratic form of $A(\Psi(v))$ at $v$: $\langle v, A(\Psi(v)) v \rangle =
(1 - q(v)) q(v)^{-3}$ for $\|v\| < 1$. -/
theorem inner_coeffA_relMomentum_self {v : E3} (hv : ‖v‖ < 1) :
    ⟪v, (coeffA (relMomentum v)).toEuclideanLin v⟫_ℝ = (1 - hsttQ v) * (hsttQ v) ^ (-3 : ℤ) := by
  rw [coeffA_relMomentum_toEuclideanLin hv, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hsttQ_def]
  ring

/-- Trace identity $\mathrm{tr}(A(\Psi(v))) = 2 q(v)^{-1} + q(v)^{-3}$ for $\|v\| < 1$. -/
theorem trace_coeffA_relMomentum {v : E3} (hv : ‖v‖ < 1) :
    (coeffA (relMomentum v)).trace = 2 * (hsttQ v)⁻¹ + (hsttQ v) ^ (-3 : ℤ) := by
  set p := relMomentum v
  have hs : 1 + ‖p‖ ^ 2 = (hsttQ v)⁻¹ := one_add_norm_relMomentum_sq hv
  have hp2 : outerProd p p * outerProd p p = ‖p‖ ^ 2 • outerProd p p := by
    rw [outerProd_mul_outerProd, real_inner_self_eq_norm_sq]
  have hsq : (1 + outerProd p p) ^ 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • outerProd p p + ‖p‖ ^ 2 • outerProd p p := by
    rw [sq, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hp2, two_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [coeffA_def, hsq, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, Matrix.trace_smul, trace_outerProd, real_inner_self_eq_norm_sq,
    Fintype.card_fin]
  have hnorm : ‖p‖ ^ 2 = (hsttQ v)⁻¹ - 1 := by linarith [hs]
  rw [hs, hnorm, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
  ring

private lemma sqrt_pow_five {q : ℝ} (hq : 0 ≤ q) : Real.sqrt q ^ 5 = q ^ 2 * Real.sqrt q := by
  calc Real.sqrt q ^ 5 = (Real.sqrt q ^ 2) ^ 2 * Real.sqrt q := by ring
    _ = q ^ 2 * Real.sqrt q := by rw [Real.sq_sqrt hq]

/-- Radial expression for $B(\Psi(v)) = \frac{2q(v) + 3}{q(v)^{5/2}} v$ for $\|v\| < 1$. -/
theorem coeffB_relMomentum_eq {v : E3} (hv : ‖v‖ < 1) :
    coeffB (relMomentum v) = ((2 * hsttQ v + 3) / (Real.sqrt (hsttQ v)) ^ 5) • v := by
  have hq : 0 < hsttQ v := hsttQ_pos hv
  have hsr : 0 < Real.sqrt (hsttQ v) := Real.sqrt_pos.mpr hq
  rw [coeffB_def, one_add_norm_relMomentum_sq hv, relMomentum_def, ← hsttQ_def, smul_smul,
    sqrt_pow_five hq.le]
  congr 1; field_simp [hq.ne', hsr.ne']; ring

/-- Vanishing of the HSTT transformed drift vector $\widetilde{B}(v) = 0$ for $\|v\| < 1$. -/
theorem hsttTildeB_eq_zero {v : E3} (hv : ‖v‖ < 1) : hsttTildeB v = 0 := by
  have hq : 0 < hsttQ v := hsttQ_pos hv
  have hsr : 0 < Real.sqrt (hsttQ v) := Real.sqrt_pos.mpr hq
  have hRv : (hsttR v).toEuclideanLin v = hsttQ v • v := by
    rw [hsttR_def, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
      outerProd_toEuclideanLin_apply, real_inner_self_eq_norm_sq, hsttQ_def]
    nth_rw 1 [← one_smul ℝ v]; rw [← sub_smul]
  rw [hsttTildeB_def, coeffB_relMomentum_eq hv, map_smul, hRv, smul_smul, smul_smul,
    inner_coeffA_relMomentum_self hv, trace_coeffA_relMomentum hv,
    coeffA_relMomentum_toEuclideanLin hv, smul_smul, ← sub_smul, smul_smul, ← add_smul,
    sqrt_pow_five hq.le, show (hsttQ v) ^ (-3 : ℤ) = (hsttQ v ^ 3)⁻¹ by
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]]
  calc (Real.sqrt (hsttQ v) * ((2 * hsttQ v + 3) / (hsttQ v ^ 2 * Real.sqrt (hsttQ v))) *
          hsttQ v +
        hsttQ v * (3 * ((1 - hsttQ v) * (hsttQ v ^ 3)⁻¹) - (2 * (hsttQ v)⁻¹ + (hsttQ v ^ 3)⁻¹) -
          2 * (hsttQ v ^ 3)⁻¹)) • v
      = (0 : ℝ) • v := by congr 1; field_simp [hq.ne', hsr.ne']; ring
    _ = 0 := zero_smul ℝ v

end HSTTFormulas

/-! ### Section 3: Direct Chain-Rule Identities (`rem:direct`) -/

section DirectIdentities

/-- Jacobian matrix $D\Phi(p) = \langle p \rangle^{-1} (\mathrm{Id} - \Phi(p) \otimes \Phi(p))$
of the relativistic velocity map $\Phi$. -/
def relVelJacobian (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  (MeasureTheory.lorentzFactor p)⁻¹ • hsttR (MeasureTheory.relativisticVelocity p)

/-- Definitional equality for `relVelJacobian`. -/
theorem relVelJacobian_def (p : E3) :
    relVelJacobian p =
      (MeasureTheory.lorentzFactor p)⁻¹ • hsttR (MeasureTheory.relativisticVelocity p) := rfl

/-- Action of `relVelJacobian p` coincides with the Fréchet derivative $D\Phi(p)$. -/
theorem relVelJacobian_mulVec (p w : E3) :
    (relVelJacobian p).toEuclideanLin w = fderiv ℝ MeasureTheory.relativisticVelocity p w := by
  have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hγ : 0 < MeasureTheory.lorentzFactor p := MeasureTheory.lorentzFactor_pos p
  have hγ2 : MeasureTheory.lorentzFactor p ^ 2 = 1 + ‖p‖ ^ 2 :=
    MeasureTheory.sq_lorentzFactor p
  have hr1 : (MeasureTheory.lorentzFactor p)⁻¹ = (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    rw [MeasureTheory.lorentzFactor_def, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  have hr3 : (MeasureTheory.lorentzFactor p)⁻¹ *
      ((MeasureTheory.lorentzFactor p)⁻¹ * (MeasureTheory.lorentzFactor p)⁻¹) =
      (1 + ‖p‖ ^ 2) ^ (-(3 / 2 : ℝ)) := by
    rw [← mul_inv, ← mul_inv, ← pow_three,
      show MeasureTheory.lorentzFactor p ^ 3 =
        MeasureTheory.lorentzFactor p ^ 2 * MeasureTheory.lorentzFactor p by ring,
      hγ2, MeasureTheory.lorentzFactor_def, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hpos.le,
      ← Real.rpow_neg hpos.le]
    · norm_num
    · positivity
  rw [relVelJacobian_def, hsttR_def, map_smul, map_sub, LinearMap.smul_apply,
    LinearMap.sub_apply, toEuclideanLin_one_apply, outerProd_toEuclideanLin_apply,
    MeasureTheory.relativisticVelocity_def, real_inner_smul_left, smul_smul, smul_sub, smul_smul]
  have hcoeff : (MeasureTheory.lorentzFactor p)⁻¹ *
      ((MeasureTheory.lorentzFactor p)⁻¹ * ⟪p, w⟫_ℝ * (MeasureTheory.lorentzFactor p)⁻¹) =
      (1 + ‖p‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ⟪p, w⟫_ℝ := by rw [← hr3]; ring
  rw [hcoeff, hr1, MeasureTheory.fderiv_relativisticVelocity_apply]

/-- Symmetry of the relativistic velocity Jacobian matrix $D\Phi(p)$. -/
theorem relVelJacobian_isSymm (p : E3) : (relVelJacobian p).IsSymm := by
  rw [relVelJacobian_def, Matrix.IsSymm, Matrix.transpose_smul,
    hsttR_isSymm (MeasureTheory.relativisticVelocity p)]

/-- Matrix product identity $D\Phi(p) \, A(p) \, (D\Phi(p))^{\mathsf{T}} = \mathrm{Id}$ for all
$p \in \mathbb{R}^3$. -/
theorem jacobian_coeffA_mul_transpose (p : E3) :
    relVelJacobian p * coeffA p * (relVelJacobian p)ᵀ = 1 := by
  set v := MeasureTheory.relativisticVelocity p
  have hv : ‖v‖ < 1 := MeasureTheory.norm_relativisticVelocity_lt_one p
  have hp : relMomentum v = p := relMomentum_relativisticVelocity p
  have hq : hsttQ v = (MeasureTheory.lorentzFactor p)⁻¹ * (MeasureTheory.lorentzFactor p)⁻¹ := by
    rw [hsttQ_relativisticVelocity, ← mul_inv, ← sq, MeasureTheory.sq_lorentzFactor]
  rw [relVelJacobian_isSymm p, relVelJacobian_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, ← hq, ← hp, relativisticVelocity_relMomentum hv, ← hsttTildeA_def]
  exact hsttTildeA_eq_one hv

/-- Coordinate Hessian matrix $(D_p^2 \Phi_k(p))_{ij} =
\partial_{p_i}\partial_{p_j} \Phi_k(p)$ of the $k$-th component of $\Phi$. -/
def relVelCoordHessian (k : Fin 3) (p : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ
      (fun q : E3 ↦ fderiv ℝ (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k) q
        (EuclideanSpace.single j 1))
      p (EuclideanSpace.single i 1)

/-- Definitional equality for `relVelCoordHessian`. -/
theorem relVelCoordHessian_def (k : Fin 3) (p : E3) :
    relVelCoordHessian k p = Matrix.of (fun i j ↦
      fderiv ℝ
        (fun q : E3 ↦ fderiv ℝ (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k) q
          (EuclideanSpace.single j 1))
        p (EuclideanSpace.single i 1)) := rfl

/-- Entry formula for `relVelCoordHessian`. -/
@[simp, grind =]
theorem relVelCoordHessian_apply (k : Fin 3) (p : E3) (i j : Fin 3) :
    relVelCoordHessian k p i j =
      fderiv ℝ
        (fun q : E3 ↦ fderiv ℝ (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k) q
          (EuclideanSpace.single j 1))
        p (EuclideanSpace.single i 1) := rfl

private lemma inner_single_one_right (p : E3) (i : Fin 3) :
    ⟪p, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = p i := by
  simp [EuclideanSpace.inner_single_right]

private lemma hasFDerivAt_one_add_norm_sq_rpow_loc (r : ℝ) (p : E3) :
    HasFDerivAt (fun q : E3 ↦ (1 + ‖q‖ ^ 2) ^ r)
      ((2 * r * (1 + ‖p‖ ^ 2) ^ (r - 1)) • innerSL ℝ p) p := by
  have h1 : HasFDerivAt (fun q : E3 ↦ 1 + ‖q‖ ^ 2) (2 • innerSL ℝ p) p := by
    simpa [Pi.add_def] using (hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_add (1 : ℝ)
  have hr : HasDerivAt (fun t : ℝ ↦ t ^ r) (r * (1 + ‖p‖ ^ 2) ^ (r - 1)) (1 + ‖p‖ ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl (by positivity))
  refine (hr.comp_hasFDerivAt p h1).congr_fderiv ?_
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma fderiv_relativisticVelocity_coord_single (k j : Fin 3) :
    (fun q : E3 ↦ fderiv ℝ (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k) q
      (EuclideanSpace.single j 1)) =
      fun q ↦ (1 + ‖q‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (if k = j then 1 else 0) -
        (1 + ‖q‖ ^ 2) ^ (-(3 / 2 : ℝ)) * q j * q k := by
  funext q
  let π : E3 →L[ℝ] ℝ := EuclideanSpace.proj k
  have hd : HasFDerivAt (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k)
      (π.comp (fderiv ℝ MeasureTheory.relativisticVelocity q)) q :=
    π.hasFDerivAt.comp q (MeasureTheory.differentiable_relativisticVelocity q).hasFDerivAt
  rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  change (fderiv ℝ MeasureTheory.relativisticVelocity q (EuclideanSpace.single j 1)) k = _
  rw [MeasureTheory.fderiv_relativisticVelocity_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul, inner_single_one_right, PiLp.single_apply]

private lemma relVelCoordHessian_entry (k : Fin 3) (p : E3) (i j : Fin 3) :
    relVelCoordHessian k p i j =
      3 * (1 + ‖p‖ ^ 2) ^ (-(5 / 2 : ℝ)) * p i * p j * p k -
        (1 + ‖p‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
          ((if k = j then 1 else 0) * p i + (if i = j then 1 else 0) * p k +
            p j * (if i = k then 1 else 0)) := by
  rw [relVelCoordHessian_apply, fderiv_relativisticVelocity_coord_single]
  let a : E3 → ℝ := fun q ↦ (1 + ‖q‖ ^ 2) ^ (-(1 / 2 : ℝ))
  let b : E3 → ℝ := fun q ↦ (1 + ‖q‖ ^ 2) ^ (-(3 / 2 : ℝ))
  have ha : HasFDerivAt a
      ((2 * -(1 / 2 : ℝ) * (1 + ‖p‖ ^ 2) ^ (-(3 / 2 : ℝ))) • innerSL ℝ p) p := by
    have h := hasFDerivAt_one_add_norm_sq_rpow_loc (-(1 / 2 : ℝ)) p
    rwa [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num] at h
  have hb : HasFDerivAt b
      ((2 * -(3 / 2 : ℝ) * (1 + ‖p‖ ^ 2) ^ (-(5 / 2 : ℝ))) • innerSL ℝ p) p := by
    have h := hasFDerivAt_one_add_norm_sq_rpow_loc (-(3 / 2 : ℝ)) p
    rwa [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num] at h
  have hqj : HasFDerivAt (fun q : E3 ↦ q j) (EuclideanSpace.proj j : E3 →L[ℝ] ℝ) p :=
    by simpa using (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).hasFDerivAt
  have hqk : HasFDerivAt (fun q : E3 ↦ q k) (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) p :=
    by simpa using (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : DifferentiableAt ℝ (fun q : E3 ↦ a q * (if k = j then (1 : ℝ) else 0)) p :=
    ha.differentiableAt.mul_const _
  have h2 : DifferentiableAt ℝ (fun q : E3 ↦ b q * q j * q k) p :=
    (hb.differentiableAt.fun_mul hqj.differentiableAt).fun_mul hqk.differentiableAt
  rw [fderiv_fun_sub h1 h2, fderiv_mul_const ha.differentiableAt,
    fderiv_fun_mul (hb.differentiableAt.fun_mul hqj.differentiableAt) hqk.differentiableAt,
    fderiv_fun_mul hb.differentiableAt hqj.differentiableAt,
    ha.fderiv, hb.fderiv, hqj.fderiv, hqk.fderiv]
  simp only [sub_apply, add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    inner_single_one_right, PiLp.proj_apply, PiLp.single_apply, b]
  simp only [eq_comm (a := j) (b := i), eq_comm (a := k) (b := i)]
  ring

private lemma relVelCoordHessian_isSymm (k : Fin 3) (p : E3) :
    (relVelCoordHessian k p).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, relVelCoordHessian_entry, relVelCoordHessian_entry]
  simp only [eq_comm (a := j) (b := i), eq_comm (a := j) (b := k), eq_comm (a := i) (b := k)]
  ring

/-- Exact cancellation $(D\Phi(p) \, B(p))_k + \mathrm{tr}(A(p) \, D_p^2 \Phi_k(p)) = 0$ for all
$p \in \mathbb{R}^3$ and $k \in \{0, 1, 2\}$. -/
theorem jacobian_coeffB_add_trace_coeffA_hessian (p : E3) (k : Fin 3) :
    ((relVelJacobian p).toEuclideanLin (coeffB p)) k +
      (coeffA p * relVelCoordHessian k p).trace = 0 := by
  set s : ℝ := 1 + ‖p‖ ^ 2
  have hs_pos : 0 < s := by positivity
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hnorm : ‖p‖ ^ 2 = ∑ i : Fin 3, p i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hJ : (relVelJacobian p).toEuclideanLin p = s ^ (-(3 / 2 : ℝ)) • p := by
    rw [relVelJacobian_mulVec, MeasureTheory.fderiv_relativisticVelocity_apply,
      real_inner_self_eq_norm_sq]
    have hpow : s ^ (-(1 / 2 : ℝ)) = s ^ (-(3 / 2 : ℝ)) * s := by
      rw [← Real.rpow_add_one hs_ne]; norm_num
    rw [← sub_smul]
    congr 1
    change s ^ (-(1 / 2 : ℝ)) - s ^ (-(3 / 2 : ℝ)) * ‖p‖ ^ 2 = s ^ (-(3 / 2 : ℝ))
    rw [hpow]
    ring
  have hJB : ((relVelJacobian p).toEuclideanLin (coeffB p)) k =
      (3 * s ^ (1 / 2 : ℝ) + 2 * s ^ (-(1 / 2 : ℝ))) * p k := by
    rw [coeffB_def, map_smul, hJ, smul_smul, PiLp.smul_apply, smul_eq_mul]
    congr 1
    have hp1 : s ^ 2 * s ^ (-(3 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]; norm_num
    have hp2 : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one s]
      rw [← Real.rpow_add hs_pos]; norm_num
    calc (3 * s ^ 2 + 2 * s) * s ^ (-(3 / 2 : ℝ))
        = 3 * (s ^ 2 * s ^ (-(3 / 2 : ℝ))) + 2 * (s * s ^ (-(3 / 2 : ℝ))) := by ring
      _ = 3 * s ^ (1 / 2 : ℝ) + 2 * s ^ (-(1 / 2 : ℝ)) := by rw [hp1, hp2]
  have hA : coeffA p =
      s • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (s * (s + 1)) • outerProd p p := by
    have hp2 : outerProd p p * outerProd p p = ‖p‖ ^ 2 • outerProd p p := by
      rw [outerProd_mul_outerProd, real_inner_self_eq_norm_sq]
    have hsq : (1 + outerProd p p) ^ 2 =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) + (s + 1) • outerProd p p := by
      rw [sq, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, hp2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, s]
      ring
    rw [coeffA_def, hsq, smul_add, smul_smul]
  have hpow : s ^ (-(5 / 2 : ℝ)) * s = s ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add_one hs_ne]; norm_num
  have hnorm_s : ‖p‖ ^ 2 = s - 1 := by simp [s]
  set H := relVelCoordHessian k p
  have hH_trace : H.trace = (-2 * s ^ (-(3 / 2 : ℝ)) - 3 * s ^ (-(5 / 2 : ℝ))) * p k := by
    simp only [H, Matrix.trace, Matrix.diag, relVelCoordHessian_entry, Finset.sum_sub_distrib,
      ↓reduceIte, one_mul]
    have h1 : ∑ i : Fin 3, 3 * s ^ (-(5 / 2 : ℝ)) * p i * p i * p k =
        3 * s ^ (-(5 / 2 : ℝ)) * ‖p‖ ^ 2 * p k := by
      rw [hnorm]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h2 : ∑ i : Fin 3, s ^ (-(3 / 2 : ℝ)) *
        ((if k = i then 1 else 0) * p i + p k + p i * (if i = k then 1 else 0)) =
        5 * s ^ (-(3 / 2 : ℝ)) * p k := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [h1, h2, hnorm_s]
    calc 3 * s ^ (-(5 / 2 : ℝ)) * (s - 1) * p k - 5 * s ^ (-(3 / 2 : ℝ)) * p k
        = (3 * (s ^ (-(5 / 2 : ℝ)) * s) - 3 * s ^ (-(5 / 2 : ℝ)) - 5 * s ^ (-(3 / 2 : ℝ))) *
            p k := by ring
      _ = (-2 * s ^ (-(3 / 2 : ℝ)) - 3 * s ^ (-(5 / 2 : ℝ))) * p k := by rw [hpow]; ring
  have hopH_trace : (outerProd p p * H).trace = -3 * s ^ (-(5 / 2 : ℝ)) * ‖p‖ ^ 2 * p k := by
    simp only [H, Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProd_apply,
      relVelCoordHessian_entry, show (1 + ‖p‖ ^ 2 : ℝ) = s from rfl]
    have hterm : ∀ i j : Fin 3,
        p i * p j * (3 * s ^ (-(5 / 2 : ℝ)) * p j * p i * p k -
          s ^ (-(3 / 2 : ℝ)) * ((if k = i then 1 else 0) * p j + (if j = i then 1 else 0) * p k +
            p i * (if j = k then 1 else 0))) =
        3 * s ^ (-(5 / 2 : ℝ)) * p k * (p i ^ 2 * p j ^ 2) -
          s ^ (-(3 / 2 : ℝ)) * ((if k = i then p i * p j ^ 2 else 0) +
            (if j = i then p i * p j * p k else 0) + (if j = k then p i ^ 2 * p j else 0)) := by
      intro i j; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_sub_distrib, mul_add, Finset.sum_add_distrib]
    have hs_sum : ∑ i : Fin 3, p i * p i = ‖p‖ ^ 2 := by
      rw [hnorm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hs_sq : ∑ i : Fin 3, p i ^ 2 = ‖p‖ ^ 2 := hnorm.symm
    have hdiag : ∑ i : Fin 3, ∑ j : Fin 3, (if j = i then p i * p j * p k else 0) =
        ‖p‖ ^ 2 * p k := by simp [Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul, ← hs_sum]
    have hlast : ∑ i : Fin 3, ∑ j : Fin 3, (if j = k then p i ^ 2 * p j else 0) =
        ‖p‖ ^ 2 * p k := by simp [Finset.sum_ite_eq', Finset.mem_univ, ← Finset.sum_mul, hs_sq]
    have hfirst : ∑ i : Fin 3, ∑ j : Fin 3, (if k = i then p i * p j ^ 2 else 0) =
        ‖p‖ ^ 2 * p k := by
      rw [Finset.sum_comm]; simp [Finset.sum_ite_eq, Finset.mem_univ, ← Finset.mul_sum, hs_sq,
        mul_comm]
    simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hs_sq, hfirst, hdiag, hlast]
    calc 3 * s ^ (-(5 / 2 : ℝ)) * p k * (‖p‖ ^ 2 * ‖p‖ ^ 2) -
          (s ^ (-(3 / 2 : ℝ)) * (‖p‖ ^ 2 * p k) + s ^ (-(3 / 2 : ℝ)) * (‖p‖ ^ 2 * p k) +
            s ^ (-(3 / 2 : ℝ)) * (‖p‖ ^ 2 * p k))
        = 3 * (s ^ (-(5 / 2 : ℝ)) * ‖p‖ ^ 2 - s ^ (-(3 / 2 : ℝ))) * ‖p‖ ^ 2 * p k := by ring
      _ = 3 * (s ^ (-(5 / 2 : ℝ)) * s - s ^ (-(5 / 2 : ℝ)) - s ^ (-(3 / 2 : ℝ))) *
            ‖p‖ ^ 2 * p k := by rw [hnorm_s]; ring
      _ = -3 * s ^ (-(5 / 2 : ℝ)) * ‖p‖ ^ 2 * p k := by rw [hpow]; ring
  have hAH : (coeffA p * H).trace = (-3 * s ^ (1 / 2 : ℝ) - 2 * s ^ (-(1 / 2 : ℝ))) * p k := by
    rw [hA, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hH_trace, hopH_trace, smul_eq_mul, smul_eq_mul,
      hnorm_s]
    have hp1 : s * s ^ (-(3 / 2 : ℝ)) = s ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs_pos]; norm_num
    have hp2 : s * s ^ (-(5 / 2 : ℝ)) = s ^ (-(3 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs_pos]; norm_num
    have hp3 : s ^ 2 * s ^ (-(3 / 2 : ℝ)) = s ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs_pos]; norm_num
    calc s * ((-2 * s ^ (-(3 / 2 : ℝ)) - 3 * s ^ (-(5 / 2 : ℝ))) * p k) +
          s * (s + 1) * (-3 * s ^ (-(5 / 2 : ℝ)) * (s - 1) * p k)
        = (-2 * (s * s ^ (-(3 / 2 : ℝ))) - 3 * (s * s ^ (-(5 / 2 : ℝ))) -
            3 * (s ^ 2 - 1) * (s * s ^ (-(5 / 2 : ℝ)))) * p k := by ring
      _ = (-2 * s ^ (-(1 / 2 : ℝ)) - 3 * s ^ (-(3 / 2 : ℝ)) -
            3 * (s ^ 2 * s ^ (-(3 / 2 : ℝ)) - s ^ (-(3 / 2 : ℝ)))) * p k := by rw [hp1, hp2]; ring
      _ = (-3 * s ^ (1 / 2 : ℝ) - 2 * s ^ (-(1 / 2 : ℝ))) * p k := by rw [hp3]; ring
  rw [hJB, hAH]; ring

end DirectIdentities

/-! ### Section 4: Exact Conjugation (`lem:conjugation`) -/

section Conjugation

/-- $C^2$-equivalence under the relativistic velocity diffeomorphism $\Phi$. -/
theorem contDiffAt_comp_relativisticVelocity_iff (u : ℝ × E3 × E3 → ℝ) (t : ℝ) (x p : E3) :
    ContDiffAt ℝ 2 (fun q ↦ u (t, x, MeasureTheory.relativisticVelocity q)) p ↔
      ContDiffAt ℝ 2 (fun w ↦ u (t, x, w)) (MeasureTheory.relativisticVelocity p) := by
  constructor
  · intro h
    have hv : MeasureTheory.relativisticVelocity p ∈ Metric.ball (0 : E3) 1 := by
      simpa using MeasureTheory.norm_relativisticVelocity_lt_one p
    have hψ : ContDiffAt ℝ 2 relMomentum (MeasureTheory.relativisticVelocity p) :=
      (contDiffOn_relMomentum.of_le le_top).contDiffAt (Metric.isOpen_ball.mem_nhds hv)
    have hcomp : ContDiffAt ℝ 2
        (fun w ↦ u (t, x, MeasureTheory.relativisticVelocity (relMomentum w)))
        (MeasureTheory.relativisticVelocity p) := by
      rw [← relMomentum_relativisticVelocity p] at h
      exact h.comp (MeasureTheory.relativisticVelocity p) hψ
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
    rw [relativisticVelocity_relMomentum (by simpa using hw)]
  · intro h
    exact h.comp p ((contDiff_relativisticVelocity.of_le le_top).contDiffAt)

private lemma e3_eq_sum_single (v : E3) :
    v = ∑ k : Fin 3, v k • EuclideanSpace.single k (1 : ℝ) := by
  ext i; fin_cases i <;> simp [Fin.sum_univ_three]

private lemma fderiv_fderiv_relVel_coord (p : E3) (i j k : Fin 3) :
    (fderiv ℝ (fderiv ℝ MeasureTheory.relativisticVelocity) p
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) k =
      relVelCoordHessian k p i j := by
  rw [relVelCoordHessian_apply]
  let π : E3 →L[ℝ] ℝ := EuclideanSpace.proj k
  have h1 : (fun q : E3 ↦ fderiv ℝ (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k) q
        (EuclideanSpace.single j 1)) =
      fun q ↦ π (fderiv ℝ MeasureTheory.relativisticVelocity q (EuclideanSpace.single j 1)) := by
    funext q
    have hd : HasFDerivAt (fun q' : E3 ↦ MeasureTheory.relativisticVelocity q' k)
        (π.comp (fderiv ℝ MeasureTheory.relativisticVelocity q)) q :=
      π.hasFDerivAt.comp q (MeasureTheory.differentiable_relativisticVelocity q).hasFDerivAt
    rw [hd.fderiv, ContinuousLinearMap.comp_apply]
  have hΦ : ContDiffAt ℝ 2 (MeasureTheory.relativisticVelocity (E := E3)) p :=
    (contDiff_relativisticVelocity.of_le le_top).contDiffAt
  have h2 : HasFDerivAt (fun q ↦ fderiv ℝ MeasureTheory.relativisticVelocity q
        (EuclideanSpace.single j 1))
      ((fderiv ℝ (fderiv ℝ MeasureTheory.relativisticVelocity) p).flip
        (EuclideanSpace.single j 1)) p :=
    hΦ.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single j 1)
  have hcomp : HasFDerivAt (fun q ↦ π (fderiv ℝ MeasureTheory.relativisticVelocity q
      (EuclideanSpace.single j 1)))
      (π.comp ((fderiv ℝ (fderiv ℝ MeasureTheory.relativisticVelocity) p).flip
        (EuclideanSpace.single j 1))) p :=
    π.hasFDerivAt.comp p h2
  rw [h1, hcomp.fderiv, ContinuousLinearMap.comp_apply]; rfl

private lemma sum_quad_matrix_mul (A J : Matrix (Fin 3) (Fin 3) ℝ) (B : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, A i j * (∑ a : Fin 3, ∑ b : Fin 3, J a i * J b j * B a b) =
      ∑ a : Fin 3, ∑ b : Fin 3, (J * A * Jᵀ) a b * B a b := by
  calc ∑ i : Fin 3, ∑ j : Fin 3, A i j * (∑ a : Fin 3, ∑ b : Fin 3, J a i * J b j * B a b)
      = ∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          A i j * (J a i * J b j * B a b) := by simp_rw [Finset.mul_sum]
    _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
          A i j * (J a i * J b j * B a b) := Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ b : Fin 3,
          A i j * (J a i * J b j * B a b) := Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ i : Fin 3, ∑ b : Fin 3, ∑ j : Fin 3,
          A i j * (J a i * J b j * B a b) :=
          Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          A i j * (J a i * J b j * B a b) := Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, (J * A * Jᵀ) a b * B a b := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

private lemma sum_lin_matrix_mul (A : Matrix (Fin 3) (Fin 3) ℝ)
    (H : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (hH : ∀ k, (H k).IsSymm) (c : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, A i j * (∑ k : Fin 3, H k i j * c k) =
      ∑ k : Fin 3, (A * H k).trace * c k := by
  simp_rw [Finset.mul_sum]
  calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, A i j * (H k i j * c k)
      = ∑ i : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, A i j * (H k i j * c k) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, A i j * (H k i j * c k) := Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, (A i j * H k i j) * c k := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k : Fin 3, (A * H k).trace * c k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hji := congrFun (congrFun (hH k) j) i
          rw [Matrix.transpose_apply] at hji; rw [hji]

private lemma trace_coeffA_hessian_comp_add_inner_coeffB_grad_comp
    (g : E3 → ℝ) (p : E3) (hg : ContDiffAt ℝ 2 g (MeasureTheory.relativisticVelocity p)) :
    (coeffA p * Matrix.of (fun i j ↦
      fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ g (MeasureTheory.relativisticVelocity q')) q
        (EuclideanSpace.single j 1)) p (EuclideanSpace.single i 1))).trace +
      ⟪coeffB p, gradient (fun q ↦ g (MeasureTheory.relativisticVelocity q)) p⟫_ℝ =
      Δ g (MeasureTheory.relativisticVelocity p) := by
  let Φ : E3 → E3 := MeasureTheory.relativisticVelocity
  let h : E3 → ℝ := fun q ↦ g (Φ q)
  let e : Fin 3 → E3 := fun i ↦ EuclideanSpace.single i 1
  have hΦ : ContDiffAt ℝ 2 Φ p := (contDiff_relativisticVelocity.of_le le_top).contDiffAt
  have hh : ContDiffAt ℝ 2 h p := hg.comp p hΦ
  have hg_diff : DifferentiableAt ℝ g (Φ p) := hg.differentiableAt (by norm_num)
  have hΦ_diff : DifferentiableAt ℝ Φ p := MeasureTheory.differentiable_relativisticVelocity p
  have hgradB : ⟪coeffB p, gradient h p⟫_ℝ =
      ∑ k : Fin 3, ((relVelJacobian p).toEuclideanLin (coeffB p)) k *
        fderiv ℝ g (Φ p) (e k) := by
    rw [inner_gradient_right, RCLike.conj_to_real, show h = g ∘ Φ from rfl,
      fderiv_comp p hg_diff hΦ_diff, ContinuousLinearMap.comp_apply,
      ← relVelJacobian_mulVec p (coeffB p)]
    conv_lhs => rw [e3_eq_sum_single ((relVelJacobian p).toEuclideanLin (coeffB p))]
    simp [map_sum, map_smul, smul_eq_mul, e]
  have hΦ_col : ∀ m : Fin 3, fderiv ℝ Φ p (e m) = ∑ a : Fin 3, (relVelJacobian p) a m • e a := by
    intro m; rw [← relVelJacobian_mulVec]
    conv_lhs => rw [e3_eq_sum_single ((relVelJacobian p).toEuclideanLin (e m))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; simp [e, Matrix.toLpLin_apply]
  have hhess_entry : ∀ i j : Fin 3,
      fderiv ℝ (fun q ↦ fderiv ℝ h q (e j)) p (e i) =
        ∑ a : Fin 3, ∑ b : Fin 3, (relVelJacobian p) a i * (relVelJacobian p) b j *
          fderiv ℝ (fderiv ℝ g) (Φ p) (e a) (e b) +
        ∑ k : Fin 3, relVelCoordHessian k p i j * fderiv ℝ g (Φ p) (e k) := by
    intro i j
    have h1 := hh.hasFDerivAt_fderiv_apply le_rfl (e j)
    rw [h1.fderiv, ContinuousLinearMap.flip_apply,
      show fderiv ℝ (fderiv ℝ h) p = fderiv ℝ (fderiv ℝ (g ∘ Φ)) p from rfl,
      TauCeti.fderiv_fderiv_comp_apply hg hΦ (e i) (e j)]
    have hterm1 : fderiv ℝ (fderiv ℝ g) (Φ p) (fderiv ℝ Φ p (e i)) (fderiv ℝ Φ p (e j)) =
        ∑ a : Fin 3, ∑ b : Fin 3, (relVelJacobian p) a i * (relVelJacobian p) b j *
          fderiv ℝ (fderiv ℝ g) (Φ p) (e a) (e b) := by
      rw [hΦ_col i, hΦ_col j]
      simp only [map_sum, map_smul, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
    have hterm2 : fderiv ℝ g (Φ p) (fderiv ℝ (fderiv ℝ Φ) p (e i) (e j)) =
        ∑ k : Fin 3, relVelCoordHessian k p i j * fderiv ℝ g (Φ p) (e k) := by
      conv_lhs => arg 2; rw [e3_eq_sum_single (fderiv ℝ (fderiv ℝ Φ) p (e i) (e j))]
      simp only [e, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [fderiv_fderiv_relVel_coord]
    rw [hterm1, hterm2]
  have hHsymm : (Matrix.of (fun i j ↦ fderiv ℝ (fun q ↦ fderiv ℝ h q (e j)) p (e i))).IsSymm := by
    ext i j; rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]
    exact TauCeti.fderiv_fderiv_apply_comm hh (by simp) (e i) (e j)
  have hM : (coeffA p * Matrix.of (fun i j ↦
      fderiv ℝ (fun q ↦ fderiv ℝ h q (e j)) p (e i))).trace =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (coeffA p) i j * fderiv ℝ (fun q ↦ fderiv ℝ h q (e j)) p (e i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsji := congrFun (congrFun hHsymm j) i
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply] at hsji; rw [hsji]
  rw [hM, hgradB]
  simp_rw [hhess_entry, mul_add, Finset.sum_add_distrib]
  have hsecond :
      ∑ i : Fin 3, ∑ j : Fin 3, (coeffA p) i j *
        (∑ a : Fin 3, ∑ b : Fin 3, (relVelJacobian p) a i * (relVelJacobian p) b j *
          fderiv ℝ (fderiv ℝ g) (Φ p) (e a) (e b)) = Δ g (Φ p) := by
    rw [sum_quad_matrix_mul (coeffA p) (relVelJacobian p)
      (fun a b ↦ fderiv ℝ (fderiv ℝ g) (Φ p) (e a) (e b)), jacobian_coeffA_mul_transpose p]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin 3) ℝ) (hg.hasFDerivAt_fderiv le_rfl).differentiableAt]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [EuclideanSpace.basisFun_apply (Fin 3) ℝ a,
      (hg.hasFDerivAt_fderiv_apply le_rfl (e a)).fderiv, ContinuousLinearMap.flip_apply]
  have hfirst :
      ∑ i : Fin 3, ∑ j : Fin 3, (coeffA p) i j *
        (∑ k : Fin 3, relVelCoordHessian k p i j * fderiv ℝ g (Φ p) (e k)) +
      ∑ k : Fin 3, ((relVelJacobian p).toEuclideanLin (coeffB p)) k *
        fderiv ℝ g (Φ p) (e k) = 0 := by
    rw [sum_lin_matrix_mul (coeffA p) (fun k ↦ relVelCoordHessian k p)
      (fun k ↦ relVelCoordHessian_isSymm k p) (fun k ↦ fderiv ℝ g (Φ p) (e k)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← add_mul, add_comm ((coeffA p * relVelCoordHessian k p).trace),
      jacobian_coeffB_add_trace_coeffA_hessian p k, zero_mul]
  rw [hsecond, add_assoc, hfirst, add_zero]

/-- **Lemma 2.1 (Exact conjugation)** (`lem:conjugation`): for $f(t, x, p) = u(t, x, \Phi(p))$
with $C^1_{t,x} C^2_p$ regularity, $f$ solves the relativistic kinetic equation at $(t, x, p)$ if
and only if $u$ solves the Kolmogorov equation at $(t, x, \Phi(p))$. -/
theorem relativistic_eq_iff_kolmogorov (u : ℝ × E3 × E3 → ℝ) (s : ℝ × E3 → ℝ)
    (t : ℝ) (x p : E3)
    (ht : DifferentiableAt ℝ (fun τ ↦ u (τ, x, MeasureTheory.relativisticVelocity p)) t)
    (hx : DifferentiableAt ℝ (fun y ↦ u (t, y, MeasureTheory.relativisticVelocity p)) x)
    (hv : ContDiffAt ℝ 2 (fun w ↦ u (t, x, w)) (MeasureTheory.relativisticVelocity p)) :
    IsRelativisticSolutionAt coeffA coeffB (fun z ↦ s (z.1, z.2.1))
        (fun z ↦ u (z.1, z.2.1, MeasureTheory.relativisticVelocity z.2.2)) t x p ↔
      IsKolmogorovSolutionAt (fun z ↦ s (z.1, z.2.1)) u t x
        (MeasureTheory.relativisticVelocity p) := by
  have ht_eq :
      timeDeriv (fun z ↦ u (z.1, z.2.1, MeasureTheory.relativisticVelocity z.2.2)) t x p =
        timeDeriv u t x (MeasureTheory.relativisticVelocity p) :=
    ht.hasDerivAt.deriv
  have hx_eq :
      spaceGrad (fun z ↦ u (z.1, z.2.1, MeasureTheory.relativisticVelocity z.2.2)) t x p =
        spaceGrad u t x (MeasureTheory.relativisticVelocity p) :=
    hx.hasGradientAt.gradient
  have htr := trace_coeffA_hessian_comp_add_inner_coeffB_grad_comp (fun w ↦ u (t, x, w)) p hv
  rw [isRelativisticSolutionAt_def, isKolmogorovSolutionAt_def, ht_eq, hx_eq,
    momHessian_def, momGrad_def, htr]

/-- A globally smooth solution of the Kolmogorov equation pulls back under $\Phi$ to a classical
cylinder solution of the relativistic kinetic equation on $\mathcal{Q}_r$. -/
theorem isRelativisticSolutionOn_of_kolmogorov {r : ℝ} (hr : 0 < r)
    {u : ℝ × E3 × E3 → ℝ} {s : ℝ × E3 → ℝ} (hu : ContDiff ℝ ⊤ u) (hs : ContDiff ℝ ⊤ s)
    (hkolmo : ∀ t x v, IsKolmogorovSolutionAt (fun z ↦ s (z.1, z.2.1)) u t x v) :
    IsRelativisticSolutionOn r coeffA coeffB (fun z ↦ s (z.1, z.2.1))
      (fun z ↦ u (z.1, z.2.1, MeasureTheory.relativisticVelocity z.2.2)) := by
  have hf : ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦
      u (z.1, z.2.1, MeasureTheory.relativisticVelocity z.2.2)) :=
    hu.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_relativisticVelocity.comp (contDiff_snd.comp contDiff_snd))))
  have hs' : ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ s (z.1, z.2.1)) :=
    hs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  refine isRelativisticSolutionOn_of_isRelativisticSolutionAt hr hf hs' fun t x p _ ↦ ?_
  have ht : DifferentiableAt ℝ (fun τ ↦ u (τ, x, MeasureTheory.relativisticVelocity p)) t :=
    (hu.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))).differentiable
      (by simp) t
  have hx : DifferentiableAt ℝ (fun y ↦ u (t, y, MeasureTheory.relativisticVelocity p)) x :=
    (hu.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))).differentiable
      (by simp) x
  have hv : ContDiffAt ℝ 2 (fun w ↦ u (t, x, w)) (MeasureTheory.relativisticVelocity p) :=
    ((hu.of_le le_top).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).contDiffAt
  exact (relativistic_eq_iff_kolmogorov u s t x p ht hx hv).mpr
    (hkolmo t x (MeasureTheory.relativisticVelocity p))

end Conjugation

end Papers.arxiv_2608_03126

end
