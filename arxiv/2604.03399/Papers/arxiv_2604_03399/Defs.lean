module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Thomas, Sachin Shivakumar, Javad
   Mohammadpour Velni, "Impulse-to-Peak-Output Norm Optimal State-Feedback Control of Linear
   PDEs", arXiv:2604.03399, https://arxiv.org/abs/2604.03399. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.BlockPositivity
public import PaperLib.Analysis.Sobolev.IntervalWeakDeriv
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import PaperLib.Analysis.Sobolev.IntervalZeroTrace
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Notation, 4-PI Operators, PIEs, PDEs, and LPI Optimization (Section II of arXiv:2604.03399v1)

This module formalizes the foundational objects and preliminary results from Section II of
Tristan Thomas, Sachin Shivakumar, and Javad Mohammadpour Velni, *"Impulse-to-Peak-Output Norm
Optimal State-Feedback Control of Linear PDEs"* (`arXiv:2604.03399v1`):

* **Product Hilbert space $\mathbb{R}L_2^{m,n}[a,b]$** (`RL2 a b m n`): the canonical real Hilbert
  space $\mathbb{R}^m \times L_2^n[a,b]$ equipped with the $\ell_2$-coupled inner product
  $\langle (x,\mathbf{x}), (y,\mathbf{y})\rangle = \langle x, y\rangle_{\mathbb{R}^m} +
  \langle \mathbf{x}, \mathbf{y}\rangle_{L_2^n[a,b]}$.
* **Definition 1 (`revised.tex:164-183`)**: 3-PI operator parameters (`ThreePIParam`) and 4-PI
  operator parameters (`FourPIParam`), their concrete integral action (`threePIAction`,
  `fourPIAction`), and their formal adjoint operation (`ThreePIParam.adjoint`,
  `FourPIParam.adjoint`) swapping the Volterra kernels $R_1(s,\theta) \leftrightarrow
  R_2(\theta,s)^\top$ and boundary coupling kernels $Q_1(s) \leftrightarrow Q_2(s)^\top$.
* **Definition 2 (`revised.tex:190-198`)**: Partial Integral Equation (PIE)
  systems (`PIESystem`) and trajectories (`SatisfiesPIE`), together with the Section II-B
  transport equation PIE representation (`transportVolterraAction`,
  `hasDerivAt_transportVolterraAction`).
* **Section II-C (`revised.tex:206-230`)**: the class of second-order linear
  PDEs in one spatial variable on canonical `TauCeti` Sobolev spaces (`IntervalH1`, `SpatialH1`,
  `IntervalH2`, `SpatialH2`, `SecondOrderPDEState`, `SecondOrderPDESystem`, `pdeCoreState`,
  `pdeCoreState_left`, `pdeCoreState_right`, `pdeSpatialOp`, `pdeOutputOp`, `InPDEDomain`),
  together with non-smooth $H^1 \setminus C^1$ / $H^2 \setminus C^2$ domain non-vacuity and
  indicator-cutoff trace anti-junk witnesses (`inPDEDomain_nonvacuous_nonSmoothH1`,
  `pdeCoreState_indicator_cutoff_deriv`).
* **Section II-D (`revised.tex:234-262`)**: Linear PI Inequality (LPI)
  optimization problems (`LPIProblem`), the Lyapunov stability LPI (`SatisfiesLyapunovLPI`), and
  its positive-matrix Gram parameterization $\mathcal{P} = \mathcal{Z}^* P \mathcal{Z}$
  (`gramParamOp`, `satisfiesLyapunovLPI_of_gramFactorization`).

## Main declarations

* `Papers.arxiv_2604_03399.spatialMeasure`
* `Papers.arxiv_2604_03399.SpatialL2`
* `Papers.arxiv_2604_03399.RL2`
* `Papers.arxiv_2604_03399.ThreePIParam`
* `Papers.arxiv_2604_03399.FourPIParam`
* `Papers.arxiv_2604_03399.threePIAction`
* `Papers.arxiv_2604_03399.fourPIAction`
* `Papers.arxiv_2604_03399.PIESystem`
* `Papers.arxiv_2604_03399.SatisfiesPIE`
* `Papers.arxiv_2604_03399.IntervalH1`
* `Papers.arxiv_2604_03399.SpatialH1`
* `Papers.arxiv_2604_03399.IntervalH2`
* `Papers.arxiv_2604_03399.SpatialH2`
* `Papers.arxiv_2604_03399.SecondOrderPDEState`
* `Papers.arxiv_2604_03399.SecondOrderPDESystem`
* `Papers.arxiv_2604_03399.pdeCoreState`
* `Papers.arxiv_2604_03399.pdeSpatialOp`
* `Papers.arxiv_2604_03399.pdeOutputOp`
* `Papers.arxiv_2604_03399.InPDEDomain`
* `Papers.arxiv_2604_03399.inPDEDomain_nonvacuous_nonSmoothH1`
* `Papers.arxiv_2604_03399.pdeCoreState_indicator_cutoff_deriv`
* `Papers.arxiv_2604_03399.LPIProblem`
* `Papers.arxiv_2604_03399.SatisfiesLyapunovLPI`
* `Papers.arxiv_2604_03399.gramParamOp`
* `Papers.arxiv_2604_03399.satisfiesLyapunovLPI_of_gramFactorization`
-/

public section

namespace Papers.arxiv_2604_03399

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ## 1. Canonical Spatial $L_2^n[a,b]$ and Coupled Hilbert Space $\mathbb{R}L_2^{m,n}[a,b]$ -/

/-- The Lebesgue measure restricted to the compact spatial interval $[a, b] \subset \mathbb{R}$. -/
noncomputable def spatialMeasure (a b : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc a b)

theorem spatialMeasure_def (a b : ℝ) :
    spatialMeasure a b = volume.restrict (Set.Icc a b) := by rfl

theorem spatialMeasure_eq_restrict_Ioo (a b : ℝ) :
    spatialMeasure a b = volume.restrict (Set.Ioo a b) := by
  rw [spatialMeasure_def, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Icc.symm]

/-- The canonical Hilbert space $L_2^n[a,b]$ of $\mathbb{R}^n$-valued Lebesgue square-integrable
functions on $[a,b]$ (`revised.tex:153`). -/
abbrev SpatialL2 (a b : ℝ) (n : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin n)) 2 (spatialMeasure a b)

/-- The coupled finite/infinite-dimensional real Hilbert space
$\mathbb{R}L_2^{m,n}[a,b] := \mathbb{R}^m \times L_2^n[a,b]$ (`revised.tex:154-156`), realized via
`WithLp 2` so that its inner product is the canonical sum of the $\mathbb{R}^m$ inner product and
the $L_2^n[a,b]$ inner product. -/
abbrev RL2 (a b : ℝ) (m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) × SpatialL2 a b n)

/-- Construct an element of $\mathbb{R}L_2^{m,n}[a,b]$ from a finite-dimensional state
$x \in \mathbb{R}^m$ and a distributed state $\mathbf{x} \in L_2^n[a,b]$. -/
def RL2.mk {a b : ℝ} {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (fx : SpatialL2 a b n) :
    RL2 a b m n :=
  WithLp.toLp 2 (x, fx)

theorem RL2.mk_def {a b : ℝ} {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (fx : SpatialL2 a b n) :
    RL2.mk x fx = WithLp.toLp 2 (x, fx) := by rfl

@[simp]
theorem RL2.fst_mk {a b : ℝ} {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (fx : SpatialL2 a b n) :
    (RL2.mk x fx).fst = x := by rfl

@[simp]
theorem RL2.snd_mk {a b : ℝ} {m n : ℕ} (x : EuclideanSpace ℝ (Fin m)) (fx : SpatialL2 a b n) :
    (RL2.mk x fx).snd = fx := by rfl

theorem RL2.inner_eq {a b : ℝ} {m n : ℕ} (u v : RL2 a b m n) :
    ⟪u, v⟫ = ⟪u.fst, v.fst⟫ + ⟪u.snd, v.snd⟫ := by
  simp [WithLp.prod_inner_apply]

theorem RL2.norm_sq_eq {a b : ℝ} {m n : ℕ} (u : RL2 a b m n) :
    ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

/-- Continuous linear embedding of the finite-dimensional component
$\mathbb{R}^m \hookrightarrow \mathbb{R}L_2^{m,n}[a,b]$. -/
noncomputable def RL2.finiteInl (a b : ℝ) (m n : ℕ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] RL2 a b m n :=
  WithLp.inlL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

/-- Continuous linear embedding of the distributed component
$L_2^n[a,b] \hookrightarrow \mathbb{R}L_2^{m,n}[a,b]$. -/
noncomputable def RL2.spatialInr (a b : ℝ) (m n : ℕ) :
    SpatialL2 a b n →L[ℝ] RL2 a b m n :=
  WithLp.inrL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

/-- Continuous linear projection $\mathbb{R}L_2^{m,n}[a,b] \to \mathbb{R}^m$. -/
noncomputable def RL2.finiteProj (a b : ℝ) (m n : ℕ) :
    RL2 a b m n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

/-- Continuous linear projection $\mathbb{R}L_2^{m,n}[a,b] \to L_2^n[a,b]$. -/
noncomputable def RL2.spatialProj (a b : ℝ) (m n : ℕ) :
    RL2 a b m n →L[ℝ] SpatialL2 a b n :=
  WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

@[simp]
theorem RL2.adjoint_finiteInl (a b : ℝ) (m n : ℕ) :
    (RL2.finiteInl a b m n).adjoint = RL2.finiteProj a b m n := by
  exact WithLp.adjoint_inlL ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

@[simp]
theorem RL2.adjoint_spatialInr (a b : ℝ) (m n : ℕ) :
    (RL2.spatialInr a b m n).adjoint = RL2.spatialProj a b m n := by
  exact WithLp.adjoint_inrL ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

@[simp]
theorem RL2.adjoint_finiteProj (a b : ℝ) (m n : ℕ) :
    (RL2.finiteProj a b m n).adjoint = RL2.finiteInl a b m n := by
  exact WithLp.adjoint_fstL ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

@[simp]
theorem RL2.adjoint_spatialProj (a b : ℝ) (m n : ℕ) :
    (RL2.spatialProj a b m n).adjoint = RL2.spatialInr a b m n := by
  exact WithLp.adjoint_sndL ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

theorem RL2.finiteInl_def (a b : ℝ) (m n : ℕ) :
    RL2.finiteInl a b m n = WithLp.inlL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n) := by rfl

theorem RL2.finiteProj_def (a b : ℝ) (m n : ℕ) :
    RL2.finiteProj a b m n = WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n) := by rfl

@[simp]
theorem RL2.finiteInl_apply {a b : ℝ} {m n : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    RL2.finiteInl a b m n v = WithLp.toLp 2 (v, 0) := by rfl

@[simp]
theorem RL2.finiteProj_apply {a b : ℝ} {m n : ℕ} (u : RL2 a b m n) :
    RL2.finiteProj a b m n u = u.fst := by rfl

@[simp]
theorem RL2.finiteProj_comp_finiteInl (a b : ℝ) (m n : ℕ) :
    RL2.finiteProj a b m n ∘L RL2.finiteInl a b m n = .id ℝ (EuclideanSpace ℝ (Fin m)) := by
  exact WithLp.fstL_comp_inlL 2 ℝ (EuclideanSpace ℝ (Fin m)) (SpatialL2 a b n)

/-! ## 2. The Class of Partial Integral Operators (Definition 1, `revised.tex:164-187`) -/

/-- Swap the two spatial variables $(s, \theta) \leftrightarrow (\theta, s)$ in a bivariate
polynomial $p(s, \theta) \in \mathbb{R}[X_0, X_1]$. -/
noncomputable def swapBivariatePoly (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p

theorem swapBivariatePoly_def (p : MvPolynomial (Fin 2) ℝ) :
    swapBivariatePoly p = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p := by rfl

@[simp]
theorem swapBivariatePoly_swapBivariatePoly (p : MvPolynomial (Fin 2) ℝ) :
    swapBivariatePoly (swapBivariatePoly p) = p := by
  rw [swapBivariatePoly, swapBivariatePoly, MvPolynomial.rename_rename]
  have hcomp : (Equiv.swap (0 : Fin 2) 1 ∘ Equiv.swap (0 : Fin 2) 1) = id := by
    ext i
    simp
  rw [hcomp, MvPolynomial.rename_id, AlgHom.id_apply]

@[simp]
theorem eval_swapBivariatePoly (p : MvPolynomial (Fin 2) ℝ) (s θ : ℝ) :
    MvPolynomial.eval ![s, θ] (swapBivariatePoly p) = MvPolynomial.eval ![θ, s] p := by
  rw [swapBivariatePoly, MvPolynomial.eval_rename]
  have hfun : (![s, θ] ∘ Equiv.swap (0 : Fin 2) 1) = ![θ, s] := by
    ext i
    fin_cases i <;> rfl
  rw [hfun]

/-- Evaluate a univariate polynomial matrix $M(s) \in \mathbb{R}^{r \times c}[s]$ at
$s \in \mathbb{R}$. -/
noncomputable def evalPolyMatrix {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Polynomial ℝ)) (s : ℝ) :
    Matrix (Fin r) (Fin c) ℝ :=
  fun i j ↦ (M i j).eval s

@[simp]
theorem evalPolyMatrix_apply {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Polynomial ℝ)) (s : ℝ)
    (i : Fin r) (j : Fin c) :
    evalPolyMatrix M s i j = (M i j).eval s := by rfl

@[simp]
theorem evalPolyMatrix_transpose {r c : ℕ} (M : Matrix (Fin r) (Fin c) (Polynomial ℝ)) (s : ℝ) :
    evalPolyMatrix M.transpose s = (evalPolyMatrix M s).transpose := by rfl

/-- Evaluate a bivariate polynomial matrix $K(s, \theta) \in \mathbb{R}^{r \times c}[s, \theta]$ at
$(s, \theta) \in \mathbb{R}^2$. -/
noncomputable def evalBivarPolyMatrix {r c : ℕ}
    (K : Matrix (Fin r) (Fin c) (MvPolynomial (Fin 2) ℝ)) (s θ : ℝ) :
    Matrix (Fin r) (Fin c) ℝ :=
  fun i j ↦ MvPolynomial.eval ![s, θ] (K i j)

@[simp]
theorem evalBivarPolyMatrix_apply {r c : ℕ}
    (K : Matrix (Fin r) (Fin c) (MvPolynomial (Fin 2) ℝ)) (s θ : ℝ) (i : Fin r) (j : Fin c) :
    evalBivarPolyMatrix K s θ i j = MvPolynomial.eval ![s, θ] (K i j) := by rfl

/-- Transpose and variable-swap $K(s, \theta) \mapsto K(\theta, s)^\top$ on a bivariate polynomial
matrix. -/
noncomputable def adjointBivarPolyMatrix {r c : ℕ}
    (K : Matrix (Fin r) (Fin c) (MvPolynomial (Fin 2) ℝ)) :
    Matrix (Fin c) (Fin r) (MvPolynomial (Fin 2) ℝ) :=
  fun i j ↦ swapBivariatePoly (K j i)

@[simp]
theorem adjointBivarPolyMatrix_adjointBivarPolyMatrix {r c : ℕ}
    (K : Matrix (Fin r) (Fin c) (MvPolynomial (Fin 2) ℝ)) :
    adjointBivarPolyMatrix (adjointBivarPolyMatrix K) = K := by
  ext i j
  simp [adjointBivarPolyMatrix]

@[simp]
theorem evalBivarPolyMatrix_adjointBivarPolyMatrix {r c : ℕ}
    (K : Matrix (Fin r) (Fin c) (MvPolynomial (Fin 2) ℝ)) (s θ : ℝ) :
    evalBivarPolyMatrix (adjointBivarPolyMatrix K) s θ =
      (evalBivarPolyMatrix K θ s).transpose := by
  ext i j
  simp [adjointBivarPolyMatrix]

/-- Parameter tuple $\{R_0, R_1, R_2\}$ of a **3-PI operator** $\mathcal{R}$ acting on spatial
functions (`revised.tex:173-176`):
$(\mathcal{R}\mathbf{x})(s) = R_0(s)\mathbf{x}(s) +
\int_a^s R_1(s,\theta)\mathbf{x}(\theta)\,d\theta +
\int_s^b R_2(s,\theta)\mathbf{x}(\theta)\,d\theta$,
where $R_0(s), R_1(s,\theta), R_2(s,\theta) \in \mathbb{R}^{n_2 \times n_1}$ are matrix-valued
polynomials. -/
@[ext]
structure ThreePIParam (n₁ n₂ : ℕ) where
  /-- Multiplier polynomial matrix $R_0(s) \in \mathbb{R}^{n_2 \times n_1}[s]$. -/
  R₀ : Matrix (Fin n₂) (Fin n₁) (Polynomial ℝ)
  /-- Lower Volterra polynomial kernel
  $R_1(s, \theta) \in \mathbb{R}^{n_2 \times n_1}[s, \theta]$. -/
  R₁ : Matrix (Fin n₂) (Fin n₁) (MvPolynomial (Fin 2) ℝ)
  /-- Upper Volterra polynomial kernel
  $R_2(s, \theta) \in \mathbb{R}^{n_2 \times n_1}[s, \theta]$. -/
  R₂ : Matrix (Fin n₂) (Fin n₁) (MvPolynomial (Fin 2) ℝ)

namespace ThreePIParam

noncomputable instance (n₁ n₂ : ℕ) : Zero (ThreePIParam n₁ n₂) :=
  ⟨⟨0, 0, 0⟩⟩

noncomputable instance (n₁ n₂ : ℕ) : Add (ThreePIParam n₁ n₂) :=
  ⟨fun A B ↦ ⟨A.R₀ + B.R₀, A.R₁ + B.R₁, A.R₂ + B.R₂⟩⟩

noncomputable instance (n₁ n₂ : ℕ) : SMul ℝ (ThreePIParam n₁ n₂) :=
  ⟨fun c A ↦ ⟨c • A.R₀, c • A.R₁, c • A.R₂⟩⟩

@[simp] theorem zero_R₀ (n₁ n₂ : ℕ) : (0 : ThreePIParam n₁ n₂).R₀ = 0 := by rfl
@[simp] theorem zero_R₁ (n₁ n₂ : ℕ) : (0 : ThreePIParam n₁ n₂).R₁ = 0 := by rfl
@[simp] theorem zero_R₂ (n₁ n₂ : ℕ) : (0 : ThreePIParam n₁ n₂).R₂ = 0 := by rfl

@[simp]
theorem add_R₀ {n₁ n₂ : ℕ} (A B : ThreePIParam n₁ n₂) : (A + B).R₀ = A.R₀ + B.R₀ := by rfl
@[simp]
theorem add_R₁ {n₁ n₂ : ℕ} (A B : ThreePIParam n₁ n₂) : (A + B).R₁ = A.R₁ + B.R₁ := by rfl
@[simp]
theorem add_R₂ {n₁ n₂ : ℕ} (A B : ThreePIParam n₁ n₂) : (A + B).R₂ = A.R₂ + B.R₂ := by rfl

/-- Formal adjoint parameter tuple $\{R_0^\top, \hat{R}_1, \hat{R}_2\}$ of a 3-PI operator, where
$\hat{R}_1(s, \theta) = R_2(\theta, s)^\top$ and $\hat{R}_2(s, \theta) = R_1(\theta, s)^\top$ by
Fubini's theorem on the triangle $a \le \theta \le s \le b$. -/
noncomputable def adjoint {n₁ n₂ : ℕ} (R : ThreePIParam n₁ n₂) : ThreePIParam n₂ n₁ where
  R₀ := R.R₀.transpose
  R₁ := adjointBivarPolyMatrix R.R₂
  R₂ := adjointBivarPolyMatrix R.R₁

theorem adjoint_def {n₁ n₂ : ℕ} (R : ThreePIParam n₁ n₂) :
    R.adjoint =
      ⟨R.R₀.transpose, adjointBivarPolyMatrix R.R₂, adjointBivarPolyMatrix R.R₁⟩ := by rfl

@[simp]
theorem adjoint_adjoint {n₁ n₂ : ℕ} (R : ThreePIParam n₁ n₂) :
    R.adjoint.adjoint = R := by
  ext <;> simp [adjoint]

@[simp]
theorem adjoint_zero (n₁ n₂ : ℕ) :
    (0 : ThreePIParam n₁ n₂).adjoint = 0 := by
  ext <;> simp [adjoint, adjointBivarPolyMatrix, swapBivariatePoly]

@[simp]
theorem adjoint_add {n₁ n₂ : ℕ} (A B : ThreePIParam n₁ n₂) :
    (A + B).adjoint = A.adjoint + B.adjoint := by
  ext <;> simp [adjoint, adjointBivarPolyMatrix, swapBivariatePoly]

end ThreePIParam

/-- Pointwise action Eq. (2) (`revised.tex:174`) of a 3-PI parameter tuple
$R = \{R_0, R_1, R_2\}$ on a spatial profile $\mathbf{x} : \mathbb{R} \to \mathbb{R}^{n_1}$ over
$[a, b]$:
$$(\mathcal{R}\mathbf{x})(s) = R_0(s)\mathbf{x}(s) +
\int_a^s R_1(s,\theta)\mathbf{x}(\theta)\,d\theta +
\int_s^b R_2(s,\theta)\mathbf{x}(\theta)\,d\theta.$$ -/
noncomputable def threePIAction {n₁ n₂ : ℕ} (a b : ℝ) (R : ThreePIParam n₁ n₂)
    (fx : ℝ → (Fin n₁ → ℝ)) (s : ℝ) : Fin n₂ → ℝ :=
  (evalPolyMatrix R.R₀ s).mulVec (fx s) +
    (fun i ↦ ∫ θ in a..s, ((evalBivarPolyMatrix R.R₁ s θ).mulVec (fx θ)) i) +
    (fun i ↦ ∫ θ in s..b, ((evalBivarPolyMatrix R.R₂ s θ).mulVec (fx θ)) i)

theorem threePIAction_def {n₁ n₂ : ℕ} (a b : ℝ) (R : ThreePIParam n₁ n₂)
    (fx : ℝ → (Fin n₁ → ℝ)) (s : ℝ) :
    threePIAction a b R fx s =
      (evalPolyMatrix R.R₀ s).mulVec (fx s) +
        (fun i ↦ ∫ θ in a..s, ((evalBivarPolyMatrix R.R₁ s θ).mulVec (fx θ)) i) +
        (fun i ↦ ∫ θ in s..b, ((evalBivarPolyMatrix R.R₂ s θ).mulVec (fx θ)) i) := by rfl

/-- **Definition 1 (`revised.tex:164-183`)**: Parameterization of a **4-PI operator**
$$\mathcal{P} =
\left[\begin{array}{c|c} P & Q_1 \\ \hline Q_2 & \{R_0, R_1, R_2\} \end{array}\right]$$
mapping $\mathbb{R}L_2^{m_1, n_1}[a,b] \to \mathbb{R}L_2^{m_2, n_2}[a,b]$, with matrix
$P \in \mathbb{R}^{m_2 \times m_1}$, polynomial matrices
$Q_1(s) \in \mathbb{R}^{m_2 \times n_1}[s]$ and $Q_2(s) \in \mathbb{R}^{n_2 \times m_1}[s]$, and
3-PI kernel tuple $\{R_0, R_1, R_2\} \in \mathbb{R}^{n_2 \times n_1}$. -/
@[ext]
structure FourPIParam (m₁ n₁ m₂ n₂ : ℕ) where
  /-- Finite-dimensional block matrix $P \in \mathbb{R}^{m_2 \times m_1}$. -/
  P : Matrix (Fin m₂) (Fin m₁) ℝ
  /-- Distributed-to-finite integral kernel
  $Q_1(\theta) \in \mathbb{R}^{m_2 \times n_1}[\theta]$. -/
  Q₁ : Matrix (Fin m₂) (Fin n₁) (Polynomial ℝ)
  /-- Finite-to-distributed multiplier kernel $Q_2(s) \in \mathbb{R}^{n_2 \times m_1}[s]$. -/
  Q₂ : Matrix (Fin n₂) (Fin m₁) (Polynomial ℝ)
  /-- Distributed 3-PI block $\{R_0, R_1, R_2\}$. -/
  R : ThreePIParam n₁ n₂

namespace FourPIParam

noncomputable instance (m₁ n₁ m₂ n₂ : ℕ) : Zero (FourPIParam m₁ n₁ m₂ n₂) :=
  ⟨⟨0, 0, 0, 0⟩⟩

noncomputable instance (m₁ n₁ m₂ n₂ : ℕ) : Add (FourPIParam m₁ n₁ m₂ n₂) :=
  ⟨fun A B ↦ ⟨A.P + B.P, A.Q₁ + B.Q₁, A.Q₂ + B.Q₂, A.R + B.R⟩⟩

noncomputable instance (m₁ n₁ m₂ n₂ : ℕ) : SMul ℝ (FourPIParam m₁ n₁ m₂ n₂) :=
  ⟨fun c A ↦ ⟨c • A.P, c • A.Q₁, c • A.Q₂, c • A.R⟩⟩

@[simp] theorem zero_P (m₁ n₁ m₂ n₂ : ℕ) : (0 : FourPIParam m₁ n₁ m₂ n₂).P = 0 := by rfl
@[simp] theorem zero_Q₁ (m₁ n₁ m₂ n₂ : ℕ) : (0 : FourPIParam m₁ n₁ m₂ n₂).Q₁ = 0 := by rfl
@[simp] theorem zero_Q₂ (m₁ n₁ m₂ n₂ : ℕ) : (0 : FourPIParam m₁ n₁ m₂ n₂).Q₂ = 0 := by rfl
@[simp] theorem zero_R (m₁ n₁ m₂ n₂ : ℕ) : (0 : FourPIParam m₁ n₁ m₂ n₂).R = 0 := by rfl

@[simp]
theorem add_P {m₁ n₁ m₂ n₂ : ℕ} (A B : FourPIParam m₁ n₁ m₂ n₂) : (A + B).P = A.P + B.P := by rfl
@[simp]
theorem add_Q₁ {m₁ n₁ m₂ n₂ : ℕ} (A B : FourPIParam m₁ n₁ m₂ n₂) :
    (A + B).Q₁ = A.Q₁ + B.Q₁ := by rfl
@[simp]
theorem add_Q₂ {m₁ n₁ m₂ n₂ : ℕ} (A B : FourPIParam m₁ n₁ m₂ n₂) :
    (A + B).Q₂ = A.Q₂ + B.Q₂ := by rfl
@[simp]
theorem add_R {m₁ n₁ m₂ n₂ : ℕ} (A B : FourPIParam m₁ n₁ m₂ n₂) : (A + B).R = A.R + B.R := by rfl

/-- Formal adjoint parameter tuple
$$\mathcal{P}^* =
\left[\begin{array}{c|c} P^\top & Q_2^\top \\ \hline Q_1^\top & \mathcal{R}^* \end{array}\right]$$
of a 4-PI operator (`revised.tex:150, 186`). -/
noncomputable def adjoint {m₁ n₁ m₂ n₂ : ℕ} (K : FourPIParam m₁ n₁ m₂ n₂) :
    FourPIParam m₂ n₂ m₁ n₁ where
  P := K.P.transpose
  Q₁ := K.Q₂.transpose
  Q₂ := K.Q₁.transpose
  R := K.R.adjoint

theorem adjoint_def {m₁ n₁ m₂ n₂ : ℕ} (K : FourPIParam m₁ n₁ m₂ n₂) :
    K.adjoint = ⟨K.P.transpose, K.Q₂.transpose, K.Q₁.transpose, K.R.adjoint⟩ := by rfl

@[simp]
theorem adjoint_adjoint {m₁ n₁ m₂ n₂ : ℕ} (K : FourPIParam m₁ n₁ m₂ n₂) :
    K.adjoint.adjoint = K := by
  ext <;> simp [adjoint]

@[simp]
theorem adjoint_zero (m₁ n₁ m₂ n₂ : ℕ) :
    (0 : FourPIParam m₁ n₁ m₂ n₂).adjoint = 0 := by
  refine FourPIParam.ext ?_ ?_ ?_ ?_ <;> simp [adjoint]

@[simp]
theorem adjoint_add {m₁ n₁ m₂ n₂ : ℕ} (A B : FourPIParam m₁ n₁ m₂ n₂) :
    (A + B).adjoint = A.adjoint + B.adjoint := by
  refine FourPIParam.ext ?_ ?_ ?_ ?_ <;> simp [adjoint]

end FourPIParam

/-- Construct a bounded 4-PI block operator on $\mathbb{R}L_2^{m_1, n_1}[a,b] \to
\mathbb{R}L_2^{m_2, n_2}[a,b]$ from its four block components
$\left[\begin{array}{c|c} P & Q_1 \\ \hline Q_2 & \mathcal{R} \end{array}\right]$. -/
noncomputable def fourPIBlockCLM {a b : ℝ} {m₁ n₁ m₂ n₂ : ℕ}
    (P : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₁ : SpatialL2 a b n₁ →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] SpatialL2 a b n₂)
    (R : SpatialL2 a b n₁ →L[ℝ] SpatialL2 a b n₂) :
    RL2 a b m₁ n₁ →L[ℝ] RL2 a b m₂ n₂ :=
  blockOp P Q₁ Q₂ R

theorem fourPIBlockCLM_def {a b : ℝ} {m₁ n₁ m₂ n₂ : ℕ}
    (P : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₁ : SpatialL2 a b n₁ →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] SpatialL2 a b n₂)
    (R : SpatialL2 a b n₁ →L[ℝ] SpatialL2 a b n₂) :
    fourPIBlockCLM P Q₁ Q₂ R = blockOp P Q₁ Q₂ R := by rfl

@[simp]
theorem adjoint_fourPIBlockCLM {a b : ℝ} {m₁ n₁ m₂ n₂ : ℕ}
    (P : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₁ : SpatialL2 a b n₁ →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] SpatialL2 a b n₂)
    (R : SpatialL2 a b n₁ →L[ℝ] SpatialL2 a b n₂) :
    (fourPIBlockCLM P Q₁ Q₂ R).adjoint =
      fourPIBlockCLM P.adjoint Q₂.adjoint Q₁.adjoint R.adjoint := by
  exact adjoint_blockOp P Q₁ Q₂ R

@[simp]
theorem fourPIBlockCLM_comp {a b : ℝ} {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (P₁ : EuclideanSpace ℝ (Fin m₂) →L[ℝ] EuclideanSpace ℝ (Fin m₃))
    (Q₁₁ : SpatialL2 a b n₂ →L[ℝ] EuclideanSpace ℝ (Fin m₃))
    (Q₁₂ : EuclideanSpace ℝ (Fin m₂) →L[ℝ] SpatialL2 a b n₃)
    (R₁ : SpatialL2 a b n₂ →L[ℝ] SpatialL2 a b n₃)
    (P₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₂₁ : SpatialL2 a b n₁ →L[ℝ] EuclideanSpace ℝ (Fin m₂))
    (Q₂₂ : EuclideanSpace ℝ (Fin m₁) →L[ℝ] SpatialL2 a b n₂)
    (R₂ : SpatialL2 a b n₁ →L[ℝ] SpatialL2 a b n₂) :
    fourPIBlockCLM P₁ Q₁₁ Q₁₂ R₁ ∘L fourPIBlockCLM P₂ Q₂₁ Q₂₂ R₂ =
      fourPIBlockCLM (P₁ ∘L P₂ + Q₁₁ ∘L Q₂₂) (P₁ ∘L Q₂₁ + Q₁₁ ∘L R₂)
        (Q₁₂ ∘L P₂ + R₁ ∘L Q₂₂) (Q₁₂ ∘L Q₂₁ + R₁ ∘L R₂) := by
  exact blockOp_comp_blockOp P₁ Q₁₁ Q₁₂ R₁ P₂ Q₂₁ Q₂₂ R₂

/-- Concrete action Eq. (1)–(2) (`revised.tex:166-175`) of a 4-PI parameter tuple
$\mathcal{P} = \left[\begin{array}{c|c} P & Q_1 \\ \hline Q_2 & \{R_i\} \end{array}\right]$ on a
pair $(x, \mathbf{x})$ consisting of $x \in \mathbb{R}^{m_1}$ and a spatial function
$\mathbf{x} : \mathbb{R} \to \mathbb{R}^{n_1}$:
$$\left(\mathcal{P}\begin{bmatrix} x \\ \mathbf{x} \end{bmatrix}\right)(s) =
\begin{bmatrix}
  P x + \int_a^b Q_1(\theta)\mathbf{x}(\theta)\,d\theta \\
  Q_2(s) x + (\mathcal{R}\mathbf{x})(s)
\end{bmatrix}.$$ -/
noncomputable def fourPIAction {m₁ n₁ m₂ n₂ : ℕ} (a b : ℝ) (K : FourPIParam m₁ n₁ m₂ n₂)
    (x : Fin m₁ → ℝ) (fx : ℝ → (Fin n₁ → ℝ)) :
    (Fin m₂ → ℝ) × (ℝ → (Fin n₂ → ℝ)) :=
  (K.P.mulVec x + fun i ↦ ∫ θ in a..b, ((evalPolyMatrix K.Q₁ θ).mulVec (fx θ)) i,
   fun s ↦ (evalPolyMatrix K.Q₂ s).mulVec x + threePIAction a b K.R fx s)

theorem fourPIAction_def {m₁ n₁ m₂ n₂ : ℕ} (a b : ℝ) (K : FourPIParam m₁ n₁ m₂ n₂)
    (x : Fin m₁ → ℝ) (fx : ℝ → (Fin n₁ → ℝ)) :
    fourPIAction a b K x fx =
      (K.P.mulVec x + fun i ↦ ∫ θ in a..b, ((evalPolyMatrix K.Q₁ θ).mulVec (fx θ)) i,
       fun s ↦ (evalPolyMatrix K.Q₂ s).mulVec x + threePIAction a b K.R fx s) := by rfl

@[simp]
theorem fourPIAction_fst {m₁ n₁ m₂ n₂ : ℕ} (a b : ℝ) (K : FourPIParam m₁ n₁ m₂ n₂)
    (x : Fin m₁ → ℝ) (fx : ℝ → (Fin n₁ → ℝ)) :
    (fourPIAction a b K x fx).1 =
      K.P.mulVec x + fun i ↦ ∫ θ in a..b, ((evalPolyMatrix K.Q₁ θ).mulVec (fx θ)) i := by rfl

@[simp]
theorem fourPIAction_snd {m₁ n₁ m₂ n₂ : ℕ} (a b : ℝ) (K : FourPIParam m₁ n₁ m₂ n₂)
    (x : Fin m₁ → ℝ) (fx : ℝ → (Fin n₁ → ℝ)) (s : ℝ) :
    (fourPIAction a b K x fx).2 s =
      (evalPolyMatrix K.Q₂ s).mulVec x + threePIAction a b K.R fx s := by rfl

/-- The Volterra transport integral operator
$(\mathcal{T}\mathbf{x})(s) = \int_0^s \mathbf{x}(\zeta)\,d\zeta$ from the Section II-B transport
equation example (`revised.tex:201`). -/
noncomputable def transportVolterraAction (fx : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ ζ in (0 : ℝ)..s, fx ζ

theorem transportVolterraAction_def (fx : ℝ → ℝ) (s : ℝ) :
    transportVolterraAction fx s = ∫ ζ in (0 : ℝ)..s, fx ζ := by rfl

@[simp]
theorem transportVolterraAction_zero (fx : ℝ → ℝ) :
    transportVolterraAction fx 0 = 0 := by
  simp [transportVolterraAction]

/-- Fundamental Theorem of Calculus for the Section II-B transport PIE representation
(`revised.tex:201`): if $v(s) = \int_0^s \mathbf{x}(\zeta)\,d\zeta = (\mathcal{T}\mathbf{x})(s)$
for a continuous profile $\mathbf{x}$, then $v(0) = 0$ and $\partial_s v(s) = \mathbf{x}(s)$. -/
theorem hasDerivAt_transportVolterraAction {fx : ℝ → ℝ} (hfx : Continuous fx) (s : ℝ) :
    HasDerivAt (transportVolterraAction fx) (fx s) s :=
  intervalIntegral.integral_hasDerivAt_right (hfx.intervalIntegrable 0 s)
    (hfx.stronglyMeasurableAtFilter volume (nhds s)) hfx.continuousAt

/-! ## 3. The Class of Partial Integral Equations (Definition 2, `revised.tex:190-198`) -/

/-- **Definition 2 (`revised.tex:190-198`)**: A Partial Integral Equation (PIE)
system parameterized by bounded linear operators
$\{\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D}\}$ between real Hilbert spaces:
* state space $H$ (canonically $\mathbb{R}L_2^{m,n}[a,b]$),
* disturbance input space $W$ (canonically $\mathbb{R}^{n_w}$),
* regulated output space $Z$ (canonically $\mathbb{R}^{n_z}$). -/
@[ext]
structure PIESystem (H W Z : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  /-- Differential state operator $\mathcal{T} : H \toL[\mathbb{R}] H$. -/
  T : H →L[ℝ] H
  /-- State dynamics operator $\mathcal{A} : H \toL[\mathbb{R}] H$. -/
  A : H →L[ℝ] H
  /-- Input operator $\mathcal{B} : W \toL[\mathbb{R}] H$. -/
  B : W →L[ℝ] H
  /-- Output operator $\mathcal{C} : H \toL[\mathbb{R}] Z$. -/
  C : H →L[ℝ] Z
  /-- Feedthrough operator $\mathcal{D} : W \toL[\mathbb{R}] Z$. -/
  D : W →L[ℝ] Z

/-- **Definition 2 (`revised.tex:190-198`, Eq. (3) `\label{eq:PIE}`)**: A state-output pair
$(\mathbf{x}, z)$ with disturbance $w : \mathbb{R} \to W$ and initial condition $x_0 \in H$ is
governed by the PIE system $(\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}, \mathcal{D})$ if
for all $t \ge 0$:
$$\partial_t (\mathcal{T}\mathbf{x})(t) = \mathcal{A}\mathbf{x}(t) + \mathcal{B}w(t), \quad
(\mathcal{T}\mathbf{x})(0) = x_0, \quad
z(t) = \mathcal{C}\mathbf{x}(t) + \mathcal{D}w(t).$$ -/
def SatisfiesPIE {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : PIESystem H W Z) (x₀ : H) (w : ℝ → W) (x : ℝ → H) (z : ℝ → Z) : Prop :=
  sys.T (x 0) = x₀ ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t) + sys.B (w t)) t) ∧
    (∀ t : ℝ, 0 ≤ t → z t = sys.C (x t) + sys.D (w t))

@[simp]
theorem satisfiesPIE_iff {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : PIESystem H W Z) (x₀ : H) (w : ℝ → W) (x : ℝ → H) (z : ℝ → Z) :
    SatisfiesPIE sys x₀ w x z ↔
      sys.T (x 0) = x₀ ∧
        (∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s ↦ sys.T (x s)) (sys.A (x t) + sys.B (w t)) t) ∧
        (∀ t : ℝ, 0 ≤ t → z t = sys.C (x t) + sys.D (w t)) := Iff.rfl

theorem satisfiesPIE_zero {H W Z : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (sys : PIESystem H W Z) :
    SatisfiesPIE sys 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨by simp, fun t _ ↦ ?_, fun t _ ↦ by simp⟩
  simpa using hasDerivAt_const t (0 : H)

/-! ## 4. The Class of Second-Order PDEs in 1D (Section II-C, Eq. (4), `revised.tex:206-230`) -/

/-- Canonical first-order Sobolev space $W_{2,1}(a, b) = H^1(a, b)$ of real-valued functions on
$(a, b)$ with square-integrable weak first derivative (`revised.tex:227-229`). -/
abbrev IntervalH1 (a b : ℝ) : Type :=
  TauCeti.W1p MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2

/-- Product first-order Sobolev space $W_{2,1}^n[a, b] = (H^1(a, b))^n$ (`revised.tex:227`). -/
abbrev SpatialH1 (a b : ℝ) (n : ℕ) : Type :=
  Fin n → IntervalH1 a b

/-- Canonical second-order Sobolev space $W_{2,2}(a, b) = H^2(a, b)$ of real-valued functions on
$(a, b)$ with square-integrable weak derivatives up to order $2$ (`revised.tex:227-229`). -/
abbrev IntervalH2 (a b : ℝ) : Type :=
  TauCeti.Wkp MeasureTheory.volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 2

/-- Product second-order Sobolev space $W_{2,2}^n[a, b] = (H^2(a, b))^n$ (`revised.tex:227`). -/
abbrev SpatialH2 (a b : ℝ) (n : ℕ) : Type :=
  Fin n → IntervalH2 a b

/-- State profile $\mathbf{x} = (\mathbf{x}_1, \mathbf{x}_2, \mathbf{x}_3) \in
L_2^{n_1}[a,b] \times W_{2,1}^{n_2}[a,b] \times W_{2,2}^{n_3}[a,b]$ of the second-order 1D PDE
class in Section II-C (`revised.tex:209, 227-229`). -/
@[ext]
structure SecondOrderPDEState (a b : ℝ) (n₁ n₂ n₃ : ℕ) where
  /-- Order-0 state component $\mathbf{x}_1 \in L_2^{n_1}[a, b]$. -/
  x₁ : SpatialL2 a b n₁
  /-- Order-1 state component $\mathbf{x}_2 \in W_{2,1}^{n_2}[a, b]$. -/
  x₂ : SpatialH1 a b n₂
  /-- Order-2 state component $\mathbf{x}_3 \in W_{2,2}^{n_3}[a, b]$. -/
  x₃ : SpatialH2 a b n₃

/-- The boundary/core state vector $\mathbf{x}_c(s) = [\mathbf{x}_2(s), \mathbf{x}_3(s),
\partial_s \mathbf{x}_3(s)]^\top$ evaluated via the canonical continuous Sobolev representatives on
$[a, b]$ (`revised.tex:214-215`). -/
noncomputable def pdeCoreState {a b : ℝ} (hab : a < b) {n₁ n₂ n₃ : ℕ}
    (x : SecondOrderPDEState a b n₁ n₂ n₃) (s : Set.Icc a b) :
    (Fin n₂ → ℝ) × (Fin n₃ → ℝ) × (Fin n₃ → ℝ) :=
  (fun i ↦ TauCeti.W1p.intervalRepresentativeL hab (x.x₂ i) s,
   fun i ↦ TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (x.x₃ i)) s,
   fun i ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab (x.x₃ i) s)

theorem pdeCoreState_apply {a b : ℝ} (hab : a < b) {n₁ n₂ n₃ : ℕ}
    (x : SecondOrderPDEState a b n₁ n₂ n₃) (s : Set.Icc a b) :
    pdeCoreState hab x s =
      (fun i ↦ TauCeti.W1p.intervalRepresentativeL hab (x.x₂ i) s,
       fun i ↦ TauCeti.W1p.intervalRepresentativeL hab (TauCeti.Wkp.lowerOrder 1 (x.x₃ i)) s,
       fun i ↦ TauCeti.Wkp.derivIntervalRepresentativeL hab (x.x₃ i) s) := by rfl

/-- Endpoint trace identification for `pdeCoreState` at the left endpoint $s = a$. -/
theorem pdeCoreState_left {a b : ℝ} (hab : a < b) {n₁ n₂ n₃ : ℕ}
    (x : SecondOrderPDEState a b n₁ n₂ n₃) :
    pdeCoreState hab x ⟨a, Set.left_mem_Icc.mpr hab.le⟩ =
      (fun i ↦ TauCeti.W1p.intervalRepresentativeL hab (x.x₂ i)
          ⟨a, Set.left_mem_Icc.mpr hab.le⟩,
       fun i ↦ Sobolev.traceLeft0L hab (x.x₃ i),
       fun i ↦ Sobolev.traceLeft1L hab (x.x₃ i)) := by
  rw [pdeCoreState_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · exact (Sobolev.traceLeft0L_apply hab (x.x₃ i)).symm
  · exact (Sobolev.traceLeft1L_apply hab (x.x₃ i)).symm

/-- Endpoint trace identification for `pdeCoreState` at the right endpoint $s = b$. -/
theorem pdeCoreState_right {a b : ℝ} (hab : a < b) {n₁ n₂ n₃ : ℕ}
    (x : SecondOrderPDEState a b n₁ n₂ n₃) :
    pdeCoreState hab x ⟨b, Set.right_mem_Icc.mpr hab.le⟩ =
      (fun i ↦ TauCeti.W1p.intervalRepresentativeL hab (x.x₂ i)
          ⟨b, Set.right_mem_Icc.mpr hab.le⟩,
       fun i ↦ Sobolev.traceRight0L hab (x.x₃ i),
       fun i ↦ Sobolev.traceRight1L hab (x.x₃ i)) := by
  rw [pdeCoreState_apply]
  refine Prod.ext rfl (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
  · exact (Sobolev.traceRight0L_apply hab (x.x₃ i)).symm
  · exact (Sobolev.traceRight1L_apply hab (x.x₃ i)).symm

/-- Parameterization of the second-order 1D PDE class in Eq. (4) (`\label{eq:PDE}`,
`revised.tex:210-229`) on $s \in [a, b]$ with $a < b$. -/
structure SecondOrderPDESystem (n₁ n₂ n₃ n_w n_u n_z n_b : ℕ) where
  /-- Left endpoint $a$ of the spatial domain $[a, b]$. -/
  a : ℝ
  /-- Right endpoint $b$ of the spatial domain $[a, b]$. -/
  b : ℝ
  /-- Strict ordering $a < b$ ensuring a non-degenerate spatial interval $[a, b]$. -/
  hab : a < b
  /-- Zeroth-order spatial multiplier $A_0(s)$. -/
  A₀ : ℝ → ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ)) →
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ))
  /-- First-order spatial multiplier $A_1(s)$ on
  $[\partial_s \mathbf{x}_2, \partial_s \mathbf{x}_3]^\top$. -/
  A₁ : ℝ → ((Fin n₂ → ℝ) × (Fin n₃ → ℝ)) →
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ))
  /-- Second-order spatial multiplier $A_2(s)$ acting on $\partial_s^2 \mathbf{x}_3$. -/
  A₂ : ℝ → (Fin n₃ → ℝ) → ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ))
  /-- Disturbance input profile $B_{21}(s)$. -/
  B₂₁ : ℝ → (Fin n_w → ℝ) → ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ))
  /-- Control input profile $B_{22}(s)$. -/
  B₂₂ : ℝ → (Fin n_u → ℝ) → ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ))
  /-- Boundary output matrix $C_{10}$ acting on $[\mathbf{x}_c(a), \mathbf{x}_c(b)]^\top$. -/
  C₁₀ : (((Fin n₂ → ℝ) × (Fin n₃ → ℝ) × (Fin n₃ → ℝ)) ×
    ((Fin n₂ → ℝ) × (Fin n₃ → ℝ) × (Fin n₃ → ℝ))) → (Fin n_z → ℝ)
  /-- Distributed state output multiplier $C_a(s)$. -/
  C_a : ℝ → ((Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ)) → (Fin n_z → ℝ)
  /-- Distributed derivative output multiplier $C_b(s)$. -/
  C_b : ℝ → ((Fin n₂ → ℝ) × (Fin n₃ → ℝ)) → (Fin n_z → ℝ)
  /-- Disturbance feedthrough $D_{11}$. -/
  D₁₁ : (Fin n_w → ℝ) → (Fin n_z → ℝ)
  /-- Control feedthrough $D_{12}$. -/
  D₁₂ : (Fin n_u → ℝ) → (Fin n_z → ℝ)
  /-- Boundary condition operator $B$ enforcing $B[\mathbf{x}_c(a), \mathbf{x}_c(b)]^\top = 0$
  (`revised.tex:227-228`). -/
  boundaryOp : (((Fin n₂ → ℝ) × (Fin n₃ → ℝ) × (Fin n₃ → ℝ)) ×
    ((Fin n₂ → ℝ) × (Fin n₃ → ℝ) × (Fin n₃ → ℝ))) → (Fin n_b → ℝ)

/-- Spatial differential operator
$(\mathcal{A}_p \mathbf{x})(s) = A_0(s)\mathbf{x}(s) +
A_1(s)[\partial_s \mathbf{x}_2(s), \partial_s \mathbf{x}_3(s)]^\top +
A_2(s)\partial_s^2 \mathbf{x}_3(s)$ from Section II-C (`revised.tex:218-220`), evaluated using the
canonical continuous Sobolev representatives and weak derivatives. -/
noncomputable def pdeSpatialOp {n₁ n₂ n₃ n_w n_u n_z n_b : ℕ}
    (pde : SecondOrderPDESystem n₁ n₂ n₃ n_w n_u n_z n_b)
    (x : SecondOrderPDEState pde.a pde.b n₁ n₂ n₃) (s : ℝ) :
    (Fin n₁ → ℝ) × (Fin n₂ → ℝ) × (Fin n₃ → ℝ) :=
  let sIcc : Set.Icc pde.a pde.b := Set.projIcc pde.a pde.b pde.hab.le s
  pde.A₀ s
    (fun i ↦ x.x₁ s i,
     fun i ↦ TauCeti.W1p.intervalRepresentativeL pde.hab (x.x₂ i) sIcc,
     fun i ↦ TauCeti.W1p.intervalRepresentativeL pde.hab (TauCeti.Wkp.lowerOrder 1 (x.x₃ i)) sIcc) +
    pde.A₁ s
      (fun i ↦ (TauCeti.W1p.gradient (x.x₂ i) : ℝ → ℝ) s,
       fun i ↦ TauCeti.Wkp.derivIntervalRepresentativeL pde.hab (x.x₃ i) sIcc) +
    pde.A₂ s (fun i ↦ (Sobolev.secondDerivLp pde.a pde.b 2 (x.x₃ i) : ℝ → ℝ) s)

theorem pdeSpatialOp_apply {n₁ n₂ n₃ n_w n_u n_z n_b : ℕ}
    (pde : SecondOrderPDESystem n₁ n₂ n₃ n_w n_u n_z n_b)
    (x : SecondOrderPDEState pde.a pde.b n₁ n₂ n₃) (s : ℝ) :
    pdeSpatialOp pde x s =
      let sIcc : Set.Icc pde.a pde.b := Set.projIcc pde.a pde.b pde.hab.le s
      pde.A₀ s
        (fun i ↦ x.x₁ s i,
         fun i ↦ TauCeti.W1p.intervalRepresentativeL pde.hab (x.x₂ i) sIcc,
         fun i ↦ TauCeti.W1p.intervalRepresentativeL pde.hab
           (TauCeti.Wkp.lowerOrder 1 (x.x₃ i)) sIcc) +
        pde.A₁ s
          (fun i ↦ (TauCeti.W1p.gradient (x.x₂ i) : ℝ → ℝ) s,
           fun i ↦ TauCeti.Wkp.derivIntervalRepresentativeL pde.hab (x.x₃ i) sIcc) +
        pde.A₂ s (fun i ↦ (Sobolev.secondDerivLp pde.a pde.b 2 (x.x₃ i) : ℝ → ℝ) s) := by rfl

/-- Regulated output operator
$(\mathcal{C}\mathbf{x}) = C_{10}[\mathbf{x}_c(a), \mathbf{x}_c(b)]^\top +
\int_a^b (C_a(s)\mathbf{x}(s) +
C_b(s)[\partial_s \mathbf{x}_2(s), \partial_s \mathbf{x}_3(s)]^\top)\,ds$
from Section II-C (`revised.tex:221-224`), evaluated on Sobolev states and weak derivatives. -/
noncomputable def pdeOutputOp {n₁ n₂ n₃ n_w n_u n_z n_b : ℕ}
    (pde : SecondOrderPDESystem n₁ n₂ n₃ n_w n_u n_z n_b)
    (x : SecondOrderPDEState pde.a pde.b n₁ n₂ n₃) : Fin n_z → ℝ :=
  pde.C₁₀
      (pdeCoreState pde.hab x ⟨pde.a, Set.left_mem_Icc.mpr pde.hab.le⟩,
       pdeCoreState pde.hab x ⟨pde.b, Set.right_mem_Icc.mpr pde.hab.le⟩) +
    fun i ↦ ∫ s in pde.a..pde.b,
      let sIcc : Set.Icc pde.a pde.b := Set.projIcc pde.a pde.b pde.hab.le s
      (pde.C_a s
          (fun j ↦ x.x₁ s j,
           fun j ↦ TauCeti.W1p.intervalRepresentativeL pde.hab (x.x₂ j) sIcc,
           fun j ↦ TauCeti.W1p.intervalRepresentativeL pde.hab
             (TauCeti.Wkp.lowerOrder 1 (x.x₃ j)) sIcc) i +
        pde.C_b s
          (fun j ↦ (TauCeti.W1p.gradient (x.x₂ j) : ℝ → ℝ) s,
           fun j ↦ TauCeti.Wkp.derivIntervalRepresentativeL pde.hab (x.x₃ j) sIcc) i)

theorem pdeOutputOp_apply {n₁ n₂ n₃ n_w n_u n_z n_b : ℕ}
    (pde : SecondOrderPDESystem n₁ n₂ n₃ n_w n_u n_z n_b)
    (x : SecondOrderPDEState pde.a pde.b n₁ n₂ n₃) :
    pdeOutputOp pde x =
      pde.C₁₀
          (pdeCoreState pde.hab x ⟨pde.a, Set.left_mem_Icc.mpr pde.hab.le⟩,
           pdeCoreState pde.hab x ⟨pde.b, Set.right_mem_Icc.mpr pde.hab.le⟩) +
        fun i ↦ ∫ s in pde.a..pde.b,
          let sIcc : Set.Icc pde.a pde.b := Set.projIcc pde.a pde.b pde.hab.le s
          (pde.C_a s
              (fun j ↦ x.x₁ s j,
               fun j ↦ TauCeti.W1p.intervalRepresentativeL pde.hab (x.x₂ j) sIcc,
               fun j ↦ TauCeti.W1p.intervalRepresentativeL pde.hab
                 (TauCeti.Wkp.lowerOrder 1 (x.x₃ j)) sIcc) i +
            pde.C_b s
              (fun j ↦ (TauCeti.W1p.gradient (x.x₂ j) : ℝ → ℝ) s,
               fun j ↦ TauCeti.Wkp.derivIntervalRepresentativeL pde.hab (x.x₃ j) sIcc) i) := by rfl

/-- Domain condition $D(\mathcal{A}_p)$ (`revised.tex:227-229`): for a state
$\mathbf{x} \in L_2^{n_1}[a,b] \times W_{2,1}^{n_2}[a,b] \times W_{2,2}^{n_3}[a,b]$, membership in
$D(\mathcal{A}_p)$ is the boundary condition $B[\mathbf{x}_c(a), \mathbf{x}_c(b)]^\top = 0$
evaluated on the continuous Sobolev endpoint traces. -/
def InPDEDomain {n₁ n₂ n₃ n_w n_u n_z n_b : ℕ}
    (pde : SecondOrderPDESystem n₁ n₂ n₃ n_w n_u n_z n_b)
    (x : SecondOrderPDEState pde.a pde.b n₁ n₂ n₃) : Prop :=
  pde.boundaryOp
    (pdeCoreState pde.hab x ⟨pde.a, Set.left_mem_Icc.mpr pde.hab.le⟩,
     pdeCoreState pde.hab x ⟨pde.b, Set.right_mem_Icc.mpr pde.hab.le⟩) = 0

@[simp]
theorem inPDEDomain_iff {n₁ n₂ n₃ n_w n_u n_z n_b : ℕ}
    (pde : SecondOrderPDESystem n₁ n₂ n₃ n_w n_u n_z n_b)
    (x : SecondOrderPDEState pde.a pde.b n₁ n₂ n₃) :
    InPDEDomain pde x ↔
      pde.boundaryOp
        (pdeCoreState pde.hab x ⟨pde.a, Set.left_mem_Icc.mpr pde.hab.le⟩,
         pdeCoreState pde.hab x ⟨pde.b, Set.right_mem_Icc.mpr pde.hab.le⟩) = 0 :=
  Iff.rfl

private lemma not_differentiableAt_of_left_right_deriv {f fL fR : ℝ → ℝ} {c mL mR : ℝ}
    (hL : ∀ t ≤ c, f t = fL t) (hR : ∀ t ≥ c, f t = fR t)
    (hdL : HasDerivAt fL mL c) (hdR : HasDerivAt fR mR c) (hne : mL ≠ mR) :
    ¬ DifferentiableAt ℝ f c := by
  intro hf
  have h1 : HasDerivWithinAt f (deriv f c) (Set.Iic c) c := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f mL (Set.Iic c) c :=
    hdL.hasDerivWithinAt.congr (fun t ht ↦ hL t ht) (hL c le_rfl)
  have hmL : deriv f c = mL := (uniqueDiffWithinAt_Iic c).eq_deriv _ h1 h2
  have h3 : HasDerivWithinAt f (deriv f c) (Set.Ici c) c := hf.hasDerivAt.hasDerivWithinAt
  have h4 : HasDerivWithinAt f mR (Set.Ici c) c :=
    hdR.hasDerivWithinAt.congr (fun t ht ↦ hR t ht) (hR c le_rfl)
  have hmR : deriv f c = mR := (uniqueDiffWithinAt_Ici c).eq_deriv _ h3 h4
  exact hne (hmL.symm.trans hmR)

/-- **Non-vacuity and genuine Sobolev regularity witness for `InPDEDomain`:** there exists a
nontrivial 1D second-order PDE system on $[0, 1]$ with nonzero $A_0$, $A_2$, and boundary operator
$B(\mathbf{x}_c(0), \mathbf{x}_c(1)) = [\mathbf{x}_2(0), \mathbf{x}_2(1), \mathbf{x}_3(0),
\partial_s\mathbf{x}_3(0)]^\top$, together with a domain state $\mathbf{x} \in D(\mathcal{A}_p)$
having $\mathbf{x}_1 \neq 0$, a genuinely non-$C^1$ hat component
$\mathbf{x}_2(s) = \frac{1}{2} - |s - \frac{1}{2}| \in H^1(0,1) \setminus C^1(0,1)$, and a
genuinely non-$C^2$ piecewise-quadratic component $\mathbf{x}_3 \in H^2(0,1) \setminus C^2(0,1)$. -/
theorem inPDEDomain_nonvacuous_nonSmoothH1 :
    ∃ pde : SecondOrderPDESystem 1 1 1 1 1 1 4,
      pde.a = 0 ∧ pde.b = 1 ∧
      (∃ s v, pde.A₀ s v ≠ 0) ∧ (∃ s v, pde.A₂ s v ≠ 0) ∧
      (∀ ca cb, pde.boundaryOp (ca, cb) = ![ca.1 0, cb.1 0, ca.2.1 0, ca.2.2 0]) ∧
      ∃ x : SecondOrderPDEState pde.a pde.b 1 1 1,
        InPDEDomain pde x ∧ x.x₁ ≠ 0 ∧
        (∀ s : Set.Icc pde.a pde.b,
          TauCeti.W1p.intervalRepresentativeL pde.hab (x.x₂ 0) s =
            1 / 2 - |s.1 - 1 / 2|) ∧
        ¬ DifferentiableAt ℝ (fun t : ℝ ↦ 1 / 2 - |t - 1 / 2|) (1 / 2) ∧
        (∀ s : Set.Icc pde.a pde.b,
          TauCeti.W1p.intervalRepresentativeL pde.hab
            (TauCeti.Wkp.lowerOrder 1 (x.x₃ 0)) s =
            if s.1 ≤ 1 / 2 then s.1 ^ 2 / 2 else s.1 / 2 - 1 / 8) ∧
        (∀ s : Set.Icc pde.a pde.b,
          TauCeti.Wkp.derivIntervalRepresentativeL pde.hab (x.x₃ 0) s =
            min s.1 (1 / 2)) ∧
        ¬ DifferentiableAt ℝ (fun t : ℝ ↦ min t (1 / 2)) (1 / 2) := by
  let pde : SecondOrderPDESystem 1 1 1 1 1 1 4 :=
    { a := 0
      b := 1
      hab := zero_lt_one
      A₀ := fun _ v ↦ v
      A₁ := fun _ _ ↦ 0
      A₂ := fun _ v ↦ (0, 0, v)
      B₂₁ := fun _ _ ↦ 0
      B₂₂ := fun _ _ ↦ 0
      C₁₀ := fun _ ↦ 0
      C_a := fun _ _ ↦ 0
      C_b := fun _ _ ↦ 0
      D₁₁ := fun _ ↦ 0
      D₁₂ := fun _ ↦ 0
      boundaryOp := fun (ca, cb) ↦ ![ca.1 0, cb.1 0, ca.2.1 0, ca.2.2 0] }
  have hfin : IsFiniteMeasure (spatialMeasure 0 1) := ⟨by simp [spatialMeasure]⟩
  let c₁ : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
  let x₁ : SpatialL2 0 1 1 := (memLp_const c₁).toLp (fun _ ↦ c₁)
  have hx₁_ne : x₁ ≠ 0 := by
    intro h0
    have hae0 : (x₁ : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[spatialMeasure 0 1] 0 := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    have hne : (ae (spatialMeasure 0 1)).NeBot :=
      ae_restrict_neBot.2 (by simp)
    obtain ⟨s, hs0, hs1⟩ := (hae0.and (memLp_const c₁).coeFn_toLp).exists
    have hc0 : c₁ = 0 := hs1.symm.trans hs0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc0
    simp [c₁] at hval
  let hat : IntervalH1 0 1 :=
    (1 / 2 : ℝ) • TauCeti.W1p.intervalHatW1p0 (a := (0 : ℝ)) (b := 1) (h := 1 / 2)
      (by norm_num) (by norm_num)
  have hhat_rep : ∀ s : Set.Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one hat s = 1 / 2 - |s.1 - 1 / 2| := by
    intro s
    dsimp only [hat]
    rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul,
      TauCeti.W1p.intervalRepresentativeL_intervalHatW1p0]
    rw [TauCeti.W1p.intervalHat_def]
    split_ifs with hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hle))]
      ring
  have hhat_nondiff : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ 1 / 2 - |t - 1 / 2|) (1 / 2) := by
    refine not_differentiableAt_of_left_right_deriv (fL := id) (fR := fun t ↦ 1 - t) (c := 1 / 2)
      (mL := 1) (mR := -1) ?_ ?_ (hasDerivAt_id (1 / 2)) ?_ (by norm_num)
    · intro t ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht)]
      dsimp only [id]; ring
    · intro t ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht)]
      ring
    · simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
  let u : ℝ → ℝ := fun s ↦ if s ≤ 1 / 2 then s ^ 2 / 2 else s / 2 - 1 / 8
  let u' : ℝ → ℝ := fun s ↦ min s (1 / 2)
  let u'' : ℝ → ℝ := fun s ↦ if s < 1 / 2 then 1 else 0
  have hu_cont : Continuous u := by
    refine Continuous.if_le ((continuous_pow 2).div_const 2)
      ((continuous_id.div_const 2).sub continuous_const) continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    norm_num
  have hu'_cont : Continuous u' := continuous_id.min continuous_const
  have hu_int : ∀ t : ℝ, (∫ r in (0 : ℝ)..t, u' r) = u t := by
    intro t
    have hI : ∀ r₁ r₂ : ℝ, r₁ ≤ r₂ → r₂ ≤ 1 / 2 →
        (∫ r in r₁..r₂, u' r) = (r₂ ^ 2 - r₁ ^ 2) / 2 := by
      intro r₁ r₂ hr₁₂ hr₂
      have hcongr : ∫ r in r₁..r₂, u' r = ∫ r in r₁..r₂, r := by
        refine intervalIntegral.integral_congr fun r hr ↦ ?_
        rw [Set.uIcc_of_le hr₁₂] at hr
        exact min_eq_left (hr.2.trans hr₂)
      have hder : ∀ r ∈ Set.uIcc r₁ r₂, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) r r := fun r _ ↦ by
        simpa using ((hasDerivAt_pow 2 r).div_const (2 : ℝ))
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (continuous_id.intervalIntegrable r₁ r₂)]
      ring
    by_cases ht : t ≤ 1 / 2
    · by_cases ht0 : 0 ≤ t
      · rw [hI 0 t ht0 ht]
        dsimp only [u]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        ring
      · have h0t : t ≤ 0 := le_of_not_ge ht0
        have hcongr : ∫ r in (0 : ℝ)..t, u' r = ∫ r in (0 : ℝ)..t, r := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_ge h0t] at hr
          exact min_eq_left (hr.2.trans (by norm_num))
        have hder : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) r r :=
          fun r _ ↦ by simpa using ((hasDerivAt_pow 2 r).div_const (2 : ℝ))
        rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hder
          (continuous_id.intervalIntegrable 0 t)]
        dsimp only [u]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
        ring
    · have hgt : 1 / 2 < t := lt_of_not_ge ht
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hu'_cont.intervalIntegrable (μ := volume) 0 (1 / 2))
        (hu'_cont.intervalIntegrable (μ := volume) (1 / 2) t)
      have hL := hI 0 (1 / 2) (by norm_num) le_rfl
      have hR : ∫ r in (1 / 2 : ℝ)..t, u' r = (t - 1 / 2) / 2 := by
        have hcongr : ∫ r in (1 / 2 : ℝ)..t, u' r = ∫ _r in (1 / 2 : ℝ)..t, (1 / 2 : ℝ) := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [Set.uIcc_of_le hgt.le] at hr
          exact min_eq_right hr.1
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hsplit, hL, hR]
      dsimp only [u]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      ring
  have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right (hu'_cont.intervalIntegrable 0 s)
      (hu'_cont.stronglyMeasurableAtFilter volume (nhds s)) hu'_cont.continuousAt
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (hu_int t).symm)
  have hd₁ : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ u u' 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      (hu_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (hu'_cont.continuousOn.locallyIntegrableOn measurableSet_Ioo) fun s _ ↦ ?_
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hu_deriv s).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hu''_meas : Measurable u'' :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hu''_memLp : MemLp u'' 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hfinIoo : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
    refine MemLp.of_bound hu''_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [u'']
    split_ifs <;> norm_num
  have hu''_int : IntegrableOn u'' (Set.Ioo (0 : ℝ) 1) volume :=
    hu''_memLp.integrable (by norm_num)
  have hd₂ : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ u' u'' 1 := by
    refine (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu''_int).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htI : IntervalIntegrable u'' volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hu''_int
    have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    by_cases hle : t ≤ 1 / 2
    · have hcongr : ∫ s in (0 : ℝ)..t, u'' s = ∫ _s in (0 : ℝ)..t, (1 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
        rw [Set.uIoc_of_le ht.1.le] at hs
        have hlt : s < 1 / 2 := lt_of_le_of_ne (hs.2.trans hle) hne
        exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      exact (min_eq_left hle).symm
    · have hgt : 1 / 2 < t := lt_of_not_ge hle
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (htI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hhalf_mem)))
        (htI.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hhalf_mem)
          (Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self ht))))
      have hL : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), u'' s = 1 / 2 := by
        have hcongr : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), u'' s =
            ∫ _s in (0 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [volume.ae_ne (1 / 2 : ℝ)] with s hne hs
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          have hlt : s < 1 / 2 := lt_of_le_of_ne hs.2 hne
          exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
      have hR : ∫ s in (1 / 2 : ℝ)..t, u'' s = 0 := by
        have hcongr : ∫ s in (1 / 2 : ℝ)..t, u'' s = ∫ _s in (1 / 2 : ℝ)..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with s hs
          rw [Set.uIoc_of_le hgt.le] at hs
          exact ite_eq_right_iff.mpr fun h ↦ absurd hs.1 (not_lt.mpr h.le)
        rw [hcongr, intervalIntegral.integral_zero]
      rw [← hsplit, hL, hR, add_zero]
      exact (min_eq_right hgt.le).symm
  have hu_memLp : MemLp u 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hu_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  have hu'_memLp : MemLp u' 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hu'_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  obtain ⟨w, hw0, hw1, -⟩ :=
    TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn hu_memLp hu'_memLp hu''_memLp hd₁ hd₂
  have hw_rep : ∀ s : Set.Icc (0 : ℝ) 1,
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.lowerOrder 1 w) s = u s.1 := by
    let wu : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ u t.1, hu_cont.continuousOn.domRestrict⟩
    have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.lowerOrder 1 w) =
        wu := by
      refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 w) wu).mpr ?_
      rw [TauCeti.Wkp.value_lowerOrder_one]
      filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht]
      change u t = u (Set.projIcc 0 1 zero_le_one t).1
      rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]
    intro s
    exact congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f s) hrep
  have hw'_rep : ∀ s : Set.Icc (0 : ℝ) 1,
      TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w s = u' s.1 := by
    let wu' : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ u' t.1, hu'_cont.continuousOn.domRestrict⟩
    have hrep : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one w = wu' := by
      rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
      refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one
        (TauCeti.Wkp.derivW1pL 0 1 2 w) wu').mpr ?_
      rw [TauCeti.Wkp.value_derivW1pL]
      filter_upwards [hw1, ae_restrict_mem measurableSet_Ioo] with t ht hmem
      rw [ht]
      change u' t = u' (Set.projIcc 0 1 zero_le_one t).1
      rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]
    intro s
    exact congrArg (fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f s) hrep
  have hu'_nondiff : ¬ DifferentiableAt ℝ (fun t : ℝ ↦ min t (1 / 2)) (1 / 2) := by
    refine not_differentiableAt_of_left_right_deriv (fL := id) (fR := fun _ ↦ 1 / 2) (c := 1 / 2)
      (mL := 1) (mR := 0) ?_ ?_ (hasDerivAt_id (1 / 2)) (hasDerivAt_const (1 / 2) (1 / 2))
      one_ne_zero
    · intro t ht; exact min_eq_left ht
    · intro t ht; exact min_eq_right ht
  let x : SecondOrderPDEState pde.a pde.b 1 1 1 :=
    { x₁ := x₁
      x₂ := fun _ ↦ hat
      x₃ := fun _ ↦ w }
  refine ⟨pde, rfl, rfl,
    ⟨0, (fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0),
      fun h ↦ one_ne_zero (congr_fun (congrArg Prod.fst h) 0)⟩,
    ⟨0, fun _ ↦ 1, fun h ↦ one_ne_zero (congr_fun (congrArg (fun z ↦ z.2.2) h) 0)⟩,
    fun _ _ ↦ rfl, x, ?_, hx₁_ne, ?_, hhat_nondiff, ?_, ?_, hu'_nondiff⟩
  · rw [inPDEDomain_iff, pdeCoreState_left, pdeCoreState_right]
    have hca1 : TauCeti.W1p.intervalRepresentativeL zero_lt_one hat
        ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 0 := by
      rw [hhat_rep]; norm_num
    have hcb1 : TauCeti.W1p.intervalRepresentativeL zero_lt_one hat
        ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 0 := by
      rw [hhat_rep]; norm_num
    have hca21 : Sobolev.traceLeft0L zero_lt_one w = 0 := by
      rw [Sobolev.traceLeft0L_apply, hw_rep]; simp [u]
    have hca22 : Sobolev.traceLeft1L zero_lt_one w = 0 := by
      rw [Sobolev.traceLeft1L_apply, hw'_rep]; simp [u']
    dsimp only [pde, x]
    rw [hca1, hcb1, hca21, hca22]
    ext k
    fin_cases k <;> rfl
  · intro s
    simpa [pde, x] using hhat_rep s
  · intro s
    simpa [pde, x, u] using hw_rep s
  · intro s
    simpa [pde, x, u'] using hw'_rep s

/-- **Anti-junk endpoint derivative trace witness:** multiplying the linear profile $s$ by
$\mathbf{1}_{[0,1]}(s)$ yields an element $u \in H^2(0, 1)$ whose value agrees a.e. on $(0, 1)$
with $s \mapsto \mathbf{1}_{[0,1]}(s) s$, and whose Sobolev endpoint traces recover the exact
one-sided values $u(0^+) = 0$, $u(1^-) = 1$ and slopes $u'(0^+) = 1$, $u'(1^-) = 1$ (whereas the
totalized classical `deriv` of the cut-off function vanishes at both endpoints). -/
theorem pdeCoreState_indicator_cutoff_deriv :
    ∃ u : IntervalH2 0 1,
      (TauCeti.Wkp.value 2 u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo 0 1)]
        (fun s ↦ if s ∈ Set.Icc (0 : ℝ) 1 then s else 0) ∧
      Sobolev.traceLeft0L zero_lt_one u = 0 ∧
      Sobolev.traceRight0L zero_lt_one u = 1 ∧
      Sobolev.traceLeft1L zero_lt_one u = 1 ∧
      Sobolev.traceRight1L zero_lt_one u = 1 := by
  have h0 : MemLp (id : ℝ → ℝ) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    continuous_id.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  have h1 : MemLp (deriv (id : ℝ → ℝ)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ deriv_id _]
    exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ))
      (Set.Icc (0 : ℝ) 1)).memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self 2
  have h2 : MemLp (iteratedDeriv 2 (id : ℝ → ℝ)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [show iteratedDeriv 2 (id : ℝ → ℝ) = 0 from by
      ext x
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      simp]
    exact MemLp.zero
  obtain ⟨u, hu0, hu1, -⟩ :=
    TauCeti.Wkp.exists_two_of_contDiffOn (a := (0 : ℝ)) (b := 1) (p := 2)
      contDiff_id.contDiffOn h0 h1 h2
  let w₀ : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ t.1, continuous_subtype_val⟩
  have hrep0 :
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (TauCeti.Wkp.lowerOrder 1 u) = w₀ := by
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one
      (TauCeti.Wkp.lowerOrder 1 u) w₀).mpr ?_
    rw [TauCeti.Wkp.value_lowerOrder_one]
    filter_upwards [hu0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    rw [ht]
    dsimp only [w₀, ContinuousMap.coe_mk, id_eq]
    rw [Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)]
  let w₁ : C(Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const (Set.Icc (0 : ℝ) 1) 1
  have hrep1 : TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u = w₁ := by
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
    refine (TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one
      (TauCeti.Wkp.derivW1pL 0 1 2 u) w₁).mpr ?_
    rw [TauCeti.Wkp.value_derivW1pL]
    filter_upwards [hu1] with t ht
    rw [ht, deriv_id]
    rfl
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hu0, ae_restrict_mem measurableSet_Ioo] with s hs hmem
    rw [hs]
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (Set.Ioo_subset_Icc_self hmem) h).symm
  · rw [Sobolev.traceLeft0L_apply, hrep0]; rfl
  · rw [Sobolev.traceRight0L_apply, hrep0]; rfl
  · rw [Sobolev.traceLeft1L_apply, hrep1]; rfl
  · rw [Sobolev.traceRight1L_apply, hrep1]; rfl

/-! ## 5. Linear PI Inequalities (LPIs) and Positive Matrix Parameterization (Section II-D) -/

/-- Section II-D Eq. (5) (`\label{eq:LPI}`, `revised.tex:236-240`): A Linear PI Inequality (LPI)
optimization problem $\min_{\mathcal{P} \in \Pi_4} f(\mathcal{P})$ subject to
$g_i(\mathcal{P}) = 0$ and $h_j(\mathcal{P}) \le 0$. -/
structure LPIProblem (Pi4 : Type*) (ι_eq ι_ineq : Type*) where
  /-- Objective functional $f(\mathcal{P})$. -/
  objective : Pi4 → ℝ
  /-- Equality constraints $g_i(\mathcal{P}) = 0$. -/
  eqConstraint : ι_eq → Pi4 → ℝ
  /-- Inequality constraints $h_j(\mathcal{P}) \le 0$. -/
  ineqConstraint : ι_ineq → Pi4 → ℝ

/-- Feasibility of a decision variable $\mathcal{P}$ for the LPI problem Eq. (5)
(`revised.tex:236-240`). -/
def LPIProblem.IsFeasible {Pi4 ι_eq ι_ineq : Type*}
    (prob : LPIProblem Pi4 ι_eq ι_ineq) (P : Pi4) : Prop :=
  (∀ i : ι_eq, prob.eqConstraint i P = 0) ∧
    (∀ j : ι_ineq, prob.ineqConstraint j P ≤ 0)

@[simp]
theorem LPIProblem.isFeasible_iff {Pi4 ι_eq ι_ineq : Type*}
    (prob : LPIProblem Pi4 ι_eq ι_ineq) (P : Pi4) :
    prob.IsFeasible P ↔
      (∀ i : ι_eq, prob.eqConstraint i P = 0) ∧
        (∀ j : ι_ineq, prob.ineqConstraint j P ≤ 0) := Iff.rfl

/-- Optimality of a decision variable $\mathcal{P}^*$ for the LPI problem Eq. (5)
(`revised.tex:236-240`). -/
def LPIProblem.IsOptimal {Pi4 ι_eq ι_ineq : Type*}
    (prob : LPIProblem Pi4 ι_eq ι_ineq) (P_star : Pi4) : Prop :=
  prob.IsFeasible P_star ∧
    ∀ P : Pi4, prob.IsFeasible P → prob.objective P_star ≤ prob.objective P

/-- The unforced PIE Lyapunov stability LPI (`revised.tex:241-243`):
$$\mathcal{P} \succ 0, \quad
\mathcal{T}^*\mathcal{P}\mathcal{A} + \mathcal{A}^*\mathcal{P}\mathcal{T} \preceq 0.$$ -/
def SatisfiesLyapunovLPI {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T A P : H →L[ℝ] H) : Prop :=
  IsStrictlyPositive P ∧
    T.adjoint ∘L P ∘L A + A.adjoint ∘L P ∘L T ≤ 0

@[simp]
theorem satisfiesLyapunovLPI_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T A P : H →L[ℝ] H) :
    SatisfiesLyapunovLPI T A P ↔
      IsStrictlyPositive P ∧
        T.adjoint ∘L P ∘L A + A.adjoint ∘L P ∘L T ≤ 0 := Iff.rfl

/-- Positive-operator Gram parameterization $\mathcal{P} = \mathcal{Z}^* P \mathcal{Z}$ from
Section II-D (`revised.tex:244-247`), mapping a positive operator $P : K \toL[\mathbb{R}] K$ on a
basis space $K$ via a 4-PI basis operator $\mathcal{Z} : H \toL[\mathbb{R}] K$ to an operator on
$H$. -/
noncomputable def gramParamOp {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Z : H →L[ℝ] K) (P : K →L[ℝ] K) : H →L[ℝ] H :=
  Z.adjoint ∘L P ∘L Z

theorem gramParamOp_def {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Z : H →L[ℝ] K) (P : K →L[ℝ] K) :
    gramParamOp Z P = Z.adjoint ∘L P ∘L Z := by rfl

@[simp]
theorem gramParamOp_apply {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Z : H →L[ℝ] K) (P : K →L[ℝ] K) (x : H) :
    gramParamOp Z P x = Z.adjoint (P (Z x)) := by rfl

theorem inner_gramParamOp {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Z : H →L[ℝ] K) (P : K →L[ℝ] K) (x y : H) :
    ⟪x, gramParamOp Z P y⟫ = ⟪Z x, P (Z y)⟫ := by
  rw [gramParamOp_apply, adjoint_inner_right]

/-- If $P \succeq 0$, then the Gram-parameterized operator
$\mathcal{P} = \mathcal{Z}^* P \mathcal{Z}$ satisfies $\mathcal{P} \succeq 0$
(`revised.tex:244`). -/
theorem gramParamOp_nonneg {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Z : H →L[ℝ] K) {P : K →L[ℝ] K} (hP : 0 ≤ P) :
    0 ≤ gramParamOp Z P := by
  rw [gramParamOp_def, nonneg_iff_isPositive]
  exact (nonneg_iff_isPositive.mp hP).adjoint_conj Z

/-- If $P \succ 0$ and the basis operator $\mathcal{Z} : H \toL[\mathbb{R}] K$ is coercive
($\exists c > 0, \forall x, c \|x\|^2 \le \|\mathcal{Z} x\|^2$), then
$\mathcal{P} = \mathcal{Z}^* P \mathcal{Z} \succ 0$ (`revised.tex:244`). -/
theorem isStrictlyPositive_gramParamOp {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (Z : H →L[ℝ] K) {P : K →L[ℝ] K} (hP : IsStrictlyPositive P)
    {c : ℝ} (hc : 0 < c) (hZ : ∀ x : H, c * ‖x‖ ^ 2 ≤ ‖Z x‖ ^ 2) :
    IsStrictlyPositive (gramParamOp Z P) := by
  obtain ⟨_, α, hα, hPcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hP
  have hZPsa : IsSelfAdjoint (gramParamOp Z P) :=
    (nonneg_iff_isPositive.mp (gramParamOp_nonneg Z hP.nonneg)).isSelfAdjoint
  refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hZPsa, α * c, mul_pos hα hc, fun x ↦ ?_⟩
  change α * c * ‖x‖ ^ 2 ≤ ⟪x, gramParamOp Z P x⟫
  rw [inner_gramParamOp]
  calc α * c * ‖x‖ ^ 2 = α * (c * ‖x‖ ^ 2) := by ring
    _ ≤ α * ‖Z x‖ ^ 2 := mul_le_mul_of_nonneg_left (hZ x) hα.le
    _ ≤ ⟪Z x, P (Z x)⟫ := hPcoer (Z x)

/-- Section II-D (`revised.tex:244-248`): If $\mathcal{P} = \mathcal{Z}^* P \mathcal{Z}$ with
$P \succ 0$ on a coercive basis $\mathcal{Z}$ and
$$\mathcal{T}^*\mathcal{Z}^* P \mathcal{Z}\mathcal{A} +
  \mathcal{A}^*\mathcal{Z}^* P \mathcal{Z}\mathcal{T} = -\mathcal{Z}_d^* Q \mathcal{Z}_d$$
for some $Q \succeq 0$ and basis $\mathcal{Z}_d$, then $\mathcal{P}$ satisfies the Lyapunov
stability LPI $\mathcal{P} \succ 0$ and
$\mathcal{T}^*\mathcal{P}\mathcal{A} + \mathcal{A}^*\mathcal{P}\mathcal{T} \preceq 0$. -/
theorem satisfiesLyapunovLPI_of_gramFactorization {H K Kd : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    [NormedAddCommGroup Kd] [InnerProductSpace ℝ Kd] [CompleteSpace Kd]
    (T A : H →L[ℝ] H) (Z : H →L[ℝ] K) (Zd : H →L[ℝ] Kd)
    {P : K →L[ℝ] K} {Q : Kd →L[ℝ] Kd}
    (hP : IsStrictlyPositive P) {c : ℝ} (hc : 0 < c)
    (hZ : ∀ x : H, c * ‖x‖ ^ 2 ≤ ‖Z x‖ ^ 2) (hQ : 0 ≤ Q)
    (hEq : T.adjoint ∘L gramParamOp Z P ∘L A + A.adjoint ∘L gramParamOp Z P ∘L T =
      -gramParamOp Zd Q) :
    SatisfiesLyapunovLPI T A (gramParamOp Z P) := by
  refine ⟨isStrictlyPositive_gramParamOp Z hP hc hZ, ?_⟩
  rw [hEq, neg_nonpos]
  exact gramParamOp_nonneg Zd hQ

end Papers.arxiv_2604_03399
