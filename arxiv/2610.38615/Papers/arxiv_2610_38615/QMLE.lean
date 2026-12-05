module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natsuki Kurita, Hiroshi Kori, "Diagnosing
   parameter unidentifiability in stochastic dynamics with an application to flocking models",
   arXiv:2610.38615 (v1), https://arxiv.org/abs/2610.38615. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.DerivativeTest
public import TauCeti.Analysis.Calculus.SecondDerivative

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Quasi-Maximum Likelihood Estimation, Log-Hessian, and Relative Error

This module formalizes the quasi-maximum likelihood estimation (QMLE) framework, the raw and
log-transformed loss Hessians, and the worst relative estimation error from
`main_arxiv.tex` (arXiv:2610.38615v1).

## Main declarations

* `Papers.«arxiv-2610.38615».positiveOrthant`, `Papers.«arxiv-2610.38615».isOpen_positiveOrthant`:
  the open positive orthant $\mathbb{R}_{>0}^{d_p} \subset \mathbb{R}^{d_p}$.
* `Papers.«arxiv-2610.38615».paramExp`, `Papers.«arxiv-2610.38615».paramLog`,
  `Papers.«arxiv-2610.38615».contDiff_paramExp`, `Papers.«arxiv-2610.38615».contDiffOn_paramLog`:
  smooth coordinatewise exponential and logarithmic parameterizations between $\mathbb{R}^{d_p}$
  and $\mathbb{R}_{>0}^{d_p}$.
* `Papers.«arxiv-2610.38615».paramDiag`, `Papers.«arxiv-2610.38615».isSymm_paramDiag`:
  the diagonal scaling matrix $D(\boldsymbol{p}) = \mathrm{diag}(\boldsymbol{p})$.
* `Papers.«arxiv-2610.38615».IsSdeRegular`: regularity assumptions on the drift and diffusion
  coefficients over an open positive parameter domain $\mathcal{P} \subseteq \mathbb{R}_{>0}^{d_p}$.
* `Papers.«arxiv-2610.38615».qmleResidual`, `Papers.«arxiv-2610.38615».contrastTerm`,
  `Papers.«arxiv-2610.38615».contrastLoss`, `Papers.«arxiv-2610.38615».logContrastLoss`:
  Euler--Maruyama residual $F_{i,n}(\boldsymbol{p})$, negative Gaussian log-likelihood contrast
  loss $\mathcal{L}_t(\boldsymbol{p})$, and log-parameterized loss
  $\mathcal{L}_t(\exp(\boldsymbol{q}))$.
* `Papers.«arxiv-2610.38615».contrastGrad`, `Papers.«arxiv-2610.38615».rawHessian`,
  `Papers.«arxiv-2610.38615».logHessian`, `Papers.«arxiv-2610.38615».rawHessian_isSymm`,
  `Papers.«arxiv-2610.38615».paramPart_contrastLoss_eq_contrastGrad`,
  `Papers.«arxiv-2610.38615».paramPart2_contrastLoss_eq_rawHessian`:
  explicit gradient $\nabla_{\boldsymbol{p}}\mathcal{L}_t$, explicit raw Hessian
  $\tilde{\mathcal{H}}_t$, symmetry, and identification with first and second coordinate
  derivatives.
* `Papers.«arxiv-2610.38615».logHessian_eq_chain_rule`,
  `Papers.«arxiv-2610.38615».logHessian_isSymm`,
  `Papers.«arxiv-2610.38615».logHessian_posSemidef_of_stationary_psd`,
  `Papers.«arxiv-2610.38615».logHessian_posSemidef_of_isLocalMin`:
  the log-Hessian transformation law
  $\mathcal{H}_t(\boldsymbol{q}) = D(\boldsymbol{p})^\top \tilde{\mathcal{H}}_t(\boldsymbol{p})
  D(\boldsymbol{p}) + D(\boldsymbol{p})^\top \mathrm{diag}(\nabla_{\boldsymbol{p}}
  \mathcal{L}_t(\boldsymbol{p}))$, symmetry, and positive semidefiniteness at interior local
  minima.
* `Papers.«arxiv-2610.38615».worstRelError`,
  `Papers.«arxiv-2610.38615».worstRelError_eq_sup_abs_log_sub`,
  `Papers.«arxiv-2610.38615».worstRelError_nonneg`,
  `Papers.«arxiv-2610.38615».worstRelError_self`,
  `Papers.«arxiv-2610.38615».worstRelError_symm`,
  `Papers.«arxiv-2610.38615».worstRelError_triangle`,
  `Papers.«arxiv-2610.38615».worstRelError_eq_zero_iff`:
  the worst relative error metric $e_t^{\mathrm{worst}}$ and its metric properties on
  $\mathbb{R}_{>0}^{d_p}$.

## Source correspondence

From `main_arxiv.tex` (arXiv:2610.38615v1):

* Section 2.1 (`\label{sec:qmle}`, `\label{eq:contrast_function}`): `qmleResidual`, `contrastTerm`,
  `contrastLoss`.
* Section 3.2 (`\label{sec:theory}`, `\label{cond:continuous_sde_assumption}`,
  `\label{eq:hessian_matrix}`, `\label{eq:log_hessian}`): `IsSdeRegular`, `rawHessian`,
  `rawHessian_isSymm`, `paramPart_contrastLoss_eq_contrastGrad`,
  `paramPart2_contrastLoss_eq_rawHessian`, `logHessian`.
* Section 4.2 (`\label{sec:numerical_verification}`, Eq. (11)): `logHessian_eq_chain_rule`,
  `logHessian_isSymm`, `logHessian_posSemidef_of_stationary_psd`,
  `logHessian_posSemidef_of_isLocalMin`.
* Section 4.3 (`\label{sec:precision}`, Eq. (13)): `worstRelError`,
  `worstRelError_eq_sup_abs_log_sub`, and metric properties on `positiveOrthant`.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Matrix MatrixOrder

namespace Papers.arxiv_2610_38615

/-! ### 1. Positive Orthant and Log-Parameterization -/

/-- The open positive orthant $\mathbb{R}_{>0}^{d_p}$ in $\mathbb{R}^{d_p}$. -/
def positiveOrthant (d_p : ℕ) : Set (EuclideanSpace ℝ (Fin d_p)) :=
  {p | ∀ k, 0 < p k}

/-- Definitional equality for `positiveOrthant`. -/
theorem positiveOrthant_def (d_p : ℕ) :
    positiveOrthant d_p = {p : EuclideanSpace ℝ (Fin d_p) | ∀ k, 0 < p k} := rfl

/-- Membership characterization for `positiveOrthant`. -/
@[simp, grind =]
theorem mem_positiveOrthant_iff {d_p : ℕ} {p : EuclideanSpace ℝ (Fin d_p)} :
    p ∈ positiveOrthant d_p ↔ ∀ k, 0 < p k := Iff.rfl

/-- The positive orthant $\mathbb{R}_{>0}^{d_p}$ is an open subset of $\mathbb{R}^{d_p}$. -/
theorem isOpen_positiveOrthant (d_p : ℕ) : IsOpen (positiveOrthant d_p) := by
  have heq : positiveOrthant d_p =
      ⋂ k : Fin d_p, (fun p : EuclideanSpace ℝ (Fin d_p) ↦ p k) ⁻¹' Set.Ioi 0 := by
    ext p
    simp [positiveOrthant]
  rw [heq]
  exact isOpen_iInter_of_finite fun k ↦
    isOpen_Ioi.preimage (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d_p ↦ ℝ) k).continuous

/-- Coordinatewise exponential map $\boldsymbol{q} \mapsto \exp(\boldsymbol{q})$ from
$\mathbb{R}^{d_p}$ into $\mathbb{R}_{>0}^{d_p}$. -/
noncomputable def paramExp {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) :
    EuclideanSpace ℝ (Fin d_p) :=
  WithLp.toLp 2 (fun k ↦ Real.exp (q k))

/-- Definitional equality for `paramExp`. -/
theorem paramExp_def {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) :
    paramExp q = WithLp.toLp 2 (fun k ↦ Real.exp (q k)) := rfl

/-- Coordinate evaluation of `paramExp`. -/
@[simp, grind =]
theorem paramExp_apply {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) (k : Fin d_p) :
    paramExp q k = Real.exp (q k) := rfl

/-- Coordinatewise logarithm map $\boldsymbol{p} \mapsto \log(\boldsymbol{p})$ on
$\mathbb{R}^{d_p}$. -/
noncomputable def paramLog {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) :
    EuclideanSpace ℝ (Fin d_p) :=
  WithLp.toLp 2 (fun k ↦ Real.log (p k))

/-- Definitional equality for `paramLog`. -/
theorem paramLog_def {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) :
    paramLog p = WithLp.toLp 2 (fun k ↦ Real.log (p k)) := rfl

/-- Coordinate evaluation of `paramLog`. -/
@[simp, grind =]
theorem paramLog_apply {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) (k : Fin d_p) :
    paramLog p k = Real.log (p k) := rfl

/-- Every image of `paramExp` lies in the positive orthant. -/
theorem paramExp_mem_positiveOrthant {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) :
    paramExp q ∈ positiveOrthant d_p :=
  fun k ↦ Real.exp_pos (q k)

/-- `paramLog` is a left inverse to `paramExp` on $\mathbb{R}^{d_p}$. -/
@[simp, grind =]
theorem paramLog_paramExp {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) :
    paramLog (paramExp q) = q :=
  PiLp.ext fun k ↦ Real.log_exp (q k)

/-- `paramExp` is a left inverse to `paramLog` on the positive orthant. -/
theorem paramExp_paramLog {d_p : ℕ} {p : EuclideanSpace ℝ (Fin d_p)}
    (hp : p ∈ positiveOrthant d_p) : paramExp (paramLog p) = p :=
  PiLp.ext fun k ↦ Real.exp_log (hp k)

/-- The coordinatewise exponential parameterization `paramExp` is $C^\infty$ on
$\mathbb{R}^{d_p}$. -/
theorem contDiff_paramExp {d_p : ℕ} : ContDiff ℝ ∞ (paramExp (d_p := d_p)) :=
  contDiff_piLp' (p := 2) fun _ ↦ Real.contDiff_exp.comp (contDiff_piLp_apply (p := 2))

/-- The coordinatewise logarithm `paramLog` is $C^\infty$ on the positive orthant. -/
theorem contDiffOn_paramLog {d_p : ℕ} :
    ContDiffOn ℝ ∞ (paramLog (d_p := d_p)) (positiveOrthant d_p) :=
  contDiffOn_piLp' (p := 2) fun k ↦
    Real.contDiffOn_log.comp (contDiffOn_piLp_apply (p := 2)) fun _ hp ↦ (hp k).ne'

/-- Diagonal scaling matrix $D(\boldsymbol{p}) = \mathrm{diag}(\boldsymbol{p})$. -/
noncomputable def paramDiag {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  Matrix.diagonal (fun k ↦ p k)

/-- Definitional equality for `paramDiag`. -/
theorem paramDiag_def {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) :
    paramDiag p = Matrix.diagonal (fun k ↦ p k) := rfl

/-- Entry evaluation of `paramDiag`. -/
@[simp, grind =]
theorem paramDiag_apply {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) (k l : Fin d_p) :
    paramDiag p k l = if k = l then p k else 0 := Matrix.diagonal_apply _ k l

/-- The diagonal matrix `paramDiag p` is symmetric. -/
theorem isSymm_paramDiag {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) : (paramDiag p).IsSymm :=
  Matrix.isSymm_diagonal _

/-! ### 2. SDE Regularity Assumptions -/

/-- Regularity assumptions on the drift `a` and diffusion `σ` over an open positive parameter
domain $\mathcal{P} \subseteq \mathbb{R}_{>0}^{d_p}$:
- $\mathcal{P}$ is an open subset of `positiveOrthant d_p`;
- $\sigma_i(x, y, p) > 0$ for all states $x, y$, parameters $p \in \mathcal{P}$, and indices $i$;
- $p \mapsto a_i(x, y, p)$ and $p \mapsto \sigma_i(x, y, p)$ are $C^2$ on $\mathcal{P}$. -/
def IsSdeRegular {N d_a d_p : ℕ}
    (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
      EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin d_p))) : Prop :=
  IsOpen P ∧
  P ⊆ positiveOrthant d_p ∧
  (∀ x y, ∀ p ∈ P, ∀ i, 0 < σ x y p i) ∧
  (∀ x y i, ContDiffOn ℝ 2 (fun p ↦ a x y p i) P) ∧
  (∀ x y i, ContDiffOn ℝ 2 (fun p ↦ σ x y p i) P)

/-- Definitional characterization of `IsSdeRegular`. -/
theorem isSdeRegular_def {N d_a d_p : ℕ}
    (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
      EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ)
    (P : Set (EuclideanSpace ℝ (Fin d_p))) :
    IsSdeRegular a σ P ↔
      IsOpen P ∧
      P ⊆ positiveOrthant d_p ∧
      (∀ x y, ∀ p ∈ P, ∀ i, 0 < σ x y p i) ∧
      (∀ x y i, ContDiffOn ℝ 2 (fun p ↦ a x y p i) P) ∧
      (∀ x y i, ContDiffOn ℝ 2 (fun p ↦ σ x y p i) P) := Iff.rfl

section SdeRegularAccessors

variable {N d_a d_p : ℕ}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {P : Set (EuclideanSpace ℝ (Fin d_p))}

theorem IsSdeRegular.isOpen (h : IsSdeRegular a σ P) : IsOpen P := h.1

theorem IsSdeRegular.subset_positiveOrthant (h : IsSdeRegular a σ P) :
    P ⊆ positiveOrthant d_p := h.2.1

theorem IsSdeRegular.sigma_pos (h : IsSdeRegular a σ P)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a))
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) (i : Fin N) :
    0 < σ x y p i := h.2.2.1 x y p hp i

theorem IsSdeRegular.contDiffOn_a (h : IsSdeRegular a σ P)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a)) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ a x y p i) P := h.2.2.2.1 x y i

theorem IsSdeRegular.contDiffOn_sigma (h : IsSdeRegular a σ P)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a)) (i : Fin N) :
    ContDiffOn ℝ 2 (fun p ↦ σ x y p i) P := h.2.2.2.2 x y i

theorem IsSdeRegular.contDiffAt_a (h : IsSdeRegular a σ P)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a)) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    ContDiffAt ℝ 2 (fun p ↦ a x y p i) p := (h.contDiffOn_a x y i).contDiffAt (h.isOpen.mem_nhds hp)

theorem IsSdeRegular.contDiffAt_sigma (h : IsSdeRegular a σ P)
    (x : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin d_a)) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    ContDiffAt ℝ 2 (fun p ↦ σ x y p i) p :=
  (h.contDiffOn_sigma x y i).contDiffAt (h.isOpen.mem_nhds hp)

end SdeRegularAccessors

/-! ### 3. Coordinate Partial Derivatives and Calculus Helpers -/

/-- First-order partial derivative $\partial_{p_k} f(\boldsymbol{p})$ on
$\mathbb{R}^{d_p}$. -/
noncomputable def paramPart {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  TauCeti.coordinateDeriv [k] f p

/-- Definitional equality for `paramPart`. -/
theorem paramPart_def {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) :
    paramPart f k p = TauCeti.coordinateDeriv [k] f p := rfl

/-- Second-order partial derivative $\partial_{p_k} \partial_{p_l} f(\boldsymbol{p})$ on
$\mathbb{R}^{d_p}$. -/
noncomputable def paramPart2 {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k l : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  TauCeti.coordinateDeriv [k, l] f p

/-- Definitional equality for `paramPart2`. -/
theorem paramPart2_def {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k l : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) :
    paramPart2 f k l p = TauCeti.coordinateDeriv [k, l] f p := rfl

private lemma paramPart_eq_fderiv {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) :
    paramPart f k p = fderiv ℝ f p (EuclideanSpace.single k 1) := by
  rw [paramPart, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private lemma paramPart2_eq_paramPart {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (k l : Fin d_p) (p : EuclideanSpace ℝ (Fin d_p)) :
    paramPart2 f k l p = paramPart (paramPart f l) k p := by
  rw [paramPart2, TauCeti.coordinateDeriv_cons, paramPart, TauCeti.coordinateDeriv_cons,
    TauCeti.coordinateDeriv_nil]
  rfl

private lemma differentiableAt_paramPart {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {p : EuclideanSpace ℝ (Fin d_p)} (hf : ContDiffAt ℝ 2 f p) (l : Fin d_p) :
    DifferentiableAt ℝ (paramPart f l) p := by
  have h1 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1)) p :=
    (hf.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ 1 (paramPart f l) p := by
    simpa only [← paramPart_eq_fderiv] using h1
  exact h2.differentiableAt one_ne_zero

private lemma paramPart2_eq_fderiv_fderiv {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {p : EuclideanSpace ℝ (Fin d_p)} (hf : ContDiffAt ℝ 2 f p) (k l : Fin d_p) :
    paramPart2 f k l p =
      fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  have hd := (hf.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single l 1)).fderiv
  rw [paramPart2_eq_paramPart, paramPart_eq_fderiv]
  have heq : paramPart f l = fun y ↦ fderiv ℝ f y (EuclideanSpace.single l 1) :=
    funext fun y ↦ paramPart_eq_fderiv f l y
  rw [heq, hd]
  rfl

private lemma paramPart2_comm_of_contDiffAt {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {p : EuclideanSpace ℝ (Fin d_p)} (hf : ContDiffAt ℝ 2 f p) (k l : Fin d_p) :
    paramPart2 f k l p = paramPart2 f l k p := by
  rw [paramPart2_eq_fderiv_fderiv hf k l, paramPart2_eq_fderiv_fderiv hf l k]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

private lemma fderiv_apply_eq_sum_paramPart {d_p : ℕ} (f : EuclideanSpace ℝ (Fin d_p) → ℝ)
    (p v : EuclideanSpace ℝ (Fin d_p)) :
    fderiv ℝ f p v = ∑ k, paramPart f k p * v k := by
  rw [(fderiv ℝ f p).apply_eq_sum_single v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_comm, paramPart_eq_fderiv]

private lemma fderiv_fderiv_apply_self_eq_sum {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {p : EuclideanSpace ℝ (Fin d_p)} (hf : ContDiffAt ℝ 2 f p)
    (w : EuclideanSpace ℝ (Fin d_p)) :
    fderiv ℝ (fderiv ℝ f) p w w =
      ∑ k : Fin d_p, ∑ l : Fin d_p, paramPart2 f k l p * w k * w l := by
  set b := EuclideanSpace.basisFun (Fin d_p) ℝ
  have hw : w = ∑ k, w k • EuclideanSpace.single k (1 : ℝ) := by
    simpa [b, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using (b.sum_repr w).symm
  have h1 : ∀ u : EuclideanSpace ℝ (Fin d_p),
      fderiv ℝ (fderiv ℝ f) p w u =
        ∑ k, w k * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single k 1) u := by
    intro u
    conv_lhs => rw [hw]
    simp [sum_apply, smul_apply, smul_eq_mul]
  rw [h1 w]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 : fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single k 1) w =
      ∑ l, w l * fderiv ℝ (fderiv ℝ f) p (EuclideanSpace.single k 1)
        (EuclideanSpace.single l 1) := by
    conv_lhs => rw [hw]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← paramPart2_eq_fderiv_fderiv hf k l]
  ring

private lemma hasDerivAt_slice_of_differentiableAt {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {p : EuclideanSpace ℝ (Fin d_p)} (hf : DifferentiableAt ℝ f p) (k : Fin d_p) :
    HasDerivAt (fun t : ℝ ↦ f (p + t • EuclideanSpace.single k 1)) (paramPart f k p) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ p + t • EuclideanSpace.single k 1)
      (EuclideanSpace.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single k 1)).const_add p
  have h0 : p = p + (0 : ℝ) • EuclideanSpace.single k 1 := by simp
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ h0
  rw [paramPart_eq_fderiv]
  exact hcomp

private lemma paramPart_eq_of_hasDerivAt_slice {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {p : EuclideanSpace ℝ (Fin d_p)} (hf : DifferentiableAt ℝ f p) (k : Fin d_p) {c : ℝ}
    (hc : HasDerivAt (fun t : ℝ ↦ f (p + t • EuclideanSpace.single k 1)) c 0) :
    paramPart f k p = c :=
  (hasDerivAt_slice_of_differentiableAt hf k).unique hc

private lemma paramPart_sum {ι : Type*} {s : Finset ι} {d_p : ℕ}
    {f : ι → EuclideanSpace ℝ (Fin d_p) → ℝ} {p : EuclideanSpace ℝ (Fin d_p)}
    (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) p) (k : Fin d_p) :
    paramPart (fun p' ↦ ∑ j ∈ s, f j p') k p = ∑ j ∈ s, paramPart (f j) k p := by
  simp only [paramPart_eq_fderiv]
  rw [fderiv_fun_sum hf, sum_apply]

private lemma paramPart2_sum {ι : Type*} {s : Finset ι} {d_p : ℕ}
    {f : ι → EuclideanSpace ℝ (Fin d_p) → ℝ} {p : EuclideanSpace ℝ (Fin d_p)}
    (hf : ∀ j ∈ s, ContDiffAt ℝ 2 (f j) p) (k l : Fin d_p) :
    paramPart2 (fun p' ↦ ∑ j ∈ s, f j p') k l p = ∑ j ∈ s, paramPart2 (f j) k l p := by
  have hev_j : ∀ j ∈ s, ∀ᶠ p' in 𝓝 p, DifferentiableAt ℝ (f j) p' := fun j hj ↦
    ((hf j hj).of_le one_le_two).eventually (by simp) |>.mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
  have hev : paramPart (fun p'' ↦ ∑ j ∈ s, f j p'') l =ᶠ[𝓝 p]
      fun p' ↦ ∑ j ∈ s, paramPart (f j) l p' := by
    filter_upwards [(Filter.eventually_all_finset s).2 hev_j] with p' hp'
    exact paramPart_sum hp' l
  rw [paramPart2_eq_paramPart, paramPart_eq_fderiv, hev.fderiv_eq,
    ← paramPart_eq_fderiv, paramPart_sum fun j hj ↦ differentiableAt_paramPart (hf j hj) l]
  simp only [paramPart2_eq_paramPart]

/-! ### 4. QMLE Residual, Contrast Loss, Gradient, and Hessians -/

section SdeDefs

variable {N d_a d_p : ℕ}
  (a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ)
  (Δt : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin N)) (Y : ℕ → EuclideanSpace ℝ (Fin d_a))

/-- Euler--Maruyama one-step residual $F_{i,n+1}(\boldsymbol{p}) = X_{i,n+1} - X_{i,n} -
a_i(\boldsymbol{X}_n, \boldsymbol{Y}_n, \boldsymbol{p}) \Delta t$. -/
noncomputable def qmleResidual (n : ℕ) (i : Fin N) (p : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  X (n + 1) i - X n i - a (X n) (Y n) p i * Δt

/-- Definitional equality for `qmleResidual`. -/
theorem qmleResidual_def (n : ℕ) (i : Fin N) (p : EuclideanSpace ℝ (Fin d_p)) :
    qmleResidual a Δt X Y n i p = X (n + 1) i - X n i - a (X n) (Y n) p i * Δt := rfl

/-- Single-agent, single-step summand of the QMLE negative log-likelihood contrast function. -/
noncomputable def contrastTerm (n : ℕ) (i : Fin N) (p : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  (1 / 2) * Real.log (2 * Real.pi * Δt) + Real.log (σ (X n) (Y n) p i) +
    (qmleResidual a Δt X Y n i p) ^ 2 / (2 * (σ (X n) (Y n) p i) ^ 2 * Δt)

/-- Definitional equality for `contrastTerm`. -/
theorem contrastTerm_def (n : ℕ) (i : Fin N) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastTerm a σ Δt X Y n i p =
      (1 / 2) * Real.log (2 * Real.pi * Δt) + Real.log (σ (X n) (Y n) p i) +
        (qmleResidual a Δt X Y n i p) ^ 2 / (2 * (σ (X n) (Y n) p i) ^ 2 * Δt) := rfl

/-- One-step increment of the QMLE contrast loss across all $N$ agents at step $n$. -/
noncomputable def contrastStep (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  ∑ i : Fin N, contrastTerm a σ Δt X Y n i p

/-- Definitional equality for `contrastStep`. -/
theorem contrastStep_def (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastStep a σ Δt X Y n p = ∑ i : Fin N, contrastTerm a σ Δt X Y n i p := rfl

/-- QMLE contrast loss $\mathcal{L}_t(\boldsymbol{p})$ accumulated over $t$ time steps. -/
noncomputable def contrastLoss (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  ∑ n ∈ Finset.range t, ∑ i : Fin N, contrastTerm a σ Δt X Y n i p

/-- Definitional equality for `contrastLoss`. -/
theorem contrastLoss_def (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastLoss a σ Δt X Y t p =
      ∑ n ∈ Finset.range t, ∑ i : Fin N, contrastTerm a σ Δt X Y n i p := rfl

/-- Base case of `contrastLoss` at $t = 0$. -/
@[simp, grind =]
theorem contrastLoss_zero (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastLoss a σ Δt X Y 0 p = 0 := Finset.sum_range_zero _

/-- Additive step recurrence for `contrastLoss`. -/
@[simp, grind =]
theorem contrastLoss_succ (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastLoss a σ Δt X Y (t + 1) p =
      contrastLoss a σ Δt X Y t p + contrastStep a σ Δt X Y t p := Finset.sum_range_succ _ t

/-- Log-parameterized QMLE contrast loss $\mathcal{L}_t(\exp(\boldsymbol{q}))$. -/
noncomputable def logContrastLoss (t : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  contrastLoss a σ Δt X Y t (paramExp q)

/-- Definitional equality for `logContrastLoss`. -/
theorem logContrastLoss_def (t : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) :
    logContrastLoss a σ Δt X Y t q = contrastLoss a σ Δt X Y t (paramExp q) := rfl

/-- Unfolding identity for `logContrastLoss`. -/
theorem logContrastLoss_eq (t : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) :
    logContrastLoss a σ Δt X Y t q = contrastLoss a σ Δt X Y t (paramExp q) := rfl

/-- One-step increment of the contrast-loss gradient at time step $n$. -/
noncomputable def contrastGradStep (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    EuclideanSpace ℝ (Fin d_p) :=
  WithLp.toLp 2 fun k ↦
    ∑ i : Fin N,
      let s := σ (X n) (Y n) p i
      let res := qmleResidual a Δt X Y n i p
      let da := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
      let ds := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
      (1 / s - res ^ 2 / (s ^ 3 * Δt)) * ds - (res / s ^ 2) * da

/-- Definitional equality for `contrastGradStep`. -/
theorem contrastGradStep_def (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastGradStep a σ Δt X Y n p =
      WithLp.toLp 2 fun k ↦
        ∑ i : Fin N,
          let s := σ (X n) (Y n) p i
          let res := qmleResidual a Δt X Y n i p
          let da := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
          let ds := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
          (1 / s - res ^ 2 / (s ^ 3 * Δt)) * ds - (res / s ^ 2) * da := rfl

/-- Gradient $\nabla_{\boldsymbol{p}} \mathcal{L}_t(\boldsymbol{p})$ of the QMLE contrast loss. -/
noncomputable def contrastGrad (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    EuclideanSpace ℝ (Fin d_p) :=
  WithLp.toLp 2 fun k ↦
    ∑ n ∈ Finset.range t, contrastGradStep a σ Δt X Y n p k

/-- Definitional equality for `contrastGrad`. -/
theorem contrastGrad_def (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastGrad a σ Δt X Y t p =
      WithLp.toLp 2 fun k ↦
        ∑ n ∈ Finset.range t, contrastGradStep a σ Δt X Y n p k := rfl

/-- Coordinate evaluation of `contrastGrad`. -/
@[simp, grind =]
theorem contrastGrad_apply (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) (k : Fin d_p) :
    contrastGrad a σ Δt X Y t p k =
      ∑ n ∈ Finset.range t, contrastGradStep a σ Δt X Y n p k := rfl

/-- Base case of `contrastGrad` at $t = 0$. -/
@[simp, grind =]
theorem contrastGrad_zero (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastGrad a σ Δt X Y 0 p = 0 := PiLp.ext fun _ ↦ by simp

/-- Additive step recurrence for `contrastGrad`. -/
@[simp, grind =]
theorem contrastGrad_succ (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    contrastGrad a σ Δt X Y (t + 1) p =
      contrastGrad a σ Δt X Y t p + contrastGradStep a σ Δt X Y t p :=
  PiLp.ext fun _ ↦ Finset.sum_range_succ _ t

/-- One-step increment of the raw Hessian $\tilde{\mathcal{H}}_t(\boldsymbol{p})$ at step $n$. -/
noncomputable def rawHessianStep (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  Matrix.of fun k l ↦
    ∑ i : Fin N,
      let s := σ (X n) (Y n) p i
      let res := qmleResidual a Δt X Y n i p
      let da_k := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
      let da_l := paramPart (fun p' ↦ a (X n) (Y n) p' i) l p
      let ds_k := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
      let ds_l := paramPart (fun p' ↦ σ (X n) (Y n) p' i) l p
      let d2a := paramPart2 (fun p' ↦ a (X n) (Y n) p' i) k l p
      let d2s := paramPart2 (fun p' ↦ σ (X n) (Y n) p' i) k l p
      (-1 / s ^ 2 + 3 * res ^ 2 / (s ^ 4 * Δt)) * (ds_k * ds_l) +
        (2 * res / s ^ 3) * (da_k * ds_l + ds_k * da_l) +
        (1 / s - res ^ 2 / (s ^ 3 * Δt)) * d2s -
        (res / s ^ 2) * d2a +
        (Δt / s ^ 2) * (da_k * da_l)

/-- Definitional equality for `rawHessianStep`. -/
theorem rawHessianStep_def (n : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    rawHessianStep a σ Δt X Y n p =
      Matrix.of fun k l ↦
        ∑ i : Fin N,
          let s := σ (X n) (Y n) p i
          let res := qmleResidual a Δt X Y n i p
          let da_k := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
          let da_l := paramPart (fun p' ↦ a (X n) (Y n) p' i) l p
          let ds_k := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
          let ds_l := paramPart (fun p' ↦ σ (X n) (Y n) p' i) l p
          let d2a := paramPart2 (fun p' ↦ a (X n) (Y n) p' i) k l p
          let d2s := paramPart2 (fun p' ↦ σ (X n) (Y n) p' i) k l p
          (-1 / s ^ 2 + 3 * res ^ 2 / (s ^ 4 * Δt)) * (ds_k * ds_l) +
            (2 * res / s ^ 3) * (da_k * ds_l + ds_k * da_l) +
            (1 / s - res ^ 2 / (s ^ 3 * Δt)) * d2s -
            (res / s ^ 2) * d2a +
            (Δt / s ^ 2) * (da_k * da_l) := rfl

/-- Raw Hessian matrix $\tilde{\mathcal{H}}_t(\boldsymbol{p})$ of the QMLE contrast loss. -/
noncomputable def rawHessian (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  ∑ n ∈ Finset.range t, rawHessianStep a σ Δt X Y n p

/-- Definitional equality for `rawHessian`. -/
theorem rawHessian_def (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    rawHessian a σ Δt X Y t p = ∑ n ∈ Finset.range t, rawHessianStep a σ Δt X Y n p := rfl

/-- Base case of `rawHessian` at $t = 0$. -/
@[simp, grind =]
theorem rawHessian_zero (p : EuclideanSpace ℝ (Fin d_p)) :
    rawHessian a σ Δt X Y 0 p = 0 := Finset.sum_range_zero _

/-- Additive step recurrence for `rawHessian`. -/
@[simp, grind =]
theorem rawHessian_succ (t : ℕ) (p : EuclideanSpace ℝ (Fin d_p)) :
    rawHessian a σ Δt X Y (t + 1) p =
      rawHessian a σ Δt X Y t p + rawHessianStep a σ Δt X Y t p := Finset.sum_range_succ _ t

/-- One-step increment of the log-Hessian $\mathcal{H}_t(\boldsymbol{q})$ at step $n$. -/
noncomputable def logHessianStep (n : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  Matrix.of fun k l ↦
    paramPart2 (fun q' ↦ contrastStep a σ Δt X Y n (paramExp q')) k l q

/-- Definitional equality for `logHessianStep`. -/
theorem logHessianStep_def (n : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) :
    logHessianStep a σ Δt X Y n q =
      Matrix.of fun k l ↦
        paramPart2 (fun q' ↦ contrastStep a σ Δt X Y n (paramExp q')) k l q := rfl

/-- Log-Hessian matrix $\mathcal{H}_t(\boldsymbol{q})$ with entries
$\partial^2 \mathcal{L}_t(\exp(\boldsymbol{q})) / (\partial q_k \partial q_l)$. -/
noncomputable def logHessian (t : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) :
    Matrix (Fin d_p) (Fin d_p) ℝ :=
  Matrix.of fun k l ↦
    paramPart2 (logContrastLoss a σ Δt X Y t) k l q

/-- Definitional equality for `logHessian`. -/
theorem logHessian_def (t : ℕ) (q : EuclideanSpace ℝ (Fin d_p)) :
    logHessian a σ Δt X Y t q =
      Matrix.of fun k l ↦
        paramPart2 (logContrastLoss a σ Δt X Y t) k l q := rfl

/-- Base case of `logHessian` at $t = 0$. -/
@[simp, grind =]
theorem logHessian_zero (q : EuclideanSpace ℝ (Fin d_p)) :
    logHessian a σ Δt X Y 0 q = 0 := by
  ext k l
  have h0 : logContrastLoss a σ Δt X Y 0 = fun _ ↦ 0 := funext fun _ ↦ by
    simp [logContrastLoss]
  simp [logHessian, paramPart2, h0, TauCeti.coordinateDeriv_const]

end SdeDefs

/-! ### 5. Regularity and Derivative Identities -/

section Regular

variable {N d_a d_p : ℕ}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {P : Set (EuclideanSpace ℝ (Fin d_p))}

private lemma contDiffAt_qmleResidual (hreg : IsSdeRegular a σ P)
    (Δt : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin N)) (Y : ℕ → EuclideanSpace ℝ (Fin d_a))
    (n : ℕ) (i : Fin N) {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    ContDiffAt ℝ 2 (qmleResidual a Δt X Y n i) p := by
  unfold qmleResidual
  exact (contDiffAt_const.sub contDiffAt_const).sub
    ((hreg.contDiffAt_a (X n) (Y n) i hp).mul contDiffAt_const)

private lemma contDiffAt_contrastTerm (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (n : ℕ) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    ContDiffAt ℝ 2 (contrastTerm a σ Δt X Y n i) p := by
  have hs := hreg.contDiffAt_sigma (X n) (Y n) i hp
  have hs_pos := hreg.sigma_pos (X n) (Y n) hp i
  have hres := contDiffAt_qmleResidual hreg Δt X Y n i hp
  have hlog0 : ContDiffAt ℝ 2 Real.log (σ (X n) (Y n) p i) :=
    Real.contDiffAt_log.2 hs_pos.ne'
  have hlog : ContDiffAt ℝ 2 (fun p' ↦ Real.log (σ (X n) (Y n) p' i)) p :=
    hlog0.comp (g := Real.log) p hs
  have hnum : ContDiffAt ℝ 2 (fun p' ↦ (qmleResidual a Δt X Y n i p') ^ 2) p := hres.pow 2
  have hden : ContDiffAt ℝ 2 (fun p' ↦ 2 * (σ (X n) (Y n) p' i) ^ 2 * Δt) p :=
    (contDiffAt_const.mul (hs.pow 2)).mul contDiffAt_const
  have hden_ne : 2 * (σ (X n) (Y n) p i) ^ 2 * Δt ≠ 0 := by positivity
  exact (contDiffAt_const.add hlog).add (hnum.div hden hden_ne)

private lemma contDiffAt_contrastStep (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (n : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    ContDiffAt ℝ 2 (contrastStep a σ Δt X Y n) p :=
  ContDiffAt.sum fun i _ ↦ contDiffAt_contrastTerm hreg hΔt X Y n i hp

private lemma contDiffAt_contrastLoss (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    ContDiffAt ℝ 2 (contrastLoss a σ Δt X Y t) p :=
  ContDiffAt.sum fun n _ ↦ ContDiffAt.sum fun i _ ↦ contDiffAt_contrastTerm hreg hΔt X Y n i hp

private lemma contDiffAt_logContrastLoss (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P) :
    ContDiffAt ℝ 2 (logContrastLoss a σ Δt X Y t) q :=
  (contDiffAt_contrastLoss hreg hΔt X Y t hq).comp q
    (contDiff_paramExp.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))

/-- The one-step increment `rawHessianStep` is symmetric at every regular parameter
$p \in \mathcal{P}$. -/
theorem rawHessianStep_isSymm (hreg : IsSdeRegular a σ P)
    (Δt : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin N)) (Y : ℕ → EuclideanSpace ℝ (Fin d_a))
    (n : ℕ) {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    (rawHessianStep a σ Δt X Y n p).IsSymm := by
  ext k l
  simp only [Matrix.transpose_apply, rawHessianStep, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2a := paramPart2_comm_of_contDiffAt (hreg.contDiffAt_a (X n) (Y n) i hp) l k
  have h2s := paramPart2_comm_of_contDiffAt (hreg.contDiffAt_sigma (X n) (Y n) i hp) l k
  rw [h2a, h2s]
  ring

/-- The raw Hessian matrix $\tilde{\mathcal{H}}_t(\boldsymbol{p})$ is symmetric at every
regular parameter $p \in \mathcal{P}$. -/
theorem rawHessian_isSymm (hreg : IsSdeRegular a σ P)
    (Δt : ℝ) (X : ℕ → EuclideanSpace ℝ (Fin N)) (Y : ℕ → EuclideanSpace ℝ (Fin d_a))
    (t : ℕ) {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) :
    (rawHessian a σ Δt X Y t p).IsSymm := by
  rw [Matrix.IsSymm, rawHessian, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun n _ ↦ rawHessianStep_isSymm hreg Δt X Y n hp

private lemma paramPart_contrastTerm_eq (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (n : ℕ) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) (k : Fin d_p) :
    paramPart (contrastTerm a σ Δt X Y n i) k p =
      (1 / σ (X n) (Y n) p i -
          (qmleResidual a Δt X Y n i p) ^ 2 / ((σ (X n) (Y n) p i) ^ 3 * Δt)) *
        paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p -
      (qmleResidual a Δt X Y n i p / (σ (X n) (Y n) p i) ^ 2) *
        paramPart (fun p' ↦ a (X n) (Y n) p' i) k p := by
  have ha_diff : DifferentiableAt ℝ (fun p' ↦ a (X n) (Y n) p' i) p :=
    (hreg.contDiffAt_a (X n) (Y n) i hp).differentiableAt two_ne_zero
  have hs_diff : DifferentiableAt ℝ (fun p' ↦ σ (X n) (Y n) p' i) p :=
    (hreg.contDiffAt_sigma (X n) (Y n) i hp).differentiableAt two_ne_zero
  have hct_diff : DifferentiableAt ℝ (contrastTerm a σ Δt X Y n i) p :=
    (contDiffAt_contrastTerm hreg hΔt X Y n i hp).differentiableAt two_ne_zero
  have hs_pos : 0 < σ (X n) (Y n) p i := hreg.sigma_pos (X n) (Y n) hp i
  have ha_slice := hasDerivAt_slice_of_differentiableAt ha_diff k
  have hs_slice := hasDerivAt_slice_of_differentiableAt hs_diff k
  set e_k := EuclideanSpace.single k (1 : ℝ)
  set da := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
  set ds := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
  set s := σ (X n) (Y n) p i
  set res := qmleResidual a Δt X Y n i p
  have h0 : p + (0 : ℝ) • e_k = p := by simp
  have hres_slice : HasDerivAt (fun t : ℝ ↦ qmleResidual a Δt X Y n i (p + t • e_k))
      (-da * Δt) 0 :=
    ((hasDerivAt_const (0 : ℝ) (X (n + 1) i - X n i)).sub
      (ha_slice.mul_const Δt)).congr_deriv (by simp [da])
  have hlog_slice : HasDerivAt (fun t : ℝ ↦ Real.log (σ (X n) (Y n) (p + t • e_k) i))
      (ds / s) 0 :=
    (hs_slice.log (by simpa [h0, s] using hs_pos.ne')).congr_deriv (by simp [s, ds])
  have hnum_slice : HasDerivAt (fun t : ℝ ↦ (qmleResidual a Δt X Y n i (p + t • e_k)) ^ 2)
      (2 * res * (-da * Δt)) 0 :=
    (hres_slice.pow 2).congr_deriv (by simp [res])
  have hden_slice : HasDerivAt (fun t : ℝ ↦ 2 * (σ (X n) (Y n) (p + t • e_k) i) ^ 2 * Δt)
      (2 * (2 * s * ds) * Δt) 0 :=
    (((hs_slice.pow 2).const_mul 2).mul_const Δt).congr_deriv (by simp [s, ds])
  have hden_ne : 2 * s ^ 2 * Δt ≠ 0 := by positivity
  have hquot_slice : HasDerivAt
      (fun t : ℝ ↦ (qmleResidual a Δt X Y n i (p + t • e_k)) ^ 2 /
        (2 * (σ (X n) (Y n) (p + t • e_k) i) ^ 2 * Δt))
      (((2 * res * (-da * Δt)) * (2 * s ^ 2 * Δt) -
        res ^ 2 * (2 * (2 * s * ds) * Δt)) / (2 * s ^ 2 * Δt) ^ 2) 0 :=
    (hnum_slice.div hden_slice
      (by simpa [h0, s] using hden_ne)).congr_deriv (by simp [s, res])
  have htot := ((hasDerivAt_const (0 : ℝ) ((1 / 2) * Real.log (2 * Real.pi * Δt))).add
    hlog_slice).add hquot_slice
  rw [paramPart_eq_of_hasDerivAt_slice hct_diff k htot]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  field_simp [hs_ne, hΔt_ne]
  ring

/-- The coordinate partial derivative `paramPart (contrastLoss a σ Δt X Y t) k p` equals the
$k$-th component of `contrastGrad a σ Δt X Y t p`. -/
theorem paramPart_contrastLoss_eq_contrastGrad (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) (k : Fin d_p) :
    paramPart (contrastLoss a σ Δt X Y t) k p = contrastGrad a σ Δt X Y t p k := by
  have hloss : contrastLoss a σ Δt X Y t =
      fun p' ↦ ∑ n ∈ Finset.range t, contrastStep a σ Δt X Y n p' := rfl
  rw [hloss, paramPart_sum (fun n _ ↦ (contDiffAt_contrastStep hreg hΔt X Y n hp).differentiableAt
    two_ne_zero) k, contrastGrad_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold contrastStep
  rw [paramPart_sum (fun i _ ↦ (contDiffAt_contrastTerm hreg hΔt X Y n i hp).differentiableAt
    two_ne_zero) k]
  unfold contrastGradStep
  rw [PiLp.toLp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ paramPart_contrastTerm_eq hreg hΔt X Y n i hp k

/-- The Fréchet derivative of `contrastLoss a σ Δt X Y t` at $p \in \mathcal{P}$ applied to
$v \in \mathbb{R}^{d_p}$ is
$\sum_k (\nabla_{\boldsymbol{p}} \mathcal{L}_t(\boldsymbol{p}))_k v_k$. -/
theorem fderiv_contrastLoss_apply (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) (v : EuclideanSpace ℝ (Fin d_p)) :
    fderiv ℝ (contrastLoss a σ Δt X Y t) p v =
      ∑ k, contrastGrad a σ Δt X Y t p k * v k := by
  rw [fderiv_apply_eq_sum_paramPart (contrastLoss a σ Δt X Y t) p v]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [paramPart_contrastLoss_eq_contrastGrad hreg hΔt X Y t hp k]

private lemma paramPart2_contrastTerm_eq (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (n : ℕ) (i : Fin N)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) (k l : Fin d_p) :
    paramPart2 (contrastTerm a σ Δt X Y n i) k l p =
      let s := σ (X n) (Y n) p i
      let res := qmleResidual a Δt X Y n i p
      let da_k := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
      let da_l := paramPart (fun p' ↦ a (X n) (Y n) p' i) l p
      let ds_k := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
      let ds_l := paramPart (fun p' ↦ σ (X n) (Y n) p' i) l p
      let d2a := paramPart2 (fun p' ↦ a (X n) (Y n) p' i) k l p
      let d2s := paramPart2 (fun p' ↦ σ (X n) (Y n) p' i) k l p
      (-1 / s ^ 2 + 3 * res ^ 2 / (s ^ 4 * Δt)) * (ds_k * ds_l) +
        (2 * res / s ^ 3) * (da_k * ds_l + ds_k * da_l) +
        (1 / s - res ^ 2 / (s ^ 3 * Δt)) * d2s -
        (res / s ^ 2) * d2a +
        (Δt / s ^ 2) * (da_k * da_l) := by
  let g : EuclideanSpace ℝ (Fin d_p) → ℝ := fun p' ↦
    (1 / σ (X n) (Y n) p' i -
        (qmleResidual a Δt X Y n i p') ^ 2 / ((σ (X n) (Y n) p' i) ^ 3 * Δt)) *
      paramPart (fun p'' ↦ σ (X n) (Y n) p'' i) l p' -
    (qmleResidual a Δt X Y n i p' / (σ (X n) (Y n) p' i) ^ 2) *
      paramPart (fun p'' ↦ a (X n) (Y n) p'' i) l p'
  have hev : paramPart (contrastTerm a σ Δt X Y n i) l =ᶠ[𝓝 p] g := by
    filter_upwards [hreg.isOpen.mem_nhds hp] with p' hp'
    exact paramPart_contrastTerm_eq hreg hΔt X Y n i hp' l
  have hg_eq : paramPart2 (contrastTerm a σ Δt X Y n i) k l p = paramPart g k p := by
    rw [paramPart2_eq_paramPart, paramPart_eq_fderiv, hev.fderiv_eq, ← paramPart_eq_fderiv]
  rw [hg_eq]
  have ha_c2 := hreg.contDiffAt_a (X n) (Y n) i hp
  have hs_c2 := hreg.contDiffAt_sigma (X n) (Y n) i hp
  have ha_diff : DifferentiableAt ℝ (fun p' ↦ a (X n) (Y n) p' i) p :=
    ha_c2.differentiableAt two_ne_zero
  have hs_diff : DifferentiableAt ℝ (fun p' ↦ σ (X n) (Y n) p' i) p :=
    hs_c2.differentiableAt two_ne_zero
  have hdal_diff : DifferentiableAt ℝ (paramPart (fun p'' ↦ a (X n) (Y n) p'' i) l) p :=
    differentiableAt_paramPart ha_c2 l
  have hdsl_diff : DifferentiableAt ℝ (paramPart (fun p'' ↦ σ (X n) (Y n) p'' i) l) p :=
    differentiableAt_paramPart hs_c2 l
  have hs_pos : 0 < σ (X n) (Y n) p i := hreg.sigma_pos (X n) (Y n) hp i
  set e_k := EuclideanSpace.single k (1 : ℝ)
  set s := σ (X n) (Y n) p i
  set res := qmleResidual a Δt X Y n i p
  set da_k := paramPart (fun p' ↦ a (X n) (Y n) p' i) k p
  set da_l := paramPart (fun p' ↦ a (X n) (Y n) p' i) l p
  set ds_k := paramPart (fun p' ↦ σ (X n) (Y n) p' i) k p
  set ds_l := paramPart (fun p' ↦ σ (X n) (Y n) p' i) l p
  set d2a := paramPart2 (fun p' ↦ a (X n) (Y n) p' i) k l p
  set d2s := paramPart2 (fun p' ↦ σ (X n) (Y n) p' i) k l p
  have h0 : p + (0 : ℝ) • e_k = p := by simp
  have ha_slice := hasDerivAt_slice_of_differentiableAt ha_diff k
  have hs_slice := hasDerivAt_slice_of_differentiableAt hs_diff k
  have hdal_slice : HasDerivAt
      (fun t : ℝ ↦ paramPart (fun p'' ↦ a (X n) (Y n) p'' i) l (p + t • e_k)) d2a 0 := by
    simpa only [d2a, paramPart2_eq_paramPart] using
      hasDerivAt_slice_of_differentiableAt hdal_diff k
  have hdsl_slice : HasDerivAt
      (fun t : ℝ ↦ paramPart (fun p'' ↦ σ (X n) (Y n) p'' i) l (p + t • e_k)) d2s 0 := by
    simpa only [d2s, paramPart2_eq_paramPart] using
      hasDerivAt_slice_of_differentiableAt hdsl_diff k
  have hres_slice : HasDerivAt (fun t : ℝ ↦ qmleResidual a Δt X Y n i (p + t • e_k))
      (-da_k * Δt) 0 :=
    ((hasDerivAt_const (0 : ℝ) (X (n + 1) i - X n i)).sub
      (ha_slice.mul_const Δt)).congr_deriv (by simp [da_k])
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hΔt_ne : Δt ≠ 0 := hΔt.ne'
  have h1_slice : HasDerivAt (fun t : ℝ ↦ 1 / σ (X n) (Y n) (p + t • e_k) i)
      ((0 * s - 1 * ds_k) / s ^ 2) 0 :=
    ((hasDerivAt_const (0 : ℝ) 1).div hs_slice
      (by simpa [h0, s] using hs_ne)).congr_deriv (by simp [s, ds_k])
  have hs3_ne : s ^ 3 * Δt ≠ 0 := by positivity
  have h2_slice : HasDerivAt
      (fun t : ℝ ↦ (qmleResidual a Δt X Y n i (p + t • e_k)) ^ 2 /
        ((σ (X n) (Y n) (p + t • e_k) i) ^ 3 * Δt))
      (((2 * res * (-da_k * Δt)) * (s ^ 3 * Δt) -
        res ^ 2 * ((3 * s ^ 2 * ds_k) * Δt)) / (s ^ 3 * Δt) ^ 2) 0 :=
    ((hres_slice.pow 2).div ((hs_slice.pow 3).mul_const Δt)
      (by simpa [h0, s] using hs3_ne)).congr_deriv (by simp [s, res, da_k, ds_k])
  have hA_slice := h1_slice.sub h2_slice
  have hs2_ne : s ^ 2 ≠ 0 := by positivity
  have hB_slice : HasDerivAt
      (fun t : ℝ ↦ qmleResidual a Δt X Y n i (p + t • e_k) /
        (σ (X n) (Y n) (p + t • e_k) i) ^ 2)
      (((-da_k * Δt) * s ^ 2 - res * (2 * s * ds_k)) / (s ^ 2) ^ 2) 0 :=
    (hres_slice.div (hs_slice.pow 2)
      (by simpa [h0, s] using hs2_ne)).congr_deriv (by simp [s, res, da_k, ds_k])
  have hg_slice : HasDerivAt (fun t : ℝ ↦ g (p + t • e_k))
      (((0 * s - 1 * ds_k) / s ^ 2 -
          (2 * res * (-da_k * Δt) * (s ^ 3 * Δt) - res ^ 2 * (3 * s ^ 2 * ds_k * Δt)) /
            (s ^ 3 * Δt) ^ 2) * ds_l +
        (1 / s - res ^ 2 / (s ^ 3 * Δt)) * d2s -
        (((-da_k * Δt * s ^ 2 - res * (2 * s * ds_k)) / (s ^ 2) ^ 2) * da_l +
          (res / s ^ 2) * d2a)) 0 :=
    ((hA_slice.mul hdsl_slice).sub (hB_slice.mul hdal_slice)).congr_deriv
      (by simp [Pi.sub_apply, s, res, da_l, ds_l])
  have hg_diff : DifferentiableAt ℝ g p :=
    (differentiableAt_paramPart (contDiffAt_contrastTerm hreg hΔt X Y n i hp)
      l).congr_of_eventuallyEq hev.symm
  rw [paramPart_eq_of_hasDerivAt_slice hg_diff k hg_slice]
  field_simp [hs_ne, hΔt_ne]
  ring

/-- The second-order coordinate derivative `paramPart2 (contrastLoss a σ Δt X Y t) k l p` equals
the $(k, l)$-entry of `rawHessian a σ Δt X Y t p`. -/
theorem paramPart2_contrastLoss_eq_rawHessian (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P) (k l : Fin d_p) :
    paramPart2 (contrastLoss a σ Δt X Y t) k l p = rawHessian a σ Δt X Y t p k l := by
  have hloss : contrastLoss a σ Δt X Y t =
      fun p' ↦ ∑ n ∈ Finset.range t, contrastStep a σ Δt X Y n p' := rfl
  rw [hloss, paramPart2_sum (fun n _ ↦ contDiffAt_contrastStep hreg hΔt X Y n hp) k l,
    rawHessian, Matrix.sum_apply k l]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold contrastStep
  rw [paramPart2_sum (fun i _ ↦ contDiffAt_contrastTerm hreg hΔt X Y n i hp) k l]
  unfold rawHessianStep
  rw [Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ paramPart2_contrastTerm_eq hreg hΔt X Y n i hp k l

end Regular

/-! ### 6. Chain Rule and Positive Semidefiniteness for the Log-Hessian -/

private lemma differentiableAt_paramExp {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) :
    DifferentiableAt ℝ (paramExp (d_p := d_p)) q :=
  ((contDiff_paramExp.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffAt).differentiableAt
    one_ne_zero

private lemma hasFDerivAt_paramExp {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) :
    HasFDerivAt paramExp
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_p ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun m : Fin d_p ↦
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (q.ofLp m))).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_p ↦ ℝ) m))).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_p ↦ ℝ)).toContinuousLinearMap) q := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d_p ↦ ℝ)
  have hpi : HasFDerivAt (fun v : Fin d_p → ℝ ↦ fun m : Fin d_p ↦ Real.exp (v m))
      (ContinuousLinearMap.pi fun m : Fin d_p ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Real.exp (q.ofLp m))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_p ↦ ℝ) m)) q.ofLp := by
    refine hasFDerivAt_pi.2 fun m ↦ ?_
    exact (Real.hasDerivAt_exp (q.ofLp m)).hasFDerivAt.comp q.ofLp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_p ↦ ℝ) m).hasFDerivAt
  exact e.symm.hasFDerivAt.comp q (hpi.comp q e.hasFDerivAt)

private lemma fderiv_paramExp_single {d_p : ℕ} (q : EuclideanSpace ℝ (Fin d_p)) (k : Fin d_p) :
    fderiv ℝ paramExp q (EuclideanSpace.single k 1) =
      paramExp q k • EuclideanSpace.single k 1 := by
  rw [(hasFDerivAt_paramExp q).fderiv]
  ext m
  change Pi.single (M := fun _ : Fin d_p ↦ ℝ) k (1 : ℝ) m * Real.exp (q.ofLp m) =
    Real.exp (q.ofLp k) * Pi.single (M := fun _ : Fin d_p ↦ ℝ) k (1 : ℝ) m
  simp only [Pi.single_apply]
  split_ifs with hmk
  · subst hmk
    ring
  · ring

private lemma paramPart_comp_paramExp {d_p : ℕ} {h : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {q : EuclideanSpace ℝ (Fin d_p)} (hh : DifferentiableAt ℝ h (paramExp q)) (k : Fin d_p) :
    paramPart (fun q' ↦ h (paramExp q')) k q =
      paramExp q k * paramPart h k (paramExp q) := by
  rw [paramPart_eq_fderiv]
  change fderiv ℝ (h ∘ paramExp) q (EuclideanSpace.single k 1) = _
  rw [fderiv_comp q hh (differentiableAt_paramExp q), ContinuousLinearMap.comp_apply,
    fderiv_paramExp_single, map_smul, smul_eq_mul, paramPart_eq_fderiv]

private lemma paramPart2_comp_paramExp {d_p : ℕ} {f : EuclideanSpace ℝ (Fin d_p) → ℝ}
    {q : EuclideanSpace ℝ (Fin d_p)} (hf : ContDiffAt ℝ 2 f (paramExp q)) (k l : Fin d_p) :
    paramPart2 (fun q' ↦ f (paramExp q')) k l q =
      paramExp q k * paramPart2 f k l (paramExp q) * paramExp q l +
        if k = l then paramExp q k * paramPart f k (paramExp q) else 0 := by
  have hev_p : ∀ᶠ p' in 𝓝 (paramExp q), DifferentiableAt ℝ f p' :=
    ((hf.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
      hy.differentiableAt one_ne_zero
  have hev_q : paramPart (fun q'' ↦ f (paramExp q'')) l =ᶠ[𝓝 q]
      fun q' ↦ paramExp q' l * paramPart f l (paramExp q') := by
    filter_upwards [(contDiff_paramExp.continuous.tendsto q).eventually hev_p] with q' hq'
    exact paramPart_comp_paramExp hq' l
  rw [paramPart2_eq_paramPart, paramPart_eq_fderiv, hev_q.fderiv_eq, ← paramPart_eq_fderiv]
  have h1 : DifferentiableAt ℝ (fun q' : EuclideanSpace ℝ (Fin d_p) ↦ paramExp q' l) q :=
    (Real.differentiableAt_exp).comp q (PiLp.proj 2 (fun _ : Fin d_p ↦ ℝ) l).differentiableAt
  have h2 : DifferentiableAt ℝ
      (fun q' : EuclideanSpace ℝ (Fin d_p) ↦ paramPart f l (paramExp q')) q :=
    (differentiableAt_paramPart hf l).comp q (differentiableAt_paramExp q)
  have h1_part : paramPart (fun q' : EuclideanSpace ℝ (Fin d_p) ↦ paramExp q' l) k q =
      if k = l then paramExp q k else 0 := by
    have h1_slice : HasDerivAt
        (fun t : ℝ ↦ paramExp (q + t • EuclideanSpace.single k (1 : ℝ)) l)
        (if k = l then paramExp q k else 0) 0 := by
      have hcoord : HasDerivAt
          (fun t : ℝ ↦ (q + t • EuclideanSpace.single k (1 : ℝ)).ofLp l)
          (if k = l then 1 else 0) 0 := by
        simpa [PiLp.single_apply, eq_comm] using
          ((hasDerivAt_id (0 : ℝ)).const_mul (if l = k then (1 : ℝ) else 0)).const_add (q.ofLp l)
      have h0 : q.ofLp l = (q + (0 : ℝ) • EuclideanSpace.single k (1 : ℝ)).ofLp l := by
        simp
      have hfun : (fun t : ℝ ↦ (paramExp (q + t • EuclideanSpace.single k (1 : ℝ))).ofLp l) =
          Real.exp ∘ (fun t : ℝ ↦ (q + t • EuclideanSpace.single k (1 : ℝ)).ofLp l) := rfl
      rw [hfun]
      refine ((Real.hasDerivAt_exp (q.ofLp l)).comp_of_eq 0 hcoord h0).congr_deriv ?_
      split_ifs with hkl
      · subst hkl
        simp [paramExp_apply]
      · simp
    exact paramPart_eq_of_hasDerivAt_slice h1 k h1_slice
  have h2_part : paramPart (fun q' ↦ paramPart f l (paramExp q')) k q =
      paramExp q k * paramPart2 f k l (paramExp q) := by
    rw [paramPart2_eq_paramPart]
    exact paramPart_comp_paramExp (differentiableAt_paramPart hf l) k
  rw [paramPart_eq_fderiv, fderiv_fun_mul h1 h2, add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, ← paramPart_eq_fderiv, ← paramPart_eq_fderiv, h1_part, h2_part]
  split_ifs with hkl
  · subst hkl
    ring
  · ring

section LogHessianTheorems

variable {N d_a d_p : ℕ}
  {a σ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin d_a) →
    EuclideanSpace ℝ (Fin d_p) → Fin N → ℝ}
  {P : Set (EuclideanSpace ℝ (Fin d_p))}

/-- One-step log-Hessian transformation law in terms of `rawHessianStep` and `contrastGradStep`. -/
theorem logHessianStep_eq_chain_rule (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (n : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P) :
    logHessianStep a σ Δt X Y n q =
      (paramDiag (paramExp q))ᵀ * rawHessianStep a σ Δt X Y n (paramExp q) *
        paramDiag (paramExp q) +
      (paramDiag (paramExp q))ᵀ *
        Matrix.diagonal (fun k ↦ contrastGradStep a σ Δt X Y n (paramExp q) k) := by
  ext k l
  have hstep := contDiffAt_contrastStep hreg hΔt X Y n hq
  have hp1 : paramPart (contrastStep a σ Δt X Y n) k (paramExp q) =
      contrastGradStep a σ Δt X Y n (paramExp q) k := by
    unfold contrastStep
    rw [paramPart_sum (fun i _ ↦ (contDiffAt_contrastTerm hreg hΔt X Y n i hq).differentiableAt
      two_ne_zero) k]
    unfold contrastGradStep
    rw [PiLp.toLp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ paramPart_contrastTerm_eq hreg hΔt X Y n i hq k
  have hp2 : paramPart2 (contrastStep a σ Δt X Y n) k l (paramExp q) =
      rawHessianStep a σ Δt X Y n (paramExp q) k l := by
    unfold contrastStep
    rw [paramPart2_sum (fun i _ ↦ contDiffAt_contrastTerm hreg hΔt X Y n i hq) k l]
    unfold rawHessianStep
    rw [Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ paramPart2_contrastTerm_eq hreg hΔt X Y n i hq k l
  simp only [logHessianStep, Matrix.of_apply, paramPart2_comp_paramExp hstep k l, hp1, hp2,
    Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, paramDiag, Matrix.diagonal_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, zero_mul, mul_ite, mul_zero,
    eq_comm]
  split_ifs with hkl
  · subst hkl
    ring
  · ring

/-- Additive step decomposition of the log-Hessian:
$\mathcal{H}_{t+1}(\boldsymbol{q}) =
\mathcal{H}_t(\boldsymbol{q}) + \Delta\mathcal{H}_t(\boldsymbol{q})$. -/
theorem logHessian_succ (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P) :
    logHessian a σ Δt X Y (t + 1) q =
      logHessian a σ Δt X Y t q + logHessianStep a σ Δt X Y t q := by
  ext k l
  have h1 : ContDiffAt ℝ 2 (logContrastLoss a σ Δt X Y t) q :=
    contDiffAt_logContrastLoss hreg hΔt X Y t hq
  have h2 : ContDiffAt ℝ 2 (fun q' ↦ contrastStep a σ Δt X Y t (paramExp q')) q :=
    (contDiffAt_contrastStep hreg hΔt X Y t hq).comp q
      (contDiff_paramExp.contDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
  have hsum : logContrastLoss a σ Δt X Y (t + 1) =
      fun q' ↦ ∑ b : Fin 2, if b = 0 then logContrastLoss a σ Δt X Y t q'
        else contrastStep a σ Δt X Y t (paramExp q') := by
    funext q'
    simp [Fin.sum_univ_two, logContrastLoss]
  simp only [logHessian, logHessianStep, Matrix.add_apply, Matrix.of_apply, hsum]
  rw [paramPart2_sum (fun b _ ↦ by
    fin_cases b
    · simpa using h1
    · simpa using h2) k l]
  simp [Fin.sum_univ_two]

/-- Chain-rule decomposition of the log-Hessian:
$\mathcal{H}_t(\boldsymbol{q}) = D(\boldsymbol{p})^\top \tilde{\mathcal{H}}_t(\boldsymbol{p})
D(\boldsymbol{p}) + D(\boldsymbol{p})^\top \mathrm{diag}(\nabla_{\boldsymbol{p}}
\mathcal{L}_t(\boldsymbol{p}))$ for $\boldsymbol{p} = \exp(\boldsymbol{q}) \in \mathcal{P}$. -/
theorem logHessian_eq_chain_rule (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P) :
    logHessian a σ Δt X Y t q =
      (paramDiag (paramExp q))ᵀ * rawHessian a σ Δt X Y t (paramExp q) *
        paramDiag (paramExp q) +
      (paramDiag (paramExp q))ᵀ *
        Matrix.diagonal (fun k ↦ contrastGrad a σ Δt X Y t (paramExp q) k) := by
  ext k l
  have hloss := contDiffAt_contrastLoss hreg hΔt X Y t hq
  have hp1 := paramPart_contrastLoss_eq_contrastGrad hreg hΔt X Y t hq k
  have hp2 := paramPart2_contrastLoss_eq_rawHessian hreg hΔt X Y t hq k l
  have hdef : paramPart2 (logContrastLoss a σ Δt X Y t) k l q =
      paramPart2 (fun q' ↦ contrastLoss a σ Δt X Y t (paramExp q')) k l q := rfl
  simp only [logHessian, Matrix.of_apply, hdef, paramPart2_comp_paramExp hloss k l,
    hp1, hp2, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, paramDiag,
    Matrix.diagonal_apply]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, zero_mul, mul_ite, mul_zero,
    eq_comm]
  split_ifs with hkl
  · subst hkl
    ring
  · ring

/-- The log-Hessian matrix $\mathcal{H}_t(\boldsymbol{q})$ is symmetric whenever
$\exp(\boldsymbol{q}) \in \mathcal{P}$. -/
theorem logHessian_isSymm (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (t : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P) :
    (logHessian a σ Δt X Y t q).IsSymm := by
  ext k l
  exact paramPart2_comm_of_contDiffAt (contDiffAt_logContrastLoss hreg hΔt X Y t hq) l k

/-- At any interior local minimum $p \in \mathcal{P}$ of $\mathcal{L}_T$, the gradient
$\nabla_{\boldsymbol{p}} \mathcal{L}_T(\boldsymbol{p})$ vanishes. -/
theorem contrastGrad_eq_zero_of_isLocalMin (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (T : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P)
    (hmin : IsLocalMin (contrastLoss a σ Δt X Y T) p) :
    contrastGrad a σ Δt X Y T p = 0 := by
  refine PiLp.ext fun k ↦ ?_
  rw [← paramPart_contrastLoss_eq_contrastGrad hreg hΔt X Y T hp k, paramPart_eq_fderiv,
    hmin.fderiv_eq_zero]
  simp

/-- At any interior local minimum $p \in \mathcal{P}$ of $\mathcal{L}_T$, the raw Hessian
$\tilde{\mathcal{H}}_T(\boldsymbol{p})$ is positive semidefinite. -/
theorem rawHessian_posSemidef_of_isLocalMin (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (T : ℕ)
    {p : EuclideanSpace ℝ (Fin d_p)} (hp : p ∈ P)
    (hmin : IsLocalMin (contrastLoss a σ Δt X Y T) p) :
    (rawHessian a σ Δt X Y T p).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · simpa [Matrix.isHermitian_iff_isSymm] using rawHessian_isSymm hreg Δt X Y T hp
  · set w : EuclideanSpace ℝ (Fin d_p) := WithLp.toLp 2 v
    have hquad : star v ⬝ᵥ (rawHessian a σ Δt X Y T p *ᵥ v) =
        fderiv ℝ (fderiv ℝ (contrastLoss a σ Δt X Y T)) p w w := by
      rw [fderiv_fderiv_apply_self_eq_sum (contDiffAt_contrastLoss hreg hΔt X Y T hp) w]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [paramPart2_contrastLoss_eq_rawHessian hreg hΔt X Y T hp k l]
      change v k * (rawHessian a σ Δt X Y T p k l * v l) =
        rawHessian a σ Δt X Y T p k l * v k * v l
      ring
    rw [hquad]
    let F := contrastLoss a σ Δt X Y T
    have hF : ContDiffAt ℝ 2 F p := contDiffAt_contrastLoss hreg hΔt X Y T hp
    let γ : ℝ → EuclideanSpace ℝ (Fin d_p) := fun t ↦ p + t • w
    let g : ℝ → ℝ := fun t ↦ F (γ t)
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = p := by simp [γ]
    have hγ_deriv : ∀ t, HasDerivAt γ w t := fun t ↦
      by simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add p
    have hg_min : IsLocalMin g 0 := (hγ0 ▸ hmin).comp_of_tendsto (hγ_cont.tendsto 0)
    have hF_ev : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ F y :=
      ((hF.of_le one_le_two).eventually (by simp)).mono fun _ hy ↦
        hy.differentiableAt one_ne_zero
    have hg_ev : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ g t :=
      ((hγ_cont.tendsto' 0 p hγ0).eventually hF_ev).mono fun t ht ↦
        ht.comp t (hγ_deriv t).differentiableAt
    have hdg_ev : deriv g =ᶠ[𝓝 0] fun t ↦ fderiv ℝ F (γ t) w := by
      filter_upwards [(hγ_cont.tendsto' 0 p hγ0).eventually hF_ev] with t ht
      exact (ht.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)).deriv
    have hd2g : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) p w w) 0 :=
      ((hF.hasFDerivAt_fderiv_apply le_rfl w).comp_hasDerivAt_of_eq 0
        (hγ_deriv 0) hγ0.symm).congr_of_eventuallyEq hdg_ev
    by_contra! hneg
    have hslope : Tendsto (fun t ↦ t⁻¹ * (deriv g t - deriv g 0)) (𝓝[>] 0)
        (𝓝 (fderiv ℝ (fderiv ℝ F) p w w)) := by
      simpa only [zero_add, smul_eq_mul] using
        hd2g.tendsto_slope_zero.mono_left
          (nhdsWithin_mono 0 (s := Set.Ioi 0) fun _ ht ↦ ne_of_gt ht)
    have hall : ∀ᶠ t in 𝓝[>] 0, deriv g t < 0 ∧ DifferentiableAt ℝ g t ∧ g 0 ≤ g t := by
      filter_upwards [hslope.eventually (Iio_mem_nhds hneg), self_mem_nhdsWithin,
        nhdsWithin_le_nhds hg_ev, nhdsWithin_le_nhds hg_min] with t ht_sl ht_pos ht_diff ht_min
      rw [hg_min.deriv_eq_zero, sub_zero] at ht_sl
      exact ⟨(mul_neg_iff.mp ht_sl).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (not_lt.mpr (inv_nonneg.mpr ht_pos.le))), ht_diff, ht_min⟩
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hall)
    have hr : ∀ {t : ℝ}, dist t 0 < r → 0 < t →
        deriv g t < 0 ∧ DifferentiableAt ℝ g t ∧ g 0 ≤ g t :=
      fun hdist ht_pos ↦ hr_sub (Metric.mem_ball.mpr hdist) ht_pos
    let δ : ℝ := r / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    have hδ_lt : δ < r := half_lt_self hr_pos
    have hδ_ball : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact hδ_lt
    have hcont : ContinuousOn g (Set.Icc 0 δ) := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · exact hg_ev.self_of_nhds.continuousAt.continuousWithinAt
      · have hdist : dist t 0 < r := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; linarith [ht.2, hδ_lt]
        exact (hr hdist ht_pos).2.1.continuousAt.continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt g (deriv g t) t := by
      intro t ht
      have hdist : dist t 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2, hδ_lt]
      exact (hr hdist ht.1).2.1.hasDerivAt
    obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hδ_pos hcont hderiv
    have hc_dist : dist c 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2, hδ_lt]
    have hc_neg : deriv g c < 0 := (hr hc_dist hc.1).1
    have hδ_nonneg : 0 ≤ (g δ - g 0) / (δ - 0) :=
      div_nonneg (sub_nonneg.mpr (hr hδ_ball hδ_pos).2.2) (sub_nonneg.mpr hδ_pos.le)
    linarith

/-- At any stationary point $\boldsymbol{p} = \exp(\boldsymbol{q}) \in \mathcal{P}$ where
$\nabla_{\boldsymbol{p}} \mathcal{L}_T(\boldsymbol{p}) = 0$ and
$\tilde{\mathcal{H}}_T(\boldsymbol{p}) \succeq 0$, the log-Hessian
$\mathcal{H}_T(\boldsymbol{q})$ is positive semidefinite. -/
theorem logHessian_posSemidef_of_stationary_psd (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (T : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P)
    (hgrad : contrastGrad a σ Δt X Y T (paramExp q) = 0)
    (hpsd : (rawHessian a σ Δt X Y T (paramExp q)).PosSemidef) :
    (logHessian a σ Δt X Y T q).PosSemidef := by
  rw [logHessian_eq_chain_rule hreg hΔt X Y T hq]
  have hdiag_zero : Matrix.diagonal (fun k ↦ contrastGrad a σ Δt X Y T (paramExp q) k) = 0 := by
    ext k l
    simp [hgrad]
  rw [hdiag_zero, Matrix.mul_zero, add_zero]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpsd.conjTranspose_mul_mul_same (paramDiag (paramExp q))

/-- At any interior local minimum $\boldsymbol{p} = \exp(\boldsymbol{q}) \in \mathcal{P}$ of
$\mathcal{L}_T$, the log-Hessian $\mathcal{H}_T(\boldsymbol{q})$ is positive semidefinite. -/
theorem logHessian_posSemidef_of_isLocalMin (hreg : IsSdeRegular a σ P)
    {Δt : ℝ} (hΔt : 0 < Δt) (X : ℕ → EuclideanSpace ℝ (Fin N))
    (Y : ℕ → EuclideanSpace ℝ (Fin d_a)) (T : ℕ)
    {q : EuclideanSpace ℝ (Fin d_p)} (hq : paramExp q ∈ P)
    (hmin : IsLocalMin (contrastLoss a σ Δt X Y T) (paramExp q)) :
    (logHessian a σ Δt X Y T q).PosSemidef :=
  logHessian_posSemidef_of_stationary_psd hreg hΔt X Y T hq
    (contrastGrad_eq_zero_of_isLocalMin hreg hΔt X Y T hq hmin)
    (rawHessian_posSemidef_of_isLocalMin hreg hΔt X Y T hq hmin)

end LogHessianTheorems

/-! ### 7. Worst Relative Estimation Error -/

/-- Worst coordinatewise logarithmic relative error
$e^{\mathrm{worst}}(\hat{\boldsymbol{p}}, \boldsymbol{p}^*) :=
\max_{1 \le k \le d_p} \left| \log \frac{\hat{p}_k}{p_k^*} \right|$. -/
noncomputable def worstRelError {d_p : ℕ} (p_hat p_star : EuclideanSpace ℝ (Fin d_p)) : ℝ :=
  if h : 0 < d_p then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |Real.log (p_hat k / p_star k)|)
  else 0

/-- Definitional equality for `worstRelError`. -/
theorem worstRelError_def {d_p : ℕ} (p_hat p_star : EuclideanSpace ℝ (Fin d_p)) :
    worstRelError p_hat p_star =
      if h : 0 < d_p then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |Real.log (p_hat k / p_star k)|)
      else 0 := rfl

/-- On the positive orthant $\mathbb{R}_{>0}^{d_p}$ ($d_p > 0$), `worstRelError` equals the
supremum of $|\log \hat{p}_k - \log p_k^*| = |\hat{q}_k - q_k^*|$. -/
theorem worstRelError_eq_sup_abs_log_sub {d_p : ℕ} (h : 0 < d_p)
    {p_hat p_star : EuclideanSpace ℝ (Fin d_p)}
    (hp_hat : p_hat ∈ positiveOrthant d_p) (hp_star : p_star ∈ positiveOrthant d_p) :
    worstRelError p_hat p_star =
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩
        (fun k ↦ |Real.log (p_hat k) - Real.log (p_star k)|) := by
  unfold worstRelError
  split_ifs
  refine Finset.sup'_congr (H := ⟨⟨0, h⟩, Finset.mem_univ _⟩) rfl fun k _ ↦ ?_
  rw [Real.log_div (hp_hat k).ne' (hp_star k).ne']

/-- In log-coordinates $\boldsymbol{q} = \log \boldsymbol{p}$, `worstRelError` is the $\ell^\infty$
distance $\max_k |\hat{q}_k - q_k^*|$. -/
theorem worstRelError_paramExp {d_p : ℕ} (h : 0 < d_p)
    (q_hat q_star : EuclideanSpace ℝ (Fin d_p)) :
    worstRelError (paramExp q_hat) (paramExp q_star) =
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun k ↦ |q_hat k - q_star k|) := by
  rw [worstRelError_eq_sup_abs_log_sub h (paramExp_mem_positiveOrthant q_hat)
    (paramExp_mem_positiveOrthant q_star)]
  refine Finset.sup'_congr (H := ⟨⟨0, h⟩, Finset.mem_univ _⟩) rfl fun k _ ↦ ?_
  simp

/-- The worst relative error is always nonnegative. -/
theorem worstRelError_nonneg {d_p : ℕ} (p_hat p_star : EuclideanSpace ℝ (Fin d_p)) :
    0 ≤ worstRelError p_hat p_star := by
  unfold worstRelError
  split_ifs with h
  · exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun k ↦ |Real.log (p_hat k / p_star k)|) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- The worst relative error between a parameter vector and itself is zero. -/
@[simp, grind =]
theorem worstRelError_self {d_p : ℕ} (p : EuclideanSpace ℝ (Fin d_p)) :
    worstRelError p p = 0 := by
  unfold worstRelError
  split_ifs with h
  · refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
    · by_cases hk : p k = 0
      · simp [hk]
      · simp [div_self hk]
    · exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun k ↦ |Real.log (p k / p k)|) (Finset.mem_univ ⟨0, h⟩))
  · rfl

/-- The worst relative error is symmetric in $\hat{\boldsymbol{p}}$ and $\boldsymbol{p}^*$. -/
theorem worstRelError_symm {d_p : ℕ} (p_hat p_star : EuclideanSpace ℝ (Fin d_p)) :
    worstRelError p_hat p_star = worstRelError p_star p_hat := by
  unfold worstRelError
  split_ifs with h
  · refine Finset.sup'_congr (H := ⟨⟨0, h⟩, Finset.mem_univ _⟩) rfl fun k _ ↦ ?_
    have hinv : p_star k / p_hat k = (p_hat k / p_star k)⁻¹ := (inv_div _ _).symm
    rw [hinv, Real.log_inv, abs_neg]
  · rfl

/-- The worst relative error satisfies the triangle inequality on the positive orthant. -/
theorem worstRelError_triangle {d_p : ℕ}
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin d_p)}
    (hp₁ : p₁ ∈ positiveOrthant d_p) (hp₂ : p₂ ∈ positiveOrthant d_p)
    (hp₃ : p₃ ∈ positiveOrthant d_p) :
    worstRelError p₁ p₃ ≤ worstRelError p₁ p₂ + worstRelError p₂ p₃ := by
  unfold worstRelError
  split_ifs with h
  · refine Finset.sup'_le _ _ fun k _ ↦ ?_
    rw [Real.log_div (hp₁ k).ne' (hp₃ k).ne']
    have hsplit : Real.log (p₁ k) - Real.log (p₃ k) =
        Real.log (p₁ k / p₂ k) + Real.log (p₂ k / p₃ k) := by
      rw [Real.log_div (hp₁ k).ne' (hp₂ k).ne', Real.log_div (hp₂ k).ne' (hp₃ k).ne']
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add
      (Finset.le_sup' (fun k ↦ |Real.log (p₁ k / p₂ k)|) (Finset.mem_univ k))
      (Finset.le_sup' (fun k ↦ |Real.log (p₂ k / p₃ k)|) (Finset.mem_univ k)))
  · simp

/-- On the positive orthant, `worstRelError p_hat p_star = 0` if and only if
`p_hat = p_star`. -/
theorem worstRelError_eq_zero_iff {d_p : ℕ}
    {p_hat p_star : EuclideanSpace ℝ (Fin d_p)}
    (hp_hat : p_hat ∈ positiveOrthant d_p) (hp_star : p_star ∈ positiveOrthant d_p) :
    worstRelError p_hat p_star = 0 ↔ p_hat = p_star := by
  unfold worstRelError
  split_ifs with h
  · constructor
    · intro hzero
      refine PiLp.ext fun k ↦ ?_
      have hk_le : |Real.log (p_hat k / p_star k)| ≤ 0 := by
        simpa [hzero] using
          Finset.le_sup' (fun j ↦ |Real.log (p_hat j / p_star j)|) (Finset.mem_univ k)
      have hk_abs : |Real.log (p_hat k / p_star k)| = 0 := le_antisymm hk_le (abs_nonneg _)
      have hk_log : Real.log (p_hat k / p_star k) = 0 := abs_eq_zero.mp hk_abs
      have hk_div : p_hat k / p_star k = 1 := by
        have hpos : 0 < p_hat k / p_star k := div_pos (hp_hat k) (hp_star k)
        rcases Real.log_eq_zero.mp hk_log with h0 | h1 | hm1
        · linarith
        · exact h1
        · linarith
      exact (div_eq_one_iff_eq (hp_star k).ne').mp hk_div
    · rintro rfl
      refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ ?_) ?_
      · simp [div_self (hp_hat k).ne']
      · exact le_trans (abs_nonneg _)
          (Finset.le_sup' (fun k ↦ |Real.log (p_hat k / p_hat k)|) (Finset.mem_univ ⟨0, h⟩))
  · push Not at h
    have hd0 : d_p = 0 := Nat.eq_zero_of_le_zero h
    subst hd0
    exact ⟨fun _ ↦ PiLp.ext fun k ↦ Fin.elim0 k, fun _ ↦ rfl⟩

/-! ### 8. Concrete Benchmark Verification (Ornstein--Uhlenbeck SDE) -/

/-- Drift coefficient $a(x, y, p)_i = -p_0 x_i$ of the two-agent linear damping SDE with
decay rate $p_0 > 0$. -/
noncomputable def ouDrift (x : EuclideanSpace ℝ (Fin 2))
    (_ : EuclideanSpace ℝ (Fin 1)) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℝ :=
  -p 0 * x i

/-- Definitional equality for `ouDrift`. -/
theorem ouDrift_def (x : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ouDrift x y p i = -p 0 * x i := rfl

/-- Diffusion coefficient $\sigma(x, y, p)_i = p_1$ of the two-agent linear damping SDE with
noise intensity $p_1 > 0$. -/
noncomputable def ouDiffusion (_ : EuclideanSpace ℝ (Fin 2))
    (_ : EuclideanSpace ℝ (Fin 1)) (p : EuclideanSpace ℝ (Fin 2)) (_ : Fin 2) : ℝ :=
  p 1

/-- Definitional equality for `ouDiffusion`. -/
theorem ouDiffusion_def (x : EuclideanSpace ℝ (Fin 2))
    (y : EuclideanSpace ℝ (Fin 1)) (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ouDiffusion x y p i = p 1 := rfl

/-- The two-parameter Ornstein--Uhlenbeck drift and diffusion satisfy `IsSdeRegular` on
`positiveOrthant 2`. -/
theorem ou_isSdeRegular : IsSdeRegular ouDrift ouDiffusion (positiveOrthant 2) := by
  refine ⟨isOpen_positiveOrthant 2, Set.Subset.rfl, fun _ _ p hp _ ↦ hp 1, ?_, ?_⟩
  · intro x _ i
    exact (((contDiff_piLp_apply (p := 2) (i := (0 : Fin 2))).neg.mul
      contDiff_const).of_le le_top).contDiffOn
  · intro _ _ _
    exact ((contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))).of_le le_top).contDiffOn

/-- Concrete non-vacuity benchmark: on a two-agent, two-parameter Ornstein--Uhlenbeck SDE
($N = 2, d_a = 1, d_p = 2, \mathcal{P} = \mathbb{R}_{>0}^2$) with $\Delta t = 1/2$ and $T = 1$,
$\boldsymbol{q} = \boldsymbol{0}$ ($\boldsymbol{p} = (1, 1) \in \mathcal{P}$) is a stationary
point of $\mathcal{L}_1$ with positive semidefinite raw Hessian and log-Hessian. -/
theorem exists_stationary_psd_ou_benchmark :
    ∃ (X : ℕ → EuclideanSpace ℝ (Fin 2)) (Y : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsSdeRegular ouDrift ouDiffusion (positiveOrthant 2) ∧
      paramExp (0 : EuclideanSpace ℝ (Fin 2)) ∈ positiveOrthant 2 ∧
      contrastGrad ouDrift ouDiffusion (1 / 2) X Y 1 (paramExp 0) = 0 ∧
      (rawHessian ouDrift ouDiffusion (1 / 2) X Y 1 (paramExp 0)).PosSemidef ∧
      (logHessian ouDrift ouDiffusion (1 / 2) X Y 1 0).PosSemidef := by
  let X : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    match n with
    | 0 => WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else 0)
    | _ => WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  let Y : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let p₀ : EuclideanSpace ℝ (Fin 2) := paramExp 0
  have hp₀ : p₀ ∈ positiveOrthant 2 := paramExp_mem_positiveOrthant 0
  have hreg := ou_isSdeRegular
  have hda2 : ∀ (k : Fin 2) (p : EuclideanSpace ℝ (Fin 2)),
      paramPart (fun p' ↦ -(p'.ofLp 0 * 2)) k p = if k = 0 then -2 else 0 := by
    intro k p
    have hd : DifferentiableAt ℝ (fun p' : EuclideanSpace ℝ (Fin 2) ↦ -(p'.ofLp 0 * 2)) p :=
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).differentiableAt.mul_const 2).neg
    have hsl : HasDerivAt
        (fun t : ℝ ↦ -((p + t • EuclideanSpace.single k (1 : ℝ)).ofLp 0 * 2))
        (if k = 0 then -2 else 0) 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ (p + t • EuclideanSpace.single k (1 : ℝ)).ofLp 0)
          (if k = 0 then 1 else 0) 0 := by
        simpa [PiLp.single_apply, eq_comm] using
          ((hasDerivAt_id (0 : ℝ)).const_mul (if (0 : Fin 2) = k then (1 : ℝ) else 0)).const_add
            (p.ofLp 0)
      convert (hc.mul_const 2).neg using 1
      split_ifs <;> ring
    exact paramPart_eq_of_hasDerivAt_slice hd k hsl
  have hda0 : ∀ (k : Fin 2) (p : EuclideanSpace ℝ (Fin 2)),
      paramPart (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) k p = 0 := by
    intro k p
    rw [paramPart_eq_fderiv, fderiv_const_apply]
    simp
  have hds : ∀ (k : Fin 2) (p : EuclideanSpace ℝ (Fin 2)),
      paramPart (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p'.ofLp 1) k p =
        if k = 1 then 1 else 0 := by
    intro k p
    have hd : DifferentiableAt ℝ (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p'.ofLp 1) p :=
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    have hsl : HasDerivAt
        (fun t : ℝ ↦ (p + t • EuclideanSpace.single k (1 : ℝ)).ofLp 1)
        (if k = 1 then 1 else 0) 0 := by
      simpa [PiLp.single_apply, eq_comm] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (if (1 : Fin 2) = k then (1 : ℝ) else 0)).const_add
          (p.ofLp 1)
    exact paramPart_eq_of_hasDerivAt_slice hd k hsl
  have hd2a0 : ∀ (k l : Fin 2) (p : EuclideanSpace ℝ (Fin 2)),
      paramPart2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) k l p = 0 := by
    intro k l p
    have hconst : paramPart (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) l =
        fun _ ↦ (0 : ℝ) := funext fun p' ↦ hda0 l p'
    rw [paramPart2_eq_paramPart, hconst, paramPart_eq_fderiv, fderiv_const_apply]
    simp
  have hd2s : ∀ (k l : Fin 2) (p : EuclideanSpace ℝ (Fin 2)),
      paramPart2 (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p'.ofLp 1) k l p = 0 := by
    intro k l p
    have hconst : paramPart (fun p' : EuclideanSpace ℝ (Fin 2) ↦ p'.ofLp 1) l =
        fun _ ↦ if l = 1 then 1 else 0 := funext fun p' ↦ hds l p'
    rw [paramPart2_eq_paramPart, hconst, paramPart_eq_fderiv, fderiv_const_apply]
    simp
  have hgrad : contrastGrad ouDrift ouDiffusion (1 / 2) X Y 1 p₀ = 0 := by
    refine PiLp.ext fun k ↦ ?_
    simp only [contrastGrad_apply, Finset.sum_range_one, contrastGradStep, PiLp.toLp_apply,
      Fin.sum_univ_two, Fin.isValue, p₀, paramExp_apply, PiLp.zero_apply, Real.exp_zero,
      qmleResidual, ouDrift, ouDiffusion, X]
    norm_num
    simp only [hda0, hds]
    fin_cases k <;> norm_num
  have hraw_eq : rawHessian ouDrift ouDiffusion (1 / 2) X Y 1 p₀ =
      Matrix.diagonal (fun k : Fin 2 ↦ if k = 0 then (2 : ℝ) else 4) := by
    ext k l
    simp only [rawHessian, Finset.sum_range_one, rawHessianStep, Matrix.of_apply,
      Fin.sum_univ_two, Fin.isValue, p₀, paramExp_apply, PiLp.zero_apply, Real.exp_zero,
      qmleResidual, ouDrift, ouDiffusion, X, Matrix.diagonal_apply]
    norm_num
    simp only [hda2, hda0, hds, hd2a0, hd2s]
    fin_cases k <;> fin_cases l <;> norm_num
  have hpsd : (rawHessian ouDrift ouDiffusion (1 / 2) X Y 1 p₀).PosSemidef := by
    rw [hraw_eq]
    refine Matrix.PosSemidef.diagonal fun k ↦ ?_
    fin_cases k <;> norm_num
  exact ⟨X, Y, hreg, hp₀, hgrad, hpsd,
    logHessian_posSemidef_of_stationary_psd hreg (by norm_num) X Y 1 hp₀ hgrad hpsd⟩

end Papers.arxiv_2610_38615
