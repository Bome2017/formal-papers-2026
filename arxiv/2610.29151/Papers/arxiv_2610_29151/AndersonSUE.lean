module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Nagae, "A Link-Based Algorithm for
   Stochastic User Equilibrium with Bounded Choice and Local Detour Threshold", arXiv:2610.29151,
   https://arxiv.org/abs/2610.29151. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.DifferenceCoordinates
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Algebra.Order.Star.Real
public import TauCeti.Combinatorics.Network.Basic

/-!
# Anderson Acceleration for Link-Based BCM-LDT Stochastic User Equilibrium (`arXiv:2610.29151`)

This module formalizes Section 3 (`\label{sec:anderson}`, lines 156–181) of Takeshi Nagae,
*A Link-Based Algorithm for Stochastic User Equilibrium with Bounded Choice and Local Detour
Threshold* (`bcmldt.tex`, `arXiv:2610.29151`), formulating
link-based Anderson acceleration on directed-network link-flow assignments `TauCeti.Assignment Q ℝ`,
its equivalence to unconstrained difference-coordinate and Euclidean matrix least-squares problems,
the positive-part projection safeguard, and the monotone step-halving/restart safeguard of
Algorithm 2.

## Main declarations

- **Canonical Euclidean link-flow isomorphism**: `Papers.arxiv_2610_29151.LinkIndex`,
  `Papers.arxiv_2610_29151.assignmentEquivEuclidean`,
  `Papers.arxiv_2610_29151.assignmentInnerForm`,
  `Papers.arxiv_2610_29151.isInnerProductForm_assignmentInnerForm`,
  `Papers.arxiv_2610_29151.formNorm_assignmentInnerForm`,
  `Papers.arxiv_2610_29151.formNorm_assignmentInnerForm_sq`.
- **Difference-form Anderson update (`\eqref{eq:anderson}`) and MSA specialization**:
  `Papers.arxiv_2610_29151.sDiff`, `Papers.arxiv_2610_29151.yDiff`,
  `Papers.arxiv_2610_29151.bcmAndersonDir`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate`, `Papers.arxiv_2610_29151.msaStep`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_eq_andersonStep`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_depth_zero`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_depth_zero_eq_msaStep`,
  `Papers.arxiv_2610_29151.bcmAndersonDir_eq_zero_of_fixedPt`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_eq_of_fixedPt`.
- **Least-squares equivalence and Moore–Penrose minimum-norm parameters**:
  `Papers.arxiv_2610_29151.residualDiffMatrix`,
  `Papers.arxiv_2610_29151.assignmentResidualDiffMatrix`,
  `Papers.arxiv_2610_29151.norm_sub_sum_smul_eq_norm_toEuclideanLin`,
  `Papers.arxiv_2610_29151.isLeastSquaresSol_iff_isAndersonDiffMinimizer`,
  `Papers.arxiv_2610_29151.isLeastSquaresSol_iff_isAndersonMinimizer`,
  `Papers.arxiv_2610_29151.isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer`,
  `Papers.arxiv_2610_29151.minNormAndersonDiffParams`,
  `Papers.arxiv_2610_29151.existsUnique_minNorm_andersonDiffParams`,
  `Papers.arxiv_2610_29151.existsUnique_isAndersonDiffMinimizer_assignment_of_linearIndependent`.
- **Positive-part projection safeguard (Footnote a)**:
  `Papers.arxiv_2610_29151.posPartAssignment`, `Papers.arxiv_2610_29151.projectedUpdate`,
  `Papers.arxiv_2610_29151.projectedCostMap`,
  `Papers.arxiv_2610_29151.posPartAssignment_nonneg`,
  `Papers.arxiv_2610_29151.posPartAssignment_eq_self`,
  `Papers.arxiv_2610_29151.fixedPt_projected_iff`,
  `Papers.arxiv_2610_29151.projectedUpdate_nonneg`.
- **Algorithm 2 and step-halving/restart safeguard (Footnote b)**:
  `Papers.arxiv_2610_29151.relativeResidualNorm`,
  `Papers.arxiv_2610_29151.relativeResidualNorm_lt_iff`,
  `Papers.arxiv_2610_29151.stepHalve`, `Papers.arxiv_2610_29151.HasBoundedHalvingDescent`,
  `Papers.arxiv_2610_29151.IsMonotoneHalvingStep`,
  `Papers.arxiv_2610_29151.safeguardedAndersonStep`,
  `Papers.arxiv_2610_29151.norm_andersonResidual_safeguardedStep_lt`,
  `Papers.arxiv_2610_29151.safeguardedAndersonStep_eq_of_fixedPt`,
  `Papers.arxiv_2610_29151.bcmHistoryWindow`, `Papers.arxiv_2610_29151.IsBcmSUETrajectory`.
- **Concrete 2-link network witnesses**: `Papers.arxiv_2610_29151.TwoLinkHom`,
  `Papers.arxiv_2610_29151.twoLinkFlowMap`,
  `Papers.arxiv_2610_29151.exists_twoLink_anderson_witness`,
  `Papers.arxiv_2610_29151.exists_not_twoLink_leastSquares_witness`.

## Source correspondence

- Section 3, MSA/MSWA footnote, and Eq. `\eqref{eq:anderson}`
  (`bcmldt.tex`, lines 156–162): `Papers.arxiv_2610_29151.sDiff`,
  `Papers.arxiv_2610_29151.yDiff`,
  `Papers.arxiv_2610_29151.bcmAndersonDir`, `Papers.arxiv_2610_29151.bcmAndersonUpdate`,
  `Papers.arxiv_2610_29151.msaStep`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_eq_andersonStep`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_depth_zero`,
  `Papers.arxiv_2610_29151.bcmAndersonUpdate_depth_zero_eq_msaStep`,
  `Papers.arxiv_2610_29151.isLeastSquaresSol_iff_isAndersonDiffMinimizer`,
  `Papers.arxiv_2610_29151.isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer`,
  `Papers.arxiv_2610_29151.existsUnique_minNorm_andersonDiffParams`.
- Algorithm 2 (`\label{alg:sue}`, `bcmldt.tex`, lines 166–176):
  `Papers.arxiv_2610_29151.relativeResidualNorm`,
  `Papers.arxiv_2610_29151.relativeResidualNorm_lt_iff`,
  `Papers.arxiv_2610_29151.bcmHistoryWindow`, `Papers.arxiv_2610_29151.IsBcmSUETrajectory`.
- Footnote a (`bcmldt.tex`, line 179): `Papers.arxiv_2610_29151.posPartAssignment`,
  `Papers.arxiv_2610_29151.projectedUpdate`, `Papers.arxiv_2610_29151.projectedCostMap`,
  `Papers.arxiv_2610_29151.fixedPt_projected_iff`.
- Footnote b (`bcmldt.tex`, line 180): `Papers.arxiv_2610_29151.stepHalve`,
  `Papers.arxiv_2610_29151.HasBoundedHalvingDescent`,
  `Papers.arxiv_2610_29151.IsMonotoneHalvingStep`,
  `Papers.arxiv_2610_29151.safeguardedAndersonStep`,
  `Papers.arxiv_2610_29151.norm_andersonResidual_safeguardedStep_lt`,
  `Papers.arxiv_2610_29151.safeguardedAndersonStep_eq_of_fixedPt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29151

/-! ### Canonical Euclidean link-flow isomorphism -/

section LinkFlowEuclidean

/-- Sigma index type `(u, v, e)` enumerating all directed links `e : Q u v` of a network arrow
family `Q : V → V → Type*`. -/
abbrev LinkIndex {V : Type*} (Q : V → V → Type*) :=
  (u : V) × (v : V) × Q u v

section Equiv

variable {V : Type*} {Q : V → V → Type*}

/-- Canonical $\mathbb{R}$-linear equivalence identifying real link-flow assignments
`TauCeti.Assignment Q ℝ` with `EuclideanSpace ℝ (LinkIndex Q)`. -/
def assignmentEquivEuclidean :
    TauCeti.Assignment Q ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (LinkIndex Q) where
  toFun x := WithLp.toLp 2 (fun a : LinkIndex Q ↦ x a.2.2)
  map_add' x y := by ext a; rfl
  map_smul' c x := by ext a; rfl
  invFun v _ _ e := v ⟨_, _, e⟩
  left_inv x := by funext u v e; rfl
  right_inv v := by ext a; rcases a with ⟨u, v', e⟩; rfl

/-- Explicit formula unfolding `assignmentEquivEuclidean`. -/
lemma assignmentEquivEuclidean_def :
    (assignmentEquivEuclidean (Q := Q) :
        TauCeti.Assignment Q ℝ → EuclideanSpace ℝ (LinkIndex Q)) =
      fun x ↦ WithLp.toLp 2 (fun a : LinkIndex Q ↦ x a.2.2) :=
  rfl

/-- Coordinate evaluation of `assignmentEquivEuclidean` at a link index `a : LinkIndex Q`. -/
@[simp, grind =]
lemma assignmentEquivEuclidean_apply (x : TauCeti.Assignment Q ℝ) (a : LinkIndex Q) :
    assignmentEquivEuclidean x a = x a.2.2 :=
  rfl

/-- Coordinate evaluation of `assignmentEquivEuclidean.symm` on an arrow `e : Q u u'`. -/
@[simp, grind =]
lemma assignmentEquivEuclidean_symm_apply (v : EuclideanSpace ℝ (LinkIndex Q))
    {u u' : V} (e : Q u u') :
    assignmentEquivEuclidean.symm v e = v ⟨u, u', e⟩ :=
  rfl

end Equiv

section InnerForm

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]

/-- Standard $\ell_2$ inner-product bilinear form on link-flow assignments `TauCeti.Assignment Q ℝ`
obtained by pulling back `innerₗ (EuclideanSpace ℝ (LinkIndex Q))` along
`assignmentEquivEuclidean`. -/
noncomputable def assignmentInnerForm :
    TauCeti.Assignment Q ℝ →ₗ[ℝ] TauCeti.Assignment Q ℝ →ₗ[ℝ] ℝ :=
  (innerₗ (EuclideanSpace ℝ (LinkIndex Q))).compl₁₂
    assignmentEquivEuclidean.toLinearMap assignmentEquivEuclidean.toLinearMap

/-- Explicit formula unfolding `assignmentInnerForm`. -/
lemma assignmentInnerForm_def :
    assignmentInnerForm (Q := Q) =
      (innerₗ (EuclideanSpace ℝ (LinkIndex Q))).compl₁₂
        assignmentEquivEuclidean.toLinearMap assignmentEquivEuclidean.toLinearMap :=
  rfl

/-- Pointwise evaluation of `assignmentInnerForm` as the Euclidean inner product on
`EuclideanSpace ℝ (LinkIndex Q)`. -/
@[simp, grind =]
lemma assignmentInnerForm_apply (x y : TauCeti.Assignment Q ℝ) :
    assignmentInnerForm x y =
      inner ℝ (assignmentEquivEuclidean x) (assignmentEquivEuclidean y) :=
  rfl

/-- `assignmentInnerForm` is a symmetric positive-definite inner-product form on
`TauCeti.Assignment Q ℝ`. -/
theorem isInnerProductForm_assignmentInnerForm :
    IsInnerProductForm (assignmentInnerForm (Q := Q)) :=
  (isInnerProductForm_innerₗ (EuclideanSpace ℝ (LinkIndex Q))).compl₁₂
    assignmentEquivEuclidean.injective

/-- The quadratic norm induced by `assignmentInnerForm` equals the Euclidean $\ell_2$ norm under
`assignmentEquivEuclidean`. -/
@[simp, grind =]
lemma formNorm_assignmentInnerForm (x : TauCeti.Assignment Q ℝ) :
    formNorm (assignmentInnerForm (Q := Q)) x = ‖assignmentEquivEuclidean x‖ := by
  rw [assignmentInnerForm_def, formNorm_compl₁₂, formNorm_innerₗ]
  rfl

/-- Squared Euclidean norm formula on link-flow assignments:
`formNorm assignmentInnerForm x ^ 2 = ∑ a : LinkIndex Q, x a.2.2 ^ 2`. -/
theorem formNorm_assignmentInnerForm_sq (x : TauCeti.Assignment Q ℝ) :
    formNorm (assignmentInnerForm (Q := Q)) x ^ 2 = ∑ a : LinkIndex Q, x a.2.2 ^ 2 := by
  rw [formNorm_assignmentInnerForm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, assignmentEquivEuclidean_apply]

end InnerForm

end LinkFlowEuclidean

/-! ### Difference-form Anderson acceleration (`\eqref{eq:anderson}`) and MSA -/

section AndersonEq

section Differences

variable {E : Type*} [AddCommGroup E]

/-- Iterate difference $s_i = x_{i+1} - x_i$ in consecutive-difference Anderson acceleration. -/
def sDiff {m : ℕ} (u : Fin (m + 1) → E) (i : Fin m) : E :=
  u i.succ - u i.castSucc

/-- Explicit formula unfolding `sDiff`. -/
lemma sDiff_def {m : ℕ} (u : Fin (m + 1) → E) :
    sDiff u = fun i : Fin m ↦ u i.succ - u i.castSucc :=
  rfl

/-- Pointwise evaluation formula for `sDiff`. -/
@[simp, grind =]
lemma sDiff_apply {m : ℕ} (u : Fin (m + 1) → E) (i : Fin m) :
    sDiff u i = u i.succ - u i.castSucc :=
  rfl

/-- Residual difference $y_i = e_{i+1} - e_i$ with $e_j = G(u_j) - u_j$. -/
def yDiff {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (i : Fin m) : E :=
  andersonResidual G (u i.succ) - andersonResidual G (u i.castSucc)

/-- Explicit formula unfolding `yDiff`. -/
lemma yDiff_def {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) :
    yDiff G u = fun i : Fin m ↦
      andersonResidual G (u i.succ) - andersonResidual G (u i.castSucc) :=
  rfl

/-- Pointwise evaluation formula for `yDiff`. -/
@[simp, grind =]
lemma yDiff_apply {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (i : Fin m) :
    yDiff G u i = andersonResidual G (u i.succ) - andersonResidual G (u i.castSucc) :=
  rfl

end Differences

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Difference-form Anderson acceleration search direction:
$d_n = \omega e_n - \sum_{i=0}^{m-1} \eta_i (s_i + \omega y_i)$ with damping parameter
$\omega \in \mathbb{R}$. -/
def bcmAndersonDir {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (η : Fin m → ℝ) (ω : ℝ) : E :=
  ω • andersonResidual G (u (Fin.last m)) - ∑ i : Fin m, η i • (sDiff u i + ω • yDiff G u i)

/-- Explicit formula unfolding `bcmAndersonDir`. -/
lemma bcmAndersonDir_def {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonDir G u η ω =
      ω • andersonResidual G (u (Fin.last m)) -
        ∑ i : Fin m, η i • (sDiff u i + ω • yDiff G u i) :=
  rfl

/-- Evaluation formula for `bcmAndersonDir`. -/
@[simp, grind =]
lemma bcmAndersonDir_apply {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonDir G u η ω =
      ω • andersonResidual G (u (Fin.last m)) -
        ∑ i : Fin m, η i • (sDiff u i + ω • yDiff G u i) :=
  rfl

/-- Difference-form Anderson acceleration update $u_{\mathrm{next}} = u_m + d_n$. -/
def bcmAndersonUpdate {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (η : Fin m → ℝ) (ω : ℝ) : E :=
  u (Fin.last m) + bcmAndersonDir G u η ω

/-- Explicit formula unfolding `bcmAndersonUpdate`. -/
lemma bcmAndersonUpdate_def {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonUpdate G u η ω = u (Fin.last m) + bcmAndersonDir G u η ω :=
  rfl

/-- Evaluation formula for `bcmAndersonUpdate`. -/
@[simp, grind =]
lemma bcmAndersonUpdate_apply {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonUpdate G u η ω = u (Fin.last m) + bcmAndersonDir G u η ω :=
  rfl

/-- Method of successive averages / weighted averages (MSA/MSWA) update
$x_{\mathrm{next}} = x + \lambda (G(x) - x)$. -/
def msaStep (G : E → E) (x : E) (lam : ℝ) : E :=
  x + lam • andersonResidual G x

/-- Explicit formula unfolding `msaStep`. -/
lemma msaStep_def (G : E → E) (x : E) (lam : ℝ) :
    msaStep G x lam = x + lam • andersonResidual G x :=
  rfl

/-- Evaluation formula for `msaStep`. -/
@[simp, grind =]
lemma msaStep_apply (G : E → E) (x : E) (lam : ℝ) :
    msaStep G x lam = x + lam • andersonResidual G x :=
  rfl

/-- Exact bridge from the difference-form update `bcmAndersonUpdate` to the unit-sum damped
Anderson step `andersonStep` via `andersonDiffToWeight`. -/
theorem bcmAndersonUpdate_eq_andersonStep {m : ℕ} (G : E → E) (u : Fin (m + 1) → E)
    (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonUpdate G u η ω = andersonStep G u (andersonDiffToWeight η) ω := by
  rw [bcmAndersonUpdate_apply, bcmAndersonDir_apply, andersonStep_andersonDiffToWeight]
  have hsum :
      ∑ i : Fin m, η i • (sDiff u i + ω • yDiff G u i) =
        (∑ i : Fin m, η i • (u i.succ - u i.castSucc)) +
          ω • ∑ i : Fin m, η i •
            (andersonResidual G (u i.succ) - andersonResidual G (u i.castSucc)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sDiff_apply, yDiff_apply, smul_add, smul_comm (η i) ω]
  rw [hsum, smul_sub]
  abel

/-- Depth-$0$ ($m = 0$) reduction of the search direction: $d_0 = \omega e_0$. -/
lemma bcmAndersonDir_depth_zero (G : E → E) (u : Fin 1 → E) (η : Fin 0 → ℝ) (ω : ℝ) :
    bcmAndersonDir G u η ω = ω • andersonResidual G (u 0) := by
  simp [bcmAndersonDir_apply]

/-- Depth-$0$ ($m = 0$) reduction of the update: $u_{\mathrm{next}} = u_0 + \omega e_0$. -/
theorem bcmAndersonUpdate_depth_zero (G : E → E) (u : Fin 1 → E) (η : Fin 0 → ℝ) (ω : ℝ) :
    bcmAndersonUpdate G u η ω = u 0 + ω • andersonResidual G (u 0) := by
  simp [bcmAndersonUpdate_apply]

/-- At depth $m = 0$, the Anderson update coincides with the MSA/Picard relaxation step of
stepsize $\omega$. -/
theorem bcmAndersonUpdate_depth_zero_eq_msaStep (G : E → E) (u : Fin 1 → E) (η : Fin 0 → ℝ)
    (ω : ℝ) :
    bcmAndersonUpdate G u η ω = msaStep G (u 0) ω := by
  rw [bcmAndersonUpdate_depth_zero, msaStep_apply]

/-- At zero difference parameters $\eta = 0$, the search direction reduces to $\omega e_m$. -/
lemma bcmAndersonDir_zero_params {m : ℕ} (G : E → E) (u : Fin (m + 1) → E) (ω : ℝ) :
    bcmAndersonDir G u 0 ω = ω • andersonResidual G (u (Fin.last m)) := by
  simp [bcmAndersonDir_apply]

/-- Fixed-point preservation of the Anderson search direction: if $G(u^*) = u^*$ and every
history iterate equals $u^*$, then `bcmAndersonDir` vanishes. -/
theorem bcmAndersonDir_eq_zero_of_fixedPt {m : ℕ} {G : E → E} {uStar : E} (hG : G uStar = uStar)
    {u : Fin (m + 1) → E} (hu : ∀ j, u j = uStar) (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonDir G u η ω = 0 := by
  simp [bcmAndersonDir_apply, sDiff_apply, yDiff_apply, hu, andersonResidual_apply, hG]

/-- Fixed-point preservation of the Anderson update: if $G(u^*) = u^*$ and every history iterate
equals $u^*$, then `bcmAndersonUpdate` returns $u^*$. -/
theorem bcmAndersonUpdate_eq_of_fixedPt {m : ℕ} {G : E → E} {uStar : E} (hG : G uStar = uStar)
    {u : Fin (m + 1) → E} (hu : ∀ j, u j = uStar) (η : Fin m → ℝ) (ω : ℝ) :
    bcmAndersonUpdate G u η ω = uStar := by
  rw [bcmAndersonUpdate_apply, bcmAndersonDir_eq_zero_of_fixedPt hG hu η ω, hu, add_zero]

end AndersonEq

/-! ### Least-squares equivalence and Moore–Penrose minimum-norm parameters -/

section LeastSquaresEquivalence

section EuclideanSpaceLS

variable {ι : Type*}

/-- Matrix $Y \in \mathbb{R}^{\iota \times m}$ whose columns are the consecutive residual
differences $y_i = e_{i+1} - e_i$ in `EuclideanSpace ℝ ι`. -/
def residualDiffMatrix {m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ ι) :
    Matrix ι (Fin m) ℝ :=
  fun a i ↦ (y i.succ - y i.castSucc) a

/-- Explicit matrix formula unfolding `residualDiffMatrix`. -/
lemma residualDiffMatrix_def {m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ ι) :
    residualDiffMatrix y = fun a i ↦ (y i.succ - y i.castSucc) a :=
  rfl

/-- Entrywise evaluation formula for `residualDiffMatrix`. -/
@[simp, grind =]
lemma residualDiffMatrix_apply {m : ℕ} (y : Fin (m + 1) → EuclideanSpace ℝ ι) (a : ι)
    (i : Fin m) :
    residualDiffMatrix y a i = (y i.succ - y i.castSucc) a :=
  rfl

/-- Applying `(residualDiffMatrix e).toEuclideanLin` to `WithLp.toLp 2 η` computes the linear
combination $\sum_{i=0}^{m-1} \eta_i (e_{i+1} - e_i)$. -/
theorem toEuclideanLin_residualDiffMatrix {m : ℕ} (e : Fin (m + 1) → EuclideanSpace ℝ ι)
    (η : Fin m → ℝ) :
    (residualDiffMatrix e).toEuclideanLin (WithLp.toLp 2 η) =
      ∑ i : Fin m, η i • (e i.succ - e i.castSucc) := by
  apply (WithLp.ofLp_injective 2)
  ext a
  have hlhs : ((residualDiffMatrix e).toEuclideanLin (WithLp.toLp 2 η)).ofLp a =
      ∑ i : Fin m, (e i.succ - e i.castSucc).ofLp a * η i := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hrhs : (∑ i : Fin m, η i • (e i.succ - e i.castSucc)).ofLp a =
      ∑ i : Fin m, η i * (e i.succ - e i.castSucc).ofLp a := by
    simp [WithLp.ofLp_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

variable [Fintype ι]

/-- Norm identity identifying the difference-form Anderson objective
$\|e_m - \sum_i \eta_i (e_{i+1} - e_i)\|$ with the Euclidean matrix least-squares residual
$\|Y \eta - e_m\|$. -/
theorem norm_sub_sum_smul_eq_norm_toEuclideanLin {m : ℕ} (e : Fin (m + 1) → EuclideanSpace ℝ ι)
    (η : Fin m → ℝ) :
    ‖e (Fin.last m) - ∑ i : Fin m, η i • (e i.succ - e i.castSucc)‖ =
      ‖(residualDiffMatrix e).toEuclideanLin (WithLp.toLp 2 η) - e (Fin.last m)‖ := by
  rw [toEuclideanLin_residualDiffMatrix, norm_sub_rev]

/-- Squared norm identity identifying $\|e_m - \sum_i \eta_i (e_{i+1} - e_i)\|^2$ with
$\|Y \eta - e_m\|^2$. -/
theorem norm_sub_sum_smul_sq_eq_norm_toEuclideanLin_sq {m : ℕ}
    (e : Fin (m + 1) → EuclideanSpace ℝ ι) (η : Fin m → ℝ) :
    ‖e (Fin.last m) - ∑ i : Fin m, η i • (e i.succ - e i.castSucc)‖ ^ 2 =
      ‖(residualDiffMatrix e).toEuclideanLin (WithLp.toLp 2 η) - e (Fin.last m)‖ ^ 2 := by
  rw [norm_sub_sum_smul_eq_norm_toEuclideanLin]

/-- Exact equivalence between `Matrix.IsLeastSquaresSol` for `residualDiffMatrix e` and
`IsAndersonDiffMinimizer` on `EuclideanSpace ℝ ι`. -/
theorem isLeastSquaresSol_iff_isAndersonDiffMinimizer {m : ℕ}
    (e : Fin (m + 1) → EuclideanSpace ℝ ι) (η : Fin m → ℝ) :
    Matrix.IsLeastSquaresSol (residualDiffMatrix e) (e (Fin.last m)) (WithLp.toLp 2 η) ↔
      IsAndersonDiffMinimizer (innerₗ (EuclideanSpace ℝ ι)) e η := by
  rw [Matrix.isLeastSquaresSol_iff, isAndersonDiffMinimizer_iff]
  constructor
  · intro h θ'
    simpa only [formNorm_innerₗ, norm_sub_sum_smul_eq_norm_toEuclideanLin] using
      h (WithLp.toLp 2 θ')
  · intro h y'
    simpa only [formNorm_innerₗ, norm_sub_sum_smul_eq_norm_toEuclideanLin] using h y'.ofLp

/-- Exact equivalence between `Matrix.IsLeastSquaresSol` for `residualDiffMatrix e` and
`IsAndersonMinimizer` in unit-sum weights `andersonDiffToWeight η`. -/
theorem isLeastSquaresSol_iff_isAndersonMinimizer {m : ℕ}
    (e : Fin (m + 1) → EuclideanSpace ℝ ι) (η : Fin m → ℝ) :
    Matrix.IsLeastSquaresSol (residualDiffMatrix e) (e (Fin.last m)) (WithLp.toLp 2 η) ↔
      IsAndersonMinimizer (innerₗ (EuclideanSpace ℝ ι)) e (andersonDiffToWeight η) :=
  (isLeastSquaresSol_iff_isAndersonDiffMinimizer e η).trans
    (isAndersonDiffMinimizer_iff_isAndersonMinimizer _ e η)

end EuclideanSpaceLS

section AssignmentLS

variable {V : Type*} {Q : V → V → Type*}

/-- Residual-difference matrix in `Matrix (LinkIndex Q) (Fin m) ℝ` associated to a sequence of
link-flow residuals `e : Fin (m + 1) → TauCeti.Assignment Q ℝ`. -/
def assignmentResidualDiffMatrix {m : ℕ} (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) :
    Matrix (LinkIndex Q) (Fin m) ℝ :=
  residualDiffMatrix (fun j ↦ assignmentEquivEuclidean (e j))

/-- Explicit matrix formula unfolding `assignmentResidualDiffMatrix`. -/
lemma assignmentResidualDiffMatrix_def {m : ℕ} (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) :
    assignmentResidualDiffMatrix e =
      residualDiffMatrix (fun j ↦ assignmentEquivEuclidean (e j)) :=
  rfl

/-- Entrywise evaluation formula for `assignmentResidualDiffMatrix`. -/
@[simp, grind =]
lemma assignmentResidualDiffMatrix_apply {m : ℕ} (e : Fin (m + 1) → TauCeti.Assignment Q ℝ)
    (a : LinkIndex Q) (i : Fin m) :
    assignmentResidualDiffMatrix e a i = e i.succ a.2.2 - e i.castSucc a.2.2 :=
  rfl

variable [Fintype V] [∀ u v, Fintype (Q u v)]

private lemma formNorm_assignmentInnerForm_sub_sum_eq {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) (η : Fin m → ℝ) :
    formNorm (assignmentInnerForm (Q := Q))
        (e (Fin.last m) - ∑ i : Fin m, η i • (e i.succ - e i.castSucc)) =
      formNorm (innerₗ (EuclideanSpace ℝ (LinkIndex Q)))
        (assignmentEquivEuclidean (e (Fin.last m)) -
          ∑ i : Fin m, η i •
            (assignmentEquivEuclidean (e i.succ) - assignmentEquivEuclidean (e i.castSucc))) := by
  simp only [formNorm_assignmentInnerForm, formNorm_innerₗ, map_sub, map_sum, map_smul]

/-- Exact equivalence between `Matrix.IsLeastSquaresSol` for `assignmentResidualDiffMatrix e` and
`IsAndersonDiffMinimizer` under `assignmentInnerForm` on `TauCeti.Assignment Q ℝ`. -/
theorem isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) (η : Fin m → ℝ) :
    Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
        (assignmentEquivEuclidean (e (Fin.last m))) (WithLp.toLp 2 η) ↔
      IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q)) e η := by
  rw [assignmentResidualDiffMatrix_def, isLeastSquaresSol_iff_isAndersonDiffMinimizer,
    isAndersonDiffMinimizer_iff, isAndersonDiffMinimizer_iff]
  refine forall_congr' fun θ' ↦ ?_
  simp only [formNorm_assignmentInnerForm_sub_sum_eq]

/-- Exact equivalence between `Matrix.IsLeastSquaresSol` for `assignmentResidualDiffMatrix e` and
`IsAndersonMinimizer` in unit-sum weights on `TauCeti.Assignment Q ℝ`. -/
theorem isLeastSquaresSol_assignment_iff_isAndersonMinimizer {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) (η : Fin m → ℝ) :
    Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
        (assignmentEquivEuclidean (e (Fin.last m))) (WithLp.toLp 2 η) ↔
      IsAndersonMinimizer (assignmentInnerForm (Q := Q)) e (andersonDiffToWeight η) :=
  (isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e η).trans
    (isAndersonDiffMinimizer_iff_isAndersonMinimizer _ e η)

/-- Canonical minimum-norm least-squares difference parameter vector $\eta_n = Y^{\dagger} e_n$
for link-flow residuals `e : Fin (m + 1) → TauCeti.Assignment Q ℝ`, defined via the
Moore–Penrose pseudoinverse `Matrix.pinv`. -/
noncomputable def minNormAndersonDiffParams {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) : Fin m → ℝ := by
  classical
  exact ((assignmentResidualDiffMatrix e).pinv.toEuclideanLin
    (assignmentEquivEuclidean (e (Fin.last m)))).ofLp

/-- Explicit formula equating `WithLp.toLp 2 (minNormAndersonDiffParams e)` to
`A.pinv.toEuclideanLin b` under any `DecidableEq (LinkIndex Q)` instance. -/
theorem toLp_minNormAndersonDiffParams [DecidableEq (LinkIndex Q)] {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) :
    WithLp.toLp 2 (minNormAndersonDiffParams e) =
      (assignmentResidualDiffMatrix e).pinv.toEuclideanLin
        (assignmentEquivEuclidean (e (Fin.last m))) := by
  classical
  dsimp only [minNormAndersonDiffParams]
  congr 2

/-- Unconditional existence and uniqueness of the minimum-norm least-squares parameter vector
`η_n` for Eq. `\eqref{eq:anderson}` on `TauCeti.Assignment Q ℝ`. -/
theorem existsUnique_minNorm_andersonDiffParams {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) :
    ∃! η : Fin m → ℝ,
      IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q)) e η ∧
        ∀ η' : Fin m → ℝ, IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q)) e η' →
          ‖WithLp.toLp 2 η‖ ≤ ‖WithLp.toLp 2 η'‖ := by
  classical
  let A := assignmentResidualDiffMatrix e
  let b := assignmentEquivEuclidean (e (Fin.last m))
  obtain ⟨x, ⟨hx_ls, hx_min⟩, hx_uniq⟩ := Matrix.existsUnique_isLeastSquaresSol_norm_eq A b
  refine ⟨x.ofLp, ⟨(isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e x.ofLp).mp hx_ls,
    fun η' hη' ↦ hx_min (WithLp.toLp 2 η')
      ((isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e η').mpr hη')⟩, ?_⟩
  rintro η ⟨hη_min, hη_norm⟩
  have hx_eq : WithLp.toLp 2 η = x := hx_uniq (WithLp.toLp 2 η)
    ⟨(isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e η).mpr hη_min,
      fun y hy ↦ hη_norm y.ofLp
        ((isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e y.ofLp).mp hy)⟩
  simpa using congrArg WithLp.ofLp hx_eq

/-- `minNormAndersonDiffParams e` is the unique minimum-norm consecutive-difference Anderson
minimizer on `TauCeti.Assignment Q ℝ`. -/
theorem minNormAndersonDiffParams_spec {m : ℕ} (e : Fin (m + 1) → TauCeti.Assignment Q ℝ) :
    IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q)) e (minNormAndersonDiffParams e) ∧
      ∀ η' : Fin m → ℝ, IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q)) e η' →
        ‖WithLp.toLp 2 (minNormAndersonDiffParams e)‖ ≤ ‖WithLp.toLp 2 η'‖ := by
  classical
  let A := assignmentResidualDiffMatrix e
  let b := assignmentEquivEuclidean (e (Fin.last m))
  have hx_ls : A.IsLeastSquaresSol b (WithLp.toLp 2 (minNormAndersonDiffParams e)) := by
    rw [toLp_minNormAndersonDiffParams]
    exact Matrix.isLeastSquaresSol_pinv A b
  refine ⟨(isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e _).mp hx_ls,
    fun η' hη' ↦ ?_⟩
  rw [toLp_minNormAndersonDiffParams]
  exact Matrix.norm_pinv_toEuclideanLin_le
    ((isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e η').mpr hη')

/-- Uniqueness of the consecutive-difference least-squares parameter vector `η_n` on
`TauCeti.Assignment Q ℝ` whenever the residual differences `j ↦ e (j.succ) - e (j.castSucc)` are
linearly independent over $\mathbb{R}$. -/
theorem existsUnique_isAndersonDiffMinimizer_assignment_of_linearIndependent {m : ℕ}
    (e : Fin (m + 1) → TauCeti.Assignment Q ℝ)
    (hli : LinearIndependent ℝ (fun j : Fin m ↦ e j.succ - e j.castSucc)) :
    ∃! η : Fin m → ℝ, IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q)) e η :=
  existsUnique_isAndersonDiffMinimizer_of_linearIndependent
    (isInnerProductForm_assignmentInnerForm (Q := Q)) hli

end AssignmentLS

end LeastSquaresEquivalence

/-! ### Positive-part projection safeguard (Footnote a) -/

section PositivePartSafeguard

variable {V : Type*} {Q : V → V → Type*}

/-- Componentwise positive part $[x]_+$ of a link-flow assignment `x : TauCeti.Assignment Q ℝ`. -/
def posPartAssignment (x : TauCeti.Assignment Q ℝ) : TauCeti.Assignment Q ℝ :=
  fun _ _ a ↦ max (x a) 0

/-- Explicit formula unfolding `posPartAssignment`. -/
lemma posPartAssignment_def (x : TauCeti.Assignment Q ℝ) :
    posPartAssignment x = fun _ _ a ↦ max (x a) 0 :=
  rfl

/-- Pointwise evaluation formula for `posPartAssignment`. -/
@[simp, grind =]
lemma posPartAssignment_apply (x : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v) :
    posPartAssignment x a = max (x a) 0 :=
  rfl

/-- Componentwise nonnegativity of `posPartAssignment x`. -/
lemma posPartAssignment_nonneg (x : TauCeti.Assignment Q ℝ) :
    0 ≤ posPartAssignment x :=
  fun _ _ a ↦ le_max_right (x a) 0

/-- On nonnegative link-flow assignments `0 ≤ x`, `posPartAssignment x = x`. -/
lemma posPartAssignment_eq_self {x : TauCeti.Assignment Q ℝ} (hx : 0 ≤ x) :
    posPartAssignment x = x := by
  funext u v a
  exact max_eq_left (hx u v a)

/-- Characterization `posPartAssignment x = x ↔ 0 ≤ x`. -/
@[simp]
lemma posPartAssignment_eq_self_iff {x : TauCeti.Assignment Q ℝ} :
    posPartAssignment x = x ↔ 0 ≤ x :=
  ⟨fun h ↦ h ▸ posPartAssignment_nonneg x, posPartAssignment_eq_self⟩

/-- Idempotence of the positive-part projection: `[[x]_+]_+ = [x]_+`. -/
@[simp, grind =]
lemma posPartAssignment_idempotent (x : TauCeti.Assignment Q ℝ) :
    posPartAssignment (posPartAssignment x) = posPartAssignment x :=
  posPartAssignment_eq_self (posPartAssignment_nonneg x)

/-- Safeguarded fixed-point operator evaluating $F([x]_+)$ at the positive part of link flows. -/
def projectedUpdate (F : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) : TauCeti.Assignment Q ℝ :=
  F (posPartAssignment x)

/-- Explicit formula unfolding `projectedUpdate`. -/
lemma projectedUpdate_def (F : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    projectedUpdate F x = F (posPartAssignment x) :=
  rfl

/-- Pointwise evaluation formula for `projectedUpdate`. -/
@[simp, grind =]
lemma projectedUpdate_apply (F : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v) :
    projectedUpdate F x a = F (posPartAssignment x) a :=
  rfl

/-- Safeguarded loading-cost composition $L(t([x]_+))$ of Footnote a in Algorithm 2. -/
def projectedCostMap (L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) : TauCeti.Assignment Q ℝ :=
  L (t (posPartAssignment x))

/-- Explicit formula unfolding `projectedCostMap`. -/
lemma projectedCostMap_def (L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) :
    projectedCostMap L t x = L (t (posPartAssignment x)) :=
  rfl

/-- Pointwise evaluation formula for `projectedCostMap`. -/
@[simp, grind =]
lemma projectedCostMap_apply (L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (x : TauCeti.Assignment Q ℝ) {u v : V} (a : Q u v) :
    projectedCostMap L t x a = L (t (posPartAssignment x)) a :=
  rfl

/-- Whenever `F` takes nonnegative values everywhere, `projectedUpdate F x` is nonnegative. -/
lemma projectedUpdate_nonneg {F : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    (hF : ∀ y, 0 ≤ F y) (x : TauCeti.Assignment Q ℝ) :
    0 ≤ projectedUpdate F x :=
  hF (posPartAssignment x)

/-- Fixed-point faithfulness of `projectedUpdate`: if `∀ y, 0 ≤ F y`, then fixed points of
$x \mapsto F([x]_+)$ coincide exactly with nonnegative fixed points of $F$. -/
theorem fixedPt_projectedUpdate_iff {F : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    (hF : ∀ y, 0 ≤ F y) (x : TauCeti.Assignment Q ℝ) :
    projectedUpdate F x = x ↔ 0 ≤ x ∧ F x = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx0, hFx⟩ ↦ ?_⟩
  · have hx0 : 0 ≤ x := hx ▸ projectedUpdate_nonneg hF x
    exact ⟨hx0, by simpa [projectedUpdate_def, posPartAssignment_eq_self hx0] using hx⟩
  · rw [projectedUpdate_def, posPartAssignment_eq_self hx0, hFx]

/-- Fixed-point faithfulness of Footnote a: whenever the link loading `L` satisfies
`∀ y, 0 ≤ L (t y)`, fixed points of $x \mapsto L(t([x]_+))$ coincide exactly with nonnegative
fixed points of $x \mapsto L(t(x))$. -/
theorem fixedPt_projected_iff {L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    (hL : ∀ y, 0 ≤ L (t y)) (x : TauCeti.Assignment Q ℝ) :
    L (t (posPartAssignment x)) = x ↔ 0 ≤ x ∧ L (t x) = x :=
  fixedPt_projectedUpdate_iff hL x

end PositivePartSafeguard

/-! ### Algorithm 2 and step-halving/restart safeguard (Footnote b) -/

section AlgorithmAndHalvingSafeguard

section ConvergenceCriterion

variable {E : Type*} [NormedAddCommGroup E]

/-- Relative residual norm $\|G(x) - x\| / \|x\|$ used in Step 2 of Algorithm 2. -/
noncomputable def relativeResidualNorm (G : E → E) (x : E) : ℝ :=
  ‖andersonResidual G x‖ / ‖x‖

/-- Explicit formula unfolding `relativeResidualNorm`. -/
lemma relativeResidualNorm_def (G : E → E) (x : E) :
    relativeResidualNorm G x = ‖andersonResidual G x‖ / ‖x‖ :=
  rfl

/-- Nonnegativity of `relativeResidualNorm`. -/
lemma relativeResidualNorm_nonneg (G : E → E) (x : E) :
    0 ≤ relativeResidualNorm G x :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- At any exact fixed point $G(x) = x$, `relativeResidualNorm G x = 0`. -/
lemma relativeResidualNorm_eq_zero_of_fixedPt {G : E → E} {x : E} (hx : G x = x) :
    relativeResidualNorm G x = 0 := by
  simp [relativeResidualNorm_def, andersonResidual_apply, hx]

/-- Equivalence guarding the division in Step 2 (`\|e_n\| / \|x_n\| < \varepsilon`): whenever
$0 < \|x\|$, `relativeResidualNorm G x < ε ↔ ‖andersonResidual G x‖ < ε * ‖x‖`. -/
theorem relativeResidualNorm_lt_iff {G : E → E} {x : E} (hx : 0 < ‖x‖) (ε : ℝ) :
    relativeResidualNorm G x < ε ↔ ‖andersonResidual G x‖ < ε * ‖x‖ :=
  div_lt_iff₀ hx

end ConvergenceCriterion

section HalvingSafeguard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Step-halved candidate $x + 2^{-n} d$ after `n` halvings of the search direction `d`. -/
noncomputable def stepHalve (x d : E) (n : ℕ) : E :=
  x + ((1 / 2 : ℝ) ^ n) • d

/-- Explicit formula unfolding `stepHalve`. -/
lemma stepHalve_def (x d : E) (n : ℕ) :
    stepHalve x d n = x + ((1 / 2 : ℝ) ^ n) • d :=
  rfl

/-- At `n = 0` halvings, `stepHalve x d 0 = x + d`. -/
@[simp, grind =]
lemma stepHalve_zero (x d : E) :
    stepHalve x d 0 = x + d := by
  simp [stepHalve_def]

/-- Predicate asserting that some halving count $k \le K$ strictly reduces the residual norm
below $\|G(x) - x\|$. -/
def HasBoundedHalvingDescent (G : E → E) (x d : E) (K : ℕ) : Prop :=
  ∃ k ≤ K, ‖andersonResidual G (stepHalve x d k)‖ < ‖andersonResidual G x‖

/-- Defining equivalence unfolding `HasBoundedHalvingDescent`. -/
@[simp, grind =]
lemma hasBoundedHalvingDescent_iff (G : E → E) (x d : E) (K : ℕ) :
    HasBoundedHalvingDescent G x d K ↔
      ∃ k ≤ K, ‖andersonResidual G (stepHalve x d k)‖ < ‖andersonResidual G x‖ :=
  Iff.rfl

/-- Relational specification of the Footnote b safeguard: either `xNext = x + 2^{-k} d` for
the minimal halving index $k \le K$ strictly reducing the residual norm, or no such $k \le K$
exists and the step restarts via Picard/MSA relaxation `xNext = x + ω • (G x - x)`. -/
def IsMonotoneHalvingStep (G : E → E) (x d : E) (ω : ℝ) (K : ℕ) (xNext : E) : Prop :=
  (∃ k ≤ K, ‖andersonResidual G (stepHalve x d k)‖ < ‖andersonResidual G x‖ ∧
      xNext = stepHalve x d k ∧
      ∀ j < k, ‖andersonResidual G x‖ ≤ ‖andersonResidual G (stepHalve x d j)‖) ∨
    ((∀ k ≤ K, ‖andersonResidual G x‖ ≤ ‖andersonResidual G (stepHalve x d k)‖) ∧
      xNext = x + ω • andersonResidual G x)

/-- Safeguarded Anderson update of Footnote b: chooses `stepHalve x d k` at the minimal $k \le K$
strictly decreasing $\|G(\cdot) - (\cdot)\|$ when `HasBoundedHalvingDescent G x d K` holds, and
restarts with $x + \omega (G(x) - x)$ otherwise. -/
noncomputable def safeguardedAndersonStep (G : E → E) (x d : E) (ω : ℝ) (K : ℕ) : E := by
  classical
  exact if h : HasBoundedHalvingDescent G x d K then stepHalve x d (Nat.find h)
    else x + ω • andersonResidual G x

/-- `safeguardedAndersonStep` satisfies the relational specification `IsMonotoneHalvingStep`. -/
theorem isMonotoneHalvingStep_safeguardedAndersonStep (G : E → E) (x d : E) (ω : ℝ) (K : ℕ) :
    IsMonotoneHalvingStep G x d ω K (safeguardedAndersonStep G x d ω K) := by
  classical
  change IsMonotoneHalvingStep G x d ω K
    (if h : HasBoundedHalvingDescent G x d K then stepHalve x d (Nat.find h)
      else x + ω • andersonResidual G x)
  split_ifs with h
  · refine Or.inl ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, rfl, fun j hj ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact Nat.find_min h hj ⟨hj.le.trans (Nat.find_spec h).1, hlt⟩
  · refine Or.inr ⟨fun k hk ↦ ?_, rfl⟩
    by_contra hlt
    push Not at hlt
    exact h ⟨k, hk, hlt⟩

/-- Strict residual norm decrease whenever step-halving finds a descent index `k ≤ K`. -/
theorem norm_andersonResidual_safeguardedStep_lt {G : E → E} {x d : E} {ω : ℝ} {K : ℕ}
    (h : HasBoundedHalvingDescent G x d K) :
    ‖andersonResidual G (safeguardedAndersonStep G x d ω K)‖ < ‖andersonResidual G x‖ := by
  rcases isMonotoneHalvingStep_safeguardedAndersonStep G x d ω K with
    ⟨k, _, hlt, heq, _⟩ | ⟨hfail, _⟩
  · rwa [heq]
  · rcases h with ⟨k, hk, hlt⟩
    exact absurd hlt (not_lt_of_ge (hfail k hk))

/-- When no halving index `k ≤ K` strictly decreases the residual norm, `safeguardedAndersonStep`
restarts with the damped Picard/MSA step `x + ω • andersonResidual G x`. -/
theorem safeguardedAndersonStep_eq_restart {G : E → E} {x d : E} {ω : ℝ} {K : ℕ}
    (h : ¬ HasBoundedHalvingDescent G x d K) :
    safeguardedAndersonStep G x d ω K = x + ω • andersonResidual G x := by
  rcases isMonotoneHalvingStep_safeguardedAndersonStep G x d ω K with
    ⟨k, hk, hlt, _, _⟩ | ⟨_, heq⟩
  · exact absurd ⟨k, hk, hlt⟩ h
  · exact heq

/-- Exact fixed-point preservation of the safeguarded Anderson step: whenever $G(x) = x$,
`safeguardedAndersonStep G x d ω K = x` regardless of `d`, `ω`, or `K`. -/
theorem safeguardedAndersonStep_eq_of_fixedPt {G : E → E} {x : E} (hx : G x = x)
    (d : E) (ω : ℝ) (K : ℕ) :
    safeguardedAndersonStep G x d ω K = x := by
  have hno : ¬ HasBoundedHalvingDescent G x d K := by
    rintro ⟨k, _, hlt⟩
    have h0 : ‖andersonResidual G x‖ = 0 := by simp [andersonResidual_apply, hx]
    rw [h0] at hlt
    exact not_lt_of_ge (norm_nonneg _) hlt
  rw [safeguardedAndersonStep_eq_restart hno, andersonResidual_apply, hx, sub_self, smul_zero,
    add_zero]

end HalvingSafeguard

section SlidingWindowAndAlgorithm2

/-- Forward chronological sliding history window $(x_{n - \min(n, m)}, \dots, x_n)$ of length
$\min(n, m) + 1$ used in Eq. `\eqref{eq:anderson}` (`bcmldt.tex` line 162, Note (i)). -/
def bcmHistoryWindow {E : Type*} (x : ℕ → E) (m n : ℕ) (j : Fin (min n m + 1)) : E :=
  x (n - min n m + j.1)

/-- Explicit formula unfolding `bcmHistoryWindow`. -/
lemma bcmHistoryWindow_def {E : Type*} (x : ℕ → E) (m n : ℕ) :
    bcmHistoryWindow x m n = fun j : Fin (min n m + 1) ↦ x (n - min n m + j.1) :=
  rfl

/-- Pointwise evaluation formula for `bcmHistoryWindow`. -/
@[simp, grind =]
lemma bcmHistoryWindow_apply {E : Type*} (x : ℕ → E) (m n : ℕ) (j : Fin (min n m + 1)) :
    bcmHistoryWindow x m n j = x (n - min n m + j.1) :=
  rfl

/-- The last entry of `bcmHistoryWindow x m n` is the current iterate `x n`. -/
lemma bcmHistoryWindow_last {E : Type*} (x : ℕ → E) (m n : ℕ) :
    bcmHistoryWindow x m n (Fin.last (min n m)) = x n := by
  rw [bcmHistoryWindow_apply, Fin.val_last]
  have hle : min n m ≤ n := min_le_left n m
  rw [Nat.sub_add_cancel hle]

/-- At iteration `n = 0`, Note (i) of `\eqref{eq:anderson}` yields $d_0 = \omega e_0$. -/
theorem bcmAndersonDir_bcmHistoryWindow_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : E → E) (x : ℕ → E) (m : ℕ) (η : Fin (min 0 m) → ℝ) (ω : ℝ) :
    bcmAndersonDir G (bcmHistoryWindow x m 0) η ω = ω • andersonResidual G (x 0) := by
  rw [bcmAndersonDir_apply, bcmHistoryWindow_last]
  have hempty : IsEmpty (Fin (min 0 m)) := ⟨fun i ↦ by have := i.2; omega⟩
  rw [Fintype.sum_empty, sub_zero]

/-- Full Algorithm 2 (`\label{alg:sue}`, `bcmldt.tex` lines 166–176) trajectory predicate on
directed-network link flows `TauCeti.Assignment Q ℝ`, with Footnote a positive-part projection
`projectedCostMap L t`: `x 0 = L (t 0)` and for every $n \ge 0$, $\eta_n$ solves the consecutive
residual-difference least-squares problem and $x_{n+1} = x_n + d_n$ via Eq. `\eqref{eq:anderson}`.
-/
def IsBcmSUETrajectory {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)]
    (L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ) (m : ℕ) (ω : ℝ)
    (x : ℕ → TauCeti.Assignment Q ℝ) (η : ∀ n : ℕ, Fin (min n m) → ℝ) : Prop :=
  x 0 = projectedCostMap L t 0 ∧
    ∀ n : ℕ,
      IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q))
        (fun j ↦ andersonResidual (projectedCostMap L t) (bcmHistoryWindow x m n j)) (η n) ∧
      x (n + 1) =
        bcmAndersonUpdate (projectedCostMap L t) (bcmHistoryWindow x m n) (η n) ω

/-- Defining equivalence unfolding `IsBcmSUETrajectory`. -/
@[simp, grind =]
lemma isBcmSUETrajectory_iff {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] (L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ)
    (m : ℕ) (ω : ℝ) (x : ℕ → TauCeti.Assignment Q ℝ) (η : ∀ n : ℕ, Fin (min n m) → ℝ) :
    IsBcmSUETrajectory L t m ω x η ↔
      x 0 = projectedCostMap L t 0 ∧
        ∀ n : ℕ,
          IsAndersonDiffMinimizer (assignmentInnerForm (Q := Q))
            (fun j ↦ andersonResidual (projectedCostMap L t) (bcmHistoryWindow x m n j))
            (η n) ∧
          x (n + 1) =
            bcmAndersonUpdate (projectedCostMap L t) (bcmHistoryWindow x m n) (η n) ω :=
  Iff.rfl

/-- At step `n = 0` of any `IsBcmSUETrajectory`, `x 1` equals the MSA/Picard update
`x 0 + ω • andersonResidual (projectedCostMap L t) (x 0)`. -/
theorem IsBcmSUETrajectory.step_zero {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {m : ℕ} {ω : ℝ} {x : ℕ → TauCeti.Assignment Q ℝ} {η : ∀ n : ℕ, Fin (min n m) → ℝ}
    (hx : IsBcmSUETrajectory L t m ω x η) :
    x 1 = msaStep (projectedCostMap L t) (x 0) ω := by
  have h0 := (hx.2 0).2
  rw [bcmAndersonUpdate_apply, bcmAndersonDir_bcmHistoryWindow_zero,
    bcmHistoryWindow_last] at h0
  exact h0.trans (msaStep_apply _ _ _).symm

/-- Every step of `IsBcmSUETrajectory` agrees with the unit-sum damped Anderson step
`andersonStep` via `andersonDiffToWeight`. -/
theorem IsBcmSUETrajectory.step_eq_andersonStep {V : Type*} {Q : V → V → Type*} [Fintype V]
    [∀ u v, Fintype (Q u v)] {L t : TauCeti.Assignment Q ℝ → TauCeti.Assignment Q ℝ}
    {m : ℕ} {ω : ℝ} {x : ℕ → TauCeti.Assignment Q ℝ} {η : ∀ n : ℕ, Fin (min n m) → ℝ}
    (hx : IsBcmSUETrajectory L t m ω x η) (n : ℕ) :
    x (n + 1) =
      andersonStep (projectedCostMap L t) (bcmHistoryWindow x m n)
        (andersonDiffToWeight (η n)) ω :=
  (hx.2 n).2.trans (bcmAndersonUpdate_eq_andersonStep _ _ _ _)

end SlidingWindowAndAlgorithm2

end AlgorithmAndHalvingSafeguard

/-! ### Concrete 2-link network non-vacuity and separation witnesses -/

section TwoLinkWitnesses

/-- Two-link directed network arrow family on 2 nodes `Fin 2`: two parallel links `0, 1 : Fin 2`
from node `0` to node `1`, and no other arrows. -/
def TwoLinkHom : Fin 2 → Fin 2 → Type
  | 0, 1 => Fin 2
  | _, _ => Empty

instance (u v : Fin 2) : Fintype (TwoLinkHom u v) :=
  match u, v with
  | ⟨0, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype (Fin 2))
  | ⟨0, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype Empty)
  | ⟨1, _⟩, ⟨0, _⟩ => inferInstanceAs (Fintype Empty)
  | ⟨1, _⟩, ⟨1, _⟩ => inferInstanceAs (Fintype Empty)

/-- First directed link `(0 : Fin 2)` from node `0` to node `1` in `TwoLinkHom`. -/
def twoLink0 : TwoLinkHom 0 1 :=
  (0 : Fin 2)

/-- Second directed link `(1 : Fin 2)` from node `0` to node `1` in `TwoLinkHom`. -/
def twoLink1 : TwoLinkHom 0 1 :=
  (1 : Fin 2)

/-- The two parallel links in `TwoLinkHom 0 1` are distinct. -/
lemma twoLink0_ne_twoLink1 : twoLink0 ≠ twoLink1 :=
  Fin.zero_ne_one

/-- The link-flow assignment space `TauCeti.Assignment TwoLinkHom ℝ` is nontrivial, and its
Euclidean representation `EuclideanSpace ℝ (LinkIndex TwoLinkHom)` is nontrivial. -/
theorem nontrivial_assignment_twoLink :
    Nontrivial (TauCeti.Assignment TwoLinkHom ℝ) ∧
      Nontrivial (EuclideanSpace ℝ (LinkIndex TwoLinkHom)) := by
  have h1 : Nontrivial (TauCeti.Assignment TwoLinkHom ℝ) := by
    refine ⟨⟨0, fun _ _ _ ↦ 1, fun h ↦ ?_⟩⟩
    have hv := congrArg (fun f : TauCeti.Assignment TwoLinkHom ℝ ↦ f twoLink0) h
    simp only [Pi.zero_apply] at hv
    exact zero_ne_one hv
  have h2 : Nontrivial (EuclideanSpace ℝ (LinkIndex TwoLinkHom)) := by
    refine ⟨⟨assignmentEquivEuclidean (0 : TauCeti.Assignment TwoLinkHom ℝ),
      assignmentEquivEuclidean (fun _ _ _ ↦ 1), fun h ↦ ?_⟩⟩
    have hv := congrArg (fun v : EuclideanSpace ℝ (LinkIndex TwoLinkHom) ↦ v ⟨0, 1, twoLink0⟩) h
    simp only [assignmentEquivEuclidean_apply, Pi.zero_apply] at hv
    exact zero_ne_one hv
  exact ⟨h1, h2⟩

/-- Explicit contractive affine link-flow map `F(x)_a = (1/2) x_a + 1` on `TwoLinkHom`, modeling
a monotone affine fixed-point map with unique equilibrium flow `2` on every link. -/
noncomputable def twoLinkFlowMap (x : TauCeti.Assignment TwoLinkHom ℝ) :
    TauCeti.Assignment TwoLinkHom ℝ :=
  fun _ _ a ↦ (1 / 2 : ℝ) * x a + 1

/-- Explicit formula unfolding `twoLinkFlowMap`. -/
lemma twoLinkFlowMap_def (x : TauCeti.Assignment TwoLinkHom ℝ) :
    twoLinkFlowMap x = fun _ _ a ↦ (1 / 2 : ℝ) * x a + 1 :=
  rfl

/-- Pointwise evaluation formula for `twoLinkFlowMap`. -/
@[simp, grind =]
lemma twoLinkFlowMap_apply (x : TauCeti.Assignment TwoLinkHom ℝ) {u v : Fin 2}
    (a : TwoLinkHom u v) :
    twoLinkFlowMap x a = (1 / 2 : ℝ) * x a + 1 :=
  rfl

/-- Positive non-vacuity witness on the 2-link network `TwoLinkHom`: at depth `m = 1` with
history `u = ![0, 1]` and parameter `η = ![-1]`, `bcmAndersonUpdate` matches `andersonStep`,
`η` is both a `Matrix.IsLeastSquaresSol` and an `IsAndersonDiffMinimizer`, and one undamped step
hits the exact fixed point `x^* ≡ 2` of `twoLinkFlowMap`. -/
theorem exists_twoLink_anderson_witness :
    let x0 : TauCeti.Assignment TwoLinkHom ℝ := 0
    let x1 : TauCeti.Assignment TwoLinkHom ℝ := twoLinkFlowMap x0
    let u : Fin 2 → TauCeti.Assignment TwoLinkHom ℝ := ![x0, x1]
    let e : Fin 2 → TauCeti.Assignment TwoLinkHom ℝ :=
      fun j ↦ andersonResidual twoLinkFlowMap (u j)
    let η : Fin 1 → ℝ := ![-1]
    bcmAndersonUpdate twoLinkFlowMap u η 1 =
        andersonStep twoLinkFlowMap u (andersonDiffToWeight η) 1 ∧
      Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
        (assignmentEquivEuclidean (e (Fin.last 1))) (WithLp.toLp 2 η) ∧
      IsAndersonDiffMinimizer (assignmentInnerForm (Q := TwoLinkHom)) e η ∧
      twoLinkFlowMap (bcmAndersonUpdate twoLinkFlowMap u η 1) =
        bcmAndersonUpdate twoLinkFlowMap u η 1 := by
  intro x0 x1 u e η
  have hbridge : bcmAndersonUpdate twoLinkFlowMap u η 1 =
      andersonStep twoLinkFlowMap u (andersonDiffToWeight η) 1 :=
    bcmAndersonUpdate_eq_andersonStep twoLinkFlowMap u η 1
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have hzero_res :
      e (Fin.last 1) - ∑ i : Fin 1, η i • (e i.succ - e i.castSucc) = 0 := by
    funext a b q
    simp only [e, u, x1, x0, hlast1, Fin.sum_univ_one, Fin.succ_zero_eq_one,
      Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero, andersonResidual_apply,
      twoLinkFlowMap_apply, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_fin_one, η]
    ring
  have hmin : IsAndersonDiffMinimizer (assignmentInnerForm (Q := TwoLinkHom)) e η := by
    intro θ'
    rw [hzero_res, formNorm_zero]
    exact formNorm_nonneg _ _
  have hls : Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
      (assignmentEquivEuclidean (e (Fin.last 1))) (WithLp.toLp 2 η) :=
    (isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer e η).mpr hmin
  have hfp : twoLinkFlowMap (bcmAndersonUpdate twoLinkFlowMap u η 1) =
      bcmAndersonUpdate twoLinkFlowMap u η 1 := by
    have hval : ∀ {a b : Fin 2} (q : TwoLinkHom a b),
        bcmAndersonUpdate twoLinkFlowMap u η 1 q = 2 := by
      intro a b q
      simp only [bcmAndersonUpdate_apply, bcmAndersonDir_apply, u, x1, x0, hlast1,
        Fin.sum_univ_one, Fin.succ_zero_eq_one, Fin.castSucc_zero, sDiff_apply, yDiff_apply,
        andersonResidual_apply, twoLinkFlowMap_apply, Pi.zero_apply, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, η]
      ring
    funext a b q
    rw [twoLinkFlowMap_apply, hval q]
    norm_num
  exact ⟨hbridge, hls, hmin, hfp⟩

/-- Negative separation witness on the 2-link network `TwoLinkHom`: the competing parameter
`η' = 0` fails both `Matrix.IsLeastSquaresSol` and `IsAndersonDiffMinimizer` on the history
window `u = ![0, twoLinkFlowMap 0]`. -/
theorem exists_not_twoLink_leastSquares_witness :
    let x0 : TauCeti.Assignment TwoLinkHom ℝ := 0
    let x1 : TauCeti.Assignment TwoLinkHom ℝ := twoLinkFlowMap x0
    let u : Fin 2 → TauCeti.Assignment TwoLinkHom ℝ := ![x0, x1]
    let e : Fin 2 → TauCeti.Assignment TwoLinkHom ℝ :=
      fun j ↦ andersonResidual twoLinkFlowMap (u j)
    ¬ Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
        (assignmentEquivEuclidean (e (Fin.last 1))) 0 ∧
      ¬ IsAndersonDiffMinimizer (assignmentInnerForm (Q := TwoLinkHom)) e 0 := by
  intro x0 x1 u e
  have hlast1 : (Fin.last 1 : Fin 2) = 1 := rfl
  have hnot_min : ¬ IsAndersonDiffMinimizer (assignmentInnerForm (Q := TwoLinkHom)) e 0 := by
    intro hmin
    have hle := hmin ![-1]
    have hzero_res :
        e (Fin.last 1) - ∑ i : Fin 1, (![-1] : Fin 1 → ℝ) i • (e i.succ - e i.castSucc) = 0 := by
      funext a b q
      simp only [e, u, x1, x0, hlast1, Fin.sum_univ_one, Fin.succ_zero_eq_one,
        Fin.castSucc_zero, Matrix.cons_val_one, Matrix.cons_val_zero, andersonResidual_apply,
        twoLinkFlowMap_apply, Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_fin_one]
      ring
    have he1_zero : formNorm (assignmentInnerForm (Q := TwoLinkHom)) (e (Fin.last 1)) = 0 := by
      have hsub : e (Fin.last 1) - ∑ i : Fin 1, (0 : Fin 1 → ℝ) i • (e i.succ - e i.castSucc) =
          e (Fin.last 1) := by simp
      rw [hsub, hzero_res, formNorm_zero] at hle
      exact le_antisymm hle (formNorm_nonneg _ _)
    have he1_eq : e (Fin.last 1) = 0 :=
      (formNorm_eq_zero_iff isInnerProductForm_assignmentInnerForm).mp he1_zero
    have hv := congrArg (fun f : TauCeti.Assignment TwoLinkHom ℝ ↦ f twoLink0) he1_eq
    simp only [e, u, x1, x0, hlast1, Matrix.cons_val_one, Matrix.cons_val_zero,
      andersonResidual_apply, twoLinkFlowMap_apply, Pi.zero_apply, Pi.sub_apply] at hv
    norm_num at hv
  have hnot_ls : ¬ Matrix.IsLeastSquaresSol (assignmentResidualDiffMatrix e)
      (assignmentEquivEuclidean (e (Fin.last 1))) 0 := by
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) = WithLp.toLp 2 (0 : Fin 1 → ℝ) := rfl
    rw [h0, isLeastSquaresSol_assignment_iff_isAndersonDiffMinimizer]
    exact hnot_min
  exact ⟨hnot_ls, hnot_min⟩

/-- Projected nonnegativity and safeguarded halving-step descent witness on `TwoLinkHom`. -/
theorem twoLink_projected_and_safeguarded_witness :
    let G : EuclideanSpace ℝ (LinkIndex TwoLinkHom) → EuclideanSpace ℝ (LinkIndex TwoLinkHom) :=
      fun v ↦ assignmentEquivEuclidean (twoLinkFlowMap (assignmentEquivEuclidean.symm v))
    let x1 : EuclideanSpace ℝ (LinkIndex TwoLinkHom) :=
      assignmentEquivEuclidean (twoLinkFlowMap 0)
    let d : EuclideanSpace ℝ (LinkIndex TwoLinkHom) :=
      assignmentEquivEuclidean
        (bcmAndersonDir twoLinkFlowMap ![0, twoLinkFlowMap 0] ![-1] 1)
    (∀ y : TauCeti.Assignment TwoLinkHom ℝ, 0 ≤ projectedUpdate twoLinkFlowMap y) ∧
      ‖andersonResidual G (safeguardedAndersonStep G x1 d 1 1)‖ < ‖andersonResidual G x1‖ := by
  intro G x1 d
  refine ⟨fun y a b q ↦ ?_, norm_andersonResidual_safeguardedStep_lt ?_⟩
  · have hnn : 0 ≤ posPartAssignment y q := posPartAssignment_nonneg y a b q
    change 0 ≤ projectedUpdate twoLinkFlowMap y q
    rw [projectedUpdate_apply, twoLinkFlowMap_apply]
    linarith
  · refine ⟨0, Nat.zero_le 1, ?_⟩
    have hstep : stepHalve x1 d 0 =
        assignmentEquivEuclidean
          (bcmAndersonUpdate twoLinkFlowMap ![0, twoLinkFlowMap 0] ![-1] 1) := by
      rw [stepHalve_zero, ← map_add]
      congr 1
    have hres0 : andersonResidual G (stepHalve x1 d 0) = 0 := by
      rw [andersonResidual_apply, hstep]
      have hfp := exists_twoLink_anderson_witness.2.2.2
      change assignmentEquivEuclidean
          (twoLinkFlowMap (assignmentEquivEuclidean.symm (assignmentEquivEuclidean
            (bcmAndersonUpdate twoLinkFlowMap ![0, twoLinkFlowMap 0] ![-1] 1)))) -
          assignmentEquivEuclidean
            (bcmAndersonUpdate twoLinkFlowMap ![0, twoLinkFlowMap 0] ![-1] 1) = 0
      rw [LinearEquiv.symm_apply_apply, hfp, sub_self]
    have hx1_ne : andersonResidual G x1 ≠ 0 := by
      intro h0
      have hv := congrArg (fun v : EuclideanSpace ℝ (LinkIndex TwoLinkHom) ↦ v ⟨0, 1, twoLink0⟩) h0
      simp only [andersonResidual_apply, G, x1, PiLp.sub_apply, assignmentEquivEuclidean_apply,
        assignmentEquivEuclidean_symm_apply, twoLinkFlowMap_apply, Pi.zero_apply,
        PiLp.zero_apply] at hv
      norm_num at hv
    rw [hres0, norm_zero]
    exact norm_pos_iff.mpr hx1_ne

end TwoLinkWitnesses

end Papers.arxiv_2610_29151
