module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Papers.arxiv_2609_35466.PolicyAndAlgorithm
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Legendre Differential Operator, Pullback Hessian Identity, and Curvature Supremum

Formalization of Definition 3 and the pullback chain-rule
Hessian identity under $\tanh$ for *An analysis of Mirror-Descent Soft Actor-Critic*
(`arXiv:2609.35466v1`):

* `actionDiagMatrix` $D(a)$, `actionSqrtDiagMatrix` $D(a)^{1/2}$, `actionPartial`, `actionHessian`,
  and `legendreDiffOp` $\mathcal{T}$, with symmetry (`isHermitian_legendreDiffOp`), continuity
  (`continuous_legendreDiffOp`), and 1D classical Legendre reduction (`legendreDiffOp_fin_one`).
* Chain-rule pullback Hessian bilinear form (`sndFDeriv_comp_vecTanh_eq`) and matrix entry
  (`hessian_comp_vecTanh_eq`) identities.
* Euclidean operator norm `euclMatrixOpNorm`, bounded critic curvature predicate
  `HasBoundedCriticCurvature`, and totalization-guarded `criticCurvatureSup` $R_{\widehat{Q}}$.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 8 (`\label{def:differential_operator}`, Eq. (416)–(431), Eq. (436)).
  * Appendix D (Eq. (1107)–(1112)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Definition 3: Diagonal Jacobian matrices and Legendre differential operator $\mathcal{T}$ -/

/-- Diagonal Jacobian matrix $D(a) = \mathrm{diag}(1 - a_1^2, \ldots, 1 - a_M^2)$ for
$a \in A = (-1, 1)^M$. -/
def actionDiagMatrix {M : ℕ} (a : ActionSpace M) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ 1 - (a.1.ofLp i) ^ 2

theorem actionDiagMatrix_def {M : ℕ} (a : ActionSpace M) :
    actionDiagMatrix a = Matrix.diagonal fun i ↦ 1 - (a.1.ofLp i) ^ 2 := by rfl

@[simp]
theorem actionDiagMatrix_apply_same {M : ℕ} (a : ActionSpace M) (i : Fin M) :
    actionDiagMatrix a i i = 1 - (a.1.ofLp i) ^ 2 := by
  simp [actionDiagMatrix]

theorem actionDiagMatrix_apply_of_ne {M : ℕ} (a : ActionSpace M) {i j : Fin M} (hij : i ≠ j) :
    actionDiagMatrix a i j = 0 := by
  simp [actionDiagMatrix, hij]

/-- Square root $D(a)^{1/2} = \mathrm{diag}(\sqrt{1 - a_1^2}, \ldots, \sqrt{1 - a_M^2})$ of
`actionDiagMatrix a`. -/
def actionSqrtDiagMatrix {M : ℕ} (a : ActionSpace M) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun i ↦ √(1 - (a.1.ofLp i) ^ 2)

theorem actionSqrtDiagMatrix_def {M : ℕ} (a : ActionSpace M) :
    actionSqrtDiagMatrix a = Matrix.diagonal fun i ↦ √(1 - (a.1.ofLp i) ^ 2) := by rfl

@[simp]
theorem actionSqrtDiagMatrix_apply_same {M : ℕ} (a : ActionSpace M) (i : Fin M) :
    actionSqrtDiagMatrix a i i = √(1 - (a.1.ofLp i) ^ 2) := by
  simp [actionSqrtDiagMatrix]

theorem actionSqrtDiagMatrix_apply_of_ne {M : ℕ} (a : ActionSpace M) {i j : Fin M} (hij : i ≠ j) :
    actionSqrtDiagMatrix a i j = 0 := by
  simp [actionSqrtDiagMatrix, hij]

/-- $D(a)^{1/2} D(a)^{1/2} = D(a)$ for all $a \in A$. -/
theorem actionSqrtDiagMatrix_mul_self {M : ℕ} (a : ActionSpace M) :
    actionSqrtDiagMatrix a * actionSqrtDiagMatrix a = actionDiagMatrix a := by
  rw [actionSqrtDiagMatrix_def, actionDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  exact Real.mul_self_sqrt (one_sub_coord_sq_pos a i).le

/-- $D(a)$ is symmetric (`IsHermitian`). -/
theorem isHermitian_actionDiagMatrix {M : ℕ} (a : ActionSpace M) :
    (actionDiagMatrix a).IsHermitian := by
  rw [actionDiagMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro i
  exact isSelfAdjoint_iff.mpr rfl

/-- $D(a)^{1/2}$ is symmetric (`IsHermitian`). -/
theorem isHermitian_actionSqrtDiagMatrix {M : ℕ} (a : ActionSpace M) :
    (actionSqrtDiagMatrix a).IsHermitian := by
  rw [actionSqrtDiagMatrix_def, Matrix.isHermitian_diagonal_iff]
  intro i
  exact isSelfAdjoint_iff.mpr rfl

/-- Strict positivity $0 < \det D(a)$ for all $a \in A$. -/
theorem det_actionDiagMatrix_pos {M : ℕ} (a : ActionSpace M) :
    0 < (actionDiagMatrix a).det := by
  rw [actionDiagMatrix_def, Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ ↦ one_sub_coord_sq_pos a i

/-- Upper bound $\det D(a) \le 1$ for all $a \in A$. -/
theorem det_actionDiagMatrix_le_one {M : ℕ} (a : ActionSpace M) :
    (actionDiagMatrix a).det ≤ 1 := by
  rw [actionDiagMatrix_def, Matrix.det_diagonal]
  exact Finset.prod_le_one₀ (fun i _ ↦ (one_sub_coord_sq_pos a i).le)
    (fun i _ ↦ one_sub_coord_sq_le_one a i)

/-- Coordinate partial derivative $\partial_{a_i} f(a)$ of $f : A \to \mathbb{R}$ via its ambient
extension `extendActionFn f`. -/
def actionPartial {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) (i : Fin M) : ℝ :=
  fderiv ℝ (extendActionFn f) a.1 (EuclideanSpace.single i 1)

theorem actionPartial_def {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) (i : Fin M) :
    actionPartial f a i = fderiv ℝ (extendActionFn f) a.1 (EuclideanSpace.single i 1) := by rfl

/-- Euclidean Hessian matrix $\nabla_a^2 f(a) \in \mathbb{R}^{M \times M}$ of $f : A \to \mathbb{R}$
via its ambient extension `extendActionFn f`. -/
def actionHessian {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single j 1)) a.1
      (EuclideanSpace.single i 1)

theorem actionHessian_apply {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) (i j : Fin M) :
    actionHessian f a i j =
      fderiv ℝ (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single j 1)) a.1
        (EuclideanSpace.single i 1) := by rfl

/-- **Definition 3 (Legendre differential operator $\mathcal{T}$)** for $f : A \to \mathbb{R}$:
$(\mathcal{T} f)(a) = D(a)^{1/2} \nabla_a^2 f(a) D(a)^{1/2} -
2 \mathrm{diag}(a_1 \partial_{a_1} f(a), \ldots, a_M \partial_{a_M} f(a))$. -/
def legendreDiffOp {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) :
    Matrix (Fin M) (Fin M) ℝ :=
  actionSqrtDiagMatrix a * actionHessian f a * actionSqrtDiagMatrix a -
    (2 : ℝ) • Matrix.diagonal fun i ↦ a.1.ofLp i * actionPartial f a i

theorem legendreDiffOp_def {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) :
    legendreDiffOp f a =
      actionSqrtDiagMatrix a * actionHessian f a * actionSqrtDiagMatrix a -
        (2 : ℝ) • Matrix.diagonal fun i ↦ a.1.ofLp i * actionPartial f a i := by rfl

/-- Componentwise formula for $\mathcal{T} f(a)$ (`main_arxiv.tex` Eq. (424)–(429)). -/
theorem legendreDiffOp_apply {M : ℕ} (f : ActionSpace M → ℝ) (a : ActionSpace M) (i j : Fin M) :
    legendreDiffOp f a i j =
      if i = j then
        (1 - (a.1.ofLp i) ^ 2) * actionHessian f a i i - 2 * a.1.ofLp i * actionPartial f a i
      else
        √((1 - (a.1.ofLp i) ^ 2) * (1 - (a.1.ofLp j) ^ 2)) * actionHessian f a i j := by
  rw [legendreDiffOp_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    actionSqrtDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  split_ifs with hij
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    have hsq := Real.mul_self_sqrt (one_sub_coord_sq_pos a i).le
    have hcomm :
        √(1 - (a.1.ofLp i) ^ 2) * actionHessian f a i i * √(1 - (a.1.ofLp i) ^ 2) =
          (√(1 - (a.1.ofLp i) ^ 2) * √(1 - (a.1.ofLp i) ^ 2)) * actionHessian f a i i := by ring
    rw [hcomm, hsq]
    ring
  · rw [Matrix.diagonal_apply_ne _ hij, mul_zero, sub_zero,
      Real.sqrt_mul (one_sub_coord_sq_pos a i).le]
    ring

private lemma fderiv_apply_eq_fderiv_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) (v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y w) x v = fderiv ℝ (fderiv ℝ g) x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hclm : HasFDerivAt (fun y ↦ (ContinuousLinearMap.apply ℝ ℝ w) (fderiv ℝ g y))
      ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp x hd.hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hclm.fderiv

/-- Smoothness at a point of `extendActionFn f` when `IsC2OnAction f` holds. -/
theorem contDiffAt_extendActionFn {M : ℕ} {f : ActionSpace M → ℝ}
    (hf : IsC2OnAction f) (a : ActionSpace M) :
    ContDiffAt ℝ 2 (extendActionFn f) a.1 :=
  (isC2OnAction_iff.mp hf a.1 a.2).contDiffAt ((isOpen_actionBox M).mem_nhds a.2)

/-- The Hessian $\nabla_a^2 f(a)$ of $f \in C^2(A)$ is symmetric (`IsHermitian`) by Schwarz's
theorem. -/
theorem isHermitian_actionHessian {M : ℕ} {f : ActionSpace M → ℝ}
    (hf : IsC2OnAction f) (a : ActionSpace M) :
    (actionHessian f a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, actionHessian_apply]
  have hca := contDiffAt_extendActionFn hf a
  rw [fderiv_apply_eq_fderiv_fderiv hca, fderiv_apply_eq_fderiv_fderiv hca]
  exact (hca.isSymmSndFDerivAt (by simp)).eq _ _

/-- Symmetry of $(\mathcal{T} f)(a)$ for every $f \in C^2(A)$. -/
theorem isHermitian_legendreDiffOp {M : ℕ} {f : ActionSpace M → ℝ}
    (hf : IsC2OnAction f) (a : ActionSpace M) :
    (legendreDiffOp f a).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, legendreDiffOp_apply]
  split_ifs with h1 h2 h2
  · subst h1; rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · have hH : actionHessian f a j i = actionHessian f a i j := by
      simpa [Matrix.conjTranspose_apply, star_trivial] using
        congrFun (congrFun (isHermitian_actionHessian hf a) i) j
    rw [hH, mul_comm (1 - (a.1.ofLp j) ^ 2)]

/-- Continuity of $a \mapsto (\mathcal{T} f)(a)$ on $A$ when $f \in C^2(A)$ (`main_arxiv.tex`
L422). -/
theorem continuous_legendreDiffOp {M : ℕ} {f : ActionSpace M → ℝ} (hf : IsC2OnAction f) :
    Continuous (legendreDiffOp f) := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ (extendActionFn f)) (ActionBox M) :=
    (isC2OnAction_iff.mp hf).fderiv_of_isOpen (isOpen_actionBox M) le_rfl
  have h1c : ContinuousOn (fderiv ℝ (extendActionFn f)) (ActionBox M) := h1.continuousOn
  have h2c : ContinuousOn (fderiv ℝ (fderiv ℝ (extendActionFn f))) (ActionBox M) :=
    h1.continuousOn_fderiv_of_isOpen (isOpen_actionBox M) le_rfl
  refine continuous_matrix fun i j ↦ ?_
  have hpart : ∀ k : Fin M, Continuous (fun a : ActionSpace M ↦ actionPartial f a k) := by
    intro k
    have heval : Continuous (fun L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single k 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).continuous
    exact heval.comp (h1c.comp_continuous continuous_subtype_val fun a ↦ a.2)
  have hhess : Continuous (fun a : ActionSpace M ↦ actionHessian f a i j) := by
    have heq : (fun a : ActionSpace M ↦ actionHessian f a i j) =
        fun a : ActionSpace M ↦
          fderiv ℝ (fderiv ℝ (extendActionFn f)) a.1
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      ext a
      rw [actionHessian_apply, fderiv_apply_eq_fderiv_fderiv (contDiffAt_extendActionFn hf a)]
    rw [heq]
    have hev1 : Continuous (fun B : EuclideanSpace ℝ (Fin M) →L[ℝ]
        (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) ↦ B (EuclideanSpace.single i 1)) :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i 1)).continuous
    have hev2 : Continuous (fun L : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ ↦
        L (EuclideanSpace.single j 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous
    exact (hev2.comp hev1).comp (h2c.comp_continuous continuous_subtype_val fun a ↦ a.2)
  have hcoord : ∀ k : Fin M, Continuous (fun a : ActionSpace M ↦ a.1.ofLp k) := fun k ↦
    (PiLp.continuous_apply 2 _ k).comp continuous_subtype_val
  have heq : (fun a : ActionSpace M ↦ legendreDiffOp f a i j) =
      if i = j then
        fun a ↦ (1 - (a.1.ofLp i) ^ 2) * actionHessian f a i i -
          2 * a.1.ofLp i * actionPartial f a i
      else
        fun a ↦ √((1 - (a.1.ofLp i) ^ 2) * (1 - (a.1.ofLp j) ^ 2)) * actionHessian f a i j := by
    ext a
    by_cases hij : i = j <;> simp [legendreDiffOp_apply, hij]
  rw [heq]
  split_ifs with hij
  · subst hij
    have hc1 := hcoord i
    have hp1 := hpart i
    fun_prop
  · have hci := hcoord i
    have hcj := hcoord j
    fun_prop

/-- **1D Classical Legendre Reduction** (`main_arxiv.tex` L431): for $M = 1$ and
$g \in C^2((-1, 1))$, setting $f(a) = g(a_0)$ gives
$(\mathcal{T} f)_{00}(a) = \frac{d}{dx}\bigl((1 - x^2) g'(x)\bigr)\big|_{x = a_0}$. -/
theorem legendreDiffOp_fin_one {g : ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (Ioo (-1) 1))
    (a : ActionSpace 1) :
    legendreDiffOp (fun b : ActionSpace 1 ↦ g (b.1.ofLp 0)) a 0 0 =
      deriv (fun x : ℝ ↦ (1 - x ^ 2) * deriv g x) (a.1.ofLp 0) := by
  let f : ActionSpace 1 → ℝ := fun b ↦ g (b.1.ofLp 0)
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin 1 ↦ ℝ) 0
  have hp1 : p (EuclideanSpace.single (0 : Fin 1) 1) = 1 := by simp [p]
  have heq_nhds : extendActionFn f =ᶠ[𝓝 a.1] fun x ↦ g (p x) := by
    filter_upwards [(isOpen_actionBox 1).mem_nhds a.2] with x hx
    exact extendActionFn_coe f ⟨x, hx⟩
  have ha0 : a.1.ofLp 0 ∈ Ioo (-1 : ℝ) 1 := mem_actionBox_iff.mp a.2 0
  have hga : ContDiffAt ℝ 2 g (a.1.ofLp 0) :=
    (hg (a.1.ofLp 0) ha0).contDiffAt (isOpen_Ioo.mem_nhds ha0)
  have hda : DifferentiableAt ℝ g (a.1.ofLp 0) := hga.differentiableAt two_ne_zero
  have hd_g' : DifferentiableAt ℝ (deriv g) (a.1.ofLp 0) :=
    (((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).mp hg).2.2.differentiableOn
      one_ne_zero (a.1.ofLp 0) ha0).differentiableAt (isOpen_Ioo.mem_nhds ha0)
  have hpart : actionPartial f a 0 = deriv g (a.1.ofLp 0) := by
    rw [actionPartial_def, heq_nhds.fderiv_eq]
    have hcomp : HasFDerivAt (fun x ↦ g (p x)) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv g (p a.1))).comp p) a.1 :=
      hda.hasDerivAt.hasFDerivAt.comp a.1 p.hasFDerivAt
    rw [hcomp.fderiv]
    simp [hp1, p]
  have hfderiv_nhds :
      (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single (0 : Fin 1) 1)) =ᶠ[𝓝 a.1]
        fun x ↦ deriv g (p x) := by
    filter_upwards [(isOpen_actionBox 1).mem_nhds a.2] with x hx
    have hx0 : p x ∈ Ioo (-1 : ℝ) 1 := mem_actionBox_iff.mp hx 0
    have hgx : DifferentiableAt ℝ g (p x) :=
      ((hg (p x) hx0).contDiffAt (isOpen_Ioo.mem_nhds hx0)).differentiableAt two_ne_zero
    have heqx : extendActionFn f =ᶠ[𝓝 x] fun y ↦ g (p y) := by
      filter_upwards [(isOpen_actionBox 1).mem_nhds hx] with y hy
      exact extendActionFn_coe f ⟨y, hy⟩
    rw [heqx.fderiv_eq]
    have hcomp : HasFDerivAt (fun y ↦ g (p y)) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (deriv g (p x))).comp p) x :=
      hgx.hasDerivAt.hasFDerivAt.comp x p.hasFDerivAt
    rw [hcomp.fderiv]
    simp [hp1]
  have hhess : actionHessian f a 0 0 = deriv (deriv g) (a.1.ofLp 0) := by
    rw [actionHessian_apply, hfderiv_nhds.fderiv_eq]
    have hcomp : HasFDerivAt (deriv g ∘ p) ((deriv (deriv g) (p a.1)) • p) a.1 :=
      HasDerivAt.comp_hasFDerivAt (h₂ := deriv g) a.1 hd_g'.hasDerivAt p.hasFDerivAt
    change fderiv ℝ (deriv g ∘ p) a.1 (EuclideanSpace.single 0 1) = _
    rw [hcomp.fderiv]
    simp [hp1, p]
  have hprod : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) * deriv g x)
      (-(2 * a.1.ofLp 0) * deriv g (a.1.ofLp 0) +
        (1 - (a.1.ofLp 0) ^ 2) * deriv (deriv g) (a.1.ofLp 0)) (a.1.ofLp 0) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * a.1.ofLp 0)) (a.1.ofLp 0) := by
      convert (hasDerivAt_const (a.1.ofLp 0) (1 : ℝ)).sub (hasDerivAt_pow 2 (a.1.ofLp 0)) using 1
      ring
    exact h1.mul hd_g'.hasDerivAt
  change legendreDiffOp f a 0 0 = deriv (fun x : ℝ ↦ (1 - x ^ 2) * deriv g x) (a.1.ofLp 0)
  rw [legendreDiffOp_apply]
  simp only [↓reduceIte, hpart, hhess, hprod.deriv]
  ring

/-! ### Chain-rule pullback Hessian identity under $\tanh$ (`main_arxiv.tex` L1107–1112) -/

private lemma hasFDerivAt_vecTanhVal {M : ℕ} (u : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (vecTanhVal : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin M))
      (Matrix.toEuclideanLin (actionDiagMatrix (vecTanh u))).toContinuousLinearMap u := by
  have hcoord : ∀ i : Fin M,
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ (vecTanhVal v).ofLp i)
        ((1 - Real.tanh (u.ofLp i) ^ 2) •
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u := by
    intro i
    have ht : HasDerivAt Real.tanh (1 - Real.tanh (u.ofLp i) ^ 2) (u.ofLp i) := by
      rw [Real.one_sub_tanh_sq]
      exact Real.hasDerivAt_tanh (u.ofLp i)
    have hfun_i : (fun v : EuclideanSpace ℝ (Fin M) ↦ (vecTanhVal v).ofLp i) =
        Real.tanh ∘
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) := by
      ext v; simp
    rw [hfun_i]
    exact ht.comp_hasFDerivAt u
      (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt
  have hpi : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ fun i : Fin M ↦ (vecTanhVal v).ofLp i)
      (ContinuousLinearMap.pi fun i : Fin M ↦
        (1 - Real.tanh (u.ofLp i) ^ 2) •
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u :=
    hasFDerivAt_pi.mpr hcoord
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M ↦ ℝ)).symm.hasFDerivAt.comp u hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  simp [actionDiagMatrix, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- For $f \in C^2(A)$, the pullback $u \mapsto f(\tanh u)$ is $C^2$ on $\mathbb{R}^M$. -/
theorem contDiff_comp_vecTanh {M : ℕ} {f : ActionSpace M → ℝ} (hf : IsC2OnAction f) :
    ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin M) ↦ f (vecTanh u)) := by
  have heq : (fun u : EuclideanSpace ℝ (Fin M) ↦ f (vecTanh u)) =
      extendActionFn f ∘ vecTanhVal := by
    ext u; simp
  rw [heq]
  exact (isC2OnAction_iff.mp hf).comp_contDiff (contDiff_vecTanhVal M)
    (fun u ↦ vecTanhVal_mem_actionBox u)

/-- First Fréchet derivative of $u \mapsto f(\tanh u)$ via `actionDiagMatrix` and
`extendActionFn f`. -/
theorem hasFDerivAt_comp_vecTanh {M : ℕ} {f : ActionSpace M → ℝ} (hf : IsC2OnAction f)
    (u : EuclideanSpace ℝ (Fin M)) :
    HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ f (vecTanh v))
      ((fderiv ℝ (extendActionFn f) (vecTanhVal u)).comp
        (Matrix.toEuclideanLin (actionDiagMatrix (vecTanh u))).toContinuousLinearMap) u := by
  have hfa : HasFDerivAt (extendActionFn f) (fderiv ℝ (extendActionFn f) (vecTanhVal u))
      (vecTanhVal u) := by
    simpa [coe_vecTanh] using
      ((contDiffAt_extendActionFn hf (vecTanh u)).differentiableAt two_ne_zero).hasFDerivAt
  have heq : (fun v : EuclideanSpace ℝ (Fin M) ↦ f (vecTanh v)) =
      extendActionFn f ∘ vecTanhVal := by
    ext v; simp
  rw [heq]
  exact hfa.comp u (hasFDerivAt_vecTanhVal u)

/-- Coordinate expansion of the first Fréchet derivative of $u \mapsto f(\tanh u)$. -/
theorem fderiv_comp_vecTanh_apply {M : ℕ} {f : ActionSpace M → ℝ} (hf : IsC2OnAction f)
    (u d : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (fun v ↦ f (vecTanh v)) u d =
      ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * actionPartial f (vecTanh u) i * d.ofLp i := by
  rw [(hasFDerivAt_comp_vecTanh hf u).fderiv, ContinuousLinearMap.comp_apply]
  have hv : (Matrix.toEuclideanLin (actionDiagMatrix (vecTanh u))).toContinuousLinearMap d =
      ∑ i : Fin M, ((1 - Real.tanh (u.ofLp i) ^ 2) * d.ofLp i) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, actionDiagMatrix,
      EuclideanSpace.single, Pi.single_apply]
  rw [hv, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, actionPartial_def, coe_vecTanh]
  ring

/-- **Chain-rule pullback Hessian bilinear form identity** (`main_arxiv.tex` L1107–1112):
for $f \in C^2(A)$ and any $u, d_1, d_2 \in \mathbb{R}^M$,
$D^2(f \circ \tanh)(u)[d_2, d_1] =
\langle d_2, D(\tanh u)^{1/2} (\mathcal{T} f)(\tanh u) D(\tanh u)^{1/2} d_1 \rangle$. -/
theorem sndFDeriv_comp_vecTanh_eq {M : ℕ} {f : ActionSpace M → ℝ} (hf : IsC2OnAction f)
    (u d₁ d₂ : EuclideanSpace ℝ (Fin M)) :
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ f (vecTanh w)) v d₁) u d₂ =
      ⟪d₂, Matrix.toEuclideanLin
        (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp f (vecTanh u) *
          actionSqrtDiagMatrix (vecTanh u)) d₁⟫ := by
  have hfun : (fun v ↦ fderiv ℝ (fun w ↦ f (vecTanh w)) v d₁) =
      fun v ↦ ∑ i : Fin M,
        (1 - Real.tanh (v.ofLp i) ^ 2) * actionPartial f (vecTanh v) i * d₁.ofLp i := by
    ext v; exact fderiv_comp_vecTanh_apply hf v d₁
  rw [hfun]
  let Dlin := (Matrix.toEuclideanLin (actionDiagMatrix (vecTanh u))).toContinuousLinearMap
  have hterm : ∀ i : Fin M,
      HasFDerivAt
        (fun v : EuclideanSpace ℝ (Fin M) ↦
          (1 - Real.tanh (v.ofLp i) ^ 2) * actionPartial f (vecTanh v) i * d₁.ofLp i)
        ((((-2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2)) *
              actionPartial f (vecTanh u) i) •
            (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ) +
          (1 - Real.tanh (u.ofLp i) ^ 2) •
            ((fderiv ℝ (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single i 1))
                (vecTanhVal u)).comp Dlin)).smulRight
          (d₁.ofLp i) |>.comp (ContinuousLinearMap.id ℝ _)) u := by
    intro i
    have ht : HasDerivAt Real.tanh (1 - Real.tanh (u.ofLp i) ^ 2) (u.ofLp i) := by
      rw [Real.one_sub_tanh_sq]; exact Real.hasDerivAt_tanh (u.ofLp i)
    have hfactor1 : HasDerivAt (fun r : ℝ ↦ 1 - Real.tanh r ^ 2)
        (-2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2)) (u.ofLp i) := by
      have hsq := ht.pow 2
      have hsub := (hasDerivAt_const (u.ofLp i) (1 : ℝ)).sub hsq
      convert hsub using 1; ring
    have hf1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ 1 - Real.tanh (v.ofLp i) ^ 2)
        ((-2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2)) •
          (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)) u :=
      HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ ↦ 1 - Real.tanh r ^ 2) u hfactor1
        (PiLp.proj (p := 2) (fun _ : Fin M ↦ ℝ) i : EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ).hasFDerivAt
    have hdiff_part : DifferentiableAt ℝ
        (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single i 1)) (vecTanhVal u) := by
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ (extendActionFn f)) (vecTanhVal u) := by
        simpa [coe_vecTanh] using
          (contDiffAt_extendActionFn hf (vecTanh u)).fderiv_right (m := 1) le_rfl
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).hasFDerivAt.comp
        (vecTanhVal u) (h1.differentiableAt one_ne_zero).hasFDerivAt).differentiableAt
    have hf2 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin M) ↦ actionPartial f (vecTanh v) i)
        ((fderiv ℝ (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single i 1))
            (vecTanhVal u)).comp Dlin) u := by
      have heq_p : (fun v : EuclideanSpace ℝ (Fin M) ↦ actionPartial f (vecTanh v) i) =
          (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single i 1)) ∘ vecTanhVal := by
        ext v; simp [actionPartial_def]
      rw [heq_p]
      exact hdiff_part.hasFDerivAt.comp u (hasFDerivAt_vecTanhVal u)
    have hmul := (hf1.mul hf2).mul_const (d₁.ofLp i)
    refine hmul.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i
  rw [hsum.fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    add_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]
  have hhess_eval : ∀ i : Fin M,
      fderiv ℝ (fun x ↦ fderiv ℝ (extendActionFn f) x (EuclideanSpace.single i 1))
          (vecTanhVal u) (Dlin d₂) =
        ∑ j : Fin M, (1 - Real.tanh (u.ofLp j) ^ 2) * actionHessian f (vecTanh u) j i *
          d₂.ofLp j := by
    intro i
    have hv : Dlin d₂ =
        ∑ j : Fin M, ((1 - Real.tanh (u.ofLp j) ^ 2) * d₂.ofLp j) •
          EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Dlin, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
        actionDiagMatrix, EuclideanSpace.single, Pi.single_apply]
    rw [hv, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, actionHessian_apply, coe_vecTanh]
    ring
  simp_rw [hhess_eval]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  have hrhs :
      ∑ j : Fin M, (∑ i : Fin M,
          (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp f (vecTanh u) *
            actionSqrtDiagMatrix (vecTanh u)) j i * d₁.ofLp i) * d₂.ofLp j =
      ∑ i : Fin M,
        ((-2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2) *
            actionPartial f (vecTanh u) i * d₂.ofLp i +
          (1 - Real.tanh (u.ofLp i) ^ 2) *
            ∑ j : Fin M, (1 - Real.tanh (u.ofLp j) ^ 2) *
              actionHessian f (vecTanh u) j i * d₂.ofLp j) * d₁.ofLp i) := by
    have hmat : ∀ j i : Fin M,
        (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp f (vecTanh u) *
          actionSqrtDiagMatrix (vecTanh u)) j i =
          (1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
            actionHessian f (vecTanh u) j i -
            if j = i then
              2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2) *
                actionPartial f (vecTanh u) i
            else 0 := by
      intro j i
      rw [actionSqrtDiagMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, legendreDiffOp_apply]
      have hj : 0 ≤ 1 - Real.tanh (u.ofLp j) ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
      have hi : 0 ≤ 1 - Real.tanh (u.ofLp i) ^ 2 := by rw [Real.one_sub_tanh_sq]; positivity
      simp only [coe_vecTanh, vecTanhVal_ofLp]
      split_ifs with hji
      · subst hji
        have hsq := Real.mul_self_sqrt hi
        calc √(1 - Real.tanh (u.ofLp j) ^ 2) *
              ((1 - Real.tanh (u.ofLp j) ^ 2) * actionHessian f (vecTanh u) j j -
                2 * Real.tanh (u.ofLp j) * actionPartial f (vecTanh u) j) *
              √(1 - Real.tanh (u.ofLp j) ^ 2)
            = (√(1 - Real.tanh (u.ofLp j) ^ 2) * √(1 - Real.tanh (u.ofLp j) ^ 2)) *
              ((1 - Real.tanh (u.ofLp j) ^ 2) * actionHessian f (vecTanh u) j j -
                2 * Real.tanh (u.ofLp j) * actionPartial f (vecTanh u) j) := by ring
          _ = (1 - Real.tanh (u.ofLp j) ^ 2) *
              ((1 - Real.tanh (u.ofLp j) ^ 2) * actionHessian f (vecTanh u) j j -
                2 * Real.tanh (u.ofLp j) * actionPartial f (vecTanh u) j) := by rw [hsq]
          _ = _ := by ring
      · rw [sub_zero, Real.sqrt_mul hj]
        have hsqj := Real.mul_self_sqrt hj
        have hsqi := Real.mul_self_sqrt hi
        calc √(1 - Real.tanh (u.ofLp j) ^ 2) *
              (√(1 - Real.tanh (u.ofLp j) ^ 2) * √(1 - Real.tanh (u.ofLp i) ^ 2) *
                actionHessian f (vecTanh u) j i) *
              √(1 - Real.tanh (u.ofLp i) ^ 2)
            = (√(1 - Real.tanh (u.ofLp j) ^ 2) * √(1 - Real.tanh (u.ofLp j) ^ 2)) *
              (√(1 - Real.tanh (u.ofLp i) ^ 2) * √(1 - Real.tanh (u.ofLp i) ^ 2)) *
              actionHessian f (vecTanh u) j i := by ring
          _ = (1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
              actionHessian f (vecTanh u) j i := by rw [hsqj, hsqi]
    simp_rw [hmat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit :
        ∑ j : Fin M,
          ((1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
              actionHessian f (vecTanh u) j i -
            if j = i then
              2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2) *
                actionPartial f (vecTanh u) i
            else 0) * d₁.ofLp i * d₂.ofLp j =
          (∑ j : Fin M, (1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
              actionHessian f (vecTanh u) j i * d₁.ofLp i * d₂.ofLp j) -
            2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2) *
              actionPartial f (vecTanh u) i * d₁.ofLp i * d₂.ofLp i := by
      have hterm_eq : ∀ j : Fin M,
          ((1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
              actionHessian f (vecTanh u) j i -
            if j = i then
              2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2) *
                actionPartial f (vecTanh u) i
            else 0) * d₁.ofLp i * d₂.ofLp j =
          (1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
              actionHessian f (vecTanh u) j i * d₁.ofLp i * d₂.ofLp j -
            if j = i then
              2 * Real.tanh (u.ofLp i) * (1 - Real.tanh (u.ofLp i) ^ 2) *
                actionPartial f (vecTanh u) i * d₁.ofLp i * d₂.ofLp j
            else 0 := fun j ↦ by split_ifs <;> ring
      simp_rw [hterm_eq, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [hsplit]
    have hsum_eq :
        ∑ j : Fin M, (1 - Real.tanh (u.ofLp j) ^ 2) * (1 - Real.tanh (u.ofLp i) ^ 2) *
            actionHessian f (vecTanh u) j i * d₁.ofLp i * d₂.ofLp j =
          (1 - Real.tanh (u.ofLp i) ^ 2) *
            (∑ j : Fin M, (1 - Real.tanh (u.ofLp j) ^ 2) *
              actionHessian f (vecTanh u) j i * d₂.ofLp j) * d₁.ofLp i := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum_eq]
    ring
  rw [hrhs]

/-- Matrix-entry form of the chain-rule pullback Hessian identity
(`main_arxiv.tex` Eq. (1107)–(1111)):
$\partial_{u_i u_j}(f(\tanh u)) =
\bigl(D(\tanh u)^{1/2} (\mathcal{T} f)(\tanh u) D(\tanh u)^{1/2}\bigr)_{i j}$. -/
theorem hessian_comp_vecTanh_eq {M : ℕ} {f : ActionSpace M → ℝ} (hf : IsC2OnAction f)
    (u : EuclideanSpace ℝ (Fin M)) (i j : Fin M) :
    fderiv ℝ (fun v ↦ fderiv ℝ (fun w ↦ f (vecTanh w)) v (EuclideanSpace.single j 1)) u
        (EuclideanSpace.single i 1) =
      (actionSqrtDiagMatrix (vecTanh u) * legendreDiffOp f (vecTanh u) *
        actionSqrtDiagMatrix (vecTanh u)) i j := by
  rw [sndFDeriv_comp_vecTanh_eq hf u (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    EuclideanSpace.single, Pi.single_apply, Matrix.mul_apply]

/-! ### Operator norm and critic curvature supremum $R_{\widehat{Q}}$ -/

/-- Euclidean operator norm $|A|_{\mathrm{op}}$ of a real $M \times M$ matrix. -/
def euclMatrixOpNorm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖

theorem euclMatrixOpNorm_def {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    euclMatrixOpNorm A = ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ := by rfl

theorem euclMatrixOpNorm_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    0 ≤ euclMatrixOpNorm A :=
  norm_nonneg _

theorem euclMatrixOpNorm_diagonal_le {M : ℕ} (d : Fin M → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i, |d i| ≤ B) :
    euclMatrixOpNorm (Matrix.diagonal d) ≤ B := by
  rw [euclMatrixOpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap v‖ ^ 2 ≤
      (B * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : ((Matrix.toEuclideanLin (Matrix.diagonal d)).toContinuousLinearMap v).ofLp i =
        d i * v.ofLp i := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hi, mul_pow]
    have hdi : (d i) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (d i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
    exact mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
  exact le_of_sq_le_sq hsq (mul_nonneg hB (norm_nonneg v))

theorem euclMatrixOpNorm_mul_le {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℝ) :
    euclMatrixOpNorm (A * B) ≤ euclMatrixOpNorm A * euclMatrixOpNorm B := by
  rw [euclMatrixOpNorm_def, euclMatrixOpNorm_def, euclMatrixOpNorm_def]
  have hcomp : (Matrix.toEuclideanLin (A * B)).toContinuousLinearMap =
      (Matrix.toEuclideanLin A).toContinuousLinearMap.comp
        (Matrix.toEuclideanLin B).toContinuousLinearMap := by
    ext v i
    simp only [LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.comp_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Quadratic form bound $|\langle v, A v \rangle| \le |A|_{\mathrm{op}} \|v\|_2^2$ for any
real $M \times M$ matrix $A$. -/
theorem abs_inner_toEuclideanLin_le_opNorm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    |⟪v, Matrix.toEuclideanLin A v⟫| ≤ euclMatrixOpNorm A * ‖v‖ ^ 2 := by
  calc |⟪v, Matrix.toEuclideanLin A v⟫|
      ≤ ‖v‖ * ‖Matrix.toEuclideanLin A v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (euclMatrixOpNorm A * ‖v‖) := by
        gcongr
        exact (Matrix.toEuclideanLin A).toContinuousLinearMap.le_opNorm v
    _ = euclMatrixOpNorm A * ‖v‖ ^ 2 := by ring

/-- Totalization guard ensuring the supremum defining $R_{\widehat{Q}}$ is over a bounded set. -/
def HasBoundedCriticCurvature {S : Type*} [MeasurableSpace S] {M : ℕ}
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : Prop :=
  BddAbove (Set.range fun p : ℕ × S × ActionSpace M ↦
    euclMatrixOpNorm (legendreDiffOp (fun a ↦ QHat p.1 (p.2.1, a)) p.2.2))

theorem hasBoundedCriticCurvature_iff {S : Type*} [MeasurableSpace S] {M : ℕ}
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ} :
    HasBoundedCriticCurvature QHat ↔
      BddAbove (Set.range fun p : ℕ × S × ActionSpace M ↦
        euclMatrixOpNorm (legendreDiffOp (fun a ↦ QHat p.1 (p.2.1, a)) p.2.2)) := by rfl

/-- Critic Legendre curvature supremum
$R_{\widehat{Q}} = \sup_{n \in \mathbb{N}, s \in S, a \in A}
|\mathcal{T}(\widehat{Q}^n(s, \cdot))(a)|_{\mathrm{op}}$ (`main_arxiv.tex` Eq. (436)). -/
def criticCurvatureSup {S : Type*} [MeasurableSpace S] {M : ℕ}
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) : ℝ :=
  ⨆ (n : ℕ) (s : S) (a : ActionSpace M),
    euclMatrixOpNorm (legendreDiffOp (fun a' ↦ QHat n (s, a')) a)

theorem criticCurvatureSup_def {S : Type*} [MeasurableSpace S] {M : ℕ}
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) :
    criticCurvatureSup QHat =
      ⨆ (n : ℕ) (s : S) (a : ActionSpace M),
        euclMatrixOpNorm (legendreDiffOp (fun a' ↦ QHat n (s, a')) a) := by rfl

/-- Pointwise bound $|\mathcal{T}(\widehat{Q}^n(s, \cdot))(a)|_{\mathrm{op}} \le R_{\widehat{Q}}$
under `HasBoundedCriticCurvature QHat`. -/
theorem euclMatrixOpNorm_legendreDiffOp_le_criticCurvatureSup {S : Type*} [MeasurableSpace S]
    {M : ℕ} {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat) (n : ℕ) (s : S) (a : ActionSpace M) :
    euclMatrixOpNorm (legendreDiffOp (fun a' ↦ QHat n (s, a')) a) ≤
      criticCurvatureSup QHat := by
  have : Nonempty S := ⟨s⟩
  obtain ⟨B, hB⟩ := hbdd
  have hB' : ∀ n' s' a',
      euclMatrixOpNorm (legendreDiffOp (fun a'' ↦ QHat n' (s', a'')) a') ≤ B := fun n' s' a' ↦
    hB ⟨(n', s', a'), rfl⟩
  have hbdd_a : ∀ n' s', BddAbove (Set.range fun a' : ActionSpace M ↦
      euclMatrixOpNorm (legendreDiffOp (fun a'' ↦ QHat n' (s', a'')) a')) := fun n' s' ↦
    ⟨B, by rintro _ ⟨a', rfl⟩; exact hB' n' s' a'⟩
  have hbdd_s : ∀ n', BddAbove (Set.range fun s' : S ↦
      ⨆ a' : ActionSpace M,
        euclMatrixOpNorm (legendreDiffOp (fun a'' ↦ QHat n' (s', a'')) a')) := fun n' ↦
    ⟨B, by
      rintro _ ⟨s', rfl⟩
      exact ciSup_le fun a' ↦ hB' n' s' a'⟩
  have hbdd_n : BddAbove (Set.range fun n' : ℕ ↦
      ⨆ (s' : S) (a' : ActionSpace M),
        euclMatrixOpNorm (legendreDiffOp (fun a'' ↦ QHat n' (s', a'')) a')) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n', rfl⟩
    exact ciSup_le fun s' ↦ ciSup_le fun a' ↦ hB' n' s' a'
  rw [criticCurvatureSup_def]
  exact (le_ciSup (hbdd_a n s) a).trans
    ((le_ciSup (hbdd_s n) s).trans (le_ciSup hbdd_n n))

/-- Nonnegativity $0 \le R_{\widehat{Q}}$ when $S$ is nonempty and `HasBoundedCriticCurvature QHat`
holds. -/
theorem criticCurvatureSup_nonneg {S : Type*} [MeasurableSpace S] [Nonempty S] {M : ℕ}
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat) :
    0 ≤ criticCurvatureSup QHat := by
  obtain ⟨s⟩ := ‹Nonempty S›
  exact (euclMatrixOpNorm_nonneg _).trans
    (euclMatrixOpNorm_legendreDiffOp_le_criticCurvatureSup hbdd 0 s (actionZero M))

/-- Upper bound on $R_{\widehat{Q}}$ from a uniform bound $B \ge 0$. -/
theorem criticCurvatureSup_le_of_forall {S : Type*} [MeasurableSpace S] {M : ℕ}
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n s a, euclMatrixOpNorm (legendreDiffOp (fun a' ↦ QHat n (s, a')) a) ≤ B) :
    criticCurvatureSup QHat ≤ B := by
  rw [criticCurvatureSup_def]
  refine ciSup_le fun n ↦ ?_
  by_cases hS : Nonempty S
  · refine ciSup_le fun s ↦ ciSup_le fun a ↦ h n s a
  · rw [not_nonempty_iff] at hS
    simp [hB]

end Papers.arxiv_2609_35466
