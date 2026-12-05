module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Lakzian, "A generalization of the
   inverse mapping theorem in infinite dimensions", arXiv:2604.10002 (v1),
   https://arxiv.org/abs/2604.10002. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2604_10002.BanachPrelims
public import Papers.arxiv_2604_10002.GeneralizedIMT
public import Papers.arxiv_2604_10002.PropertyAPairingExamples
public import Papers.arxiv_2604_10002.PropertyAScales

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Connected.Basic

/-!
# Generalized Implicit Function Theorem and Abstract Differential Equation Systems

This module formalizes under standard Lean axioms the generalized implicit function theorem in
infinite dimensions, coupled and decoupled Property $\mathsf{A}$ criteria on product Banach spaces,
and local existence, level-set conservation, and connected-domain uniqueness for abstract
multi-time differential equation systems with possibly discontinuous right-hand sides from
`arXiv:2604.10002v1`.

## Main declarations

- **Graph map and block lower-triangular Fréchet derivative on `WithLp 2 (B₁ × B₂)`**:
  - `graphMap`, `graphMap_def`, `graphMap_apply`, `ofLp_graphMap`, `graphMap_fst`, `graphMap_snd`.
  - `partialFDerivFst`, `partialFDerivSnd`, `apply_eq_partialFDerivFst_add_partialFDerivSnd`,
    `hasFDerivAt_slice_fst`, `hasFDerivAt_slice_snd`.
  - `graphFDerivEquiv`, `graphFDerivEquiv_def`, `graphFDerivEquiv_apply`,
    `graphFDerivEquiv_symm_apply`, `hasFDerivAt_graphMap`.
- **Coupled and decoupled non-$C^1$ Property $\mathsf{A}$ criteria for `graphMap`**:
  - `not_hasStrongPropAAt_snd_proj`: counterexample showing $g(t, x) = x$ on
    $\mathbb{R} \times_2 \mathbb{R}$ fails `HasStrongPropAAt univ g 0` directly, so the implicit
    function theorem requires Property $\mathsf{A}$ on the coupled `graphMap g`.
  - `hasStrongLinAOnAllScales_graphMap_of_slice_lipschitz`: parameterized slice-contraction
    criterion yielding `HasStrongLinAOnAllScales W W (graphMap g)` via Cauchy–Schwarz.
  - `hasStrongLinAOnAllScales_id`, `hasStrongPropAOnAllScales_graphMap_const_fst`,
    `hasWeaklyContPropAOnAllScales_graphMap_const_fst`,
    `hasPropAOnAllScales_graphMap_const_fst`, `hasQNEPropAOnAllScales_graphMap_const_fst`.
- **Generalized implicit function theorem**:
  - `exists_implicitFunction_of_isLocalDiffeomorphOn_graphMap`.
  - `generalized_implicit_function_theorem`: unified four-case implicit function theorem giving
    local level-set graph equivalence and everywhere Fréchet differentiability with explicit
    derivative $-(D_x g)^{-1} \circ D_t g$.
- **Abstract PDE systems with discontinuous right-hand sides**:
  - `implicitPDEField`, `IsImplicitPDESolutionOn`, `implicitPDEField_unique_of_hasFDerivAt`.
  - `exists_counterexample_abstractPDE_missing_minus_sign`: sign counterexample on $g(t, x) = x - t$
    for the un-negated operator $+(D_x g)^{-1} \circ D_t g$.
  - `levelSet_eq_of_isImplicitPDESolutionOn`, `eqOn_of_isImplicitPDESolutionOn`,
    `abstract_pde_local_existence_and_uniqueness`.
  - `hilbertImplicitG`, `hilbertPDERHS`, `hilbertPDESolution`,
    `not_continuousAt_hilbertPDERHS_zero`,
    `hilbertImplicitG_satisfies_implicit_and_pde_theorems`: infinite-dimensional witness on
    $\ell^2(\mathbb{N}, \mathbb{R})$ with operator-norm discontinuous PDE right-hand side at $0$ and
    unique global solution on $B_1(0)$.

## Source correspondence

Anchored to `BanachEDIMTarxivApril2026.tex` (`arXiv:2604.10002v1`):
- Theorem 2 (`\label{thrm:main-2}`, lines 711–713) and Proof of Theorem 2 (lines 907–930):
  `graphMap`, `graphFDerivEquiv`, `hasFDerivAt_graphMap`,
  `exists_implicitFunction_of_isLocalDiffeomorphOn_graphMap`,
  `generalized_implicit_function_theorem`.
- Section 4 (`\label{sec:application}`, `\label{eq:abs-ode}`, lines 931–981):
  `implicitPDEField`, `IsImplicitPDESolutionOn`, `levelSet_eq_of_isImplicitPDESolutionOn`,
  `eqOn_of_isImplicitPDESolutionOn`, `abstract_pde_local_existence_and_uniqueness`, and the
  infinite-dimensional discontinuous-RHS Hilbert witness `hilbertImplicitG`.

## Statement adjustments

- **Coupled `graphMap g` vs direct Property $\mathsf{A}$ on $g : B_1 \times B_2 \to B_2$
  (`not_hasStrongPropAAt_snd_proj`, lines 711–713 & 923)**:
  Theorem 2 states that $g : U \subseteq B_1 \times B_2 \to B_2$ satisfies one of the hypotheses of
  Theorem 1, while the proof applies Lemma 1.3 (`\label{lem:pair}`) to conclude that
  $\mathcal{F}(t, x) = (t, g(t, x))$ satisfies the same hypothesis. Because $g$ maps a product space
  to $B_2$ with positive-dimensional fibers when $B_1 \neq \{0\}$, $g$ cannot satisfy strong
  Property $\mathsf{A}$ directly even for $g(t, x) = x$ on $\mathbb{R} \times_2 \mathbb{R}$
  (`not_hasStrongPropAAt_snd_proj`), and Lemma 1.3 applies directly only to decoupled products
  $(f^1(t), f^2(x))$. Formulating the hypothesis on `graphMap g` (with sufficient slice criteria
  `hasStrongLinAOnAllScales_graphMap_of_slice_lipschitz` and decoupled `*_graphMap_const_fst`)
  aligns Theorem 2 with its proof.
- **Missing minus sign in Section 4 (`exists_counterexample_abstractPDE_missing_minus_sign`, lines
  945, 967 & 972)**:
  Section 4 defines $f(t, x) := [D_x g(t, x)]^{-1} D_t g(t, x)$ and rewrites $u'(t) = f(t, u(t))$ as
  $D_x g(t, u(t)) \circ u'(t) - D_t g(t, u(t)) = 0$, claiming this equals $D_t(g(t, u(t)))$. By the
  chain rule, $D_t(g(t, u(t))) = D_t g(t, u(t)) + D_x g(t, u(t)) \circ u'(t)$, which vanishes iff
  $u'(t) = -[D_x g(t, u(t))]^{-1} D_t g(t, u(t))$ (`implicitPDEField`). On $\mathbb{R}$ with
  $g(t, x) = x - t$ and $u(0) = 0$, the un-negated equation gives $u(t) = -t$ with
  $g(t, u(t)) = -2t \neq g(0, 0)$ for all $t \neq 0$. Also line 952 contains a minor typo
  $u(0) = b \in B_1$ for $b \in B_2$.
-/

public section

open Bornology Filter Function Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2604_10002

/-! ### Graph map and block lower-triangular Fréchet derivative on `WithLp 2 (B₁ × B₂)` -/

section GraphMapAndBlockDerivative

private def inlLpCLM (B₁ B₂ : Type*) [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] : B₁ →L[ℝ] WithLp 2 (B₁ × B₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ B₁ B₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ B₁ B₂)

@[simp]
private lemma inlLpCLM_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (u : B₁) :
    inlLpCLM B₁ B₂ u = (WithLp.equiv 2 (B₁ × B₂)).symm (u, 0) := rfl

private def inrLpCLM (B₁ B₂ : Type*) [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] : B₂ →L[ℝ] WithLp 2 (B₁ × B₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ B₁ B₂).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ B₁ B₂)

@[simp]
private lemma inrLpCLM_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (v : B₂) :
    inrLpCLM B₁ B₂ v = (WithLp.equiv 2 (B₁ × B₂)).symm (0, v) := rfl

private def pairLpCLM {E B₁ B₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (L₁ : E →L[ℝ] B₁) (L₂ : E →L[ℝ] B₂) : E →L[ℝ] WithLp 2 (B₁ × B₂) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ B₁ B₂).symm.toContinuousLinearMap.comp (L₁.prod L₂)

@[simp]
private lemma pairLpCLM_apply {E B₁ B₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (L₁ : E →L[ℝ] B₁) (L₂ : E →L[ℝ] B₂) (x : E) :
    pairLpCLM L₁ L₂ x = (WithLp.equiv 2 (B₁ × B₂)).symm (L₁ x, L₂ x) := rfl

private lemma withLp2_eq_inl_add_inr {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (u : B₁) (v : B₂) :
    (WithLp.equiv 2 (B₁ × B₂)).symm (u, v) = inlLpCLM B₁ B₂ u + inrLpCLM B₁ B₂ v :=
  WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

/-- Coupled graph map $\mathcal{F}(t, x) = (t, g(t, x))$ on the $\ell^2$ product space
`WithLp 2 (B₁ × B₂)`. -/
def graphMap {B₁ B₂ : Type*} (g : WithLp 2 (B₁ × B₂) → B₂) (p : WithLp 2 (B₁ × B₂)) :
    WithLp 2 (B₁ × B₂) :=
  (WithLp.equiv 2 (B₁ × B₂)).symm (p.ofLp.1, g p)

/-- Definitional equality for `graphMap`. -/
theorem graphMap_def {B₁ B₂ : Type*} (g : WithLp 2 (B₁ × B₂) → B₂) :
    graphMap g = fun p ↦ (WithLp.equiv 2 (B₁ × B₂)).symm (p.ofLp.1, g p) := by rfl

/-- Pointwise evaluation formula for `graphMap`. -/
@[simp, grind =]
theorem graphMap_apply {B₁ B₂ : Type*} (g : WithLp 2 (B₁ × B₂) → B₂) (p : WithLp 2 (B₁ × B₂)) :
    graphMap g p = (WithLp.equiv 2 (B₁ × B₂)).symm (p.ofLp.1, g p) := by rfl

/-- Underlying pair `ofLp (graphMap g p)`. -/
@[grind =]
theorem ofLp_graphMap {B₁ B₂ : Type*} (g : WithLp 2 (B₁ × B₂) → B₂) (p : WithLp 2 (B₁ × B₂)) :
    (graphMap g p).ofLp = (p.ofLp.1, g p) := by rfl

/-- First coordinate of `graphMap g p`. -/
@[grind =]
theorem graphMap_fst {B₁ B₂ : Type*} (g : WithLp 2 (B₁ × B₂) → B₂) (p : WithLp 2 (B₁ × B₂)) :
    (graphMap g p).ofLp.1 = p.ofLp.1 := by rfl

/-- Second coordinate of `graphMap g p`. -/
@[grind =]
theorem graphMap_snd {B₁ B₂ : Type*} (g : WithLp 2 (B₁ × B₂) → B₂) (p : WithLp 2 (B₁ × B₂)) :
    (graphMap g p).ofLp.2 = g p := by rfl

/-- First partial-derivative component $D_t g : B_1 \to_L B_2$ extracted from a total continuous
linear derivative $D g : \mathrm{WithLp}\,2\,(B_1 \times B_2) \to_L B_2$ via
$u \mapsto D g(u, 0)$. -/
def partialFDerivFst {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) :
    B₁ →L[ℝ] B₂ :=
  Dg.comp (inlLpCLM B₁ B₂)

/-- Definitional equality for `partialFDerivFst`. -/
theorem partialFDerivFst_def {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) :
    (partialFDerivFst Dg : B₁ → B₂) =
      fun u ↦ Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (u, 0)) := by rfl

/-- Evaluation formula for `partialFDerivFst`. -/
@[simp, grind =]
theorem partialFDerivFst_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (u : B₁) :
    partialFDerivFst Dg u = Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (u, 0)) := by rfl

/-- Second partial-derivative component $D_x g : B_2 \to_L B_2$ extracted from a total continuous
linear derivative $D g : \mathrm{WithLp}\,2\,(B_1 \times B_2) \to_L B_2$ via
$v \mapsto D g(0, v)$. -/
def partialFDerivSnd {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) :
    B₂ →L[ℝ] B₂ :=
  Dg.comp (inrLpCLM B₁ B₂)

/-- Definitional equality for `partialFDerivSnd`. -/
theorem partialFDerivSnd_def {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) :
    (partialFDerivSnd Dg : B₂ → B₂) =
      fun v ↦ Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (0, v)) := by rfl

/-- Evaluation formula for `partialFDerivSnd`. -/
@[simp, grind =]
theorem partialFDerivSnd_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (v : B₂) :
    partialFDerivSnd Dg v = Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (0, v)) := by rfl

/-- Additive decomposition $D g(u, v) = D_t g(u) + D_x g(v)$ on `WithLp 2 (B₁ × B₂)`. -/
theorem apply_eq_partialFDerivFst_add_partialFDerivSnd {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (q : WithLp 2 (B₁ × B₂)) :
    Dg q = partialFDerivFst Dg q.ofLp.1 + partialFDerivSnd Dg q.ofLp.2 := by
  have hq : q = inlLpCLM B₁ B₂ q.ofLp.1 + inrLpCLM B₁ B₂ q.ofLp.2 := by
    rw [← withLp2_eq_inl_add_inr]
    exact (WithLp.ofLp_injective 2 rfl)
  conv_lhs => rw [hq]
  rw [map_add]; rfl

/-- First-variable slice Fréchet derivative: if `HasFDerivAt g Dg p` holds, then
$t \mapsto g(t, p_2)$ has Fréchet derivative `partialFDerivFst Dg` at $p_1$. -/
theorem hasFDerivAt_slice_fst {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {g : WithLp 2 (B₁ × B₂) → B₂}
    {Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂} {p : WithLp 2 (B₁ × B₂)} (hg : HasFDerivAt g Dg p) :
    HasFDerivAt (fun t : B₁ ↦ g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, p.ofLp.2)))
      (partialFDerivFst Dg) p.ofLp.1 := by
  have hinner : HasFDerivAt
      (fun t : B₁ ↦ inlLpCLM B₁ B₂ t + inrLpCLM B₁ B₂ p.ofLp.2) (inlLpCLM B₁ B₂) p.ofLp.1 :=
    (inlLpCLM B₁ B₂).hasFDerivAt.add_const (inrLpCLM B₁ B₂ p.ofLp.2)
  have hp_eq : inlLpCLM B₁ B₂ p.ofLp.1 + inrLpCLM B₁ B₂ p.ofLp.2 = p := by
    rw [← withLp2_eq_inl_add_inr]; exact WithLp.ofLp_injective 2 rfl
  have hcomp : HasFDerivAt
      (fun t : B₁ ↦ g (inlLpCLM B₁ B₂ t + inrLpCLM B₁ B₂ p.ofLp.2))
      (Dg.comp (inlLpCLM B₁ B₂)) p.ofLp.1 :=
    (hp_eq.symm ▸ hg).comp p.ofLp.1 hinner
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ congrArg g (withLp2_eq_inl_add_inr t p.ofLp.2))

/-- Second-variable slice Fréchet derivative: if `HasFDerivAt g Dg p` holds, then
$x \mapsto g(p_1, x)$ has Fréchet derivative `partialFDerivSnd Dg` at $p_2$. -/
theorem hasFDerivAt_slice_snd {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {g : WithLp 2 (B₁ × B₂) → B₂}
    {Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂} {p : WithLp 2 (B₁ × B₂)} (hg : HasFDerivAt g Dg p) :
    HasFDerivAt (fun x : B₂ ↦ g ((WithLp.equiv 2 (B₁ × B₂)).symm (p.ofLp.1, x)))
      (partialFDerivSnd Dg) p.ofLp.2 := by
  have hinner : HasFDerivAt
      (fun x : B₂ ↦ inlLpCLM B₁ B₂ p.ofLp.1 + inrLpCLM B₁ B₂ x) (inrLpCLM B₁ B₂) p.ofLp.2 :=
    (inrLpCLM B₁ B₂).hasFDerivAt.const_add (inlLpCLM B₁ B₂ p.ofLp.1)
  have hp_eq : inlLpCLM B₁ B₂ p.ofLp.1 + inrLpCLM B₁ B₂ p.ofLp.2 = p := by
    rw [← withLp2_eq_inl_add_inr]; exact WithLp.ofLp_injective 2 rfl
  have hcomp : HasFDerivAt
      (fun x : B₂ ↦ g (inlLpCLM B₁ B₂ p.ofLp.1 + inrLpCLM B₁ B₂ x))
      (Dg.comp (inrLpCLM B₁ B₂)) p.ofLp.2 :=
    (hp_eq.symm ▸ hg).comp p.ofLp.2 hinner
  exact hcomp.congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ congrArg g (withLp2_eq_inl_add_inr p.ofLp.1 x))

/-- Invertible block lower-triangular continuous linear equivalence
$(u, v) \mapsto (u, D_t u + D_x v)$ on `WithLp 2 (B₁ × B₂)` with explicit inverse
$(u, w) \mapsto (u, D_x^{-1}(w - D_t u))$. -/
noncomputable def graphFDerivEquiv {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂) :
    WithLp 2 (B₁ × B₂) ≃L[ℝ] WithLp 2 (B₁ × B₂) :=
  ContinuousLinearEquiv.equivOfInverse
    (pairLpCLM (WithLp.fstL 2 ℝ B₁ B₂)
      (Dt.comp (WithLp.fstL 2 ℝ B₁ B₂) + (Dx : B₂ →L[ℝ] B₂).comp (WithLp.sndL 2 ℝ B₁ B₂)))
    (pairLpCLM (WithLp.fstL 2 ℝ B₁ B₂)
      ((Dx.symm : B₂ →L[ℝ] B₂).comp
        (WithLp.sndL 2 ℝ B₁ B₂ - Dt.comp (WithLp.fstL 2 ℝ B₁ B₂))))
    (fun q ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
      simp only [pairLpCLM_apply, add_apply, ContinuousLinearMap.comp_apply,
        sub_apply, WithLp.fstL_apply, WithLp.sndL_apply,
        ContinuousLinearEquiv.coe_coe]
      change Dx.symm ((Dt q.ofLp.1 + Dx q.ofLp.2) - Dt q.ofLp.1) = q.ofLp.2
      rw [add_sub_cancel_left, Dx.symm_apply_apply])
    (fun r ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl <| by
      simp only [pairLpCLM_apply, add_apply, ContinuousLinearMap.comp_apply,
        sub_apply, WithLp.fstL_apply, WithLp.sndL_apply,
        ContinuousLinearEquiv.coe_coe]
      change Dt r.ofLp.1 + Dx (Dx.symm (r.ofLp.2 - Dt r.ofLp.1)) = r.ofLp.2
      rw [Dx.apply_symm_apply, add_sub_cancel])

/-- Definitional characterization of `graphFDerivEquiv` as a function. -/
theorem graphFDerivEquiv_def {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂) :
    (graphFDerivEquiv Dt Dx : WithLp 2 (B₁ × B₂) → WithLp 2 (B₁ × B₂)) =
      fun q ↦ (WithLp.equiv 2 (B₁ × B₂)).symm (q.ofLp.1, Dt q.ofLp.1 + Dx q.ofLp.2) := by
  ext q : 1
  rfl

/-- Evaluation formula for `graphFDerivEquiv`. -/
@[simp, grind =]
theorem graphFDerivEquiv_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂)
    (q : WithLp 2 (B₁ × B₂)) :
    graphFDerivEquiv Dt Dx q =
      (WithLp.equiv 2 (B₁ × B₂)).symm (q.ofLp.1, Dt q.ofLp.1 + Dx q.ofLp.2) := by rfl

/-- Evaluation formula for `(graphFDerivEquiv Dt Dx).symm`. -/
@[simp, grind =]
theorem graphFDerivEquiv_symm_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂)
    (r : WithLp 2 (B₁ × B₂)) :
    (graphFDerivEquiv Dt Dx).symm r =
      (WithLp.equiv 2 (B₁ × B₂)).symm (r.ofLp.1, Dx.symm (r.ofLp.2 - Dt r.ofLp.1)) := by rfl

/-- Block lower-triangular Fréchet derivative of `graphMap g`: if `HasFDerivAt g Dg p` holds and
$D_x : B_2 \simeq_L B_2$ agrees with `partialFDerivSnd Dg`, then `graphMap g` has invertible
Fréchet derivative `graphFDerivEquiv (partialFDerivFst Dg) Dx` at $p$. -/
theorem hasFDerivAt_graphMap {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {g : WithLp 2 (B₁ × B₂) → B₂}
    {Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂} {Dx : B₂ ≃L[ℝ] B₂} {p : WithLp 2 (B₁ × B₂)}
    (hg : HasFDerivAt g Dg p) (hDx : (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg) :
    HasFDerivAt (graphMap g)
      (graphFDerivEquiv (partialFDerivFst Dg) Dx :
        WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂)) p := by
  have hfst : HasFDerivAt (fun q : WithLp 2 (B₁ × B₂) ↦ inlLpCLM B₁ B₂ q.ofLp.1)
      ((inlLpCLM B₁ B₂).comp (WithLp.fstL 2 ℝ B₁ B₂)) p :=
    ((inlLpCLM B₁ B₂).comp (WithLp.fstL 2 ℝ B₁ B₂)).hasFDerivAt
  have hsnd : HasFDerivAt (fun q : WithLp 2 (B₁ × B₂) ↦ inrLpCLM B₁ B₂ (g q))
      ((inrLpCLM B₁ B₂).comp Dg) p :=
    (inrLpCLM B₁ B₂).hasFDerivAt.comp p hg
  have hfun : graphMap g = fun q ↦ inlLpCLM B₁ B₂ q.ofLp.1 + inrLpCLM B₁ B₂ (g q) := by
    ext q : 1
    exact withLp2_eq_inl_add_inr q.ofLp.1 (g q)
  rw [hfun]
  refine (hfst.add hsnd).congr_fderiv ?_
  ext q : 1
  simp only [add_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply,
    ContinuousLinearEquiv.coe_coe, graphFDerivEquiv_apply]
  rw [apply_eq_partialFDerivFst_add_partialFDerivSnd Dg q, ← hDx,
    withLp2_eq_inl_add_inr q.ofLp.1 (partialFDerivFst Dg q.ofLp.1 + Dx q.ofLp.2)]
  rfl

end GraphMapAndBlockDerivative

/-! ### Coupled and decoupled non-$C^1$ Property $\mathsf{A}$ criteria for `graphMap` -/

section GraphMapPropertyACriteria

/-- Counterexample showing that $g : \mathbb{R} \times_2 \mathbb{R} \to \mathbb{R}$,
$g(t, x) = x$, has invertible partial derivative $D_x g = \mathrm{id}$ everywhere yet fails
`HasStrongPropAAt univ g 0` directly (because at target $y = 0$, `newtonStep g A 0` fixes every
point $(t, 0)$ in $C \cap (\mathbb{R} \times \{0\})$). -/
theorem not_hasStrongPropAAt_snd_proj :
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ p.ofLp.2
    (∀ p : WithLp 2 (ℝ × ℝ), HasFDerivAt g (WithLp.sndL 2 ℝ ℝ ℝ) p ∧
      partialFDerivSnd (WithLp.sndL 2 ℝ ℝ ℝ) = (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ)) ∧
    ¬ HasStrongPropAAt univ g 0 := by
  intro g
  refine ⟨fun p ↦ ⟨(WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt, by ext; rfl⟩, ?_⟩
  intro hA
  rcases hasStrongPropAAt_iff.mp hA with ⟨s, C, A, hW⟩
  have hB := isPropAWitnessBase_iff.mp (hasStrongPropAWitness_iff.mp hW).1
  obtain ⟨r, hr, hballC⟩ := mem_interior_iff_mem_nhds.mp hB.2.2.2.2.2.1 |>
    fun h ↦ Metric.mem_nhds_iff.mp h
  have hg0 : g 0 = 0 := rfl
  have h0_mem : (0 : ℝ) ∈ ball (g 0) s := by rw [hg0]; exact mem_ball_self hB.1
  rcases (hasStrongPropAWitness_iff.mp hW).2 0 h0_mem with ⟨_, K, hKlt, hLip⟩
  let p₁ : WithLp 2 (ℝ × ℝ) := (WithLp.equiv 2 (ℝ × ℝ)).symm (r / 2, 0)
  have hp₁_norm : ‖p₁‖ = r / 2 := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 p₁
    change ‖p₁‖ ^ 2 = ‖r / 2‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 at hsq
    rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)] at hsq
    nlinarith [norm_nonneg p₁, half_pos hr]
  have hp₁C : p₁ ∈ C := hballC (by rw [mem_ball_zero_iff, hp₁_norm]; exact half_lt_self hr)
  have h0C : (0 : WithLp 2 (ℝ × ℝ)) ∈ C := hballC (mem_ball_self hr)
  have hfix₁ : newtonStep g A 0 p₁ = p₁ := by
    rw [newtonStep_apply]
    change p₁ - A (0 - 0) = p₁
    rw [sub_self, hB.2.2.2.2.2.2.2.2, sub_zero]
  have hfix₀ : newtonStep g A 0 0 = 0 := by
    rw [newtonStep_apply]
    change 0 - A (0 - 0) = 0
    rw [sub_self, hB.2.2.2.2.2.2.2.2, sub_zero]
  have hdist := hLip.dist_le_mul p₁ hp₁C 0 h0C
  rw [hfix₁, hfix₀, dist_zero_right, hp₁_norm] at hdist
  have hK1 : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hKlt
  nlinarith [half_pos hr]

/-- Parameterized slice-contraction criterion for `graphMap g`: if on an open set
$W \subseteq \mathrm{WithLp}\,2\,(B_1 \times B_2)$ every point $p_0 \in W$ admits an open
neighborhood $V_0 \subseteq W$, an injective operator $A : B_2 \to_L B_2$, and constants
$K_1, K_2 \ge 0$ with $K_1^2 + K_2^2 < 1$ such that on $V_0$ the map $x \mapsto x - A(g(t, x))$ is
$K_2$-Lipschitz in $x$ and $t \mapsto A(g(t, x))$ is $K_1$-Lipschitz in $t$, then `graphMap g`
satisfies `HasStrongLinAOnAllScales W W (graphMap g)`. -/
theorem hasStrongLinAOnAllScales_graphMap_of_slice_lipschitz {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {W : Set (WithLp 2 (B₁ × B₂))} {g : WithLp 2 (B₁ × B₂) → B₂}
    (hslice : ∀ p₀ ∈ W, ∃ V₀ : Set (WithLp 2 (B₁ × B₂)), IsOpen V₀ ∧ p₀ ∈ V₀ ∧ V₀ ⊆ W ∧
      ∃ A : B₂ →L[ℝ] B₂, Injective A ∧ ∃ K₁ K₂ : ℝ≥0, (K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2 < 1 ∧
        (∀ p ∈ V₀, ∀ q ∈ V₀, p.ofLp.1 = q.ofLp.1 →
          ‖(p.ofLp.2 - q.ofLp.2) - A (g p - g q)‖ ≤ (K₂ : ℝ) * ‖p.ofLp.2 - q.ofLp.2‖) ∧
        (∀ p ∈ V₀, ∀ q ∈ V₀, p.ofLp.2 = q.ofLp.2 →
          ‖A (g p - g q)‖ ≤ (K₁ : ℝ) * ‖p.ofLp.1 - q.ofLp.1‖)) :
    HasStrongLinAOnAllScales W W (graphMap g) := by
  refine hasStrongLinAOnAllScales_iff.mpr ⟨Subset.rfl, fun p₀ hp₀W V hV hp₀V hVW ↦ ?_⟩
  obtain ⟨V₀, hV₀, hp₀V₀, hV₀W, A, hA_inj, K₁, K₂, hKsq, hLip_x, hLip_t⟩ := hslice p₀ hp₀W
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.isOpen_iff.mp (hV.inter hV₀) p₀ ⟨hp₀V, hp₀V₀⟩
  let r : ℝ := δ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  let C : Set (WithLp 2 (B₁ × B₂)) := closedBall p₀ r
  have hCV : C ⊆ V := fun z hz ↦
    (hball_sub ((mem_closedBall.mp hz).trans_lt (by dsimp [r]; linarith))).1
  have hCU : C ⊆ W := hCV.trans hVW
  let A_graph : WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂) :=
    pairLpCLM (WithLp.fstL 2 ℝ B₁ B₂) (A.comp (WithLp.sndL 2 ℝ B₁ B₂))
  have hAg_inj : Injective A_graph := fun z₁ z₂ h ↦ by
    have h1 := congrArg (fun q : WithLp 2 (B₁ × B₂) ↦ q.ofLp.1) h
    have h2 := congrArg (fun q : WithLp 2 (B₁ × B₂) ↦ q.ofLp.2) h
    exact WithLp.ofLp_injective 2 (Prod.ext h1 (hA_inj h2))
  let K : ℝ≥0 := Real.toNNReal √((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2)
  have hK_coe : (K : ℝ) = √((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) :=
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)
  have hK_lt_one : K < 1 := by
    rw [← NNReal.coe_lt_one, hK_coe]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hKsq)
  have hstep_eq (y p : WithLp 2 (B₁ × B₂)) :
      newtonStep (graphMap g) A_graph y p =
        (WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, p.ofLp.2 - A (g p - y.ofLp.2)) := by
    rw [newtonStep_apply]
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change p.ofLp.1 - (p.ofLp.1 - y.ofLp.1) = y.ofLp.1
      abel
    · rfl
  have hLip_C : ∀ y : WithLp 2 (B₁ × B₂), LipschitzOnWith K (newtonStep (graphMap g) A_graph y) C :=
    fun y ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun p hpC q hqC ↦ by
      rw [dist_eq_norm, dist_eq_norm, hK_coe, hstep_eq y p, hstep_eq y q]
      let m : WithLp 2 (B₁ × B₂) := (WithLp.equiv 2 (B₁ × B₂)).symm (q.ofLp.1, p.ofLp.2)
      have hmV₀ : m ∈ V₀ := by
        refine (hball_sub (mem_ball.mpr ?_)).2
        rw [dist_eq_norm]
        have hp_r : ‖p - p₀‖ ≤ r := by simpa [C, dist_eq_norm] using hpC
        have hq_r : ‖q - p₀‖ ≤ r := by simpa [C, dist_eq_norm] using hqC
        have hp_sq : ‖p - p₀‖ ^ 2 = ‖p.ofLp.1 - p₀.ofLp.1‖ ^ 2 + ‖p.ofLp.2 - p₀.ofLp.2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 (p - p₀)
        have hq_sq : ‖q - p₀‖ ^ 2 = ‖q.ofLp.1 - p₀.ofLp.1‖ ^ 2 + ‖q.ofLp.2 - p₀.ofLp.2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 (q - p₀)
        have hm_sq : ‖m - p₀‖ ^ 2 = ‖q.ofLp.1 - p₀.ofLp.1‖ ^ 2 + ‖p.ofLp.2 - p₀.ofLp.2‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 (m - p₀)
        have hp_r2 : ‖p - p₀‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (p - p₀)]) hp_r
        have hq_r2 : ‖q - p₀‖ ^ 2 ≤ r ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (q - p₀)]) hq_r
        have hm_le : ‖m - p₀‖ ^ 2 ≤ 2 * r ^ 2 := by
          rw [hm_sq]
          nlinarith [sq_nonneg ‖p.ofLp.1 - p₀.ofLp.1‖, sq_nonneg ‖q.ofLp.2 - p₀.ofLp.2‖]
        have hδ2 : 2 * r ^ 2 < δ ^ 2 := by dsimp [r]; nlinarith
        nlinarith [norm_nonneg (m - p₀)]
      have hpV₀ : p ∈ V₀ :=
        (hball_sub ((mem_closedBall.mp hpC).trans_lt (by dsimp [r]; linarith))).2
      have hqV₀ : q ∈ V₀ :=
        (hball_sub ((mem_closedBall.mp hqC).trans_lt (by dsimp [r]; linarith))).2
      let d₂ : B₂ := (p.ofLp.2 - A (g p - y.ofLp.2)) - (q.ofLp.2 - A (g q - y.ofLp.2))
      have hnorm_lhs :
          ‖(WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, p.ofLp.2 - A (g p - y.ofLp.2)) -
              (WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, q.ofLp.2 - A (g q - y.ofLp.2))‖ =
            ‖d₂‖ := by
        have hsq := WithLp.prod_norm_sq_eq_of_L2
          ((WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, p.ofLp.2 - A (g p - y.ofLp.2)) -
            (WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, q.ofLp.2 - A (g q - y.ofLp.2)))
        change _ ^ 2 = ‖y.ofLp.1 - y.ofLp.1‖ ^ 2 + ‖d₂‖ ^ 2 at hsq
        rw [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add] at hsq
        nlinarith [norm_nonneg d₂,
          norm_nonneg ((WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, p.ofLp.2 - A (g p - y.ofLp.2)) -
            (WithLp.equiv 2 (B₁ × B₂)).symm (y.ofLp.1, q.ofLp.2 - A (g q - y.ofLp.2)))]
      rw [hnorm_lhs]
      have hd₂_decomp :
          d₂ = ((m.ofLp.2 - q.ofLp.2) - A (g m - g q)) - A (g p - g m) := by
        dsimp [d₂, m]
        rw [map_sub, map_sub, map_sub, map_sub]
        abel
      have hd₂_le : ‖d₂‖ ≤ (K₂ : ℝ) * ‖p.ofLp.2 - q.ofLp.2‖ + (K₁ : ℝ) * ‖p.ofLp.1 - q.ofLp.1‖ := by
        rw [hd₂_decomp]
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact hLip_x m hmV₀ q hqV₀ rfl
        · exact hLip_t p hpV₀ m hmV₀ rfl
      have hpq_sq : ‖p - q‖ ^ 2 = ‖p.ofLp.1 - q.ofLp.1‖ ^ 2 + ‖p.ofLp.2 - q.ofLp.2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 (p - q)
      have hcs : ((K₂ : ℝ) * ‖p.ofLp.2 - q.ofLp.2‖ + (K₁ : ℝ) * ‖p.ofLp.1 - q.ofLp.1‖) ^ 2 ≤
          ((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * ‖p - q‖ ^ 2 := by
        rw [hpq_sq]
        nlinarith [sq_nonneg ((K₁ : ℝ) * ‖p.ofLp.2 - q.ofLp.2‖ - (K₂ : ℝ) * ‖p.ofLp.1 - q.ofLp.1‖)]
      have hrhs_sq :
          (√((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * ‖p - q‖) ^ 2 =
            ((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * ‖p - q‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hrhs_nonneg : 0 ≤ √((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * ‖p - q‖ := by positivity
      have hbd_sqrt :
          (K₂ : ℝ) * ‖p.ofLp.2 - q.ofLp.2‖ + (K₁ : ℝ) * ‖p.ofLp.1 - q.ofLp.1‖ ≤
            √((K₁ : ℝ) ^ 2 + (K₂ : ℝ) ^ 2) * ‖p - q‖ := by
        nlinarith [hcs, hrhs_sq, hrhs_nonneg]
      exact hd₂_le.trans hbd_sqrt
  let M : ℝ := max 1 ‖A_graph‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have h1K_pos : 0 < 1 - (K : ℝ) := sub_pos.mpr (NNReal.coe_lt_one.mpr hK_lt_one)
  let s : ℝ := (1 - (K : ℝ)) * r / (2 * M)
  have hs_pos : 0 < s := div_pos (mul_pos h1K_pos hr) (by positivity)
  refine ⟨s, C, A_graph, hCV, hasStrongLinAWitness_iff.mpr <| hasStrongPropAWitness_iff.mpr
    ⟨isPropAWitnessBase_iff.mpr ⟨hs_pos, hCU, isClosed_closedBall, isBounded_closedBall,
      convex_closedBall p₀ r, ball_subset_interior_closedBall (mem_ball_self hr),
      A_graph.continuous, hAg_inj, map_zero A_graph⟩, fun y hy ↦ ⟨fun p hpC ↦ ?_, K, hK_lt_one,
      hLip_C y⟩⟩⟩
  have hp₀_fix : newtonStep (graphMap g) A_graph (graphMap g p₀) p₀ = p₀ := by
    rw [newtonStep_apply, sub_self, map_zero, sub_zero]
  have hd1 : dist (newtonStep (graphMap g) A_graph (graphMap g p₀) p) p₀ ≤ (K : ℝ) * r := by
    have hL := (hLip_C (graphMap g p₀)).dist_le_mul p hpC p₀ (mem_closedBall_self hr.le)
    rw [hp₀_fix] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hpC) (NNReal.coe_nonneg K))
  have hd2 :
      dist (newtonStep (graphMap g) A_graph y p)
        (newtonStep (graphMap g) A_graph (graphMap g p₀) p) ≤ (1 - (K : ℝ)) * r / 2 := by
    rw [dist_eq_norm]
    have hdiff : newtonStep (graphMap g) A_graph y p -
        newtonStep (graphMap g) A_graph (graphMap g p₀) p = A_graph (y - graphMap g p₀) := by
      rw [newtonStep_apply, newtonStep_apply]
      have heq : (p - A_graph (graphMap g p - y)) -
          (p - A_graph (graphMap g p - graphMap g p₀)) =
            A_graph (graphMap g p - graphMap g p₀) - A_graph (graphMap g p - y) := by abel
      rw [heq, ← map_sub]
      congr 1; abel
    rw [hdiff]
    calc
      ‖A_graph (y - graphMap g p₀)‖
        ≤ ‖A_graph‖ * ‖y - graphMap g p₀‖ := A_graph.le_opNorm _
      _ ≤ M * s := mul_le_mul (le_max_right _ _)
          (mem_ball_iff_norm.mp hy).le (norm_nonneg _) hM_pos.le
      _ = (1 - (K : ℝ)) * r / 2 := by dsimp [s]; field_simp [hM_pos.ne']
  rw [mem_closedBall]
  linarith [dist_triangle (newtonStep (graphMap g) A_graph y p)
    (newtonStep (graphMap g) A_graph (graphMap g p₀) p) p₀, mul_pos h1K_pos hr]

/-- The identity map on any open subset $U_1 \subseteq B_1$ satisfies `HasStrongLinAOnAllScales`. -/
theorem hasStrongLinAOnAllScales_id {B₁ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    {U₁ : Set B₁} (hU₁ : IsOpen U₁) : HasStrongLinAOnAllScales U₁ U₁ (id : B₁ → B₁) := by
  refine hasStrongLinAOnAllScales_iff.mpr ⟨Subset.rfl, fun a haU V hV haV hVU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.inter hU₁) a ⟨haV, haU⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let C : Set B₁ := closedBall a r
  have hCV : C ⊆ V := (closedBall_subset_ball (half_lt_self hε)).trans
    (hball.trans inter_subset_left)
  refine ⟨r, C, ContinuousLinearMap.id ℝ B₁, hCV,
    hasStrongLinAWitness_iff.mpr <| hasStrongPropAWitness_iff.mpr
      ⟨isPropAWitnessBase_iff.mpr ⟨hr, hCV.trans hVU, isClosed_closedBall, isBounded_closedBall,
        convex_closedBall a r, ball_subset_interior_closedBall (mem_ball_self hr),
        (ContinuousLinearMap.id ℝ B₁).continuous, fun _ _ h ↦ h, rfl⟩,
      fun y hy ↦ ⟨fun x _ ↦ ?_, 0, zero_lt_one, ?_⟩⟩⟩
  · rw [newtonStep_apply]
    change x - (x - y) ∈ closedBall a r
    rw [sub_sub_cancel]
    exact ball_subset_closedBall hy
  · refine lipschitzOnWith_iff_dist_le_mul.mpr fun x₁ _ x₂ _ ↦ ?_
    rw [newtonStep_apply, newtonStep_apply]
    change dist (x₁ - (x₁ - y)) (x₂ - (x₂ - y)) ≤ (0 : ℝ≥0) * dist x₁ x₂
    simp

/-- Decoupled specialization for strong Property $\mathsf{A}$ on all scales when $g(t, x) = g_0(x)$
is independent of $t$. -/
theorem hasStrongPropAOnAllScales_graphMap_const_fst {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {U₁ : Set B₁} (hU₁ : IsOpen U₁)
    {U₂ R₂ : Set B₂} {g₀ : B₂ → B₂} (hg₀ : HasStrongPropAOnAllScales U₂ R₂ g₀) :
    HasStrongPropAOnAllScales
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ R₂))
      (graphMap (fun p : WithLp 2 (B₁ × B₂) ↦ g₀ p.ofLp.2)) :=
  (hasStrongLinAOnAllScales_id hU₁).hasStrongPropAOnAllScales.prod_withLp hg₀

/-- Decoupled specialization for weakly-continuous Property $\mathsf{A}$ on all scales when
$g(t, x) = g_0(x)$ is independent of $t$. -/
theorem hasWeaklyContPropAOnAllScales_graphMap_const_fst {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {U₁ : Set B₁} (hU₁ : IsOpen U₁)
    {U₂ R₂ : Set B₂} {g₀ : B₂ → B₂} (hg₀ : HasWeaklyContPropAOnAllScales U₂ R₂ g₀) :
    HasWeaklyContPropAOnAllScales
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ R₂))
      (graphMap (fun p : WithLp 2 (B₁ × B₂) ↦ g₀ p.ofLp.2)) :=
  (hasStrongLinAOnAllScales_id hU₁).hasLinAOnAllScales.hasWeaklyContPropAOnAllScales.prod_withLp
    hg₀

/-- Decoupled specialization for nonexpansive Property $\mathsf{A}$ on all scales when
$g(t, x) = g_0(x)$ is independent of $t$. -/
theorem hasPropAOnAllScales_graphMap_const_fst {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {U₁ : Set B₁} (hU₁ : IsOpen U₁)
    {U₂ R₂ : Set B₂} {g₀ : B₂ → B₂} (hg₀ : HasPropAOnAllScales U₂ R₂ g₀) :
    HasPropAOnAllScales
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ R₂))
      (graphMap (fun p : WithLp 2 (B₁ × B₂) ↦ g₀ p.ofLp.2)) :=
  (hasStrongLinAOnAllScales_id hU₁).hasStrongPropAOnAllScales.hasPropAOnAllScales.prod_withLp hg₀

private lemma hasQNEPropAOnAllScales_id {B₁ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    {U₁ : Set B₁} (hU₁ : IsOpen U₁) : HasQNEPropAOnAllScales U₁ U₁ (id : B₁ → B₁) := by
  refine hasQNEPropAOnAllScales_iff.mpr ⟨Subset.rfl, fun a haU V hV haV hVU ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hV.inter hU₁) a ⟨haV, haU⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  let C : Set B₁ := closedBall a r
  have hCV : C ⊆ V := (closedBall_subset_ball (half_lt_self hε)).trans
    (hball.trans inter_subset_left)
  refine ⟨r, C, id, hCV, hasQNEPropAWitness_iff.mpr
    ⟨isPropAWitnessBase_iff.mpr ⟨hr, hCV.trans hVU, isClosed_closedBall, isBounded_closedBall,
      convex_closedBall a r, ball_subset_interior_closedBall (mem_ball_self hr),
      continuous_id, fun _ _ h ↦ h, rfl⟩, fun y hy ↦ ?_⟩⟩
  have hstep (x : B₁) : newtonStep (id : B₁ → B₁) id y x = y := by
    rw [newtonStep_apply]; change x - (x - y) = y; abel
  have hyC : y ∈ C := ball_subset_closedBall hy
  have hy_fix : y ∈ fixedPointsOn C (newtonStep (id : B₁ → B₁) id y) :=
    mem_fixedPointsOn_iff.mpr ⟨hyC, hstep y⟩
  refine ⟨fun _ _ ↦ by simpa only [hstep] using hyC, ⟨y, hy_fix⟩,
    isQuasiNonexpansiveOn_iff.mpr ⟨⟨y, hy_fix⟩, fun x _ p hp ↦ ?_⟩⟩
  have hpy : p = y := by rw [← (mem_fixedPointsOn_iff.mp hp).2.eq, hstep]
  rw [hstep, hpy, sub_self, norm_zero]
  exact norm_nonneg _

/-- Decoupled specialization for quasi-nonexpansive Property $\mathsf{A}$ on all scales when
$g(t, x) = g_0(x)$ is independent of $t$. -/
theorem hasQNEPropAOnAllScales_graphMap_const_fst {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {U₁ : Set B₁} (hU₁ : IsOpen U₁)
    {U₂ R₂ : Set B₂} {g₀ : B₂ → B₂} (hg₀ : HasQNEPropAOnAllScales U₂ R₂ g₀) :
    HasQNEPropAOnAllScales
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ U₂))
      ((WithLp.equiv 2 (B₁ × B₂)).symm '' (U₁ ×ˢ R₂))
      (graphMap (fun p : WithLp 2 (B₁ × B₂) ↦ g₀ p.ofLp.2)) :=
  (hasQNEPropAOnAllScales_id hU₁).prod_withLp hg₀

end GraphMapPropertyACriteria

/-! ### Generalized implicit function theorem -/

section GeneralizedImplicitFunctionTheorem

/-- Core local-diffeomorphism-to-implicit-function bridge: whenever `IsLocalDiffeomorphOn W
(graphMap g)` holds, every point $(a, b) \in W$ with $g(a, b) = c$ admits open neighborhoods
$U_a \ni a$, $V_b \ni b$, and an implicit function $h : B_1 \to B_2$ characterizing the level set
$g(t, x) = c$ on $U_a \times V_b$ with Fréchet derivative $-(D_x g)^{-1} \circ D_t g$ whenever
$g$ is differentiable with invertible $D_x g$ at $(t, h(t))$. -/
theorem exists_implicitFunction_of_isLocalDiffeomorphOn_graphMap {B₁ B₂ : Type*}
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {W : Set (WithLp 2 (B₁ × B₂))} {g : WithLp 2 (B₁ × B₂) → B₂}
    (hliff : IsLocalDiffeomorphOn W (graphMap g))
    {a : B₁} {b c : B₂} (hab : (WithLp.equiv 2 (B₁ × B₂)).symm (a, b) ∈ W)
    (hgc : g ((WithLp.equiv 2 (B₁ × B₂)).symm (a, b)) = c) :
    ∃ (Ua : Set B₁) (Vb : Set B₂) (h : B₁ → B₂),
      IsOpen Ua ∧ a ∈ Ua ∧ IsOpen Vb ∧ b ∈ Vb ∧
      (WithLp.equiv 2 (B₁ × B₂)).symm '' (Ua ×ˢ Vb) ⊆ W ∧
      h a = b ∧ (∀ t ∈ Ua, h t ∈ Vb) ∧
      (∀ t ∈ Ua, ∀ x ∈ Vb, g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, x)) = c ↔ x = h t) ∧
      (∀ t ∈ Ua, ∀ (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂),
        HasFDerivAt g Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (t, h t)) →
        (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg →
        HasFDerivAt h (-(Dx.symm : B₂ →L[ℝ] B₂).comp (partialFDerivFst Dg)) t) := by
  let p₀ : WithLp 2 (B₁ × B₂) := (WithLp.equiv 2 (B₁ × B₂)).symm (a, b)
  obtain ⟨e, hp₀_src, he_sub, hfe, _, _⟩ := (isLocalDiffeomorphOn_iff.mp hliff).2 p₀ hab
  let eProd : (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ B₁ B₂).symm.toContinuousLinearMap
  have hprod_open : IsOpen (eProd ⁻¹' e.source) := e.open_source.preimage eProd.continuous
  obtain ⟨U₁, Vb, hU₁_open, hVb_open, haU₁, hbVb, hrect_src⟩ :=
    isOpen_prod_iff.mp hprod_open a b hp₀_src
  let σ : B₁ → WithLp 2 (B₁ × B₂) := fun t ↦ inlLpCLM B₁ B₂ t + inrLpCLM B₁ B₂ c
  have hσ_eq (t : B₁) : σ t = (WithLp.equiv 2 (B₁ × B₂)).symm (t, c) :=
    (withLp2_eq_inl_add_inr t c).symm
  have hσ_cont : Continuous σ := (inlLpCLM B₁ B₂).continuous.add continuous_const
  let h : B₁ → B₂ := fun t ↦ WithLp.sndL 2 ℝ B₁ B₂ (e.symm (σ t))
  have hσa_eq : σ a = e p₀ := by
    rw [hσ_eq a, ← hfe hp₀_src, graphMap_apply, hgc]; rfl
  have hσa_tgt : σ a ∈ e.target := hσa_eq ▸ e.map_source hp₀_src
  have hsymm_σa : e.symm (σ a) = p₀ := by rw [hσa_eq, e.left_inv hp₀_src]
  have hha : h a = b := by dsimp [h]; rw [hsymm_σa]; rfl
  let Tset : Set (WithLp 2 (B₁ × B₂)) :=
    e.target ∩ e.symm ⁻¹' ((WithLp.sndL 2 ℝ B₁ B₂) ⁻¹' Vb)
  have hTset_open : IsOpen Tset :=
    e.isOpen_inter_preimage_symm (hVb_open.preimage (WithLp.sndL 2 ℝ B₁ B₂).continuous)
  let Ua : Set B₁ := U₁ ∩ σ ⁻¹' Tset
  have hUa_open : IsOpen Ua := hU₁_open.inter (hTset_open.preimage hσ_cont)
  have haUa : a ∈ Ua := ⟨haU₁, hσa_tgt, by change h a ∈ Vb; rw [hha]; exact hbVb⟩
  have hsymm_fst {q : WithLp 2 (B₁ × B₂)} (hq : q ∈ e.target) :
      (e.symm q).ofLp.1 = q.ofLp.1 := by
    have hp_src : e.symm q ∈ e.source := e.map_target hq
    have heq : graphMap g (e.symm q) = q := (hfe hp_src).trans (e.right_inv hq)
    exact congrArg (fun z ↦ z.ofLp.1) heq
  have hrect_W : (WithLp.equiv 2 (B₁ × B₂)).symm '' (Ua ×ˢ Vb) ⊆ W := by
    rintro _ ⟨⟨t, x⟩, ⟨⟨htU₁, _⟩, hxVb⟩, rfl⟩
    exact he_sub (hrect_src ⟨htU₁, hxVb⟩)
  have hh_in_Vb : ∀ t ∈ Ua, h t ∈ Vb := fun t ⟨_, _, htVb⟩ ↦ htVb
  have hlevel : ∀ t ∈ Ua, ∀ x ∈ Vb,
      g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, x)) = c ↔ x = h t := by
    intro t ⟨htU₁, hσt_tgt, _⟩ x hxVb
    let p : WithLp 2 (B₁ × B₂) := (WithLp.equiv 2 (B₁ × B₂)).symm (t, x)
    have hp_src : p ∈ e.source := hrect_src ⟨htU₁, hxVb⟩
    constructor
    · intro hgp
      have hep : e p = σ t := by
        rw [← hfe hp_src, graphMap_apply, hσ_eq t, hgp]; rfl
      have hp_eq : p = e.symm (σ t) := by rw [← hep, e.left_inv hp_src]
      exact congrArg (fun z : WithLp 2 (B₁ × B₂) ↦ z.ofLp.2) hp_eq
    · intro hx_eq
      have hp_eq : p = e.symm (σ t) := by
        refine WithLp.ofLp_injective 2 (Prod.ext ?_ hx_eq)
        have hfst := hsymm_fst hσt_tgt
        change t = (e.symm (σ t)).ofLp.1
        rw [hfst, hσ_eq t]
        rfl
      have hgm : graphMap g p = σ t := by
        rw [hp_eq, hfe (e.map_target hσt_tgt), e.right_inv hσt_tgt]
      have hsnd := congrArg (fun z : WithLp 2 (B₁ × B₂) ↦ z.ofLp.2) hgm
      rwa [graphMap_snd, hσ_eq t] at hsnd
  refine ⟨Ua, Vb, h, hUa_open, haUa, hVb_open, hbVb, hrect_W, hha, hh_in_Vb, hlevel, ?_⟩
  intro t htUa Dg Dx hg_t hDx_t
  let p_t : WithLp 2 (B₁ × B₂) := (WithLp.equiv 2 (B₁ × B₂)).symm (t, h t)
  have hp_t_src : p_t ∈ e.source := hrect_src ⟨htUa.1, hh_in_Vb t htUa⟩
  have hgp_t : g p_t = c := (hlevel t htUa (h t) (hh_in_Vb t htUa)).mpr rfl
  have hgm_t : graphMap g p_t = σ t := by rw [graphMap_apply, hσ_eq t, hgp_t]; rfl
  have hF_deriv : HasFDerivAt (graphMap g)
      (graphFDerivEquiv (partialFDerivFst Dg) Dx :
        WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂)) p_t :=
    hasFDerivAt_graphMap hg_t hDx_t
  have hinv_deriv : HasFDerivAt e.symm
      ((graphFDerivEquiv (partialFDerivFst Dg) Dx).symm :
        WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂)) (σ t) := by
    rw [← hgm_t]
    exact (hasFDerivAt_localInverse_of_eqOn e hfe hp_t_src hF_deriv).2
  have hσ_deriv : HasFDerivAt σ (inlLpCLM B₁ B₂) t :=
    (inlLpCLM B₁ B₂).hasFDerivAt.add_const (inrLpCLM B₁ B₂ c)
  have hh_comp : HasFDerivAt h
      ((WithLp.sndL 2 ℝ B₁ B₂).comp
        (((graphFDerivEquiv (partialFDerivFst Dg) Dx).symm :
          WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂)).comp (inlLpCLM B₁ B₂))) t :=
    (WithLp.sndL 2 ℝ B₁ B₂).hasFDerivAt.comp t (hinv_deriv.comp t hσ_deriv)
  refine hh_comp.congr_fderiv ?_
  ext u
  simp only [ContinuousLinearMap.comp_apply, inlLpCLM_apply, ContinuousLinearEquiv.coe_coe,
    graphFDerivEquiv_symm_apply, WithLp.sndL_apply, neg_apply]
  change Dx.symm (0 - partialFDerivFst Dg u) = -(Dx.symm (partialFDerivFst Dg u))
  rw [zero_sub, map_neg]

/-- Unified four-case generalized implicit function theorem on an open set
$W \subseteq \mathrm{WithLp}\,2\,(B_1 \times B_2)$: if $g : W \to B_2$ is everywhere Fréchet
differentiable on $W$ with invertible partial derivative $D_x g \in B_2 \simeq_L B_2$ and
`graphMap g` satisfies any of the four hypotheses of `isLocalDiffeomorphOn_generalizedIMT` on $W$,
then around every $(a, b) \in W$ with $g(a, b) = c$ the level set $g(t, x) = c$ is locally the
graph of a unique Fréchet differentiable function $h : U_a \to V_b$ with derivative
$-(D_x g)^{-1} \circ D_t g$. -/
theorem generalized_implicit_function_theorem {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {W : Set (WithLp 2 (B₁ × B₂))} (hW : IsOpen W) {g : WithLp 2 (B₁ × B₂) → B₂}
    (hderiv : ∀ p ∈ W, ∃ Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂, ∃ Dx : B₂ ≃L[ℝ] B₂,
      HasFDerivAt g Dg p ∧ (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg)
    (hcases :
      (CompleteSpace (WithLp 2 (B₁ × B₂)) ∧ HasStrongPropAOnAllScales W W (graphMap g)) ∨
        (IsLocallyWeaklyCompact (WithLp 2 (B₁ × B₂)) ∧ IsWeakWeakContinuousOn W (graphMap g) ∧
          HasWeaklyContPropAOnAllScales W W (graphMap g)) ∨
        (IsLocallyWeaklyCompact (WithLp 2 (B₁ × B₂)) ∧
          HasFixedPointProperty (WithLp 2 (B₁ × B₂)) ∧ HasPropAOnAllScales W W (graphMap g)) ∨
        (StrictConvexSpace ℝ (WithLp 2 (B₁ × B₂)) ∧ HasQNEPropAOnAllScales W W (graphMap g)))
    {a : B₁} {b c : B₂} (hab : (WithLp.equiv 2 (B₁ × B₂)).symm (a, b) ∈ W)
    (hgc : g ((WithLp.equiv 2 (B₁ × B₂)).symm (a, b)) = c) :
    ∃ (Ua : Set B₁) (Vb : Set B₂) (h : B₁ → B₂),
      IsOpen Ua ∧ a ∈ Ua ∧ IsOpen Vb ∧ b ∈ Vb ∧
      (WithLp.equiv 2 (B₁ × B₂)).symm '' (Ua ×ˢ Vb) ⊆ W ∧
      h a = b ∧ (∀ t ∈ Ua, h t ∈ Vb) ∧
      (∀ t ∈ Ua, ∀ x ∈ Vb, g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, x)) = c ↔ x = h t) ∧
      (∀ t ∈ Ua, DifferentiableAt ℝ h t) ∧
      (∀ t ∈ Ua, ∀ (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂),
        HasFDerivAt g Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (t, h t)) →
        (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg →
        HasFDerivAt h (-(Dx.symm : B₂ →L[ℝ] B₂).comp (partialFDerivFst Dg)) t) := by
  have hF_deriv : ∀ p ∈ W, ∃ F' : WithLp 2 (B₁ × B₂) ≃L[ℝ] WithLp 2 (B₁ × B₂),
      HasFDerivAt (graphMap g) (F' : WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂)) p := by
    intro p hpW
    obtain ⟨Dg, Dx, hg, hDx⟩ := hderiv p hpW
    exact ⟨graphFDerivEquiv (partialFDerivFst Dg) Dx, hasFDerivAt_graphMap hg hDx⟩
  obtain ⟨Ua, Vb, h, hUa, haUa, hVb, hbVb, hrect, hha, hhVb, hlevel, hh_deriv⟩ :=
    exists_implicitFunction_of_isLocalDiffeomorphOn_graphMap
      (isLocalDiffeomorphOn_generalizedIMT hW hF_deriv hcases) hab hgc
  refine ⟨Ua, Vb, h, hUa, haUa, hVb, hbVb, hrect, hha, hhVb, hlevel, fun t ht ↦ ?_, hh_deriv⟩
  obtain ⟨Dg, Dx, hg, hDx⟩ := hderiv _ (hrect ⟨(t, h t), ⟨ht, hhVb t ht⟩, rfl⟩)
  exact (hh_deriv t ht Dg Dx hg hDx).differentiableAt

end GeneralizedImplicitFunctionTheorem

/-! ### Abstract differential equation systems with discontinuous right-hand sides -/

section AbstractPDESystem

/-- Right-hand side operator $-(D_x g)^{-1} \circ D_t g : B_1 \to_L B_2$ of the abstract multi-time
differential equation system governing level sets $g(t, u(t)) = c$. -/
def implicitPDEField {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂) :
    B₁ →L[ℝ] B₂ :=
  -(Dx.symm : B₂ →L[ℝ] B₂).comp Dt

/-- Definitional equality for `implicitPDEField`. -/
theorem implicitPDEField_def {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂) :
    implicitPDEField Dt Dx = -(Dx.symm : B₂ →L[ℝ] B₂).comp Dt := by rfl

/-- Evaluation formula for `implicitPDEField`. -/
@[simp, grind =]
theorem implicitPDEField_apply {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (Dt : B₁ →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂) (u : B₁) :
    implicitPDEField Dt Dx u = -Dx.symm (Dt u) := by rfl

/-- Witness-independence of `implicitPDEField`: any two derivative witnesses $(D g_1, D_{x, 1})$ and
$(D g_2, D_{x, 2})$ of $g$ at the same point $p$ induce the same operator `implicitPDEField`. -/
theorem implicitPDEField_unique_of_hasFDerivAt {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {g : WithLp 2 (B₁ × B₂) → B₂}
    {p : WithLp 2 (B₁ × B₂)} {Dg₁ Dg₂ : WithLp 2 (B₁ × B₂) →L[ℝ] B₂} {Dx₁ Dx₂ : B₂ ≃L[ℝ] B₂}
    (hg₁ : HasFDerivAt g Dg₁ p) (hg₂ : HasFDerivAt g Dg₂ p)
    (hDx₁ : (Dx₁ : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg₁)
    (hDx₂ : (Dx₂ : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg₂) :
    implicitPDEField (partialFDerivFst Dg₁) Dx₁ =
      implicitPDEField (partialFDerivFst Dg₂) Dx₂ := by
  have hDg : Dg₁ = Dg₂ := hg₁.unique hg₂
  subst hDg
  have hDx_eq : Dx₁ = Dx₂ := DFunLike.ext Dx₁ Dx₂ fun v ↦
    congrArg (fun L : B₂ →L[ℝ] B₂ ↦ L v) (hDx₁.trans hDx₂.symm)
  rw [hDx_eq]

/-- A map $u : B_1 \to B_2$ is a solution on $V_0 \subseteq B_1$ of the abstract initial-value PDE
system associated with $(W, g, b)$ if $u(0) = b$, $(t, u(t)) \in W$ for all $t \in V_0$, and at
every $t \in V_0$, $u$ has Fréchet derivative `implicitPDEField (partialFDerivFst Dg) Dx`. -/
def IsImplicitPDESolutionOn {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (W : Set (WithLp 2 (B₁ × B₂)))
    (g : WithLp 2 (B₁ × B₂) → B₂) (b : B₂) (V₀ : Set B₁) (u : B₁ → B₂) : Prop :=
  u 0 = b ∧ (∀ t ∈ V₀, (WithLp.equiv 2 (B₁ × B₂)).symm (t, u t) ∈ W) ∧
    ∀ t ∈ V₀, ∀ (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂),
      HasFDerivAt g Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (t, u t)) →
      (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg →
      HasFDerivAt u (implicitPDEField (partialFDerivFst Dg) Dx) t

/-- Definitional equality for `IsImplicitPDESolutionOn`. -/
theorem isImplicitPDESolutionOn_def {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (W : Set (WithLp 2 (B₁ × B₂)))
    (g : WithLp 2 (B₁ × B₂) → B₂) (b : B₂) (V₀ : Set B₁) (u : B₁ → B₂) :
    IsImplicitPDESolutionOn W g b V₀ u =
      (u 0 = b ∧ (∀ t ∈ V₀, (WithLp.equiv 2 (B₁ × B₂)).symm (t, u t) ∈ W) ∧
        ∀ t ∈ V₀, ∀ (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂),
          HasFDerivAt g Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (t, u t)) →
          (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg →
          HasFDerivAt u (implicitPDEField (partialFDerivFst Dg) Dx) t) := by rfl

/-- Unfolding equivalence for `IsImplicitPDESolutionOn`. -/
@[simp, grind =]
theorem isImplicitPDESolutionOn_iff {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {W : Set (WithLp 2 (B₁ × B₂))}
    {g : WithLp 2 (B₁ × B₂) → B₂} {b : B₂} {V₀ : Set B₁} {u : B₁ → B₂} :
    IsImplicitPDESolutionOn W g b V₀ u ↔
      u 0 = b ∧ (∀ t ∈ V₀, (WithLp.equiv 2 (B₁ × B₂)).symm (t, u t) ∈ W) ∧
        ∀ t ∈ V₀, ∀ (Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂) (Dx : B₂ ≃L[ℝ] B₂),
          HasFDerivAt g Dg ((WithLp.equiv 2 (B₁ × B₂)).symm (t, u t)) →
          (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg →
          HasFDerivAt u (implicitPDEField (partialFDerivFst Dg) Dx) t := by exact Iff.rfl

/-- Sign counterexample on $B_1 = B_2 = \mathbb{R}$ with $g(t, x) = x - t$ and $b = 0$: solving the
un-negated equation $u'(t) = +(D_x g)^{-1} \circ D_t g$ with $u(0) = 0$ yields $u(t) = -t$, for
which $g(t, u(t)) = -2t \neq g(0, 0)$ for every $t \neq 0$, whereas $v(t) = t$ solves
`IsImplicitPDESolutionOn univ g 0 univ v` with $g(t, v(t)) = 0$ everywhere. -/
theorem exists_counterexample_abstractPDE_missing_minus_sign :
    let g : WithLp 2 (ℝ × ℝ) → ℝ := fun p ↦ p.ofLp.2 - p.ofLp.1
    let Dg : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ - WithLp.fstL 2 ℝ ℝ ℝ
    let Dx : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.refl ℝ ℝ
    (∀ p : WithLp 2 (ℝ × ℝ), HasFDerivAt g Dg p ∧ (Dx : ℝ →L[ℝ] ℝ) = partialFDerivSnd Dg) ∧
    (let u_bad : ℝ → ℝ := fun t ↦ -t;
      u_bad 0 = 0 ∧
      (∀ t : ℝ, HasFDerivAt u_bad ((Dx.symm : ℝ →L[ℝ] ℝ).comp (partialFDerivFst Dg)) t) ∧
      ∀ t : ℝ, t ≠ 0 →
        g ((WithLp.equiv 2 (ℝ × ℝ)).symm (t, u_bad t)) ≠
          g ((WithLp.equiv 2 (ℝ × ℝ)).symm (0, 0))) ∧
    IsImplicitPDESolutionOn univ g 0 univ (fun t : ℝ ↦ t) := by
  intro g Dg Dx
  have hDg (p : WithLp 2 (ℝ × ℝ)) : HasFDerivAt g Dg p :=
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.sub (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have hDx : (Dx : ℝ →L[ℝ] ℝ) = partialFDerivSnd Dg := by ext; simp [Dg, Dx]
  refine ⟨fun p ↦ ⟨hDg p, hDx⟩, ?_, ?_⟩
  · refine ⟨neg_zero, fun t ↦ ?_, fun t ht ↦ ?_⟩
    · refine (hasFDerivAt_id t).neg.congr_fderiv ?_
      ext; simp [Dg, Dx]
    · change -t - t ≠ 0 - 0
      intro h; apply ht; linarith
  · refine ⟨rfl, fun _ _ ↦ trivial, fun t _ Dg' Dx' hg' hDx' ↦ ?_⟩
    rw [← implicitPDEField_unique_of_hasFDerivAt (hDg _) hg' hDx hDx']
    refine (hasFDerivAt_id t).congr_fderiv ?_
    ext; simp [Dg, Dx]

/-- Level-set conservation: on any preconnected open set $V_0 \subseteq B_1$ containing $0$, every
solution `IsImplicitPDESolutionOn W g b V₀ v` satisfies $g(t, v(t)) = g(0, b)$ for all
$t \in V_0$. -/
theorem levelSet_eq_of_isImplicitPDESolutionOn {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {W : Set (WithLp 2 (B₁ × B₂))} {g : WithLp 2 (B₁ × B₂) → B₂}
    (hderiv : ∀ p ∈ W, ∃ Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂, ∃ Dx : B₂ ≃L[ℝ] B₂,
      HasFDerivAt g Dg p ∧ (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg)
    {b : B₂} {V₀ : Set B₁} (hV₀ : IsOpen V₀) (hV₀_conn : IsPreconnected V₀) (h0V₀ : (0 : B₁) ∈ V₀)
    {v : B₁ → B₂} (hv : IsImplicitPDESolutionOn W g b V₀ v) :
    ∀ t ∈ V₀, g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, v t)) =
      g ((WithLp.equiv 2 (B₁ × B₂)).symm (0, b)) := by
  let ψ : B₁ → B₂ := fun t ↦ g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, v t))
  have hψ_zero : ∀ t ∈ V₀, HasFDerivAt ψ (0 : B₁ →L[ℝ] B₂) t := by
    intro t ht
    let p_t : WithLp 2 (B₁ × B₂) := (WithLp.equiv 2 (B₁ × B₂)).symm (t, v t)
    obtain ⟨Dg, Dx, hg_t, hDx_t⟩ := hderiv p_t (hv.2.1 t ht)
    have hv_t : HasFDerivAt v (implicitPDEField (partialFDerivFst Dg) Dx) t :=
      hv.2.2 t ht Dg Dx hg_t hDx_t
    have hinner : HasFDerivAt (fun s : B₁ ↦ inlLpCLM B₁ B₂ s + inrLpCLM B₁ B₂ (v s))
        (inlLpCLM B₁ B₂ + (inrLpCLM B₁ B₂).comp (implicitPDEField (partialFDerivFst Dg) Dx)) t :=
      (inlLpCLM B₁ B₂).hasFDerivAt.add ((inrLpCLM B₁ B₂).hasFDerivAt.comp t hv_t)
    have hp_t_eq : inlLpCLM B₁ B₂ t + inrLpCLM B₁ B₂ (v t) = p_t :=
      (withLp2_eq_inl_add_inr t (v t)).symm
    have hcomp : HasFDerivAt (fun s : B₁ ↦ g (inlLpCLM B₁ B₂ s + inrLpCLM B₁ B₂ (v s)))
        (Dg.comp (inlLpCLM B₁ B₂ +
          (inrLpCLM B₁ B₂).comp (implicitPDEField (partialFDerivFst Dg) Dx))) t :=
      (hp_t_eq.symm ▸ hg_t).comp t hinner
    have hcomp' : HasFDerivAt ψ
        (Dg.comp (inlLpCLM B₁ B₂ +
          (inrLpCLM B₁ B₂).comp (implicitPDEField (partialFDerivFst Dg) Dx))) t :=
      hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ congrArg g (withLp2_eq_inl_add_inr s (v s)))
    refine hcomp'.congr_fderiv ?_
    ext w
    simp only [ContinuousLinearMap.comp_apply, add_apply, zero_apply, map_add]
    change partialFDerivFst Dg w + partialFDerivSnd Dg (-Dx.symm (partialFDerivFst Dg w)) = 0
    rw [← hDx_t, map_neg, ContinuousLinearEquiv.coe_coe, Dx.apply_symm_apply, add_neg_cancel]
  have hψ_diffOn : DifferentiableOn ℝ ψ V₀ :=
    fun t ht ↦ (hψ_zero t ht).differentiableAt.differentiableWithinAt
  have hψ_fderiv : V₀.EqOn (fderiv ℝ ψ) 0 := fun t ht ↦ (hψ_zero t ht).fderiv
  intro t ht
  have heq := hV₀.is_const_of_fderiv_eq_zero hV₀_conn hψ_diffOn hψ_fderiv ht h0V₀
  dsimp [ψ] at heq
  rwa [hv.1] at heq

/-- Connected-domain uniqueness: if `IsLocalDiffeomorphOn W (graphMap g)` holds, then any two
solutions `u₁, u₂` of `IsImplicitPDESolutionOn W g b V₀` on a preconnected open set $V_0 \ni 0$
agree everywhere on $V_0$. -/
theorem eqOn_of_isImplicitPDESolutionOn {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] {W : Set (WithLp 2 (B₁ × B₂))}
    {g : WithLp 2 (B₁ × B₂) → B₂} (hliff : IsLocalDiffeomorphOn W (graphMap g))
    (hderiv : ∀ p ∈ W, ∃ Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂, ∃ Dx : B₂ ≃L[ℝ] B₂,
      HasFDerivAt g Dg p ∧ (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg)
    {b : B₂} {V₀ : Set B₁} (hV₀ : IsOpen V₀) (hV₀_conn : IsPreconnected V₀) (h0V₀ : (0 : B₁) ∈ V₀)
    {u₁ u₂ : B₁ → B₂} (hu₁ : IsImplicitPDESolutionOn W g b V₀ u₁)
    (hu₂ : IsImplicitPDESolutionOn W g b V₀ u₂) : EqOn u₁ u₂ V₀ := by
  have hlev₁ := levelSet_eq_of_isImplicitPDESolutionOn hderiv hV₀ hV₀_conn h0V₀ hu₁
  have hlev₂ := levelSet_eq_of_isImplicitPDESolutionOn hderiv hV₀ hV₀_conn h0V₀ hu₂
  have hcont₁ : ∀ t ∈ V₀, ContinuousAt u₁ t := fun t ht ↦ by
    obtain ⟨Dg, Dx, hg_t, hDx_t⟩ := hderiv _ (hu₁.2.1 t ht)
    exact (hu₁.2.2 t ht Dg Dx hg_t hDx_t).continuousAt
  have hcont₂ : ∀ t ∈ V₀, ContinuousAt u₂ t := fun t ht ↦ by
    obtain ⟨Dg, Dx, hg_t, hDx_t⟩ := hderiv _ (hu₂.2.1 t ht)
    exact (hu₂.2.2 t ht Dg Dx hg_t hDx_t).continuousAt
  let S : Set B₁ := {t ∈ V₀ | u₁ t = u₂ t}
  have hS_open : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t₀ ⟨ht₀V₀, heq₀⟩
    obtain ⟨Ut₀, Vb₀, hloc, hUt₀, ht₀U, hVb₀, hb₀V, -, -, -, hiff, -⟩ :=
      exists_implicitFunction_of_isLocalDiffeomorphOn_graphMap hliff
        (hu₁.2.1 t₀ ht₀V₀) (hlev₁ t₀ ht₀V₀)
    have hnhds₁ : u₁ ⁻¹' Vb₀ ∈ 𝓝 t₀ :=
      (hcont₁ t₀ ht₀V₀).preimage_mem_nhds (hVb₀.mem_nhds hb₀V)
    have hnhds₂ : u₂ ⁻¹' Vb₀ ∈ 𝓝 t₀ :=
      (hcont₂ t₀ ht₀V₀).preimage_mem_nhds (hVb₀.mem_nhds (heq₀ ▸ hb₀V))
    filter_upwards [hV₀.mem_nhds ht₀V₀, hUt₀.mem_nhds ht₀U, hnhds₁, hnhds₂] with t htV₀ htU h₁V h₂V
    refine ⟨htV₀, ?_⟩
    have h₁_eq : u₁ t = hloc t := (hiff t htU (u₁ t) h₁V).mp (hlev₁ t htV₀)
    have h₂_eq : u₂ t = hloc t := (hiff t htU (u₂ t) h₂V).mp (hlev₂ t htV₀)
    exact h₁_eq.trans h₂_eq.symm
  have hS_ne : (V₀ ∩ S).Nonempty := ⟨0, h0V₀, h0V₀, hu₁.1.trans hu₂.1.symm⟩
  have hS_cl : closure S ∩ V₀ ⊆ S := by
    rintro t ⟨ht_cl, htV₀⟩
    refine ⟨htV₀, ?_⟩
    by_contra hne
    let ε : ℝ := dist (u₁ t) (u₂ t) / 2
    have hε : 0 < ε := half_pos (dist_pos.mpr hne)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousAt_iff.mp (hcont₁ t htV₀) ε hε
    obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousAt_iff.mp (hcont₂ t htV₀) ε hε
    obtain ⟨s, hs_ball, -, hs_eq⟩ := mem_closure_iff.mp ht_cl (ball t (min δ₁ δ₂))
      isOpen_ball (mem_ball_self (lt_min hδ₁ hδ₂))
    have hd₁ : dist (u₁ s) (u₁ t) < ε :=
      hb₁ ((mem_ball.mp hs_ball).trans_le (min_le_left _ _))
    have hd₂ : dist (u₂ s) (u₂ t) < ε :=
      hb₂ ((mem_ball.mp hs_ball).trans_le (min_le_right _ _))
    have htri : dist (u₁ t) (u₂ t) ≤ dist (u₁ s) (u₁ t) + dist (u₂ s) (u₂ t) := by
      calc
        dist (u₁ t) (u₂ t) ≤ dist (u₁ t) (u₂ s) + dist (u₂ s) (u₂ t) := dist_triangle _ _ _
        _ = dist (u₁ s) (u₁ t) + dist (u₂ s) (u₂ t) := by rw [dist_comm (u₁ t) (u₂ s), hs_eq]
    dsimp [ε] at hd₁ hd₂
    linarith
  have hsub : V₀ ⊆ S := hV₀_conn.subset_of_closure_inter_subset hS_open hS_ne hS_cl
  exact fun t ht ↦ (hsub ht).2

/-- Local existence, level-set characterization, and connected-domain uniqueness for the abstract
differential equation system $u'(t) = -(D_x g(t, u(t)))^{-1} \circ D_t g(t, u(t))$, $u(0) = b$,
under all four cases of the generalized inverse mapping theorem on `graphMap g`. -/
theorem abstract_pde_local_existence_and_uniqueness {B₁ B₂ : Type*} [NormedAddCommGroup B₁]
    [NormedSpace ℝ B₁] [NormedAddCommGroup B₂] [NormedSpace ℝ B₂]
    {W : Set (WithLp 2 (B₁ × B₂))} (hW : IsOpen W) {g : WithLp 2 (B₁ × B₂) → B₂}
    (hderiv : ∀ p ∈ W, ∃ Dg : WithLp 2 (B₁ × B₂) →L[ℝ] B₂, ∃ Dx : B₂ ≃L[ℝ] B₂,
      HasFDerivAt g Dg p ∧ (Dx : B₂ →L[ℝ] B₂) = partialFDerivSnd Dg)
    (hcases :
      (CompleteSpace (WithLp 2 (B₁ × B₂)) ∧ HasStrongPropAOnAllScales W W (graphMap g)) ∨
        (IsLocallyWeaklyCompact (WithLp 2 (B₁ × B₂)) ∧ IsWeakWeakContinuousOn W (graphMap g) ∧
          HasWeaklyContPropAOnAllScales W W (graphMap g)) ∨
        (IsLocallyWeaklyCompact (WithLp 2 (B₁ × B₂)) ∧
          HasFixedPointProperty (WithLp 2 (B₁ × B₂)) ∧ HasPropAOnAllScales W W (graphMap g)) ∨
        (StrictConvexSpace ℝ (WithLp 2 (B₁ × B₂)) ∧ HasQNEPropAOnAllScales W W (graphMap g)))
    {b : B₂} (h0b : (WithLp.equiv 2 (B₁ × B₂)).symm (0, b) ∈ W) :
    (∃ (U₀ : Set B₁) (u : B₁ → B₂),
      IsOpen U₀ ∧ IsConnected U₀ ∧ (0 : B₁) ∈ U₀ ∧
      IsImplicitPDESolutionOn W g b U₀ u ∧
      ∀ t ∈ U₀, g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, u t)) =
        g ((WithLp.equiv 2 (B₁ × B₂)).symm (0, b))) ∧
    (∀ {V₀ : Set B₁}, IsOpen V₀ → IsPreconnected V₀ → (0 : B₁) ∈ V₀ →
      ∀ {v : B₁ → B₂}, IsImplicitPDESolutionOn W g b V₀ v →
        ∀ t ∈ V₀, g ((WithLp.equiv 2 (B₁ × B₂)).symm (t, v t)) =
          g ((WithLp.equiv 2 (B₁ × B₂)).symm (0, b))) ∧
    (∀ {V₀ : Set B₁}, IsOpen V₀ → IsPreconnected V₀ → (0 : B₁) ∈ V₀ →
      ∀ {u₁ u₂ : B₁ → B₂}, IsImplicitPDESolutionOn W g b V₀ u₁ →
        IsImplicitPDESolutionOn W g b V₀ u₂ → EqOn u₁ u₂ V₀) := by
  have hF_deriv : ∀ p ∈ W, ∃ F' : WithLp 2 (B₁ × B₂) ≃L[ℝ] WithLp 2 (B₁ × B₂),
      HasFDerivAt (graphMap g) (F' : WithLp 2 (B₁ × B₂) →L[ℝ] WithLp 2 (B₁ × B₂)) p := by
    intro p hpW
    obtain ⟨Dg, Dx, hg, hDx⟩ := hderiv p hpW
    exact ⟨graphFDerivEquiv (partialFDerivFst Dg) Dx, hasFDerivAt_graphMap hg hDx⟩
  have hliff : IsLocalDiffeomorphOn W (graphMap g) :=
    isLocalDiffeomorphOn_generalizedIMT hW hF_deriv hcases
  refine ⟨?_,
    fun hV₀ hconn h0 v hv ↦ levelSet_eq_of_isImplicitPDESolutionOn hderiv hV₀ hconn h0 hv,
    fun hV₀ hconn h0 u₁ u₂ hu₁ hu₂ ↦
      eqOn_of_isImplicitPDESolutionOn hliff hderiv hV₀ hconn h0 hu₁ hu₂⟩
  obtain ⟨Ua, Vb, u, hUa, h0Ua, _, _, hrectW, hu0, huVb, hlevel, hu_deriv⟩ :=
    exists_implicitFunction_of_isLocalDiffeomorphOn_graphMap hliff h0b rfl
  obtain ⟨δ, hδ, hballUa⟩ := Metric.isOpen_iff.mp hUa 0 h0Ua
  let U₀ : Set B₁ := ball 0 δ
  have h0U₀ : (0 : B₁) ∈ U₀ := mem_ball_self hδ
  have hU₀_conn : IsConnected U₀ := ⟨⟨0, h0U₀⟩, (convex_ball (0 : B₁) δ).isPreconnected⟩
  refine ⟨U₀, u, isOpen_ball, hU₀_conn, h0U₀, ⟨hu0, fun t ht ↦ ?_, fun t ht Dg Dx hg hDx ↦ ?_⟩,
    fun t ht ↦ (hlevel t (hballUa ht) (u t) (huVb t (hballUa ht))).mpr rfl⟩
  · exact hrectW ⟨(t, u t), ⟨hballUa ht, huVb t (hballUa ht)⟩, rfl⟩
  · exact hu_deriv t (hballUa ht) Dg Dx hg hDx

end AbstractPDESystem

/-! ### Infinite-dimensional Hilbert-space PDE witness with discontinuous right-hand side -/

section DiscontinuousRHSHilbertPDE

private abbrev l2H : Type := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def l2E0 : l2H :=
  lp.single 2 0 (1 : ℝ)

private lemma norm_l2E0 : ‖l2E0‖ = 1 := by
  rw [l2E0, lp.norm_single (by positivity), norm_one]

private noncomputable def l2Coord0 : l2H →L[ℝ] ℝ :=
  InnerProductSpace.toDualMap ℝ l2H l2E0

private lemma l2Coord0_apply (x : l2H) : l2Coord0 x = x 0 := by
  change inner ℝ (lp.single 2 0 (1 : ℝ)) x = x 0
  rw [lp.inner_single_left]; simp

private noncomputable def l2Emb0 : ℝ →L[ℝ] l2H :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 2 0

private lemma l2Emb0_apply (c : ℝ) : l2Emb0 c = c • l2E0 := by
  rw [l2Emb0, l2E0, lp.singleContinuousLinearMap_apply, ← lp.single_smul, smul_eq_mul, mul_one]

private noncomputable def oscDerivVal (t : ℝ) : ℝ :=
  if t = 0 then 0 else (1 / 5 : ℝ) * t * Real.sin (1 / t) - (1 / 10 : ℝ) * Real.cos (1 / t)

private lemma hasDerivAt_oscScalar_val (t : ℝ) : HasDerivAt oscScalar (oscDerivVal t) t := by
  by_cases ht : t = 0
  · subst ht
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos (by norm_num : (0 : ℝ) < 10) hc)]
      with h hh
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hh
    by_cases hh0 : h = 0
    · simp [hh0, oscDerivVal]
    · rw [zero_add, oscScalar_of_ne_zero hh0, oscScalar_zero, sub_zero]
      simp only [oscDerivVal, ↓reduceIte, smul_zero, sub_zero, Real.norm_eq_abs]
      have habs : |(1 / 10 : ℝ) * h ^ 2 * Real.sin (1 / h)| ≤ (1 / 10 : ℝ) * |h| * |h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10), abs_sq]
        calc
          (1 / 10 : ℝ) * h ^ 2 * |Real.sin (1 / h)|
            ≤ (1 / 10 : ℝ) * h ^ 2 * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = (1 / 10 : ℝ) * |h| * |h| := by rw [← sq_abs]; ring
      exact habs.trans (by nlinarith [abs_nonneg h])
  · have hpow : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s ^ 2) ((1 / 5 : ℝ) * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 10 : ℝ) using 1; ring
    have hinv : HasDerivAt (fun s : ℝ ↦ 1 / s) (-(t ^ 2)⁻¹) t := by
      simpa only [one_div] using hasDerivAt_inv ht
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (1 / s))
        (Real.cos (1 / t) * -(t ^ 2)⁻¹) t :=
      (Real.hasDerivAt_sin (1 / t)).comp t hinv
    have hmul : HasDerivAt (fun s : ℝ ↦ (1 / 10 : ℝ) * s ^ 2 * Real.sin (1 / s))
        (oscDerivVal t) t := by
      convert hpow.mul hsin using 1
      dsimp [oscDerivVal]; rw [ite_eq_right ht]; field_simp [ht]; ring
    refine hmul.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    exact oscScalar_of_ne_zero hs

private lemma abs_oscDerivVal_le {t : ℝ} (ht : |t| ≤ 1) : |oscDerivVal t| ≤ 3 / 10 := by
  dsimp [oscDerivVal]
  split_ifs
  · norm_num
  · calc
      |(1 / 5 : ℝ) * t * Real.sin (1 / t) - (1 / 10 : ℝ) * Real.cos (1 / t)|
        ≤ |(1 / 5 : ℝ) * t * Real.sin (1 / t)| +
            |(1 / 10 : ℝ) * Real.cos (1 / t)| := abs_sub _ _
      _ = (1 / 5 : ℝ) * |t| * |Real.sin (1 / t)| +
            (1 / 10 : ℝ) * |Real.cos (1 / t)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 5),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 10)]
      _ ≤ (1 / 5 : ℝ) * 1 * 1 + (1 / 10 : ℝ) * 1 := by
          gcongr <;> [exact Real.abs_sin_le_one _; exact Real.abs_cos_le_one _]
      _ = 3 / 10 := by norm_num

private lemma oscScalar_lipschitz_Icc {t₁ t₂ : ℝ} (ht₁ : |t₁| ≤ 1) (ht₂ : |t₂| ≤ 1) :
    |oscScalar t₁ - oscScalar t₂| ≤ (3 / 10 : ℝ) * |t₁ - t₂| :=
  by simpa only [Real.norm_eq_abs] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hasDerivAt_oscScalar_val t).hasDerivWithinAt)
      (fun t ht ↦ by rw [Real.norm_eq_abs]; exact abs_oscDerivVal_le (abs_le.mpr ht))
      (abs_le.mp ht₂) (abs_le.mp ht₁)

/-- Infinite-dimensional implicit map $g(t, x) = x - \psi(t_0) e_0$ on
`WithLp 2 (ℓ²(ℕ, ℝ) × ℓ²(ℕ, ℝ))`. -/
noncomputable def hilbertImplicitG
    (p : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  p.ofLp.2 - oscScalar (p.ofLp.1 0) • lp.single 2 0 (1 : ℝ)

/-- Definitional equality for `hilbertImplicitG`. -/
theorem hilbertImplicitG_def :
    hilbertImplicitG = fun p : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2) ↦
      p.ofLp.2 - oscScalar (p.ofLp.1 0) • lp.single 2 0 (1 : ℝ) := by rfl

/-- Pointwise evaluation formula for `hilbertImplicitG`. -/
@[simp, grind =]
theorem hilbertImplicitG_apply
    (p : WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) :
    hilbertImplicitG p = p.ofLp.2 - oscScalar (p.ofLp.1 0) • lp.single 2 0 (1 : ℝ) := by rfl

private noncomputable def hilbertImplicitGDeriv (p : WithLp 2 (l2H × l2H)) :
    WithLp 2 (l2H × l2H) →L[ℝ] l2H :=
  WithLp.sndL 2 ℝ l2H l2H -
    oscDerivVal (p.ofLp.1 0) • (l2Emb0.comp (l2Coord0.comp (WithLp.fstL 2 ℝ l2H l2H)))

private lemma hasFDerivAt_hilbertImplicitG (p : WithLp 2 (l2H × l2H)) :
    HasFDerivAt hilbertImplicitG (hilbertImplicitGDeriv p) p ∧
      (ContinuousLinearEquiv.refl ℝ l2H : l2H →L[ℝ] l2H) =
        partialFDerivSnd (hilbertImplicitGDeriv p) := by
  let L₀ : WithLp 2 (l2H × l2H) →L[ℝ] ℝ := l2Coord0.comp (WithLp.fstL 2 ℝ l2H l2H)
  have hL₀ (q : WithLp 2 (l2H × l2H)) : L₀ q = q.ofLp.1 0 := l2Coord0_apply q.ofLp.1
  have hosc : HasFDerivAt (fun q ↦ oscScalar (L₀ q)) (oscDerivVal (p.ofLp.1 0) • L₀) p := by
    have hd := (hasDerivAt_oscScalar_val (L₀ p)).comp_hasFDerivAt p L₀.hasFDerivAt
    rwa [hL₀ p] at hd
  have hemb : HasFDerivAt (fun q ↦ l2Emb0 (oscScalar (L₀ q)))
      (l2Emb0.comp (oscDerivVal (p.ofLp.1 0) • L₀)) p :=
    l2Emb0.hasFDerivAt.comp p hosc
  have hfun : hilbertImplicitG = fun q ↦ WithLp.sndL 2 ℝ l2H l2H q - l2Emb0 (oscScalar (L₀ q)) := by
    ext q i
    simp [hilbertImplicitG_apply, l2Emb0_apply, hL₀, l2E0]
  refine ⟨?_, ?_⟩
  · rw [hfun]
    refine ((WithLp.sndL 2 ℝ l2H l2H).hasFDerivAt.sub hemb).congr_fderiv ?_
    ext q; simp [hilbertImplicitGDeriv, L₀]
  · ext v
    simp [partialFDerivSnd_apply, hilbertImplicitGDeriv]

/-- PDE right-hand side operator $t \mapsto -(D_x g(t, b))^{-1} \circ D_t g(t, b)$ associated with
`hilbertImplicitG` on $\ell^2(\mathbb{N}, \mathbb{R})$ (independent of $b$). -/
noncomputable def hilbertPDERHS (t : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  implicitPDEField
    (partialFDerivFst (hilbertImplicitGDeriv ((WithLp.equiv 2 (l2H × l2H)).symm (t, 0))))
    (ContinuousLinearEquiv.refl ℝ l2H)

/-- Function-level characterization of `hilbertPDERHS`. -/
theorem hilbertPDERHS_def (t : lp (fun _ : ℕ ↦ ℝ) 2) :
    (hilbertPDERHS t : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) = fun u ↦
      (if t 0 = 0 then 0
        else (1 / 5 : ℝ) * t 0 * Real.sin (1 / t 0) - (1 / 10 : ℝ) * Real.cos (1 / t 0)) •
        (u 0 • lp.single 2 0 (1 : ℝ)) := by
  ext u : 1
  simp only [hilbertPDERHS, implicitPDEField_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, partialFDerivFst_apply, hilbertImplicitGDeriv,
    sub_apply, WithLp.sndL_apply, smul_apply, ContinuousLinearMap.comp_apply, WithLp.fstL_apply]
  change -(0 - oscDerivVal (t 0) • l2Emb0 (l2Coord0 u)) = _
  rw [zero_sub, neg_neg, l2Coord0_apply, l2Emb0_apply]
  rfl

/-- Explicit rank-one evaluation formula for `hilbertPDERHS`. -/
@[simp, grind =]
theorem hilbertPDERHS_apply (t u : lp (fun _ : ℕ ↦ ℝ) 2) :
    hilbertPDERHS t u =
      (if t 0 = 0 then 0
        else (1 / 5 : ℝ) * t 0 * Real.sin (1 / t 0) - (1 / 10 : ℝ) * Real.cos (1 / t 0)) •
        (u 0 • lp.single 2 0 (1 : ℝ)) :=
  congrFun (hilbertPDERHS_def t) u

/-- Explicit solution $u_b(t) = b + \psi(t_0) e_0$ of the abstract initial-value PDE associated
with `hilbertImplicitG` on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def hilbertPDESolution (b t : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  b + oscScalar (t 0) • lp.single 2 0 (1 : ℝ)

/-- Definitional equality for `hilbertPDESolution`. -/
theorem hilbertPDESolution_def (b : lp (fun _ : ℕ ↦ ℝ) 2) :
    hilbertPDESolution b = fun t ↦ b + oscScalar (t 0) • lp.single 2 0 (1 : ℝ) := by rfl

/-- Pointwise evaluation formula for `hilbertPDESolution`. -/
@[simp, grind =]
theorem hilbertPDESolution_apply (b t : lp (fun _ : ℕ ↦ ℝ) 2) :
    hilbertPDESolution b t = b + oscScalar (t 0) • lp.single 2 0 (1 : ℝ) := by rfl

/-- The PDE right-hand side `hilbertPDERHS` is discontinuous in operator norm at
$0 \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem not_continuousAt_hilbertPDERHS_zero :
    ¬ ContinuousAt hilbertPDERHS (0 : lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hcont
  let sSeq : ℕ → ℝ := fun n ↦ (2 * ((n : ℝ) + 1) * Real.pi)⁻¹
  have hs_pos (n : ℕ) : 0 < sSeq n := by dsimp [sSeq]; positivity
  have hs_lim : Tendsto sSeq atTop (𝓝 0) := by
    have hatTop : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * Real.pi) atTop atTop :=
      Filter.Tendsto.atTop_mul_const Real.pi_pos
        (Filter.Tendsto.const_mul_atTop zero_lt_two
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_inv_atTop_zero.comp hatTop
  let tSeq : ℕ → l2H := fun n ↦ l2Emb0 (sSeq n)
  have ht_lim : Tendsto tSeq atTop (𝓝 0) := by
    have hcomp := (l2Emb0.continuous.tendsto 0).comp hs_lim
    simpa [tSeq, map_zero, Function.comp_def] using hcomp
  obtain ⟨N, hN⟩ :=
    Metric.tendsto_atTop.mp (hcont.tendsto.comp ht_lim) (1 / 20) (by norm_num)
  have hdist_lt : ‖hilbertPDERHS (tSeq N) - hilbertPDERHS 0‖ < 1 / 20 := by
    simpa [dist_eq_norm] using hN N le_rfl
  have htN0 : tSeq N 0 = sSeq N := by
    dsimp [tSeq]; rw [l2Emb0_apply, l2E0]
    simp
  have hsin0 : Real.sin (1 / sSeq N) = 0 := by
    have heq_pi : 1 / sSeq N = ((2 * (N + 1) : ℕ) : ℝ) * Real.pi := by
      dsimp [sSeq]; push_cast; field_simp [Real.pi_ne_zero]
    rw [heq_pi, Real.sin_nat_mul_pi]
  have hcos1 : Real.cos (1 / sSeq N) = 1 := by
    have heq_2pi : 1 / sSeq N = ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [sSeq]; push_cast; field_simp [Real.pi_ne_zero]
    rw [heq_2pi, Real.cos_nat_mul_two_pi]
  have heval : (hilbertPDERHS (tSeq N) - hilbertPDERHS 0) l2E0 = (-1 / 10 : ℝ) • l2E0 := by
    rw [sub_apply, hilbertPDERHS_apply, hilbertPDERHS_apply, htN0,
      ite_eq_right (hs_pos N).ne', hsin0, hcos1]
    have h00 : (0 : l2H) 0 = 0 := rfl
    have he00 : l2E0 0 = 1 := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) 2 0 1
    rw [h00, ite_eq_left rfl, he00, one_smul, zero_smul, sub_zero]
    congr 1; ring
  have hnorm_ge : (1 / 10 : ℝ) ≤ ‖hilbertPDERHS (tSeq N) - hilbertPDERHS 0‖ := by
    have hop := (hilbertPDERHS (tSeq N) - hilbertPDERHS 0).le_opNorm l2E0
    rw [heval, norm_smul, Real.norm_eq_abs, norm_l2E0, mul_one] at hop
    have habs : |(-1 / 10 : ℝ)| = 1 / 10 := by norm_num
    linarith
  linarith

/-- Infinite-dimensional non-vacuity and sharp PDE witness on $\ell^2(\mathbb{N}, \mathbb{R})$: on
$W = \{(t, x) \mid \|t\| < 1\}$, `hilbertImplicitG` satisfies `HasStrongLinAOnAllScales W W
(graphMap hilbertImplicitG)` and all hypotheses of the generalized implicit function theorem and
abstract PDE existence/uniqueness theorem while its PDE right-hand side `hilbertPDERHS` is
discontinuous at $0$, and for every initial state $b \in \ell^2(\mathbb{N}, \mathbb{R})$,
`hilbertPDESolution b` is the unique solution on $B_1(0)$. -/
theorem hilbertImplicitG_satisfies_implicit_and_pde_theorems :
    let W : Set (WithLp 2 (lp (fun _ : ℕ ↦ ℝ) 2 × lp (fun _ : ℕ ↦ ℝ) 2)) :=
      {p | ‖p.ofLp.1‖ < 1}
    IsOpen W ∧
      HasStrongLinAOnAllScales W W (graphMap hilbertImplicitG) ∧
      IsLocalDiffeomorphOn W (graphMap hilbertImplicitG) ∧
      ¬ ContinuousAt hilbertPDERHS 0 ∧
      ∀ b : lp (fun _ : ℕ ↦ ℝ) 2,
        IsImplicitPDESolutionOn W hilbertImplicitG b (ball 0 1) (hilbertPDESolution b) ∧
        (∀ t ∈ ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1,
          hilbertImplicitG ((WithLp.equiv 2 _).symm (t, hilbertPDESolution b t)) =
            hilbertImplicitG ((WithLp.equiv 2 _).symm (0, b))) ∧
        ∀ v : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2,
          IsImplicitPDESolutionOn W hilbertImplicitG b (ball 0 1) v →
            EqOn v (hilbertPDESolution b) (ball 0 1) := by
  let W : Set (WithLp 2 (l2H × l2H)) := {p | ‖p.ofLp.1‖ < 1}
  have hW_eq : W = (WithLp.fstL 2 ℝ l2H l2H) ⁻¹' ball 0 1 := by
    ext p
    simp [W]
  have hW_open : IsOpen W := hW_eq ▸ isOpen_ball.preimage (WithLp.fstL 2 ℝ l2H l2H).continuous
  have hLin : HasStrongLinAOnAllScales W W (graphMap hilbertImplicitG) := by
    refine hasStrongLinAOnAllScales_graphMap_of_slice_lipschitz fun p₀ hp₀W ↦
      ⟨W, hW_open, hp₀W, Subset.rfl, ContinuousLinearMap.id ℝ l2H, fun _ _ h ↦ h,
        (3 / 10 : ℝ≥0), 0, by norm_num, ?_, ?_⟩
    · intro p _ q _ hpq1
      change ‖(p.ofLp.2 - q.ofLp.2) - (hilbertImplicitG p - hilbertImplicitG q)‖ ≤
        0 * ‖p.ofLp.2 - q.ofLp.2‖
      have hzero : (p.ofLp.2 - q.ofLp.2) - (hilbertImplicitG p - hilbertImplicitG q) = 0 := by
        rw [hilbertImplicitG_apply, hilbertImplicitG_apply, hpq1]; abel
      rw [hzero, norm_zero, zero_mul]
    · intro p hpW q hqW hpq2
      have hp0 : |p.ofLp.1 0| ≤ 1 := by
        have hle : ‖p.ofLp.1 0‖ ≤ ‖p.ofLp.1‖ := lp.norm_apply_le_norm (by simp) p.ofLp.1 0
        rw [Real.norm_eq_abs] at hle
        exact hle.trans (hpW : ‖p.ofLp.1‖ < 1).le
      have hq0 : |q.ofLp.1 0| ≤ 1 := by
        have hle : ‖q.ofLp.1 0‖ ≤ ‖q.ofLp.1‖ := lp.norm_apply_le_norm (by simp) q.ofLp.1 0
        rw [Real.norm_eq_abs] at hle
        exact hle.trans (hqW : ‖q.ofLp.1‖ < 1).le
      change ‖hilbertImplicitG p - hilbertImplicitG q‖ ≤ (3 / 10 : ℝ) * ‖p.ofLp.1 - q.ofLp.1‖
      have hsub : hilbertImplicitG p - hilbertImplicitG q =
          (oscScalar (q.ofLp.1 0) - oscScalar (p.ofLp.1 0)) • l2E0 := by
        rw [hilbertImplicitG_apply, hilbertImplicitG_apply, hpq2]
        change (q.ofLp.2 - oscScalar (p.ofLp.1 0) • l2E0) -
          (q.ofLp.2 - oscScalar (q.ofLp.1 0) • l2E0) = _
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, norm_l2E0, mul_one, abs_sub_comm]
      refine (oscScalar_lipschitz_Icc hp0 hq0).trans ?_
      gcongr
      rw [← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm (by simp) (p.ofLp.1 - q.ofLp.1) 0
  have hderiv : ∀ p ∈ W, ∃ Dg : WithLp 2 (l2H × l2H) →L[ℝ] l2H, ∃ Dx : l2H ≃L[ℝ] l2H,
      HasFDerivAt hilbertImplicitG Dg p ∧ (Dx : l2H →L[ℝ] l2H) = partialFDerivSnd Dg :=
    fun p _ ↦ ⟨hilbertImplicitGDeriv p, ContinuousLinearEquiv.refl ℝ l2H,
      hasFDerivAt_hilbertImplicitG p⟩
  have hF_deriv : ∀ p ∈ W, ∃ F' : WithLp 2 (l2H × l2H) ≃L[ℝ] WithLp 2 (l2H × l2H),
      HasFDerivAt (graphMap hilbertImplicitG)
        (F' : WithLp 2 (l2H × l2H) →L[ℝ] WithLp 2 (l2H × l2H)) p := by
    intro p hpW
    obtain ⟨Dg, Dx, hg, hDx⟩ := hderiv p hpW
    exact ⟨graphFDerivEquiv (partialFDerivFst Dg) Dx, hasFDerivAt_graphMap hg hDx⟩
  have hliff : IsLocalDiffeomorphOn W (graphMap hilbertImplicitG) :=
    isLocalDiffeomorphOn_of_hasStrongLinAOnAllScales hW_open hF_deriv hLin
  refine ⟨hW_open, hLin, hliff, not_continuousAt_hilbertPDERHS_zero, fun b ↦ ?_⟩
  have hsol : IsImplicitPDESolutionOn W hilbertImplicitG b (ball 0 1) (hilbertPDESolution b) := by
    refine ⟨by simp [hilbertPDESolution_apply], fun t ht ↦ mem_ball_zero_iff.mp ht,
      fun t ht Dg Dx hg hDx ↦ ?_⟩
    rcases hasFDerivAt_hilbertImplicitG
        ((WithLp.equiv 2 (l2H × l2H)).symm (t, hilbertPDESolution b t)) with ⟨hg₀, hDx₀⟩
    rw [← implicitPDEField_unique_of_hasFDerivAt hg₀ hg hDx₀ hDx]
    have hosc :
        HasFDerivAt (fun s : l2H ↦ oscScalar (l2Coord0 s)) (oscDerivVal (t 0) • l2Coord0) t := by
      have hd := (hasDerivAt_oscScalar_val (l2Coord0 t)).comp_hasFDerivAt t l2Coord0.hasFDerivAt
      rwa [l2Coord0_apply] at hd
    have hemb : HasFDerivAt (fun s : l2H ↦ l2Emb0 (oscScalar (l2Coord0 s)))
        (l2Emb0.comp (oscDerivVal (t 0) • l2Coord0)) t :=
      l2Emb0.hasFDerivAt.comp t hosc
    have hfun : hilbertPDESolution b = fun s : l2H ↦ b + l2Emb0 (oscScalar (l2Coord0 s)) := by
      ext s i
      simp [hilbertPDESolution_apply, l2Emb0_apply, l2Coord0_apply, l2E0]
    rw [hfun]
    refine (hemb.const_add b).congr_fderiv ?_
    ext u : 1
    simp only [ContinuousLinearMap.comp_apply, smul_apply, implicitPDEField_apply,
      ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply, partialFDerivFst_apply,
      hilbertImplicitGDeriv, sub_apply, WithLp.sndL_apply, WithLp.fstL_apply]
    change l2Emb0 (oscDerivVal (t 0) * l2Coord0 u) = -(0 - oscDerivVal (t 0) • l2Emb0 (l2Coord0 u))
    rw [zero_sub, neg_neg, l2Emb0_apply, l2Emb0_apply, smul_smul]
  refine ⟨hsol, fun t _ ↦ ?_, fun v hv ↦
    eqOn_of_isImplicitPDESolutionOn hliff hderiv isOpen_ball (convex_ball 0 1).isPreconnected
      (mem_ball_self zero_lt_one) hv hsol⟩
  simp [hilbertImplicitG_apply, hilbertPDESolution_apply]

end DiscontinuousRHSHilbertPDE

end Papers.arxiv_2604_10002
