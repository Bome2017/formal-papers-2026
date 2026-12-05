module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Troxell, Yulia Alexandr, Sofia Hunt,
   Stephanie Lei, Guido Montúfar, "Stress-Testing Neural Network Verifiers with Provably Robust
   Instances", arXiv:2605.17153 (v1), https://arxiv.org/abs/2605.17153v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17153.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Analysis.MvPolynomial.Jacobian

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Network Constructor and Global Separation Certificate

This module formalizes the Polynomial Network Constructor from `arXiv:2605.17153v1`
(Section 2.4 and Appendix A.8):

1. **Decision boundaries and global separation certificate (`prop:pnn-global-certificate`)**:
   the zero-level decision boundary `decisionBoundary μ = {x | μ x = 0}`, connectedness-based
   proof that `Disjoint (Metric.closedBall x₀ ε) (decisionBoundary μ)` implies constant sign
   (`binaryRobustOn_of_disjoint_decisionBoundary`,
   `isBinaryRobustOn_iff_disjoint_decisionBoundary`),
   the binary classifier certificate `pnn_global_certificate`, and its `MvPolynomial`
   specialization on `linftyClosedBall`.
2. **One-hidden-layer polynomial networks `(n, h, 2)`**: `shallowPolyNet`, its exact margin
   polynomial `shallowPolyMarginPoly` with evaluation identity `eval_shallowPolyMarginPoly`,
   degree bound `totalDegree_shallowPolyMarginPoly_le`, and global robustness certificate
   `shallowPolyNet_global_certificate`.
3. **Line slicing and $\ell_\infty$ normal push**: univariate line restriction `lineSlicePoly`
   and boundary-root correspondence `isRoot_lineSlicePoly_iff`, formal gradient `mvPolyGrad`
   identified with the Fréchet derivative via `MvPolynomial.hasFDerivAt_eval`, $\ell_\infty$
   sign-normal direction `signNormal` (`‖signNormal g‖ = 1` and
   `dotProduct g (signNormal g) = l1Norm g > 0` for `g ≠ 0`), and the push-step
   separation `dist p (p + (ε + δ) • signNormal g) = ε + δ` placing `p ∉ linftyClosedBall x₀ ε`.
4. **Non-vacuity joint witness**: concrete `(n = 2, h = 1, d = 2)` shallow polynomial network
   realizing $x_0^2 - 1$ at `p = (1, 0)`, `x₀ = (3 / 2, 0)`, `ε = 1 / 4`, `δ = 1 / 4`.

## Main declarations

- `decisionBoundary`, `binaryRobustOn_of_disjoint_decisionBoundary`,
  `isBinaryRobustOn_iff_disjoint_decisionBoundary`, `pnn_global_certificate`,
  `binaryRobustOn_mvPolynomial_of_disjoint`, `isBinaryRobustOn_mvPolynomial_iff`,
  `pnn_global_certificate_mvPolynomial`.
- `shallowPolyNet`, `shallowPolyMarginPoly`, `eval_shallowPolyMarginPoly`,
  `totalDegree_shallowPolyMarginPoly_le`, `shallowPolyNet_global_certificate`.
- `lineSlicePoly`, `eval_lineSlicePoly`, `isRoot_lineSlicePoly_iff`,
  `mem_decisionBoundary_of_isRoot_lineSlicePoly`.
- `mvPolyGrad`, `hasFDerivAt_eval_mvPolyGrad`, `fderiv_eval_apply_mvPolyGrad`, `signNormal`,
  `norm_signNormal`, `dotProduct_signNormal`, `dotProduct_signNormal_pos`,
  `dist_push_signNormal`, `notMem_linftyClosedBall_push_signNormal`,
  `smooth_boundary_push_properties`, `shallowPolyNet_quadratic_witness`.

## Source correspondence

From `main.tex`:

- Section 2.4 (L283–300) & Appendix A.8 (`\label{app:pnn}`, L1236–1285): all declarations above;
  specifically `\label{prop:pnn-global-certificate}` (L1248–1255) corresponds to
  `binaryRobustOn_of_disjoint_decisionBoundary` and `pnn_global_certificate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17153

open scoped BigOperators
open Matrix

/-! ### Decision Boundaries and Global Separation Certificate -/

section GlobalCertificate

/-- The decision boundary $D = \{x : \mu(x) = 0\}$ of a real-valued margin function `μ`. -/
def decisionBoundary {E : Type*} (μ : E → ℝ) : Set E := {x | μ x = 0}

lemma decisionBoundary_def {E : Type*} (μ : E → ℝ) : decisionBoundary μ = {x | μ x = 0} := by rfl

@[simp]
lemma mem_decisionBoundary_iff {E : Type*} {μ : E → ℝ} {x : E} :
    x ∈ decisionBoundary μ ↔ μ x = 0 := by rfl

/-- Connectedness / IVT global certificate on a normed space: if `μ` is continuous on the closed
ball of radius `ε ≥ 0` around `x₀` and the ball is disjoint from `decisionBoundary μ`, then `μ`
never vanishes and maintains the strict sign of `μ x₀` throughout the ball. -/
theorem binaryRobustOn_of_disjoint_decisionBoundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (x₀ : E) {ε : ℝ} (hε : 0 ≤ ε)
    (hcont : ContinuousOn μ (Metric.closedBall x₀ ε))
    (hdisj : Disjoint (Metric.closedBall x₀ ε) (decisionBoundary μ)) :
    IsBinaryRobustOn μ x₀ (Metric.closedBall x₀ ε) := by
  have hx₀ : x₀ ∈ Metric.closedBall x₀ ε := Metric.mem_closedBall_self hε
  have hconn : IsConnected (μ '' Metric.closedBall x₀ ε) :=
    ⟨⟨μ x₀, x₀, hx₀, rfl⟩, (convex_closedBall x₀ ε).isPreconnected.image μ hcont⟩
  have hne0 : ∀ x ∈ Metric.closedBall x₀ ε, μ x ≠ 0 := fun x hx hμ ↦
    Set.disjoint_left.mp hdisj hx (mem_decisionBoundary_iff.mpr hμ)
  refine isBinaryRobustOn_of_pos_or_neg hx₀ ?_
  rcases lt_trichotomy (μ x₀) 0 with hneg | hzero | hpos
  · refine Or.inr fun x hx ↦ ?_
    by_contra! hle
    rcases hconn.Icc_subset ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hle⟩ with ⟨z, hz, hz0⟩
    exact hne0 z hz hz0
  · exact False.elim (hne0 x₀ hx₀ hzero)
  · refine Or.inl fun x hx ↦ ?_
    by_contra! hle
    rcases hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩ ⟨hle, hpos.le⟩ with ⟨z, hz, hz0⟩
    exact hne0 z hz hz0

/-- Characterization of binary robustness on a closed ball via disjointness from the decision
boundary for continuous margin functions. -/
theorem isBinaryRobustOn_iff_disjoint_decisionBoundary {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : E → ℝ) (x₀ : E) {ε : ℝ} (hε : 0 ≤ ε)
    (hcont : ContinuousOn μ (Metric.closedBall x₀ ε)) :
    IsBinaryRobustOn μ x₀ (Metric.closedBall x₀ ε) ↔
      Disjoint (Metric.closedBall x₀ ε) (decisionBoundary μ) := by
  refine ⟨fun hrob ↦ Set.disjoint_left.mpr fun x hx hmem ↦ ?_,
    binaryRobustOn_of_disjoint_decisionBoundary μ x₀ hε hcont⟩
  rw [mem_decisionBoundary_iff] at hmem
  rw [isBinaryRobustOn_def] at hrob
  rcases hrob with ⟨_, hpos⟩ | ⟨_, hneg⟩
  · exact (hpos x hx).ne' hmem
  · exact (hneg x hx).ne hmem

/-- Global separation certificate for a binary classifier `f : E → Fin 2 → ℝ`: disjointness of
the closed perturbation ball from `decisionBoundary (fun x ↦ f x 0 - f x 1)` certifies
classification robustness for whichever class leads at `x₀`. -/
theorem pnn_global_certificate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → Fin 2 → ℝ) (x₀ : E) {ε : ℝ} (hε : 0 ≤ ε)
    (hcont : ContinuousOn (fun x ↦ f x 0 - f x 1) (Metric.closedBall x₀ ε))
    (hdisj : Disjoint (Metric.closedBall x₀ ε)
      (decisionBoundary (fun x ↦ f x 0 - f x 1))) :
    (0 < f x₀ 0 - f x₀ 1 ∧ IsRobustOn f 0 (Metric.closedBall x₀ ε)) ∨
      (f x₀ 0 - f x₀ 1 < 0 ∧ IsRobustOn f 1 (Metric.closedBall x₀ ε)) := by
  have hbin :=
    binaryRobustOn_of_disjoint_decisionBoundary (fun x ↦ f x 0 - f x 1) x₀ hε hcont hdisj
  rw [isBinaryRobustOn_def] at hbin
  rcases hbin with ⟨h0, hpos⟩ | ⟨h0, hneg⟩
  · refine Or.inl ⟨h0, ?_⟩
    rw [isRobustOn_iff]
    intro x hx k hk
    fin_cases k
    · exact absurd rfl hk
    · exact sub_pos.mp (hpos x hx)
  · refine Or.inr ⟨h0, ?_⟩
    rw [isRobustOn_iff]
    intro x hx k hk
    fin_cases k
    · exact sub_neg.mp (hneg x hx)
    · exact absurd rfl hk

/-- Specialization of binary robustness to multivariate polynomial margin functions over a finite
coordinate space equipped with the $\ell_\infty$ ball. -/
theorem binaryRobustOn_mvPolynomial_of_disjoint {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x₀ : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisj : Disjoint (linftyClosedBall x₀ ε)
      (decisionBoundary (fun x ↦ MvPolynomial.eval x P))) :
    IsBinaryRobustOn (fun x ↦ MvPolynomial.eval x P) x₀ (linftyClosedBall x₀ ε) := by
  rw [linftyClosedBall_def] at hdisj ⊢
  exact binaryRobustOn_of_disjoint_decisionBoundary (fun x ↦ MvPolynomial.eval x P)
    x₀ hε (MvPolynomial.continuous_eval P).continuousOn hdisj

/-- Equivalence between binary robustness and decision-boundary disjointness for a multivariate
polynomial margin on an $\ell_\infty$ closed ball. -/
theorem isBinaryRobustOn_mvPolynomial_iff {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x₀ : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsBinaryRobustOn (fun x ↦ MvPolynomial.eval x P) x₀ (linftyClosedBall x₀ ε) ↔
      Disjoint (linftyClosedBall x₀ ε) (decisionBoundary (fun x ↦ MvPolynomial.eval x P)) := by
  rw [linftyClosedBall_def]
  exact isBinaryRobustOn_iff_disjoint_decisionBoundary (fun x ↦ MvPolynomial.eval x P)
    x₀ hε (MvPolynomial.continuous_eval P).continuousOn

/-- Global separation certificate specialized to a binary classifier whose margin is realized by
a multivariate polynomial `P`. -/
theorem pnn_global_certificate_mvPolynomial {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → Fin 2 → ℝ) (P : MvPolynomial ι ℝ)
    (hP : ∀ x, f x 0 - f x 1 = MvPolynomial.eval x P)
    (x₀ : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisj : Disjoint (linftyClosedBall x₀ ε)
      (decisionBoundary (fun x ↦ MvPolynomial.eval x P))) :
    (0 < MvPolynomial.eval x₀ P ∧ IsRobustOn f 0 (linftyClosedBall x₀ ε)) ∨
      (MvPolynomial.eval x₀ P < 0 ∧ IsRobustOn f 1 (linftyClosedBall x₀ ε)) := by
  have hfun : (fun x ↦ f x 0 - f x 1) = fun x ↦ MvPolynomial.eval x P := funext hP
  rw [linftyClosedBall_def] at hdisj ⊢
  have hcert := pnn_global_certificate f x₀ hε
    (hfun ▸ (MvPolynomial.continuous_eval P).continuousOn) (hfun ▸ hdisj)
  simpa only [hP x₀] using hcert

end GlobalCertificate

/-! ### One-Hidden-Layer Polynomial Networks `(n, h, 2)` -/

section ShallowPolyNet

/-- One-hidden-layer polynomial network `(n, h, 2)` evaluating
$f(x) = W_2 (W_1 x + b_1)^d + b_2$ with entrywise degree-`d` monomial activation. -/
def shallowPolyNet {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ)
    (x : Fin n → ℝ) (c : Fin 2) : ℝ :=
  (W₂ *ᵥ fun j ↦ ((W₁ *ᵥ x) j + b₁ j) ^ d) c + b₂ c

lemma shallowPolyNet_def {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ) :
    shallowPolyNet W₁ b₁ W₂ b₂ d =
      fun x c ↦ (W₂ *ᵥ fun j ↦ ((W₁ *ᵥ x) j + b₁ j) ^ d) c + b₂ c := by rfl

@[simp]
lemma shallowPolyNet_apply {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ) (b₁ : Fin h → ℝ)
    (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ)
    (x : Fin n → ℝ) (c : Fin 2) :
    shallowPolyNet W₁ b₁ W₂ b₂ d x c =
      (W₂ *ᵥ fun j ↦ ((W₁ *ᵥ x) j + b₁ j) ^ d) c + b₂ c := by rfl

/-- Multivariate margin polynomial of the `(n, h, 2)` shallow polynomial network:
$(W_{2,0} - W_{2,1}) \cdot (W_1 x + b_1)^d + (b_{2,0} - b_{2,1})$. -/
noncomputable def shallowPolyMarginPoly {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ)
    (b₁ : Fin h → ℝ) (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ) :
    MvPolynomial (Fin n) ℝ :=
  (∑ j : Fin h, MvPolynomial.C (W₂ 0 j - W₂ 1 j) *
    ((∑ i : Fin n, MvPolynomial.C (W₁ j i) * MvPolynomial.X i) +
      MvPolynomial.C (b₁ j)) ^ d) +
    MvPolynomial.C (b₂ 0 - b₂ 1)

lemma shallowPolyMarginPoly_def {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ)
    (b₁ : Fin h → ℝ) (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ) :
    shallowPolyMarginPoly W₁ b₁ W₂ b₂ d =
      (∑ j : Fin h, MvPolynomial.C (W₂ 0 j - W₂ 1 j) *
        ((∑ i : Fin n, MvPolynomial.C (W₁ j i) * MvPolynomial.X i) +
          MvPolynomial.C (b₁ j)) ^ d) +
        MvPolynomial.C (b₂ 0 - b₂ 1) := by rfl

/-- Evaluating `shallowPolyMarginPoly` at `x` yields the binary logit margin
`shallowPolyNet ... x 0 - shallowPolyNet ... x 1`. -/
theorem eval_shallowPolyMarginPoly {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ)
    (b₁ : Fin h → ℝ) (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (shallowPolyMarginPoly W₁ b₁ W₂ b₂ d) =
      shallowPolyNet W₁ b₁ W₂ b₂ d x 0 - shallowPolyNet W₁ b₁ W₂ b₂ d x 1 := by
  rw [shallowPolyMarginPoly_def]
  simp only [shallowPolyNet_apply, Matrix.mulVec_apply_eq_sum, MvPolynomial.eval_add,
    MvPolynomial.eval_sum, MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, sub_mul, Finset.sum_sub_distrib]
  ring

/-- The margin polynomial of a degree-`d` one-hidden-layer polynomial network has total degree at
most `d`. -/
theorem totalDegree_shallowPolyMarginPoly_le {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ)
    (b₁ : Fin h → ℝ) (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ) :
    (shallowPolyMarginPoly W₁ b₁ W₂ b₂ d).totalDegree ≤ d := by
  rw [shallowPolyMarginPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, Nat.max_zero]
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ d).trans ?_
  have hlin : ((∑ i : Fin n, MvPolynomial.C (W₁ j i) * MvPolynomial.X i) +
      MvPolynomial.C (b₁ j)).totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, Nat.max_zero]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  exact (Nat.mul_le_mul_left d hlin).trans (Nat.mul_one d).le

/-- Global robustness certificate for a one-hidden-layer `(n, h, 2)` polynomial network. -/
theorem shallowPolyNet_global_certificate {n h : ℕ} (W₁ : Matrix (Fin h) (Fin n) ℝ)
    (b₁ : Fin h → ℝ) (W₂ : Matrix (Fin 2) (Fin h) ℝ) (b₂ : Fin 2 → ℝ) (d : ℕ)
    (x₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hdisj : Disjoint (linftyClosedBall x₀ ε) (decisionBoundary
      (fun x ↦ MvPolynomial.eval x (shallowPolyMarginPoly W₁ b₁ W₂ b₂ d)))) :
    (0 < MvPolynomial.eval x₀ (shallowPolyMarginPoly W₁ b₁ W₂ b₂ d) ∧
        IsRobustOn (shallowPolyNet W₁ b₁ W₂ b₂ d) 0 (linftyClosedBall x₀ ε)) ∨
      (MvPolynomial.eval x₀ (shallowPolyMarginPoly W₁ b₁ W₂ b₂ d) < 0 ∧
        IsRobustOn (shallowPolyNet W₁ b₁ W₂ b₂ d) 1 (linftyClosedBall x₀ ε)) :=
  pnn_global_certificate_mvPolynomial (shallowPolyNet W₁ b₁ W₂ b₂ d)
    (shallowPolyMarginPoly W₁ b₁ W₂ b₂ d)
    (fun x ↦ (eval_shallowPolyMarginPoly W₁ b₁ W₂ b₂ d x).symm) x₀ hε hdisj

end ShallowPolyNet

/-! ### Line Slicing and $\ell_\infty$ Normal Push Construction -/

section LineSliceAndNormalPush

/-- Univariate restriction $\mu_\ell(t) = P(a + t v)$ of a multivariate polynomial `P` along
the affine line $t \mapsto a + t v$. -/
noncomputable def lineSlicePoly {ι : Type*} (P : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    Polynomial ℝ :=
  MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

lemma lineSlicePoly_def {ι : Type*} (P : MvPolynomial ι ℝ) (a v : ι → ℝ) :
    lineSlicePoly P a v =
      MvPolynomial.aeval (fun i ↦ Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P := by
  rfl

/-- Evaluating `lineSlicePoly P a v` at `t` agrees with evaluating `P` at `a + t • v`. -/
@[simp]
theorem eval_lineSlicePoly {ι : Type*} (P : MvPolynomial ι ℝ) (a v : ι → ℝ) (t : ℝ) :
    Polynomial.eval t (lineSlicePoly P a v) = MvPolynomial.eval (a + t • v) P := by
  rw [lineSlicePoly_def]
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq, MvPolynomial.eval_add]
  | mul_X p i hp =>
    simp [hp, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_comm (v i) t]

/-- A real number `t` is a root of the line-slice polynomial iff `a + t • v` lies on the
decision boundary of `P`. -/
theorem isRoot_lineSlicePoly_iff {ι : Type*} (P : MvPolynomial ι ℝ) (a v : ι → ℝ) (t : ℝ) :
    (lineSlicePoly P a v).IsRoot t ↔
      a + t • v ∈ decisionBoundary (fun x ↦ MvPolynomial.eval x P) := by
  rw [Polynomial.IsRoot.def, eval_lineSlicePoly, mem_decisionBoundary_iff]

/-- Every real root of `lineSlicePoly P a v` produces a point `a + t • v` on the decision
boundary of `P`. -/
theorem mem_decisionBoundary_of_isRoot_lineSlicePoly {ι : Type*}
    (P : MvPolynomial ι ℝ) (a v : ι → ℝ) {t : ℝ} (ht : (lineSlicePoly P a v).IsRoot t) :
    a + t • v ∈ decisionBoundary (fun x ↦ MvPolynomial.eval x P) :=
  (isRoot_lineSlicePoly_iff P a v t).mp ht

/-- Formal gradient vector $(\partial_i P)(x)$ of a multivariate polynomial `P` at `x`. -/
noncomputable def mvPolyGrad {ι : Type*} (P : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  MvPolynomial.eval x (MvPolynomial.pderiv i P)

lemma mvPolyGrad_def {ι : Type*} (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    mvPolyGrad P x = fun i ↦ MvPolynomial.eval x (MvPolynomial.pderiv i P) := by rfl

@[simp]
lemma mvPolyGrad_apply {ι : Type*} (P : MvPolynomial ι ℝ) (x : ι → ℝ) (i : ι) :
    mvPolyGrad P x i = MvPolynomial.eval x (MvPolynomial.pderiv i P) := by rfl

/-- The Fréchet derivative of `fun y ↦ MvPolynomial.eval y P` at `x` is given by pairing with
`mvPolyGrad P x`, proved via `MvPolynomial.hasFDerivAt_eval`. -/
theorem hasFDerivAt_eval_mvPolyGrad {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x : ι → ℝ) :
    HasFDerivAt (fun y ↦ MvPolynomial.eval y P)
      (∑ j, mvPolyGrad P x j • (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)) x := by
  simpa only [mvPolyGrad_apply] using MvPolynomial.hasFDerivAt_eval P x

/-- Directional Fréchet derivative of a multivariate polynomial equals the dot product with
`mvPolyGrad P x`. -/
theorem fderiv_eval_apply_mvPolyGrad {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (x v : ι → ℝ) :
    fderiv ℝ (fun y ↦ MvPolynomial.eval y P) x v = dotProduct (mvPolyGrad P x) v := by
  rw [(hasFDerivAt_eval_mvPolyGrad P x).fderiv]
  simp [dotProduct]

/-- Coordinatewise sign vector $u_i = \mathrm{sign}(g_i) \in \{-1, 0, 1\}$, serving as the
$\ell_\infty$-adapted normal push direction. -/
noncomputable def signNormal {ι : Type*} (g : ι → ℝ) (i : ι) : ℝ :=
  if 0 < g i then 1 else if g i < 0 then -1 else 0

lemma signNormal_def {ι : Type*} (g : ι → ℝ) :
    signNormal g = fun i ↦ if 0 < g i then 1 else if g i < 0 then -1 else 0 := by rfl

@[simp]
lemma signNormal_apply {ι : Type*} (g : ι → ℝ) (i : ι) :
    signNormal g i = if 0 < g i then 1 else if g i < 0 then -1 else 0 := by rfl

lemma abs_signNormal_le_one {ι : Type*} (g : ι → ℝ) (i : ι) : |signNormal g i| ≤ 1 := by
  rw [signNormal_apply]
  split_ifs <;> norm_num

lemma norm_signNormal_le_one {ι : Type*} [Fintype ι] (g : ι → ℝ) : ‖signNormal g‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg (zero_le_one' ℝ)]
  exact fun i ↦ (Real.norm_eq_abs _).trans_le (abs_signNormal_le_one g i)

/-- For any nonzero vector `g`, the sign-normal direction satisfies `‖signNormal g‖ = 1` in the
$\ell_\infty$ norm on `ι → ℝ`. -/
theorem norm_signNormal {ι : Type*} [Fintype ι] {g : ι → ℝ} (hg : g ≠ 0) :
    ‖signNormal g‖ = 1 := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
  refine le_antisymm (norm_signNormal_le_one g) ?_
  have hi₀_norm : ‖signNormal g i₀‖ = 1 := by
    rw [Real.norm_eq_abs, signNormal_apply]
    rcases lt_trichotomy (g i₀) 0 with hneg | hzero | hpos
    · simp [hneg.not_gt, hneg]
    · exact absurd hzero hi₀
    · simp [hpos]
  exact hi₀_norm ▸ norm_le_pi_norm (signNormal g) i₀

/-- Pairing `g` with `signNormal g` computes the $\ell_1$ norm:
$g \cdot \mathrm{sign}(g) = \|g\|_1$. -/
theorem dotProduct_signNormal {ι : Type*} [Fintype ι] (g : ι → ℝ) :
    dotProduct g (signNormal g) = l1Norm g := by
  rw [dotProduct, l1Norm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [signNormal_apply]
  rcases lt_trichotomy (g i) 0 with hneg | hzero | hpos
  · simp [hneg.not_gt, hneg, abs_of_neg hneg]
  · simp [hzero]
  · simp [hpos, abs_of_pos hpos]

/-- For a nonzero vector `g`, `g ⬝ᵥ signNormal g = l1Norm g > 0`. -/
theorem dotProduct_signNormal_pos {ι : Type*} [Fintype ι] {g : ι → ℝ} (hg : g ≠ 0) :
    0 < dotProduct g (signNormal g) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
  rw [dotProduct_signNormal, l1Norm_def]
  exact Finset.sum_pos' (fun i _ ↦ abs_nonneg (g i)) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩

/-- Stepping distance `r ≥ 0` from `p` along `signNormal g` for `g ≠ 0` places the new point
at exact $\ell_\infty$ distance `r` from `p`. -/
theorem dist_push_signNormal {ι : Type*} [Fintype ι] (p : ι → ℝ) {g : ι → ℝ}
    (hg : g ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    dist p (p + r • signNormal g) = r := by
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr,
    norm_signNormal hg, mul_one]

/-- Push-step separation: for `0 ≤ ε`, `0 < δ`, and `g ≠ 0`, placing
`x₀ = p + (ε + δ) • signNormal g` puts `p` strictly outside `linftyClosedBall x₀ ε`. -/
theorem notMem_linftyClosedBall_push_signNormal {ι : Type*} [Fintype ι] (p : ι → ℝ)
    {g : ι → ℝ} (hg : g ≠ 0) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    p ∉ linftyClosedBall (p + (ε + δ) • signNormal g) ε := by
  rw [linftyClosedBall_def, Metric.mem_closedBall, dist_push_signNormal p hg (by linarith)]
  linarith

/-- Combined properties of the norm-adapted normal push at a smooth boundary point `p`
(`mvPolyGrad P p ≠ 0`). -/
theorem smooth_boundary_push_properties {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (p : ι → ℝ)
    (hp : p ∈ decisionBoundary (fun x ↦ MvPolynomial.eval x P))
    (hsmooth : mvPolyGrad P p ≠ 0) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) :
    MvPolynomial.eval p P = 0 ∧
      ‖signNormal (mvPolyGrad P p)‖ = 1 ∧
      0 < fderiv ℝ (fun y ↦ MvPolynomial.eval y P) p (signNormal (mvPolyGrad P p)) ∧
      dist p (p + (ε + δ) • signNormal (mvPolyGrad P p)) = ε + δ ∧
      p ∉ linftyClosedBall (p + (ε + δ) • signNormal (mvPolyGrad P p)) ε := by
  refine ⟨mem_decisionBoundary_iff.mp hp, norm_signNormal hsmooth, ?_,
    dist_push_signNormal p hsmooth (by linarith),
    notMem_linftyClosedBall_push_signNormal p hsmooth hε hδ⟩
  rw [fderiv_eval_apply_mvPolyGrad]
  exact dotProduct_signNormal_pos hsmooth

end LineSliceAndNormalPush

/-! ### Non-Vacuity Joint Witness (`n = 2, h = 1, d = 2`) -/

section Witness

private lemma witness_margin_eval (x : Fin 2 → ℝ) :
    MvPolynomial.eval x
        (shallowPolyMarginPoly !![(1 : ℝ), 0] ![0] !![(1 : ℝ); 0] ![0, 1] 2) =
      x 0 ^ 2 - 1 := by
  rw [eval_shallowPolyMarginPoly]
  simp only [shallowPolyNet_apply, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private lemma witness_grad_eval :
    mvPolyGrad (shallowPolyMarginPoly !![(1 : ℝ), 0] ![0] !![(1 : ℝ); 0] ![0, 1] 2) ![1, 0] =
      ![2, 0] := by
  ext i
  fin_cases i
  · simp [mvPolyGrad_apply, shallowPolyMarginPoly_def, Fin.sum_univ_two]
  · simp [mvPolyGrad_apply, shallowPolyMarginPoly_def, Fin.sum_univ_two]

/-- Non-vacuity joint witness for the Polynomial Network Constructor on a `(n = 2, h = 1, d = 2)`
shallow polynomial network realizing $\mu(x) = x_0^2 - 1$, with smooth boundary point
`p = (1, 0)`, pushed center `x₀ = (3 / 2, 0)`, radius `ε = 1 / 4`, and buffer `δ = 1 / 4`. -/
theorem shallowPolyNet_quadratic_witness :
    let W₁ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let b₁ : Fin 1 → ℝ := ![0]
    let W₂ : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    let b₂ : Fin 2 → ℝ := ![0, 1]
    let P := shallowPolyMarginPoly W₁ b₁ W₂ b₂ 2
    let p : Fin 2 → ℝ := ![1, 0]
    let x₀ : Fin 2 → ℝ := ![3 / 2, 0]
    let ε : ℝ := 1 / 4
    let δ : ℝ := 1 / 4
    0 ≤ ε ∧ 0 < δ ∧
      P.totalDegree ≤ 2 ∧
      p ∈ decisionBoundary (fun x ↦ MvPolynomial.eval x P) ∧
      mvPolyGrad P p ≠ 0 ∧
      x₀ = p + (ε + δ) • signNormal (mvPolyGrad P p) ∧
      p ∉ linftyClosedBall x₀ ε ∧
      Disjoint (linftyClosedBall x₀ ε) (decisionBoundary (fun x ↦ MvPolynomial.eval x P)) ∧
      IsBinaryRobustOn (fun x ↦ MvPolynomial.eval x P) x₀ (linftyClosedBall x₀ ε) ∧
      IsRobustOn (shallowPolyNet W₁ b₁ W₂ b₂ 2) 0 (linftyClosedBall x₀ ε) ∧
      (lineSlicePoly P ![0, 0] ![1, 0]).IsRoot 1 := by
  intro W₁ b₁ W₂ b₂ P p x₀ ε δ
  have hdeg : P.totalDegree ≤ 2 := totalDegree_shallowPolyMarginPoly_le W₁ b₁ W₂ b₂ 2
  have hp_mem : p ∈ decisionBoundary (fun x ↦ MvPolynomial.eval x P) := by
    rw [mem_decisionBoundary_iff, witness_margin_eval]
    norm_num [p]
  have hgrad_ne : mvPolyGrad P p ≠ 0 := by
    intro h0
    have hval := congrFun h0 0
    rw [witness_grad_eval] at hval
    norm_num at hval
  have hsign : signNormal (mvPolyGrad P p) = ![1, 0] := by
    rw [witness_grad_eval]
    ext i
    fin_cases i <;> simp [signNormal_apply]
  have hx₀_eq : x₀ = p + (ε + δ) • signNormal (mvPolyGrad P p) := by
    rw [hsign]
    ext i
    fin_cases i <;> norm_num [x₀, p, ε, δ]
  have hp_out : p ∉ linftyClosedBall x₀ ε := by
    rw [hx₀_eq]
    exact notMem_linftyClosedBall_push_signNormal p hgrad_ne (by norm_num) (by norm_num)
  have hdisj :
      Disjoint (linftyClosedBall x₀ ε) (decisionBoundary (fun x ↦ MvPolynomial.eval x P)) := by
    refine Set.disjoint_left.mpr fun x hx hmem ↦ ?_
    rw [mem_decisionBoundary_iff, witness_margin_eval] at hmem
    have hcoord := (mem_linftyClosedBall_coord_iff (ε := ε) (by norm_num)).mp hx 0
    have hx₀_coord : x₀ 0 = 3 / 2 := by rfl
    rw [hx₀_coord] at hcoord
    have hx_ge : (5 : ℝ) / 4 ≤ x 0 := by linarith [(abs_le.mp hcoord).1]
    nlinarith
  have hbin : IsBinaryRobustOn (fun x ↦ MvPolynomial.eval x P) x₀ (linftyClosedBall x₀ ε) :=
    binaryRobustOn_mvPolynomial_of_disjoint P x₀ (by norm_num) hdisj
  have hcert := shallowPolyNet_global_certificate W₁ b₁ W₂ b₂ 2 x₀ (by norm_num) hdisj
  have hpos_x₀ : 0 < MvPolynomial.eval x₀ P := by rw [witness_margin_eval]; norm_num [x₀]
  have hrob : IsRobustOn (shallowPolyNet W₁ b₁ W₂ b₂ 2) 0 (linftyClosedBall x₀ ε) :=
    hcert.elim And.right fun ⟨hn, _⟩ ↦ by linarith
  have hroot : (lineSlicePoly P ![0, 0] ![1, 0]).IsRoot 1 := by
    rw [isRoot_lineSlicePoly_iff]
    have hline : (![(0 : ℝ), 0] + (1 : ℝ) • ![1, 0]) = p := by
      ext i; fin_cases i <;> norm_num [p]
    rwa [hline]
  exact ⟨by norm_num, by norm_num, hdeg, hp_mem, hgrad_ne, hx₀_eq, hp_out, hdisj, hbin, hrob,
    hroot⟩

end Witness

end Papers.arxiv_2605_17153
