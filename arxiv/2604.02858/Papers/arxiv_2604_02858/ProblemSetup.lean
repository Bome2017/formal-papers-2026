module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.HausdorffVI
public import PaperLib.Optimization.GameTheory.ParametricVariationalInequality
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Finite-Sum Noncooperative Games and Nash Equilibrium Existence

This module formalizes the problem setup, finite-sum pseudo-gradient structure, and Nash
equilibrium existence, uniqueness, and variational characterizations for `arXiv:2604.02858v2`
(`autosam1.tex`, Section 2.1):

1. **Joint action space and metric projection**: `jointActionSet` embeds the Cartesian product of
   player action sets $\Omega = \prod_{i=1}^n \Omega_i$ into `EuclideanSpace ℝ (Fin n)`, and
   `projJoint` defines the Euclidean metric projection onto `jointActionSet Ω`, inheriting
   coordinatewise splitting, $1$-Lipschitz continuity, and firm non-expansiveness.
2. **Finite-sum costs and pseudo-gradients**: `avgCost` models the sample-average objective
   $f_i(x) = \frac{1}{m} \sum_{\ell=1}^m f_i(x; \ell)$, `unilateralCost` isolates player $i$'s
   unilateral action slice $u \mapsto f_i(u, x_{-i}; \ell)$, `partialGrad` defines the unilateral
   partial derivative $\nabla_{x_i} f_i(x; \ell)$, `compPseudoGrad` assembles the permuted
   component pseudo-gradient $\nabla F_q(x)$, and `pseudoGrad` assembles the full pseudo-gradient
   $\nabla F(x)$. We prove the permutation sum identity
   $\sum_{\ell} \nabla F_{\pi_\ell}(x) = m \nabla F(x)$ and the uniform component bound
   $\|\nabla F_q(x)\|^2 \le n G^2$.
3. **Nash equilibrium existence, uniqueness, and stationarity**: expressing cost-minimization
   Nash equilibrium directly via `GameTheory.IsNashEquilibriumOn` on `-avgCost f` under
   unilateral convexity and differentiability, continuity of `partialGrad f i ℓ`, and strong
   monotonicity of `pseudoGrad f` on `jointActionSet Ω`, we establish
   `existsUnique_nashEquilibrium`, the Stampacchia variational inequality equivalence
   `isNashEquilibriumOn_neg_avgCost_iff_vi`, the projected fixed-point characterization
   `isNashEquilibriumOn_neg_avgCost_iff_projJoint_eq`, and interior vanishing
   `pseudoGrad_eq_zero_of_mem_interior`.

## Main declarations

- `Papers.arxiv_2604_02858.jointActionSet`, `Papers.arxiv_2604_02858.projJoint`,
  `Papers.arxiv_2604_02858.projJoint_apply`,
  `Papers.arxiv_2604_02858.lipschitzWith_one_projJoint`,
  `Papers.arxiv_2604_02858.norm_projJoint_sub_sq_le_inner`: joint feasible set and Euclidean
  projection.
- `Papers.arxiv_2604_02858.avgCost`, `Papers.arxiv_2604_02858.unilateralCost`,
  `Papers.arxiv_2604_02858.partialGrad`, `Papers.arxiv_2604_02858.compPseudoGrad`,
  `Papers.arxiv_2604_02858.pseudoGrad`,
  `Papers.arxiv_2604_02858.sum_compPseudoGrad_perm_eq_nsmul`,
  `Papers.arxiv_2604_02858.norm_compPseudoGrad_sq_le`: finite-sum objectives and component/full
  pseudo-gradients.
- `Papers.arxiv_2604_02858.isNashEquilibriumOn_neg_avgCost_iff_vi`,
  `Papers.arxiv_2604_02858.isNashEquilibriumOn_neg_avgCost_iff_projJoint_eq`,
  `Papers.arxiv_2604_02858.existsUnique_nashEquilibrium`,
  `Papers.arxiv_2604_02858.pseudoGrad_eq_zero_of_mem_interior`: Nash equilibrium existence,
  uniqueness, variational reformulations, and interior stationarity.

## Source correspondence

Anchored to `autosam1.tex` (`arXiv:2604.02858v2`):

- `\label{problem}` (Section 2.1): `avgCost`, `unilateralCost` (with cost-minimization Nash
  equilibrium expressed directly via `GameTheory.IsNashEquilibriumOn` on `-avgCost f`).
- `\label{set}` (Assumption 1, Section 2.1): `jointActionSet`, `projJoint` and permanence/projection
  lemmas.
- `\label{fi}` and `\label{mapping}` (Assumptions 2–3, Section 2.1): `partialGrad`,
  `compPseudoGrad`, `pseudoGrad`, `sum_compPseudoGrad_perm_eq_nsmul`,
  `norm_compPseudoGrad_sq_le`, `isNashEquilibriumOn_neg_avgCost_iff_vi`,
  `isNashEquilibriumOn_neg_avgCost_iff_projJoint_eq`, `existsUnique_nashEquilibrium`,
  `pseudoGrad_eq_zero_of_mem_interior`.

## Source formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_02858

open Filter Set Topology

/-! ### Joint Action Space and Metric Projection -/

section JointActionSpace

/-- Joint feasible strategy set $\Omega = \prod_{i=1}^n \Omega_i$ embedded in
`EuclideanSpace ℝ (Fin n)`. -/
def jointActionSet {n : ℕ} (Ω : Fin n → Set ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  GameTheory.piLpStrategySet Ω

/-- Definitional equality for `jointActionSet`. -/
theorem jointActionSet_def {n : ℕ} (Ω : Fin n → Set ℝ) :
    jointActionSet Ω = GameTheory.piLpStrategySet Ω :=
  rfl

/-- Coordinatewise membership characterization for `jointActionSet`. -/
@[simp, grind =]
theorem mem_jointActionSet_iff {n : ℕ} {Ω : Fin n → Set ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ jointActionSet Ω ↔ ∀ i, x i ∈ Ω i :=
  GameTheory.mem_piLpStrategySet_iff

/-- Nonemptiness of `jointActionSet Ω` from coordinatewise nonemptiness. -/
theorem nonempty_jointActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty) :
    (jointActionSet Ω).Nonempty :=
  GameTheory.nonempty_piLpStrategySet hne

/-- Convexity of `jointActionSet Ω` from coordinatewise convexity. -/
theorem convex_jointActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hconv : ∀ i, Convex ℝ (Ω i)) :
    Convex ℝ (jointActionSet Ω) :=
  GameTheory.convex_piLpStrategySet hconv

/-- Closedness of `jointActionSet Ω` from coordinatewise closedness. -/
theorem isClosed_jointActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsClosed (jointActionSet Ω) :=
  GameTheory.isClosed_piLpStrategySet hclosed

/-- Completeness of `jointActionSet Ω` from coordinatewise closedness. -/
theorem isComplete_jointActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hclosed : ∀ i, IsClosed (Ω i)) :
    IsComplete (jointActionSet Ω) :=
  GameTheory.isComplete_piLpStrategySet hclosed

/-- Compactness of `jointActionSet Ω` from coordinatewise compactness. -/
theorem isCompact_jointActionSet {n : ℕ} {Ω : Fin n → Set ℝ} (hcomp : ∀ i, IsCompact (Ω i)) :
    IsCompact (jointActionSet Ω) :=
  GameTheory.isCompact_piLpStrategySet hcomp

/-- Euclidean metric projection $\mathbb{P}_\Omega(x)$ onto the nonempty compact convex joint
action set `jointActionSet Ω`. -/
noncomputable def projJoint {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  GameTheory.hilbertProjection (jointActionSet Ω) (nonempty_jointActionSet hne)
    (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv) x

/-- Definitional equality for `projJoint`. -/
theorem projJoint_def {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i)) (x : EuclideanSpace ℝ (Fin n)) :
    projJoint Ω hne hcomp hconv x =
      GameTheory.hilbertProjection (jointActionSet Ω) (nonempty_jointActionSet hne)
        (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv) x :=
  rfl

/-- Every projected point `projJoint Ω hne hcomp hconv x` belongs to `jointActionSet Ω`. -/
theorem projJoint_mem {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i)) (x : EuclideanSpace ℝ (Fin n)) :
    projJoint Ω hne hcomp hconv x ∈ jointActionSet Ω :=
  GameTheory.hilbertProjection_mem (jointActionSet Ω) (nonempty_jointActionSet hne)
    (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv) x

/-- Coordinatewise splitting of `projJoint` into the individual scalar projections onto `Ω i`. -/
@[simp, grind =]
theorem projJoint_apply {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projJoint Ω hne hcomp hconv x i =
      GameTheory.hilbertProjection (Ω i) (hne i) (hcomp i).isComplete (hconv i) (x i) :=
  GameTheory.hilbertProjection_piLpStrategySet_apply_of_isComplete hne
    (fun j ↦ (hcomp j).isComplete) hconv x i

/-- Non-expansiveness ($1$-Lipschitz continuity) of `projJoint`. -/
theorem lipschitzWith_one_projJoint {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i)) :
    LipschitzWith 1 (projJoint Ω hne hcomp hconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection (jointActionSet Ω) (nonempty_jointActionSet hne)
    (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv)

/-- Firm non-expansiveness of `projJoint`:
$\|\mathbb{P}_\Omega(x) - \mathbb{P}_\Omega(y)\|^2 \le
\langle x - y, \mathbb{P}_\Omega(x) - \mathbb{P}_\Omega(y) \rangle$. -/
theorem norm_projJoint_sub_sq_le_inner {n : ℕ} (Ω : Fin n → Set ℝ)
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i))
    (hconv : ∀ i, Convex ℝ (Ω i)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖projJoint Ω hne hcomp hconv x - projJoint Ω hne hcomp hconv y‖ ^ 2 ≤
      inner ℝ (x - y) (projJoint Ω hne hcomp hconv x - projJoint Ω hne hcomp hconv y) :=
  GameTheory.norm_hilbertProjection_sub_sq_le_inner (nonempty_jointActionSet hne)
    (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv) x y

/-- Projection onto `jointActionSet Ω` fixes every feasible point `x ∈ jointActionSet Ω`. -/
theorem projJoint_eq_self {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty)
    (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointActionSet Ω) :
    projJoint Ω hne hcomp hconv x = x := by
  rw [projJoint_def]
  exact GameTheory.hilbertProjection_eq_self (nonempty_jointActionSet hne)
    (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv) hx

/-- Metric projection minimizes Euclidean distance over `jointActionSet Ω`:
`‖x - projJoint Ω hne hcomp hconv x‖ ≤ ‖x - y‖` for every `y ∈ jointActionSet Ω`. -/
theorem norm_sub_projJoint_le {n : ℕ} {Ω : Fin n → Set ℝ} (hne : ∀ i, (Ω i).Nonempty)
    (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    (x : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ jointActionSet Ω) :
    ‖x - projJoint Ω hne hcomp hconv x‖ ≤ ‖x - y‖ := by
  set p := projJoint Ω hne hcomp hconv x
  rcases eq_or_ne x p with hxp | hxp
  · rw [← hxp, sub_self, norm_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    have hinner := GameTheory.inner_hilbertProjection_le_zero (nonempty_jointActionSet hne)
      (isComplete_jointActionSet fun i ↦ (hcomp i).isClosed) (convex_jointActionSet hconv) x hy
    change inner ℝ (x - p) (y - p) ≤ 0 at hinner
    have hsq : ‖x - p‖ * ‖x - p‖ ≤ ‖x - p‖ * ‖x - y‖ := by
      calc ‖x - p‖ * ‖x - p‖ = inner ℝ (x - p) (x - p) := (real_inner_self_eq_norm_mul_norm _).symm
        _ = inner ℝ (x - p) (x - y) + inner ℝ (x - p) (y - p) := by
            rw [← inner_add_right, show (x - y) + (y - p) = x - p by abel]
        _ ≤ inner ℝ (x - p) (x - y) := by linarith
        _ ≤ ‖x - p‖ * ‖x - y‖ := real_inner_le_norm _ _
    exact le_of_mul_le_mul_left hsq hpos

/-- Squared distance to any point `xStar` is uniformly bounded on a compact
`jointActionSet Ω`. -/
theorem norm_sub_sq_le_of_mem_jointActionSet {n : ℕ} {Ω : Fin n → Set ℝ}
    (hcomp : ∀ i, IsCompact (Ω i)) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ B : ℝ, ∀ y ∈ jointActionSet Ω, ‖y - xStar‖ ^ 2 ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_jointActionSet hcomp).exists_bound_of_continuousOn
    (by fun_prop : ContinuousOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - xStar‖ ^ 2)
      (jointActionSet Ω))
  exact ⟨max B 0, fun y hy ↦
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hB y hy))).trans (le_max_left B 0)⟩

end JointActionSpace

/-! ### Finite-Sum Costs and Pseudo-Gradients -/

section FiniteSumPseudoGradient

/-- Sample-average objective $f_i(x) = \frac{1}{m} \sum_{\ell=1}^m f_i(x; \ell)$ of player $i$. -/
noncomputable def avgCost {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ ℓ : Fin m, f i ℓ x

/-- Definitional equality for `avgCost`. -/
theorem avgCost_def {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    avgCost f i x = (m : ℝ)⁻¹ * ∑ ℓ : Fin m, f i ℓ x :=
  rfl

/-- Evaluation formula for `avgCost`. -/
@[simp, grind =]
theorem avgCost_apply {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    avgCost f i x = (m : ℝ)⁻¹ * ∑ ℓ : Fin m, f i ℓ x :=
  rfl

/-- Unilateral action slice $u \mapsto f_i(u, x_{-i}; \ell)$ of component $\ell$ for player $i$. -/
def unilateralCost {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) (u : ℝ) : ℝ :=
  f i ℓ (Function.update x i u)

/-- Definitional equality for `unilateralCost`. -/
theorem unilateralCost_def {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) (u : ℝ) :
    unilateralCost f i ℓ x u = f i ℓ (Function.update x i u) :=
  rfl

/-- Evaluation formula for `unilateralCost`. -/
@[simp, grind =]
theorem unilateralCost_apply {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (ℓ : Fin m) (x : Fin n → ℝ) (u : ℝ) :
    unilateralCost f i ℓ x u = f i ℓ (Function.update x i u) :=
  rfl

/-- Unilateral partial derivative $\nabla_{x_i} f_i(x; \ell)$ of component $\ell$ with respect
to player $i$'s action. -/
noncomputable def partialGrad {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (ℓ : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (unilateralCost f i ℓ (WithLp.ofLp x)) (x i)

/-- Definitional equality for `partialGrad`. -/
theorem partialGrad_def {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (ℓ : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    partialGrad f i ℓ x = deriv (unilateralCost f i ℓ (WithLp.ofLp x)) (x i) :=
  rfl

/-- Evaluation formula for `partialGrad`. -/
@[simp, grind =]
theorem partialGrad_apply {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (i : Fin n) (ℓ : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    partialGrad f i ℓ x = deriv (unilateralCost f i ℓ (WithLp.ofLp x)) (x i) :=
  rfl

/-- Component pseudo-gradient $\nabla F_q(x) = (\nabla_{x_i} f_i(x; q_i))_{i=1}^n$ indexed by a
tuple of component selections `q : Fin n → Fin m`. -/
noncomputable def compPseudoGrad {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (q : Fin n → Fin m) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ partialGrad f i (q i) x)

/-- Definitional equality for `compPseudoGrad`. -/
theorem compPseudoGrad_def {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (q : Fin n → Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    compPseudoGrad f q x = WithLp.toLp 2 (fun i ↦ partialGrad f i (q i) x) :=
  rfl

/-- Coordinatewise evaluation of `compPseudoGrad`. -/
@[simp, grind =]
theorem compPseudoGrad_apply {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (q : Fin n → Fin m) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    compPseudoGrad f q x i = partialGrad f i (q i) x :=
  rfl

/-- Full game pseudo-gradient $\nabla F(x) = \bigl(\frac{1}{m} \sum_{\ell=1}^m \nabla_{x_i}
f_i(x; \ell)\bigr)_{i=1}^n$. -/
noncomputable def pseudoGrad {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (m : ℝ)⁻¹ * ∑ ℓ : Fin m, partialGrad f i ℓ x)

/-- Definitional equality for `pseudoGrad`. -/
theorem pseudoGrad_def {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pseudoGrad f x = WithLp.toLp 2 (fun i ↦ (m : ℝ)⁻¹ * ∑ ℓ : Fin m, partialGrad f i ℓ x) :=
  rfl

/-- Coordinatewise evaluation of `pseudoGrad`. -/
@[simp, grind =]
theorem pseudoGrad_apply {n m : ℕ} (f : Fin n → Fin m → (Fin n → ℝ) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    pseudoGrad f x i = (m : ℝ)⁻¹ * ∑ ℓ : Fin m, partialGrad f i ℓ x :=
  rfl

private lemma hasDerivAt_avgCost_unilateral {n m : ℕ}
    (f : Fin n → Fin m → (Fin n → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n)
    (hdiff : ∀ ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp x)) (x i)) :
    HasDerivAt (fun u ↦ avgCost f i (Function.update (WithLp.ofLp x) i u))
      (pseudoGrad f x i) (x i) := by
  have hsum : HasDerivAt
      (fun u ↦ ∑ ℓ : Fin m, unilateralCost f i ℓ (WithLp.ofLp x) u)
      (∑ ℓ : Fin m, partialGrad f i ℓ x) (x i) := by
    have hsum' := HasDerivAt.sum (u := Finset.univ)
      (A := fun ℓ u ↦ unilateralCost f i ℓ (WithLp.ofLp x) u)
      (A' := fun ℓ ↦ partialGrad f i ℓ x) fun ℓ _ ↦ (hdiff ℓ).hasDerivAt
    convert hsum' using 1
    ext u
    simp only [Finset.sum_apply]
  have hfun : (fun u ↦ avgCost f i (Function.update (WithLp.ofLp x) i u)) =
      fun u ↦ (m : ℝ)⁻¹ * ∑ ℓ : Fin m, unilateralCost f i ℓ (WithLp.ofLp x) u := by
    ext u
    simp only [avgCost_apply, unilateralCost_apply]
  rw [hfun, pseudoGrad_apply]
  exact hsum.const_mul (m : ℝ)⁻¹

/-- Summing component pseudo-gradients over one full epoch of independent permutations
$\pi^1, \dots, \pi^n \in S_m$ yields $m \cdot \nabla F(x)$. -/
theorem sum_compPseudoGrad_perm_eq_nsmul {n m : ℕ} (hm : 0 < m)
    (f : Fin n → Fin m → (Fin n → ℝ) → ℝ) (π : Fin n → Equiv.Perm (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ ℓ : Fin m, compPseudoGrad f (fun i ↦ π i ℓ) x = (m : ℝ) • pseudoGrad f x := by
  ext i
  change WithLp.ofLp (∑ ℓ : Fin m, compPseudoGrad f (fun i ↦ π i ℓ) x) i =
    (m : ℝ) * pseudoGrad f x i
  rw [WithLp.ofLp_sum, Finset.sum_apply, pseudoGrad_apply]
  simp only [compPseudoGrad_apply]
  rw [Equiv.sum_comp (π i) (fun q ↦ partialGrad f i q x),
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- If every component partial gradient is bounded in absolute value by `G` on `jointActionSet Ω`,
then every component pseudo-gradient satisfies $\|\nabla F_q(x)\|^2 \le n G^2$. -/
theorem norm_compPseudoGrad_sq_le {n m : ℕ} {Ω : Fin n → Set ℝ}
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {G : ℝ}
    (hG : ∀ i ℓ, ∀ x ∈ jointActionSet Ω, |partialGrad f i ℓ x| ≤ G)
    (q : Fin n → Fin m) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointActionSet Ω) :
    ‖compPseudoGrad f q x‖ ^ 2 ≤ (n : ℝ) * G ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin n, (compPseudoGrad f q x i) ^ 2
      ≤ ∑ _i : Fin n, G ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [compPseudoGrad_apply, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hG i (q i) x hx) 2
    _ = (n : ℝ) * G ^ 2 := by simp

/-- The full pseudo-gradient `pseudoGrad f x` equals the uniform average of constant-index
component pseudo-gradients `compPseudoGrad f (fun _ ↦ ℓ) x`. -/
theorem pseudoGrad_eq_avg_compPseudoGrad {n m : ℕ} (hm : 0 < m)
    (f : Fin n → Fin m → (Fin n → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    pseudoGrad f x = (m : ℝ)⁻¹ • ∑ ℓ : Fin m, compPseudoGrad f (fun _ ↦ ℓ) x := by
  have hsum : ∑ ℓ : Fin m, compPseudoGrad f (fun _ ↦ ℓ) x = (m : ℝ) • pseudoGrad f x :=
    sum_compPseudoGrad_perm_eq_nsmul hm f (fun _ ↦ Equiv.refl (Fin m)) x
  rw [hsum, inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne')]

/-- If every component pseudo-gradient `compPseudoGrad f q` is `L`-Lipschitz on `S`, then the
full pseudo-gradient `pseudoGrad f` is also `L`-Lipschitz on `S`. -/
theorem lipschitzOn_pseudoGrad_of_comp {n m : ℕ} (hm : 0 < m)
    {S : Set (EuclideanSpace ℝ (Fin n))} {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {L : ℝ}
    (hlip : ∀ q : Fin n → Fin m, ∀ x ∈ S, ∀ y ∈ S,
      ‖compPseudoGrad f q x - compPseudoGrad f q y‖ ≤ L * ‖x - y‖) :
    ∀ x ∈ S, ∀ y ∈ S, ‖pseudoGrad f x - pseudoGrad f y‖ ≤ L * ‖x - y‖ := by
  intro x hx y hy
  rw [pseudoGrad_eq_avg_compPseudoGrad hm, pseudoGrad_eq_avg_compPseudoGrad hm,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
  calc (m : ℝ)⁻¹ * ‖∑ ℓ : Fin m,
        (compPseudoGrad f (fun _ ↦ ℓ) x - compPseudoGrad f (fun _ ↦ ℓ) y)‖
      ≤ (m : ℝ)⁻¹ * ∑ ℓ : Fin m,
          ‖compPseudoGrad f (fun _ ↦ ℓ) x - compPseudoGrad f (fun _ ↦ ℓ) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg m))
    _ ≤ (m : ℝ)⁻¹ * ∑ _ℓ : Fin m, (L * ‖x - y‖) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_)
          (inv_nonneg.mpr (Nat.cast_nonneg m))
        exact hlip (fun _ ↦ ℓ) x hx y hy
    _ = L * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

end FiniteSumPseudoGradient

/-! ### Existence, Uniqueness, and Variational Characterization of Nash Equilibria -/

section NashEquilibrium

private lemma convexOn_avgCost_unilateral {n m : ℕ}
    {Ω : Fin n → Set ℝ} {f : Fin n → Fin m → (Fin n → ℝ) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ jointActionSet Ω)
    (hconv : ∀ i, Convex ℝ (Ω i))
    (hconv_cost : ∀ i ℓ, x ∈ jointActionSet Ω →
      ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp x))) (i : Fin n) :
    ConvexOn ℝ (Ω i) (fun u ↦ avgCost f i (Function.update (WithLp.ofLp x) i u)) := by
  have hsum : ConvexOn ℝ (Ω i) (fun u ↦ ∑ ℓ : Fin m, unilateralCost f i ℓ (WithLp.ofLp x) u) := by
    refine ⟨hconv i, fun u hu v hv a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun ℓ _ ↦ by
      simpa only [smul_eq_mul] using (hconv_cost i ℓ hx).2 hu hv ha hb hab
  have hfun : (fun u ↦ avgCost f i (Function.update (WithLp.ofLp x) i u)) =
      fun u ↦ (m : ℝ)⁻¹ • ∑ ℓ : Fin m, unilateralCost f i ℓ (WithLp.ofLp x) u := by
    ext u
    simp only [avgCost_apply, unilateralCost_apply, smul_eq_mul]
  rw [hfun]
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg m))

/-- Equivalence between cost-minimization Nash equilibria (expressed directly via
`GameTheory.IsNashEquilibriumOn` on `-avgCost f`) and Stampacchia variational inequality
solutions of `pseudoGrad f` on `jointActionSet Ω` under unilateral convexity and
differentiability. -/
theorem isNashEquilibriumOn_neg_avgCost_iff_vi {n m : ℕ} {Ω : Fin n → Set ℝ}
    (hconv : ∀ i, Convex ℝ (Ω i))
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i ℓ, x ∈ jointActionSet Ω →
      DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp x)) (x i))
    (hconv_cost : ∀ i ℓ, x ∈ jointActionSet Ω →
      ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp x))) :
    GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp x) ↔
      GameTheory.IsVariationalInequalitySol (jointActionSet Ω) (pseudoGrad f) x := by
  by_cases hx : x ∈ jointActionSet Ω
  · have hdiff_avg : ∀ i,
        DifferentiableAt ℝ (fun u ↦ avgCost f i (Function.update (WithLp.ofLp x) i u)) (x i) :=
      fun i ↦ (hasDerivAt_avgCost_unilateral f x i fun ℓ ↦ hdiff i ℓ hx).differentiableAt
    have hconv_avg := convexOn_avgCost_unilateral hx hconv hconv_cost
    have hconc_avg : ∀ i,
        ConcaveOn ℝ (Ω i) (fun u ↦ -avgCost f i (Function.update (WithLp.ofLp x) i u)) :=
      fun i ↦ (hconv_avg i).neg
    have hdiff_neg : ∀ i, DifferentiableAt ℝ
        (fun u ↦ -avgCost f i (Function.update (WithLp.ofLp x) i u)) (x i) :=
      fun i ↦ (hdiff_avg i).neg
    have hgrad_neg : ∀ i,
        gradient (fun u ↦ -avgCost f i (Function.update (WithLp.ofLp x) i u)) (x i) =
          -pseudoGrad f x i := fun i ↦
      (hasDerivAt_avgCost_unilateral f x i fun ℓ ↦ hdiff i ℓ hx).neg.hasGradientAt.gradient
    rw [GameTheory.isNashEquilibriumOn_iff, GameTheory.isVariationalInequalitySol_iff]
    have hvi_coord : ∀ i, (∀ w ∈ Ω i,
        0 ≤ inner ℝ (pseudoGrad f x) (WithLp.toLp 2 (Function.update (WithLp.ofLp x) i w) - x)) ↔
        ∀ w ∈ Ω i, 0 ≤ pseudoGrad f x i * (w - x i) := fun i ↦ by
      refine forall₂_congr fun w _ ↦ ?_
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [RCLike.inner_apply, conj_trivial, mul_comm]
      · intro j _ hji; simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    refine ⟨fun ⟨hx', hmin⟩ ↦ ⟨hx, fun y hy ↦ ?_⟩,
      fun ⟨_, hvi⟩ ↦ ⟨mem_jointActionSet_iff.mp hx, fun i u hu ↦ ?_⟩⟩
    · rw [PiLp.inner_apply]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hconc_i : ∀ u ∈ Ω i,
          -avgCost f i (Function.update (WithLp.ofLp x) i u) ≤
            -avgCost f i (Function.update (WithLp.ofLp x) i (x i)) := fun u hu ↦ by
        simpa only [Function.update_eq_self] using hmin i u hu
      have hle0 := ((GameTheory.forall_le_iff_inner_gradient_le_zero (hconc_avg i) (hx' i)
        (hdiff_neg i)).mp hconc_i) (y i) (mem_jointActionSet_iff.mp hy i)
      rw [hgrad_neg i, RCLike.inner_apply, conj_trivial] at hle0
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      linarith
    · have hle_neg : ∀ w ∈ Ω i,
          inner ℝ (gradient (fun t ↦ -avgCost f i (Function.update (WithLp.ofLp x) i t)) (x i))
            (w - x i) ≤ 0 := by
        intro w hw
        have hpos := (hvi_coord i).mp (fun z hz ↦ hvi _ (by
          simpa [mem_jointActionSet_iff] using fun j ↦ by
            by_cases hji : j = i
            · subst hji; simpa using hz
            · simpa [hji] using mem_jointActionSet_iff.mp hx j)) w hw
        rw [hgrad_neg i, RCLike.inner_apply, conj_trivial]
        linarith
      have hconc_i := (GameTheory.forall_le_iff_inner_gradient_le_zero (hconc_avg i)
        (mem_jointActionSet_iff.mp hx i) (hdiff_neg i)).mpr hle_neg u hu
      simpa only [Function.update_eq_self] using hconc_i
  · refine ⟨fun hnash ↦ absurd ?_ hx, fun hvi ↦ absurd hvi.mem hx⟩
    exact mem_jointActionSet_iff.mpr (GameTheory.isNashEquilibriumOn_iff.mp hnash).1

/-- Fixed-point projection characterization of cost-minimization Nash equilibria (expressed via
`GameTheory.IsNashEquilibriumOn` on `-avgCost f`): for any step size $\gamma > 0$, `x` is a
Nash equilibrium of the finite-sum game if and only if
$\mathbb{P}_\Omega(x - \gamma \nabla F(x)) = x$. -/
theorem isNashEquilibriumOn_neg_avgCost_iff_projJoint_eq {n m : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {γ : ℝ} (hγ : 0 < γ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hdiff : ∀ i ℓ, x ∈ jointActionSet Ω →
      DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp x)) (x i))
    (hconv_cost : ∀ i ℓ, x ∈ jointActionSet Ω →
      ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp x))) :
    GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp x) ↔
      projJoint Ω hne hcomp hconv (x - γ • pseudoGrad f x) = x := by
  rw [isNashEquilibriumOn_neg_avgCost_iff_vi hconv hdiff hconv_cost, projJoint_def]
  exact GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq _ _ _ hγ

/-- Continuity of the full pseudo-gradient `pseudoGrad f` on `jointActionSet Ω` from continuity of
each component partial gradient `partialGrad f i ℓ` on `jointActionSet Ω`. -/
theorem continuousOn_pseudoGrad {n m : ℕ} {Ω : Fin n → Set ℝ}
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ}
    (hcont : ∀ i ℓ, ContinuousOn (partialGrad f i ℓ) (jointActionSet Ω)) :
    ContinuousOn (pseudoGrad f) (jointActionSet Ω) := by
  have hsum_cont (i : Fin n) : ContinuousOn (∑ ℓ : Fin m, partialGrad f i ℓ) (jointActionSet Ω) :=
    Finset.sum_induction (fun ℓ ↦ partialGrad f i ℓ)
      (fun g ↦ ContinuousOn g (jointActionSet Ω))
      (fun _ _ ha hb ↦ ha.add hb) continuousOn_const (fun ℓ _ ↦ hcont i ℓ)
  have hpi : ContinuousOn (fun x (i : Fin n) ↦ (m : ℝ)⁻¹ * ∑ ℓ : Fin m, partialGrad f i ℓ x)
      (jointActionSet Ω) :=
    continuousOn_pi.mpr fun i ↦
      continuousOn_const.mul ((hsum_cont i).congr fun y _ ↦ (Finset.sum_apply y Finset.univ _).symm)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_continuousOn hpi

/-- Existence and uniqueness of the constrained Nash equilibrium $x_\star \in \Omega$ under
Assumptions 1–3 (unilateral convexity and differentiability, continuity of component partial
gradients, and $\mu_F$-strong monotonicity of `pseudoGrad f` on `jointActionSet Ω`). -/
theorem existsUnique_nashEquilibrium {n m : ℕ} {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ}
    (hdiff : ∀ i ℓ, ∀ x ∈ jointActionSet Ω,
      DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp x)) (x i))
    (hconv_cost : ∀ i ℓ, ∀ x ∈ jointActionSet Ω,
      ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp x)))
    (hcont : ∀ i ℓ, ContinuousOn (partialGrad f i ℓ) (jointActionSet Ω))
    {μ_F : ℝ} (hμ_F : 0 < μ_F)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) μ_F (pseudoGrad f)) :
    ∃! xStar : EuclideanSpace ℝ (Fin n),
      GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar) := by
  obtain ⟨xStar, hxStar⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_jointActionSet hne) (isCompact_jointActionSet hcomp) (convex_jointActionSet hconv)
    (continuousOn_pseudoGrad hcont)
  have hstrict := hstrong.isStrictlyMonotoneOperatorOn hμ_F
  refine ⟨xStar,
    (isNashEquilibriumOn_neg_avgCost_iff_vi hconv (fun i ℓ hx ↦ hdiff i ℓ xStar hx)
      (fun i ℓ hx ↦ hconv_cost i ℓ xStar hx)).mpr hxStar,
    fun y hy ↦ GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
      hstrict ((isNashEquilibriumOn_neg_avgCost_iff_vi hconv (fun i ℓ hy' ↦ hdiff i ℓ y hy')
        (fun i ℓ hy' ↦ hconv_cost i ℓ y hy')).mp hy) hxStar⟩

/-- If a Nash equilibrium `xStar` lies in the topological interior of `jointActionSet Ω` and
every unilateral component cost is differentiable at `xStar`, then `pseudoGrad f xStar = 0`. -/
theorem pseudoGrad_eq_zero_of_mem_interior {n m : ℕ} {Ω : Fin n → Set ℝ}
    {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hx_int : xStar ∈ interior (jointActionSet Ω))
    (hnash : GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar))
    (hdiff : ∀ i ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp xStar)) (xStar i)) :
    pseudoGrad f xStar = 0 := by
  ext i
  rw [PiLp.zero_apply]
  let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun u ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp xStar) i u)
  have hφ_cont : Continuous φ := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
    by_cases hji : j = i
    · subst hji
      simp_rw [Function.update_self]
      exact continuous_id
    · simp_rw [Function.update_of_ne hji]
      exact continuous_const
  have hφ_at : φ (xStar i) = xStar := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [φ]
    · simp [φ, hji]
  have hnhds_int : interior (jointActionSet Ω) ∈ 𝓝 (φ (xStar i)) := by
    rw [hφ_at]
    exact isOpen_interior.mem_nhds hx_int
  have hΩ_nhds : Ω i ∈ 𝓝 (xStar i) := by
    refine Filter.mem_of_superset (hφ_cont.continuousAt.preimage_mem_nhds hnhds_int) fun u hu ↦ ?_
    have hmem := mem_jointActionSet_iff.mp (interior_subset hu) i
    simpa [φ] using hmem
  have hlocal : IsLocalMin
      (fun u ↦ avgCost f i (Function.update (WithLp.ofLp xStar) i u)) (xStar i) := by
    refine Filter.eventually_of_mem hΩ_nhds fun u hu ↦ ?_
    have hopt := (GameTheory.isNashEquilibriumOn_iff.mp hnash).2 i u hu
    simpa only [Function.update_eq_self, neg_le_neg_iff] using hopt
  exact hlocal.hasDerivAt_eq_zero (hasDerivAt_avgCost_unilateral f xStar i (hdiff i))

end NashEquilibrium

/-! ### Shared Recursion and Lipschitz Continuity Helpers -/

section SharedHelpers

/-- Equivalence between `m`-step bounded `Nat.rec` and `Fin.foldl m`. -/
theorem rec_fin_eq_foldl {E : Type*} : ∀ (m : ℕ) (step : E → Fin m → E) (x : E),
    @Nat.rec (fun _ : ℕ ↦ E) x (fun j st ↦ if h : j < m then step st ⟨j, h⟩ else st) m =
      Fin.foldl m step x
  | 0, _, _ => rfl
  | m + 1, step, x => by
    rw [Fin.foldl_succ]
    have hshift : ∀ r ≤ m, @Nat.rec (fun _ : ℕ ↦ E) x
          (fun j st ↦ if h : j < m + 1 then step st ⟨j, h⟩ else st) (r + 1) =
        @Nat.rec (fun _ : ℕ ↦ E) (step x 0)
          (fun j st ↦ if h : j < m then step st ⟨j + 1, Nat.succ_lt_succ h⟩ else st) r := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr_succ; have hr : r < m := Nat.lt_of_succ_le hr_succ
        simp only [Nat.succ_lt_succ hr, hr, ↓reduceDIte, ih hr.le]
    rw [hshift m le_rfl]; exact rec_fin_eq_foldl m (fun st i ↦ step st i.succ) (step x 0)

/-- Joint `L`-Lipschitz continuity on `S ⊆ EuclideanSpace ℝ (Fin n)` implies continuity on `S`. -/
theorem continuousOn_of_lipschitzOn {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hg : ∀ x ∈ S, ∀ z ∈ S, |g x - g z| ≤ L * ‖x - z‖) : ContinuousOn g S := by
  rw [Metric.continuousOn_iff]; intro x hx ε hε
  refine ⟨ε / (L + 1), div_pos hε (by linarith), fun z hz hzx ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hzx
  calc |g z - g x| ≤ L * ‖z - x‖ := hg z hz x hx
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hzx.le hL
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < L + 1)]; nlinarith

end SharedHelpers

end Papers.arxiv_2604_02858
