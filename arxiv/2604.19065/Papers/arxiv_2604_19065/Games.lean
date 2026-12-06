module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Siddharth Chandak, Ramanan Tamizholi, and Nicholas Bambos, "Last-Iterate Guarantees for Learning in
Co-coercive Games", arXiv:2604.19065 (v1), https://arxiv.org/abs/2604.19065v1. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Co-coercive Games, Nash Equilibria, and Motivating Examples (Section II)

This module formalizes Section II (lines 179–273) and the Lipschitz bound (Eq. (7),
lines 688–693) of Chandak, Tamizholi, and Bambos, *Last-Iterate Guarantees for Learning in
Co-coercive Games* (arXiv:2604.19065v1):

1. **Continuous games, action profiles, and game gradient operators** (Definition 1,
   lines 180–186): individual player action space `ActionSpace d := EuclideanSpace ℝ (Fin d)`,
   joint profile space `ProfileSpace N d := PiLp 2 (fun _ : Fin N ↦ ActionSpace d)`, individual
   partial utility gradient `playerGrad`, joint game gradient operator `gameGrad`, and the
   bundled $C^1$ game structure `ContinuousGame N d`.
2. **Co-coercive game gradient operators** (Definition 2, lines 187–191, and Eq. (7),
   lines 688–693): `IsCocoerciveGameOp lam v`, equivalence with
   $\lambda$-co-coercivity of $-v$ (`isCocoerciveGameOp_iff_isCocoercive_neg`), and
   $(1/\lambda)$-Lipschitz continuity (`IsCocoerciveGameOp.norm_sub_le`,
   `IsCocoerciveGameOp.lipschitzWith`, `IsCocoerciveGameOp.continuous`).
3. **Nash equilibria and first-order characterization** (Definition 3 and Assumption 1,
   lines 192–199): the critical equilibrium set
   `nashEqSet v := {x | v x = 0}`, closedness and convexity of `nashEqSet v` under
   co-coercivity, and equivalence between pure Nash equilibria (`IsNashEquilibrium`) and
   `nashEqSet (gameGrad u)` via unilateral slice concavity
   (`concaveOn_slice_of_isCocoerciveGameOp`,
   `isNashEquilibrium_iff_mem_nashEqSet_of_isCocoerciveGameOp`,
   `ContinuousGame.concaveOn_slice`,
   `ContinuousGame.isNashEquilibrium_iff_mem_nashEqSet`).
4. **Quadratic games with negative semidefinite interaction matrix** (Section II-A.1,
   lines 204–237): general $N$-player scalar-action quadratic utilities `quadUtility Q` and linear
   gradient operator `quadGrad Q`, $(1/\mu)$-co-coercivity for symmetric negative semidefinite $Q$
   with eigenvalues in $[-\mu, 0]$ (`norm_quadGrad_sq_le_of_isHermitian`,
   `isCocoerciveGameOp_quadGrad`), and the concrete two-player non-separable quadratic game
   (`twoPlayerQuadMatrix`, `twoPlayerUtility1`, `twoPlayerUtility2`) with eigenvalues $-2$ and $0$,
   $(1/2)$-co-coercivity, failure of strong monotonicity for all $m > 0$, and infinite diagonal
   Nash equilibrium set $\{x \in \mathbb{R}^2 \mid x_0 + x_1 = 0\}$.
5. **Potential games with concave and smooth potential** (Section II-A.2, lines 239–273): general
   $(1/L)$-co-coercivity of $L$-smooth concave potential games via the Baillon–Haddad theorem
   (`isCocoerciveGameOp_iff_concave_potential`, `isCocoerciveGameOp_of_concave_potential`), and the
   $N$-player concave aggregate game (`aggregateUtility`, `aggregatePotential`, `aggregateGrad`,
   `aggregateContinuousGame`) with $(\gamma N)$-smooth concave potential, $(1/(\gamma N))$
   co-coercivity, and nonempty affine Nash equilibrium set
   $\{\mathbf{x} \in \mathbb{R}^{Nd} \mid \sum_{n=1}^N x_n = \gamma^{-1} \phi\}$.

## Main declarations

- `Papers.arxiv_2604_19065.ActionSpace`, `Papers.arxiv_2604_19065.ProfileSpace`,
  `Papers.arxiv_2604_19065.updateProfile`
- `Papers.arxiv_2604_19065.playerGrad`, `Papers.arxiv_2604_19065.gameGrad`,
  `Papers.arxiv_2604_19065.ContinuousGame`
- `Papers.arxiv_2604_19065.IsCocoerciveGameOp`,
  `Papers.arxiv_2604_19065.isCocoerciveGameOp_iff_isCocoercive_neg`,
  `Papers.arxiv_2604_19065.IsCocoerciveGameOp.norm_sub_le`,
  `Papers.arxiv_2604_19065.IsCocoerciveGameOp.lipschitzWith`,
  `Papers.arxiv_2604_19065.IsCocoerciveGameOp.continuous`
- `Papers.arxiv_2604_19065.nashEqSet`,
  `Papers.arxiv_2604_19065.IsCocoerciveGameOp.isClosed_nashEqSet`,
  `Papers.arxiv_2604_19065.IsCocoerciveGameOp.convex_nashEqSet`,
  `Papers.arxiv_2604_19065.IsNashEquilibrium`,
  `Papers.arxiv_2604_19065.mem_nashEqSet_of_isNashEquilibrium`,
  `Papers.arxiv_2604_19065.hasGradientAt_update_of_differentiable`,
  `Papers.arxiv_2604_19065.concaveOn_slice_of_isCocoerciveGameOp`,
  `Papers.arxiv_2604_19065.isNashEquilibrium_iff_mem_nashEqSet_of_isCocoerciveGameOp`,
  `Papers.arxiv_2604_19065.ContinuousGame.hasGradientAt_update`,
  `Papers.arxiv_2604_19065.ContinuousGame.concaveOn_slice`,
  `Papers.arxiv_2604_19065.ContinuousGame.isNashEquilibrium_iff_mem_nashEqSet`
- `Papers.arxiv_2604_19065.quadUtility`, `Papers.arxiv_2604_19065.quadGrad`,
  `Papers.arxiv_2604_19065.hasDerivAt_quadUtility_update`,
  `Papers.arxiv_2604_19065.deriv_quadUtility_update`,
  `Papers.arxiv_2604_19065.norm_quadGrad_sq_le_of_isHermitian`,
  `Papers.arxiv_2604_19065.isCocoerciveGameOp_quadGrad`,
  `Papers.arxiv_2604_19065.isCocoerciveGameOp_quadGrad_minEigenvalue`,
  `Papers.arxiv_2604_19065.twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.twoPlayerUtility1`, `Papers.arxiv_2604_19065.twoPlayerUtility2`,
  `Papers.arxiv_2604_19065.isCocoerciveGameOp_twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.not_isStronglyMonotoneOperator_neg_quadGrad_twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.nashEqSet_twoPlayerQuadMatrix`,
  `Papers.arxiv_2604_19065.infinite_nashEqSet_twoPlayerQuadMatrix`
- `Papers.arxiv_2604_19065.isCocoerciveGameOp_iff_concave_potential`,
  `Papers.arxiv_2604_19065.isCocoerciveGameOp_of_concave_potential`,
  `Papers.arxiv_2604_19065.aggregateUtility`,
  `Papers.arxiv_2604_19065.aggregatePotential`, `Papers.arxiv_2604_19065.aggregateGrad`,
  `Papers.arxiv_2604_19065.playerGrad_aggregateUtility`,
  `Papers.arxiv_2604_19065.gameGrad_aggregateUtility`,
  `Papers.arxiv_2604_19065.hasFDerivAt_aggregatePotential`,
  `Papers.arxiv_2604_19065.concaveOn_aggregatePotential`,
  `Papers.arxiv_2604_19065.norm_aggregateGrad_sub_le`,
  `Papers.arxiv_2604_19065.isCocoerciveGameOp_aggregateGrad`,
  `Papers.arxiv_2604_19065.nashEqSet_aggregateGrad`,
  `Papers.arxiv_2604_19065.nonempty_nashEqSet_aggregateGrad`,
  `Papers.arxiv_2604_19065.aggregateContinuousGame`

## Source correspondence

- Section II (lines 179–273):
  - Definition 1 (lines 180–186): `ActionSpace`, `ProfileSpace`, `playerGrad`, `gameGrad`,
    `ContinuousGame`.
  - Definition 2 (lines 187–191) and Eq. (7) (lines 688–693):
    `IsCocoerciveGameOp`, `isCocoerciveGameOp_iff_isCocoercive_neg`,
    `IsCocoerciveGameOp.norm_sub_le`, `IsCocoerciveGameOp.lipschitzWith`.
  - Definition 3 & Assumption 1 (lines 192–199): `nashEqSet`,
    `IsNashEquilibrium`, `mem_nashEqSet_of_isNashEquilibrium`,
    `concaveOn_slice_of_isCocoerciveGameOp`,
    `isNashEquilibrium_iff_mem_nashEqSet_of_isCocoerciveGameOp`,
    `ContinuousGame.concaveOn_slice`, `ContinuousGame.isNashEquilibrium_iff_mem_nashEqSet`.
  - Section II-A.1 (lines 204–237): `quadUtility`, `quadGrad`, `hasDerivAt_quadUtility_update`,
    `norm_quadGrad_sq_le_of_isHermitian`, `isCocoerciveGameOp_quadGrad`,
    `isCocoerciveGameOp_quadGrad_minEigenvalue`, `twoPlayerQuadMatrix`,
    `twoPlayerUtility1`, `twoPlayerUtility2`, `quadGrad_twoPlayerEigenvectorNegTwo`,
    `quadGrad_twoPlayerEigenvectorZero`, `isCocoerciveGameOp_twoPlayerQuadMatrix`,
    `not_isStronglyMonotoneOperator_neg_quadGrad_twoPlayerQuadMatrix`,
    `nashEqSet_twoPlayerQuadMatrix`, `infinite_nashEqSet_twoPlayerQuadMatrix`.
  - Section II-A.2 (Eqs. (1)–(2), lines 239–273):
    `isCocoerciveGameOp_of_concave_potential`, `aggregateUtility`,
    `aggregatePotential`, `aggregateGrad`, `playerGrad_aggregateUtility`,
    `gameGrad_aggregateUtility`, `hasFDerivAt_aggregatePotential`,
    `concaveOn_aggregatePotential`, `norm_aggregateGrad_sub_le`,
    `isCocoerciveGameOp_aggregateGrad`, `nashEqSet_aggregateGrad`,
    `nonempty_nashEqSet_aggregateGrad`, `aggregateContinuousGame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19065

open Set
open scoped InnerProductSpace NNReal

/-! ### Continuous Games, Action Profiles, and Game Gradient Operator (Definition 1) -/

section ContinuousGames

/-- The $d$-dimensional Euclidean action space $\mathbb{R}^d$ for an individual player
(Section II, lines 180–183). -/
@[nolint defsWithUnderscore]
abbrev ActionSpace (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- The joint action profile space $\mathcal{X} = \mathbb{R}^{Nd}$, equipped with the Euclidean
($\ell^2$) inner product and norm across $N$ players each choosing an action in `ActionSpace d`
(Section II, Definition 1, lines 180–183). -/
@[nolint defsWithUnderscore]
abbrev ProfileSpace (N d : ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ ActionSpace d)

/-- Update player `n`'s action in joint profile `x : ProfileSpace N d` to `x_n : ActionSpace d`,
representing $(x_n, \mathbf{x}_{-n}) \in \mathcal{X}$. -/
@[expose, nolint defsWithUnderscore]
def updateProfile {N d : ℕ} (x : ProfileSpace N d) (n : Fin N) (x_n : ActionSpace d) :
    ProfileSpace N d :=
  WithLp.toLp 2 (Function.update x.ofLp n x_n)

/-- Definitional unfolding of `updateProfile`. -/
theorem updateProfile_def {N d : ℕ} (x : ProfileSpace N d) (n : Fin N) (x_n : ActionSpace d) :
    updateProfile x n x_n = WithLp.toLp 2 (Function.update x.ofLp n x_n) :=
  rfl

/-- Evaluating `updateProfile x n x_n` at player `n` returns `x_n`. -/
@[simp, grind =]
theorem updateProfile_self {N d : ℕ} (x : ProfileSpace N d) (n : Fin N) (x_n : ActionSpace d) :
    updateProfile x n x_n n = x_n := by
  simp [updateProfile]

/-- Evaluating `updateProfile x n x_n` at player `m ≠ n` preserves `x m`. -/
@[simp, grind =]
theorem updateProfile_of_ne {N d : ℕ} (x : ProfileSpace N d) {n m : Fin N} (h : m ≠ n)
    (x_n : ActionSpace d) :
    updateProfile x n x_n m = x m := by
  simp [updateProfile, h]

/-- Updating player `n`'s coordinate with their own current action `x n` returns `x`. -/
@[simp, grind =]
theorem updateProfile_eq_self {N d : ℕ} (x : ProfileSpace N d) (n : Fin N) :
    updateProfile x n (x n) = x := by
  ext m
  rcases eq_or_ne m n with rfl | hmn
  · simp
  · simp [hmn]

/-- Re-updating the same player `n` overwrites the previous update. -/
@[simp, grind =]
theorem updateProfile_idem {N d : ℕ} (x : ProfileSpace N d) (n : Fin N) (y z : ActionSpace d) :
    updateProfile (updateProfile x n y) n z = updateProfile x n z := by
  simp [updateProfile]

/-- The individual partial gradient $v_n(\mathbf{x}) = \nabla_{x_n} u_n(\mathbf{x})$ of player $n$'s
utility function with respect to player $n$'s own action $x_n \in \mathbb{R}^d$ (Section II,
line 184). -/
@[expose, nolint defsWithUnderscore]
noncomputable def playerGrad {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (n : Fin N) (x : ProfileSpace N d) : ActionSpace d :=
  gradient (fun x_n ↦ u n (WithLp.toLp 2 (Function.update x.ofLp n x_n))) (x n)

/-- Definitional equality for `playerGrad`. -/
theorem playerGrad_def {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (n : Fin N) (x : ProfileSpace N d) :
    playerGrad u n x =
      gradient (fun x_n ↦ u n (WithLp.toLp 2 (Function.update x.ofLp n x_n))) (x n) :=
  rfl

/-- Rewriting `playerGrad` in terms of `updateProfile`. -/
theorem playerGrad_eq_gradient_updateProfile {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (n : Fin N) (x : ProfileSpace N d) :
    playerGrad u n x = gradient (fun x_n ↦ u n (updateProfile x n x_n)) (x n) :=
  rfl

/-- The game gradient operator $\mathbf{v}(\mathbf{x}) = (v_1(\mathbf{x}), \ldots, v_N(\mathbf{x}))$
concatenating all players' individual utility gradients in `ProfileSpace N d` (Section II,
line 186). -/
@[expose, nolint defsWithUnderscore]
noncomputable def gameGrad {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (x : ProfileSpace N d) : ProfileSpace N d :=
  WithLp.toLp 2 (fun n ↦ playerGrad u n x)

/-- Definitional equality for `gameGrad`. -/
theorem gameGrad_def {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (x : ProfileSpace N d) :
    gameGrad u x = WithLp.toLp 2 (fun n ↦ playerGrad u n x) :=
  rfl

/-- Coordinatewise evaluation of `gameGrad`. -/
@[simp, grind =]
theorem gameGrad_apply {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (x : ProfileSpace N d) (n : Fin N) :
    gameGrad u x n = playerGrad u n x :=
  rfl

/-- A continuous game $\mathcal{G} = (\mathcal{N}, \mathcal{X}, \{u_n\}_{n=1}^N)$ with $N$ players,
action profile space $\mathcal{X} = \mathbb{R}^{Nd}$, and continuously differentiable utility
functions $u_n : \mathcal{X} \to \mathbb{R}$ (Definition 1, lines 181–184). -/
@[ext]
structure ContinuousGame (N d : ℕ) where
  /-- Player utility functions $u_n : \mathcal{X} \to \mathbb{R}$. -/
  u : Fin N → ProfileSpace N d → ℝ
  /-- Each player's utility function $u_n$ is continuously differentiable ($C^1$). -/
  contDiff_u : ∀ n : Fin N, ContDiff ℝ 1 (u n)

attribute [nolint defsWithUnderscore] ContinuousGame.u

/-- Every utility function in a `ContinuousGame` is everywhere Fréchet differentiable. -/
theorem ContinuousGame.differentiable_u {N d : ℕ} (G : ContinuousGame N d) (n : Fin N) :
    Differentiable ℝ (G.u n) :=
  (G.contDiff_u n).differentiable one_ne_zero

/-- Every utility function in a `ContinuousGame` is continuous. -/
theorem ContinuousGame.continuous_u {N d : ℕ} (G : ContinuousGame N d) (n : Fin N) :
    Continuous (G.u n) :=
  (G.contDiff_u n).continuous

/-- Individual partial gradient $v_n(\mathbf{x})$ for a `ContinuousGame`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ContinuousGame.playerGrad {N d : ℕ} (G : ContinuousGame N d)
    (n : Fin N) (x : ProfileSpace N d) : ActionSpace d :=
  Papers.arxiv_2604_19065.playerGrad G.u n x

/-- Definitional equality for `ContinuousGame.playerGrad`. -/
theorem ContinuousGame.playerGrad_def {N d : ℕ} (G : ContinuousGame N d)
    (n : Fin N) (x : ProfileSpace N d) :
    G.playerGrad n x = Papers.arxiv_2604_19065.playerGrad G.u n x :=
  rfl

/-- Joint game gradient operator $\mathbf{v}(\mathbf{x})$ for a `ContinuousGame`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ContinuousGame.gameGrad {N d : ℕ} (G : ContinuousGame N d)
    (x : ProfileSpace N d) : ProfileSpace N d :=
  Papers.arxiv_2604_19065.gameGrad G.u x

/-- Definitional equality for `ContinuousGame.gameGrad`. -/
theorem ContinuousGame.gameGrad_def {N d : ℕ} (G : ContinuousGame N d)
    (x : ProfileSpace N d) :
    G.gameGrad x = Papers.arxiv_2604_19065.gameGrad G.u x :=
  rfl

/-- Coordinatewise evaluation of `ContinuousGame.gameGrad`. -/
@[simp, grind =]
theorem ContinuousGame.gameGrad_apply {N d : ℕ} (G : ContinuousGame N d)
    (x : ProfileSpace N d) (n : Fin N) :
    G.gameGrad x n = G.playerGrad n x :=
  rfl

end ContinuousGames

/-! ### Co-coercive Games and Operator Properties (Definition 2) -/

section CocoerciveGameOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An operator $v : E \to E$ on a real inner product space is a *$\lambda$-co-coercive game
gradient operator* (Definition 2, lines 187–190) if $\lambda > 0$ and
$\langle x' - x, v(x') - v(x)\rangle \le -\lambda \|v(x') - v(x)\|^2$ for all $x, x' \in E$. -/
@[expose, nolint defsWithUnderscore]
def IsCocoerciveGameOp (lam : ℝ) (v : E → E) : Prop :=
  0 < lam ∧ ∀ x x' : E, ⟪x' - x, v x' - v x⟫_ℝ ≤ -lam * ‖v x' - v x‖ ^ 2

/-- Definitional equality for `IsCocoerciveGameOp`. -/
theorem isCocoerciveGameOp_def (lam : ℝ) (v : E → E) :
    IsCocoerciveGameOp lam v =
      (0 < lam ∧ ∀ x x' : E, ⟪x' - x, v x' - v x⟫_ℝ ≤ -lam * ‖v x' - v x‖ ^ 2) :=
  rfl

/-- Logical characterization of `IsCocoerciveGameOp`. -/
@[simp, grind =]
theorem isCocoerciveGameOp_iff {lam : ℝ} {v : E → E} :
    IsCocoerciveGameOp lam v ↔
      0 < lam ∧ ∀ x x' : E, ⟪x' - x, v x' - v x⟫_ℝ ≤ -lam * ‖v x' - v x‖ ^ 2 :=
  Iff.rfl

/-- The co-coercivity parameter $\lambda$ of a co-coercive game operator is strictly positive. -/
theorem IsCocoerciveGameOp.lam_pos {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v) :
    0 < lam :=
  hv.1

/-- The defining dissipative inner-product inequality for a $\lambda$-co-coercive game operator. -/
theorem IsCocoerciveGameOp.inner_le {lam : ℝ} {v : E → E} (hv : IsCocoerciveGameOp lam v)
    (x x' : E) :
    ⟪x' - x, v x' - v x⟫_ℝ ≤ -lam * ‖v x' - v x‖ ^ 2 :=
  hv.2 x x'

/-- Equivalent rearranged inequality $\lambda \|v(x) - v(x')\|^2 \le -\langle x - x', v(x) -
v(x')\rangle$ (Section V-C, line 690). -/
theorem IsCocoerciveGameOp.lam_mul_norm_sub_sq_le {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (x x' : E) :
    lam * ‖v x - v x'‖ ^ 2 ≤ -⟪x - x', v x - v x'⟫_ℝ := by
  have h := hv.2 x' x
  linarith

/-- A game gradient operator $v$ satisfies `IsCocoerciveGameOp lam v` if and only if $\lambda > 0$
and the negated operator $-v$ is $\lambda$-co-coercive (`IsCocoercive lam (-v)`, Section II,
line 191). -/
theorem isCocoerciveGameOp_iff_isCocoercive_neg {lam : ℝ} {v : E → E} :
    IsCocoerciveGameOp lam v ↔ 0 < lam ∧ IsCocoercive lam (-v) := by
  rw [isCocoerciveGameOp_iff, isCocoercive_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h x y
    have hxy := h y x
    have hsub : (-v) x - (-v) y = -(v x - v y) := by
      simp only [Pi.neg_apply]
      abel
    rw [hsub, norm_neg, inner_neg_left, real_inner_comm]
    linarith
  · intro h x x'
    have hxx' := h x' x
    have hsub : (-v) x' - (-v) x = -(v x' - v x) := by
      simp only [Pi.neg_apply]
      abel
    rw [hsub, norm_neg, inner_neg_left, real_inner_comm] at hxx'
    linarith

/-- If $v$ is a $\lambda$-co-coercive game operator, then $-v$ is $\lambda$-co-coercive. -/
theorem IsCocoerciveGameOp.isCocoercive_neg {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) :
    IsCocoercive lam (-v) :=
  (isCocoerciveGameOp_iff_isCocoercive_neg.mp hv).2

/-- If $v$ is a $\lambda$-co-coercive game operator, then $-v$ is a monotone operator. -/
theorem IsCocoerciveGameOp.isMonotoneOperator_neg {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) :
    IsMonotoneOperator (-v) :=
  hv.isCocoercive_neg.isMonotoneOperator hv.1.le

/-- Every $\lambda$-co-coercive game operator is $(1/\lambda)$-Lipschitz in norm:
$\|v(x) - v(x')\| \le \frac{1}{\lambda} \|x - x'\|$ (Eq. (7), lines 688–693). -/
theorem IsCocoerciveGameOp.norm_sub_le {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) (x x' : E) :
    ‖v x - v x'‖ ≤ (1 / lam) * ‖x - x'‖ := by
  have h := hv.isCocoercive_neg.norm_sub_le hv.1 x x'
  have hsub : (-v) x - (-v) x' = -(v x - v x') := by
    simp only [Pi.neg_apply]
    abel
  rwa [hsub, norm_neg, ← one_div] at h

/-- Every $\lambda$-co-coercive game operator satisfies `LipschitzWith (Real.toNNReal (1 / lam)) v`
(Eq. (7), lines 688–693). -/
theorem IsCocoerciveGameOp.lipschitzWith {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) :
    LipschitzWith (Real.toNNReal (1 / lam)) v := by
  refine LipschitzWith.of_dist_le_mul fun x x' ↦ ?_
  rw [Real.coe_toNNReal (1 / lam) (one_div_nonneg.mpr hv.1.le), dist_eq_norm, dist_eq_norm]
  exact hv.norm_sub_le x x'

/-- Every $\lambda$-co-coercive game operator is continuous. -/
theorem IsCocoerciveGameOp.continuous {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) :
    Continuous v :=
  hv.lipschitzWith.continuous

end CocoerciveGameOperators

/-! ### Nash Equilibria and First-Order Characterization (Definition 3 & Assumption 1) -/

section NashEquilibria

/-- The critical-point equilibrium set $\mathcal{X}^* = \{x \mid v(x) = 0\}$ where the game
gradient operator vanishes (Section II, line 196). -/
@[expose, nolint defsWithUnderscore]
def nashEqSet {E : Type*} [Zero E] (v : E → E) : Set E :=
  {x : E | v x = 0}

/-- Definitional equality for `nashEqSet`. -/
theorem nashEqSet_def {E : Type*} [Zero E] (v : E → E) :
    nashEqSet v = {x : E | v x = 0} :=
  rfl

/-- Membership characterization for `nashEqSet`. -/
@[simp, grind =]
theorem mem_nashEqSet_iff {E : Type*} [Zero E] {v : E → E} {x : E} :
    x ∈ nashEqSet v ↔ v x = 0 :=
  Iff.rfl

/-- When `IsCocoerciveGameOp lam v` holds, `nashEqSet v` is a closed subset of $E$. -/
theorem IsCocoerciveGameOp.isClosed_nashEqSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) :
    IsClosed (nashEqSet v) :=
  isClosed_singleton.preimage hv.continuous

/-- When `IsCocoerciveGameOp lam v` holds, `nashEqSet v` is a convex subset of $E$. -/
theorem IsCocoerciveGameOp.convex_nashEqSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {lam : ℝ} {v : E → E}
    (hv : IsCocoerciveGameOp lam v) :
    Convex ℝ (nashEqSet v) := by
  intro x hx y hy a b ha hb hab
  rw [mem_nashEqSet_iff] at hx hy ⊢
  set z := a • x + b • y
  have hzx : ⟪z - x, v z⟫_ℝ ≤ -lam * ‖v z‖ ^ 2 := by
    simpa [hx] using hv.2 x z
  have hzy : ⟪z - y, v z⟫_ℝ ≤ -lam * ‖v z‖ ^ 2 := by
    simpa [hy] using hv.2 y z
  have hcomb : a • (z - x) + b • (z - y) = 0 := by
    calc a • (z - x) + b • (z - y) = (a + b) • z - (a • x + b • y) := by module
      _ = (1 : ℝ) • z - z := by rw [hab]
      _ = 0 := by simp
  have hzero : 0 = a * ⟪z - x, v z⟫_ℝ + b * ⟪z - y, v z⟫_ℝ := by
    calc (0 : ℝ) = ⟪(0 : E), v z⟫_ℝ := (inner_zero_left (v z)).symm
      _ = ⟪a • (z - x) + b • (z - y), v z⟫_ℝ := by rw [hcomb]
      _ = a * ⟪z - x, v z⟫_ℝ + b * ⟪z - y, v z⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hle1 : a * ⟪z - x, v z⟫_ℝ ≤ a * (-lam * ‖v z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hzx ha
  have hle2 : b * ⟪z - y, v z⟫_ℝ ≤ b * (-lam * ‖v z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hzy hb
  have hsum : a * (-lam * ‖v z‖ ^ 2) + b * (-lam * ‖v z‖ ^ 2) = -lam * ‖v z‖ ^ 2 := by
    calc a * (-lam * ‖v z‖ ^ 2) + b * (-lam * ‖v z‖ ^ 2)
        = (a + b) * (-lam * ‖v z‖ ^ 2) := by ring
      _ = -lam * ‖v z‖ ^ 2 := by rw [hab, one_mul]
  have hpos : 0 < lam := hv.1
  have hsq : ‖v z‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_le_zero_iff.mp (by nlinarith [norm_nonneg (v z)])

/-- An action profile $\mathbf{x}^* \in \mathcal{X}$ is a pure Nash equilibrium for utility profile
$u : \mathrm{Fin}\ N \to \mathcal{X} \to \mathbb{R}$ if for each player $n$ and unilateral
deviation $x_n \in \mathbb{R}^d$, $u_n(x_n, \mathbf{x}^*_{-n}) \le u_n(\mathbf{x}^*)$
(Definition 3, lines 192–194, specialized from `GameTheory.IsNashEquilibrium`). -/
@[expose, nolint defsWithUnderscore]
def IsNashEquilibrium {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (xStar : ProfileSpace N d) : Prop :=
  GameTheory.IsNashEquilibrium (fun n x ↦ u n (WithLp.toLp 2 x)) xStar.ofLp

/-- Definitional equality linking `IsNashEquilibrium` to
`GameTheory.IsNashEquilibrium`. -/
theorem isNashEquilibrium_def {N d : ℕ} (u : Fin N → ProfileSpace N d → ℝ)
    (xStar : ProfileSpace N d) :
    IsNashEquilibrium u xStar =
      GameTheory.IsNashEquilibrium (fun n x ↦ u n (WithLp.toLp 2 x)) xStar.ofLp :=
  rfl

/-- Unilateral optimality characterization of `IsNashEquilibrium` (Definition 3, line 193). -/
@[simp, grind =]
theorem isNashEquilibrium_iff {N d : ℕ} {u : Fin N → ProfileSpace N d → ℝ}
    {xStar : ProfileSpace N d} :
    IsNashEquilibrium u xStar ↔
      ∀ (n : Fin N) (x_n : ActionSpace d),
        u n (WithLp.toLp 2 (Function.update xStar.ofLp n x_n)) ≤ u n xStar :=
  Iff.rfl

/-- First-order necessary condition for a Nash equilibrium (Section II, line 195): if
$\mathbf{x}^*$ is a Nash equilibrium, then $\mathbf{v}(\mathbf{x}^*) = 0$
(i.e. $\mathbf{x}^* \in \mathcal{X}^*$). -/
theorem mem_nashEqSet_of_isNashEquilibrium {N d : ℕ} {u : Fin N → ProfileSpace N d → ℝ}
    {xStar : ProfileSpace N d} (hnash : IsNashEquilibrium u xStar) :
    xStar ∈ nashEqSet (gameGrad u) := by
  rw [mem_nashEqSet_iff]
  ext n j
  rw [PiLp.zero_apply]
  have hmax : IsLocalMax (fun x_n ↦ u n (WithLp.toLp 2 (Function.update xStar.ofLp n x_n)))
      (xStar n) := by
    refine Filter.Eventually.of_forall fun x_n ↦ ?_
    change u n (WithLp.toLp 2 (Function.update xStar.ofLp n x_n)) ≤
      u n (updateProfile xStar n (xStar n))
    rw [updateProfile_eq_self]
    exact hnash n x_n
  have hfderiv :
      fderiv ℝ (fun x_n ↦ u n (WithLp.toLp 2 (Function.update xStar.ofLp n x_n))) (xStar n) = 0 :=
    IsLocalMax.fderiv_eq_zero hmax
  have hgrad : playerGrad u n xStar = 0 := by
    rw [playerGrad_def, gradient, hfderiv, map_zero]
  simp [hgrad]

/-- If player $n$'s unilateral utility slice at a Nash equilibrium $\mathbf{x}^*$ has gradient $g$
at $x^*_n$, then $g = 0$. -/
theorem eq_zero_of_hasGradientAt_of_isNashEquilibrium {N d : ℕ}
    {u : Fin N → ProfileSpace N d → ℝ} {xStar : ProfileSpace N d} {n : Fin N}
    {g : ActionSpace d}
    (hgrad : HasGradientAt
      (fun x_n ↦ u n (WithLp.toLp 2 (Function.update xStar.ofLp n x_n))) g (xStar n))
    (hnash : IsNashEquilibrium u xStar) :
    g = 0 := by
  have hmem := mem_nashEqSet_of_isNashEquilibrium hnash
  rw [mem_nashEqSet_iff] at hmem
  have h0 : playerGrad u n xStar = 0 := by
    simpa using congrArg (fun v : ProfileSpace N d ↦ v n) hmem
  rw [← hgrad.gradient, ← playerGrad_def, h0]

/-- When player $n$'s utility $u_n : \mathcal{X} \to \mathbb{R}$ is differentiable, the unilateral
slice $z \mapsto u_n(z, \mathbf{x}_{-n})$ has gradient `playerGrad u n (y, x_{-n})` at every
$y \in \mathbb{R}^d$ (Section II, line 184). -/
theorem hasGradientAt_update_of_differentiable {N d : ℕ}
    {u : Fin N → ProfileSpace N d → ℝ} (n : Fin N) (hu : Differentiable ℝ (u n))
    (x : ProfileSpace N d) (y : ActionSpace d) :
    HasGradientAt (fun z ↦ u n (WithLp.toLp 2 (Function.update x.ofLp n z)))
      (playerGrad u n (WithLp.toLp 2 (Function.update x.ofLp n y))) y := by
  let embL : ActionSpace d →L[ℝ] ProfileSpace N d :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ActionSpace d)).symm.toContinuousLinearMap
      |>.comp (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ ActionSpace d) n)
  let emb : ActionSpace d → ProfileSpace N d := fun z ↦ WithLp.toLp 2 (Function.update x.ofLp n z)
  have hemb_eq : emb = fun z ↦
      WithLp.toLp 2 (Function.update x.ofLp n 0) + embL z := by
    ext z m j
    by_cases hm : m = n
    · subst hm; simp [emb, embL]
    · simp [emb, embL, hm]
  have hdiff_emb : Differentiable ℝ emb := by
    rw [hemb_eq]
    exact (differentiable_const _).add embL.differentiable
  have hdiff_slice : DifferentiableAt ℝ (fun z ↦ u n (emb z)) y :=
    (hu (emb y)).comp y (hdiff_emb y)
  simpa [playerGrad_def, emb] using hdiff_slice.hasGradientAt

/-- In a differentiable co-coercive game, every player's unilateral utility slice
$y \mapsto u_n(y, \mathbf{x}_{-n})$ is concave on $\mathbb{R}^d$ (Section II, lines 195–196). -/
theorem concaveOn_slice_of_isCocoerciveGameOp {N d : ℕ} {lam : ℝ}
    {u : Fin N → ProfileSpace N d → ℝ} (hv : IsCocoerciveGameOp lam (gameGrad u))
    (hdiff : ∀ n : Fin N, Differentiable ℝ (u n))
    (n : Fin N) (x : ProfileSpace N d) :
    ConcaveOn ℝ univ (fun y ↦ u n (WithLp.toLp 2 (Function.update x.ofLp n y))) := by
  rw [← neg_convexOn_iff]
  change ConvexOn ℝ univ (fun z ↦ -u n (WithLp.toLp 2 (Function.update x.ofLp n z)))
  have hderiv : ∀ y ∈ (univ : Set (ActionSpace d)),
      HasFDerivWithinAt (fun z ↦ -u n (WithLp.toLp 2 (Function.update x.ofLp n z)))
        (-innerSL ℝ (playerGrad u n (WithLp.toLp 2 (Function.update x.ofLp n y)))) univ y := by
    intro y _
    have hgrad := hasGradientAt_update_of_differentiable n (hdiff n) x y
    exact ((hasGradientAt_iff_hasFDerivAt.mp hgrad).neg).hasFDerivWithinAt
  rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ hderiv]
  intro y₁ _ y₂ _
  let x₁ : ProfileSpace N d := WithLp.toLp 2 (Function.update x.ofLp n y₁)
  let x₂ : ProfileSpace N d := WithLp.toLp 2 (Function.update x.ofLp n y₂)
  have hinner_eq :
      ((-innerSL ℝ (playerGrad u n x₁)) - (-innerSL ℝ (playerGrad u n x₂))) (y₁ - y₂) =
        -⟪x₁ - x₂, gameGrad u x₁ - gameGrad u x₂⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single n]
    · simp only [x₁, x₂, FunLike.coe_sub, FunLike.coe_neg,
        Pi.sub_apply, Pi.neg_apply, innerSL_apply_apply, PiLp.sub_apply, Function.update_self,
        gameGrad_apply, inner_sub_left, inner_sub_right, real_inner_comm]
      ring
    · intro m _ hmn
      simp [x₁, x₂, hmn]
    · intro hn
      exact absurd (Finset.mem_univ n) hn
  have hle : ⟪x₁ - x₂, gameGrad u x₁ - gameGrad u x₂⟫_ℝ ≤ 0 := by
    have h1 := hv.2 x₂ x₁
    have h2 : 0 ≤ lam * ‖gameGrad u x₁ - gameGrad u x₂‖ ^ 2 := by
      have hpos : 0 < lam := hv.1
      positivity
    linarith
  change 0 ≤ ((-innerSL ℝ (playerGrad u n x₁)) - (-innerSL ℝ (playerGrad u n x₂))) (y₁ - y₂)
  linarith

/-- In a differentiable co-coercive game, a profile $\mathbf{x}^*$ is a pure Nash equilibrium if
and only if $\mathbf{x}^* \in \mathcal{X}^*$ ($\mathbf{v}(\mathbf{x}^*) = 0$, Section II,
lines 195–196). -/
theorem isNashEquilibrium_iff_mem_nashEqSet_of_isCocoerciveGameOp {N d : ℕ} {lam : ℝ}
    {u : Fin N → ProfileSpace N d → ℝ} (hv : IsCocoerciveGameOp lam (gameGrad u))
    (hdiff : ∀ n : Fin N, Differentiable ℝ (u n))
    (xStar : ProfileSpace N d) :
    IsNashEquilibrium u xStar ↔ xStar ∈ nashEqSet (gameGrad u) := by
  constructor
  · exact mem_nashEqSet_of_isNashEquilibrium
  · intro hx
    rw [mem_nashEqSet_iff] at hx
    rw [isNashEquilibrium_iff]
    intro n x_n
    let f : ActionSpace d → ℝ := fun z ↦ u n (WithLp.toLp 2 (Function.update xStar.ofLp n z))
    have hconc : ConcaveOn ℝ univ f := concaveOn_slice_of_isCocoerciveGameOp hv hdiff n xStar
    have hdiff_at : DifferentiableAt ℝ f (xStar n) :=
      (hasGradientAt_update_of_differentiable n (hdiff n) xStar (xStar n)).differentiableAt
    have hmax_iff :=
      GameTheory.forall_le_iff_inner_gradient_le_zero hconc (mem_univ (xStar n)) hdiff_at
    have hgrad_zero : gradient f (xStar n) = 0 := by
      change playerGrad u n xStar = 0
      simpa using congrArg (fun v : ProfileSpace N d ↦ v n) hx
    have hle : ∀ y ∈ (univ : Set (ActionSpace d)), f y ≤ f (xStar n) := by
      rw [hmax_iff]
      intro y _
      rw [hgrad_zero, inner_zero_left]
    have hself : f (xStar n) = u n xStar := by
      dsimp only [f]
      rw [← updateProfile_def, updateProfile_eq_self]
    rw [← hself]
    exact hle x_n (mem_univ x_n)

/-- For any `G : ContinuousGame N d`, player $n$'s unilateral utility slice has gradient
`G.playerGrad n (y, x_{-n})` at every $y \in \mathbb{R}^d$ (Definition 1, line 184). -/
theorem ContinuousGame.hasGradientAt_update {N d : ℕ} (G : ContinuousGame N d)
    (n : Fin N) (x : ProfileSpace N d) (y : ActionSpace d) :
    HasGradientAt (fun z ↦ G.u n (WithLp.toLp 2 (Function.update x.ofLp n z)))
      (G.playerGrad n (WithLp.toLp 2 (Function.update x.ofLp n y))) y :=
  hasGradientAt_update_of_differentiable n (G.differentiable_u n) x y

/-- In a co-coercive `ContinuousGame N d`, every player's unilateral utility slice
$y \mapsto u_n(y, \mathbf{x}_{-n})$ is concave on $\mathbb{R}^d$ (Section II, lines 195–196). -/
theorem ContinuousGame.concaveOn_slice {N d : ℕ} {lam : ℝ} (G : ContinuousGame N d)
    (hv : IsCocoerciveGameOp lam G.gameGrad) (n : Fin N) (x : ProfileSpace N d) :
    ConcaveOn ℝ univ (fun y ↦ G.u n (WithLp.toLp 2 (Function.update x.ofLp n y))) :=
  concaveOn_slice_of_isCocoerciveGameOp hv G.differentiable_u n x

/-- In a co-coercive `ContinuousGame N d`, an action profile $\mathbf{x}^*$ is a pure Nash
equilibrium if and only if $\mathbf{x}^* \in \mathcal{X}^*$ ($\mathbf{v}(\mathbf{x}^*) = 0$,
Section II, lines 195–196). -/
theorem ContinuousGame.isNashEquilibrium_iff_mem_nashEqSet {N d : ℕ} {lam : ℝ}
    (G : ContinuousGame N d) (hv : IsCocoerciveGameOp lam G.gameGrad)
    (xStar : ProfileSpace N d) :
    IsNashEquilibrium G.u xStar ↔ xStar ∈ nashEqSet G.gameGrad :=
  isNashEquilibrium_iff_mem_nashEqSet_of_isCocoerciveGameOp hv G.differentiable_u xStar

end NashEquilibria

/-! ### Section II-A.1: Quadratic Games with NSD Interaction Matrix -/

section QuadraticGames

/-- Player $n$'s utility function in an $N$-player scalar-action quadratic game with interaction
matrix $Q \in \mathbb{R}^{N \times N}$:
$u_n(\mathbf{x}) = \frac{1}{2} Q_{nn} x_n^2 + \sum_{m \ne n} Q_{nm} x_n x_m$
(Section II-A.1, lines 208–211). -/
@[expose, nolint defsWithUnderscore]
noncomputable def quadUtility {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (n : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 / 2) * Q n n * (x n) ^ 2 + ∑ m ∈ Finset.univ.erase n, Q n m * x n * x m

/-- Definitional equality for `quadUtility`. -/
theorem quadUtility_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (n : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    quadUtility Q n x =
      (1 / 2) * Q n n * (x n) ^ 2 + ∑ m ∈ Finset.univ.erase n, Q n m * x n * x m :=
  rfl

/-- The linear game gradient operator $\mathbf{v}(\mathbf{x}) = Q \mathbf{x}$ of a scalar-action
quadratic game with interaction matrix $Q$ (Section II-A.1, lines 212–215). -/
@[expose, nolint defsWithUnderscore]
def quadGrad {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Q.mulVec x.ofLp)

/-- Definitional equality for `quadGrad`. -/
theorem quadGrad_def {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    quadGrad Q x = WithLp.toLp 2 (Q.mulVec x.ofLp) :=
  rfl

/-- Coordinatewise evaluation of `quadGrad`. -/
@[simp, grind =]
theorem quadGrad_apply {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    quadGrad Q x n = ∑ m : Fin N, Q n m * x m :=
  rfl

/-- `quadGrad Q` maps `0` to `0`. -/
@[simp, grind =]
theorem quadGrad_zero {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    quadGrad Q 0 = 0 := by
  ext n
  simp [quadGrad_apply]

/-- Linearity of `quadGrad Q` with respect to subtraction. -/
theorem quadGrad_sub {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    quadGrad Q x - quadGrad Q y = quadGrad Q (x - y) := by
  ext n
  simp only [PiLp.sub_apply, quadGrad_apply, ← Finset.sum_sub_distrib, ← mul_sub]

/-- Unilateral slice expansion of `quadUtility Q n` when player $n$'s action is updated to $y$. -/
theorem quadUtility_update {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (n : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) (y : ℝ) :
    quadUtility Q n (WithLp.toLp 2 (Function.update x.ofLp n y)) =
      (1 / 2) * Q n n * y ^ 2 + (∑ m ∈ Finset.univ.erase n, Q n m * x m) * y := by
  rw [quadUtility_def, Finset.sum_mul]
  simp only [Function.update_self]
  refine congrArg ((1 / 2) * Q n n * y ^ 2 + ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
  have hmn : m ≠ n := Finset.ne_of_mem_erase hm
  simp only [Function.update_of_ne hmn]
  ring

/-- For every player $n$ and profile $x$, the unilateral slice
$y \mapsto u_n(y, \mathbf{x}_{-n})$ of `quadUtility Q n` has derivative
$(Q \mathbf{x})_n = \sum_m Q_{nm} x_m$ at $x_n$ (Section II-A.1, lines 212–215). -/
theorem hasDerivAt_quadUtility_update {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (n : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun y ↦ quadUtility Q n (WithLp.toLp 2 (Function.update x.ofLp n y)))
      (quadGrad Q x n) (x n) := by
  have hfun : (fun y ↦ quadUtility Q n (WithLp.toLp 2 (Function.update x.ofLp n y))) =
      fun y : ℝ ↦ (1 / 2) * Q n n * y ^ 2 + (∑ m ∈ Finset.univ.erase n, Q n m * x m) * y :=
    funext (quadUtility_update Q n x)
  rw [hfun]
  have h1 : HasDerivAt (fun y : ℝ ↦ (1 / 2) * Q n n * y ^ 2)
      ((1 / 2) * Q n n * ((2 : ℕ) * (x n) ^ (2 - 1))) (x n) :=
    (hasDerivAt_pow 2 (x n)).const_mul ((1 / 2) * Q n n)
  have h2 : HasDerivAt (fun y : ℝ ↦ (∑ m ∈ Finset.univ.erase n, Q n m * x m) * y)
      ((∑ m ∈ Finset.univ.erase n, Q n m * x m) * 1) (x n) :=
    (hasDerivAt_id (x n)).const_mul (∑ m ∈ Finset.univ.erase n, Q n m * x m)
  convert h1.add h2 using 1
  rw [quadGrad_apply, ← Finset.add_sum_erase Finset.univ (fun m ↦ Q n m * x m) (Finset.mem_univ n)]
  push_cast
  ring

/-- The derivative `deriv` of player $n$'s unilateral quadratic utility slice at $x_n$ equals
`quadGrad Q x n = (Q.mulVec x.ofLp) n` (Section II-A.1, lines 212–215). -/
@[simp]
theorem deriv_quadUtility_update {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (n : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    deriv (fun y ↦ quadUtility Q n (WithLp.toLp 2 (Function.update x.ofLp n y))) (x n) =
      quadGrad Q x n :=
  (hasDerivAt_quadUtility_update Q n x).deriv

private lemma quadGrad_eigenvectorBasis {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsHermitian) (i : Fin N) :
    quadGrad Q (hQ.eigenvectorBasis i) =
      (hQ.eigenvalues i) • (hQ.eigenvectorBasis i) := by
  ext j
  have h := congrFun (hQ.mulVec_eigenvectorBasis i) j
  simpa [quadGrad_def] using h

private lemma repr_quadGrad_eigenvectorBasis {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsHermitian) (z : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (hQ.eigenvectorBasis.repr (quadGrad Q z)).ofLp i =
      hQ.eigenvalues i * (hQ.eigenvectorBasis.repr z).ofLp i := by
  rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
  have hsymm : ⟪hQ.eigenvectorBasis i, quadGrad Q z⟫_ℝ =
      ⟪quadGrad Q (hQ.eigenvectorBasis i), z⟫_ℝ := by
    simp only [PiLp.inner_apply, quadGrad_apply, RCLike.inner_apply, conj_trivial]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hQjk : Q k j = Q j k := by
      have h := congrFun (congrFun hQ j) k
      simpa [Matrix.conjTranspose_apply] using h
    rw [hQjk]
    ring
  rw [hsymm, quadGrad_eigenvectorBasis hQ i, real_inner_smul_left]

/-- For a symmetric (`IsHermitian`) negative semidefinite matrix $Q \in \mathbb{R}^{N \times N}$
whose eigenvalues all lie in $[-\mu, 0]$ (e.g. $\mu = |\lambda_{\min}(Q)|$), the spectral inequality
$\|Q \mathbf{z}\|^2 \le -\mu \langle \mathbf{z}, Q \mathbf{z}\rangle$ holds for every
$\mathbf{z} \in \mathbb{R}^N$ (Section II-A.1, line 216). -/
theorem norm_quadGrad_sq_le_of_isHermitian {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsHermitian) {μ : ℝ}
    (hnsd : ∀ i : Fin N, hQ.eigenvalues i ≤ 0)
    (hmin : ∀ i : Fin N, -μ ≤ hQ.eigenvalues i)
    (z : EuclideanSpace ℝ (Fin N)) :
    ‖quadGrad Q z‖ ^ 2 ≤ -μ * ⟪z, quadGrad Q z⟫_ℝ := by
  have hnorm : ‖quadGrad Q z‖ ^ 2 =
      ∑ i : Fin N, (hQ.eigenvalues i) ^ 2 * ((hQ.eigenvectorBasis.repr z).ofLp i) ^ 2 := by
    rw [← hQ.eigenvectorBasis.repr.norm_map (quadGrad Q z), EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((hQ.eigenvectorBasis.repr (quadGrad Q z)).ofLp i) ^ 2 = _
    rw [repr_quadGrad_eigenvectorBasis hQ z i]
    ring
  have hinner : ⟪z, quadGrad Q z⟫_ℝ =
      ∑ i : Fin N, hQ.eigenvalues i * ((hQ.eigenvectorBasis.repr z).ofLp i) ^ 2 := by
    rw [← hQ.eigenvectorBasis.repr.inner_map_map z (quadGrad Q z), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change RCLike.re (inner ℝ ((hQ.eigenvectorBasis.repr z).ofLp i)
      ((hQ.eigenvectorBasis.repr (quadGrad Q z)).ofLp i)) = _
    rw [repr_quadGrad_eigenvectorBasis hQ z i]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    ring
  rw [hnorm, hinner, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi_le : hQ.eigenvalues i ≤ 0 := hnsd i
  have hi_ge : -μ ≤ hQ.eigenvalues i := hmin i
  have hsq : 0 ≤ ((hQ.eigenvectorBasis.repr z).ofLp i) ^ 2 := sq_nonneg _
  have heig : (hQ.eigenvalues i) ^ 2 ≤ -μ * hQ.eigenvalues i := by
    nlinarith
  nlinarith

/-- If $Q \in \mathbb{R}^{N \times N}$ is symmetric (`IsHermitian`) and negative semidefinite with
all eigenvalues in $[-\mu, 0]$ for $\mu > 0$ (e.g. $\mu = |\lambda_{\min}(Q)|$), then the quadratic
game gradient operator `quadGrad Q` is $(1/\mu)$-co-coercive (Section II-A.1, line 216). -/
theorem isCocoerciveGameOp_quadGrad {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsHermitian) {μ : ℝ} (hμ : 0 < μ)
    (hnsd : ∀ i : Fin N, hQ.eigenvalues i ≤ 0)
    (hmin : ∀ i : Fin N, -μ ≤ hQ.eigenvalues i) :
    IsCocoerciveGameOp (1 / μ) (quadGrad Q) := by
  refine ⟨one_div_pos.mpr hμ, fun x x' ↦ ?_⟩
  rw [quadGrad_sub]
  have hz := norm_quadGrad_sq_le_of_isHermitian hQ hnsd hmin (x' - x)
  have hdiv : (1 / μ) * ‖quadGrad Q (x' - x)‖ ^ 2 ≤ -⟪x' - x, quadGrad Q (x' - x)⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hz (one_div_nonneg.mpr hμ.le)
    have hμ0 : μ ≠ 0 := hμ.ne'
    have hrhs : (1 / μ) * (-μ * ⟪x' - x, quadGrad Q (x' - x)⟫_ℝ) =
        -⟪x' - x, quadGrad Q (x' - x)⟫_ℝ := by
      field_simp
    linarith
  linarith

/-- For a nonzero symmetric negative semidefinite matrix $Q \in \mathbb{R}^{N \times N}$
($N \ge 1$) with minimum eigenvalue $\lambda_{\min}(Q) < 0$, the quadratic game gradient operator
`quadGrad Q` is $(1 / |\lambda_{\min}(Q)|)$-co-coercive (Section II-A.1, line 216). -/
theorem isCocoerciveGameOp_quadGrad_minEigenvalue {N : ℕ} [NeZero N]
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsHermitian)
    (hnsd : ∀ i : Fin N, hQ.eigenvalues i ≤ 0)
    (hneg : ∃ i : Fin N, hQ.eigenvalues i < 0) :
    IsCocoerciveGameOp
      (1 / |Finset.univ.inf' Finset.univ_nonempty hQ.eigenvalues|) (quadGrad Q) := by
  set lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty hQ.eigenvalues
  have hlamMin_neg : lamMin < 0 := by
    rcases hneg with ⟨i, hi⟩
    exact lt_of_le_of_lt (Finset.inf'_le hQ.eigenvalues (Finset.mem_univ i)) hi
  have hμ_pos : 0 < |lamMin| := abs_pos.mpr hlamMin_neg.ne
  refine isCocoerciveGameOp_quadGrad hQ hμ_pos hnsd fun i ↦ ?_
  rw [abs_of_neg hlamMin_neg, neg_neg]
  exact Finset.inf'_le hQ.eigenvalues (Finset.mem_univ i)

/-- The $2 \times 2$ interaction matrix $Q = \begin{pmatrix} -1 & -1 \\ -1 & -1 \end{pmatrix}$ of
the illustrative two-player non-separable quadratic game (Section II-A.1, lines 224–231). -/
@[expose, nolint defsWithUnderscore]
def twoPlayerQuadMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ -1

/-- Entrywise evaluation of `twoPlayerQuadMatrix`. -/
@[simp, grind =]
theorem twoPlayerQuadMatrix_apply (i j : Fin 2) :
    twoPlayerQuadMatrix i j = -1 :=
  rfl

/-- `twoPlayerQuadMatrix` is symmetric. -/
theorem isSymm_twoPlayerQuadMatrix : twoPlayerQuadMatrix.IsSymm := by
  ext i j
  rfl

/-- Player $1$'s utility $u_1(x_1, x_2) = -\frac{1}{2} x_1^2 - x_1 x_2$ in the two-player
non-separable quadratic game (Section II-A.1, line 220). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoPlayerUtility1 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2) * (x 0) ^ 2 - x 0 * x 1

/-- Definitional equality for `twoPlayerUtility1`. -/
theorem twoPlayerUtility1_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoPlayerUtility1 x = -(1 / 2) * (x 0) ^ 2 - x 0 * x 1 :=
  rfl

/-- Player $2$'s utility $u_2(x_1, x_2) = -\frac{1}{2} x_2^2 - x_1 x_2$ in the two-player
non-separable quadratic game (Section II-A.1, line 222). -/
@[expose, nolint defsWithUnderscore]
noncomputable def twoPlayerUtility2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / 2) * (x 1) ^ 2 - x 0 * x 1

/-- Definitional equality for `twoPlayerUtility2`. -/
theorem twoPlayerUtility2_def (x : EuclideanSpace ℝ (Fin 2)) :
    twoPlayerUtility2 x = -(1 / 2) * (x 1) ^ 2 - x 0 * x 1 :=
  rfl

private lemma sum_univ_erase_fin_two_zero (f : Fin 2 → ℝ) :
    ∑ m ∈ Finset.univ.erase (0 : Fin 2), f m = f 1 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : Fin 2))
  rw [Fin.sum_univ_two] at h
  linarith

private lemma sum_univ_erase_fin_two_one (f : Fin 2 → ℝ) :
    ∑ m ∈ Finset.univ.erase (1 : Fin 2), f m = f 0 := by
  have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (1 : Fin 2))
  rw [Fin.sum_univ_two] at h
  linarith

/-- Player $0$'s general quadratic utility for `twoPlayerQuadMatrix` coincides with
`twoPlayerUtility1` (Section II-A.1, lines 220–231). -/
@[simp, grind =]
theorem quadUtility_twoPlayerQuadMatrix_zero :
    quadUtility twoPlayerQuadMatrix 0 = twoPlayerUtility1 := by
  ext x
  rw [quadUtility_def, sum_univ_erase_fin_two_zero, twoPlayerUtility1_def,
    twoPlayerQuadMatrix_apply, twoPlayerQuadMatrix_apply]
  ring

/-- Player $1$'s general quadratic utility for `twoPlayerQuadMatrix` coincides with
`twoPlayerUtility2` (Section II-A.1, lines 220–231). -/
@[simp, grind =]
theorem quadUtility_twoPlayerQuadMatrix_one :
    quadUtility twoPlayerQuadMatrix 1 = twoPlayerUtility2 := by
  ext x
  rw [quadUtility_def, sum_univ_erase_fin_two_one, twoPlayerUtility2_def,
    twoPlayerQuadMatrix_apply, twoPlayerQuadMatrix_apply]
  ring

/-- Coordinatewise evaluation of `quadGrad twoPlayerQuadMatrix`: both components equal
$-(x_0 + x_1)$. -/
theorem quadGrad_twoPlayerQuadMatrix_apply (x : EuclideanSpace ℝ (Fin 2)) (n : Fin 2) :
    quadGrad twoPlayerQuadMatrix x n = -(x 0 + x 1) := by
  rw [quadGrad_apply, Fin.sum_univ_two, twoPlayerQuadMatrix_apply, twoPlayerQuadMatrix_apply]
  ring

/-- The eigenvector $(1, 1) \in \mathbb{R}^2$ of `twoPlayerQuadMatrix` corresponding to eigenvalue
$-2$ (Section II-A.1, line 232). -/
@[nolint defsWithUnderscore]
def twoPlayerEigenvectorNegTwo : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- The eigenvector $(1, -1) \in \mathbb{R}^2$ of `twoPlayerQuadMatrix` corresponding to eigenvalue
$0$ (Section II-A.1, line 232). -/
@[nolint defsWithUnderscore]
def twoPlayerEigenvectorZero : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, -1]

/-- `twoPlayerEigenvectorNegTwo` is nonzero. -/
theorem twoPlayerEigenvectorNegTwo_ne_zero : twoPlayerEigenvectorNegTwo ≠ 0 := by
  intro h
  have h0 : twoPlayerEigenvectorNegTwo 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v ↦ v 0) h
  norm_num [twoPlayerEigenvectorNegTwo] at h0

/-- `twoPlayerEigenvectorZero` is nonzero. -/
theorem twoPlayerEigenvectorZero_ne_zero : twoPlayerEigenvectorZero ≠ 0 := by
  intro h
  have h0 : twoPlayerEigenvectorZero 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun v ↦ v 0) h
  norm_num [twoPlayerEigenvectorZero] at h0

/-- `twoPlayerQuadMatrix` has eigenvalue $-2$ with eigenvector $(1, 1)$ (Section II-A.1,
line 232). -/
theorem quadGrad_twoPlayerEigenvectorNegTwo :
    quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorNegTwo =
      (-2 : ℝ) • twoPlayerEigenvectorNegTwo := by
  ext i
  fin_cases i <;>
    simp [twoPlayerEigenvectorNegTwo] <;>
    norm_num

/-- `twoPlayerQuadMatrix` has eigenvalue $0$ with eigenvector $(1, -1)$ (Section II-A.1,
line 232). -/
theorem quadGrad_twoPlayerEigenvectorZero :
    quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorZero =
      (0 : ℝ) • twoPlayerEigenvectorZero := by
  ext i
  fin_cases i <;>
    simp [twoPlayerEigenvectorZero]

/-- Quadratic form identity $\langle x, Q x\rangle = -(x_0 + x_1)^2 \le 0$ for
`twoPlayerQuadMatrix`. -/
theorem inner_quadGrad_twoPlayerQuadMatrix (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, quadGrad twoPlayerQuadMatrix x⟫_ℝ = -(x 0 + x 1) ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [quadGrad_twoPlayerQuadMatrix_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- `twoPlayerQuadMatrix` is negative semidefinite: $\langle x, Q x\rangle \le 0$ for all
$x \in \mathbb{R}^2$ (Section II-A.1, line 232). -/
theorem inner_quadGrad_twoPlayerQuadMatrix_nonpos (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, quadGrad twoPlayerQuadMatrix x⟫_ℝ ≤ 0 := by
  rw [inner_quadGrad_twoPlayerQuadMatrix]
  nlinarith [sq_nonneg (x 0 + x 1)]

/-- Norm-square identity $\|Q x\|^2 = 2 (x_0 + x_1)^2$ for `twoPlayerQuadMatrix`. -/
theorem norm_quadGrad_twoPlayerQuadMatrix_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖quadGrad twoPlayerQuadMatrix x‖ ^ 2 = 2 * (x 0 + x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [quadGrad_twoPlayerQuadMatrix_apply]
  ring

/-- The two-player quadratic game with matrix `twoPlayerQuadMatrix` is $(1/2)$-co-coercive
(corresponding to $1 / |\lambda_{\min}(Q)| = 1 / 2$, Section II-A.1, lines 216 & 232). -/
theorem isCocoerciveGameOp_twoPlayerQuadMatrix :
    IsCocoerciveGameOp (1 / 2) (quadGrad twoPlayerQuadMatrix) := by
  refine ⟨by positivity, fun x x' ↦ ?_⟩
  rw [quadGrad_sub, norm_quadGrad_twoPlayerQuadMatrix_sq, inner_quadGrad_twoPlayerQuadMatrix]
  linarith

/-- The negated gradient operator `-quadGrad twoPlayerQuadMatrix` is NOT $m$-strongly monotone for
any $m > 0$ (Section II-A.1, line 232: "Hence, the game is co-coercive but not strongly
monotone"). -/
theorem not_isStronglyMonotoneOperator_neg_quadGrad_twoPlayerQuadMatrix (m : ℝ) (hm : 0 < m) :
    ¬ IsStronglyMonotoneOperator m (-quadGrad twoPlayerQuadMatrix) := by
  rw [isStronglyMonotoneOperator_iff]
  intro hstrong
  have h := hstrong twoPlayerEigenvectorZero 0
  have hz0 : quadGrad twoPlayerQuadMatrix twoPlayerEigenvectorZero = 0 := by
    simpa using quadGrad_twoPlayerEigenvectorZero
  have hnorm : ‖twoPlayerEigenvectorZero‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [twoPlayerEigenvectorZero]
    norm_num
  simp only [Pi.neg_apply, hz0, quadGrad_zero, neg_zero, sub_zero, inner_zero_left, hnorm] at h
  linarith

/-- The Nash equilibrium critical set $\mathcal{X}^*$ of the two-player quadratic game is the
diagonal line $\{(x_1, x_2) \in \mathbb{R}^2 : x_1 + x_2 = 0\}$ (Section II-A.1,
lines 233–236). -/
theorem nashEqSet_twoPlayerQuadMatrix :
    nashEqSet (quadGrad twoPlayerQuadMatrix) =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 0} := by
  ext x
  simp only [mem_nashEqSet_iff, mem_ofPred_eq]
  constructor
  · intro hx
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hx
    simp only [quadGrad_twoPlayerQuadMatrix_apply, PiLp.zero_apply, neg_eq_zero] at h0
    exact h0
  · intro hx
    ext n
    simp [hx]

/-- The Nash equilibrium set of `twoPlayerQuadMatrix` is nonempty (containing $0$). -/
theorem nonempty_nashEqSet_twoPlayerQuadMatrix :
    (nashEqSet (quadGrad twoPlayerQuadMatrix)).Nonempty :=
  ⟨0, by simp [nashEqSet_twoPlayerQuadMatrix]⟩

/-- The Nash equilibrium set of `twoPlayerQuadMatrix` is infinite (Section II-A.1, line 237:
"which illustrates that co-coercive games may admit infinitely many NE"). -/
theorem infinite_nashEqSet_twoPlayerQuadMatrix :
    (nashEqSet (quadGrad twoPlayerQuadMatrix)).Infinite := by
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, -t]
  have hf_inj : Function.Injective f := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    simpa [f] using h0
  have hf_range : Set.range f ⊆ nashEqSet (quadGrad twoPlayerQuadMatrix) := by
    rintro _ ⟨t, rfl⟩
    rw [nashEqSet_twoPlayerQuadMatrix, mem_ofPred_eq]
    simp [f]
  exact (Set.infinite_range_of_injective hf_inj).mono hf_range

end QuadraticGames

/-! ### Section II-A.2: Potential Games with Concave and Smooth Potential -/

section PotentialGames

/-- Equivalence via the Baillon–Haddad theorem for potential games (Section II-A.2, line 248):
if $\Phi : E \to \mathbb{R}$ is a potential for $v : E \to E$
($\forall x, \nabla \Phi(x) = v(x)$) and $L > 0$, then $\Phi$ is concave on $E$ and $v$ is
$L$-Lipschitz if and only if $v$ is a $(1/L)$-co-coercive game operator. -/
theorem isCocoerciveGameOp_iff_concave_potential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Φ : E → ℝ} {v : E → E} {L : ℝ} (hL : 0 < L)
    (hgrad : ∀ x : E, HasFDerivAt Φ (innerSL ℝ (v x)) x) :
    (ConcaveOn ℝ univ Φ ∧ ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖) ↔
      IsCocoerciveGameOp (1 / L) v := by
  have hneg_grad : ∀ x : E, HasFDerivAt (fun z ↦ -Φ z) (innerSL ℝ ((-v) x)) x := by
    intro x
    convert (hgrad x).neg using 1
    ext w
    simp
  have hbh := baillon_haddad_isCocoercive_iff hL hneg_grad
  rw [isCocoerciveGameOp_iff_isCocoercive_neg,
    and_iff_right (one_div_pos.mpr hL), ← hbh]
  refine and_congr ?_ (forall₂_congr fun x y ↦ ?_)
  · exact neg_convexOn_iff.symm
  · have hsub : (-v) x - (-v) y = -(v x - v y) := by
      simp only [Pi.neg_apply]
      abel
    rw [hsub, norm_neg]

/-- **Smooth concave potential games are co-coercive** (Section II-A.2, line 248): if
$\Phi : E \to \mathbb{R}$ is concave on $E$, has gradient $v$ ($\forall x, \nabla \Phi(x) = v(x)$),
and $v$ is $L$-Lipschitz with $L > 0$, then `IsCocoerciveGameOp (1 / L) v` holds. -/
theorem isCocoerciveGameOp_of_concave_potential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Φ : E → ℝ} {v : E → E} {L : ℝ} (hL : 0 < L)
    (hconc : ConcaveOn ℝ univ Φ)
    (hgrad : ∀ x : E, HasFDerivAt Φ (innerSL ℝ (v x)) x)
    (hlip : ∀ x y : E, ‖v x - v y‖ ≤ L * ‖x - y‖) :
    IsCocoerciveGameOp (1 / L) v :=
  (isCocoerciveGameOp_iff_concave_potential hL hgrad).mp ⟨hconc, hlip⟩

/-- Player $n$'s utility function in the $N$-player concave aggregate game
(Section II-A.2, Eq. (1), lines 250–256):
$u_n(\mathbf{x}) = \langle \phi, x_n\rangle -
\frac{\gamma}{2} \left\|\sum_{m=1}^N x_m\right\|^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def aggregateUtility {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (n : Fin N) (x : ProfileSpace N d) : ℝ :=
  ⟪φ, x n⟫_ℝ - (γ / 2) * ‖∑ m : Fin N, x m‖ ^ 2

/-- Definitional equality for `aggregateUtility`. -/
theorem aggregateUtility_def {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (n : Fin N) (x : ProfileSpace N d) :
    aggregateUtility φ γ n x = ⟪φ, x n⟫_ℝ - (γ / 2) * ‖∑ m : Fin N, x m‖ ^ 2 :=
  rfl

/-- The exact potential function $\Phi(\mathbf{x}) = \sum_{n=1}^N \langle \phi, x_n\rangle -
\frac{\gamma}{2} \left\|\sum_{n=1}^N x_n\right\|^2$ of the concave aggregate game
(Section II-A.2, Eq. (2), lines 257–263). -/
@[expose, nolint defsWithUnderscore]
noncomputable def aggregatePotential {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) : ℝ :=
  (∑ n : Fin N, ⟪φ, x n⟫_ℝ) - (γ / 2) * ‖∑ n : Fin N, x n‖ ^ 2

/-- Definitional equality for `aggregatePotential`. -/
theorem aggregatePotential_def {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) :
    aggregatePotential φ γ x =
      (∑ n : Fin N, ⟪φ, x n⟫_ℝ) - (γ / 2) * ‖∑ n : Fin N, x n‖ ^ 2 :=
  rfl

/-- The explicit game gradient operator $\mathbf{v}(\mathbf{x})$ of the concave aggregate game,
whose $n$-th component is $\phi - \gamma \sum_{m=1}^N x_m$ (Section II-A.2, lines 250–272). -/
@[expose, nolint defsWithUnderscore]
noncomputable def aggregateGrad {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) : ProfileSpace N d :=
  WithLp.toLp 2 (fun _ : Fin N ↦ φ - γ • ∑ m : Fin N, x m)

/-- Definitional equality for `aggregateGrad`. -/
theorem aggregateGrad_def {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) :
    aggregateGrad φ γ x = WithLp.toLp 2 (fun _ : Fin N ↦ φ - γ • ∑ m : Fin N, x m) :=
  rfl

/-- Coordinatewise evaluation of `aggregateGrad`. -/
@[simp, grind =]
theorem aggregateGrad_apply {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) (n : Fin N) :
    aggregateGrad φ γ x n = φ - γ • ∑ m : Fin N, x m :=
  rfl

/-- The continuous linear map sending a profile $\mathbf{x} \in \mathcal{X}$ to the aggregate action
$\sum_{n=1}^N x_n \in \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
noncomputable def aggregateSumCLM (N d : ℕ) : ProfileSpace N d →L[ℝ] ActionSpace d :=
  ∑ n : Fin N, PiLp.proj 2 (fun _ : Fin N ↦ ActionSpace d) n

/-- Evaluation of `aggregateSumCLM`. -/
@[simp, grind =]
theorem aggregateSumCLM_apply {N d : ℕ} (x : ProfileSpace N d) :
    aggregateSumCLM N d x = ∑ n : Fin N, x n := by
  simp [aggregateSumCLM]

private lemma hasFDerivAt_inner_sub_half_norm_sq {d : ℕ} (φ s : ActionSpace d) (γ : ℝ)
    (y : ActionSpace d) :
    HasFDerivAt (fun z : ActionSpace d ↦ ⟪φ, z⟫_ℝ - (γ / 2) * ‖z + s‖ ^ 2)
      (innerSL ℝ (φ - γ • (y + s))) y := by
  have h1 : HasFDerivAt (fun z : ActionSpace d ↦ ⟪φ, z⟫_ℝ) (innerSL ℝ φ) y :=
    (innerSL ℝ φ).hasFDerivAt
  have hshift : HasFDerivAt (fun z : ActionSpace d ↦ z + s)
      (ContinuousLinearMap.id ℝ (ActionSpace d)) y :=
    (hasFDerivAt_id y).add_const s
  have hnorm : HasFDerivAt
      ((fun z : ActionSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) ∘ fun z : ActionSpace d ↦ z + s)
      ((innerSL ℝ (y + s)).comp (ContinuousLinearMap.id ℝ (ActionSpace d))) y :=
    HasFDerivAt.comp y (hasFDerivAt_half_norm_sq (y + s)) hshift
  have h2 : HasFDerivAt (fun z : ActionSpace d ↦ γ * ((1 / 2 : ℝ) * ‖z + s‖ ^ 2))
      (γ • (innerSL ℝ (y + s))) y := by
    simpa [Function.comp_def] using hnorm.const_mul γ
  have hfun : (fun z : ActionSpace d ↦ ⟪φ, z⟫_ℝ - (γ / 2) * ‖z + s‖ ^ 2) =
      fun z : ActionSpace d ↦ ⟪φ, z⟫_ℝ - γ * ((1 / 2 : ℝ) * ‖z + s‖ ^ 2) := by
    ext z
    ring
  rw [hfun]
  convert h1.sub h2 using 1
  ext w
  simp only [FunLike.coe_sub, FunLike.coe_smul, Pi.sub_apply,
    Pi.smul_apply, innerSL_apply_apply, inner_sub_left, real_inner_smul_left, smul_eq_mul]

/-- Every unilateral slice $z \mapsto u_n(z, \mathbf{x}_{-n})$ of `aggregateUtility φ γ n` has
gradient $\phi - \gamma \left(y + \sum_{m \ne n} x_m\right)$ at $y \in \mathbb{R}^d$. -/
theorem hasGradientAt_aggregateUtility_update {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (n : Fin N) (x : ProfileSpace N d) (y : ActionSpace d) :
    HasGradientAt
      (fun z ↦ aggregateUtility φ γ n (WithLp.toLp 2 (Function.update x.ofLp n z)))
      (φ - γ • ∑ m : Fin N, (WithLp.toLp 2 (Function.update x.ofLp n y) : ProfileSpace N d) m)
      y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let s : ActionSpace d := ∑ m ∈ Finset.univ.erase n, x m
  have hsum_eq : ∀ z : ActionSpace d,
      (∑ m : Fin N, (WithLp.toLp 2 (Function.update x.ofLp n z) : ProfileSpace N d) m) =
        z + s := by
    intro z
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [Function.update_self]
    refine congrArg (z + ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
    exact Function.update_of_ne (Finset.ne_of_mem_erase hm) z x.ofLp
  have hfun :
      (fun z ↦ aggregateUtility φ γ n (WithLp.toLp 2 (Function.update x.ofLp n z))) =
        fun z : ActionSpace d ↦ ⟪φ, z⟫_ℝ - (γ / 2) * ‖z + s‖ ^ 2 := by
    ext z
    simp [aggregateUtility_def, hsum_eq z]
  rw [hfun, hsum_eq y]
  exact hasFDerivAt_inner_sub_half_norm_sq φ s γ y

/-- Individual partial gradient of `aggregateUtility φ γ`:
`playerGrad (aggregateUtility φ γ) n x = φ - γ • ∑ m : Fin N, x m` (Section II-A.2,
lines 251–271). -/
@[simp, grind =]
theorem playerGrad_aggregateUtility {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (n : Fin N) (x : ProfileSpace N d) :
    playerGrad (aggregateUtility φ γ) n x = φ - γ • ∑ m : Fin N, x m := by
  rw [playerGrad_def]
  have h := (hasGradientAt_aggregateUtility_update φ γ n x (x n)).gradient
  rw [← updateProfile_def, updateProfile_eq_self] at h
  exact h

/-- The game gradient operator of `aggregateUtility φ γ` equals `aggregateGrad φ γ`
(Section II-A.2, lines 251–271). -/
@[simp, grind =]
theorem gameGrad_aggregateUtility {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) :
    gameGrad (aggregateUtility φ γ) x = aggregateGrad φ γ x := by
  ext n j
  simp [gameGrad_apply, playerGrad_aggregateUtility, aggregateGrad_apply]

/-- `aggregatePotential φ γ` has Fréchet derivative `innerSL ℝ (aggregateGrad φ γ x)` at every
$x \in \mathcal{X}$, confirming that the aggregate game is an exact potential game with
$\mathbf{v}(\mathbf{x}) = \nabla \Phi(\mathbf{x})$ (Section II-A.2, lines 245–263). -/
theorem hasFDerivAt_aggregatePotential {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) :
    HasFDerivAt (aggregatePotential φ γ) (innerSL ℝ (aggregateGrad φ γ x)) x := by
  let g : ActionSpace d → ℝ := fun z ↦ ⟪φ, z⟫_ℝ - (γ / 2) * ‖z + 0‖ ^ 2
  have hg : HasFDerivAt g (innerSL ℝ (φ - γ • (aggregateSumCLM N d x + 0)))
      (aggregateSumCLM N d x) :=
    hasFDerivAt_inner_sub_half_norm_sq φ 0 γ (aggregateSumCLM N d x)
  have hcomp : HasFDerivAt (g ∘ aggregateSumCLM N d)
      ((innerSL ℝ (φ - γ • (aggregateSumCLM N d x + 0))).comp (aggregateSumCLM N d)) x :=
    hg.comp x (aggregateSumCLM N d).hasFDerivAt
  have hfun : g ∘ aggregateSumCLM N d = aggregatePotential φ γ := by
    ext y
    simp only [g, Function.comp_apply, aggregateSumCLM_apply, add_zero, aggregatePotential_def,
      inner_sum]
  rw [hfun] at hcomp
  convert hcomp using 1
  ext w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, aggregateSumCLM_apply,
    add_zero, PiLp.inner_apply, aggregateGrad_apply, inner_sum]

/-- `aggregatePotential φ γ` has Riesz gradient `aggregateGrad φ γ x` at every
$x \in \mathcal{X}$. -/
theorem hasGradientAt_aggregatePotential {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) :
    HasGradientAt (aggregatePotential φ γ) (aggregateGrad φ γ x) x :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_aggregatePotential φ γ x)

/-- Exact inner-product identity for `aggregateGrad φ γ`:
$\langle \mathbf{x}' - \mathbf{x}, \mathbf{v}(\mathbf{x}') - \mathbf{v}(\mathbf{x})\rangle =
-\gamma \left\|\sum_{n=1}^N (x'_n - x_n)\right\|^2$. -/
theorem inner_aggregateGrad_sub {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x x' : ProfileSpace N d) :
    ⟪x' - x, aggregateGrad φ γ x' - aggregateGrad φ γ x⟫_ℝ =
      -γ * ‖∑ n : Fin N, (x' n - x n)‖ ^ 2 := by
  have hdiff : ∀ n : Fin N,
      (aggregateGrad φ γ x' - aggregateGrad φ γ x) n =
        -γ • ∑ m : Fin N, (x' m - x m) := by
    intro n
    rw [PiLp.sub_apply, aggregateGrad_apply, aggregateGrad_apply, sub_sub_sub_cancel_left,
      ← neg_sub, ← smul_sub, ← Finset.sum_sub_distrib, neg_smul]
  rw [PiLp.inner_apply]
  simp only [hdiff, PiLp.sub_apply]
  rw [← sum_inner, real_inner_smul_right, real_inner_self_eq_norm_sq]

/-- Exact norm-square identity for `aggregateGrad φ γ`:
$\|\mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x}')\|^2 =
N \gamma^2 \left\|\sum_{n=1}^N (x_n - x'_n)\right\|^2$. -/
theorem norm_aggregateGrad_sub_sq {N d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x x' : ProfileSpace N d) :
    ‖aggregateGrad φ γ x - aggregateGrad φ γ x'‖ ^ 2 =
      (N : ℝ) * γ ^ 2 * ‖∑ n : Fin N, (x n - x' n)‖ ^ 2 := by
  have hdiff : ∀ n : Fin N,
      (aggregateGrad φ γ x - aggregateGrad φ γ x') n =
        -γ • ∑ m : Fin N, (x m - x' m) := by
    intro n
    rw [PiLp.sub_apply, aggregateGrad_apply, aggregateGrad_apply, sub_sub_sub_cancel_left,
      ← neg_sub, ← smul_sub, ← Finset.sum_sub_distrib, neg_smul]
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Cauchy–Schwarz bound relating the norm of the sum of player actions to the joint profile norm:
$\left\|\sum_{n=1}^N v_n\right\|^2 \le N \|\mathbf{v}\|^2$ for all
$\mathbf{v} \in \text{ProfileSpace } N\ d$. -/
theorem norm_sum_profile_sq_le {N d : ℕ} (v : ProfileSpace N d) :
    ‖∑ n : Fin N, v n‖ ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
  rcases eq_or_ne (‖∑ n : Fin N, v n‖) 0 with h0 | hne
  · rw [h0, zero_pow two_ne_zero]
    positivity
  · have hpos : 0 < ‖∑ n : Fin N, v n‖ ^ 2 := sq_pos_of_ne_zero hne
    let w : ProfileSpace N d := WithLp.toLp 2 (fun _ : Fin N ↦ ∑ m : Fin N, v m)
    have hinner : ⟪v, w⟫_ℝ = ‖∑ n : Fin N, v n‖ ^ 2 := by
      rw [PiLp.inner_apply]
      simp only [w]
      rw [← sum_inner, real_inner_self_eq_norm_sq]
    have hwnorm : ‖w‖ ^ 2 = (N : ℝ) * ‖∑ n : Fin N, v n‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [w]
    have hcs : ‖∑ n : Fin N, v n‖ ^ 2 ≤ ‖v‖ * ‖w‖ :=
      hinner ▸ real_inner_le_norm v w
    have hsq : (‖∑ n : Fin N, v n‖ ^ 2) ^ 2 ≤ (‖v‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ hpos.le hcs 2
    rw [mul_pow, hwnorm] at hsq
    nlinarith

/-- For $\gamma > 0$, `aggregatePotential φ γ` is concave on $\mathcal{X}$
(Section II-A.2, line 264). -/
theorem concaveOn_aggregatePotential {N d : ℕ} (φ : ActionSpace d) {γ : ℝ} (hγ : 0 < γ) :
    ConcaveOn ℝ (univ : Set (ProfileSpace N d)) (aggregatePotential (N := N) φ γ) := by
  rw [← neg_convexOn_iff]
  change ConvexOn ℝ univ (fun x : ProfileSpace N d ↦ -aggregatePotential φ γ x)
  have hderiv : ∀ x ∈ (univ : Set (ProfileSpace N d)),
      HasFDerivWithinAt (fun z ↦ -aggregatePotential φ γ z)
        (-innerSL ℝ (aggregateGrad φ γ x)) univ x := by
    intro x _
    exact ((hasFDerivAt_aggregatePotential φ γ x).neg).hasFDerivWithinAt
  rw [convexOn_iff_fderiv_mono_of_hasFDerivWithinAt convex_univ hderiv]
  intro x _ y _
  have heq : ((-innerSL ℝ (aggregateGrad φ γ x)) - (-innerSL ℝ (aggregateGrad φ γ y))) (x - y) =
      -⟪x - y, aggregateGrad φ γ x - aggregateGrad φ γ y⟫_ℝ := by
    simp only [FunLike.coe_sub, FunLike.coe_neg, Pi.sub_apply,
      Pi.neg_apply, innerSL_apply_apply, inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  change 0 ≤ ((-innerSL ℝ (aggregateGrad φ γ x)) - (-innerSL ℝ (aggregateGrad φ γ y))) (x - y)
  rw [heq, inner_aggregateGrad_sub]
  have hnn : 0 ≤ γ * ‖∑ n : Fin N, (x n - y n)‖ ^ 2 := by positivity
  linarith

/-- For $\gamma > 0$, `aggregateGrad φ γ` is $(\gamma N)$-Lipschitz in norm:
$\|\mathbf{v}(\mathbf{x}) - \mathbf{v}(\mathbf{x}')\| \le (\gamma N) \|\mathbf{x} - \mathbf{x}'\|$
(Section II-A.2, line 264). -/
theorem norm_aggregateGrad_sub_le {N d : ℕ} (φ : ActionSpace d) {γ : ℝ} (hγ : 0 < γ)
    (x x' : ProfileSpace N d) :
    ‖aggregateGrad φ γ x - aggregateGrad φ γ x'‖ ≤ (γ * (N : ℝ)) * ‖x - x'‖ := by
  have hsq : ‖aggregateGrad φ γ x - aggregateGrad φ γ x'‖ ^ 2 ≤
      ((γ * (N : ℝ)) * ‖x - x'‖) ^ 2 := by
    rw [norm_aggregateGrad_sub_sq]
    have hsum : ‖∑ n : Fin N, (x n - x' n)‖ ^ 2 ≤ (N : ℝ) * ‖x - x'‖ ^ 2 :=
      norm_sum_profile_sq_le (x - x')
    have hcoeff : 0 ≤ (N : ℝ) * γ ^ 2 := by positivity
    calc (N : ℝ) * γ ^ 2 * ‖∑ n : Fin N, (x n - x' n)‖ ^ 2
        ≤ (N : ℝ) * γ ^ 2 * ((N : ℝ) * ‖x - x'‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum hcoeff
      _ = ((γ * (N : ℝ)) * ‖x - x'‖) ^ 2 := by ring
  have habs := sq_le_sq.mp hsq
  have hrhs : 0 ≤ (γ * (N : ℝ)) * ‖x - x'‖ := by positivity
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs] at habs

/-- For $\gamma > 0$ and $N > 0$ (`[NeZero N]`), the concave aggregate game gradient operator
`aggregateGrad φ γ` is $(1 / (\gamma N))$-co-coercive (Section II-A.2, lines 248 & 264). -/
theorem isCocoerciveGameOp_aggregateGrad {N d : ℕ} [NeZero N] (φ : ActionSpace d) {γ : ℝ}
    (hγ : 0 < γ) :
    IsCocoerciveGameOp (1 / (γ * (N : ℝ))) (aggregateGrad (N := N) φ γ) := by
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  exact isCocoerciveGameOp_of_concave_potential (mul_pos hγ hN)
    (concaveOn_aggregatePotential φ hγ) (hasFDerivAt_aggregatePotential φ γ)
    (norm_aggregateGrad_sub_le φ hγ)

/-- For $\gamma > 0$ and $N > 0$ (`[NeZero N]`), the Nash equilibrium set $\mathcal{X}^*$ of the
concave aggregate game is the affine subspace
$\left\{\mathbf{x} \in \mathbb{R}^{Nd} \;\middle|\; \sum_{n=1}^N x_n = \gamma^{-1} \phi\right\}$
(Section II-A.2, lines 265–273). -/
theorem nashEqSet_aggregateGrad {N d : ℕ} [NeZero N] (φ : ActionSpace d) {γ : ℝ}
    (hγ : 0 < γ) :
    nashEqSet (aggregateGrad (N := N) φ γ) =
      {x : ProfileSpace N d | ∑ n : Fin N, x n = γ⁻¹ • φ} := by
  ext x
  simp only [mem_nashEqSet_iff, mem_ofPred_eq]
  have h0 : Fin N := ⟨0, NeZero.pos N⟩
  constructor
  · intro hx
    have hx0 := congrArg (fun v : ProfileSpace N d ↦ v h0) hx
    simp only [aggregateGrad_apply, PiLp.zero_apply, sub_eq_zero] at hx0
    have hsmul := congrArg (γ⁻¹ • ·) hx0.symm
    simpa [inv_smul_smul₀ hγ.ne'] using hsmul
  · intro hx
    ext n j
    simp [aggregateGrad_apply, hx, smul_inv_smul₀ hγ.ne']

/-- For $\gamma > 0$ and $N > 0$ (`[NeZero N]`), the Nash equilibrium set of the concave aggregate
game is nonempty (satisfying Assumption 1, Section III, lines 281–282). -/
theorem nonempty_nashEqSet_aggregateGrad {N d : ℕ} [NeZero N] (φ : ActionSpace d) {γ : ℝ}
    (hγ : 0 < γ) :
    (nashEqSet (aggregateGrad (N := N) φ γ)).Nonempty := by
  rw [nashEqSet_aggregateGrad (N := N) φ hγ]
  let n0 : Fin N := ⟨0, NeZero.pos N⟩
  refine ⟨WithLp.toLp 2 (Function.update (0 : Fin N → ActionSpace d) n0 (γ⁻¹ • φ)), ?_⟩
  rw [mem_ofPred_eq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n0)]
  have hrest :
      ∑ m ∈ Finset.univ.erase n0,
        (WithLp.toLp 2 (Function.update (0 : Fin N → ActionSpace d) n0 (γ⁻¹ • φ)) :
          ProfileSpace N d) m = 0 := by
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m ≠ n0 := Finset.ne_of_mem_erase hm
    simp [hmn]
  rw [hrest, add_zero]
  simp

/-- Each player's utility function `aggregateUtility φ γ n` in the aggregate game is smooth
($C^1$), providing a concrete non-degenerate instantiation of `ContinuousGame N d`. -/
theorem contDiff_aggregateUtility {N d : ℕ} (φ : ActionSpace d) (γ : ℝ) (n : Fin N) :
    ContDiff ℝ 1 (aggregateUtility φ γ n) := by
  have h1 : ContDiff ℝ 1 (fun x : ProfileSpace N d ↦ ⟪φ, x n⟫_ℝ) :=
    ((innerSL ℝ φ).comp (PiLp.proj 2 (fun _ : Fin N ↦ ActionSpace d) n)).contDiff
  have hsum : ContDiff ℝ 1 (fun x : ProfileSpace N d ↦ ∑ m : Fin N, x m) := by
    have heq : (fun x : ProfileSpace N d ↦ ∑ m : Fin N, x m) = aggregateSumCLM N d := by
      ext x j
      simp
    rw [heq]
    exact (aggregateSumCLM N d).contDiff
  have hnorm_sq : ContDiff ℝ 1 (fun z : ActionSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) :=
    contDiff_one_iff_fderiv.mpr ⟨fun z ↦ (hasFDerivAt_half_norm_sq z).differentiableAt, by
      have hf : (fderiv ℝ fun z : ActionSpace d ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) =
          fun z ↦ innerSL ℝ z :=
        funext fun z ↦ (hasFDerivAt_half_norm_sq z).fderiv
      rw [hf]
      exact (innerSL ℝ (E := ActionSpace d)).continuous⟩
  have h2 : ContDiff ℝ 1 (fun x : ProfileSpace N d ↦
      γ * ((1 / 2 : ℝ) * ‖∑ m : Fin N, x m‖ ^ 2)) :=
    contDiff_const.mul (hnorm_sq.comp hsum)
  have hfun : aggregateUtility φ γ n =
      fun x : ProfileSpace N d ↦ ⟪φ, x n⟫_ℝ - γ * ((1 / 2 : ℝ) * ‖∑ m : Fin N, x m‖ ^ 2) := by
    ext x
    rw [aggregateUtility_def]
    ring
  rw [hfun]
  exact h1.sub h2

/-- The $N$-player concave aggregate game bundled as a `ContinuousGame N d` (Definition 1 &
Section II-A.2, lines 181–183 & 250–256). -/
@[nolint defsWithUnderscore]
noncomputable def aggregateContinuousGame (N : ℕ) {d : ℕ} (φ : ActionSpace d) (γ : ℝ) :
    ContinuousGame N d where
  u := aggregateUtility φ γ
  contDiff_u := contDiff_aggregateUtility φ γ

/-- The game gradient operator of `aggregateContinuousGame N φ γ` is `aggregateGrad φ γ`. -/
@[simp, grind =]
theorem aggregateContinuousGame_gameGrad (N : ℕ) {d : ℕ} (φ : ActionSpace d) (γ : ℝ)
    (x : ProfileSpace N d) :
    (aggregateContinuousGame N φ γ).gameGrad x = aggregateGrad φ γ x :=
  gameGrad_aggregateUtility φ γ x

end PotentialGames

end Papers.arxiv_2604_19065

