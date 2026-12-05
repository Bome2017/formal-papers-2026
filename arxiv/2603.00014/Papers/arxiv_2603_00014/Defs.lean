module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad S. Alkousa, Fedor S. Stonyakin,
   "Lipschitz-Free Mirror Descent Methods for Relatively Strongly Convex Functions with/without
   Absolute and Relative Inexactness", arXiv:2603.00014, https://arxiv.org/abs/2603.00014v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BregmanProximal
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Lipschitz-Free Mirror Descent

Core predicates and definitions for constrained optimization of relatively strongly convex
functions via mirror descent with exact or inexact subgradient information, following
Alkousa and Stonyakin (`arXiv:2603.00014v1`).

## Main declarations

- `Papers.arxiv_2603_00014.IsLipschitzOn`,
  `Papers.arxiv_2603_00014.isLipschitzOn_iff_lipschitzOnWith`: Lipschitz continuity on a domain
  `Q` and equivalence with Mathlib's `LipschitzOnWith`.
- `Papers.arxiv_2603_00014.IsSubgradientOn`, `Papers.arxiv_2603_00014.IsSubgradientOn.convexOn`:
  subgradient selection predicate on a domain `Q` and convexity of subdifferentiable functions.
- `Papers.arxiv_2603_00014.IsRelativelyStronglyConvexOn`,
  `Papers.arxiv_2603_00014.IsRelativelyStronglyConvexOn.isSubgradientOn_sub_mul`,
  `Papers.arxiv_2603_00014.IsRelativelyStronglyConvexOn.convexOn_sub_mul`: relative `μ`-strong
  convexity with respect to a Bregman potential `ψ` and convexity of `z ↦ f z - μ * ψ z`.
- `Papers.arxiv_2603_00014.IsMirrorDescentStep`, `Papers.arxiv_2603_00014.mirrorDescentSeq`:
  the mirror descent update relation and constructive sequence via `Optimization.bregmanProx`.
- `Papers.arxiv_2603_00014.weightedIterateAverage`,
  `Papers.arxiv_2603_00014.weightedIterateAverage_eq_inv_sum`: the linear-weight ergodic average
  `2 / (N * (N + 1)) • ∑ k ∈ Finset.Icc 1 N, k • x k`.
- `Papers.arxiv_2603_00014.IsRelativelyInexactSubgradOn`,
  `Papers.arxiv_2603_00014.IsAbsolutelyInexactSubgradOn`: relative and absolute subgradient
  inexactness models.

## Source correspondence

- `main.tex` (`arXiv:2603.00014v1`):
  - Section 2, Eq. `\eqref{lipschitz_cond}`: `IsLipschitzOn`,
    `isLipschitzOn_iff_lipschitzOnWith`.
  - Section 2, Eq. `\eqref{gfdsdfg8521}`: `IsRelativelyStronglyConvexOn`.
  - Section 3, Algorithm `\ref{alg_mirror_descent}`: `IsMirrorDescentStep`, `mirrorDescentSeq`.
  - Section 3, Eq. `\eqref{extime2_sub_strogly}` and line 174: `weightedIterateAverage`,
    `weightedIterateAverage_eq_inv_sum`.
  - Section 4, Eqs. `\eqref{inexact_grad}`–`\eqref{B_inexact_mirror}`:
    `IsRelativelyInexactSubgradOn`, `IsAbsolutelyInexactSubgradOn`.

## Formalization notes

None in definitions; see `Papers/arxiv_2603_00014/README.md` (`## Formalization Notes`) for
discrepancies in Eq. `\eqref{Fenchel_Young_ineq}` and Example `\ref{ex_1}`.
-/

public section

namespace Papers.arxiv_2603_00014

open Set Finset
open scoped BigOperators

section Lipschitz

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : E → ℝ` is Lipschitz continuous on `Q` with constant `M` if
`|f x - f y| ≤ M * ‖x - y‖` for all `x, y ∈ Q`. -/
def IsLipschitzOn (Q : Set E) (M : ℝ) (f : E → ℝ) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, |f x - f y| ≤ M * ‖x - y‖

/-- Definitional unfolding of `IsLipschitzOn`. -/
theorem isLipschitzOn_def (Q : Set E) (M : ℝ) (f : E → ℝ) :
    IsLipschitzOn Q M f = (∀ x ∈ Q, ∀ y ∈ Q, |f x - f y| ≤ M * ‖x - y‖) := by
  rfl

@[simp]
theorem isLipschitzOn_iff {Q : Set E} {M : ℝ} {f : E → ℝ} :
    IsLipschitzOn Q M f ↔ ∀ x ∈ Q, ∀ y ∈ Q, |f x - f y| ≤ M * ‖x - y‖ := by
  exact Iff.rfl

/-- Equivalence between `IsLipschitzOn Q M f` and Mathlib's
`LipschitzOnWith (Real.toNNReal M) f Q` when `0 ≤ M`. -/
theorem isLipschitzOn_iff_lipschitzOnWith {Q : Set E} {M : ℝ} (hM : 0 ≤ M) {f : E → ℝ} :
    IsLipschitzOn Q M f ↔ LipschitzOnWith (Real.toNNReal M) f Q := by
  rw [isLipschitzOn_iff, lipschitzOnWith_iff_dist_le_mul]
  simp only [dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal M hM]

end Lipschitz

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `g : E → StrongDual ℝ E` selects a subgradient of `f : E → ℝ` on `Q` if
`f x + g x (y - x) ≤ f y` for all `x, y ∈ Q`. -/
def IsSubgradientOn (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, f x + g x (y - x) ≤ f y

/-- Definitional unfolding of `IsSubgradientOn`. -/
theorem isSubgradientOn_def (Q : Set E) (f : E → ℝ) (g : E → StrongDual ℝ E) :
    IsSubgradientOn Q f g = (∀ x ∈ Q, ∀ y ∈ Q, f x + g x (y - x) ≤ f y) := by
  rfl

@[simp]
theorem isSubgradientOn_iff {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E} :
    IsSubgradientOn Q f g ↔ ∀ x ∈ Q, ∀ y ∈ Q, f x + g x (y - x) ≤ f y := by
  exact Iff.rfl

/-- Any function `f` admitting a subgradient selection `g` on a convex set `Q` is convex on
`Q`. -/
theorem IsSubgradientOn.convexOn {Q : Set E} {f : E → ℝ} {g : E → StrongDual ℝ E}
    (hQ : Convex ℝ Q) (hsub : IsSubgradientOn Q f g) :
    ConvexOn ℝ Q f := by
  refine ⟨hQ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z : E := a • x + b • y
  have hz : z ∈ Q := hQ hx hy ha hb hab
  have h1 := hsub z hz x hx
  have h2 := hsub z hz y hy
  have hcomb : a * g z (x - z) + b * g z (y - z) = 0 := by
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      calc
        a • (x - z) + b • (y - z) = (a • x + b • y) - (a + b) • z := by
          rw [smul_sub, smul_sub, add_smul]
          abel
        _ = z - (1 : ℝ) • z := by rw [hab]
        _ = 0 := by simp
    have hmap := congrArg (g z) hvec
    simpa [map_add, map_smul, smul_eq_mul] using hmap
  have hm1 : a * (f z + g z (x - z)) ≤ a * f x := mul_le_mul_of_nonneg_left h1 ha
  have hm2 : b * (f z + g z (y - z)) ≤ b * f y := mul_le_mul_of_nonneg_left h2 hb
  have hfz : a * f z + b * f z = f z := by
    calc
      a * f z + b * f z = (a + b) * f z := by ring
      _ = f z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- A function `f : E → ℝ` is `μ`-strongly convex relative to `ψ : E → ℝ` on `Q` with respect to a
subgradient selection `g : E → StrongDual ℝ E` if
`f x + g x (y - x) + μ * bregmanDivergence ψ y x ≤ f y` for all `x, y ∈ Q`. -/
def IsRelativelyStronglyConvexOn (Q : Set E) (μ : ℝ) (ψ f : E → ℝ)
    (g : E → StrongDual ℝ E) : Prop :=
  ∀ x ∈ Q, ∀ y ∈ Q, f x + g x (y - x) + μ * bregmanDivergence ψ y x ≤ f y

/-- Definitional unfolding of `IsRelativelyStronglyConvexOn`. -/
theorem isRelativelyStronglyConvexOn_def (Q : Set E) (μ : ℝ) (ψ f : E → ℝ)
    (g : E → StrongDual ℝ E) :
    IsRelativelyStronglyConvexOn Q μ ψ f g =
      (∀ x ∈ Q, ∀ y ∈ Q, f x + g x (y - x) + μ * bregmanDivergence ψ y x ≤ f y) := by
  rfl

@[simp]
theorem isRelativelyStronglyConvexOn_iff {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} :
    IsRelativelyStronglyConvexOn Q μ ψ f g ↔
      ∀ x ∈ Q, ∀ y ∈ Q, f x + g x (y - x) + μ * bregmanDivergence ψ y x ≤ f y := by
  exact Iff.rfl

/-- For any `μ : ℝ` (with no sign or differentiability assumptions), if `f` is relatively
`μ`-strongly convex with respect to `ψ` on `Q` with subgradient selection `g`, then
`z ↦ f z - μ * ψ z` admits the subgradient selection `z ↦ g z - μ • fderiv ℝ ψ z` on `Q`. -/
theorem IsRelativelyStronglyConvexOn.isSubgradientOn_sub_mul {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hf : IsRelativelyStronglyConvexOn Q μ ψ f g) :
    IsSubgradientOn Q (fun z ↦ f z - μ * ψ z) (fun z ↦ g z - μ • fderiv ℝ ψ z) := by
  intro x hx y hy
  have hrel := hf x hx y hy
  rw [bregmanDivergence_def] at hrel
  simp only [sub_apply, smul_apply, smul_eq_mul]
  linarith

/-- For any `μ : ℝ`, if `f` is relatively `μ`-strongly convex with respect to `ψ` on a convex set
`Q`, then `z ↦ f z - μ * ψ z` is convex on `Q`. -/
theorem IsRelativelyStronglyConvexOn.convexOn_sub_mul {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hQ : Convex ℝ Q)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g) :
    ConvexOn ℝ Q (fun z ↦ f z - μ * ψ z) :=
  hf.isSubgradientOn_sub_mul.convexOn hQ

/-- When `0 ≤ μ` and `ψ` is `1`-strongly convex and differentiable on `Q`, a function that is
relatively `μ`-strongly convex with respect to `ψ` satisfies the subgradient inequality on `Q`. -/
theorem IsRelativelyStronglyConvexOn.isSubgradientOn {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hf : IsRelativelyStronglyConvexOn Q μ ψ f g)
    (hμ : 0 ≤ μ) (hψ_sc : StrongConvexOn Q 1 ψ) (hψ_diff : ∀ x ∈ Q, DifferentiableAt ℝ ψ x) :
    IsSubgradientOn Q f g := by
  intro x hx y hy
  have hrel := hf x hx y hy
  have hbreg := Optimization.bregmanDivergence_ge_half_mul_norm_sq hψ_sc hy hx (hψ_diff x hx)
  have hnorm_nn : 0 ≤ (1 : ℝ) / 2 * ‖y - x‖ ^ 2 := by positivity
  have hmul_nn : 0 ≤ μ * bregmanDivergence ψ y x := mul_nonneg hμ (hnorm_nn.trans hbreg)
  linarith

/-- Any function `f` that is relatively `μ`-strongly convex (`0 ≤ μ`) with respect to a
`1`-strongly convex differentiable prox-function `ψ` on a convex set `Q` is convex on `Q`. -/
theorem IsRelativelyStronglyConvexOn.convexOn {Q : Set E} {μ : ℝ} {ψ f : E → ℝ}
    {g : E → StrongDual ℝ E} (hQ : Convex ℝ Q)
    (hf : IsRelativelyStronglyConvexOn Q μ ψ f g) (hμ : 0 ≤ μ)
    (hψ_sc : StrongConvexOn Q 1 ψ) (hψ_diff : ∀ x ∈ Q, DifferentiableAt ℝ ψ x) :
    ConvexOn ℝ Q f :=
  (hf.isSubgradientOn hμ hψ_sc hψ_diff).convexOn hQ

/-- A sequence `x : ℕ → E` follows the mirror descent update on `Q` with prox-function `ψ`,
direction map `g : E → StrongDual ℝ E`, and step sizes `γ : ℕ → ℝ` if `x 1 ∈ Q` and for every
`k ≥ 1`, `x (k + 1) ∈ Q` minimizes `y ↦ g (x k) y + (1 / γ k) * bregmanDivergence ψ y (x k)`
over `Q`. -/
def IsMirrorDescentStep (Q : Set E) (ψ : E → ℝ) (g : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x : ℕ → E) : Prop :=
  x 1 ∈ Q ∧ ∀ k : ℕ, 1 ≤ k →
    x (k + 1) ∈ Q ∧
      IsMinOn (Optimization.bregmanProxObj ψ (g (x k)) (1 / γ k) (x k)) Q (x (k + 1))

/-- Definitional unfolding of `IsMirrorDescentStep`. -/
theorem isMirrorDescentStep_def (Q : Set E) (ψ : E → ℝ) (g : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x : ℕ → E) :
    IsMirrorDescentStep Q ψ g γ x =
      (x 1 ∈ Q ∧ ∀ k : ℕ, 1 ≤ k →
        x (k + 1) ∈ Q ∧
          IsMinOn (Optimization.bregmanProxObj ψ (g (x k)) (1 / γ k) (x k)) Q (x (k + 1))) := by
  rfl

/-- Equivalence unfolding `IsMirrorDescentStep`. -/
theorem isMirrorDescentStep_iff {Q : Set E} {ψ : E → ℝ} {g : E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {x : ℕ → E} :
    IsMirrorDescentStep Q ψ g γ x ↔
      x 1 ∈ Q ∧ ∀ k : ℕ, 1 ≤ k →
        x (k + 1) ∈ Q ∧
          IsMinOn (Optimization.bregmanProxObj ψ (g (x k)) (1 / γ k) (x k)) Q (x (k + 1)) := by
  exact Iff.rfl

/-- The initial iterate `x 1` of a mirror descent sequence lies in `Q`. -/
theorem IsMirrorDescentStep.mem_one {Q : Set E} {ψ : E → ℝ} {g : E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {x : ℕ → E} (hx : IsMirrorDescentStep Q ψ g γ x) :
    x 1 ∈ Q :=
  hx.1

/-- For `1 ≤ k`, the successor iterate `x (k + 1)` of a mirror descent sequence lies in `Q`. -/
theorem IsMirrorDescentStep.mem_succ {Q : Set E} {ψ : E → ℝ} {g : E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {x : ℕ → E} (hx : IsMirrorDescentStep Q ψ g γ x) {k : ℕ} (hk : 1 ≤ k) :
    x (k + 1) ∈ Q :=
  (hx.2 k hk).1

/-- For `1 ≤ k`, `x (k + 1)` minimizes the Bregman proximal subproblem at `x k` over `Q`. -/
theorem IsMirrorDescentStep.isMinOn {Q : Set E} {ψ : E → ℝ} {g : E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {x : ℕ → E} (hx : IsMirrorDescentStep Q ψ g γ x) {k : ℕ} (hk : 1 ≤ k) :
    IsMinOn (Optimization.bregmanProxObj ψ (g (x k)) (1 / γ k) (x k)) Q (x (k + 1)) :=
  (hx.2 k hk).2

/-- Every iterate `x k` (`k ≥ 1`) of a mirror descent sequence lies in `Q`. -/
theorem IsMirrorDescentStep.mem {Q : Set E} {ψ : E → ℝ} {g : E → StrongDual ℝ E}
    {γ : ℕ → ℝ} {x : ℕ → E} (hx : IsMirrorDescentStep Q ψ g γ x) :
    ∀ k : ℕ, 1 ≤ k → x k ∈ Q := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using hx.1
  | succ m _ =>
    have h1 : 1 ≤ 1 + m := by omega
    simpa [Nat.add_assoc] using (hx.2 (1 + m) h1).1

/-- Explicit constructive mirror descent sequence defined recursively via
`Optimization.bregmanProx`. -/
noncomputable def mirrorDescentSeq (Q : Set E) (ψ : E → ℝ) (g : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) : ℕ → E
  | 0 => x₁
  | 1 => x₁
  | k + 1 =>
    let xk := mirrorDescentSeq Q ψ g γ x₁ k
    Optimization.bregmanProx Q ψ (g xk) (1 / γ k) xk

/-- Base case `mirrorDescentSeq Q ψ g γ x₁ 0 = x₁`. -/
@[simp]
theorem mirrorDescentSeq_zero (Q : Set E) (ψ : E → ℝ) (g : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) :
    mirrorDescentSeq Q ψ g γ x₁ 0 = x₁ := by
  rfl

/-- Base case `mirrorDescentSeq Q ψ g γ x₁ 1 = x₁`. -/
@[simp]
theorem mirrorDescentSeq_one (Q : Set E) (ψ : E → ℝ) (g : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) :
    mirrorDescentSeq Q ψ g γ x₁ 1 = x₁ := by
  rfl

/-- Recursive step `mirrorDescentSeq Q ψ g γ x₁ (k + 1)` for `1 ≤ k`. -/
theorem mirrorDescentSeq_succ_of_one_le (Q : Set E) (ψ : E → ℝ) (g : E → StrongDual ℝ E)
    (γ : ℕ → ℝ) (x₁ : E) {k : ℕ} (hk : 1 ≤ k) :
    mirrorDescentSeq Q ψ g γ x₁ (k + 1) =
      Optimization.bregmanProx Q ψ (g (mirrorDescentSeq Q ψ g γ x₁ k)) (1 / γ k)
        (mirrorDescentSeq Q ψ g γ x₁ k) := by
  cases k with
  | zero => omega
  | succ m => rfl

/-- On a compact set `Q` with continuous prox-function `ψ` and initial point `x₁ ∈ Q`, the
explicit sequence `mirrorDescentSeq Q ψ g γ x₁` satisfies `IsMirrorDescentStep`. -/
theorem mirrorDescentSeq_isMirrorDescentStep {Q : Set E} {ψ : E → ℝ}
    (g : E → StrongDual ℝ E) (γ : ℕ → ℝ) {x₁ : E} (hx₁ : x₁ ∈ Q)
    (hQ_comp : IsCompact Q) (hψ_cont : ContinuousOn ψ Q) :
    IsMirrorDescentStep Q ψ g γ (mirrorDescentSeq Q ψ g γ x₁) := by
  refine ⟨hx₁, fun k hk ↦ ?_⟩
  rw [mirrorDescentSeq_succ_of_one_le Q ψ g γ x₁ hk]
  have hQ_ne : Q.Nonempty := ⟨x₁, hx₁⟩
  set xk := mirrorDescentSeq Q ψ g γ x₁ k
  exact ⟨Optimization.bregmanProx_mem (g xk) (1 / γ k) xk hQ_comp hQ_ne hψ_cont,
    Optimization.isMinOn_bregmanProx (g xk) (1 / γ k) xk hQ_comp hQ_ne hψ_cont⟩

/-- Closed-form sum `∑ k ∈ Finset.Icc 1 N, (k : ℝ) = N * (N + 1) / 2`. -/
theorem sum_Icc_nat_cast (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

/-- The linearly-weighted ergodic iterate average
`xHat_N = (2 / (N * (N + 1))) • ∑ k ∈ Finset.Icc 1 N, k • x k`. -/
noncomputable def weightedIterateAverage (x : ℕ → E) (N : ℕ) : E :=
  ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) • ∑ k ∈ Finset.Icc 1 N, (k : ℝ) • x k

/-- Definitional unfolding of `weightedIterateAverage`. -/
theorem weightedIterateAverage_def (x : ℕ → E) (N : ℕ) :
    weightedIterateAverage x N =
      ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) • ∑ k ∈ Finset.Icc 1 N, (k : ℝ) • x k := by
  rfl

/-- Equivalence of `weightedIterateAverage x N` with
`(∑ k ∈ Finset.Icc 1 N, (k : ℝ))⁻¹ • ∑ k ∈ Finset.Icc 1 N, (k : ℝ) • x k` for `1 ≤ N`
(`main.tex:174`). -/
theorem weightedIterateAverage_eq_inv_sum (x : ℕ → E) {N : ℕ} (hN : 1 ≤ N) :
    weightedIterateAverage x N =
      (∑ k ∈ Finset.Icc 1 N, (k : ℝ))⁻¹ • ∑ k ∈ Finset.Icc 1 N, (k : ℝ) • x k := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [weightedIterateAverage_def, sum_Icc_nat_cast]
  congr 1
  field_simp [hN_pos.ne']

/-- For `1 ≤ N`, if `Q` is convex and `x k ∈ Q` for all `1 ≤ k ≤ N`, then
`weightedIterateAverage x N ∈ Q`. -/
theorem weightedIterateAverage_mem {Q : Set E} (hQ : Convex ℝ Q) {x : ℕ → E} {N : ℕ}
    (hN : 1 ≤ N) (hx : ∀ k ∈ Finset.Icc 1 N, x k ∈ Q) :
    weightedIterateAverage x N ∈ Q := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  let w : ℕ → ℝ := fun k ↦ (2 * (k : ℝ)) / ((N : ℝ) * ((N : ℝ) + 1))
  have hw_nonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤ w k := fun k _ ↦ by
    dsimp [w]
    positivity
  have hw_sum : ∑ k ∈ Finset.Icc 1 N, w k = 1 := by
    dsimp [w]
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_Icc_nat_cast]
    field_simp [hden_pos.ne']
  have hcomb : weightedIterateAverage x N = ∑ k ∈ Finset.Icc 1 N, w k • x k := by
    rw [weightedIterateAverage_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [w]
    rw [smul_smul]
    congr 1
    ring
  rw [hcomb]
  exact hQ.sum_mem hw_nonneg hw_sum hx

/-- Jensen's inequality for `weightedIterateAverage x N` and a function `f` convex on `Q`. -/
theorem ConvexOn.map_weightedIterateAverage_le {Q : Set E} {f : E → ℝ} (hf : ConvexOn ℝ Q f)
    {x : ℕ → E} {N : ℕ} (hN : 1 ≤ N) (hx : ∀ k ∈ Finset.Icc 1 N, x k ∈ Q) :
    f (weightedIterateAverage x N) ≤
      ((2 : ℝ) / ((N : ℝ) * ((N : ℝ) + 1))) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * f (x k) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) + 1) := by positivity
  let w : ℕ → ℝ := fun k ↦ (2 * (k : ℝ)) / ((N : ℝ) * ((N : ℝ) + 1))
  have hw_nonneg : ∀ k ∈ Finset.Icc 1 N, 0 ≤ w k := fun k _ ↦ by
    dsimp [w]
    positivity
  have hw_sum : ∑ k ∈ Finset.Icc 1 N, w k = 1 := by
    dsimp [w]
    simp_rw [div_eq_mul_inv, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, sum_Icc_nat_cast]
    field_simp [hden_pos.ne']
  have hcomb : weightedIterateAverage x N = ∑ k ∈ Finset.Icc 1 N, w k • x k := by
    rw [weightedIterateAverage_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [w]
    rw [smul_smul]
    congr 1
    ring
  rw [hcomb]
  have hj := hf.map_sum_le hw_nonneg hw_sum hx
  refine hj.trans_eq ?_
  dsimp [w]
  simp_rw [div_eq_mul_inv, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [mul_left_comm _ (((N : ℝ) * ((N : ℝ) + 1))⁻¹)]
  rw [← Finset.mul_sum]

/-- Relative subgradient inexactness on `Q` with parameter `α ∈ [0, 1)`:
`‖gtilde x - g x‖ ≤ α * ‖g x‖` for all `x ∈ Q`. -/
def IsRelativelyInexactSubgradOn (Q : Set E) (α : ℝ)
    (g gtilde : E → StrongDual ℝ E) : Prop :=
  0 ≤ α ∧ α < 1 ∧ ∀ x ∈ Q, ‖gtilde x - g x‖ ≤ α * ‖g x‖

/-- Definitional unfolding of `IsRelativelyInexactSubgradOn`. -/
theorem isRelativelyInexactSubgradOn_def (Q : Set E) (α : ℝ)
    (g gtilde : E → StrongDual ℝ E) :
    IsRelativelyInexactSubgradOn Q α g gtilde =
      (0 ≤ α ∧ α < 1 ∧ ∀ x ∈ Q, ‖gtilde x - g x‖ ≤ α * ‖g x‖) := by
  rfl

@[simp]
theorem isRelativelyInexactSubgradOn_iff {Q : Set E} {α : ℝ}
    {g gtilde : E → StrongDual ℝ E} :
    IsRelativelyInexactSubgradOn Q α g gtilde ↔
      0 ≤ α ∧ α < 1 ∧ ∀ x ∈ Q, ‖gtilde x - g x‖ ≤ α * ‖g x‖ := by
  exact Iff.rfl

/-- Under relative inexactness with parameter `α`, `‖gtilde x‖ ≤ (1 + α) * ‖g x‖` for `x ∈ Q`. -/
theorem IsRelativelyInexactSubgradOn.norm_le {Q : Set E} {α : ℝ}
    {g gtilde : E → StrongDual ℝ E} (h : IsRelativelyInexactSubgradOn Q α g gtilde)
    {x : E} (hx : x ∈ Q) :
    ‖gtilde x‖ ≤ (1 + α) * ‖g x‖ := by
  have htri : ‖gtilde x‖ ≤ ‖g x‖ + ‖gtilde x - g x‖ := norm_le_insert' (gtilde x) (g x)
  have herr := h.2.2 x hx
  linarith

/-- Absolute subgradient inexactness on `Q` with parameter `Δ ≥ 0`:
`‖gtilde x - g x‖ ≤ Δ` for all `x ∈ Q`. -/
def IsAbsolutelyInexactSubgradOn (Q : Set E) (Δ : ℝ)
    (g gtilde : E → StrongDual ℝ E) : Prop :=
  0 ≤ Δ ∧ ∀ x ∈ Q, ‖gtilde x - g x‖ ≤ Δ

/-- Definitional unfolding of `IsAbsolutelyInexactSubgradOn`. -/
theorem isAbsolutelyInexactSubgradOn_def (Q : Set E) (Δ : ℝ)
    (g gtilde : E → StrongDual ℝ E) :
    IsAbsolutelyInexactSubgradOn Q Δ g gtilde =
      (0 ≤ Δ ∧ ∀ x ∈ Q, ‖gtilde x - g x‖ ≤ Δ) := by
  rfl

@[simp]
theorem isAbsolutelyInexactSubgradOn_iff {Q : Set E} {Δ : ℝ}
    {g gtilde : E → StrongDual ℝ E} :
    IsAbsolutelyInexactSubgradOn Q Δ g gtilde ↔
      0 ≤ Δ ∧ ∀ x ∈ Q, ‖gtilde x - g x‖ ≤ Δ := by
  exact Iff.rfl

/-- Under absolute inexactness with parameter `Δ`, `‖gtilde x‖ ≤ Δ + ‖g x‖` for `x ∈ Q`. -/
theorem IsAbsolutelyInexactSubgradOn.norm_le {Q : Set E} {Δ : ℝ}
    {g gtilde : E → StrongDual ℝ E} (h : IsAbsolutelyInexactSubgradOn Q Δ g gtilde)
    {x : E} (hx : x ∈ Q) :
    ‖gtilde x‖ ≤ Δ + ‖g x‖ := by
  have htri : ‖gtilde x‖ ≤ ‖g x‖ + ‖gtilde x - g x‖ := norm_le_insert' (gtilde x) (g x)
  have herr := h.2 x hx
  linarith

end NormedSpace

end Papers.arxiv_2603_00014
