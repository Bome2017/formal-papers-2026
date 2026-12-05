module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. Geremew, V. S. T. Long,
   N. M. Nam, and A. Solano-Herrera, "Solving Regularized Multifacility Location
   Problems with Unknown Number of Centers via Difference-of-Convex Optimization",
   arXiv:2601.16576 (v1), https://arxiv.org/abs/2601.16576. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2601_16576/README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2601_16576.ExistenceClustering
public import Papers.arxiv_2601_16576.SmoothingDC
public import Papers.arxiv_2601_16576.HessianSmoothness

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# DCA-Type Algorithms, Regularity of `h_μ`, and Monotone Stationarity Convergence

Computational DCA schemes for minimizing the smoothed gauge multifacility objective
`f_μ = g_μ - h_μ` — basic DCA, Boosted DCA (BDCA) with backtracking line search, Multi-step
Inertial DCA (M-IDCA), and Laplacian DCA with automatic prototype deletion (LDCA-K) — together with
local Lipschitz continuity of `h_μ` and global monotone-descent and stationarity convergence of DCA
iterates (`arXiv:2601.16576v1`, Sections 5 and 6).

## Main declarations

* Regularity of `h_μ`: `Papers.arxiv_2601_16576.locallyLipschitz_dcaConcavePart`,
  `Papers.arxiv_2601_16576.continuous_dcaConcavePart`,
  `Papers.arxiv_2601_16576.convexOn_and_locallyLipschitz_dcaConcavePart`.
* Basic DCA: `Papers.arxiv_2601_16576.IsDCACriticalPoint`,
  `Papers.arxiv_2601_16576.IsDCASequence`, `Papers.arxiv_2601_16576.dcaStep`,
  `Papers.arxiv_2601_16576.dcaIterates`, `Papers.arxiv_2601_16576.isDCASequence_dcaIterates`,
  `Papers.arxiv_2601_16576.isDCACriticalPoint_of_dca_step_eq`.
* Boosted DCA and Multi-step Inertial DCA:
  `Papers.arxiv_2601_16576.dcaDirection`, `Papers.arxiv_2601_16576.IsBDCAStep`,
  `Papers.arxiv_2601_16576.bdca_ray_descent_bound`,
  `Papers.arxiv_2601_16576.bdca_backtracking_terminates`,
  `Papers.arxiv_2601_16576.inertialExtrapolation`, `Papers.arxiv_2601_16576.IsMIDCASequence`,
  `Papers.arxiv_2601_16576.antitone_smoothedObjective_of_isMIDCASequence`.
* Prototype deletion: `Papers.arxiv_2601_16576.activePrototypes`,
  `Papers.arxiv_2601_16576.card_activePrototypes_le_min`,
  `Papers.arxiv_2601_16576.prunedCenters`,
  `Papers.arxiv_2601_16576.dataFidelity_prunedCenters_eq`,
  `Papers.arxiv_2601_16576.fusionPenalty_prunedCenters_le`,
  `Papers.arxiv_2601_16576.objective_prunedCenters_le`.
* Monotone descent and stationarity:
  `Papers.arxiv_2601_16576.mem_hilbertSubdiff_of_tendsto`,
  `Papers.arxiv_2601_16576.exists_linear_lower_bound_smoothedGauge`,
  `Papers.arxiv_2601_16576.tendsto_smoothedObjective_cobounded_atTop`,
  `Papers.arxiv_2601_16576.isBounded_sublevel_smoothedObjective`,
  `Papers.arxiv_2601_16576.dca_descent_step`,
  `Papers.arxiv_2601_16576.antitone_smoothedObjective_of_isDCASequence`,
  `Papers.arxiv_2601_16576.exists_tendsto_smoothedObjective_of_isDCASequence`,
  `Papers.arxiv_2601_16576.isBounded_range_of_isDCASequence`,
  `Papers.arxiv_2601_16576.summable_norm_sub_sq_of_isDCASequence`,
  `Papers.arxiv_2601_16576.tendsto_norm_sub_of_isDCASequence`,
  `Papers.arxiv_2601_16576.isDCACriticalPoint_of_mapClusterPt`,
  `Papers.arxiv_2601_16576.exists_mapClusterPt_isDCACriticalPoint_of_isDCASequence`,
  `Papers.arxiv_2601_16576.dca_convergence`,
  `Papers.arxiv_2601_16576.dca_convergence_dcaIterates`.

## Source correspondence

* `\label{alg:DCA}`, `\label{alg:LDCA-K}`:
  Section 5 of `arXiv:2601.16576v1`.
* `\label{pro:hconvex-special}`: `Papers.arxiv_2601_16576.convexOn_univ_dcaConcavePart`,
  `Papers.arxiv_2601_16576.locallyLipschitz_dcaConcavePart`,
  `Papers.arxiv_2601_16576.convexOn_and_locallyLipschitz_dcaConcavePart`.
* `\label{thm:dca-convergence-special}`: `Papers.arxiv_2601_16576.dca_descent_step`,
  `Papers.arxiv_2601_16576.isBounded_range_of_isDCASequence`,
  `Papers.arxiv_2601_16576.antitone_smoothedObjective_of_isDCASequence`,
  `Papers.arxiv_2601_16576.exists_tendsto_smoothedObjective_of_isDCASequence`,
  `Papers.arxiv_2601_16576.isDCACriticalPoint_of_mapClusterPt`,
  `Papers.arxiv_2601_16576.dca_convergence`.
-/

public section
namespace Papers.arxiv_2601_16576
open Set Filter Optimization
open scoped InnerProductSpace Topology NNReal
local notation:max "Euc" => EuclideanSpace ℝ
local notation:max "EMat" => EuclideanMatrix

/-! ### 1. Convexity and local Lipschitz regularity of `h_μ` -/

section ConcavePartRegularity
variable {n k d : ℕ} [NeZero k]
/-- Local Lipschitz continuity of the subtracted smoothed DC component `dcaConcavePart F mu A` on
`EuclideanMatrix k d` for `0 < mu`. -/
theorem locallyLipschitz_dcaConcavePart (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) : LocallyLipschitz (dcaConcavePart F mu A (k := k)) :=
  (convexOn_univ_dcaConcavePart F hmu A).locallyLipschitz
/-- Global continuity of `dcaConcavePart F mu A` on `EuclideanMatrix k d` for `0 < mu`. -/
theorem continuous_dcaConcavePart (F : Set (Euc (Fin d))) {mu : ℝ} (hmu : 0 < mu) (A : EMat n d) :
    Continuous (dcaConcavePart F mu A (k := k)) :=
  (locallyLipschitz_dcaConcavePart F hmu A).continuous
/-- Combined convexity and local Lipschitz regularity of `dcaConcavePart F mu A` on
`EuclideanMatrix k d` for `0 < mu`. -/
theorem convexOn_and_locallyLipschitz_dcaConcavePart (F : Set (Euc (Fin d))) {mu : ℝ}
    (hmu : 0 < mu) (A : EMat n d) :
    ConvexOn ℝ Set.univ (dcaConcavePart F mu A (k := k)) ∧
      LocallyLipschitz (dcaConcavePart F mu A (k := k)) :=
  ⟨convexOn_univ_dcaConcavePart F hmu A, locallyLipschitz_dcaConcavePart F hmu A⟩
/-- Continuity of `smoothedObjective F lam mu A` on `EuclideanMatrix k d` for `0 < mu`. -/
theorem continuous_smoothedObjective (F : Set (Euc (Fin d))) (lam : ℝ) {mu : ℝ} (hmu : 0 < mu)
    (A : EMat n d) : Continuous (smoothedObjective F lam mu A (k := k)) := by
  rw [funext (smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart F lam hmu A)]
  exact (differentiable_dcaConvexPart lam mu A).continuous.sub (continuous_dcaConcavePart F hmu A)
end ConcavePartRegularity

/-! ### 2. Computational framework: DCA, BDCA, M-IDCA, and LDCA-K -/

section BasicDCA
variable {n k d : ℕ} [NeZero k]
/-- Criticality condition `∇g_μ(Xstar) ∈ ∂h_μ(Xstar)` for the smoothed DC decomposition
`f_μ = g_μ - h_μ`. -/
def IsDCACriticalPoint (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (Xstar : EMat k d) :
    Prop :=
  gradient (dcaConvexPart lam mu A) Xstar ∈ hilbertSubdiff (dcaConcavePart F mu A) Xstar
theorem isDCACriticalPoint_def (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (Xstar : EMat k d) : IsDCACriticalPoint F lam mu A Xstar =
      (gradient (dcaConvexPart lam mu A) Xstar ∈
        hilbertSubdiff (dcaConcavePart F mu A) Xstar) := by rfl
@[simp, grind =] theorem isDCACriticalPoint_iff {F : Set (Euc (Fin d))} {lam mu : ℝ} {A : EMat n d}
    {Xstar : EMat k d} : IsDCACriticalPoint F lam mu A Xstar ↔
      gradient (dcaConvexPart lam mu A) Xstar ∈
        hilbertSubdiff (dcaConcavePart F mu A) Xstar := by rfl
/-- Sequence predicate for iterates `(X t)_{t ∈ ℕ}` generated by the DCA optimality system
`Y t ∈ ∂h_μ(X t)` and `∇g_μ(X (t + 1)) = Y t`. -/
def IsDCASequence (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (X : ℕ → EMat k d) : Prop :=
  ∃ Y : ℕ → EMat k d, ∀ t : ℕ, Y t ∈ hilbertSubdiff (dcaConcavePart F mu A) (X t) ∧
    gradient (dcaConvexPart lam mu A) (X (t + 1)) = Y t
theorem isDCASequence_def (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (X : ℕ → EMat k d) :
    IsDCASequence F lam mu A X = (∃ Y : ℕ → EMat k d, ∀ t : ℕ,
      Y t ∈ hilbertSubdiff (dcaConcavePart F mu A) (X t) ∧
        gradient (dcaConvexPart lam mu A) (X (t + 1)) = Y t) := by rfl
/-- Concrete single-step update map of basic DCA, evaluating the closed-form
subproblem solution at the canonical subgradient `dcaConcaveSubgrad F mu A X`. -/
noncomputable def dcaStep (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (X : EMat k d) :
    EMat k d :=
  dcaSubproblemSol lam mu A (dcaConcaveSubgrad F mu A X)
theorem dcaStep_def (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (X : EMat k d) :
    dcaStep F lam mu A X = dcaSubproblemSol lam mu A (dcaConcaveSubgrad F mu A X) := by rfl
@[simp, grind =] theorem dcaStep_apply (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (X : EMat k d) (p : Fin k) : dcaStep F lam mu A X p =
      ((n : ℝ) * (mu⁻¹ + lam * (k : ℝ)))⁻¹ •
        (dcaSubproblemRhs mu A (dcaConcaveSubgrad F mu A X) p +
          (lam * (n : ℝ)) • dcaSubproblemSum mu A (dcaConcaveSubgrad F mu A X)) := by
  rw [dcaStep_def, dcaSubproblemSol_apply]
/-- Sequence of iterates `X^{(t)}` produced from `X₀` by basic DCA. -/
noncomputable def dcaIterates (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (X₀ : EMat k d) :
    ℕ → EMat k d
  | 0 => X₀
  | t + 1 => dcaStep F lam mu A (dcaIterates F lam mu A X₀ t)
@[simp, grind =] theorem dcaIterates_zero (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (X₀ : EMat k d) : dcaIterates F lam mu A X₀ 0 = X₀ := by rfl
@[simp, grind =] theorem dcaIterates_succ (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (X₀ : EMat k d) (t : ℕ) :
    dcaIterates F lam mu A X₀ (t + 1) = dcaStep F lam mu A (dcaIterates F lam mu A X₀ t) := by rfl
/-- Every iterate sequence `dcaIterates F lam mu A X₀` satisfies `IsDCASequence` when `[NeZero n]`,
`0 ≤ lam`, and `0 < mu`. -/
theorem isDCASequence_dcaIterates [NeZero n] (F : Set (Euc (Fin d))) {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) (A : EMat n d) (X₀ : EMat k d) :
    IsDCASequence F lam mu A (dcaIterates F lam mu A X₀) :=
  ⟨fun t ↦ dcaConcaveSubgrad F mu A (dcaIterates F lam mu A X₀ t), fun t ↦
    ⟨dcaConcaveSubgrad_mem_hilbertSubdiff F hmu A _, by
      rw [dcaIterates_succ, dcaStep_def, gradient_dcaConvexPart_dcaSubproblemSol hlam hmu A]⟩⟩
/-- Zero-step fixed points of the DCA subproblem satisfy `IsDCACriticalPoint`. -/
theorem isDCACriticalPoint_of_dca_step_eq {F : Set (Euc (Fin d))} {lam mu : ℝ} {A : EMat n d}
    {X Xnext Y : EMat k d} (hY : Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X)
    (hgrad : gradient (dcaConvexPart lam mu A) Xnext = Y) (heq : Xnext = X) :
    IsDCACriticalPoint F lam mu A X := by
  subst heq; rwa [isDCACriticalPoint_iff, hgrad]
end BasicDCA

section BoostedAndInertialDCA
private lemma fusionPenalty_smul {k d : ℕ} (lam : ℝ) (n : ℕ) (c : ℝ) (H : EMat k d) :
    fusionPenalty lam n (c • H) = c ^ 2 * fusionPenalty lam n H := by
  rw [fusionPenalty_def, fusionPenalty_def]
  have hterm (p : Fin k × Fin k) :
      ‖(c • H) p.1 - (c • H) p.2‖ ^ 2 = c ^ 2 * ‖H p.1 - H p.2‖ ^ 2 := by
    change ‖c • H p.1 - c • H p.2‖ ^ 2 = _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hterm, ← Finset.mul_sum]; ring
/-- Search direction `d = Z - X` in Boosted DCA, where
`Z = dcaSubproblemSol lam mu A Y` solves `∇g_μ(Z) = Y`. -/
noncomputable def dcaDirection {n k d : ℕ} (lam mu : ℝ) (A : EMat n d) (X Y : EMat k d) :
    EMat k d :=
  dcaSubproblemSol lam mu A Y - X
theorem dcaDirection_def {n k d : ℕ} (lam mu : ℝ) (A : EMat n d) (X Y : EMat k d) :
    dcaDirection lam mu A X Y = dcaSubproblemSol lam mu A Y - X := by rfl
/-- Zero search direction `dcaDirection lam mu A X Y = 0` at `Y ∈ ∂h_μ(X)` implies that `X` is a
critical point of `f_μ = g_μ - h_μ`. -/
theorem isDCACriticalPoint_of_dcaDirection_eq_zero {n k d : ℕ} [NeZero n] [NeZero k]
    {F : Set (Euc (Fin d))} {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) {A : EMat n d}
    {X Y : EMat k d} (hY : Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X)
    (hdir : dcaDirection lam mu A X Y = 0) : IsDCACriticalPoint F lam mu A X :=
  isDCACriticalPoint_of_dca_step_eq hY (gradient_dcaConvexPart_dcaSubproblemSol hlam hmu A Y)
    (sub_eq_zero.mp hdir)
/-- Single-iteration transition relation of Boosted DCA with line-search
sufficient-decrease parameter `α`. -/
def IsBDCAStep {n k d : ℕ} [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d) (α : ℝ)
    (X Xnext : EMat k d) : Prop :=
  ∃ Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X, ∃ γ > 0,
    Xnext = X + γ • dcaDirection lam mu A X Y ∧
      smoothedObjective F lam mu A Xnext ≤
        smoothedObjective F lam mu A X - α * γ ^ 2 * ‖dcaDirection lam mu A X Y‖ ^ 2
theorem isBDCAStep_def {n k d : ℕ} [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (α : ℝ) (X Xnext : EMat k d) : IsBDCAStep F lam mu A α X Xnext =
      (∃ Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X, ∃ γ > 0,
        Xnext = X + γ • dcaDirection lam mu A X Y ∧
          smoothedObjective F lam mu A Xnext ≤
            smoothedObjective F lam mu A X - α * γ ^ 2 * ‖dcaDirection lam mu A X Y‖ ^ 2) := by rfl
/-- Exact quadratic ray-descent bound along the BDCA search direction: for `γ ∈ [0, 2]`, stepping
to `X + γ • dcaDirection lam mu A X Y` decreases `smoothedObjective` by at least
`γ * (1 - γ / 2) * (n / μ) * ‖dcaDirection lam mu A X Y‖ ^ 2`. -/
theorem bdca_ray_descent_bound {n k d : ℕ} [NeZero n] [NeZero k] (F : Set (Euc (Fin d)))
    {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (A : EMat n d) {X Y : EMat k d}
    (hY : Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X) {γ : ℝ} (hγ : γ ∈ Set.Icc (0 : ℝ) 2) :
    smoothedObjective F lam mu A (X + γ • dcaDirection lam mu A X Y) ≤
      smoothedObjective F lam mu A X -
        γ * (1 - γ / 2) * ((n : ℝ) / mu) * ‖dcaDirection lam mu A X Y‖ ^ 2 := by
  set Z := dcaSubproblemSol lam mu A Y; set dir := dcaDirection lam mu A X Y
  have hdir : dir = Z - X := dcaDirection_def lam mu A X Y
  have hZX : Z + (-1 : ℝ) • dir = X := by rw [hdir]; module
  have hZγ : Z + (γ - 1) • dir = X + γ • dir := by rw [hdir]; module
  have hgX := dcaConvexPart_add_sub lam mu A Z ((-1 : ℝ) • dir)
  have hgγ := dcaConvexPart_add_sub lam mu A Z ((γ - 1) • dir)
  rw [hZX, dcaConvexGrad_dcaSubproblemSol hlam hmu A Y, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, fusionPenalty_smul] at hgX
  rw [hZγ, dcaConvexGrad_dcaSubproblemSol hlam hmu A Y, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, fusionPenalty_smul] at hgγ
  have hhγ : dcaConcavePart F mu A X + γ * ⟪Y, dir⟫_ℝ ≤ dcaConcavePart F mu A (X + γ • dir) := by
    have hsub := mem_hilbertSubdiff_iff.mp hY (X + γ • dir)
    rwa [add_sub_cancel_left, inner_smul_right] at hsub
  have hpen : ((γ - 1) ^ 2 - 1) * fusionPenalty lam n dir ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith [hγ.1, hγ.2]) (fusionPenalty_nonneg hlam n dir)
  have hcoef : ((γ - 1) ^ 2 - 1) * ((n : ℝ) / (2 * mu)) =
      -(γ * (1 - γ / 2) * ((n : ℝ) / mu)) := by ring
  rw [smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart F lam hmu A (X + γ • dir),
    smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart F lam hmu A X]
  nlinarith
/-- Finite termination of the backtracking line search in Boosted DCA: for any
`0 < α` and `β ∈ (0, 1)`, some power `γ = β ^ m` satisfies the quadratic sufficient-decrease
condition. -/
theorem bdca_backtracking_terminates {n k d : ℕ} [NeZero n] [NeZero k] (F : Set (Euc (Fin d)))
    {lam mu α β : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu) (hα : 0 < α) (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (A : EMat n d) {X Y : EMat k d} (hY : Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X) :
    ∃ m : ℕ, smoothedObjective F lam mu A (X + (β ^ m) • dcaDirection lam mu A X Y) ≤
      smoothedObjective F lam mu A X - α * (β ^ m) ^ 2 * ‖dcaDirection lam mu A X Y‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2
  have htgt : 0 < (n : ℝ) / (2 * mu * α) := by positivity
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds htgt)).exists
  have hβm_pos : 0 < β ^ m := pow_pos hβ.1 m
  have hβm_le_one : β ^ m ≤ 1 := pow_le_one₀ hβ.1.le hβ.2.le
  have hray := bdca_ray_descent_bound F hlam hmu A hY
    (γ := β ^ m) ⟨hβm_pos.le, hβm_le_one.trans (by norm_num)⟩
  have h1 : α * β ^ m ≤ (n : ℝ) / (2 * mu) := by
    have hlt := (lt_div_iff₀ (by positivity : 0 < 2 * mu * α)).mp hm
    rw [le_div_iff₀ (by positivity : 0 < 2 * mu)]; nlinarith
  have h2 : (n : ℝ) / (2 * mu) ≤ (1 - β ^ m / 2) * ((n : ℝ) / mu) :=
    calc (n : ℝ) / (2 * mu) = (1 / 2 : ℝ) * ((n : ℝ) / mu) := by ring
      _ ≤ (1 - β ^ m / 2) * ((n : ℝ) / mu) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hstep : α * (β ^ m) ^ 2 ≤ (β ^ m) * (1 - β ^ m / 2) * ((n : ℝ) / mu) := by
    nlinarith [h1.trans h2]
  exact ⟨m, by linarith [mul_le_mul_of_nonneg_right hstep (sq_nonneg ‖dcaDirection lam mu A X Y‖)]⟩
/-- Existence of a valid Boosted DCA update from any configuration `X`. -/
theorem exists_isBDCAStep {n k d : ℕ} [NeZero n] [NeZero k] (F : Set (Euc (Fin d))) {lam mu α : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) (hα : 0 < α) (A : EMat n d) (X : EMat k d) :
    ∃ Xnext : EMat k d, IsBDCAStep F lam mu A α X Xnext := by
  have hY := dcaConcaveSubgrad_mem_hilbertSubdiff F hmu A X
  obtain ⟨m, hm⟩ := bdca_backtracking_terminates F hlam hmu hα
    (β := 1 / 2) ⟨by norm_num, by norm_num⟩ A hY
  exact ⟨X + ((1 / 2 : ℝ) ^ m) • dcaDirection lam mu A X (dcaConcaveSubgrad F mu A X),
    dcaConcaveSubgrad F mu A X, hY, (1 / 2 : ℝ) ^ m, by positivity, rfl, hm⟩
/-- Multi-step inertial extrapolation point
`W + ∑_{i=1}^{min(t, m)} α_coeff i • (X (t + 1 - i) - X (t - i))` in M-IDCA. -/
noncomputable def inertialExtrapolation {k d : ℕ} (m : ℕ) (α_coeff : ℕ → ℝ) (X : ℕ → EMat k d)
    (t : ℕ) (W : EMat k d) : EMat k d :=
  W + ∑ i ∈ Finset.Icc 1 (min t m), α_coeff i • (X (t + 1 - i) - X (t - i))
theorem inertialExtrapolation_def {k d : ℕ} (m : ℕ) (α_coeff : ℕ → ℝ) (X : ℕ → EMat k d) (t : ℕ)
    (W : EMat k d) : inertialExtrapolation m α_coeff X t W =
      W + ∑ i ∈ Finset.Icc 1 (min t m), α_coeff i • (X (t + 1 - i) - X (t - i)) := by rfl
@[simp, grind =] theorem inertialExtrapolation_zero_left {k d : ℕ} (α_coeff : ℕ → ℝ)
    (X : ℕ → EMat k d) (t : ℕ) (W : EMat k d) :
    inertialExtrapolation 0 α_coeff X t W = W := by simp [inertialExtrapolation]
@[simp, grind =] theorem inertialExtrapolation_zero_right {k d : ℕ} (m : ℕ) (α_coeff : ℕ → ℝ)
    (X : ℕ → EMat k d) (W : EMat k d) :
    inertialExtrapolation m α_coeff X 0 W = W := by simp [inertialExtrapolation]
/-- Sequence predicate for Multi-step Inertial DCA with memory length `m`,
inertial weights `α_coeff`, and line-search decrease parameter `α`. -/
def IsMIDCASequence {n k d : ℕ} [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ) (A : EMat n d)
    (m : ℕ) (α_coeff : ℕ → ℝ) (α : ℝ) (X : ℕ → EMat k d) : Prop :=
  ∃ (Y : ℕ → EMat k d) (γ : ℕ → ℝ), ∀ t : ℕ,
    Y t ∈ hilbertSubdiff (dcaConcavePart F mu A) (X t) ∧ 0 < γ t ∧
      X (t + 1) = X t + γ t •
        (inertialExtrapolation m α_coeff X t (dcaSubproblemSol lam mu A (Y t)) - X t) ∧
      smoothedObjective F lam mu A (X (t + 1)) ≤ smoothedObjective F lam mu A (X t) -
        α * (γ t) ^ 2 *
          ‖inertialExtrapolation m α_coeff X t (dcaSubproblemSol lam mu A (Y t)) - X t‖ ^ 2
theorem isMIDCASequence_def {n k d : ℕ} [NeZero k] (F : Set (Euc (Fin d))) (lam mu : ℝ)
    (A : EMat n d) (m : ℕ) (α_coeff : ℕ → ℝ) (α : ℝ) (X : ℕ → EMat k d) :
    IsMIDCASequence F lam mu A m α_coeff α X =
      (∃ (Y : ℕ → EMat k d) (γ : ℕ → ℝ), ∀ t : ℕ,
        Y t ∈ hilbertSubdiff (dcaConcavePart F mu A) (X t) ∧ 0 < γ t ∧
          X (t + 1) = X t + γ t •
            (inertialExtrapolation m α_coeff X t (dcaSubproblemSol lam mu A (Y t)) - X t) ∧
          smoothedObjective F lam mu A (X (t + 1)) ≤ smoothedObjective F lam mu A (X t) -
            α * (γ t) ^ 2 *
              ‖inertialExtrapolation m α_coeff X t (dcaSubproblemSol lam mu A (Y t)) -
                X t‖ ^ 2) := by rfl
/-- With zero memory `m = 0`, each transition of `IsMIDCASequence` is a Boosted DCA step
`IsBDCAStep`. -/
theorem isBDCAStep_of_isMIDCASequence_zero {n k d : ℕ} [NeZero k] {F : Set (Euc (Fin d))}
    {lam mu : ℝ} {A : EMat n d} {α_coeff : ℕ → ℝ} {α : ℝ} {X : ℕ → EMat k d}
    (hseq : IsMIDCASequence F lam mu A 0 α_coeff α X) (t : ℕ) :
    IsBDCAStep F lam mu A α (X t) (X (t + 1)) := by
  obtain ⟨Y, γ, hstep⟩ := hseq; obtain ⟨hY, hγ, hX, hdec⟩ := hstep t
  rw [inertialExtrapolation_zero_left] at hX hdec
  exact ⟨Y t, hY, γ t, hγ, hX, hdec⟩
/-- Monotone decrease of `smoothedObjective` along any `IsMIDCASequence` with `0 ≤ α`. -/
theorem antitone_smoothedObjective_of_isMIDCASequence {n k d : ℕ} [NeZero k]
    {F : Set (Euc (Fin d))} {lam mu : ℝ} {A : EMat n d} {m : ℕ} {α_coeff : ℕ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) {X : ℕ → EMat k d} (hseq : IsMIDCASequence F lam mu A m α_coeff α X) :
    Antitone (fun t ↦ smoothedObjective F lam mu A (X t)) := by
  obtain ⟨Y, γ, hstep⟩ := hseq; refine antitone_nat_of_succ_le fun t ↦ ?_
  obtain ⟨_, _, _, hdec⟩ := hstep t
  have hnn : 0 ≤ α * (γ t) ^ 2 *
      ‖inertialExtrapolation m α_coeff X t (dcaSubproblemSol lam mu A (Y t)) - X t‖ ^ 2 := by
    positivity
  linarith
end BoostedAndInertialDCA

section PrototypeDeletion
/-- Active prototype index set `{ℓ : Fin k | ∃ i, assign i = ℓ}` retained after deleting empty
clusters in LDCA-K. -/
def activePrototypes {n k : ℕ} (assign : Fin n → Fin k) : Finset (Fin k) :=
  Finset.univ.image assign
theorem activePrototypes_def {n k : ℕ} (assign : Fin n → Fin k) :
    activePrototypes assign = Finset.univ.image assign := by rfl
@[simp, grind =] theorem mem_activePrototypes_iff {n k : ℕ} {assign : Fin n → Fin k} {ℓ : Fin k} :
    ℓ ∈ activePrototypes assign ↔ ∃ i : Fin n, assign i = ℓ := by simp [activePrototypes]
/-- When `[NeZero n]`, `activePrototypes assign` is nonempty. -/
theorem nonempty_activePrototypes {n k : ℕ} [NeZero n] (assign : Fin n → Fin k) :
    (activePrototypes assign).Nonempty := Finset.univ_nonempty.image assign
/-- When `[NeZero n]`, the retained cluster count `(activePrototypes assign).card` is nonzero. -/
instance instNeZeroCardActivePrototypes {n k : ℕ} [NeZero n] (assign : Fin n → Fin k) :
    NeZero (activePrototypes assign).card :=
  ⟨(nonempty_activePrototypes assign).card_pos.ne'⟩
/-- The number of retained prototypes in LDCA-K is at most `min k n`. -/
theorem card_activePrototypes_le_min {n k : ℕ} (assign : Fin n → Fin k) :
    (activePrototypes assign).card ≤ min k n :=
  le_min ((activePrototypes assign).card_le_univ.trans_eq (Fintype.card_fin k))
    (Finset.card_image_le.trans_eq (by simp))
/-- Pruned prototype matrix in `EuclideanMatrix (activePrototypes assign).card d` retaining the
active rows of `X` in increasing index order. -/
noncomputable def prunedCenters {n k d : ℕ} (assign : Fin n → Fin k) (X : EMat k d) :
    EMat (activePrototypes assign).card d :=
  WithLp.toLp 2 fun r ↦ X ((activePrototypes assign).orderEmbOfFin rfl r)
theorem prunedCenters_def {n k d : ℕ} (assign : Fin n → Fin k) (X : EMat k d) :
    prunedCenters assign X =
      WithLp.toLp 2 fun r ↦ X ((activePrototypes assign).orderEmbOfFin rfl r) := by rfl
@[simp, grind =] theorem prunedCenters_apply {n k d : ℕ} (assign : Fin n → Fin k) (X : EMat k d)
    (r : Fin (activePrototypes assign).card) :
    prunedCenters assign X r = X ((activePrototypes assign).orderEmbOfFin rfl r) := by rfl
/-- Deleting unreferenced prototypes preserves `dataFidelity` whenever each demand point `A i` is
assigned to a nearest prototype in `nearestCenterIndices F A X i`. -/
theorem dataFidelity_prunedCenters_eq {n k d : ℕ} [NeZero n] [NeZero k] {F : Set (Euc (Fin d))}
    {A : EMat n d} {X : EMat k d} {assign : Fin n → Fin k}
    (hassign : ∀ i : Fin n, assign i ∈ nearestCenterIndices F A X i) :
    dataFidelity F A (prunedCenters assign X) = dataFidelity F A X := by
  rw [dataFidelity_def, dataFidelity_def]
  let emb := (activePrototypes assign).orderEmbOfFin rfl
  refine Finset.sum_congr rfl fun i _ ↦ le_antisymm ?_ ?_
  · have hmem : (assign i : Fin k) ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr (mem_activePrototypes_iff.mpr ⟨i, rfl⟩)
    obtain ⟨r₀, hr₀⟩ := hmem
    have hmin_eq := apply_mem_attractiveSet_iff.mp (mem_nearestCenterIndices_iff.mp (hassign i))
    calc Finset.univ.inf' Finset.univ_nonempty
          (fun r : Fin (activePrototypes assign).card ↦ gauge F (prunedCenters assign X r - A i))
        ≤ gauge F (prunedCenters assign X r₀ - A i) := Finset.inf'_le _ (Finset.mem_univ r₀)
      _ = gauge F (X (assign i) - A i) := by rw [prunedCenters_apply, hr₀]
      _ = Finset.univ.inf' Finset.univ_nonempty (fun ℓ : Fin k ↦ gauge F (X ℓ - A i)) := hmin_eq
  · refine Finset.le_inf' Finset.univ_nonempty _ fun r _ ↦ ?_
    rw [prunedCenters_apply]
    exact Finset.inf'_le (fun ℓ : Fin k ↦ gauge F (X ℓ - A i)) (Finset.mem_univ (emb r))
/-- Deleting prototypes never increases the pairwise quadratic `fusionPenalty` when `0 ≤ lam`. -/
theorem fusionPenalty_prunedCenters_le {n k d : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (assign : Fin n → Fin k) (X : EMat k d) :
    fusionPenalty lam n (prunedCenters assign X) ≤ fusionPenalty lam n X := by
  rw [fusionPenalty_def, fusionPenalty_def]
  let m := (activePrototypes assign).card
  let emb : Fin m ↪o Fin k := (activePrototypes assign).orderEmbOfFin rfl
  let pairEmb : Fin m × Fin m ↪ Fin k × Fin k := emb.toEmbedding.prodMap emb.toEmbedding
  set Ssub := Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2)
  set Sfull := Finset.univ.filter (fun q : Fin k × Fin k ↦ q.1 < q.2)
  have hsub : Ssub.map pairEmb ⊆ Sfull := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, emb.strictMono (Finset.mem_filter.mp hp).2⟩
  have hsum_eq : ∑ p ∈ Ssub, ‖prunedCenters assign X p.1 - prunedCenters assign X p.2‖ ^ 2 =
      ∑ q ∈ Ssub.map pairEmb, ‖X q.1 - X q.2‖ ^ 2 := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [prunedCenters_apply, prunedCenters_apply]; rfl
  refine mul_le_mul_of_nonneg_left (hsum_eq.trans_le ?_) (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
/-- Prototype deletion in LDCA-K is nonincreasing in the unsmoothed `objective` when `0 ≤ lam` and
each demand point is assigned to a nearest prototype. -/
theorem objective_prunedCenters_le {n k d : ℕ} [NeZero n] [NeZero k] {F : Set (Euc (Fin d))}
    {lam : ℝ} (hlam : 0 ≤ lam) {A : EMat n d} {X : EMat k d} {assign : Fin n → Fin k}
    (hassign : ∀ i : Fin n, assign i ∈ nearestCenterIndices F A X i) :
    objective F lam A (prunedCenters assign X) ≤ objective F lam A X := by
  rw [objective_def, objective_def, dataFidelity_prunedCenters_eq hassign]
  linarith [fusionPenalty_prunedCenters_le hlam assign X]
end PrototypeDeletion

/-! ### 3. Monotone descent and stationarity of DCA -/

section SubdiffClosedGraph
/-- Sequential closedness of the graph of `Optimization.hilbertSubdiff` for a continuous function
`J` on a real inner product space. -/
theorem mem_hilbertSubdiff_of_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E → ℝ} (hJ : Continuous J) {u v : ℕ → E} {x y : E} (hu : Tendsto u atTop (𝓝 x))
    (hv : Tendsto v atTop (𝓝 y)) (hsub : ∀ m : ℕ, v m ∈ hilbertSubdiff J (u m)) :
    y ∈ hilbertSubdiff J x := by
  rw [mem_hilbertSubdiff_iff]; intro z
  have hlim : Tendsto (fun m ↦ J (u m) + ⟪v m, z - u m⟫_ℝ) atTop (𝓝 (J x + ⟪y, z - x⟫_ℝ)) :=
    ((hJ.tendsto x).comp hu).add
      ((continuous_inner.tendsto (y, z - x)).comp (hv.prodMk_nhds (tendsto_const_nhds.sub hu)))
  exact le_of_tendsto hlim (Eventually.of_forall fun m ↦ mem_hilbertSubdiff_iff.mp (hsub m) z)
end SubdiffClosedGraph

section SmoothedCoercivity
/-- Linear norm lower bound `c₁ * ‖z‖ - c₂ ≤ smoothedGauge F mu z` for compact convex `F` with
`0 ∈ interior F` and `0 < mu`. -/
theorem exists_linear_lower_bound_smoothedGauge {d : ℕ} {F : Set (Euc (Fin d))} (hFc : IsCompact F)
    (hFconv : Convex ℝ F) (hF0 : (0 : Euc (Fin d)) ∈ interior F) {mu : ℝ} (hmu : 0 < mu) :
    ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ z : Euc (Fin d), c₁ * ‖z‖ - c₂ ≤ smoothedGauge F mu z := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, zero_lt_one, 0, fun z ↦ ?_⟩
    rw [Subsingleton.elim z 0, norm_zero, mul_zero, sub_zero]; exact smoothedGauge_nonneg F hmu 0
  · let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
    have hF_pos : 0 < setMaxNorm F := setMaxNorm_pos hFc.isBounded hF0
    refine ⟨(setMaxNorm F)⁻¹, inv_pos.mpr hF_pos,
      (mu / 2) * setMaxNorm (polarSet F) ^ 2, fun z ↦ ?_⟩
    have hnorm : (setMaxNorm F)⁻¹ * ‖z‖ ≤ gauge F z :=
      (inv_mul_le_iff₀ hF_pos).mpr (norm_le_setMaxNorm_mul_gauge hFc hFconv hF0 z)
    linarith [gauge_sub_le_smoothedGauge hFconv hF0 hmu z]
/-- Coercivity of `smoothedObjective F lam mu A`: `smoothedObjective F lam mu A X → +∞` along
`Bornology.cobounded` when `[NeZero n]`, `[NeZero k]`, `F` is compact and convex with
`0 ∈ interior F`, `0 < lam`, and `0 < mu`. -/
theorem tendsto_smoothedObjective_cobounded_atTop {n k d : ℕ} [NeZero n] [NeZero k]
    {F : Set (Euc (Fin d))} (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (A : EMat n d) :
    Tendsto (smoothedObjective F lam mu A (k := k)) (Bornology.cobounded (EMat k d)) atTop := by
  let C : ℝ := ((n : ℝ) * mu / 2) * setMaxNorm (polarSet F) ^ 2
  have hobj := (tendsto_objective_cobounded_atTop (k := k) hFc hFconv hF0 hlam A).atTop_add
    (tendsto_const_nhds (x := -C))
  exact tendsto_atTop_mono (fun X ↦ by
    simpa only [sub_eq_add_neg] using objective_sub_le_smoothedObjective hFconv hF0 lam hmu A X)
    hobj
/-- Boundedness of every sublevel set `{X | smoothedObjective F lam mu A X ≤ α}` when `[NeZero n]`,
`[NeZero k]`, `F` is compact and convex with `0 ∈ interior F`, `0 < lam`, and `0 < mu`. -/
theorem isBounded_sublevel_smoothedObjective {n k d : ℕ} [NeZero n] [NeZero k]
    {F : Set (Euc (Fin d))} (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (A : EMat n d) (α : ℝ) :
    Bornology.IsBounded {X : EMat k d | smoothedObjective F lam mu A X ≤ α} := by
  refine (isBounded_sublevel_objective (k := k) hFc hFconv hF0 hlam A
    (α + ((n : ℝ) * mu / 2) * setMaxNorm (polarSet F) ^ 2)).subset fun X hX ↦ ?_
  rw [Set.mem_ofPred_eq] at hX ⊢
  linarith [objective_sub_le_smoothedObjective hFconv hF0 lam hmu A X]
/-- Compactness of every sublevel set `{X | smoothedObjective F lam mu A X ≤ α}` when `[NeZero n]`,
`[NeZero k]`, `F` is compact and convex with `0 ∈ interior F`, `0 < lam`, and `0 < mu`. -/
theorem isCompact_sublevel_smoothedObjective {n k d : ℕ} [NeZero n] [NeZero k]
    {F : Set (Euc (Fin d))} (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (A : EMat n d) (α : ℝ) :
    IsCompact {X : EMat k d | smoothedObjective F lam mu A X ≤ α} :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_smoothedObjective F lam hmu A) continuous_const)
    (isBounded_sublevel_smoothedObjective hFc hFconv hF0 hlam hmu A α)
end SmoothedCoercivity

section DCAConvergence
variable {n k d : ℕ} [NeZero k]
/-- Single-step DCA sufficient decrease: if `Y ∈ ∂h_μ(X)`
and `∇g_μ(Xnext) = Y`, then `(n / (2 * mu)) * ‖Xnext - X‖ ^ 2 ≤ f_μ(X) - f_μ(Xnext)`. -/
theorem dca_descent_step (F : Set (Euc (Fin d))) {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 < mu)
    (A : EMat n d) {X Xnext Y : EMat k d} (hY : Y ∈ hilbertSubdiff (dcaConcavePart F mu A) X)
    (hgrad : gradient (dcaConvexPart lam mu A) Xnext = Y) :
    ((n : ℝ) / (2 * mu)) * ‖Xnext - X‖ ^ 2 ≤
      smoothedObjective F lam mu A X - smoothedObjective F lam mu A Xnext := by
  have hg := dcaConvexPart_ge_quad_lower_bound hlam mu A Xnext X
  rw [hgrad, norm_sub_rev X Xnext] at hg
  have hh := mem_hilbertSubdiff_iff.mp hY Xnext
  have hinner : ⟪Y, X - Xnext⟫_ℝ + ⟪Y, Xnext - X⟫_ℝ = 0 := by
    rw [← inner_add_right, sub_add_sub_cancel, sub_self, inner_zero_right]
  rw [smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart F lam hmu A X,
    smoothedObjective_eq_dcaConvexPart_sub_dcaConcavePart F lam hmu A Xnext]
  linarith
/-- Per-iteration quadratic sufficient decrease along any `IsDCASequence`. -/
theorem dca_sequence_descent_step {F : Set (Euc (Fin d))} {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d} (hseq : IsDCASequence F lam mu A X) (t : ℕ) :
    ((n : ℝ) / (2 * mu)) * ‖X (t + 1) - X t‖ ^ 2 ≤
      smoothedObjective F lam mu A (X t) - smoothedObjective F lam mu A (X (t + 1)) := by
  obtain ⟨Y, hY⟩ := hseq; exact dca_descent_step F hlam hmu A (hY t).1 (hY t).2
section FrobeniusDescent
open scoped Matrix.Norms.Frobenius
/-- Frobenius-norm presentation via `toMatrix` of the single-step DCA descent inequality. -/
theorem frobenius_dca_descent_step {F : Set (Euc (Fin d))} {lam mu : ℝ} (hlam : 0 ≤ lam)
    (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d} (hseq : IsDCASequence F lam mu A X) (t : ℕ) :
    ((n : ℝ) / (2 * mu)) * ‖toMatrix (X (t + 1)) - toMatrix (X t)‖ ^ 2 ≤
      smoothedObjective F lam mu A (X t) - smoothedObjective F lam mu A (X (t + 1)) := by
  rw [← map_sub, frobenius_norm_toMatrix]; exact dca_sequence_descent_step hlam hmu hseq t
end FrobeniusDescent
/-- Monotonicity (nonincreasing property) of `smoothedObjective` along any `IsDCASequence` for
`0 ≤ lam` and `0 < mu`. -/
theorem antitone_smoothedObjective_of_isDCASequence {F : Set (Euc (Fin d))} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d}
    (hseq : IsDCASequence F lam mu A X) : Antitone (fun t ↦ smoothedObjective F lam mu A (X t)) :=
  antitone_nat_of_succ_le fun t ↦ by
    have hnn : 0 ≤ ((n : ℝ) / (2 * mu)) * ‖X (t + 1) - X t‖ ^ 2 := by positivity
    linarith [dca_sequence_descent_step hlam hmu hseq t]
/-- Convergence of the objective value sequence `f_μ(X t)` to a finite nonnegative limit along any
`IsDCASequence` for `0 ≤ lam` and `0 < mu`. -/
theorem exists_tendsto_smoothedObjective_of_isDCASequence {F : Set (Euc (Fin d))} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d}
    (hseq : IsDCASequence F lam mu A X) :
    ∃ v : ℝ, 0 ≤ v ∧ Tendsto (fun t ↦ smoothedObjective F lam mu A (X t)) atTop (𝓝 v) := by
  let u : ℕ → ℝ := fun t ↦ smoothedObjective F lam mu A (X t)
  have hbdd : BddBelow (Set.range u) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact smoothedObjective_nonneg F hlam hmu A (X t)⟩
  exact ⟨⨅ t, u t, le_ciInf fun t ↦ smoothedObjective_nonneg F hlam hmu A (X t),
    tendsto_atTop_ciInf (antitone_smoothedObjective_of_isDCASequence hlam hmu hseq) hbdd⟩
/-- Boundedness of the DCA iterate range `Set.range X` when `[NeZero n]`, `F` is compact and convex
with `0 ∈ interior F`, `0 < lam`, and `0 < mu`. -/
theorem isBounded_range_of_isDCASequence [NeZero n] {F : Set (Euc (Fin d))} (hFc : IsCompact F)
    (hFconv : Convex ℝ F) (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d} (hseq : IsDCASequence F lam mu A X) :
    Bornology.IsBounded (Set.range X) := by
  have hanti := antitone_smoothedObjective_of_isDCASequence hlam.le hmu hseq
  refine (isBounded_sublevel_smoothedObjective hFc hFconv hF0 hlam hmu A
    (smoothedObjective F lam mu A (X 0))).subset ?_
  rintro _ ⟨t, rfl⟩; exact Set.mem_ofPred_eq.mpr (hanti (Nat.zero_le t))
/-- Square-summability `∑_t ‖X (t + 1) - X t‖ ^ 2 < ∞` of successive step norms along any
`IsDCASequence` when `[NeZero n]`, `0 ≤ lam`, and `0 < mu`. -/
theorem summable_norm_sub_sq_of_isDCASequence [NeZero n] {F : Set (Euc (Fin d))} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d}
    (hseq : IsDCASequence F lam mu A X) : Summable (fun t ↦ ‖X (t + 1) - X t‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set c : ℝ := (n : ℝ) / (2 * mu)
  have hc_pos : 0 < c := by positivity
  refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (c := smoothedObjective F lam mu A (X 0) / c) fun N ↦ ?_
  rw [le_div_iff₀ hc_pos, mul_comm, Finset.mul_sum]
  have hsum : ∑ t ∈ Finset.range N, c * ‖X (t + 1) - X t‖ ^ 2 ≤
      ∑ t ∈ Finset.range N,
        (smoothedObjective F lam mu A (X t) - smoothedObjective F lam mu A (X (t + 1))) :=
    Finset.sum_le_sum fun t _ ↦ dca_sequence_descent_step hlam hmu hseq t
  rw [Finset.sum_range_sub' (fun t ↦ smoothedObjective F lam mu A (X t)) N] at hsum
  linarith [smoothedObjective_nonneg F hlam hmu A (X N)]
/-- Asymptotic regularity `‖X (t + 1) - X t‖ → 0` as `t → ∞` along any `IsDCASequence` when
`[NeZero n]`, `0 ≤ lam`, and `0 < mu`. -/
theorem tendsto_norm_sub_of_isDCASequence [NeZero n] {F : Set (Euc (Fin d))} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d}
    (hseq : IsDCASequence F lam mu A X) : Tendsto (fun t ↦ ‖X (t + 1) - X t‖) atTop (𝓝 0) := by
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp
    (summable_norm_sub_sq_of_isDCASequence hlam hmu hseq).tendsto_atTop_zero
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
/-- Every accumulation point `Xstar` (`MapClusterPt Xstar atTop X`) of an `IsDCASequence` is a
critical point of `f_μ = g_μ - h_μ` when `[NeZero n]`, `0 ≤ lam`, and `0 < mu`. -/
theorem isDCACriticalPoint_of_mapClusterPt [NeZero n] {F : Set (Euc (Fin d))} {lam mu : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d} {Xstar : EMat k d}
    (hseq : IsDCASequence F lam mu A X) (hacc : MapClusterPt Xstar atTop X) :
    IsDCACriticalPoint F lam mu A Xstar := by
  obtain ⟨Y, hY⟩ := hseq; obtain ⟨ψ, hXψ, hψ⟩ := hacc.exists_seq_tendsto
  have hstep0 : Tendsto (fun j ↦ X (ψ j + 1) - X (ψ j)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      ((tendsto_norm_sub_of_isDCASequence hlam hmu ⟨Y, hY⟩).comp hψ)
  have hXsucc : Tendsto (fun j ↦ X (ψ j + 1)) atTop (𝓝 Xstar) := by
    simpa only [Function.comp_apply, zero_add, sub_add_cancel] using hstep0.add hXψ
  have hYψ : Tendsto (fun j ↦ Y (ψ j)) atTop (𝓝 (gradient (dcaConvexPart lam mu A) Xstar)) := by
    have hg := ((lipschitzWith_gradient_dcaConvexPart hlam hmu A).continuous.tendsto Xstar).comp
      hXsucc
    exact hg.congr fun j ↦ (hY (ψ j)).2
  exact mem_hilbertSubdiff_of_tendsto (continuous_dcaConcavePart F hmu A) hXψ hYψ
    fun j ↦ (hY (ψ j)).1
/-- Existence of at least one accumulation point of any `IsDCASequence`, which is automatically a
DCA critical point, under `[NeZero n]`, compact convex `F` with `0 ∈ interior F`, `0 < lam`, and
`0 < mu`. -/
theorem exists_mapClusterPt_isDCACriticalPoint_of_isDCASequence [NeZero n] {F : Set (Euc (Fin d))}
    (hFc : IsCompact F) (hFconv : Convex ℝ F) (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) {A : EMat n d} {X : ℕ → EMat k d}
    (hseq : IsDCASequence F lam mu A X) :
    ∃ Xstar : EMat k d, MapClusterPt Xstar atTop X ∧ IsDCACriticalPoint F lam mu A Xstar := by
  have hbdd := isBounded_range_of_isDCASequence hFc hFconv hF0 hlam hmu hseq
  have hcomp : IsCompact (closure (Set.range X)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hmap : Filter.map X atTop ≤ 𝓟 (closure (Set.range X)) :=
    Filter.le_principal_iff.mpr <| Filter.eventually_map.mpr <|
      Eventually.of_forall fun t ↦ subset_closure (Set.mem_range_self t)
  obtain ⟨Xstar, _, hacc⟩ := hcomp.exists_mapClusterPt hmap
  exact ⟨Xstar, hacc, isDCACriticalPoint_of_mapClusterPt hlam.le hmu hseq hacc⟩
/-- Monotone descent, boundedness, objective convergence, and critical-point stationarity of all
accumulation points for any DCA iterate sequence. -/
theorem dca_convergence [NeZero n] {F : Set (Euc (Fin d))} (hFc : IsCompact F) (hFconv : Convex ℝ F)
    (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (A : EMat n d) {X : ℕ → EMat k d} (hseq : IsDCASequence F lam mu A X) :
    Bornology.IsBounded (Set.range X) ∧
      (∀ t : ℕ, ((n : ℝ) / (2 * mu)) * ‖X (t + 1) - X t‖ ^ 2 ≤
        smoothedObjective F lam mu A (X t) - smoothedObjective F lam mu A (X (t + 1))) ∧
      Antitone (fun t ↦ smoothedObjective F lam mu A (X t)) ∧
      (∃ v : ℝ, 0 ≤ v ∧ Tendsto (fun t ↦ smoothedObjective F lam mu A (X t)) atTop (𝓝 v)) ∧
      (∃ Xstar : EMat k d, MapClusterPt Xstar atTop X) ∧
      (∀ Xstar : EMat k d, MapClusterPt Xstar atTop X → IsDCACriticalPoint F lam mu A Xstar) := by
  obtain ⟨Xstar, hacc, _⟩ :=
    exists_mapClusterPt_isDCACriticalPoint_of_isDCASequence hFc hFconv hF0 hlam hmu hseq
  exact ⟨isBounded_range_of_isDCASequence hFc hFconv hF0 hlam hmu hseq,
    dca_sequence_descent_step hlam.le hmu hseq,
    antitone_smoothedObjective_of_isDCASequence hlam.le hmu hseq,
    exists_tendsto_smoothedObjective_of_isDCASequence hlam.le hmu hseq, ⟨Xstar, hacc⟩,
    fun _ h ↦ isDCACriticalPoint_of_mapClusterPt hlam.le hmu hseq h⟩
/-- Concrete specialization of `dca_convergence` to the iterate sequence
`dcaIterates F lam mu A X₀` generated from any initial prototype matrix `X₀` by basic DCA. -/
theorem dca_convergence_dcaIterates [NeZero n] {F : Set (Euc (Fin d))} (hFc : IsCompact F)
    (hFconv : Convex ℝ F) (hF0 : (0 : Euc (Fin d)) ∈ interior F) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (A : EMat n d) (X₀ : EMat k d) :
    Bornology.IsBounded (Set.range (dcaIterates F lam mu A X₀)) ∧
      (∀ t : ℕ, ((n : ℝ) / (2 * mu)) *
          ‖dcaIterates F lam mu A X₀ (t + 1) - dcaIterates F lam mu A X₀ t‖ ^ 2 ≤
        smoothedObjective F lam mu A (dcaIterates F lam mu A X₀ t) -
          smoothedObjective F lam mu A (dcaIterates F lam mu A X₀ (t + 1))) ∧
      Antitone (fun t ↦ smoothedObjective F lam mu A (dcaIterates F lam mu A X₀ t)) ∧
      (∃ v : ℝ, 0 ≤ v ∧
        Tendsto (fun t ↦ smoothedObjective F lam mu A (dcaIterates F lam mu A X₀ t))
          atTop (𝓝 v)) ∧
      (∃ Xstar : EMat k d, MapClusterPt Xstar atTop (dcaIterates F lam mu A X₀)) ∧
      (∀ Xstar : EMat k d, MapClusterPt Xstar atTop (dcaIterates F lam mu A X₀) →
        IsDCACriticalPoint F lam mu A Xstar) :=
  dca_convergence hFc hFconv hF0 hlam hmu A (isDCASequence_dcaIterates F hlam.le hmu A X₀)
end DCAConvergence

end Papers.arxiv_2601_16576
