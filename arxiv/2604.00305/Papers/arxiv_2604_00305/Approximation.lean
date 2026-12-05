module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, S. Sivaranjani, and Jun Liu,
   "Set-Based Value Function Characterization and Neural Approximation of Stabilization Domains for
   Input-Constrained Discrete-Time Systems", arXiv:2604.00305 (v2),
   https://arxiv.org/abs/2604.00305. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00305.BellmanZubov

/-!
# Finite-Horizon Approximations, Injective Set Embeddings, and Physics-Informed Learning

This module formalizes Section V (`\label{sec:VFApproximation}`, lines 730–847) of Mohamed Serry,
S. Sivaranjani, and Jun Liu, *"Set-Based Value Function Characterization and Neural Approximation
of Stabilization Domains for Input-Constrained Discrete-Time Systems"* (`arXiv:2604.00305v2`),
inside `namespace Papers.arxiv_2604_00305`.

## Main declarations

* `finiteHorizonValueV`, `finiteHorizonValueW`, `tendsto_finiteHorizonValueV_setValueVReal`,
  `tendsto_finiteHorizonValueW_setValueW`: Finite-horizon value function approximations
  $\mathcal{V}_{N_s}, \mathcal{W}_{N_s}$ and their monotone convergence (Section V-A).
* `trajApproxReachableCompacts`, `trajApproxReachableCompacts_le_reachableCompacts`,
  `sampledFiniteHorizonValueV`, `sampledFiniteHorizonValueW`,
  `finiteHorizonValueV_singleton_le_sampled_trajApprox`,
  `finiteHorizonValueW_singleton_le_sampled_trajApprox`: Trajectory-sampled reachable set inner
  approximation $\tilde{\mathcal{R}}(\{x\}, k)$ and sampled finite-horizon value functions
  $\tilde{\mathcal{V}}_{N_s}, \tilde{\mathcal{W}}_{N_s}$ (Section V-A).
* `setEmbeddingDomain`, `IsInjectiveSetEmbedding`, `exists_factor_through_setEmbedding`: The
  set family $\mathcal{S}$, Assumption 2, and factorization of
  set functionals through injective finite-dimensional embeddings (Section V-B).
* `pinnDataResidual`, `pinnPhysicsResidual`, `pinnDataLoss`, `pinnPhysicsLoss`,
  `pinnCompositeLoss`, `stateSpaceValueApprox`: Data-driven and physics-informed residuals,
  `ℕ+`-guarded empirical losses, zero-residual verification at $\mathcal{W}$, and state-space
  network evaluation $\omega_{\mathrm{nn},\theta}(x) = \tilde{\omega}_{\mathrm{nn},\theta}(
  \mathcal{T}(\{x\}))$ (Section V-B).
-/

public section

namespace Papers.arxiv_2604_00305

open TopologicalSpace Filter Set
open scoped Topology ENNReal

/-! ### 1. Section V-A: Finite-Horizon Value Function Approximations -/

/-- The finite-horizon approximation
$\mathcal{V}_{N_s}(X) = \sum_{k=0}^{N_s} \Psi(\mathcal{R}(X, k))$ of the set-based value function
$\mathcal{V}$ at truncation horizon $N_s \in \mathbb{N}$ (Section V-A, lines 738–739). -/
noncomputable def finiteHorizonValueV {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (N_s : ℕ) (X : NonemptyCompacts E) : ℝ :=
  ∑ k ∈ Finset.range (N_s + 1), setStageCost α (reachableCompacts f hf U X k)

/-- Unfolding lemma for `finiteHorizonValueV`. -/
theorem finiteHorizonValueV_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (N_s : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf U α N_s X =
      ∑ k ∈ Finset.range (N_s + 1), setStageCost α (reachableCompacts f hf U X k) := by
  rfl

/-- At horizon $N_s = 0$, $\mathcal{V}_0(X) = \Psi(X)$. -/
@[simp, grind =]
lemma finiteHorizonValueV_zero {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf U α 0 X = setStageCost α X := by
  simp [finiteHorizonValueV_def]

/-- Horizon recursion for `finiteHorizonValueV`:
$\mathcal{V}_{N_s + 1}(X) = \mathcal{V}_{N_s}(X) + \Psi(\mathcal{R}(X, N_s + 1))$. -/
theorem finiteHorizonValueV_succ {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (N_s : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf U α (N_s + 1) X =
      finiteHorizonValueV f hf U α N_s X +
        setStageCost α (reachableCompacts f hf U X (N_s + 1)) := by
  rw [finiteHorizonValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_range_succ (fun k ↦ setStageCost α (reachableCompacts f hf U X k)) (N_s + 1)

/-- The finite-horizon approximation
$\mathcal{W}_{N_s}(X) = 1 - \exp(-\mathcal{V}_{N_s}(X))$ of the transformed value function
$\mathcal{W}$ at truncation horizon $N_s \in \mathbb{N}$ (Section V-A, lines 738–754). -/
noncomputable def finiteHorizonValueW {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (N_s : ℕ) (X : NonemptyCompacts E) : ℝ :=
  1 - Real.exp (-finiteHorizonValueV f hf U α N_s X)

/-- Unfolding lemma for `finiteHorizonValueW`. -/
theorem finiteHorizonValueW_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (N_s : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf U α N_s X =
      1 - Real.exp (-finiteHorizonValueV f hf U α N_s X) := by
  rfl

/-- If $\alpha \ge 0$, then $\mathcal{V}_{N_s}(X) \ge 0$. -/
theorem finiteHorizonValueV_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (N_s : ℕ) (X : NonemptyCompacts E) :
    0 ≤ finiteHorizonValueV f hf U α N_s X := by
  rw [finiteHorizonValueV_def]
  exact Finset.sum_nonneg (fun k _ ↦ setStageCost_nonneg hα_nn (reachableCompacts f hf U X k))

/-- If $\alpha \ge 0$, then $\mathcal{W}_{N_s}(X) \ge 0$. -/
theorem finiteHorizonValueW_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (N_s : ℕ) (X : NonemptyCompacts E) :
    0 ≤ finiteHorizonValueW f hf U α N_s X := by
  rw [finiteHorizonValueW_def]
  have hexp : Real.exp (-finiteHorizonValueV f hf U α N_s X) ≤ 1 := by
    rw [Real.exp_le_one_iff, Left.neg_nonpos_iff]
    exact finiteHorizonValueV_nonneg hf U hα_nn N_s X
  linarith

/-- For every horizon $N_s$ and compact set $X$, $\mathcal{W}_{N_s}(X) < 1$. -/
theorem finiteHorizonValueW_lt_one {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) (N_s : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf U α N_s X < 1 := by
  rw [finiteHorizonValueW_def]
  linarith [Real.exp_pos (-finiteHorizonValueV f hf U α N_s X)]

/-- For a continuous stage cost $\alpha$, the finite-horizon value function $\mathcal{V}_{N_s}$ is
continuous on $\mathcal{K}(E)$. -/
theorem continuous_finiteHorizonValueV {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N_s : ℕ) :
    Continuous (finiteHorizonValueV f hf U α N_s) := by
  have hfn : finiteHorizonValueV f hf U α N_s =
      fun Y ↦ ∑ k ∈ Finset.range (N_s + 1), setStageCost α (reachableCompacts f hf U Y k) :=
    funext (finiteHorizonValueV_def f hf U α N_s)
  rw [hfn]
  exact continuous_sum_setStageCost_reachableCompacts hf U hα (N_s + 1)

/-- For a continuous stage cost $\alpha$, the finite-horizon transformed value function
$\mathcal{W}_{N_s}$ is continuous on $\mathcal{K}(E)$. -/
theorem continuous_finiteHorizonValueW {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N_s : ℕ) :
    Continuous (finiteHorizonValueW f hf U α N_s) := by
  have hfn : finiteHorizonValueW f hf U α N_s =
      fun Y ↦ 1 - Real.exp (-finiteHorizonValueV f hf U α N_s Y) :=
    funext (finiteHorizonValueW_def f hf U α N_s)
  rw [hfn]
  exact continuous_const.sub
    (Real.continuous_exp.comp (continuous_finiteHorizonValueV hf U hα N_s).neg)

/-- When $\alpha \ge 0$, the finite-horizon value function $\mathcal{V}_{N_s}(X)$ is nondecreasing
in the truncation horizon $N_s$. -/
theorem finiteHorizonValueV_mono_horizon {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (X : NonemptyCompacts E) :
    finiteHorizonValueV f hf U α N₁ X ≤ finiteHorizonValueV f hf U α N₂ X := by
  rw [finiteHorizonValueV_def, finiteHorizonValueV_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.add_le_add_right hN 1))
    (fun k _ _ ↦ setStageCost_nonneg hα_nn (reachableCompacts f hf U X k))

/-- When $\alpha \ge 0$, the finite-horizon transformed value function $\mathcal{W}_{N_s}(X)$ is
nondecreasing in the truncation horizon $N_s$. -/
theorem finiteHorizonValueW_mono_horizon {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf U α N₁ X ≤ finiteHorizonValueW f hf U α N₂ X := by
  rw [finiteHorizonValueW_def, finiteHorizonValueW_def]
  have hV := finiteHorizonValueV_mono_horizon hf U hα_nn hN X
  have hexp : Real.exp (-finiteHorizonValueV f hf U α N₂ X) ≤
      Real.exp (-finiteHorizonValueV f hf U α N₁ X) :=
    Real.exp_le_exp.mpr (neg_le_neg hV)
  linarith

/-- When $\alpha \ge 0$, the finite-horizon approximation $\mathcal{V}_{N_s}(X)$ is bounded above
by the infinite-horizon value function $\mathcal{V}(X)$ in `ℝ≥0∞`. -/
theorem ofReal_finiteHorizonValueV_le_setValueV {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (N_s : ℕ) (X : NonemptyCompacts E) :
    ENNReal.ofReal (finiteHorizonValueV f hf U α N_s X) ≤ setValueV f hf U α X := by
  rw [finiteHorizonValueV_def,
    ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ setStageCost_nonneg hα_nn _), setValueV_def]
  exact sum_le_tsum (Finset.range (N_s + 1))

/-- When $\alpha \ge 0$ and $\mathcal{V}(X) < \infty$, $\mathcal{V}_{N_s}(X) \le
\mathcal{V}_{\mathbb{R}}(X)$. -/
theorem finiteHorizonValueV_le_setValueVReal {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (N_s : ℕ) {X : NonemptyCompacts E} (hX : setValueV f hf U α X < ⊤) :
    finiteHorizonValueV f hf U α N_s X ≤ setValueVReal f hf U α X := by
  rw [setValueVReal_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hX.ne).mp
    (ofReal_finiteHorizonValueV_le_setValueV hf U hα_nn N_s X)

/-- When $\alpha \ge 0$, the finite-horizon transformed value function $\mathcal{W}_{N_s}(X)$ is
bounded above by the exact value function $\mathcal{W}(X)$. -/
theorem finiteHorizonValueW_le_setValueW {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    (N_s : ℕ) (X : NonemptyCompacts E) :
    finiteHorizonValueW f hf U α N_s X ≤ setValueW f hf U α X := by
  by_cases hX : setValueV f hf U α X = ⊤
  · have hW : setValueW f hf U α X = 1 :=
      (setValueW_eq_one_iff_setValueV_eq_top f hf U α X).mpr hX
    rw [hW]
    exact le_of_lt (finiteHorizonValueW_lt_one f hf U α N_s X)
  · have hlt : setValueV f hf U α X < ⊤ := lt_top_iff_ne_top.mpr hX
    rw [setValueW_eq_one_sub_exp_of_lt_top hf U α hlt, finiteHorizonValueW_def]
    have hV := finiteHorizonValueV_le_setValueVReal hf U hα_nn N_s hlt
    have hexp : Real.exp (-setValueVReal f hf U α X) ≤
        Real.exp (-finiteHorizonValueV f hf U α N_s X) :=
      Real.exp_le_exp.mpr (neg_le_neg hV)
    linarith

/-- As the truncation horizon $N_s \to \infty$, $\mathcal{V}_{N_s}(X)$ converges to
$\mathcal{V}_{\mathbb{R}}(X)$ for every $X \in \mathcal{K}(E)$ with $\mathcal{V}(X) < \infty$. -/
theorem tendsto_finiteHorizonValueV_setValueVReal {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {X : NonemptyCompacts E} (hX : setValueV f hf U α X < ⊤) :
    Filter.Tendsto (fun N_s ↦ finiteHorizonValueV f hf U α N_s X) Filter.atTop
      (nhds (setValueVReal f hf U α X)) := by
  have hsum : Summable (fun k : ℕ ↦ setStageCost α (reachableCompacts f hf U X k)) :=
    (setValueV_lt_top_iff_summable hf U hα_nn X).mp hX
  rw [setValueVReal_eq_tsum hf U hα_nn X]
  simp only [finiteHorizonValueV_def]
  exact hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)

/-- As the truncation horizon $N_s \to \infty$, $\mathcal{W}_{N_s}(X)$ converges to
$\mathcal{W}(X)$ for every $X \in \mathcal{K}(E)$ with $\mathcal{V}(X) < \infty$. -/
theorem tendsto_finiteHorizonValueW_setValueW {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ x, 0 ≤ α x)
    {X : NonemptyCompacts E} (hX : setValueV f hf U α X < ⊤) :
    Filter.Tendsto (fun N_s ↦ finiteHorizonValueW f hf U α N_s X) Filter.atTop
      (nhds (setValueW f hf U α X)) := by
  rw [setValueW_eq_one_sub_exp_of_lt_top hf U α hX]
  simp only [finiteHorizonValueW_def]
  have h_cont : Continuous (fun v : ℝ ↦ 1 - Real.exp (-v)) :=
    continuous_const.sub (Real.continuous_exp.comp continuous_neg)
  exact (h_cont.tendsto (setValueVReal f hf U α X)).comp
    (tendsto_finiteHorizonValueV_setValueVReal hf U hα_nn hX)

/-! ### 2. Trajectory-Sampled Reachable Set and Value Function Approximations -/

/-- The trajectory-sampled reachable set approximation
$\tilde{\mathcal{R}}(\{x\}, k) = \bigcup_{j=1}^{N_{\mathrm{traj}}} \{\varphi_x^{\pi^{(j)}}(k)\}$
for $N_{\mathrm{traj}} \ge 1$ sampled input signals $\pi^{(j)}$ (Section V-A, lines 745–749). -/
def trajApproxReachableCompacts {E U_sp : Type*} [TopologicalSpace E]
    (f : E → U_sp → E) {N_traj : ℕ} [NeZero N_traj]
    (π_sample : Fin N_traj → ℕ → U_sp) (x : E) (k : ℕ) : NonemptyCompacts E where
  carrier := Set.range (fun j : Fin N_traj ↦ Dynamics.autonomousRollout f x (π_sample j) k)
  isCompact' := (Set.finite_range _).isCompact
  nonempty' := Set.range_nonempty _

/-- The underlying set of `trajApproxReachableCompacts f π_sample x k` is the finite image of
sampled trajectory states at step $k$. -/
@[simp, grind =]
lemma coe_trajApproxReachableCompacts {E U_sp : Type*} [TopologicalSpace E]
    (f : E → U_sp → E) {N_traj : ℕ} [NeZero N_traj]
    (π_sample : Fin N_traj → ℕ → U_sp) (x : E) (k : ℕ) :
    (trajApproxReachableCompacts f π_sample x k : Set E) =
      Set.range (fun j : Fin N_traj ↦ Dynamics.autonomousRollout f x (π_sample j) k) := by
  rfl

/-- Membership characterization for `trajApproxReachableCompacts`. -/
@[simp, grind =]
lemma mem_trajApproxReachableCompacts_iff {E U_sp : Type*} [TopologicalSpace E]
    (f : E → U_sp → E) {N_traj : ℕ} [NeZero N_traj]
    (π_sample : Fin N_traj → ℕ → U_sp) (x : E) (k : ℕ) {y : E} :
    y ∈ trajApproxReachableCompacts f π_sample x k ↔
      ∃ j : Fin N_traj, Dynamics.autonomousRollout f x (π_sample j) k = y := by
  rfl

/-- When all sampled input signals $\pi^{(j)}$ are admissible ($\pi^{(j)} \in U^{\mathbb{Z}_+}$),
the trajectory-sampled reachable set $\tilde{\mathcal{R}}(\{x\}, k)$ is an inner approximation
(subset) of the exact reachable set $\mathcal{R}(\{x\}, k)$. -/
theorem trajApproxReachableCompacts_le_reachableCompacts {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {N_traj : ℕ} [NeZero N_traj]
    {π_sample : Fin N_traj → ℕ → U_sp}
    (hπ : ∀ j : Fin N_traj, π_sample j ∈ admissibleSignals (U : Set U_sp))
    (x : E) (k : ℕ) :
    trajApproxReachableCompacts f π_sample x k ≤ reachableCompacts f hf U {x} k := by
  intro y hy
  rw [mem_trajApproxReachableCompacts_iff] at hy
  rcases hy with ⟨j, rfl⟩
  rw [mem_reachableCompacts_iff]
  exact ⟨x, by simp, π_sample j, hπ j, rfl⟩

/-- The approximate finite-horizon value function
$\tilde{\mathcal{V}}_{N_s}(X) = \sum_{k=0}^{N_s} \Psi(\tilde{\mathcal{R}}(X, k))$ associated with a
reachable-set approximation $\tilde{\mathcal{R}}$ (Section V-A, lines 750–752). -/
noncomputable def sampledFiniteHorizonValueV {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (N_s : ℕ) (R_approx : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (X : NonemptyCompacts E) : ℝ :=
  ∑ k ∈ Finset.range (N_s + 1), setStageCost α (R_approx X k)

/-- Unfolding lemma for `sampledFiniteHorizonValueV`. -/
theorem sampledFiniteHorizonValueV_def {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (N_s : ℕ) (R_approx : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (X : NonemptyCompacts E) :
    sampledFiniteHorizonValueV α N_s R_approx X =
      ∑ k ∈ Finset.range (N_s + 1), setStageCost α (R_approx X k) := by
  rfl

/-- The approximate finite-horizon transformed value function
$\tilde{\mathcal{W}}_{N_s}(X) = 1 - \exp(-\tilde{\mathcal{V}}_{N_s}(X))$ associated with a
reachable-set approximation $\tilde{\mathcal{R}}$ (Section V-A, lines 752–754). -/
noncomputable def sampledFiniteHorizonValueW {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (N_s : ℕ) (R_approx : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (X : NonemptyCompacts E) : ℝ :=
  1 - Real.exp (-sampledFiniteHorizonValueV α N_s R_approx X)

/-- Unfolding lemma for `sampledFiniteHorizonValueW`. -/
theorem sampledFiniteHorizonValueW_def {E : Type*} [TopologicalSpace E]
    (α : E → ℝ) (N_s : ℕ) (R_approx : NonemptyCompacts E → ℕ → NonemptyCompacts E)
    (X : NonemptyCompacts E) :
    sampledFiniteHorizonValueW α N_s R_approx X =
      1 - Real.exp (-sampledFiniteHorizonValueV α N_s R_approx X) := by
  rfl

/-- Any inner reachable-set approximation $\tilde{\mathcal{R}}(X, k) \subseteq \mathcal{R}(X, k)$
for $0 \le k \le N_s$ yields an upper bound
$\mathcal{V}_{N_s}(X) \le \tilde{\mathcal{V}}_{N_s}(X)$. -/
theorem finiteHorizonValueV_le_sampledFiniteHorizonValueV {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N_s : ℕ)
    {R_approx : NonemptyCompacts E → ℕ → NonemptyCompacts E}
    {X : NonemptyCompacts E}
    (hR : ∀ k ≤ N_s, R_approx X k ≤ reachableCompacts f hf U X k) :
    finiteHorizonValueV f hf U α N_s X ≤ sampledFiniteHorizonValueV α N_s R_approx X := by
  rw [finiteHorizonValueV_def, sampledFiniteHorizonValueV_def]
  refine Finset.sum_le_sum (fun k hk ↦ ?_)
  exact setStageCost_anti hα (hR k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

/-- Any inner reachable-set approximation $\tilde{\mathcal{R}}(X, k) \subseteq \mathcal{R}(X, k)$
for $0 \le k \le N_s$ yields an upper bound
$\mathcal{W}_{N_s}(X) \le \tilde{\mathcal{W}}_{N_s}(X)$. -/
theorem finiteHorizonValueW_le_sampledFiniteHorizonValueW {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N_s : ℕ)
    {R_approx : NonemptyCompacts E → ℕ → NonemptyCompacts E}
    {X : NonemptyCompacts E}
    (hR : ∀ k ≤ N_s, R_approx X k ≤ reachableCompacts f hf U X k) :
    finiteHorizonValueW f hf U α N_s X ≤ sampledFiniteHorizonValueW α N_s R_approx X := by
  rw [finiteHorizonValueW_def, sampledFiniteHorizonValueW_def]
  have hV := finiteHorizonValueV_le_sampledFiniteHorizonValueV hf U hα N_s hR
  have hexp : Real.exp (-sampledFiniteHorizonValueV α N_s R_approx X) ≤
      Real.exp (-finiteHorizonValueV f hf U α N_s X) :=
    Real.exp_le_exp.mpr (neg_le_neg hV)
  linarith

/-- Specializing `finiteHorizonValueV_le_sampledFiniteHorizonValueV` to the trajectory-sampled
inner approximation $\tilde{\mathcal{R}}(\{x\}, k)$:
$\mathcal{V}_{N_s}(\{x\}) \le \tilde{\mathcal{V}}_{N_s}(\{x\})$. -/
theorem finiteHorizonValueV_singleton_le_sampled_trajApprox {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N_s : ℕ)
    {N_traj : ℕ} [NeZero N_traj] {π_sample : Fin N_traj → ℕ → U_sp}
    (hπ : ∀ j : Fin N_traj, π_sample j ∈ admissibleSignals (U : Set U_sp)) (x : E) :
    finiteHorizonValueV f hf U α N_s {x} ≤
      sampledFiniteHorizonValueV α N_s
        (fun _ k ↦ trajApproxReachableCompacts f π_sample x k) {x} :=
  finiteHorizonValueV_le_sampledFiniteHorizonValueV hf U hα N_s
    (fun k _ ↦ trajApproxReachableCompacts_le_reachableCompacts f hf U hπ x k)

/-- Specializing `finiteHorizonValueW_le_sampledFiniteHorizonValueW` to the trajectory-sampled
inner approximation $\tilde{\mathcal{R}}(\{x\}, k)$:
$\mathcal{W}_{N_s}(\{x\}) \le \tilde{\mathcal{W}}_{N_s}(\{x\})$. -/
theorem finiteHorizonValueW_singleton_le_sampled_trajApprox {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα : Continuous α) (N_s : ℕ)
    {N_traj : ℕ} [NeZero N_traj] {π_sample : Fin N_traj → ℕ → U_sp}
    (hπ : ∀ j : Fin N_traj, π_sample j ∈ admissibleSignals (U : Set U_sp)) (x : E) :
    finiteHorizonValueW f hf U α N_s {x} ≤
      sampledFiniteHorizonValueW α N_s
        (fun _ k ↦ trajApproxReachableCompacts f π_sample x k) {x} :=
  finiteHorizonValueW_le_sampledFiniteHorizonValueW hf U hα N_s
    (fun k _ ↦ trajApproxReachableCompacts_le_reachableCompacts f hf U hπ x k)

/-! ### 3. Section V-B: Set Embedding (Assumption 2) and PINN Loss Formulation -/

/-- The family $\mathcal{S} = \{\{x\} : x \in E\} \cup \{F(\{x\}) : x \in E\}$ of singleton sets
and one-step reachable sets from singletons (Assumption 2,
lines 768–775). -/
def setEmbeddingDomain {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) : Set (NonemptyCompacts E) :=
  (Set.range fun x : E ↦ ({x} : NonemptyCompacts E)) ∪
    (Set.range fun x : E ↦ setStepMap f hf U {x})

/-- Unfolding lemma for `setEmbeddingDomain`. -/
theorem setEmbeddingDomain_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) :
    setEmbeddingDomain f hf U =
      (Set.range fun x : E ↦ ({x} : NonemptyCompacts E)) ∪
        (Set.range fun x : E ↦ setStepMap f hf U {x}) := by
  rfl

/-- Every singleton $\{x\}$ belongs to $\mathcal{S} = \mathrm{setEmbeddingDomain}\ f\ hf\ U$. -/
lemma singleton_mem_setEmbeddingDomain {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (x : E) :
    ({x} : NonemptyCompacts E) ∈ setEmbeddingDomain f hf U :=
  Or.inl ⟨x, rfl⟩

/-- Every one-step reachable set $F(\{x\})$ from a singleton belongs to
$\mathcal{S} = \mathrm{setEmbeddingDomain}\ f\ hf\ U$. -/
lemma setStepMap_singleton_mem_setEmbeddingDomain {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (x : E) :
    setStepMap f hf U {x} ∈ setEmbeddingDomain f hf U :=
  Or.inr ⟨x, rfl⟩

/-- **Assumption 2** (`\label{assumption:embedding}`, lines 767–783): A mapping
$\mathcal{T} : \mathcal{K}(E) \to \mathbb{R}^L$ is an injective finite-dimensional set embedding on
$\mathcal{S} = \{\{x\} : x \in E\} \cup \{F(\{x\}) : x \in E\}$. -/
def IsInjectiveSetEmbedding {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {L : ℕ} (T : NonemptyCompacts E → (Fin L → ℝ)) : Prop :=
  Set.InjOn T (setEmbeddingDomain f hf U)

/-- Unfolding lemma for `IsInjectiveSetEmbedding`. -/
theorem isInjectiveSetEmbedding_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {L : ℕ} (T : NonemptyCompacts E → (Fin L → ℝ)) :
    IsInjectiveSetEmbedding f hf U T = Set.InjOn T (setEmbeddingDomain f hf U) := by
  rfl

/-- Characterization of `IsInjectiveSetEmbedding`. -/
@[simp, grind =]
lemma isInjectiveSetEmbedding_iff {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} {hf : Continuous (Function.uncurry f)}
    {U : NonemptyCompacts U_sp} {L : ℕ} {T : NonemptyCompacts E → (Fin L → ℝ)} :
    IsInjectiveSetEmbedding f hf U T ↔ Set.InjOn T (setEmbeddingDomain f hf U) := by
  rfl

/-- Under Assumption 2 (`IsInjectiveSetEmbedding`), every real-valued functional $G$ on
$\mathcal{K}(E)$ factors through $\mathcal{T}$ on $\mathcal{S}$: there exists
$\tilde{g} : \mathbb{R}^L \to \mathbb{R}$ with $\tilde{g}(\mathcal{T}(X)) = G(X)$ for all
$X \in \mathcal{S}$ (Section V-B, lines 776–786). -/
theorem exists_factor_through_setEmbedding {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    {f : E → U_sp → E} {hf : Continuous (Function.uncurry f)}
    {U : NonemptyCompacts U_sp} {L : ℕ} {T : NonemptyCompacts E → (Fin L → ℝ)}
    (hT : IsInjectiveSetEmbedding f hf U T) (G : NonemptyCompacts E → ℝ) :
    ∃ g_tilde : (Fin L → ℝ) → ℝ, ∀ X ∈ setEmbeddingDomain f hf U, g_tilde (T X) = G X := by
  classical
  refine ⟨fun z ↦ if hz : ∃ X ∈ setEmbeddingDomain f hf U, T X = z then G hz.choose else 0,
    fun X hX ↦ ?_⟩
  have hz : ∃ Y ∈ setEmbeddingDomain f hf U, T Y = T X := ⟨X, hX, rfl⟩
  simp only [hz, ↓reduceDIte]
  exact congrArg G (hT hz.choose_spec.1 hX hz.choose_spec.2)

/-- The data-driven residual
$J_{\mathrm{d},\theta}(X) =
(\tilde{\mathcal{W}}_{N_s}(X) - \tilde{\omega}_{\mathrm{nn},\theta}(\mathcal{T}(X)))^2$
penalizing the discrepancy between a target value approximation $\tilde{\mathcal{W}}$ and the
network output $\tilde{\omega} \circ \mathcal{T}$ (Section V-B, lines 811–819). -/
def pinnDataResidual {E : Type*} [TopologicalSpace E] {L : ℕ}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (X : NonemptyCompacts E) : ℝ :=
  (W_tilde X - ω_tilde (T X)) ^ 2

/-- Unfolding lemma for `pinnDataResidual`. -/
theorem pinnDataResidual_def {E : Type*} [TopologicalSpace E] {L : ℕ}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (X : NonemptyCompacts E) :
    pinnDataResidual W_tilde T ω_tilde X = (W_tilde X - ω_tilde (T X)) ^ 2 := by
  rfl

/-- The physics-informed (Zubov/Bellman) residual
$J_{\mathrm{pi},\theta}(X) = (\tilde{\omega}(\mathcal{T}(X)) - \tilde{\omega}(\mathcal{T}(F(X))) -
(1 - \exp(-\Psi(X)))(1 - \tilde{\omega}(\mathcal{T}(F(X)))))^2$ enforcing the set-based Bellman
equation `\eqref{eq:ZubovEqn1}` (Section V-B, lines 821–838). -/
noncomputable def pinnPhysicsResidual {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (X : NonemptyCompacts E) : ℝ :=
  (ω_tilde (T X) - ω_tilde (T (setStepMap f hf U X)) -
    (1 - Real.exp (-setStageCost α X)) * (1 - ω_tilde (T (setStepMap f hf U X)))) ^ 2

/-- Unfolding lemma for `pinnPhysicsResidual`. -/
theorem pinnPhysicsResidual_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (X : NonemptyCompacts E) :
    pinnPhysicsResidual f hf U α T ω_tilde X =
      (ω_tilde (T X) - ω_tilde (T (setStepMap f hf U X)) -
        (1 - Real.exp (-setStageCost α X)) * (1 - ω_tilde (T (setStepMap f hf U X)))) ^ 2 := by
  rfl

/-- The empirical data-driven loss
$\mathcal{L}_{\mathrm{d}}(\theta) = \frac{1}{N_{\mathrm{d}}} \sum_{i=1}^{N_{\mathrm{d}}}
J_{\mathrm{d},\theta}(\{z_{\mathrm{d}}^{(i)}\})$ over $N_{\mathrm{d}} \ge 1$ sampled states
(Section V-B, lines 798–803). -/
noncomputable def pinnDataLoss {E : Type*} [TopologicalSpace E] {L : ℕ} {N_d : ℕ+}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (z_d : Fin (N_d : ℕ) → E) : ℝ :=
  (1 / ((N_d : ℕ) : ℝ)) * ∑ i : Fin (N_d : ℕ), pinnDataResidual W_tilde T ω_tilde {z_d i}

/-- Unfolding lemma for `pinnDataLoss`. -/
theorem pinnDataLoss_def {E : Type*} [TopologicalSpace E] {L : ℕ} {N_d : ℕ+}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (z_d : Fin (N_d : ℕ) → E) :
    pinnDataLoss W_tilde T ω_tilde z_d =
      (1 / ((N_d : ℕ) : ℝ)) * ∑ i : Fin (N_d : ℕ), pinnDataResidual W_tilde T ω_tilde {z_d i} := by
  rfl

/-- The empirical physics-informed loss
$\mathcal{L}_{\mathrm{pi}}(\theta) = \frac{1}{N_{\mathrm{pi}}} \sum_{i=1}^{N_{\mathrm{pi}}}
J_{\mathrm{pi},\theta}(\{z_{\mathrm{pi}}^{(i)}\})$ over $N_{\mathrm{pi}} \ge 1$ collocation points
(Section V-B, lines 805–810). -/
noncomputable def pinnPhysicsLoss {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_pi : ℕ+}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (z_pi : Fin (N_pi : ℕ) → E) : ℝ :=
  (1 / ((N_pi : ℕ) : ℝ)) * ∑ i : Fin (N_pi : ℕ), pinnPhysicsResidual f hf U α T ω_tilde {z_pi i}

/-- Unfolding lemma for `pinnPhysicsLoss`. -/
theorem pinnPhysicsLoss_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_pi : ℕ+}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (z_pi : Fin (N_pi : ℕ) → E) :
    pinnPhysicsLoss f hf U α T ω_tilde z_pi =
      (1 / ((N_pi : ℕ) : ℝ)) *
        ∑ i : Fin (N_pi : ℕ), pinnPhysicsResidual f hf U α T ω_tilde {z_pi i} := by
  rfl

/-- The composite PINN training loss
$\mathcal{L}(\theta) = \lambda_{\mathrm{d}} \mathcal{L}_{\mathrm{d}}(\theta) +
\lambda_{\mathrm{pi}} \mathcal{L}_{\mathrm{pi}}(\theta)$ (Section V-B, lines 789–795). -/
noncomputable def pinnCompositeLoss {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_d N_pi : ℕ+}
    (lam_d lam_pi : ℝ) (W_tilde : NonemptyCompacts E → ℝ)
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (z_d : Fin (N_d : ℕ) → E) (z_pi : Fin (N_pi : ℕ) → E) : ℝ :=
  lam_d * pinnDataLoss W_tilde T ω_tilde z_d +
    lam_pi * pinnPhysicsLoss f hf U α T ω_tilde z_pi

/-- Unfolding lemma for `pinnCompositeLoss`. -/
theorem pinnCompositeLoss_def {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_d N_pi : ℕ+}
    (lam_d lam_pi : ℝ) (W_tilde : NonemptyCompacts E → ℝ)
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (z_d : Fin (N_d : ℕ) → E) (z_pi : Fin (N_pi : ℕ) → E) :
    pinnCompositeLoss f hf U α lam_d lam_pi W_tilde T ω_tilde z_d z_pi =
      lam_d * pinnDataLoss W_tilde T ω_tilde z_d +
        lam_pi * pinnPhysicsLoss f hf U α T ω_tilde z_pi := by
  rfl

/-- The state-space neural value function approximation
$\omega_{\mathrm{nn},\theta}(x) = \tilde{\omega}_{\mathrm{nn},\theta}(\mathcal{T}(\{x\}))$
(Section V-B, lines 844–847). -/
def stateSpaceValueApprox {E : Type*} [TopologicalSpace E] {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ) (x : E) : ℝ :=
  ω_tilde (T {x})

/-- Unfolding lemma for `stateSpaceValueApprox`. -/
theorem stateSpaceValueApprox_def {E : Type*} [TopologicalSpace E] {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ) (x : E) :
    stateSpaceValueApprox T ω_tilde x = ω_tilde (T {x}) := by
  rfl

/-- Pointwise evaluation of `stateSpaceValueApprox`. -/
@[simp, grind =]
lemma stateSpaceValueApprox_apply {E : Type*} [TopologicalSpace E] {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ) (x : E) :
    stateSpaceValueApprox T ω_tilde x = ω_tilde (T {x}) := by
  rfl

/-- The data-driven residual $J_{\mathrm{d},\theta}(X)$ is nonnegative. -/
theorem pinnDataResidual_nonneg {E : Type*} [TopologicalSpace E] {L : ℕ}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (X : NonemptyCompacts E) :
    0 ≤ pinnDataResidual W_tilde T ω_tilde X :=
  sq_nonneg _

/-- The data-driven residual $J_{\mathrm{d},\theta}(X)$ vanishes if and only if
$\tilde{\omega}(\mathcal{T}(X)) = \tilde{\mathcal{W}}(X)$. -/
theorem pinnDataResidual_eq_zero_iff {E : Type*} [TopologicalSpace E] {L : ℕ}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (X : NonemptyCompacts E) :
    pinnDataResidual W_tilde T ω_tilde X = 0 ↔ W_tilde X = ω_tilde (T X) := by
  rw [pinnDataResidual_def, sq_eq_zero_iff, sub_eq_zero]

/-- The physics-informed residual $J_{\mathrm{pi},\theta}(X)$ is nonnegative. -/
theorem pinnPhysicsResidual_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (X : NonemptyCompacts E) :
    0 ≤ pinnPhysicsResidual f hf U α T ω_tilde X :=
  sq_nonneg _

/-- The physics-informed residual $J_{\mathrm{pi},\theta}(X)$ vanishes if and only if
$\tilde{\omega} \circ \mathcal{T}$ satisfies the set-based Zubov/Bellman equation at $X$. -/
theorem pinnPhysicsResidual_eq_zero_iff {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (X : NonemptyCompacts E) :
    pinnPhysicsResidual f hf U α T ω_tilde X = 0 ↔
      ω_tilde (T X) - ω_tilde (T (setStepMap f hf U X)) =
        (1 - Real.exp (-setStageCost α X)) * (1 - ω_tilde (T (setStepMap f hf U X))) := by
  rw [pinnPhysicsResidual_def, sq_eq_zero_iff, sub_eq_zero]

/-- Any representation $\tilde{\omega} \circ \mathcal{T}$ agreeing with the exact set-based value
function $\mathcal{W}$ at $\{x\}$ and $F(\{x\})$ achieves zero physics-informed residual
$J_{\mathrm{pi},\theta}(\{x\}) = 0$ by Theorem 11 (`setValueW_sub_setStepMap_eq_zubovXi`). -/
theorem pinnPhysicsResidual_setValueW_eq_zero {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ y, 0 ≤ α y) {L : ℕ}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    {x : E} (hX : ω_tilde (T {x}) = setValueW f hf U α {x})
    (hFX : ω_tilde (T (setStepMap f hf U {x})) = setValueW f hf U α (setStepMap f hf U {x})) :
    pinnPhysicsResidual f hf U α T ω_tilde {x} = 0 := by
  rw [pinnPhysicsResidual_eq_zero_iff, hX, hFX, ← zubovXi_def]
  exact setValueW_sub_setStepMap_eq_zubovXi f hf U hα_nn {x}

/-- The empirical data-driven loss $\mathcal{L}_{\mathrm{d}}$ is nonnegative. -/
theorem pinnDataLoss_nonneg {E : Type*} [TopologicalSpace E] {L : ℕ} {N_d : ℕ+}
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (z_d : Fin (N_d : ℕ) → E) :
    0 ≤ pinnDataLoss W_tilde T ω_tilde z_d := by
  rw [pinnDataLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun i _ ↦ pinnDataResidual_nonneg W_tilde T ω_tilde {z_d i}))

/-- The empirical physics-informed loss $\mathcal{L}_{\mathrm{pi}}$ is nonnegative. -/
theorem pinnPhysicsLoss_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_pi : ℕ+}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (z_pi : Fin (N_pi : ℕ) → E) :
    0 ≤ pinnPhysicsLoss f hf U α T ω_tilde z_pi := by
  rw [pinnPhysicsLoss_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun i _ ↦ pinnPhysicsResidual_nonneg f hf U α T ω_tilde {z_pi i}))

/-- If $\tilde{\omega} \circ \mathcal{T}$ agrees with $\mathcal{W}$ on the embedding domain
$\mathcal{S}$, then the physics-informed loss $\mathcal{L}_{\mathrm{pi}}$ vanishes for all
collocation samples $z_{\mathrm{pi}}$. -/
theorem pinnPhysicsLoss_setValueW_eq_zero {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) {α : E → ℝ} (hα_nn : ∀ y, 0 ≤ α y) {L : ℕ} {N_pi : ℕ+}
    (T : NonemptyCompacts E → (Fin L → ℝ)) (ω_tilde : (Fin L → ℝ) → ℝ)
    (hW : ∀ X ∈ setEmbeddingDomain f hf U, ω_tilde (T X) = setValueW f hf U α X)
    (z_pi : Fin (N_pi : ℕ) → E) :
    pinnPhysicsLoss f hf U α T ω_tilde z_pi = 0 := by
  rw [pinnPhysicsLoss_def]
  have hzero : ∀ i : Fin (N_pi : ℕ),
      pinnPhysicsResidual f hf U α T ω_tilde {z_pi i} = 0 := fun i ↦
    pinnPhysicsResidual_setValueW_eq_zero f hf U hα_nn T ω_tilde
      (hW {z_pi i} (singleton_mem_setEmbeddingDomain f hf U (z_pi i)))
      (hW (setStepMap f hf U {z_pi i})
        (setStepMap_singleton_mem_setEmbeddingDomain f hf U (z_pi i)))
  simp [hzero]

/-- For nonnegative loss weights $\lambda_{\mathrm{d}}, \lambda_{\mathrm{pi}} \ge 0$, the composite
PINN loss $\mathcal{L}(\theta)$ is nonnegative. -/
theorem pinnCompositeLoss_nonneg {E U_sp : Type*} [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_d N_pi : ℕ+}
    {lam_d lam_pi : ℝ} (hlam_d : 0 ≤ lam_d) (hlam_pi : 0 ≤ lam_pi)
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (z_d : Fin (N_d : ℕ) → E) (z_pi : Fin (N_pi : ℕ) → E) :
    0 ≤ pinnCompositeLoss f hf U α lam_d lam_pi W_tilde T ω_tilde z_d z_pi := by
  rw [pinnCompositeLoss_def]
  exact add_nonneg (mul_nonneg hlam_d (pinnDataLoss_nonneg W_tilde T ω_tilde z_d))
    (mul_nonneg hlam_pi (pinnPhysicsLoss_nonneg f hf U α T ω_tilde z_pi))

/-- For strictly positive weights $\lambda_{\mathrm{d}}, \lambda_{\mathrm{pi}} > 0$ and
$N_{\mathrm{d}}, N_{\mathrm{pi}} \ge 1$, the composite PINN loss $\mathcal{L}(\theta)$ vanishes
if and only if both the data residuals at all $z_{\mathrm{d}}^{(i)}$ and the physics-informed
residuals at all $z_{\mathrm{pi}}^{(i)}$ vanish. -/
theorem pinnCompositeLoss_eq_zero_iff {E U_sp : Type*}
    [TopologicalSpace E] [TopologicalSpace U_sp]
    (f : E → U_sp → E) (hf : Continuous (Function.uncurry f))
    (U : NonemptyCompacts U_sp) (α : E → ℝ) {L : ℕ} {N_d N_pi : ℕ+}
    {lam_d lam_pi : ℝ} (hlam_d : 0 < lam_d) (hlam_pi : 0 < lam_pi)
    (W_tilde : NonemptyCompacts E → ℝ) (T : NonemptyCompacts E → (Fin L → ℝ))
    (ω_tilde : (Fin L → ℝ) → ℝ) (z_d : Fin (N_d : ℕ) → E) (z_pi : Fin (N_pi : ℕ) → E) :
    pinnCompositeLoss f hf U α lam_d lam_pi W_tilde T ω_tilde z_d z_pi = 0 ↔
      (∀ i : Fin (N_d : ℕ), pinnDataResidual W_tilde T ω_tilde {z_d i} = 0) ∧
        (∀ j : Fin (N_pi : ℕ), pinnPhysicsResidual f hf U α T ω_tilde {z_pi j} = 0) := by
  have hd_nn : 0 ≤ lam_d * pinnDataLoss W_tilde T ω_tilde z_d :=
    mul_nonneg (le_of_lt hlam_d) (pinnDataLoss_nonneg W_tilde T ω_tilde z_d)
  have hpi_nn : 0 ≤ lam_pi * pinnPhysicsLoss f hf U α T ω_tilde z_pi :=
    mul_nonneg (le_of_lt hlam_pi) (pinnPhysicsLoss_nonneg f hf U α T ω_tilde z_pi)
  have hNd_pos : (0 : ℝ) < (N_d : ℕ) := Nat.cast_pos.mpr N_d.pos
  have hNpi_pos : (0 : ℝ) < (N_pi : ℕ) := Nat.cast_pos.mpr N_pi.pos
  rw [pinnCompositeLoss_def, add_eq_zero_iff_of_nonneg hd_nn hpi_nn,
    mul_eq_zero, mul_eq_zero, or_iff_right hlam_d.ne', or_iff_right hlam_pi.ne',
    pinnDataLoss_def, pinnPhysicsLoss_def, mul_eq_zero, mul_eq_zero,
    or_iff_right (one_div_pos.mpr hNd_pos).ne', or_iff_right (one_div_pos.mpr hNpi_pos).ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ pinnDataResidual_nonneg _ _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ pinnPhysicsResidual_nonneg _ _ _ _ _ _ _)]
  simp only [Finset.mem_univ, forall_true_left]

end Papers.arxiv_2604_00305
