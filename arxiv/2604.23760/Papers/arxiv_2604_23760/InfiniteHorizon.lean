module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yishay Polatov, Oron Sabag, "Regret-Optimal
   Control for Finite-State Systems", arXiv:2604.23760, https://arxiv.org/abs/2604.23760.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2604_23760.Defs

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regret–Bellman Operator and Infinite-Horizon Regret Dynamic Programming

This module formalizes the discounted infinite-horizon dynamic-programming theory for regret-optimal
control of finite-state disturbance-driven systems under standard Lean axioms: the Regret–Bellman
operator $\mathcal{T}$ on the augmented tracking state space
$\mathcal{X} = \mathcal{S} \times \mathcal{S} \times \mathcal{W}^k$, its $\gamma$-contraction
property in the supremum norm, existence and uniqueness of its fixed point $J_k^\star$, geometric
convergence of value iteration, the $k$-stage prefix dynamic program $G_t$, the continuation game
value $\mathcal{C}(x) = J_k^\star(x)$, and optimal finite-memory policy synthesis.

## Main declarations

* `Papers.arxiv_2604_23760.DistDrivenSystem.bellmanStageCost`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.regretBellmanOp`: worst-case one-step Bellman stage
  objective and min-max Regret–Bellman operator $\mathcal{T}$.
* `Papers.arxiv_2604_23760.DistDrivenSystem.abs_regretBellmanOp_sub_le`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.norm_regretBellmanOp_sub_le`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.contractingWith_regretBellmanOp`: pointwise and
  supremum-norm $\gamma$-contraction bounds on $\mathcal{X} \to \mathbb{R}$.
* `Papers.arxiv_2604_23760.DistDrivenSystem.regretBellmanFixedPoint`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.tendsto_iterate_regretBellmanOp`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.norm_iterate_regretBellmanOp_sub_fixedPoint_le`:
  unique fixed point $J_k^\star$ of $\mathcal{T}$ and geometric value-iteration convergence.
* `Papers.arxiv_2604_23760.DistDrivenSystem.prefixStageCost`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.prefixValue`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.prefixValueZero`: $k$-stage backward prefix dynamic
  program $G_t$ ($0 \le t \le k$) with terminal value $J_k^\star(s, s_0, w_0^{k-1})$ and initial
  value $G_0(s_0)$.
* `Papers.arxiv_2604_23760.DistDrivenSystem.IsBellmanMinimizer`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.IsPrefixMinimizer`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.dpTrackingPolicy`: minimizing action selectors and
  finite-memory delayed-tracking controller synthesis.
* `Papers.arxiv_2604_23760.ContinuationPolicy`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.continuationValue`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.continuationValue_eq_regretBellmanFixedPoint`:
  infinite-horizon continuation min-max value $\mathcal{C}(x)$ and proof that
  $\mathcal{C}(x) = J_k^\star(x)$.
* `Papers.arxiv_2604_23760.DistDrivenSystem.optimalTrackingRegret_eq_prefixValueZero`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.trackingWorstLookaheadRegret_dpTrackingPolicy_eq`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.prefixValueZero_le_optimalRegret`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.dpCausalPolicy`,
  `DistDrivenSystem.optimalRegret_eq_prefixValueZero_of_actionIndependentStep`,
  `Papers.arxiv_2604_23760.DistDrivenSystem.optimalRegret_indep_lookahead`: exact DP optimality
  over `TrackingPolicy`, universal lower bound against unmodified `causalPolicies`, exact equality
  on unmodified `causalPolicies` under action-independent transitions, and lookahead-window
  invariance of `optimalRegret`.

## Source correspondence

* Section III, Definition 1 ((15)):
  `bellmanStageCost`, `regretBellmanOp`, `contractingWith_regretBellmanOp`,
  `regretBellmanFixedPoint`, `tendsto_iterate_regretBellmanOp`.
* Section III, Definition 2 ((16)): `prefixStageCost`, `prefixValue`,
  `prefixValue_last`, `prefixValue_castSucc`, `prefixValueZero`.
* Section III, Theorem 1 ((17)–(18)) and Section V ((24)–(27)):
  `IsBellmanMinimizer`, `IsPrefixMinimizer`, `dpTrackingPolicy`, `continuationValue`,
  `continuationValue_eq_regretBellmanFixedPoint`,
  `optimalTrackingRegret_eq_inf_sup_prefix_add_continuation`,
  `optimalTrackingRegret_eq_prefixValueZero`, `trackingWorstLookaheadRegret_dpTrackingPolicy_eq`,
  `prefixValueZero_le_optimalRegret`, `dpCausalPolicy`,
  `optimalRegret_eq_prefixValueZero_of_actionIndependentStep`.
-/

public section

namespace Papers.arxiv_2604_23760

/-! ### 1. Regret–Bellman operator, contraction, fixed point, and value iteration -/

namespace DistDrivenSystem
section BellmanOperator
variable {S A W : Type*}

/-- Worst-case one-step stage objective
$\max_{w \in \mathcal{W},\, a^{\mathrm{L}} \in \mathcal{A}} \{\rho(x, a^{\mathrm{C}},
a^{\mathrm{L}}, w) + \gamma J(F(x, a^{\mathrm{C}}, a^{\mathrm{L}}, w))\}$ of the Regret–Bellman
operator at tracking state `x` and causal action `aC`. -/
noncomputable def bellmanStageCost (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (J : TrackingState S W k → ℝ) (x : TrackingState S W k) (aC : A) : ℝ :=
  sSup (Set.range fun p : W × A ↦
    sys.alignedRegret γ x aC p.2 p.1 + γ * J (sys.trackingStep x aC p.2 p.1))
lemma bellmanStageCost_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (J : TrackingState S W k → ℝ) (x : TrackingState S W k) (aC : A) :
    sys.bellmanStageCost γ J x aC = sSup (Set.range fun p : W × A ↦
      sys.alignedRegret γ x aC p.2 p.1 + γ * J (sys.trackingStep x aC p.2 p.1)) := by rfl

/-- On `Fintype` disturbance and action alphabets, `bellmanStageCost` agrees with `Finset.sup'` over
`Finset.univ`. -/
theorem bellmanStageCost_eq_sup' [Fintype A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (J : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) :
    sys.bellmanStageCost γ J x aC =
      (Finset.univ : Finset (W × A)).sup' Finset.univ_nonempty fun p ↦
        sys.alignedRegret γ x aC p.2 p.1 + γ * J (sys.trackingStep x aC p.2 p.1) := by
  rw [Finset.sup'_univ_eq_ciSup, iSup, bellmanStageCost_def]

/-- Every disturbance-action pair `(w, aL)` is bounded above by `bellmanStageCost`. -/
theorem le_bellmanStageCost [Finite A] [Finite W] (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (J : TrackingState S W k → ℝ) (x : TrackingState S W k) (aC aL : A) (w : W) :
    sys.alignedRegret γ x aC aL w + γ * J (sys.trackingStep x aC aL w) ≤
      sys.bellmanStageCost γ J x aC :=
  le_csSup (Set.finite_range _).bddAbove ⟨(w, aL), rfl⟩

/-- Upper-bound characterization of `bellmanStageCost` on finite nonempty alphabets. -/
theorem bellmanStageCost_le_iff [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (J : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) {c : ℝ} :
    sys.bellmanStageCost γ J x aC ≤ c ↔
      ∀ (w : W) (aL : A),
        sys.alignedRegret γ x aC aL w + γ * J (sys.trackingStep x aC aL w) ≤ c := by
  rw [bellmanStageCost_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  constructor
  · intro h w aL; exact h _ ⟨(w, aL), rfl⟩
  · rintro h _ ⟨⟨w, aL⟩, rfl⟩; exact h w aL
private lemma exists_pair_eq_bellmanStageCost [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (J : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) :
    ∃ p : W × A, sys.alignedRegret γ x aC p.2 p.1 + γ * J (sys.trackingStep x aC p.2 p.1) =
      sys.bellmanStageCost γ J x aC :=
  (Set.range_nonempty _).csSup_mem (Set.finite_range _)

/-- Attainment of the maximum in `bellmanStageCost` on finite nonempty alphabets. -/
theorem exists_eq_bellmanStageCost [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (J : TrackingState S W k → ℝ)
    (x : TrackingState S W k) (aC : A) :
    ∃ (w : W) (aL : A),
      sys.alignedRegret γ x aC aL w + γ * J (sys.trackingStep x aC aL w) =
        sys.bellmanStageCost γ J x aC := by
  obtain ⟨⟨w, aL⟩, h⟩ := sys.exists_pair_eq_bellmanStageCost γ J x aC
  exact ⟨w, aL, h⟩

/-- The min-max Regret–Bellman operator $\mathcal{T}$ on $\mathcal{X} \to \mathbb{R}$, mapping a
continuation value function `J` to $(\mathcal{T} J)(x) = \min_{a^{\mathrm{C}} \in \mathcal{A}}
\max_{w \in \mathcal{W},\, a^{\mathrm{L}} \in \mathcal{A}} \{\rho(x, a^{\mathrm{C}},
a^{\mathrm{L}}, w) + \gamma J(x^+)\}$. -/
noncomputable def regretBellmanOp (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ)
    (J : TrackingState S W k → ℝ) (x : TrackingState S W k) : ℝ :=
  sInf (Set.range fun aC : A ↦ sys.bellmanStageCost γ J x aC)
lemma regretBellmanOp_def (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ)
    (J : TrackingState S W k → ℝ) : sys.regretBellmanOp k γ J =
      fun x ↦ sInf (Set.range fun aC : A ↦ sys.bellmanStageCost γ J x aC) := by rfl
@[simp, grind =] lemma regretBellmanOp_apply (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ)
    (J : TrackingState S W k → ℝ) (x : TrackingState S W k) :
    sys.regretBellmanOp k γ J x = sInf (Set.range fun aC : A ↦ sys.bellmanStageCost γ J x aC) := by
  rfl

/-- On a `Fintype` action alphabet, `regretBellmanOp` agrees pointwise with `Finset.inf'` over
`Finset.univ`. -/
theorem regretBellmanOp_apply_eq_inf' [Fintype A] [Nonempty A] (sys : DistDrivenSystem S A W)
    (k : ℕ) (γ : ℝ) (J : TrackingState S W k → ℝ) (x : TrackingState S W k) :
    sys.regretBellmanOp k γ J x =
      (Finset.univ : Finset A).inf' Finset.univ_nonempty
        fun aC ↦ sys.bellmanStageCost γ J x aC := by
  rw [Finset.inf'_univ_eq_ciInf, iInf, regretBellmanOp_apply]

/-- `regretBellmanOp` never exceeds `bellmanStageCost` at any candidate causal action `aC`. -/
theorem regretBellmanOp_le [Finite A] (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ)
    (J : TrackingState S W k → ℝ) (x : TrackingState S W k) (aC : A) :
    sys.regretBellmanOp k γ J x ≤ sys.bellmanStageCost γ J x aC :=
  csInf_le (Set.finite_range _).bddBelow ⟨aC, rfl⟩

/-- Lower-bound characterization of `regretBellmanOp` on a finite nonempty action space. -/
theorem le_regretBellmanOp_iff [Finite A] [Nonempty A] (sys : DistDrivenSystem S A W) (k : ℕ)
    (γ : ℝ) (J : TrackingState S W k → ℝ) (x : TrackingState S W k) {c : ℝ} :
    c ≤ sys.regretBellmanOp k γ J x ↔ ∀ aC : A, c ≤ sys.bellmanStageCost γ J x aC := by
  rw [regretBellmanOp_apply, le_csInf_iff (Set.finite_range _).bddBelow (Set.range_nonempty _)]
  constructor
  · intro h aC; exact h _ ⟨aC, rfl⟩
  · rintro h _ ⟨aC, rfl⟩; exact h aC

/-- Attainment of the minimum in `regretBellmanOp` on a finite nonempty action space. -/
theorem exists_eq_regretBellmanOp [Finite A] [Nonempty A] (sys : DistDrivenSystem S A W) (k : ℕ)
    (γ : ℝ) (J : TrackingState S W k → ℝ) (x : TrackingState S W k) :
    ∃ aC : A, sys.bellmanStageCost γ J x aC = sys.regretBellmanOp k γ J x :=
  (Set.range_nonempty fun aC : A ↦ sys.bellmanStageCost γ J x aC).csInf_mem (Set.finite_range _)

/-- Monotonicity of `regretBellmanOp` for non-negative discount factor $\gamma \ge 0$. -/
theorem regretBellmanOp_mono [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {J J' : TrackingState S W k → ℝ} (hJ : J ≤ J') :
    sys.regretBellmanOp k γ J ≤ sys.regretBellmanOp k γ J' := by
  intro x; rw [sys.le_regretBellmanOp_iff]; intro aC
  refine (sys.regretBellmanOp_le k γ J x aC).trans ?_
  rw [sys.bellmanStageCost_le_iff]; intro w aL
  have hstep := mul_le_mul_of_nonneg_left (hJ (sys.trackingStep x aC aL w)) hγ₀
  have hbase := sys.le_bellmanStageCost γ J' x aC aL w
  linarith
private lemma regretBellmanOp_sub_le_of_bound [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    {J J' : TrackingState S W k → ℝ} {δ : ℝ} (hδ : ∀ y, J y - J' y ≤ δ)
    (x : TrackingState S W k) :
    sys.regretBellmanOp k γ J x - sys.regretBellmanOp k γ J' x ≤ γ * δ := by
  have h1 : ∀ aC : A, sys.regretBellmanOp k γ J x - γ * δ ≤ sys.bellmanStageCost γ J' x aC := by
    intro aC
    have hle := sys.regretBellmanOp_le k γ J x aC
    have hsc : sys.bellmanStageCost γ J x aC ≤ sys.bellmanStageCost γ J' x aC + γ * δ := by
      rw [sys.bellmanStageCost_le_iff]; intro w aL
      have hmul := mul_le_mul_of_nonneg_left (hδ (sys.trackingStep x aC aL w)) hγ₀
      have hbase := sys.le_bellmanStageCost γ J' x aC aL w
      linarith
    linarith
  have h2 := (sys.le_regretBellmanOp_iff k γ J' x).mpr h1
  linarith

/-- Pointwise $\gamma$-Lipschitz bound for the Regret–Bellman operator with respect to the supremum
norm on `TrackingState S W k → ℝ`. -/
theorem abs_regretBellmanOp_sub_le [Fintype S] [Finite A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (J J' : TrackingState S W k → ℝ) (x : TrackingState S W k) :
    |sys.regretBellmanOp k γ J x - sys.regretBellmanOp k γ J' x| ≤ γ * ‖J - J'‖ := by
  rw [abs_sub_le_iff]; constructor
  · refine sys.regretBellmanOp_sub_le_of_bound k hγ₀ (fun y ↦ ?_) x
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (J - J') y)
  · refine sys.regretBellmanOp_sub_le_of_bound k hγ₀ (fun y ↦ ?_) x
    have h := norm_le_pi_norm (J - J') y
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_comm] at h
    exact (le_abs_self _).trans h

/-- Supremum-norm $\gamma$-Lipschitz bound
$\|\mathcal{T} J - \mathcal{T} J'\|_\infty \le \gamma \|J - J'\|_\infty$ for $\gamma \ge 0$. -/
theorem norm_regretBellmanOp_sub_le [Fintype S] [Finite A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (J J' : TrackingState S W k → ℝ) :
    ‖sys.regretBellmanOp k γ J - sys.regretBellmanOp k γ J'‖ ≤ γ * ‖J - J'‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hγ₀ (norm_nonneg (J - J')))]
  intro x; simpa [Pi.sub_apply, Real.norm_eq_abs] using sys.abs_regretBellmanOp_sub_le k hγ₀ J J' x

/-- `regretBellmanOp` is Lipschitz continuous with constant `⟨γ, hγ₀⟩` in the supremum norm. -/
theorem lipschitzWith_regretBellmanOp [Fintype S] [Finite A] [Fintype W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) :
    LipschitzWith ⟨γ, hγ₀⟩ (sys.regretBellmanOp k γ) :=
  LipschitzWith.of_dist_le_mul fun J J' ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact sys.norm_regretBellmanOp_sub_le k hγ₀ J J'

/-- For $0 \le \gamma < 1$, the Regret–Bellman operator $\mathcal{T}$ is a $\gamma$-contraction on
`TrackingState S W k → ℝ` equipped with the supremum norm. -/
theorem contractingWith_regretBellmanOp [Fintype S] [Finite A] [Fintype W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ContractingWith ⟨γ, hγ₀⟩ (sys.regretBellmanOp k γ) :=
  ⟨by exact_mod_cast hγ₁, sys.lipschitzWith_regretBellmanOp k hγ₀⟩

/-- Existence and uniqueness of a fixed point of `regretBellmanOp` for $0 \le \gamma < 1$. -/
theorem existsUnique_regretBellmanOp_fixedPt [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃! J : TrackingState S W k → ℝ, sys.regretBellmanOp k γ J = J := by
  cases nonempty_fintype S; cases nonempty_fintype W
  have hc := sys.contractingWith_regretBellmanOp k hγ₀ hγ₁
  exact ⟨hc.fixedPoint (sys.regretBellmanOp k γ), hc.fixedPoint_isFixedPt,
    fun J hJ ↦ hc.fixedPoint_unique hJ⟩

/-- Unique fixed point $J_k^\star : \mathcal{X} \to \mathbb{R}$ of the Regret–Bellman operator
$\mathcal{T}$ for $0 \le \gamma < 1$. -/
noncomputable def regretBellmanFixedPoint [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    TrackingState S W k → ℝ :=
  (sys.existsUnique_regretBellmanOp_fixedPt k γ hγ₀ hγ₁).choose

/-- Fixed-point equation $\mathcal{T} J_k^\star = J_k^\star$ for `regretBellmanFixedPoint`. -/
@[simp] theorem regretBellmanOp_fixedPoint [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    sys.regretBellmanOp k γ (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁) =
      sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ :=
  (sys.existsUnique_regretBellmanOp_fixedPt k γ hγ₀ hγ₁).choose_spec.1

/-- Uniqueness of `regretBellmanFixedPoint`: any fixed point of $\mathcal{T}$ equals $J_k^\star$. -/
theorem eq_regretBellmanFixedPoint_of_fixedPt [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {J : TrackingState S W k → ℝ} (hJ : sys.regretBellmanOp k γ J = J) :
    J = sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ :=
  (sys.existsUnique_regretBellmanOp_fixedPt k γ hγ₀ hγ₁).choose_spec.2 J hJ

/-- Value iteration convergence: from every initial function `J₀`, the iterates
$(\mathcal{T}^n J_0)_{n \ge 0}$ converge to $J_k^\star$. -/
theorem tendsto_iterate_regretBellmanOp [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (J₀ : TrackingState S W k → ℝ) :
    Filter.Tendsto (fun n ↦ (sys.regretBellmanOp k γ)^[n] J₀) Filter.atTop
      (nhds (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁)) := by
  cases nonempty_fintype S; cases nonempty_fintype W
  have hc := sys.contractingWith_regretBellmanOp k hγ₀ hγ₁
  have hfp : hc.fixedPoint (sys.regretBellmanOp k γ) = sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ :=
    sys.eq_regretBellmanFixedPoint_of_fixedPt k hγ₀ hγ₁ hc.fixedPoint_isFixedPt
  simpa only [hfp] using hc.tendsto_iterate_fixedPoint J₀

/-- Explicit a priori geometric convergence bound for value iteration in the supremum norm:
$\|\mathcal{T}^n J_0 - J_k^\star\|_\infty \le \frac{\gamma^n}{1 - \gamma} \|\mathcal{T} J_0 -
J_0\|_\infty$. -/
theorem norm_iterate_regretBellmanOp_sub_fixedPoint_le [Fintype S] [Finite A] [Fintype W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (J₀ : TrackingState S W k → ℝ) (n : ℕ) :
    ‖(sys.regretBellmanOp k γ)^[n] J₀ - sys.regretBellmanFixedPoint k γ hγ₀ hγ₁‖ ≤
      γ ^ n / (1 - γ) * ‖sys.regretBellmanOp k γ J₀ - J₀‖ := by
  have hc := sys.contractingWith_regretBellmanOp k hγ₀ hγ₁
  have hfp : hc.fixedPoint (sys.regretBellmanOp k γ) = sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ :=
    sys.eq_regretBellmanFixedPoint_of_fixedPt k hγ₀ hγ₁ hc.fixedPoint_isFixedPt
  have hdist := hc.apriori_dist_iterate_fixedPoint_le J₀ n
  rw [hfp, dist_eq_norm, dist_eq_norm, norm_sub_rev J₀] at hdist
  change _ ≤ ‖sys.regretBellmanOp k γ J₀ - J₀‖ * γ ^ n / (1 - γ) at hdist
  exact hdist.trans_eq (by ring)

end BellmanOperator
end DistDrivenSystem

/-! ### 2. Prefix dynamic programming ($0 \le t \le k$) -/

namespace DistDrivenSystem
section PrefixDP
variable {S A W : Type*}

/-- Backward $k$-stage prefix value functions
$G_t : \mathcal{S} \times \mathcal{W}^t \to \mathbb{R}$ ($0 \le t \le k$) coupled to terminal
fixed-point value $G_k(s, w_0^{k-1}) = J_k^\star(s, s_0, w_0^{k-1})$. -/
noncomputable def prefixValue [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    (t : Fin (k + 1)) → S → (Fin t.val → W) → ℝ :=
  Fin.reverseInduction
    (motive := fun t : Fin (k + 1) ↦ S → (Fin t.val → W) → ℝ)
    (fun s buf ↦ sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ (s, s₀, buf))
    (fun t Gnext s buf ↦ sInf (Set.range fun aC : A ↦ sSup (Set.range fun w : W ↦
      Gnext (sys.step s aC w) (Fin.snoc buf w) - γ ^ t.val * sys.reward s aC w)))

/-- Terminal condition $G_k(s, w_0^{k-1}) = J_k^\star(s, s_0, w_0^{k-1})$ of the prefix DP. -/
@[simp] theorem prefixValue_last [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ s : S)
    (buf : Fin (Fin.last k).val → W) :
    sys.prefixValue k γ hγ₀ hγ₁ s₀ (Fin.last k) s buf =
      sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ (s, s₀, buf) := by simp [prefixValue]

/-- Backward Bellman recurrence of `prefixValue` for stages $0 \le t < k$. -/
@[simp] theorem prefixValue_castSucc [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.castSucc.val → W) :
    sys.prefixValue k γ hγ₀ hγ₁ s₀ t.castSucc s buf =
      sInf (Set.range fun aC : A ↦ sSup (Set.range fun w : W ↦
        sys.prefixValue k γ hγ₀ hγ₁ s₀ t.succ (sys.step s aC w) (Fin.snoc buf w) -
          γ ^ t.val * sys.reward s aC w)) := by simp [prefixValue]

/-- Worst-case one-step stage objective
$\max_{w \in \mathcal{W}} \{G_{t+1}(f(s, a^{\mathrm{C}}, w), w_0^{t-1} \# w) - \gamma^t r(s,
a^{\mathrm{C}}, w)\}$ of the prefix DP at stage `t : Fin k`. -/
noncomputable def prefixStageCost [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) (aC : A) : ℝ :=
  sSup (Set.range fun w : W ↦
    sys.prefixValue k γ hγ₀ hγ₁ s₀ t.succ (sys.step s aC w) (Fin.snoc buf w) -
      γ ^ t.val * sys.reward s aC w)

lemma prefixStageCost_def [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) (aC : A) :
    sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC = sSup (Set.range fun w : W ↦
      sys.prefixValue k γ hγ₀ hγ₁ s₀ t.succ (sys.step s aC w) (Fin.snoc buf w) -
        γ ^ t.val * sys.reward s aC w) := by rfl

/-- Every disturbance realization `w` is bounded above by `prefixStageCost`. -/
theorem le_prefixStageCost [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) (aC : A) (w : W) :
    sys.prefixValue k γ hγ₀ hγ₁ s₀ t.succ (sys.step s aC w) (Fin.snoc buf w) -
        γ ^ t.val * sys.reward s aC w ≤ sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC :=
  le_csSup (Set.finite_range _).bddAbove ⟨w, rfl⟩

/-- Upper-bound characterization of `prefixStageCost` on finite nonempty disturbance alphabets. -/
theorem prefixStageCost_le_iff [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) (aC : A) {c : ℝ} :
    sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC ≤ c ↔
      ∀ w : W, sys.prefixValue k γ hγ₀ hγ₁ s₀ t.succ (sys.step s aC w) (Fin.snoc buf w) -
        γ ^ t.val * sys.reward s aC w ≤ c := by
  rw [prefixStageCost_def, csSup_le_iff (Set.finite_range _).bddAbove (Set.range_nonempty _)]
  constructor
  · intro h w; exact h _ ⟨w, rfl⟩
  · rintro h _ ⟨w, rfl⟩; exact h w

/-- Attainment of the worst-case disturbance maximum in `prefixStageCost`. -/
theorem exists_eq_prefixStageCost [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) (aC : A) :
    ∃ w : W, sys.prefixValue k γ hγ₀ hγ₁ s₀ t.succ (sys.step s aC w) (Fin.snoc buf w) -
        γ ^ t.val * sys.reward s aC w = sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC :=
  (Set.range_nonempty _).csSup_mem (Set.finite_range _)

/-- `prefixValue` at `t.castSucc` never exceeds `prefixStageCost` at any action `aC`. -/
theorem prefixValue_castSucc_le [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) (aC : A) :
    sys.prefixValue k γ hγ₀ hγ₁ s₀ t.castSucc s buf ≤
      sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC := by
  rw [prefixValue_castSucc]; exact csInf_le (Set.finite_range _).bddBelow ⟨aC, rfl⟩

/-- Lower-bound characterization of `prefixValue` at `t.castSucc`. -/
theorem le_prefixValue_castSucc_iff [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) {c : ℝ} :
    c ≤ sys.prefixValue k γ hγ₀ hγ₁ s₀ t.castSucc s buf ↔
      ∀ aC : A, c ≤ sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC := by
  rw [prefixValue_castSucc, le_csInf_iff (Set.finite_range _).bddBelow (Set.range_nonempty _)]
  constructor
  · intro h aC; exact h _ ⟨aC, rfl⟩
  · rintro h _ ⟨aC, rfl⟩; exact h aC

/-- Attainment of the minimum in `prefixValue` at stage `t.castSucc`. -/
theorem exists_eq_prefixValue_castSucc [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (t : Fin k) (s : S) (buf : Fin t.val → W) :
    ∃ aC : A, sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC =
      sys.prefixValue k γ hγ₀ hγ₁ s₀ t.castSucc s buf := by
  rw [prefixValue_castSucc]
  exact (Set.range_nonempty fun aC : A ↦ sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf aC).csInf_mem
    (Set.finite_range _)

/-- Initial prefix dynamic-programming value $G_0(s_0)$ at stage $t = 0$ with empty disturbance
buffer. -/
noncomputable def prefixValueZero [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) : ℝ :=
  sys.prefixValue k γ hγ₀ hγ₁ s₀ 0 s₀ Fin.elim0
lemma prefixValueZero_def [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    sys.prefixValueZero k γ hγ₀ hγ₁ s₀ = sys.prefixValue k γ hγ₀ hγ₁ s₀ 0 s₀ Fin.elim0 := by rfl

/-- When $k = 0$, the prefix DP has zero stages and `prefixValueZero` equals
$J_0^\star(s_0, s_0, \emptyset)$. -/
@[simp] theorem prefixValueZero_zero_lookahead [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    sys.prefixValueZero 0 γ hγ₀ hγ₁ s₀ =
      sys.regretBellmanFixedPoint 0 γ hγ₀ hγ₁ (s₀, s₀, Fin.elim0) :=
  sys.prefixValue_last 0 γ hγ₀ hγ₁ s₀ s₀ Fin.elim0

end PrefixDP
end DistDrivenSystem

/-! ### 3. Minimizing selectors and finite-memory tracking controller synthesis -/

namespace DistDrivenSystem
section Selectors
variable {S A W : Type*}

/-- Predicate stating that `aStar : TrackingState S W k → A` is a stationary greedy minimizer of
the Regret–Bellman operator at the fixed point $J_k^\star$. -/
def IsBellmanMinimizer [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (aStar : TrackingState S W k → A) : Prop :=
  ∀ x : TrackingState S W k,
    sys.bellmanStageCost γ (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁) x (aStar x) =
      sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x
lemma isBellmanMinimizer_def [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (aStar : TrackingState S W k → A) :
    sys.IsBellmanMinimizer k γ hγ₀ hγ₁ aStar ↔ ∀ x : TrackingState S W k,
      sys.bellmanStageCost γ (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁) x (aStar x) =
        sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x := by rfl

/-- Existence of a stationary Regret–Bellman minimizing selector `aStar`. -/
theorem exists_isBellmanMinimizer [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ∃ aStar : TrackingState S W k → A, sys.IsBellmanMinimizer k γ hγ₀ hγ₁ aStar := by
  have hex : ∀ x : TrackingState S W k, ∃ aC : A,
      sys.bellmanStageCost γ (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁) x aC =
        sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x := fun x ↦ by
    obtain ⟨aC, haC⟩ :=
      sys.exists_eq_regretBellmanOp k γ (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁) x
    exact ⟨aC, haC.trans (congrFun (sys.regretBellmanOp_fixedPoint k γ hγ₀ hγ₁) x)⟩
  exact ⟨fun x ↦ (hex x).choose, fun x ↦ (hex x).choose_spec⟩

/-- Predicate stating that `aPref` attains the minimum in the prefix DP at every stage
$0 \le t < k$, state $s \in \mathcal{S}$, and disturbance prefix $w_0^{t-1} \in \mathcal{W}^t$. -/
def IsPrefixMinimizer [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) : Prop :=
  ∀ (t : Fin k) (s : S) (buf : Fin t.val → W),
    sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf (aPref t s buf) =
      sys.prefixValue k γ hγ₀ hγ₁ s₀ t.castSucc s buf
lemma isPrefixMinimizer_def [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) :
    sys.IsPrefixMinimizer k γ hγ₀ hγ₁ s₀ aPref ↔ ∀ (t : Fin k) (s : S) (buf : Fin t.val → W),
      sys.prefixStageCost k γ hγ₀ hγ₁ s₀ t s buf (aPref t s buf) =
        sys.prefixValue k γ hγ₀ hγ₁ s₀ t.castSucc s buf := by rfl

/-- Existence of a prefix DP minimizing selector `aPref`. -/
theorem exists_isPrefixMinimizer [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    ∃ aPref : (t : Fin k) → S → (Fin t.val → W) → A,
      sys.IsPrefixMinimizer k γ hγ₀ hγ₁ s₀ aPref :=
  ⟨fun t s buf ↦ (sys.exists_eq_prefixValue_castSucc k γ hγ₀ hγ₁ s₀ t s buf).choose,
   fun t s buf ↦ (sys.exists_eq_prefixValue_castSucc k γ hγ₀ hγ₁ s₀ t s buf).choose_spec⟩

/-- Closed-loop causal state $s_m^{\mathrm{C}}$ ($0 \le m \le k$) generated from `s₀` along a
finite prefix `u : Fin m → W` under prefix feedback `aPref`. -/
def dpPrefixState (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) :
    (m : ℕ) → m ≤ k → S → (Fin m → W) → S
  | 0, _, s₀, _ => s₀
  | m + 1, hm, s₀, u =>
    have hlt : m < k := Nat.lt_of_succ_le hm
    let sm := sys.dpPrefixState aPref m (Nat.le_of_lt hlt) s₀ (fun i ↦ u i.castSucc)
    sys.step sm (aPref ⟨m, hlt⟩ sm (fun i ↦ u i.castSucc)) (u (Fin.last m))
private def dpTrackState (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A) :
    (n : ℕ) → S → (Fin (k + n) → W) → (Fin n → A) → TrackingState S W k
  | 0, s₀, u, _ =>
    (sys.dpPrefixState aPref k (le_refl k) s₀ (fun i ↦ u ⟨i.val, by omega⟩), s₀,
     fun i ↦ u ⟨i.val, by omega⟩)
  | n + 1, s₀, u, aLFin =>
    let xn := sys.dpTrackState aPref aStar n s₀
      (fun i ↦ u ⟨i.val, by omega⟩) (fun j ↦ aLFin j.castSucc)
    sys.trackingStep xn (aStar xn) (aLFin (Fin.last n)) (u ⟨k + n, by omega⟩)

/-- Finite-memory delayed-tracking controller induced by a prefix selector `aPref` for stages
$0 \le t < k$ and a stationary Bellman selector `aStar` on $\mathcal{X}$ for stages $t \ge k$. -/
def dpTrackingPolicy (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A)
    (aStar : TrackingState S W k → A) : TrackingPolicy k S A W where
  actPrefix t s₀ u := aPref t (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀ u) u
  actTrack n s₀ u aLFin := aStar (sys.dpTrackState aPref aStar n s₀ u aLFin)
private lemma dpPrefixState_eq_rawStateTraj (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) :
    ∀ (m : ℕ) (hm : m ≤ k), sys.dpPrefixState aPref m hm s₀ (fun i : Fin m ↦ w i.val) =
      sys.rawStateTraj s₀ ((sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL) w m
  | 0, _ => by simp [dpPrefixState, rawStateTraj_zero]
  | m + 1, hm => by
    have hlt : m < k := Nat.lt_of_succ_le hm
    have ih := sys.dpPrefixState_eq_rawStateTraj aPref aStar s₀ w aL m (Nat.le_of_lt hlt)
    simp only [dpPrefixState, Fin.val_castSucc, Fin.val_last, rawStateTraj_succ]
    have hact : (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL m =
        aPref ⟨m, hlt⟩ (sys.dpPrefixState aPref m (Nat.le_of_lt hlt) s₀ (fun i ↦ w i.val))
          (fun i ↦ w i.val) := by rw [TrackingPolicy.actionSeq_lt _ _ _ _ hlt]; rfl
    rw [hact, ← ih]
private lemma dpTrackState_eq_trackingTraj (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) :
    ∀ n : ℕ, sys.dpTrackState aPref aStar n s₀ (fun i ↦ w i.val) (fun j ↦ aL j.val) =
      sys.trackingTraj k s₀ ((sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL) aL w n
  | 0 => by
    simp only [dpTrackState, trackingTraj_zero,
      sys.dpPrefixState_eq_rawStateTraj aPref aStar s₀ w aL k (le_refl k)]
  | n + 1 => by
    have ih := sys.dpTrackState_eq_trackingTraj aPref aStar s₀ w aL n
    simp only [dpTrackState, Fin.val_castSucc, Fin.val_last, trackingTraj_succ]
    have hact : (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL (k + n) =
        aStar (sys.dpTrackState aPref aStar n s₀ (fun i ↦ w i.val) (fun j ↦ aL j.val)) := by
      rw [TrackingPolicy.actionSeq_add]; rfl
    rw [hact, ih]

/-- At every prefix stage `t : Fin k`, `dpTrackingPolicy` applies `aPref` to the realized causal
state $s_t^{\mathrm{C}}$ and prefix disturbance window $w_0^{t-1}$. -/
theorem dpTrackingPolicy_actionSeq_lt (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) (t : Fin k) :
    (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL t.val =
      aPref t (sys.rawStateTraj s₀ ((sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL) w t.val)
        (fun i : Fin t.val ↦ w i.val) := by
  rw [TrackingPolicy.actionSeq_lt _ _ _ _ t.isLt]
  change aPref t (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
    (fun i : Fin t.val ↦ w i.val)) (fun i : Fin t.val ↦ w i.val) = _
  rw [sys.dpPrefixState_eq_rawStateTraj aPref aStar s₀ w aL t.val (Nat.le_of_lt t.isLt)]

/-- Stationary finite-memory feedback law of `dpTrackingPolicy`: at every stage $k + n$, its action
equals `aStar` evaluated at the current augmented tracking state
$x_{k+n} = (s_{k+n}^{\mathrm{C}}, s_n^{\mathrm{L}}, w_n^{k+n-1}) \in \mathcal{X}$. -/
theorem dpTrackingPolicy_actionSeq_add (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) (n : ℕ) :
    (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL (k + n) =
      aStar (sys.trackingTraj k s₀
        ((sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL) aL w n) := by
  rw [TrackingPolicy.actionSeq_add]
  change aStar (sys.dpTrackState aPref aStar n s₀ (fun i ↦ w i.val) (fun j ↦ aL j.val)) = _
  rw [sys.dpTrackState_eq_trackingTraj aPref aStar s₀ w aL n]

end Selectors
end DistDrivenSystem

/-! ### 4. Infinite-horizon continuation game $\mathcal{C}(x)$ and fixed-point identity -/

/-- Causal continuation strategy for stages $t = k + n \ge k$, mapping continuation step `n`,
realized continuation disturbances $w_k^{k+n-1}$, and past benchmark actions
$a_{\mathrm{L},0}^{n-1}$ to a causal action in `A`. -/
@[ext] structure ContinuationPolicy (A W : Type*) where
  /-- Stage decision rule mapping `(n, wCont, aLPrev)` to a causal action. -/
  act : (n : ℕ) → (Fin n → W) → (Fin n → A) → A

/-- Action sequence generated by a `ContinuationPolicy` under continuation disturbances `w` and
benchmark actions `aL`. -/
def ContinuationPolicy.actionSeq {A W : Type*} (μ : ContinuationPolicy A W) (w : ℕ → W)
    (aL : ℕ → A) (n : ℕ) : A := μ.act n (fun i ↦ w i.val) (fun j ↦ aL j.val)
@[simp] lemma ContinuationPolicy.actionSeq_apply {A W : Type*} (μ : ContinuationPolicy A W)
    (w : ℕ → W) (aL : ℕ → A) (n : ℕ) :
    μ.actionSeq w aL n = μ.act n (fun i ↦ w i.val) (fun j ↦ aL j.val) := by rfl

namespace DistDrivenSystem
section Continuation
variable {S A W : Type*}

/-- Augmented state trajectory starting from an arbitrary initial tracking state
$x \in \mathcal{X}$ and evolving via `trackingStep`. -/
def continuationTraj (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k)
    (aC aL : ℕ → A) (w : ℕ → W) : ℕ → TrackingState S W k
  | 0 => x
  | n + 1 => sys.trackingStep (sys.continuationTraj x aC aL w n) (aC n) (aL n) (w n)
@[simp] lemma continuationTraj_zero (sys : DistDrivenSystem S A W) {k : ℕ}
    (x : TrackingState S W k) (aC aL : ℕ → A) (w : ℕ → W) :
    sys.continuationTraj x aC aL w 0 = x := by rfl
@[simp] lemma continuationTraj_succ (sys : DistDrivenSystem S A W) {k : ℕ}
    (x : TrackingState S W k) (aC aL : ℕ → A) (w : ℕ → W) (n : ℕ) :
    sys.continuationTraj x aC aL w (n + 1) =
      sys.trackingStep (sys.continuationTraj x aC aL w n) (aC n) (aL n) (w n) := by rfl

/-- `trackingTraj` is `continuationTraj` initialized at $(s_k^{\mathrm{C}}, s_0, w_0^{k-1})$ with
shifted causal actions and disturbances. -/
theorem trackingTraj_eq_continuationTraj (sys : DistDrivenSystem S A W) (k : ℕ) (s₀ : S)
    (aC aL : ℕ → A) (w : ℕ → W) (n : ℕ) :
    sys.trackingTraj k s₀ aC aL w n =
      sys.continuationTraj (sys.rawStateTraj s₀ aC w k, s₀, fun i ↦ w i.val)
        (fun m ↦ aC (k + m)) aL (fun m ↦ w (k + m)) n := by
  induction n with
  | zero => simp [trackingTraj_zero, continuationTraj_zero]
  | succ n ih => simp [ih]

/-- Discounted infinite-horizon aligned-regret series
$\sum_{n=0}^\infty \gamma^n \rho(x_n, a_n^{\mathrm{C}}, a_n^{\mathrm{L}}, w_n)$ from initial
tracking state `x`. -/
noncomputable def rawContinuationCost (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) (aC aL : ℕ → A) (w : ℕ → W) : ℝ :=
  ∑' n, γ ^ n * sys.alignedRegret γ (sys.continuationTraj x aC aL w n) (aC n) (aL n) (w n)
lemma rawContinuationCost_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) (aC aL : ℕ → A) (w : ℕ → W) : sys.rawContinuationCost γ x aC aL w =
      ∑' n, γ ^ n * sys.alignedRegret γ (sys.continuationTraj x aC aL w n) (aC n) (aL n) (w n) := by
  rfl

/-- Summability of the discounted aligned-regret series along `continuationTraj` when
$|\gamma| < 1$. -/
theorem summable_discounted_continuationRegret [Finite S] [Finite A] [Finite W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (x : TrackingState S W k)
    (aC aL : ℕ → A) (w : ℕ → W) :
    Summable (fun n : ℕ ↦
      γ ^ n * sys.alignedRegret γ (sys.continuationTraj x aC aL w n) (aC n) (aL n) (w n)) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_left
    ((1 + |γ| ^ k) * sys.rewardBound)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (sys.abs_alignedRegret_le γ _ _ _ _)
    (pow_nonneg (abs_nonneg γ) n)

/-- Uniform absolute bound on `rawContinuationCost` when $|\gamma| < 1$. -/
theorem abs_rawContinuationCost_le [Fintype S] [Fintype A] [Fintype W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1) (x : TrackingState S W k)
    (aC aL : ℕ → A) (w : ℕ → W) :
    |sys.rawContinuationCost γ x aC aL w| ≤ ((1 + |γ| ^ k) * sys.rewardBound) / (1 - |γ|) := by
  let C : ℝ := (1 + |γ| ^ k) * sys.rewardBound
  have hbound := (summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_left C
  have hle : ∀ n : ℕ, ‖γ ^ n * sys.alignedRegret γ (sys.continuationTraj x aC aL w n)
      (aC n) (aL n) (w n)‖ ≤ C * |γ| ^ n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (sys.abs_alignedRegret_le γ _ _ _ _)
      (pow_nonneg (abs_nonneg γ) n)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle hbound
  calc
    |sys.rawContinuationCost γ x aC aL w|
        ≤ ∑' n, ‖γ ^ n *
            sys.alignedRegret γ (sys.continuationTraj x aC aL w n) (aC n) (aL n) (w n)‖ := by
          rw [← Real.norm_eq_abs, rawContinuationCost_def]; exact norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, C * |γ| ^ n := hnorm.tsum_le_tsum hle hbound
    _ = C / (1 - |γ|) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg γ) hγ, div_eq_mul_inv]

/-- Worst-case continuation objective of a continuation policy `μ` from state `x` over all
continuation disturbances and benchmark action sequences. -/
noncomputable def worstContinuationCost (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) (μ : ContinuationPolicy A W) : ℝ :=
  sSup (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
    sys.rawContinuationCost γ x (μ.actionSeq p.1 p.2) p.2 p.1)
lemma worstContinuationCost_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) (μ : ContinuationPolicy A W) : sys.worstContinuationCost γ x μ =
      sSup (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
        sys.rawContinuationCost γ x (μ.actionSeq p.1 p.2) p.2 p.1) := by rfl

/-- Equivalence between maximizing over open-loop benchmark actions in `worstContinuationCost` and
maximizing over $k$-lookahead policies $\pi_{\mathrm{L}} \in \Pi_k$. -/
theorem worstContinuationCost_eq_sup_lookahead [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ : |γ| < 1)
    (x : TrackingState S W k) (μ : ContinuationPolicy A W) :
    sys.worstContinuationCost γ x μ =
      sSup ((fun πL : Policy S A W ↦ sSup (Set.range fun wCont : ℕ → W ↦
        let wFull : ℕ → W := fun t ↦ if ht : t < k then x.2.2 ⟨t, ht⟩ else wCont (t - k)
        let aL : ℕ → A := fun n ↦ πL.act n x.2.1 wFull
        sys.rawContinuationCost γ x (μ.actionSeq wCont aL) aL wCont)) '' lookaheadPolicies k) := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  let B : ℝ := ((1 + |γ| ^ k) * sys.rewardBound) / (1 - |γ|)
  have hbdd1 : BddAbove (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
      sys.rawContinuationCost γ x (μ.actionSeq p.1 p.2) p.2 p.1) :=
    ⟨B, by
      rintro _ ⟨⟨w, aL⟩, rfl⟩
      exact (le_abs_self _).trans (sys.abs_rawContinuationCost_le hγ x _ aL w)⟩
  have hbddW : ∀ πL : Policy S A W, BddAbove (Set.range fun wCont : ℕ → W ↦
      let wFull : ℕ → W := fun t ↦ if ht : t < k then x.2.2 ⟨t, ht⟩ else wCont (t - k)
      let aL : ℕ → A := fun n ↦ πL.act n x.2.1 wFull
      sys.rawContinuationCost γ x (μ.actionSeq wCont aL) aL wCont) := fun πL ↦
    ⟨B, by
      rintro _ ⟨wCont, rfl⟩
      exact (le_abs_self _).trans (sys.abs_rawContinuationCost_le hγ x _ _ wCont)⟩
  have hbddL : BddAbove ((fun πL : Policy S A W ↦ sSup (Set.range fun wCont : ℕ → W ↦
      let wFull : ℕ → W := fun t ↦ if ht : t < k then x.2.2 ⟨t, ht⟩ else wCont (t - k)
      let aL : ℕ → A := fun n ↦ πL.act n x.2.1 wFull
      sys.rawContinuationCost γ x (μ.actionSeq wCont aL) aL wCont)) '' lookaheadPolicies k) := by
    refine ⟨B, ?_⟩; rintro _ ⟨πL, _, rfl⟩; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨wCont, rfl⟩
    exact (le_abs_self _).trans (sys.abs_rawContinuationCost_le hγ x _ _ wCont)
  rw [worstContinuationCost_def]; apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨wCont, aL⟩, rfl⟩
    have hconst : (fun n ↦ (Policy.const (S := S) (W := W) aL).act n x.2.1
        (fun t ↦ if ht : t < k then x.2.2 ⟨t, ht⟩ else wCont (t - k))) = aL := by
      funext n; simp
    have hmem := le_csSup (hbddW (Policy.const aL)) ⟨wCont, rfl⟩
    dsimp only at hmem ⊢
    rw [hconst] at hmem
    exact hmem.trans (le_csSup hbddL ⟨Policy.const aL, const_mem_lookaheadPolicies k aL, rfl⟩)
  · refine csSup_le ((lookaheadPolicies_nonempty k).image _) ?_; rintro _ ⟨πL, _, rfl⟩
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨wCont, rfl⟩
    exact le_csSup hbdd1 ⟨(wCont, fun n ↦ πL.act n x.2.1
      (fun t ↦ if ht : t < k then x.2.2 ⟨t, ht⟩ else wCont (t - k))), rfl⟩

/-- Infinite-horizon continuation value $\mathcal{C}(x)$ starting from an arbitrary tracking state
$x \in \mathcal{X}$. -/
noncomputable def continuationValue (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) : ℝ :=
  sInf (Set.range fun μ : ContinuationPolicy A W ↦ sys.worstContinuationCost γ x μ)
lemma continuationValue_def (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (x : TrackingState S W k) : sys.continuationValue γ x =
      sInf (Set.range fun μ : ContinuationPolicy A W ↦ sys.worstContinuationCost γ x μ) := by rfl
private lemma tendsto_pow_mul_value_zero [Finite S] [Finite W] {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (J : TrackingState S W k → ℝ) (traj : ℕ → TrackingState S W k) :
    Filter.Tendsto (fun N : ℕ ↦ γ ^ N * J (traj N)) Filter.atTop (nhds 0) := by
  cases nonempty_fintype S; cases nonempty_fintype W
  refine squeeze_zero_norm (fun N ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul_const ‖J‖)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ₀]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.norm_eq_abs] using norm_le_pi_norm J (traj N)) (pow_nonneg hγ₀ N)

/-- Telescoping upper bound: along any continuation trajectory driven by a Bellman-minimizing
selector `aStar`, `rawContinuationCost` never exceeds $J_k^\star(x)$. -/
theorem rawContinuationCost_le_of_isBellmanMinimizer [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {aStar : TrackingState S W k → A} (haStar : sys.IsBellmanMinimizer k γ hγ₀ hγ₁ aStar)
    (x : TrackingState S W k) {aC : ℕ → A} (aL : ℕ → A) (w : ℕ → W)
    (haC : ∀ n, aC n = aStar (sys.continuationTraj x aC aL w n)) :
    sys.rawContinuationCost γ x aC aL w ≤ sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x := by
  let JStar := sys.regretBellmanFixedPoint k γ hγ₀ hγ₁
  let traj := sys.continuationTraj x aC aL w
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  have hstep : ∀ n : ℕ, γ ^ n * sys.alignedRegret γ (traj n) (aC n) (aL n) (w n) ≤
      γ ^ n * JStar (traj n) - γ ^ (n + 1) * JStar (traj (n + 1)) := fun n ↦ by
    have hle := sys.le_bellmanStageCost γ JStar (traj n) (aStar (traj n)) (aL n) (w n)
    rw [haStar (traj n), ← haC n] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hγ₀ n)
    change γ ^ n * sys.alignedRegret γ (traj n) (aC n) (aL n) (w n) ≤
      γ ^ n * JStar (traj n) - γ ^ (n + 1) * JStar (sys.trackingStep (traj n) (aC n) (aL n) (w n))
    rw [pow_succ]; linarith
  have hsum : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, γ ^ n * sys.alignedRegret γ (traj n) (aC n) (aL n) (w n)) ≤
        JStar x - γ ^ N * JStar (traj N) := fun N ↦
    (Finset.sum_le_sum fun n _ ↦ hstep n).trans_eq
      ((Finset.sum_range_sub' (fun n ↦ γ ^ n * JStar (traj n)) N).trans (by simp [traj]))
  have hL := (sys.summable_discounted_continuationRegret hγabs x aC aL w).hasSum.tendsto_sum_nat
  have hR : Filter.Tendsto (fun N : ℕ ↦ JStar x - γ ^ N * JStar (traj N)) Filter.atTop
      (nhds (JStar x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_mul_value_zero hγ₀ hγ₁ JStar traj)
  exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hsum)
private def stationaryContState (sys : DistDrivenSystem S A W) {k : ℕ}
    (x : TrackingState S W k) (aStar : TrackingState S W k → A) :
    (n : ℕ) → (Fin n → W) → (Fin n → A) → TrackingState S W k
  | 0, _, _ => x
  | n + 1, u, aLFin =>
    let xn := sys.stationaryContState x aStar n (fun i ↦ u i.castSucc) (fun j ↦ aLFin j.castSucc)
    sys.trackingStep xn (aStar xn) (aLFin (Fin.last n)) (u (Fin.last n))

/-- Stationary `ContinuationPolicy` applying `aStar` to the recursively tracked state from `x`. -/
def stationaryContinuationPolicy (sys : DistDrivenSystem S A W) {k : ℕ}
    (x : TrackingState S W k) (aStar : TrackingState S W k → A) : ContinuationPolicy A W where
  act n u aLFin := aStar (sys.stationaryContState x aStar n u aLFin)
private lemma stationaryContState_eq_continuationTraj (sys : DistDrivenSystem S A W) {k : ℕ}
    (x : TrackingState S W k) (aStar : TrackingState S W k → A) (w : ℕ → W) (aL : ℕ → A) :
    ∀ n : ℕ, sys.stationaryContState x aStar n (fun i ↦ w i.val) (fun j ↦ aL j.val) =
      sys.continuationTraj x ((sys.stationaryContinuationPolicy x aStar).actionSeq w aL) aL w n
  | 0 => rfl
  | n + 1 => by
    have ih := sys.stationaryContState_eq_continuationTraj x aStar w aL n
    simp only [stationaryContState, Fin.val_castSucc, Fin.val_last, continuationTraj_succ,
      stationaryContinuationPolicy, ContinuationPolicy.actionSeq_apply, ih]
private def replayContHist (sys : DistDrivenSystem S A W) {k : ℕ} (x : TrackingState S W k)
    (μ : ContinuationPolicy A W) : (n : ℕ) → (Fin n → W × A) → TrackingState S W k
  | 0, _ => x
  | n + 1, hist =>
    let prev : Fin n → W × A := fun i ↦ hist i.castSucc
    let xn := sys.replayContHist x μ n prev
    sys.trackingStep xn (μ.act n (fun i ↦ (prev i).1) (fun j ↦ (prev j).2))
      (hist (Fin.last n)).2 (hist (Fin.last n)).1
private noncomputable def advContHist [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : TrackingState S W k) (μ : ContinuationPolicy A W) : (n : ℕ) → Fin n → W × A
  | 0 => Fin.elim0
  | n + 1 =>
    let hist := sys.advContHist γ hγ₀ hγ₁ x μ n
    let xn := sys.replayContHist x μ n hist
    let aCn := μ.act n (fun i ↦ (hist i).1) (fun j ↦ (hist j).2)
    Fin.snoc hist (sys.exists_pair_eq_bellmanStageCost γ
      (sys.regretBellmanFixedPoint k γ hγ₀ hγ₁) xn aCn).choose
private lemma advContHist_prefix [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : TrackingState S W k) (μ : ContinuationPolicy A W) {n m : ℕ} (hnm : n ≤ m) (i : Fin n) :
    sys.advContHist γ hγ₀ hγ₁ x μ m ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnm⟩ =
      sys.advContHist γ hγ₀ hγ₁ x μ n i := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hcast : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hnm)⟩ : Fin (m + 1)) =
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt hnm⟩ : Fin m).castSucc := rfl
    rw [hcast, advContHist, Fin.snoc_castSucc, ih]

/-- Adversarial realization lemma: for every continuation policy `μ` and initial tracking state `x`,
there exist continuation disturbances `w` and benchmark actions `aL` achieving at least
$J_k^\star(x)$. -/
theorem exists_fixedPoint_le_rawContinuationCost [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : TrackingState S W k) (μ : ContinuationPolicy A W) :
    ∃ (w : ℕ → W) (aL : ℕ → A),
      sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x ≤
        sys.rawContinuationCost γ x (μ.actionSeq w aL) aL w := by
  let JStar := sys.regretBellmanFixedPoint k γ hγ₀ hγ₁
  let w : ℕ → W := fun n ↦ (sys.advContHist γ hγ₀ hγ₁ x μ (n + 1) (Fin.last n)).1
  let aL : ℕ → A := fun n ↦ (sys.advContHist γ hγ₀ hγ₁ x μ (n + 1) (Fin.last n)).2
  have hhist : ∀ (n : ℕ) (i : Fin n),
      sys.advContHist γ hγ₀ hγ₁ x μ n i = (w i.val, aL i.val) := fun n i ↦
    sys.advContHist_prefix γ hγ₀ hγ₁ x μ (Nat.succ_le_of_lt i.isLt) (Fin.last i.val)
  have htraj : ∀ n : ℕ, sys.replayContHist x μ n (sys.advContHist γ hγ₀ hγ₁ x μ n) =
      sys.continuationTraj x (μ.actionSeq w aL) aL w n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      let hist := sys.advContHist γ hγ₀ hγ₁ x μ n
      let xn := sys.replayContHist x μ n hist
      let aCn := μ.act n (fun i ↦ (hist i).1) (fun j ↦ (hist j).2)
      let pAdv := (sys.exists_pair_eq_bellmanStageCost γ JStar xn aCn).choose
      have hp1 : pAdv.1 = w n := by simp [w, advContHist, pAdv, xn, aCn, hist]
      have hp2 : pAdv.2 = aL n := by simp [aL, advContHist, pAdv, xn, aCn, hist]
      have hw : (fun i : Fin n ↦ (hist i).1) = fun i ↦ w i.val := by
        funext i; exact congrArg Prod.fst (hhist n i)
      have haL : (fun j : Fin n ↦ (hist j).2) = fun j ↦ aL j.val := by
        funext j; exact congrArg Prod.snd (hhist n j)
      have haCn : aCn = μ.act n (fun i ↦ w i.val) (fun j ↦ aL j.val) := by
        simp only [aCn, hw, haL]
      have hadv : sys.advContHist γ hγ₀ hγ₁ x μ (n + 1) = Fin.snoc hist pAdv := rfl
      rw [hadv]
      simp only [replayContHist, Fin.snoc_castSucc, Fin.snoc_last, continuationTraj_succ,
        ContinuationPolicy.actionSeq_apply]
      change sys.trackingStep xn aCn pAdv.2 pAdv.1 = _
      rw [hp1, hp2, haCn, show xn = _ from ih]
  let traj := sys.continuationTraj x (μ.actionSeq w aL) aL w
  have hstep : ∀ n : ℕ, γ ^ n * JStar (traj n) - γ ^ (n + 1) * JStar (traj (n + 1)) ≤
      γ ^ n * sys.alignedRegret γ (traj n) (μ.actionSeq w aL n) (aL n) (w n) := fun n ↦ by
    let xn := sys.replayContHist x μ n (sys.advContHist γ hγ₀ hγ₁ x μ n)
    let aCn := μ.act n (fun i ↦ (sys.advContHist γ hγ₀ hγ₁ x μ n i).1)
      (fun j ↦ (sys.advContHist γ hγ₀ hγ₁ x μ n j).2)
    have hxn : xn = traj n := htraj n
    have haCn : aCn = μ.actionSeq w aL n := by
      simp only [aCn, ContinuationPolicy.actionSeq_apply]; congr 1 <;> (funext i; rw [hhist])
    let pAdv := (sys.exists_pair_eq_bellmanStageCost γ JStar xn aCn).choose
    have hpSpec : sys.alignedRegret γ xn aCn pAdv.2 pAdv.1 +
        γ * JStar (sys.trackingStep xn aCn pAdv.2 pAdv.1) =
        sys.bellmanStageCost γ JStar xn aCn :=
      (sys.exists_pair_eq_bellmanStageCost γ JStar xn aCn).choose_spec
    have hp1 : pAdv.1 = w n := by simp [w, advContHist, pAdv, xn, aCn]
    have hp2 : pAdv.2 = aL n := by simp [aL, advContHist, pAdv, xn, aCn]
    rw [hp1, hp2, hxn, haCn] at hpSpec
    have hbel : JStar (traj n) ≤ sys.bellmanStageCost γ JStar (traj n) (μ.actionSeq w aL n) :=
      (congrFun (sys.regretBellmanOp_fixedPoint k γ hγ₀ hγ₁) (traj n)).symm.trans_le
        (sys.regretBellmanOp_le k γ JStar (traj n) (μ.actionSeq w aL n))
    rw [← hpSpec] at hbel
    have hmul := mul_le_mul_of_nonneg_left hbel (pow_nonneg hγ₀ n)
    change γ ^ n * JStar (traj n) -
        γ ^ (n + 1) * JStar (sys.trackingStep (traj n) (μ.actionSeq w aL n) (aL n) (w n)) ≤
      γ ^ n * sys.alignedRegret γ (traj n) (μ.actionSeq w aL n) (aL n) (w n)
    rw [pow_succ]; linarith
  have hsum : ∀ N : ℕ, JStar x - γ ^ N * JStar (traj N) ≤
      ∑ n ∈ Finset.range N,
        γ ^ n * sys.alignedRegret γ (traj n) (μ.actionSeq w aL n) (aL n) (w n) := fun N ↦
    ((by simp [traj] : JStar x - γ ^ N * JStar (traj N) =
        γ ^ 0 * JStar (traj 0) - γ ^ N * JStar (traj N)).trans
      (Finset.sum_range_sub' (fun n ↦ γ ^ n * JStar (traj n)) N).symm).trans_le
      (Finset.sum_le_sum fun n _ ↦ hstep n)
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  have hL : Filter.Tendsto (fun N : ℕ ↦ JStar x - γ ^ N * JStar (traj N)) Filter.atTop
      (nhds (JStar x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_mul_value_zero hγ₀ hγ₁ JStar traj)
  have hR := (sys.summable_discounted_continuationRegret hγabs x (μ.actionSeq w aL)
    aL w).hasSum.tendsto_sum_nat
  exact ⟨w, aL, le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hsum)⟩

/-- Exact characterization of the infinite-horizon continuation value:
$\mathcal{C}(x) = J_k^\star(x)$ for every tracking state $x \in \mathcal{X}$. -/
theorem continuationValue_eq_regretBellmanFixedPoint [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (x : TrackingState S W k) :
    sys.continuationValue γ x = sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x := by
  cases nonempty_fintype S; cases nonempty_fintype A; cases nonempty_fintype W
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  have hbddSup : ∀ μ : ContinuationPolicy A W, BddAbove (Set.range fun p : (ℕ → W) × (ℕ → A) ↦
      sys.rawContinuationCost γ x (μ.actionSeq p.1 p.2) p.2 p.1) := fun μ ↦
    ⟨((1 + |γ| ^ k) * sys.rewardBound) / (1 - |γ|), by
      rintro _ ⟨⟨w, aL⟩, rfl⟩
      exact (le_abs_self _).trans (sys.abs_rawContinuationCost_le hγabs x _ aL w)⟩
  have hlow : ∀ μ : ContinuationPolicy A W,
      sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x ≤ sys.worstContinuationCost γ x μ := fun μ ↦ by
    obtain ⟨w, aL, hw⟩ := sys.exists_fixedPoint_le_rawContinuationCost hγ₀ hγ₁ x μ
    exact hw.trans (le_csSup (hbddSup μ) ⟨(w, aL), rfl⟩)
  have hbddInf : BddBelow (Set.range fun μ : ContinuationPolicy A W ↦
      sys.worstContinuationCost γ x μ) :=
    ⟨sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ x, by rintro _ ⟨μ, rfl⟩; exact hlow μ⟩
  have hne : Nonempty (ContinuationPolicy A W) := ⟨⟨fun _ _ _ ↦ Classical.arbitrary A⟩⟩
  apply le_antisymm
  · obtain ⟨aStar, haStar⟩ := sys.exists_isBellmanMinimizer k γ hγ₀ hγ₁
    refine (csInf_le hbddInf ⟨sys.stationaryContinuationPolicy x aStar, rfl⟩).trans ?_
    dsimp only; rw [worstContinuationCost_def]; refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨w, aL⟩, rfl⟩
    refine sys.rawContinuationCost_le_of_isBellmanMinimizer hγ₀ hγ₁ haStar x aL w fun n ↦ ?_
    change aStar (sys.stationaryContState x aStar n (fun i ↦ w i.val) (fun j ↦ aL j.val)) = _
    rw [sys.stationaryContState_eq_continuationTraj x aStar w aL n]
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨μ, rfl⟩; exact hlow μ

/-- The continuation value function $\mathcal{C}$ is a fixed point of the Regret–Bellman operator
$\mathcal{T}$. -/
theorem regretBellmanOp_continuationValue [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    sys.regretBellmanOp k γ (sys.continuationValue γ) = sys.continuationValue γ := by
  have heq : sys.continuationValue (k := k) γ = sys.regretBellmanFixedPoint k γ hγ₀ hγ₁ := by
    funext x; exact sys.continuationValue_eq_regretBellmanFixedPoint hγ₀ hγ₁ x
  rw [heq, sys.regretBellmanOp_fixedPoint]

end Continuation
end DistDrivenSystem

/-! ### 5. Main infinite-horizon regret optimality theorems and causal reductions -/

namespace DistDrivenSystem
section MainTheorems
variable {S A W : Type*}

private lemma snoc_window_eq {W : Type*} (w : ℕ → W) (m : ℕ) :
    Fin.snoc (fun i : Fin m ↦ w i.val) (w m) = fun i : Fin (m + 1) ↦ w i.val := by
  funext i; refine Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma prefix_minimizer_telescope [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    {aPref : (t : Fin k) → S → (Fin t.val → W) → A}
    (haPref : sys.IsPrefixMinimizer k γ hγ₀ hγ₁ s₀ aPref) {aC : ℕ → A} (w : ℕ → W)
    (haC : ∀ t : Fin k, aC t.val =
      aPref t (sys.rawStateTraj s₀ aC w t.val) (fun i : Fin t.val ↦ w i.val))
    (t : Fin (k + 1)) :
    sys.prefixValue k γ hγ₀ hγ₁ s₀ t
        (sys.rawStateTraj s₀ aC w t.val) (fun i : Fin t.val ↦ w i.val) -
      (∑ j ∈ Finset.range t.val, γ ^ j * sys.rawStageReward s₀ aC w j) ≤
    sys.prefixValueZero k γ hγ₀ hγ₁ s₀ := by
  induction t using Fin.induction with
  | zero =>
    have hbuf : (fun i : Fin 0 ↦ w i.val) = Fin.elim0 := Subsingleton.elim _ _
    change sys.prefixValue k γ hγ₀ hγ₁ s₀ 0 (sys.rawStateTraj s₀ aC w 0)
        (fun i : Fin 0 ↦ w i.val) -
      (∑ j ∈ Finset.range 0, γ ^ j * sys.rawStageReward s₀ aC w j) ≤ _
    rw [rawStateTraj_zero, hbuf, Finset.range_zero, Finset.sum_empty, sub_zero, prefixValueZero_def]
  | succ t ih =>
    let st := sys.rawStateTraj s₀ aC w t.val
    let buft : Fin t.val → W := fun i ↦ w i.val
    have hstep := sys.le_prefixStageCost k γ hγ₀ hγ₁ s₀ t st buft (aPref t st buft) (w t.val)
    rw [haPref t st buft, ← haC t, snoc_window_eq w t.val] at hstep
    simp only [Fin.val_succ, rawStateTraj_succ, Finset.sum_range_succ]
    rw [rawStageReward_def]
    simp only [Fin.val_castSucc] at ih
    linarith

/-- Upper bound of the infinite-horizon DP theorem: for every minimizing prefix selector `aPref`
and every minimizing Regret–Bellman selector `aStar`, the finite-memory policy `dpTrackingPolicy`
achieves worst-case $k$-lookahead regret at most $G_0(s_0)$. -/
theorem trackingWorstLookaheadRegret_dpTrackingPolicy_le [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s₀ : S) {aPref : (t : Fin k) → S → (Fin t.val → W) → A}
    {aStar : TrackingState S W k → A} (haPref : sys.IsPrefixMinimizer k γ hγ₀ hγ₁ s₀ aPref)
    (haStar : sys.IsBellmanMinimizer k γ hγ₀ hγ₁ aStar) :
    sys.trackingWorstLookaheadRegret γ s₀ (sys.dpTrackingPolicy aPref aStar) ≤
      sys.prefixValueZero k γ hγ₀ hγ₁ s₀ := by
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  rw [sys.trackingWorstLookaheadRegret_eq_hindsight hγabs s₀]
  refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨⟨w, aL⟩, rfl⟩
  let aC := (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL
  change sys.rawDiscountedReturn γ s₀ aL w - sys.rawDiscountedReturn γ s₀ aC w ≤ _
  rw [sys.rawDiscountedReturn_sub_eq_prefix_add_aligned k hγabs s₀ aC aL w]
  have hpref := sys.prefix_minimizer_telescope hγ₀ hγ₁ s₀ haPref w
    (fun t ↦ sys.dpTrackingPolicy_actionSeq_lt aPref aStar s₀ w aL t) (Fin.last k)
  rw [sys.prefixValue_last] at hpref
  simp only [Fin.val_last] at hpref
  let x₀ : TrackingState S W k := (sys.rawStateTraj s₀ aC w k, s₀, fun i ↦ w i.val)
  have hcont_eq : (∑' n, γ ^ n * sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL w n)
      (aC (k + n)) (aL n) (w (k + n))) =
      sys.rawContinuationCost γ x₀ (fun n ↦ aC (k + n)) aL (fun n ↦ w (k + n)) := by
    rw [rawContinuationCost_def]; congr 1; funext n; rw [sys.trackingTraj_eq_continuationTraj]
  have hcont := sys.rawContinuationCost_le_of_isBellmanMinimizer hγ₀ hγ₁ haStar x₀
    (aC := fun n ↦ aC (k + n)) aL (fun n ↦ w (k + n)) fun n ↦ by
      rw [← sys.trackingTraj_eq_continuationTraj]
      exact sys.dpTrackingPolicy_actionSeq_add aPref aStar s₀ w aL n
  rw [hcont_eq]; linarith
private def replayPrefixRule {S A W : Type*} (sys : DistDrivenSystem S A W) {k : ℕ}
    (actPref : (t : Fin k) → S → (Fin t.val → W) → A) (s₀ : S) :
    (m : ℕ) → m ≤ k → (Fin m → W) → S
  | 0, _, _ => s₀
  | m + 1, hm, u =>
    have hlt : m < k := Nat.lt_of_succ_le hm
    let sm := replayPrefixRule sys actPref s₀ m (Nat.le_of_lt hlt) (fun i ↦ u i.castSucc)
    sys.step sm (actPref ⟨m, hlt⟩ s₀ (fun i ↦ u i.castSucc)) (u (Fin.last m))
private noncomputable def advPrefixHist [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (actPref : (t : Fin k) → S → (Fin t.val → W) → A) : (m : ℕ) → m ≤ k → Fin m → W
  | 0, _ => Fin.elim0
  | m + 1, hm =>
    have hlt : m < k := Nat.lt_of_succ_le hm
    let prev := sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref m (Nat.le_of_lt hlt)
    let sm := replayPrefixRule sys actPref s₀ m (Nat.le_of_lt hlt) prev
    Fin.snoc prev (sys.exists_eq_prefixStageCost k γ hγ₀ hγ₁ s₀ ⟨m, hlt⟩ sm prev
      (actPref ⟨m, hlt⟩ s₀ prev)).choose
private lemma advPrefixHist_prefix [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (actPref : (t : Fin k) → S → (Fin t.val → W) → A) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ k)
    (i : Fin n) :
    sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref m hm ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnm⟩ =
      sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref n (Nat.le_trans hnm hm) i := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hcast : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_succ_of_le hnm)⟩ : Fin (m + 1)) =
        (⟨i.val, Nat.lt_of_lt_of_le i.isLt hnm⟩ : Fin m).castSucc := rfl
    rw [hcast, advPrefixHist, Fin.snoc_castSucc]; exact ih (Nat.le_of_lt (Nat.lt_of_succ_le hm))
private lemma advPrefixHist_telescope [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S)
    (actPref : (t : Fin k) → S → (Fin t.val → W) → A) {aC : ℕ → A} {wFull : ℕ → W}
    (hwFull : ∀ i : Fin k, wFull i.val = sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref k (le_refl k) i)
    (haC : ∀ t : Fin k, aC t.val = actPref t s₀ (fun i : Fin t.val ↦ wFull i.val)) :
    sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤
      sys.regretBellmanFixedPoint k γ hγ₀ hγ₁
          (sys.rawStateTraj s₀ aC wFull k, s₀, fun i : Fin k ↦ wFull i.val) -
        (∑ j ∈ Finset.range k, γ ^ j * sys.rawStageReward s₀ aC wFull j) := by
  have hwPref_eq : ∀ (m : ℕ) (hm : m ≤ k),
      sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref m hm = fun i : Fin m ↦ wFull i.val := fun m hm ↦ by
    funext i
    rw [hwFull ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩]
    exact (sys.advPrefixHist_prefix γ hγ₀ hγ₁ s₀ actPref hm (le_refl k) i).symm
  have hstate_eq : ∀ (m : ℕ) (hm : m ≤ k),
      replayPrefixRule sys actPref s₀ m hm (sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref m hm) =
        sys.rawStateTraj s₀ aC wFull m := fun m hm ↦ by
    induction m with
    | zero => simp [replayPrefixRule, rawStateTraj_zero]
    | succ m ih =>
      have hlt : m < k := Nat.lt_of_succ_le hm
      let prev := sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref m (Nat.le_of_lt hlt)
      let sm := replayPrefixRule sys actPref s₀ m (Nat.le_of_lt hlt) prev
      let wm := (sys.exists_eq_prefixStageCost k γ hγ₀ hγ₁ s₀ ⟨m, hlt⟩ sm prev
        (actPref ⟨m, hlt⟩ s₀ prev)).choose
      have hwm : wm = wFull m := by
        have h := congrFun (hwPref_eq (m + 1) hm) (Fin.last m)
        simpa [advPrefixHist, prev, sm, wm] using h
      have hadv : sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref (m + 1) hm = Fin.snoc prev wm := rfl
      rw [hadv]
      simp only [replayPrefixRule, Fin.snoc_castSucc, Fin.snoc_last, rawStateTraj_succ]
      change sys.step sm (actPref ⟨m, hlt⟩ s₀ prev) wm = _
      rw [hwm, show sm = _ from ih (Nat.le_of_lt hlt), haC ⟨m, hlt⟩,
        ← hwPref_eq m (Nat.le_of_lt hlt)]
  have hall : ∀ t : Fin (k + 1), sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤
      sys.prefixValue k γ hγ₀ hγ₁ s₀ t (sys.rawStateTraj s₀ aC wFull t.val)
          (fun i : Fin t.val ↦ wFull i.val) -
        (∑ j ∈ Finset.range t.val, γ ^ j * sys.rawStageReward s₀ aC wFull j) := fun t ↦ by
    induction t using Fin.induction with
    | zero =>
      have hbuf : (fun i : Fin 0 ↦ wFull i.val) = Fin.elim0 := Subsingleton.elim _ _
      change _ ≤ sys.prefixValue k γ hγ₀ hγ₁ s₀ 0 (sys.rawStateTraj s₀ aC wFull 0)
          (fun i : Fin 0 ↦ wFull i.val) -
        (∑ j ∈ Finset.range 0, γ ^ j * sys.rawStageReward s₀ aC wFull j)
      rw [rawStateTraj_zero, hbuf, Finset.range_zero, Finset.sum_empty, sub_zero,
        prefixValueZero_def]
    | succ t ih =>
      let prev := sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPref t.val (Nat.le_of_lt t.isLt)
      let sm := replayPrefixRule sys actPref s₀ t.val (Nat.le_of_lt t.isLt) prev
      let aCm := actPref t s₀ prev
      have hspec := (sys.exists_eq_prefixStageCost k γ hγ₀ hγ₁ s₀ t sm prev aCm).choose_spec
      have hwm : (sys.exists_eq_prefixStageCost k γ hγ₀ hγ₁ s₀ t sm prev aCm).choose =
          wFull t.val := by
        have h := congrFun (hwPref_eq (t.val + 1) (Nat.succ_le_of_lt t.isLt)) (Fin.last t.val)
        simpa [advPrefixHist, prev, sm, aCm] using h
      have hbel := sys.prefixValue_castSucc_le k γ hγ₀ hγ₁ s₀ t sm prev aCm
      rw [← hspec, hwm] at hbel
      have hprev : prev = fun i : Fin t.val ↦ wFull i.val := hwPref_eq t.val (Nat.le_of_lt t.isLt)
      have hsm : sm = sys.rawStateTraj s₀ aC wFull t.val := hstate_eq t.val (Nat.le_of_lt t.isLt)
      have haCm : aCm = aC t.val := by simp only [aCm, hprev, haC t]
      rw [hsm, hprev, haCm, snoc_window_eq wFull t.val] at hbel
      simp only [Fin.val_succ, rawStateTraj_succ, Finset.sum_range_succ]
      rw [rawStageReward_def]
      simp only [Fin.val_castSucc] at ih
      linarith
  have hk := hall (Fin.last k)
  rw [sys.prefixValue_last] at hk
  simpa only [Fin.val_last] using hk

/-- Adversarial lower bound of the infinite-horizon DP theorem: every delayed-benchmark-tracking
policy `πC : TrackingPolicy k S A W` incurs worst-case $k$-lookahead regret at least $G_0(s_0)$. -/
theorem prefixValueZero_le_trackingWorstLookaheadRegret [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s₀ : S) (πC : TrackingPolicy k S A W) :
    sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤ sys.trackingWorstLookaheadRegret γ s₀ πC := by
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  let wPref : Fin k → W := sys.advPrefixHist γ hγ₀ hγ₁ s₀ πC.actPrefix k (le_refl k)
  let sk : S := replayPrefixRule sys πC.actPrefix s₀ k (le_refl k) wPref
  let μCont : ContinuationPolicy A W := ⟨fun n wCont aLFin ↦ πC.actTrack n s₀
    (fun i ↦ if hi : i.val < k then wPref ⟨i.val, hi⟩ else wCont ⟨i.val - k, by omega⟩) aLFin⟩
  obtain ⟨wCont, aL, hcont⟩ :=
    sys.exists_fixedPoint_le_rawContinuationCost hγ₀ hγ₁ (sk, s₀, wPref) μCont
  let wFull : ℕ → W := fun t ↦ if ht : t < k then wPref ⟨t, ht⟩ else wCont (t - k)
  let aC : ℕ → A := πC.actionSeq s₀ wFull aL
  have hwP : (fun i : Fin k ↦ wFull i.val) = wPref := by funext i; simp [wFull, i.isLt]
  have hpref := sys.advPrefixHist_telescope hγ₀ hγ₁ s₀ πC.actPrefix
    (aC := aC) (wFull := wFull) (fun i ↦ by simp [wFull, i.isLt, wPref])
    (fun t ↦ TrackingPolicy.actionSeq_lt πC s₀ wFull aL t.isLt)
  have hsk : sk = sys.rawStateTraj s₀ aC wFull k := by
    have h : ∀ (m : ℕ) (hm : m ≤ k),
        replayPrefixRule sys πC.actPrefix s₀ m hm
          (fun i : Fin m ↦ wFull i.val) = sys.rawStateTraj s₀ aC wFull m := fun m hm ↦ by
      induction m with
      | zero => simp [replayPrefixRule, rawStateTraj_zero]
      | succ m ih =>
        have hlt : m < k := Nat.lt_of_succ_le hm
        simp only [replayPrefixRule, Fin.val_castSucc, Fin.val_last, rawStateTraj_succ]
        rw [ih (Nat.le_of_lt hlt)]
        simp only [aC, TrackingPolicy.actionSeq_lt _ _ _ _ hlt]
    have hk := h k (le_refl k)
    rwa [hwP] at hk
  have haC_shift : (fun n ↦ aC (k + n)) = μCont.actionSeq wCont aL := by
    funext n
    simp only [aC, TrackingPolicy.actionSeq_add, μCont, ContinuationPolicy.actionSeq_apply]
    congr 1
  have hw_shift : (fun n ↦ wFull (k + n)) = wCont := by
    funext n; simp [wFull, Nat.not_lt.mpr (Nat.le_add_right k n)]
  have hcont' : sys.regretBellmanFixedPoint k γ hγ₀ hγ₁
        (sys.rawStateTraj s₀ aC wFull k, s₀, fun i : Fin k ↦ wFull i.val) ≤
      ∑' n, γ ^ n * sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL wFull n)
        (aC (k + n)) (aL n) (wFull (k + n)) := by
    rw [← hsk, hwP]; refine hcont.trans_eq ?_
    rw [rawContinuationCost_def, hsk, ← hwP, ← haC_shift, ← hw_shift]
    congr 1; funext n; rw [sys.trackingTraj_eq_continuationTraj]
  rw [sys.trackingWorstLookaheadRegret_eq_hindsight hγabs s₀]
  refine (by linarith : sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤
      -(∑ t ∈ Finset.range k, γ ^ t * sys.rawStageReward s₀ aC wFull t) +
        ∑' n, γ ^ n * sys.alignedRegret γ (sys.trackingTraj k s₀ aC aL wFull n)
          (aC (k + n)) (aL n) (wFull (k + n))).trans ?_
  rw [← sys.rawDiscountedReturn_sub_eq_prefix_add_aligned k hγabs s₀ aC aL wFull]
  exact le_csSup (sys.bddAbove_range_trackingHindsight hγabs s₀ πC) ⟨(wFull, aL), rfl⟩

/-- Exact dynamic-programming characterization of optimal infinite-horizon tracking regret:
`optimalTrackingRegret γ k s₀` equals the initial prefix DP value $G_0(s_0)$. -/
theorem optimalTrackingRegret_eq_prefixValueZero [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s₀ : S) : sys.optimalTrackingRegret γ k s₀ = sys.prefixValueZero k γ hγ₀ hγ₁ s₀ := by
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  have hne : Nonempty (TrackingPolicy k S A W) :=
    ⟨⟨fun _ _ _ ↦ Classical.arbitrary A, fun _ _ _ _ ↦ Classical.arbitrary A⟩⟩
  rw [sys.optimalTrackingRegret_def]; apply le_antisymm
  · obtain ⟨aPref, haPref⟩ := sys.exists_isPrefixMinimizer k γ hγ₀ hγ₁ s₀
    obtain ⟨aStar, haStar⟩ := sys.exists_isBellmanMinimizer k γ hγ₀ hγ₁
    exact (csInf_le (sys.bddBelow_range_trackingWorstLookaheadRegret hγabs k s₀)
      ⟨sys.dpTrackingPolicy aPref aStar, rfl⟩).trans
      (sys.trackingWorstLookaheadRegret_dpTrackingPolicy_le hγ₀ hγ₁ s₀ haPref haStar)
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨πC, rfl⟩
    exact sys.prefixValueZero_le_trackingWorstLookaheadRegret hγ₀ hγ₁ s₀ πC

/-- Every pair of minimizing DP selectors `(aPref, aStar)` synthesizes an optimal finite-memory
tracking controller achieving `optimalTrackingRegret γ k s₀`. -/
theorem trackingWorstLookaheadRegret_dpTrackingPolicy_eq [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) {k : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s₀ : S) {aPref : (t : Fin k) → S → (Fin t.val → W) → A}
    {aStar : TrackingState S W k → A} (haPref : sys.IsPrefixMinimizer k γ hγ₀ hγ₁ s₀ aPref)
    (haStar : sys.IsBellmanMinimizer k γ hγ₀ hγ₁ aStar) :
    sys.trackingWorstLookaheadRegret γ s₀ (sys.dpTrackingPolicy aPref aStar) =
      sys.optimalTrackingRegret γ k s₀ := by
  rw [sys.optimalTrackingRegret_eq_prefixValueZero k hγ₀ hγ₁ s₀]
  exact le_antisymm
    (sys.trackingWorstLookaheadRegret_dpTrackingPolicy_le hγ₀ hγ₁ s₀ haPref haStar)
    (sys.prefixValueZero_le_trackingWorstLookaheadRegret hγ₀ hγ₁ s₀
      (sys.dpTrackingPolicy aPref aStar))
private lemma dpTrackingPolicy_prefix_sum_eq (sys : DistDrivenSystem S A W) {k : ℕ} (γ : ℝ)
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A)
    (s₀ : S) (wPref : Fin k → W) {wExt : ℕ → W} (hw : ∀ i : Fin k, wExt i.val = wPref i)
    (aL : ℕ → A) :
    (∑ j ∈ Finset.range k,
        γ ^ j * sys.rawStageReward s₀ ((sys.dpTrackingPolicy aPref aStar).actionSeq s₀ wExt aL)
          wExt j) =
      ∑ t : Fin k, γ ^ t.val * sys.reward
        (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
          (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))
        (aPref t (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
          (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))
          (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)) (wPref t) := by
  rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hbuf : (fun i : Fin t.val ↦ wExt i.val) =
      fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ := by
    funext i; exact hw ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩
  have hst : sys.rawStateTraj s₀ ((sys.dpTrackingPolicy aPref aStar).actionSeq s₀ wExt aL)
      wExt t.val = sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
        (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
    rw [← sys.dpPrefixState_eq_rawStateTraj aPref aStar s₀ wExt aL t.val (Nat.le_of_lt t.isLt),
      hbuf]
  rw [rawStageReward_def, sys.dpTrackingPolicy_actionSeq_lt aPref aStar s₀ wExt aL t, hst, hbuf,
    hw t]

/-- Nested two-stage prefix-plus-continuation representation of `optimalTrackingRegret`:
$\inf_{a_{\mathrm{Pref}}} \sup_{w_0^{k-1} \in \mathcal{W}^k} \big(-\sum_{t=0}^{k-1} \gamma^t
r_t^{\mathrm{C}} + \mathcal{C}(s_k^{\mathrm{C}}, s_0, w_0^{k-1})\big)$. -/
theorem optimalTrackingRegret_eq_inf_sup_prefix_add_continuation [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (s₀ : S) :
    sys.optimalTrackingRegret γ k s₀ =
      sInf (Set.range fun aPref : (t : Fin k) → S → (Fin t.val → W) → A ↦
        sSup (Set.range fun wPref : Fin k → W ↦
          -(∑ t : Fin k, γ ^ t.val * sys.reward
              (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
                (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))
              (aPref t (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
                (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))
                (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)) (wPref t)) +
            sys.continuationValue γ
              (sys.dpPrefixState aPref k (le_refl k) s₀ wPref, s₀, wPref))) := by
  rw [sys.optimalTrackingRegret_eq_prefixValueZero k hγ₀ hγ₁ s₀]
  obtain ⟨aStar₀, _⟩ := sys.exists_isBellmanMinimizer k γ hγ₀ hγ₁
  let aL₀ : ℕ → A := fun _ ↦ Classical.arbitrary A
  let obj : ((t : Fin k) → S → (Fin t.val → W) → A) → (Fin k → W) → ℝ := fun aPref wPref ↦
    -(∑ t : Fin k, γ ^ t.val * sys.reward
        (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
          (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))
        (aPref t (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀
          (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩))
          (fun i : Fin t.val ↦ wPref ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)) (wPref t)) +
      sys.continuationValue γ (sys.dpPrefixState aPref k (le_refl k) s₀ wPref, s₀, wPref)
  have hlow : ∀ aPref, sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤ sSup (Set.range (obj aPref)) := by
    intro aPref
    let actPrefRaw : (t : Fin k) → S → (Fin t.val → W) → A := fun t _ u ↦
      aPref t (sys.dpPrefixState aPref t.val (Nat.le_of_lt t.isLt) s₀ u) u
    let wPref : Fin k → W := sys.advPrefixHist γ hγ₀ hγ₁ s₀ actPrefRaw k (le_refl k)
    let wExt : ℕ → W := fun t ↦ if ht : t < k then wPref ⟨t, ht⟩ else Classical.arbitrary W
    have hw : ∀ i : Fin k, wExt i.val = wPref i := fun i ↦ by simp [wExt, i.isLt]
    have htele := sys.advPrefixHist_telescope hγ₀ hγ₁ s₀ actPrefRaw
      (aC := (sys.dpTrackingPolicy aPref aStar₀).actionSeq s₀ wExt aL₀) (wFull := wExt) hw
      fun t ↦ by rw [TrackingPolicy.actionSeq_lt _ _ _ _ t.isLt]; rfl
    have hwP : (fun i : Fin k ↦ wExt i.val) = wPref := funext hw
    rw [← sys.continuationValue_eq_regretBellmanFixedPoint hγ₀ hγ₁,
      ← sys.dpPrefixState_eq_rawStateTraj aPref aStar₀ s₀ wExt aL₀ k (le_refl k), hwP,
      sys.dpTrackingPolicy_prefix_sum_eq γ aPref aStar₀ s₀ wPref hw aL₀] at htele
    exact (by linarith : sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤ obj aPref wPref).trans
      (le_csSup (Set.finite_range (obj aPref)).bddAbove ⟨wPref, rfl⟩)
  have hne : Nonempty ((t : Fin k) → S → (Fin t.val → W) → A) :=
    ⟨fun _ _ _ ↦ Classical.arbitrary A⟩
  apply le_antisymm
  · refine le_csInf (Set.range_nonempty _) ?_; rintro _ ⟨aPref, rfl⟩; exact hlow aPref
  · obtain ⟨aPrefStar, haPrefStar⟩ := sys.exists_isPrefixMinimizer k γ hγ₀ hγ₁ s₀
    have hbddInf : BddBelow (Set.range fun aPref ↦ sSup (Set.range (obj aPref))) :=
      ⟨sys.prefixValueZero k γ hγ₀ hγ₁ s₀, by rintro _ ⟨aPref, rfl⟩; exact hlow aPref⟩
    refine (csInf_le hbddInf ⟨aPrefStar, rfl⟩).trans (csSup_le (Set.range_nonempty _) ?_)
    rintro _ ⟨wPref, rfl⟩
    let wExt : ℕ → W := fun t ↦ if ht : t < k then wPref ⟨t, ht⟩ else Classical.arbitrary W
    have hw : ∀ i : Fin k, wExt i.val = wPref i := fun i ↦ by simp [wExt, i.isLt]
    have hwP : (fun i : Fin k ↦ wExt i.val) = wPref := funext hw
    have htele := sys.prefix_minimizer_telescope hγ₀ hγ₁ s₀ haPrefStar wExt
      (fun t ↦ sys.dpTrackingPolicy_actionSeq_lt aPrefStar aStar₀ s₀ wExt aL₀ t) (Fin.last k)
    rw [sys.prefixValue_last, ← sys.continuationValue_eq_regretBellmanFixedPoint hγ₀ hγ₁] at htele
    simp only [Fin.val_last] at htele
    rw [← sys.dpPrefixState_eq_rawStateTraj aPrefStar aStar₀ s₀ wExt aL₀ k (le_refl k), hwP,
      sys.dpTrackingPolicy_prefix_sum_eq γ aPrefStar aStar₀ s₀ wPref hw aL₀] at htele
    change obj aPrefStar wPref ≤ _; linarith

/-- Universal lower bound on ordinary causal regret: $G_0(s_0) \le \mathrm{Reg}_k^\star(s_0)$ for
every disturbance-driven system. -/
theorem prefixValueZero_le_optimalRegret [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) (k : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    sys.prefixValueZero k γ hγ₀ hγ₁ s₀ ≤ sys.optimalRegret γ k s₀ := by
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  rw [← sys.optimalTrackingRegret_eq_prefixValueZero k hγ₀ hγ₁ s₀]
  exact sys.optimalTrackingRegret_le_optimalRegret hγabs k s₀
private def defaultActionFromSelectors {S A W : Type*} {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A)
    (aStar : TrackingState S W k → A) (s₀ : S) : A :=
  match k, aPref, aStar with
  | 0, _, aStar => aStar (s₀, s₀, Fin.elim0)
  | _ + 1, aPref, _ => aPref 0 s₀ Fin.elim0

/-- Ordinary infinite-horizon causal policy induced by DP selectors `(aPref, aStar)` without
benchmark-action observations. Under action-independent state transitions, its trajectory and
actions coincide identically with `dpTrackingPolicy`. -/
def dpCausalPolicy (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A)
    (aStar : TrackingState S W k → A) : Policy S A W where
  act t s₀ w := (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w
    (fun _ ↦ defaultActionFromSelectors aPref aStar s₀) t

/-- `dpCausalPolicy` always belongs to the unmodified causal policy class `causalPolicies`. -/
theorem dpCausalPolicy_mem_causalPolicies (sys : DistDrivenSystem S A W) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A) :
    sys.dpCausalPolicy aPref aStar ∈ causalPolicies := by
  rw [mem_causalPolicies, isLookaheadPolicy_def]; intro t s₀ w w' hw
  change (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w _ t =
    (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w' _ t
  by_cases ht : t < k
  · simp only [TrackingPolicy.actionSeq_lt _ _ _ _ ht]
    congr 1; funext i; exact hw i.val (by simp)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
    simp only [TrackingPolicy.actionSeq_add]
    have hbuf : (fun i : Fin (k + n) ↦ w i.val) = fun i : Fin (k + n) ↦ w' i.val := by
      funext i; exact hw i.val (by simp)
    rw [hbuf]
private lemma rawStateTraj_eq_of_actionIndependentStep (sys : DistDrivenSystem S A W)
    (hStep : ∀ (s : S) (a₁ a₂ : A) (w : W), sys.step s a₁ w = sys.step s a₂ w)
    (s₀ : S) (a₁ a₂ : ℕ → A) (w : ℕ → W) :
    ∀ t : ℕ, sys.rawStateTraj s₀ a₁ w t = sys.rawStateTraj s₀ a₂ w t
  | 0 => by simp [rawStateTraj_zero]
  | t + 1 => by
    simp only [rawStateTraj_succ]
    rw [sys.rawStateTraj_eq_of_actionIndependentStep hStep s₀ a₁ a₂ w t]; exact hStep _ _ _ _

/-- When state transitions do not depend on actions, `dpTrackingPolicy` is completely independent of
the benchmark action sequence and coincides at every stage with `dpCausalPolicy`. -/
theorem dpTrackingPolicy_actionSeq_eq_dpCausalPolicy_of_actionIndependentStep
    (sys : DistDrivenSystem S A W)
    (hStep : ∀ (s : S) (a₁ a₂ : A) (w : W), sys.step s a₁ w = sys.step s a₂ w) {k : ℕ}
    (aPref : (t : Fin k) → S → (Fin t.val → W) → A) (aStar : TrackingState S W k → A)
    (s₀ : S) (w : ℕ → W) (aL : ℕ → A) (t : ℕ) :
    (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL t =
      (sys.dpCausalPolicy aPref aStar).act t s₀ w := by
  by_cases ht : t < k
  · change (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL t =
      (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w _ t
    simp [TrackingPolicy.actionSeq_lt _ _ _ _ ht]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt ht)
    change (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w aL (k + n) =
      (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w _ (k + n)
    rw [sys.dpTrackingPolicy_actionSeq_add, sys.dpTrackingPolicy_actionSeq_add,
      sys.trackingTraj_eq, sys.trackingTraj_eq,
      sys.rawStateTraj_eq_of_actionIndependentStep hStep s₀ _ _ w (k + n),
      sys.rawStateTraj_eq_of_actionIndependentStep hStep s₀ _ _ w n]

/-- Under action-independent state transitions, `dpCausalPolicy` synthesized from minimizing
selectors `(aPref, aStar)` achieves worst-case $k$-lookahead regret equal to $G_0(s_0)$. -/
theorem worstLookaheadRegret_dpCausalPolicy_eq_of_actionIndependentStep [Finite S] [Finite A]
    [Finite W] [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W)
    (hStep : ∀ (s : S) (a₁ a₂ : A) (w : W), sys.step s a₁ w = sys.step s a₂ w) {k : ℕ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) {aPref : (t : Fin k) → S → (Fin t.val → W) → A}
    {aStar : TrackingState S W k → A} (haPref : sys.IsPrefixMinimizer k γ hγ₀ hγ₁ s₀ aPref)
    (haStar : sys.IsBellmanMinimizer k γ hγ₀ hγ₁ aStar) :
    sys.worstLookaheadRegret γ k s₀ (sys.dpCausalPolicy aPref aStar) =
      sys.prefixValueZero k γ hγ₀ hγ₁ s₀ := by
  have hpath : ∀ πL : Policy S A W, sys.pathRegret γ s₀ (sys.dpCausalPolicy aPref aStar) πL =
      sys.trackingPathRegret γ s₀ (sys.dpTrackingPolicy aPref aStar) πL := fun πL ↦ by
    rw [sys.pathRegret_def, sys.trackingPathRegret_def]; congr 1; ext v; constructor <;> (
      rintro ⟨w, rfl⟩; refine ⟨w, ?_⟩; dsimp only
      rw [sys.discountedReturn_eq_rawDiscountedReturn γ s₀ (sys.dpCausalPolicy aPref aStar) w]
      have hact : (fun t ↦ (sys.dpCausalPolicy aPref aStar).act t s₀ w) =
          (sys.dpTrackingPolicy aPref aStar).actionSeq s₀ w (fun t ↦ πL.act t s₀ w) := by
        funext t
        exact (sys.dpTrackingPolicy_actionSeq_eq_dpCausalPolicy_of_actionIndependentStep hStep
          aPref aStar s₀ w (fun m ↦ πL.act m s₀ w) t).symm
      rw [hact])
  have hworst : sys.worstLookaheadRegret γ k s₀ (sys.dpCausalPolicy aPref aStar) =
      sys.trackingWorstLookaheadRegret γ s₀ (sys.dpTrackingPolicy aPref aStar) := by
    rw [sys.worstLookaheadRegret_def, sys.trackingWorstLookaheadRegret_def]
    congr 1; ext v; constructor <;> (rintro ⟨πL, hπL, rfl⟩; exact ⟨πL, hπL, by simp [hpath]⟩)
  rw [hworst, sys.trackingWorstLookaheadRegret_dpTrackingPolicy_eq hγ₀ hγ₁ s₀ haPref haStar,
    sys.optimalTrackingRegret_eq_prefixValueZero k hγ₀ hγ₁ s₀]

/-- Under action-independent state transitions, the unmodified optimal causal regret
`optimalRegret γ k s₀` over `causalPolicies` equals the prefix DP value $G_0(s_0)$. -/
theorem optimalRegret_eq_prefixValueZero_of_actionIndependentStep [Finite S] [Finite A] [Finite W]
    [Nonempty A] [Nonempty W] (sys : DistDrivenSystem S A W)
    (hStep : ∀ (s : S) (a₁ a₂ : A) (w : W), sys.step s a₁ w = sys.step s a₂ w) (k : ℕ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : S) :
    sys.optimalRegret γ k s₀ = sys.prefixValueZero k γ hγ₀ hγ₁ s₀ := by
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  apply le_antisymm
  · obtain ⟨aPref, haPref⟩ := sys.exists_isPrefixMinimizer k γ hγ₀ hγ₁ s₀
    obtain ⟨aStar, haStar⟩ := sys.exists_isBellmanMinimizer k γ hγ₀ hγ₁
    exact (sys.optimalRegret_le_worstLookaheadRegret hγabs k s₀
      (sys.dpCausalPolicy_mem_causalPolicies aPref aStar)).trans_eq
      (sys.worstLookaheadRegret_dpCausalPolicy_eq_of_actionIndependentStep hStep hγ₀ hγ₁ s₀
        haPref haStar)
  · exact sys.prefixValueZero_le_optimalRegret k hγ₀ hγ₁ s₀

/-- For any ordinary policy `πC`, worst-case $k$-lookahead regret is independent of the lookahead
horizon $k$ since open-loop constant benchmark policies belong to $\Pi_0 \subseteq \Pi_k$. -/
theorem worstLookaheadRegret_indep_lookahead [Finite S] [Finite A] [Finite W] [Nonempty A]
    [Nonempty W] (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k₁ k₂ : ℕ) (s₀ : S)
    (πC : Policy S A W) :
    sys.worstLookaheadRegret γ k₁ s₀ πC = sys.worstLookaheadRegret γ k₂ s₀ πC := by
  rw [sys.worstLookaheadRegret_eq_hindsight hγ k₁ s₀ πC,
    sys.worstLookaheadRegret_eq_hindsight hγ k₂ s₀ πC]

/-- Unmodified optimal causal regret $\mathrm{Reg}_k^\star(s_0)$ over `causalPolicies` is
independent of the benchmark lookahead window $k$. -/
theorem optimalRegret_indep_lookahead [Finite S] [Finite A] [Finite W] [Nonempty A] [Nonempty W]
    (sys : DistDrivenSystem S A W) {γ : ℝ} (hγ : |γ| < 1) (k₁ k₂ : ℕ) (s₀ : S) :
    sys.optimalRegret γ k₁ s₀ = sys.optimalRegret γ k₂ s₀ := by
  rw [sys.optimalRegret_def, sys.optimalRegret_def]
  simp_rw [sys.worstLookaheadRegret_indep_lookahead hγ k₁ k₂ s₀]

end MainTheorems
end DistDrivenSystem

export DistDrivenSystem (bellmanStageCost bellmanStageCost_def bellmanStageCost_eq_sup'
  le_bellmanStageCost bellmanStageCost_le_iff exists_eq_bellmanStageCost regretBellmanOp
  regretBellmanOp_def regretBellmanOp_apply regretBellmanOp_apply_eq_inf' regretBellmanOp_le
  le_regretBellmanOp_iff exists_eq_regretBellmanOp regretBellmanOp_mono abs_regretBellmanOp_sub_le
  norm_regretBellmanOp_sub_le lipschitzWith_regretBellmanOp contractingWith_regretBellmanOp
  existsUnique_regretBellmanOp_fixedPt regretBellmanFixedPoint regretBellmanOp_fixedPoint
  eq_regretBellmanFixedPoint_of_fixedPt tendsto_iterate_regretBellmanOp
  norm_iterate_regretBellmanOp_sub_fixedPoint_le prefixValue prefixValue_last prefixValue_castSucc
  prefixStageCost prefixStageCost_def le_prefixStageCost prefixStageCost_le_iff
  exists_eq_prefixStageCost prefixValue_castSucc_le le_prefixValue_castSucc_iff
  exists_eq_prefixValue_castSucc prefixValueZero prefixValueZero_def prefixValueZero_zero_lookahead
  IsBellmanMinimizer isBellmanMinimizer_def exists_isBellmanMinimizer IsPrefixMinimizer
  isPrefixMinimizer_def exists_isPrefixMinimizer dpPrefixState dpTrackingPolicy
  dpTrackingPolicy_actionSeq_lt dpTrackingPolicy_actionSeq_add continuationTraj
  continuationTraj_zero continuationTraj_succ trackingTraj_eq_continuationTraj rawContinuationCost
  rawContinuationCost_def summable_discounted_continuationRegret abs_rawContinuationCost_le
  worstContinuationCost worstContinuationCost_def worstContinuationCost_eq_sup_lookahead
  continuationValue continuationValue_def rawContinuationCost_le_of_isBellmanMinimizer
  stationaryContinuationPolicy exists_fixedPoint_le_rawContinuationCost
  continuationValue_eq_regretBellmanFixedPoint regretBellmanOp_continuationValue
  trackingWorstLookaheadRegret_dpTrackingPolicy_le prefixValueZero_le_trackingWorstLookaheadRegret
  optimalTrackingRegret_eq_prefixValueZero trackingWorstLookaheadRegret_dpTrackingPolicy_eq
  optimalTrackingRegret_eq_inf_sup_prefix_add_continuation prefixValueZero_le_optimalRegret
  dpCausalPolicy dpCausalPolicy_mem_causalPolicies
  dpTrackingPolicy_actionSeq_eq_dpCausalPolicy_of_actionIndependentStep
  worstLookaheadRegret_dpCausalPolicy_eq_of_actionIndependentStep
  optimalRegret_eq_prefixValueZero_of_actionIndependentStep worstLookaheadRegret_indep_lookahead
  optimalRegret_indep_lookahead)

end Papers.arxiv_2604_23760
