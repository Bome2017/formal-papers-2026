module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santosh Mohan Rajkumar, Dibyasri Barman,
   Kumar Vikram Singh, Debdipta Goswami, "On Data-Driven Koopman Representations of Nonlinear
   Delay Differential Equations", arXiv:2604.03086 (v2), https://arxiv.org/abs/2604.03086v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Convex.Topology

/-!
# Delay Differential Equation History Spaces and Discretized Operational Domains

This module formalizes Section I (Notations), Section II-A (Delay Differential Equations), and the
discretized grid and operational domain $\mathcal{Z} \subset \mathbb{R}^{nM}$ of Section II-B of
`arXiv:2604.03086v2`:

1. **History Banach space $\mathscr{C}$ and DDE trajectories**: the space
   $\mathscr{C} := C([-\tau_d, 0], \mathbb{R}^n)$ (`C(Set.Icc (-τd) 0, EuclideanSpace ℝ (Fin n))`)
   equipped with the uniform norm $\|\eta\|_\infty$, the history segment map
   $x_t(\theta) := x(t + \theta)$, autonomous retarded DDE trajectories $\dot{x}(t) = f(x_t)$
   (Eq. (1)), the compact operational domain $W$, and Assumption 1 (forward invariance under the
   semi-flow $\{\Phi^t\}_{t \ge 0}$).
2. **Discretized state space $\mathbb{R}^{nM}$ and block supremum norm**: block coordinate
   projections $\zeta_j \in \mathbb{R}^n$ on `EuclideanSpace ℝ (Fin M × Fin n)`, the block
   supremum norm $\|\zeta\|_{b,\infty} := \max_{j \in [1:M]} \|\zeta_j\|$, and the norm comparison
   inequalities $\|\zeta\|_{b,\infty} \le \|\zeta\| \le \sqrt{M}\,\|\zeta\|_{b,\infty}$.
3. **Uniform delay grid $\Theta_M$ and discretized domain $\mathcal{Z}$**: uniform grid points
   $\theta_j = -\tau_d + (j - 1)\,\delta(M)$ with spacing $\delta(M) = \tau_d / (M - 1)$, and
   compactness, convexity, and nonempty interior of the discretized operational domain
   $\mathcal{Z} \subset \mathbb{R}^{nM}$.

## Main declarations

* `Papers.arxiv_2604_03086.HistorySpace`, `Papers.arxiv_2604_03086.DiscretizedSpace`
* `Papers.arxiv_2604_03086.historySegment`, `Papers.arxiv_2604_03086.IsDDESolution`,
  `Papers.arxiv_2604_03086.IsDDESolution.hasDerivAt_of_pos`
* `Papers.arxiv_2604_03086.operationalDomain`,
  `Papers.arxiv_2604_03086.IsForwardInvariantSemiflow`, `Papers.arxiv_2604_03086.IsDDESemiflow`,
  `Papers.arxiv_2604_03086.IsDDESemiflow.sampledState_succ`
* `Papers.arxiv_2604_03086.blockProj`, `Papers.arxiv_2604_03086.blockSupNorm`,
  `Papers.arxiv_2604_03086.blockSupNorm_le_norm`,
  `Papers.arxiv_2604_03086.norm_le_sqrt_mul_blockSupNorm`
* `Papers.arxiv_2604_03086.gridSpacing`, `Papers.arxiv_2604_03086.gridPointVal`,
  `Papers.arxiv_2604_03086.gridPoint`, `Papers.arxiv_2604_03086.discretizedDomain`,
  `Papers.arxiv_2604_03086.convex_discretizedDomain`,
  `Papers.arxiv_2604_03086.isCompact_discretizedDomain`,
  `Papers.arxiv_2604_03086.interior_discretizedDomain_nonempty`,
  `Papers.arxiv_2604_03086.closure_interior_discretizedDomain`

## Source correspondence

* Section I, Notations (`main.tex:364–366`): `HistorySpace`, `DiscretizedSpace`, `blockProj`,
  `blockSupNorm`, `blockSupNorm_le_norm`, `norm_le_sqrt_mul_blockSupNorm`.
* Section II-A, Eq. (1) (`\label{eq:dde1}`, `main.tex:374–380`): `historySegment`,
  `IsDDESolution`, `IsDDESolution.hasDerivAt_of_pos`.
* Section II-A, Assumption 1 (`\label{assm1}`, `main.tex:389–397`): `operationalDomain`,
  `IsForwardInvariantSemiflow`.
* Section II-B (`main.tex:403–407`): `gridSpacing`, `gridPointVal`, `gridPoint`,
  `discretizedDomain`, `convex_discretizedDomain`, `isCompact_discretizedDomain`,
  `interior_discretizedDomain_nonempty`, `closure_interior_discretizedDomain`.
* Section II-C, Eq. (4) (`\label{eq:dde_samp}`, `main.tex:516–521`): `IsDDESemiflow`,
  `IsDDESemiflow.sampledState_succ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_03086

open Set Function Filter ContinuousMap
open scoped Topology InnerProductSpace

/-! ### 1. History Banach Space $\mathscr{C}$ and DDE Operational Domain $W$ -/

/-- The Banach space $\mathscr{C} := \mathcal{C}([-\tau_d, 0], \mathbb{R}^n)$ of continuous history
segments $\eta : [-\tau_d, 0] \to \mathbb{R}^n$ equipped with the uniform norm $\|\eta\|_\infty$. -/
abbrev HistorySpace (τd : ℝ) (n : ℕ) : Type :=
  C(Set.Icc (-τd) 0, EuclideanSpace ℝ (Fin n))

/-- The finite-dimensional discretized state space $\mathbb{R}^{nM}$ consisting of $M$ stacked
blocks in $\mathbb{R}^n$, equipped with the Euclidean $2$-norm $\|\cdot\|$. -/
abbrev DiscretizedSpace (M n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin M × Fin n)

/-- The history segment $x_t \in \mathscr{C}$ at time $t \in \mathbb{R}$ associated with a
continuous state trajectory $x : \mathbb{R} \to \mathbb{R}^n$, defined by
$x_t(\theta) := x(t + \theta)$ for $\theta \in [-\tau_d, 0]$. -/
def historySegment (τd : ℝ) {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x)
    (t : ℝ) : HistorySpace τd n :=
  ⟨fun θ ↦ x (t + θ.1), hx.comp (continuous_const.add continuous_subtype_val)⟩

/-- Definitional unfolding of `historySegment`. -/
theorem historySegment_def (τd : ℝ) {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : Continuous x) (t : ℝ) :
    historySegment τd x hx t =
      ⟨fun θ ↦ x (t + θ.1), hx.comp (continuous_const.add continuous_subtype_val)⟩ := by rfl

@[simp, grind =]
theorem historySegment_apply (τd : ℝ) {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : Continuous x) (t : ℝ) (θ : Set.Icc (-τd) 0) :
    historySegment τd x hx t θ = x (t + θ.1) := by rfl

@[grind =]
theorem historySegment_zero_apply (τd : ℝ) {n : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin n))
    (hx : Continuous x) (θ : Set.Icc (-τd) 0) :
    historySegment τd x hx 0 θ = x θ.1 := by simp [historySegment_apply]

/-- A continuous state trajectory $x : \mathbb{R} \to \mathbb{R}^n$ solves the autonomous retarded
delay differential equation $\dot{x}(t) = f(x_t)$ (Eq. (1)) on $[0, t_\alpha)$
with initial history $x_0 \in \mathscr{C}$ and domain $\Omega \subseteq \mathscr{C}$ (using
right-hand derivative on $[0, \infty)$). -/
def IsDDESolution {τd : ℝ} {n : ℕ} (Ω : Set (HistorySpace τd n))
    (f : HistorySpace τd n → EuclideanSpace ℝ (Fin n)) (x₀ : HistorySpace τd n) (tα : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x) : Prop :=
  0 < tα ∧ historySegment τd x hx 0 = x₀ ∧
    ∀ t ∈ Set.Ico 0 tα,
      historySegment τd x hx t ∈ Ω ∧
        HasDerivWithinAt x (f (historySegment τd x hx t)) (Set.Ici 0) t

/-- Definitional unfolding of `IsDDESolution`. -/
theorem isDDESolution_def {τd : ℝ} {n : ℕ} (Ω : Set (HistorySpace τd n))
    (f : HistorySpace τd n → EuclideanSpace ℝ (Fin n)) (x₀ : HistorySpace τd n) (tα : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x) :
    IsDDESolution Ω f x₀ tα x hx ↔
      0 < tα ∧ historySegment τd x hx 0 = x₀ ∧
        ∀ t ∈ Set.Ico 0 tα,
          historySegment τd x hx t ∈ Ω ∧
            HasDerivWithinAt x (f (historySegment τd x hx t)) (Set.Ici 0) t := by
  exact Iff.rfl

/-- At every strictly positive time $t \in (0, t_\alpha)$, a DDE solution is differentiable with
derivative $f(x_t)$. -/
theorem IsDDESolution.hasDerivAt_of_pos {τd : ℝ} {n : ℕ} {Ω : Set (HistorySpace τd n)}
    {f : HistorySpace τd n → EuclideanSpace ℝ (Fin n)} {x₀ : HistorySpace τd n} {tα : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {hx : Continuous x}
    (h : IsDDESolution Ω f x₀ tα x hx) {t : ℝ} (ht0 : 0 < t) (htα : t < tα) :
    HasDerivAt x (f (historySegment τd x hx t)) t :=
  (h.2.2 t ⟨ht0.le, htα⟩).2.hasDerivAt (Ici_mem_nhds ht0)

/-- The compact operational domain
$W := \{\eta \in \mathscr{C} \mid \|\eta\|_\infty \le \gamma \text{ and }
\|\eta(\theta_1) - \eta(\theta_2)\| \le L_\theta |\theta_1 - \theta_2|,
\,\forall \theta_1, \theta_2 \in [-\tau_d, 0]\}$
of Assumption 1. -/
def operationalDomain (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) : Set (HistorySpace τd n) :=
  {η : HistorySpace τd n |
    ‖η‖ ≤ γ ∧ ∀ θ₁ θ₂ : Set.Icc (-τd) 0, ‖η θ₁ - η θ₂‖ ≤ Lθ * |θ₁.1 - θ₂.1|}

/-- Definitional unfolding of `operationalDomain`. -/
theorem operationalDomain_def (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) :
    operationalDomain τd n γ Lθ =
      {η : HistorySpace τd n |
        ‖η‖ ≤ γ ∧ ∀ θ₁ θ₂ : Set.Icc (-τd) 0, ‖η θ₁ - η θ₂‖ ≤ Lθ * |θ₁.1 - θ₂.1|} := by rfl

@[simp, grind =]
theorem mem_operationalDomain_iff {τd : ℝ} {n : ℕ} {γ Lθ : ℝ} {η : HistorySpace τd n} :
    η ∈ operationalDomain τd n γ Lθ ↔
      ‖η‖ ≤ γ ∧ ∀ θ₁ θ₂ : Set.Icc (-τd) 0, ‖η θ₁ - η θ₂‖ ≤ Lθ * |θ₁.1 - θ₂.1| := by
  exact Iff.rfl

/-- The zero history belongs to `operationalDomain τd n γ Lθ` whenever $\gamma \ge 0$ and
$L_\theta \ge 0$. -/
theorem zero_mem_operationalDomain {τd : ℝ} {n : ℕ} {γ Lθ : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ Lθ) :
    (0 : HistorySpace τd n) ∈ operationalDomain τd n γ Lθ :=
  ⟨by simp [hγ], fun _ _ ↦ by simpa using mul_nonneg hL (abs_nonneg _)⟩

/-- Every constant history function with norm at most $\gamma$ belongs to `operationalDomain` when
$L_\theta \ge 0$. -/
theorem const_mem_operationalDomain {τd : ℝ} {n : ℕ} {γ Lθ : ℝ}
    (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ≤ γ) (hL : 0 ≤ Lθ) :
    ContinuousMap.const (Set.Icc (-τd) 0) v ∈ operationalDomain τd n γ Lθ := by
  refine ⟨(ContinuousMap.norm_le _ ((norm_nonneg v).trans hv)).mpr fun _ ↦ hv, fun θ₁ θ₂ ↦ ?_⟩
  simp only [ContinuousMap.const_apply, sub_self, norm_zero]
  exact mul_nonneg hL (abs_nonneg _)

/-- The operational domain $W$ is convex. -/
theorem convex_operationalDomain (τd : ℝ) (n : ℕ) (γ Lθ : ℝ) :
    Convex ℝ (operationalDomain τd n γ Lθ) := by
  intro η₁ hη₁ η₂ hη₂ a b ha hb hab
  refine ⟨?_, fun θ₁ θ₂ ↦ ?_⟩
  · calc
      ‖a • η₁ + b • η₂‖ ≤ ‖a • η₁‖ + ‖b • η₂‖ := norm_add_le _ _
      _ = a * ‖η₁‖ + b * ‖η₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * γ + b * γ := add_le_add (mul_le_mul_of_nonneg_left hη₁.1 ha)
        (mul_le_mul_of_nonneg_left hη₂.1 hb)
      _ = γ := by linear_combination γ * hab
  · have hsub : (a • η₁ + b • η₂) θ₁ - (a • η₁ + b • η₂) θ₂ =
        a • (η₁ θ₁ - η₁ θ₂) + b • (η₂ θ₁ - η₂ θ₂) := by
      ext i
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    calc
      ‖a • (η₁ θ₁ - η₁ θ₂) + b • (η₂ θ₁ - η₂ θ₂)‖
        ≤ ‖a • (η₁ θ₁ - η₁ θ₂)‖ + ‖b • (η₂ θ₁ - η₂ θ₂)‖ := norm_add_le _ _
      _ = a * ‖η₁ θ₁ - η₁ θ₂‖ + b * ‖η₂ θ₁ - η₂ θ₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (Lθ * |θ₁.1 - θ₂.1|) + b * (Lθ * |θ₁.1 - θ₂.1|) :=
        add_le_add (mul_le_mul_of_nonneg_left (hη₁.2 θ₁ θ₂) ha)
          (mul_le_mul_of_nonneg_left (hη₂.2 θ₁ θ₂) hb)
      _ = Lθ * |θ₁.1 - θ₂.1| := by linear_combination (Lθ * |θ₁.1 - θ₂.1|) * hab

/-- **Assumption 1**: Standing operational domain and semi-flow forward-invariance
hypotheses on $\mathbb{T} := [0, t_f]$ with $0 < t_f < t_W$ and $W \subseteq \Omega$. -/
structure IsForwardInvariantSemiflow {τd : ℝ} {n : ℕ} (Ω : Set (HistorySpace τd n))
    (γ Lθ tf tW : ℝ) (Φ : ℝ → HistorySpace τd n → HistorySpace τd n) : Prop where
  /-- Positivity of the delay $\tau_d > 0$. -/
  τd_pos : 0 < τd
  /-- Positivity of the uniform amplitude bound $\gamma > 0$. -/
  γ_pos : 0 < γ
  /-- Positivity of the history Lipschitz constant $L_\theta > 0$. -/
  Lθ_pos : 0 < Lθ
  /-- The horizon $t_f$ satisfies $0 < t_f < t_W$. -/
  tf_pos : 0 < tf
  /-- The horizon $t_f$ is strictly bounded by the uniform existence time $t_W$. -/
  tf_lt_tW : tf < tW
  /-- The operational domain $W$ lies inside $\Omega$. -/
  domain_subset : operationalDomain τd n γ Lθ ⊆ Ω
  /-- Initial-time identity of the semi-flow on $W$. -/
  flow_zero : ∀ η ∈ operationalDomain τd n γ Lθ, Φ 0 η = η
  /-- Forward-invariance $\Phi^t(W) \subseteq W$ for all $t \in \mathbb{T} = [0, t_f]$. -/
  mapsTo : ∀ t ∈ Set.Icc 0 tf,
    Set.MapsTo (Φ t) (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ)

/-- Under Assumption 1 (`IsForwardInvariantSemiflow`), the discrete time-$\Delta$ flow map
$F := \Phi^\Delta$ for any sampling step $\Delta \in [0, t_f]$ leaves the operational domain $W$
forward-invariant (`main.tex:516–521`). -/
theorem IsForwardInvariantSemiflow.mapsTo_step {τd : ℝ} {n : ℕ}
    {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW : ℝ}
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ)
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc 0 tf) :
    Set.MapsTo (Φ Δ) (operationalDomain τd n γ Lθ) (operationalDomain τd n γ Lθ) :=
  hΦ.mapsTo Δ hΔ

/-- Under Assumption 1 (`IsForwardInvariantSemiflow`), every discrete sampled history iterate
$\phi_k := (\Phi^\Delta)^{[k]}(\phi_0)$ for $\phi_0 \in W$ and $\Delta \in [0, t_f]$ remains in
the operational domain $W$ and in the DDE domain $\Omega$ (`main.tex:516–521`). -/
theorem IsForwardInvariantSemiflow.iter_mem {τd : ℝ} {n : ℕ}
    {Ω : Set (HistorySpace τd n)} {γ Lθ tf tW : ℝ}
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ)
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc 0 tf) (k : ℕ) {φ₀ : HistorySpace τd n}
    (hφ₀ : φ₀ ∈ operationalDomain τd n γ Lθ) :
    (Φ Δ)^[k] φ₀ ∈ operationalDomain τd n γ Lθ ∧ (Φ Δ)^[k] φ₀ ∈ Ω := by
  have hmem : (Φ Δ)^[k] φ₀ ∈ operationalDomain τd n γ Lθ := by
    induction k with
    | zero => exact hφ₀
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hΦ.mapsTo Δ hΔ ih
  exact ⟨hmem, hΦ.domain_subset hmem⟩

/-- Semi-flow generated by Eq. (1) on $W$: forward invariance (Assumption 1), the semi-flow
property on $[0, t_f]$, and DDE trajectories realizing $\Phi^t(\phi_0)$ on $[0, t_f]$. -/
structure IsDDESemiflow {τd : ℝ} {n : ℕ} (Ω : Set (HistorySpace τd n))
    (f : HistorySpace τd n → EuclideanSpace ℝ (Fin n)) (γ Lθ tf tW : ℝ)
    (Φ : ℝ → HistorySpace τd n → HistorySpace τd n) : Prop where
  forwardInvariant : IsForwardInvariantSemiflow Ω γ Lθ tf tW Φ
  semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ tf →
    ∀ η ∈ operationalDomain τd n γ Lθ, Φ (s + t) η = Φ t (Φ s η)
  solves_dde : ∀ φ₀ ∈ operationalDomain τd n γ Lθ,
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin n)) (hx : Continuous x),
      IsDDESolution Ω f φ₀ tW x hx ∧
      ∀ t ∈ Set.Icc 0 tf, historySegment τd x hx t = Φ t φ₀

/-- Sampled DDE state evolution (Eq. (4)): for $\Delta \in [0, t_f]$ and
$(k+1)\Delta \le t_f$, $\phi_k := x_{k\Delta} = (\Phi^\Delta)^{[k]}(\phi_0) \in W$ and
$x_{(k+1)\Delta} = \Phi^\Delta(\phi_k)$. -/
theorem IsDDESemiflow.sampledState_succ {τd : ℝ} {n : ℕ} {Ω : Set (HistorySpace τd n)}
    {f : HistorySpace τd n → EuclideanSpace ℝ (Fin n)} {γ Lθ tf tW : ℝ}
    {Φ : ℝ → HistorySpace τd n → HistorySpace τd n}
    (hΦ : IsDDESemiflow Ω f γ Lθ tf tW Φ)
    {φ₀ : HistorySpace τd n} (hφ₀ : φ₀ ∈ operationalDomain τd n γ Lθ)
    {Δ : ℝ} (hΔ : Δ ∈ Set.Icc 0 tf)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {hx : Continuous x}
    (hx_sol : IsDDESolution Ω f φ₀ tW x hx)
    (hx_flow : ∀ t ∈ Set.Icc 0 tf, historySegment τd x hx t = Φ t φ₀)
    (k : ℕ) (hk : ((k + 1 : ℕ) : ℝ) * Δ ≤ tf) :
    let φ : ℕ → HistorySpace τd n := fun m ↦ (Φ Δ)^[m] φ₀
    historySegment τd x hx ((k : ℝ) * Δ) = φ k ∧
      φ k ∈ operationalDomain τd n γ Lθ ∧
      historySegment τd x hx (((k + 1 : ℕ) : ℝ) * Δ) = Φ Δ (φ k) := by
  have htraj : ∀ m : ℕ, (m : ℝ) * Δ ≤ tf →
      historySegment τd x hx ((m : ℝ) * Δ) = (Φ Δ)^[m] φ₀ := by
    intro m hm
    induction m with
    | zero => simpa using hx_sol.2.1
    | succ m ih =>
      have hm0 : (m : ℝ) * Δ ≤ tf := le_trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m) hΔ.1) hm
      have hstep : ((m + 1 : ℕ) : ℝ) * Δ = (m : ℝ) * Δ + Δ := by push_cast; ring
      have hm_nn : 0 ≤ (m : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg m) hΔ.1
      rw [hx_flow _ ⟨by rw [hstep]; exact add_nonneg hm_nn hΔ.1, hm⟩, hstep,
        hΦ.semigroup _ _ hm_nn hΔ.1 (hstep ▸ hm) φ₀ hφ₀, ← hx_flow _ ⟨hm_nn, hm0⟩, ih hm0,
        Function.iterate_succ_apply']
  have hk0 : (k : ℝ) * Δ ≤ tf := le_trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hΔ.1) hk
  refine ⟨htraj k hk0, (hΦ.forwardInvariant.iter_mem hΔ k hφ₀).1, ?_⟩
  simpa [Function.iterate_succ_apply'] using htraj (k + 1) hk

/-! ### 2. Block Projections and Block Supremum Norm $\|\cdot\|_{b,\infty}$ on $\mathbb{R}^{nM}$ -/

/-- The $j$-th block projection $\zeta_j \in \mathbb{R}^n$ of a discretized state vector
$\zeta = [\zeta_1^\top \ \cdots \ \zeta_M^\top]^\top \in \mathbb{R}^{nM}$. -/
def blockProj {M n : ℕ} (ζ : DiscretizedSpace M n) (j : Fin M) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ζ (j, i)

/-- Definitional unfolding of `blockProj`. -/
theorem blockProj_def {M n : ℕ} (ζ : DiscretizedSpace M n) (j : Fin M) :
    blockProj ζ j = WithLp.toLp 2 fun i : Fin n ↦ ζ (j, i) := by rfl

@[simp, grind =]
theorem blockProj_apply {M n : ℕ} (ζ : DiscretizedSpace M n) (j : Fin M) (i : Fin n) :
    blockProj ζ j i = ζ (j, i) := by rfl

@[simp, grind =]
theorem blockProj_zero (M n : ℕ) (j : Fin M) :
    blockProj (0 : DiscretizedSpace M n) j = 0 := by rfl

@[simp, grind =]
theorem blockProj_add {M n : ℕ} (ζ ξ : DiscretizedSpace M n) (j : Fin M) :
    blockProj (ζ + ξ) j = blockProj ζ j + blockProj ξ j := by rfl

@[simp, grind =]
theorem blockProj_sub {M n : ℕ} (ζ ξ : DiscretizedSpace M n) (j : Fin M) :
    blockProj (ζ - ξ) j = blockProj ζ j - blockProj ξ j := by rfl

@[simp, grind =]
theorem blockProj_neg {M n : ℕ} (ζ : DiscretizedSpace M n) (j : Fin M) :
    blockProj (-ζ) j = -blockProj ζ j := by rfl

@[simp, grind =]
theorem blockProj_smul {M n : ℕ} (c : ℝ) (ζ : DiscretizedSpace M n) (j : Fin M) :
    blockProj (c • ζ) j = c • blockProj ζ j := by rfl

/-- Extensionality of discretized state vectors via their block projections $\zeta_j$. -/
theorem discretizedSpace_ext_blockProj {M n : ℕ} {ζ ξ : DiscretizedSpace M n}
    (h : ∀ j : Fin M, blockProj ζ j = blockProj ξ j) : ζ = ξ := by
  ext ⟨j, i⟩
  exact congrFun (congrArg WithLp.ofLp (h j)) i

/-- The squared Euclidean $2$-norm of $\zeta \in \mathbb{R}^{nM}$ equals the sum of the squared
Euclidean $2$-norms of its $M$ blocks $\zeta_j \in \mathbb{R}^n$. -/
theorem norm_sq_eq_sum_norm_blockProj_sq {M n : ℕ} (ζ : DiscretizedSpace M n) :
    ‖ζ‖ ^ 2 = ∑ j : Fin M, ‖blockProj ζ j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, blockProj_apply, Real.norm_eq_abs, sq_abs]
  exact Fintype.sum_prod_type fun p ↦ ζ p ^ 2

/-- Every block $\zeta_j$ has Euclidean norm at most $\|\zeta\|$. -/
theorem norm_blockProj_le_norm {M n : ℕ} (ζ : DiscretizedSpace M n) (j : Fin M) :
    ‖blockProj ζ j‖ ≤ ‖ζ‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_sum_norm_blockProj_sq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖blockProj ζ k‖) (Finset.mem_univ j)

/-- The $j$-th block projection as a continuous linear map
$\mathbb{R}^{nM} \to_L[\mathbb{R}] \mathbb{R}^n$. -/
noncomputable def blockProjCLM (M n : ℕ) (j : Fin M) :
    DiscretizedSpace M n →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun ζ ↦ blockProj ζ j
      map_add' := fun ζ ξ ↦ blockProj_add ζ ξ j
      map_smul' := fun c ζ ↦ blockProj_smul c ζ j }
    1 fun ζ ↦ by simpa using norm_blockProj_le_norm ζ j

@[simp, grind =]
theorem blockProjCLM_apply (M n : ℕ) (j : Fin M) (ζ : DiscretizedSpace M n) :
    blockProjCLM M n j ζ = blockProj ζ j := by rfl

/-- The block supremum norm $\|\zeta\|_{b,\infty} := \max_{j \in [1:M]} \|\zeta_j\|$ on
$\mathbb{R}^{nM}$ (`main.tex:366`). -/
noncomputable def blockSupNorm {M n : ℕ} (ζ : DiscretizedSpace M n) : ℝ :=
  sSup (Set.range fun j : Fin M ↦ ‖blockProj ζ j‖)

/-- Definitional unfolding of `blockSupNorm`. -/
theorem blockSupNorm_def {M n : ℕ} (ζ : DiscretizedSpace M n) :
    blockSupNorm ζ = sSup (Set.range fun j : Fin M ↦ ‖blockProj ζ j‖) := by rfl

/-- The block supremum norm is nonnegative. -/
theorem blockSupNorm_nonneg {M n : ℕ} (ζ : DiscretizedSpace M n) : 0 ≤ blockSupNorm ζ :=
  Real.sSup_nonneg fun _ ⟨_, hj⟩ ↦ hj ▸ norm_nonneg _

@[simp, grind =]
theorem blockSupNorm_zero (M n : ℕ) : blockSupNorm (0 : DiscretizedSpace M n) = 0 := by
  refine le_antisymm ?_ (blockSupNorm_nonneg 0)
  exact Real.sSup_nonpos fun _ ⟨_, hj⟩ ↦ by simp [← hj]

@[simp, grind =]
theorem blockSupNorm_neg {M n : ℕ} (ζ : DiscretizedSpace M n) :
    blockSupNorm (-ζ) = blockSupNorm ζ := by simp [blockSupNorm]

theorem blockSupNorm_sub_comm {M n : ℕ} (ζ ξ : DiscretizedSpace M n) :
    blockSupNorm (ζ - ξ) = blockSupNorm (ξ - ζ) := by rw [← neg_sub, blockSupNorm_neg]

private lemma bddAbove_range_norm_blockProj {M n : ℕ} (ζ : DiscretizedSpace M n) :
    BddAbove (Set.range fun j : Fin M ↦ ‖blockProj ζ j‖) :=
  (Set.toFinite _).bddAbove

/-- Every block norm $\|\zeta_j\|$ is bounded by $\|\zeta\|_{b,\infty}$. -/
theorem norm_blockProj_le_blockSupNorm {M n : ℕ} (ζ : DiscretizedSpace M n) (j : Fin M) :
    ‖blockProj ζ j‖ ≤ blockSupNorm ζ :=
  le_csSup (bddAbove_range_norm_blockProj ζ) ⟨j, rfl⟩

/-- For $M \ge 1$, $\|\zeta\|_{b,\infty} \le c$ if and only if $\|\zeta_j\| \le c$ for every block
$j \in [1:M]$. -/
theorem blockSupNorm_le_iff {M n : ℕ} [NeZero M] {ζ : DiscretizedSpace M n} {c : ℝ} :
    blockSupNorm ζ ≤ c ↔ ∀ j : Fin M, ‖blockProj ζ j‖ ≤ c := by
  rw [blockSupNorm, csSup_le_iff (bddAbove_range_norm_blockProj ζ) (Set.range_nonempty _)]
  exact Set.forall_mem_range

/-- Triangle inequality for the block supremum norm $\|\cdot\|_{b,\infty}$. -/
theorem blockSupNorm_add_le {M n : ℕ} (ζ ξ : DiscretizedSpace M n) :
    blockSupNorm (ζ + ξ) ≤ blockSupNorm ζ + blockSupNorm ξ := by
  rcases eq_zero_or_neZero M with rfl | hM
  · have hr : ∀ w : DiscretizedSpace 0 n,
        (Set.range fun j : Fin 0 ↦ ‖blockProj w j‖) = ∅ := fun _ ↦ Set.range_eq_empty _
    simp [blockSupNorm, hr]
  · rw [blockSupNorm_le_iff]
    intro j
    calc
      ‖blockProj (ζ + ξ) j‖ = ‖blockProj ζ j + blockProj ξ j‖ := rfl
      _ ≤ ‖blockProj ζ j‖ + ‖blockProj ξ j‖ := norm_add_le _ _
      _ ≤ blockSupNorm ζ + blockSupNorm ξ :=
        add_le_add (norm_blockProj_le_blockSupNorm ζ j) (norm_blockProj_le_blockSupNorm ξ j)

/-- Homogeneity of the block supremum norm $\|\cdot\|_{b,\infty}$ under scalar multiplication. -/
theorem blockSupNorm_smul {M n : ℕ} (c : ℝ) (ζ : DiscretizedSpace M n) :
    blockSupNorm (c • ζ) = |c| * blockSupNorm ζ := by
  rcases eq_zero_or_neZero M with rfl | hM
  · have hr : ∀ w : DiscretizedSpace 0 n,
        (Set.range fun j : Fin 0 ↦ ‖blockProj w j‖) = ∅ := fun _ ↦ Set.range_eq_empty _
    simp [blockSupNorm, hr]
  · refine le_antisymm ?_ ?_
    · rw [blockSupNorm_le_iff]
      intro j
      rw [blockProj_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_blockProj_le_blockSupNorm ζ j) (abs_nonneg c)
    · rcases eq_or_ne c 0 with rfl | hc
      · simp
      · have hpos : 0 < |c| := abs_pos.mpr hc
        rw [← le_div_iff₀' hpos, blockSupNorm_le_iff]
        intro j
        rw [le_div_iff₀' hpos]
        have hj := norm_blockProj_le_blockSupNorm (c • ζ) j
        rwa [blockProj_smul, norm_smul, Real.norm_eq_abs] at hj

/-- The block supremum norm is bounded by the Euclidean $2$-norm:
$\|\zeta\|_{b,\infty} \le \|\zeta\|$ (`main.tex:1323`). -/
theorem blockSupNorm_le_norm {M n : ℕ} (ζ : DiscretizedSpace M n) :
    blockSupNorm ζ ≤ ‖ζ‖ := by
  rcases eq_zero_or_neZero M with rfl | hM
  · have hr : (Set.range fun j : Fin 0 ↦ ‖blockProj ζ j‖) = ∅ := Set.range_eq_empty _
    simp [blockSupNorm, hr]
  · rw [blockSupNorm_le_iff]
    exact norm_blockProj_le_norm ζ

/-- The Euclidean $2$-norm on $\mathbb{R}^{nM}$ is bounded by $\sqrt{M}\,\|\zeta\|_{b,\infty}$. -/
theorem norm_le_sqrt_mul_blockSupNorm {M n : ℕ} (ζ : DiscretizedSpace M n) :
    ‖ζ‖ ≤ Real.sqrt M * blockSupNorm ζ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (blockSupNorm_nonneg _))).mp ?_
  rw [norm_sq_eq_sum_norm_blockProj_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
  calc
    ∑ j : Fin M, ‖blockProj ζ j‖ ^ 2 ≤ ∑ _ : Fin M, blockSupNorm ζ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_blockProj_le_blockSupNorm ζ j) 2
    _ = (M : ℝ) * blockSupNorm ζ ^ 2 := by simp

/-- The block supremum norm vanishes if and only if the vector is zero. -/
@[simp, grind =]
theorem blockSupNorm_eq_zero_iff {M n : ℕ} {ζ : DiscretizedSpace M n} :
    blockSupNorm ζ = 0 ↔ ζ = 0 := by
  refine ⟨fun h ↦ discretizedSpace_ext_blockProj fun j ↦ norm_eq_zero.mp ?_, fun h ↦ by simp [h]⟩
  exact le_antisymm ((norm_blockProj_le_blockSupNorm ζ j).trans h.le) (norm_nonneg _)

/-! ### 3. Uniform Discretization Grid $\Theta_M$ and Discretized Domain $\mathcal{Z}$ -/

/-- The uniform delay grid spacing $\delta(M) := \tau_d / (M - 1)$ (`main.tex:406`). -/
noncomputable def gridSpacing (τd : ℝ) (M : ℕ) : ℝ :=
  τd / ((M : ℝ) - 1)

/-- Definitional unfolding of `gridSpacing`. -/
theorem gridSpacing_def (τd : ℝ) (M : ℕ) :
    gridSpacing τd M = τd / ((M : ℝ) - 1) := by rfl

/-- For $\tau_d > 0$ and $M \ge 2$, the grid spacing $\delta(M)$ is strictly positive. -/
theorem gridSpacing_pos {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) :
    0 < gridSpacing τd M := by
  rw [gridSpacing]; exact div_pos hτ (by have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM; linarith)

theorem mul_gridSpacing_cancel {τd : ℝ} {M : ℕ} (hM : 2 ≤ M) :
    ((M : ℝ) - 1) * gridSpacing τd M = τd := by
  rw [gridSpacing]
  exact mul_div_cancel₀ τd (by have : (2 : ℝ) ≤ M := Nat.ofNat_le_cast.mpr hM; linarith)

/-- The $j$-th uniform grid point $\theta_j := -\tau_d + j\,\delta(M)$ for $j \in \{0, \dots, M-1\}$
(corresponding to $1$-indexed $\theta_1 = -\tau_d, \dots, \theta_M = 0$ in `main.tex:404–406`). -/
noncomputable def gridPointVal (τd : ℝ) (M : ℕ) (j : Fin M) : ℝ :=
  -τd + (j.1 : ℝ) * gridSpacing τd M

/-- Definitional unfolding of `gridPointVal`. -/
theorem gridPointVal_def (τd : ℝ) (M : ℕ) (j : Fin M) :
    gridPointVal τd M j = -τd + (j.1 : ℝ) * gridSpacing τd M := by rfl

@[simp, grind =]
theorem gridPointVal_zero (τd : ℝ) (M : ℕ) [NeZero M] :
    gridPointVal τd M 0 = -τd := by simp [gridPointVal]

theorem gridPointVal_last (τd : ℝ) {M : ℕ} (hM : 2 ≤ M) :
    gridPointVal τd M ⟨M - 1, Nat.sub_lt (by omega) zero_lt_one⟩ = 0 := by
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  simp only [gridPointVal, hcast, mul_gridSpacing_cancel hM, neg_add_cancel]

theorem gridPointVal_succ_sub (τd : ℝ) (M : ℕ) (j : Fin (M - 1)) :
    gridPointVal τd M ⟨j.1 + 1, by omega⟩ - gridPointVal τd M ⟨j.1, by omega⟩ =
      gridSpacing τd M := by simp only [gridPointVal, Nat.cast_add, Nat.cast_one]; ring

theorem gridPointVal_mem_Icc {τd : ℝ} {M : ℕ} (hτ : 0 < τd) (hM : 2 ≤ M) (j : Fin M) :
    gridPointVal τd M j ∈ Set.Icc (-τd) 0 := by
  have hδ : 0 < gridSpacing τd M := gridSpacing_pos hτ hM
  refine ⟨?_, ?_⟩
  · simp only [gridPointVal, le_add_iff_nonneg_right]
    exact mul_nonneg (Nat.cast_nonneg j.1) hδ.le
  · have hj : (j.1 : ℝ) ≤ (M : ℝ) - 1 := by
      have : j.1 ≤ M - 1 := Nat.le_sub_one_of_lt j.2
      have h1 : (j.1 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1
    calc
      gridPointVal τd M j = -τd + (j.1 : ℝ) * gridSpacing τd M := rfl
      _ ≤ -τd + ((M : ℝ) - 1) * gridSpacing τd M :=
        add_le_add_right (mul_le_mul_of_nonneg_right hj hδ.le) (-τd)
      _ = 0 := by rw [mul_gridSpacing_cancel hM, neg_add_cancel]

/-- The $j$-th uniform grid point $\theta_j \in [-\tau_d, 0]$ as an element of
`Set.Icc (-τd) 0`. -/
noncomputable def gridPoint (τd : ℝ) (M : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) (j : Fin M) :
    Set.Icc (-τd) 0 :=
  ⟨gridPointVal τd M j, gridPointVal_mem_Icc hτ hM j⟩

@[simp, grind =]
theorem coe_gridPoint (τd : ℝ) (M : ℕ) (hτ : 0 < τd) (hM : 2 ≤ M) (j : Fin M) :
    (gridPoint τd M hτ hM j : ℝ) = gridPointVal τd M j := by rfl

/-- The finite-dimensional operational domain
$\mathcal{Z} := \{\zeta \in \mathbb{R}^{nM} \mid \|\zeta\|_{b,\infty} \le \gamma \text{ and }
\|\zeta_{j+1} - \zeta_j\| \le L_\theta\,\delta(M),\, j = 1, \dots, M-1\}$
(`main.tex:406`). -/
def discretizedDomain (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) : Set (DiscretizedSpace M n) :=
  {ζ : DiscretizedSpace M n |
    blockSupNorm ζ ≤ γ ∧
      ∀ j : Fin (M - 1),
        ‖blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩‖ ≤
          Lθ * gridSpacing τd M}

/-- Definitional unfolding of `discretizedDomain`. -/
theorem discretizedDomain_def (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) :
    discretizedDomain τd M n γ Lθ =
      {ζ : DiscretizedSpace M n |
        blockSupNorm ζ ≤ γ ∧
          ∀ j : Fin (M - 1),
            ‖blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩‖ ≤
              Lθ * gridSpacing τd M} := by rfl

@[simp, grind =]
theorem mem_discretizedDomain_iff {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ} {ζ : DiscretizedSpace M n} :
    ζ ∈ discretizedDomain τd M n γ Lθ ↔
      blockSupNorm ζ ≤ γ ∧
        ∀ j : Fin (M - 1),
          ‖blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩‖ ≤
            Lθ * gridSpacing τd M := by exact Iff.rfl

/-- The zero state vector lies in $\mathcal{Z}$ whenever $\tau_d > 0$, $M \ge 2$, $\gamma \ge 0$,
and $L_\theta \ge 0$. -/
theorem zero_mem_discretizedDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ} (hτ : 0 < τd) (hM : 2 ≤ M)
    (hγ : 0 ≤ γ) (hL : 0 ≤ Lθ) :
    (0 : DiscretizedSpace M n) ∈ discretizedDomain τd M n γ Lθ :=
  ⟨by simp [hγ], fun _ ↦ by simpa using mul_nonneg hL (gridSpacing_pos hτ hM).le⟩

/-- Every vector $\zeta \in \mathcal{Z}$ has Euclidean $2$-norm at most $\sqrt{M}\,\gamma$. -/
theorem norm_le_of_mem_discretizedDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    {ζ : DiscretizedSpace M n} (hζ : ζ ∈ discretizedDomain τd M n γ Lθ) :
    ‖ζ‖ ≤ Real.sqrt M * γ :=
  (norm_le_sqrt_mul_blockSupNorm ζ).trans
    (mul_le_mul_of_nonneg_left hζ.1 (Real.sqrt_nonneg M))

/-- The discretized operational domain $\mathcal{Z}$ is convex. -/
theorem convex_discretizedDomain (τd : ℝ) (M n : ℕ) (γ Lθ : ℝ) :
    Convex ℝ (discretizedDomain τd M n γ Lθ) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
  refine ⟨?_, fun j ↦ ?_⟩
  · calc
      blockSupNorm (a • ζ₁ + b • ζ₂) ≤ blockSupNorm (a • ζ₁) + blockSupNorm (b • ζ₂) :=
        blockSupNorm_add_le _ _
      _ = a * blockSupNorm ζ₁ + b * blockSupNorm ζ₂ := by
        rw [blockSupNorm_smul, blockSupNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * γ + b * γ := add_le_add (mul_le_mul_of_nonneg_left hζ₁.1 ha)
        (mul_le_mul_of_nonneg_left hζ₂.1 hb)
      _ = γ := by linear_combination γ * hab
  · have hsub : blockProj (a • ζ₁ + b • ζ₂) ⟨j.1 + 1, by omega⟩ -
        blockProj (a • ζ₁ + b • ζ₂) ⟨j.1, by omega⟩ =
        a • (blockProj ζ₁ ⟨j.1 + 1, by omega⟩ - blockProj ζ₁ ⟨j.1, by omega⟩) +
          b • (blockProj ζ₂ ⟨j.1 + 1, by omega⟩ - blockProj ζ₂ ⟨j.1, by omega⟩) := by
      ext i
      simp only [blockProj_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hsub]
    calc
      ‖a • (blockProj ζ₁ ⟨j.1 + 1, by omega⟩ - blockProj ζ₁ ⟨j.1, by omega⟩) +
          b • (blockProj ζ₂ ⟨j.1 + 1, by omega⟩ - blockProj ζ₂ ⟨j.1, by omega⟩)‖
        ≤ a * ‖blockProj ζ₁ ⟨j.1 + 1, by omega⟩ - blockProj ζ₁ ⟨j.1, by omega⟩‖ +
            b * ‖blockProj ζ₂ ⟨j.1 + 1, by omega⟩ - blockProj ζ₂ ⟨j.1, by omega⟩‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * (Lθ * gridSpacing τd M) + b * (Lθ * gridSpacing τd M) :=
        add_le_add (mul_le_mul_of_nonneg_left (hζ₁.2 j) ha)
          (mul_le_mul_of_nonneg_left (hζ₂.2 j) hb)
      _ = Lθ * gridSpacing τd M := by linear_combination (Lθ * gridSpacing τd M) * hab

/-- The discretized operational domain $\mathcal{Z} \subset \mathbb{R}^{nM}$ is closed. -/
theorem isClosed_discretizedDomain (τd : ℝ) (M n : ℕ) [NeZero M] (γ Lθ : ℝ) :
    IsClosed (discretizedDomain τd M n γ Lθ) := by
  have heq : discretizedDomain τd M n γ Lθ =
      (⋂ j : Fin M, {ζ : DiscretizedSpace M n | ‖blockProjCLM M n j ζ‖ ≤ γ}) ∩
        ⋂ j : Fin (M - 1), {ζ : DiscretizedSpace M n |
          ‖blockProjCLM M n ⟨j.1 + 1, by omega⟩ ζ - blockProjCLM M n ⟨j.1, by omega⟩ ζ‖ ≤
            Lθ * gridSpacing τd M} := by
    ext ζ; simp [mem_discretizedDomain_iff, blockSupNorm_le_iff]
  rw [heq]
  exact IsClosed.inter (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)
    (isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)

/-- The discretized operational domain $\mathcal{Z} \subset \mathbb{R}^{nM}$ is compact. -/
theorem isCompact_discretizedDomain (τd : ℝ) (M n : ℕ) [NeZero M] (γ Lθ : ℝ) :
    IsCompact (discretizedDomain τd M n γ Lθ) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_discretizedDomain τd M n γ Lθ)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt M * γ, fun _ hζ ↦
      norm_le_of_mem_discretizedDomain hζ⟩)

/-- Zero lies in the interior of $\mathcal{Z}$ whenever $\tau_d > 0$, $M \ge 2$, $\gamma > 0$,
and $L_\theta > 0$. -/
theorem zero_mem_interior_discretizedDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (hγ : 0 < γ) (hL : 0 < Lθ) :
    (0 : DiscretizedSpace M n) ∈ interior (discretizedDomain τd M n γ Lθ) := by
  let r : ℝ := min γ ((Lθ * gridSpacing τd M) / 2)
  have hr : 0 < r := lt_min hγ (div_pos (mul_pos hL (gridSpacing_pos hτ hM)) two_pos)
  refine mem_interior.mpr ⟨Metric.ball 0 r, fun ζ hζ ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hr⟩
  rw [Metric.mem_ball, dist_zero_right] at hζ
  refine ⟨(blockSupNorm_le_norm ζ).trans (hζ.le.trans (min_le_left _ _)), fun j ↦ ?_⟩
  calc ‖blockProj ζ ⟨j.1 + 1, by omega⟩ - blockProj ζ ⟨j.1, by omega⟩‖
      ≤ ‖blockProj ζ ⟨j.1 + 1, by omega⟩‖ + ‖blockProj ζ ⟨j.1, by omega⟩‖ := norm_sub_le _ _
    _ ≤ ‖ζ‖ + ‖ζ‖ := add_le_add (norm_blockProj_le_norm _ _) (norm_blockProj_le_norm _ _)
    _ ≤ 2 * r := by linarith
    _ ≤ 2 * ((Lθ * gridSpacing τd M) / 2) := by gcongr; exact min_le_right _ _
    _ = Lθ * gridSpacing τd M := by ring

/-- The discretized operational domain $\mathcal{Z}$ has nonempty interior whenever
$\tau_d > 0$, $M \ge 2$, $\gamma > 0$, and $L_\theta > 0$. -/
theorem interior_discretizedDomain_nonempty {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (hγ : 0 < γ) (hL : 0 < Lθ) :
    (interior (discretizedDomain τd M n γ Lθ)).Nonempty :=
  ⟨0, zero_mem_interior_discretizedDomain hτ hM hγ hL⟩

/-- Because $\mathcal{Z}$ is closed and convex with nonempty interior,
$\mathcal{Z} = \overline{\mathrm{int}\,\mathcal{Z}}$ (`main.tex:1321`). -/
theorem closure_interior_discretizedDomain {τd : ℝ} {M n : ℕ} {γ Lθ : ℝ}
    (hτ : 0 < τd) (hM : 2 ≤ M) (hγ : 0 < γ) (hL : 0 < Lθ) :
    closure (interior (discretizedDomain τd M n γ Lθ)) = discretizedDomain τd M n γ Lθ := by
  have : NeZero M := ⟨by omega⟩
  rw [(convex_discretizedDomain τd M n γ Lθ).closure_interior_eq_closure_of_nonempty_interior
    (interior_discretizedDomain_nonempty hτ hM hγ hL),
    (isClosed_discretizedDomain τd M n γ Lθ).closure_eq]

end Papers.arxiv_2604_03086
