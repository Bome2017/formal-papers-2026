module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmay Dokania, Yashwanth Kumar Nakka,
   "Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through
   Terminal CBF Constraint in Safety-Critical Control", arXiv:2605.05575 (v1),
   https://arxiv.org/abs/2605.05575. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.InvariantSet
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrete-Time Nonlinear Control, Controlled Invariance, Control Barrier Functions, and MPC

Formalizes Section III of Tanmay Dokania and Yashwanth Kumar Nakka,
*Maximal Controlled Invariant-MPC: Enhancing Feasibility and Reducing Conservatism through
Terminal CBF Constraint in Safety-Critical Control* (`arXiv:2605.05575v1`):

1. **Discrete-time nonlinear control systems and flow (`flow`)**: state trajectories
   $\phi_f^\pi(t, \mathbf{x})$ under time-invariant discrete dynamics
   $\mathbf{x}_{t+1} = f(\mathbf{x}_t, \mathbf{u}_t)$, semigroup shift and causal congruence
   properties, and exact agreement with `Dynamics.stateRollout`.
2. **Controlled invariant sets (`IsControlledInvariant`)**: Definition 1,
   equivalence with `Dynamics.IsControlInvariantSet`, and construction of infinite-horizon and
   finite-horizon admissible control policies keeping the flow inside any controlled invariant set.
3. **Discrete-time control barrier functions (`cbfDiff`, `IsDiscreteCBF`)**: Definition 2, safe
set $\mathcal{X}_{\mathrm{safe}}$ (`safeSet`), unsafe avoid set
   $\mathcal{X}_{\mathrm{avoid}}$ (`avoidSet`), proof that the $0$-superlevel set
   $\mathcal{X}_{\mathrm{safe}}$ of any discrete-time CBF is controlled invariant, and the
   compatibility condition $h(\mathbf{x}) \ge 0 \implies d(\mathbf{x}) \ge 0$ together with its
   equivalence to
   $\mathcal{X}_{\mathrm{safe}} \subseteq \mathcal{X} \setminus \mathcal{X}_{\mathrm{avoid}}$.
4. **Maximal controlled invariant subsets (`maximalControlledInvariantSubset`, `maximalSafeSet`)**:
   Definition 3, proof that the maximal controlled invariant subset
   $\mathcal{P}_2 \subseteq \mathcal{P}_1$ is itself controlled invariant and is the greatest
   controlled invariant subset of $\mathcal{P}_1$, and proof that
   $\mathcal{X}_{\mathrm{safe}} \subseteq \mathcal{X}_{\mathrm{safe}}^*$.
5. **Baseline MPC problem formulations**: finite-horizon cost
   functionals and feasibility predicates for vanilla MPC (Problem 1),
   NMPC-DCBF with slack variables (Problem 2), and two-step quasi-CBF
   DTCBF-MPC (Problem 3).

## Main declarations

- `Papers.arxiv_2605_05575.flow`, `Papers.arxiv_2605_05575.flow_eq_stateRollout`,
  `Papers.arxiv_2605_05575.flow_add`, `Papers.arxiv_2605_05575.flow_congr`.
- `Papers.arxiv_2605_05575.IsControlledInvariant`,
  `Papers.arxiv_2605_05575.isControlledInvariant_iff_isControlInvariantSet`,
  `Papers.arxiv_2605_05575.IsControlledInvariant.exists_infinite_policy`,
  `Papers.arxiv_2605_05575.IsControlledInvariant.exists_finite_policy`.
- `Papers.arxiv_2605_05575.safeSet`, `Papers.arxiv_2605_05575.avoidSet`,
  `Papers.arxiv_2605_05575.cbfDiff`, `Papers.arxiv_2605_05575.IsDiscreteCBF`,
  `Papers.arxiv_2605_05575.IsDiscreteCBF.isControlledInvariant_safeSet`,
  `Papers.arxiv_2605_05575.IsCompatibleCBF`,
  `Papers.arxiv_2605_05575.safeSet_subset_diff_avoidSet_iff`.
- `Papers.arxiv_2605_05575.maximalControlledInvariantSubset`,
  `Papers.arxiv_2605_05575.isControlledInvariant_maximalControlledInvariantSubset`,
  `Papers.arxiv_2605_05575.subset_maximalControlledInvariantSubset_of_isControlledInvariant`,
  `Papers.arxiv_2605_05575.isGreatest_maximalControlledInvariantSubset`,
  `Papers.arxiv_2605_05575.maximalSafeSet`,
  `Papers.arxiv_2605_05575.safeSet_subset_maximalSafeSet`.
- `Papers.arxiv_2605_05575.mpcObjective`, `Papers.arxiv_2605_05575.IsVanillaMPCFeasible`,
  `Papers.arxiv_2605_05575.nmpcDCBFObjective`, `Papers.arxiv_2605_05575.IsNMPCDCBFFeasible`,
  `Papers.arxiv_2605_05575.IsDTCBFMPCFeasible`.

## Source correspondence

In `main.tex` (`arXiv:2605.05575v1`):
- `\label{eq:dis_dynamics}` and Eq. (2) (lines 158–168): `flow`, `flow_zero`, `flow_succ`,
  `flow_eq_stateRollout`, `flow_add`, `flow_congr`.
- `\label{def:cnt-inv}` and lines 182–188: `IsControlledInvariant`,
  `isControlledInvariant_iff_isControlInvariantSet`,
  `IsControlledInvariant.exists_infinite_policy`, `IsControlledInvariant.exists_finite_policy`.
- `\label{def:cbf}`, Eqs. (4)–(6), `\label{eq:CBFtoDC}` (lines 190–228): `safeSet`, `avoidSet`,
  `cbfDiff`, `IsDiscreteCBF`, `IsDiscreteCBF.isControlledInvariant_safeSet`, `IsCompatibleCBF`,
  `safeSet_subset_diff_avoidSet_iff`.
- `\label{def:mcnt-inv}` and lines 233–253: `maximalControlledInvariantSubset`,
  `isControlledInvariant_maximalControlledInvariantSubset`,
  `subset_maximalControlledInvariantSubset_of_isControlledInvariant`,
  `isGreatest_maximalControlledInvariantSubset`, `maximalSafeSet`,
  `safeSet_subset_maximalSafeSet`.
- `\label{prob:mpc-vanilla}`, `\label{prob:dtcbf-mpc}` (lines 263–330):
  `mpcObjective`, `IsVanillaMPCFeasible`, `nmpcDCBFObjective`, `IsNMPCDCBFFeasible`,
  `IsDTCBFMPCFeasible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Dynamics

/-- State rollout of a time-varying discrete-time control system `f : ℕ → X → U → X`
from initial state `x : X` under input sequence `π : ℕ → U`. -/
def stateRollout {X U : Type*} (f : ℕ → X → U → X) (x : X) (π : ℕ → U) : ℕ → X
  | 0 => x
  | t + 1 => f t (stateRollout f x π t) (π t)

@[simp]
theorem stateRollout_succ {X U : Type*} (f : ℕ → X → U → X) (x : X) (π : ℕ → U) (t : ℕ) :
    stateRollout f x π (t + 1) = f t (stateRollout f x π t) (π t) := rfl

end Dynamics

namespace Papers.arxiv_2605_05575

/-! ### Section III.A: Discrete-time nonlinear control system and flow -/

section DiscreteFlow
variable {X U : Type*}

/-- Discrete-time state flow $\phi_f^\pi(t, x)$ under dynamics $f : X \to U \to X$ and control
trajectory $\pi : \mathbb{N} \to U$, satisfying $\phi_f^\pi(0, x) = x$ and
$\phi_f^\pi(t + 1, x) = f(\phi_f^\pi(t, x), \pi(t))$. -/
def flow (f : X → U → X) (π : ℕ → U) : ℕ → X → X
  | 0, x => x
  | t + 1, x => f (flow f π t x) (π t)

/-- Definitional characterization of `flow`. -/
theorem flow_def (f : X → U → X) (π : ℕ → U) (t : ℕ) (x : X) :
    flow f π t x = Dynamics.stateRollout (fun _ ↦ f) x π t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [flow, Dynamics.stateRollout_succ, ih]

/-- Exact bridge identifying `flow` with `Dynamics.stateRollout` for time-invariant dynamics. -/
theorem flow_eq_stateRollout (f : X → U → X) (π : ℕ → U) (t : ℕ) (x : X) :
    flow f π t x = Dynamics.stateRollout (fun _ ↦ f) x π t :=
  flow_def f π t x

@[simp, grind =]
lemma flow_zero (f : X → U → X) (π : ℕ → U) (x : X) :
    flow f π 0 x = x := rfl

@[simp, grind =]
lemma flow_succ (f : X → U → X) (π : ℕ → U) (t : ℕ) (x : X) :
    flow f π (t + 1) x = f (flow f π t x) (π t) := rfl

/-- Semigroup time-addition property of `flow`:
$\phi_f^\pi(m + n, x) = \phi_f^{\pi(m + \cdot)}(n, \phi_f^\pi(m, x))$. -/
theorem flow_add (f : X → U → X) (π : ℕ → U) (m n : ℕ) (x : X) :
    flow f π (m + n) x = flow f (fun k ↦ π (m + k)) n (flow f π m x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc, flow_succ, flow_succ, ih]

/-- One-step shift property of `flow`:
$\phi_f^\pi(t + 1, x) = \phi_f^{\pi(\cdot + 1)}(t, f(x, \pi(0)))$. -/
theorem flow_succ_eq_shift (f : X → U → X) (π : ℕ → U) (t : ℕ) (x : X) :
    flow f π (t + 1) x = flow f (fun k ↦ π (k + 1)) t (f x (π 0)) := by
  simpa [Nat.add_comm] using flow_add f π 1 t x

/-- Strict causality of `flow`: the state at step $t$ depends only on $\pi(k)$ for $k < t$. -/
theorem flow_congr {f : X → U → X} {π₁ π₂ : ℕ → U} {t : ℕ} {x : X}
    (hπ : ∀ k < t, π₁ k = π₂ k) :
    flow f π₁ t x = flow f π₂ t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [flow_succ]
    rw [ih (fun k hk ↦ hπ k (Nat.lt_succ_of_lt hk)), hπ t (Nat.lt_succ_self t)]

end DiscreteFlow

/-! ### Section III.B: Controlled invariance and discrete-time control barrier functions -/

section ControlledInvariance
variable {X U : Type*}

/-- A subset $\mathcal{P} \subseteq \mathcal{X}$ is *controlled invariant* under dynamics
$f : X \to U \to X$, state space $\mathcal{X}$, and admissible control set $\mathcal{U}$ if
$\mathcal{P} \subseteq \mathcal{X}$ and for every $x \in \mathcal{P}$ there exists
$u \in \mathcal{U}$ such that $f(x, u) \in \mathcal{P}$. -/
def IsControlledInvariant (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (P : Set X) : Prop :=
  P ⊆ 𝕏 ∧ ∀ x ∈ P, ∃ u ∈ 𝕌, f x u ∈ P

/-- Definitional characterization of `IsControlledInvariant`. -/
theorem isControlledInvariant_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (P : Set X) :
    IsControlledInvariant f 𝕏 𝕌 P = (P ⊆ 𝕏 ∧ ∀ x ∈ P, ∃ u ∈ 𝕌, f x u ∈ P) := rfl

@[simp, grind =]
lemma isControlledInvariant_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {P : Set X} :
    IsControlledInvariant f 𝕏 𝕌 P ↔ P ⊆ 𝕏 ∧ ∀ x ∈ P, ∃ u ∈ 𝕌, f x u ∈ P := Iff.rfl

/-- Equivalence between `IsControlledInvariant` and `Dynamics.IsControlInvariantSet`. -/
theorem isControlledInvariant_iff_isControlInvariantSet
    (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (P : Set X) :
    IsControlledInvariant f 𝕏 𝕌 P ↔ Dynamics.IsControlInvariantSet f 𝕏 𝕌 P :=
  Iff.rfl

/-- From any state $x \in \mathcal{P}$ in a controlled invariant set $\mathcal{P}$, one can
construct an infinite-horizon admissible control policy $\pi : \mathbb{N} \to U$ such that
$\pi(t) \in \mathcal{U}$ and $\phi_f^\pi(t, x) \in \mathcal{P}$ for all $t \in \mathbb{N}$. -/
theorem IsControlledInvariant.exists_infinite_policy
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {P : Set X}
    (hinv : IsControlledInvariant f 𝕏 𝕌 P) {x : X} (hx : x ∈ P) :
    ∃ π : ℕ → U, (∀ t, π t ∈ 𝕌) ∧ ∀ t, flow f π t x ∈ P := by
  classical
  choose u hu hfu using hinv.2
  let seq : ℕ → {z : X // z ∈ P} := fun t ↦
    Nat.rec ⟨x, hx⟩ (fun _ z ↦ ⟨f z.1 (u z.1 z.2), hfu z.1 z.2⟩) t
  let π : ℕ → U := fun t ↦ u (seq t).1 (seq t).2
  have hflow : ∀ t, flow f π t x = (seq t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simp only [flow_succ, ih, π, seq]
  refine ⟨π, fun t ↦ hu (seq t).1 (seq t).2, fun t ↦ ?_⟩
  rw [hflow t]
  exact (seq t).2

/-- Finite-horizon corollary: from any state $x \in \mathcal{P}$ in a controlled invariant set
$\mathcal{P}$, for any horizon $N \in \mathbb{N}$ there exists $\pi : \mathbb{N} \to U$ such that
$\pi(k) \in \mathcal{U}$ for all $k < N$ and $\phi_f^\pi(k, x) \in \mathcal{P}$ for all
$k \le N$. -/
theorem IsControlledInvariant.exists_finite_policy
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {P : Set X}
    (hinv : IsControlledInvariant f 𝕏 𝕌 P) (N : ℕ) {x : X} (hx : x ∈ P) :
    ∃ π : ℕ → U, (∀ k < N, π k ∈ 𝕌) ∧ ∀ k ≤ N, flow f π k x ∈ P := by
  rcases hinv.exists_infinite_policy hx with ⟨π, hπU, hπP⟩
  exact ⟨π, fun k _ ↦ hπU k, fun k _ ↦ hπP k⟩

/-- The known safe set
$\mathcal{X}_{\mathrm{safe}} \coloneqq \{x \in \mathcal{X} \mid h(x) \ge 0\}$,
defined as the $0$-superlevel set of $h : X \to \mathbb{R}$ within $\mathcal{X}$. -/
def safeSet (𝕏 : Set X) (h : X → ℝ) : Set X :=
  {x ∈ 𝕏 | 0 ≤ h x}

/-- Definitional characterization of `safeSet`. -/
theorem safeSet_def (𝕏 : Set X) (h : X → ℝ) :
    safeSet 𝕏 h = {x ∈ 𝕏 | 0 ≤ h x} := rfl

@[simp, grind =]
lemma mem_safeSet_iff {𝕏 : Set X} {h : X → ℝ} {x : X} :
    x ∈ safeSet 𝕏 h ↔ x ∈ 𝕏 ∧ 0 ≤ h x := Iff.rfl

/-- Every state in `safeSet 𝕏 h` belongs to the state space `𝕏`. -/
theorem safeSet_subset (𝕏 : Set X) (h : X → ℝ) :
    safeSet 𝕏 h ⊆ 𝕏 :=
  fun _ hx ↦ hx.1

/-- The known unsafe (avoid) set
$\mathcal{X}_{\mathrm{avoid}} \coloneqq \{x \in \mathcal{X} \mid d(x) < 0\}$, defined as the
strict $0$-sublevel set of the signed distance function $d : X \to \mathbb{R}$ within
$\mathcal{X}$. -/
def avoidSet (𝕏 : Set X) (d : X → ℝ) : Set X :=
  {x ∈ 𝕏 | d x < 0}

/-- Definitional characterization of `avoidSet`. -/
theorem avoidSet_def (𝕏 : Set X) (d : X → ℝ) :
    avoidSet 𝕏 d = {x ∈ 𝕏 | d x < 0} := rfl

@[simp, grind =]
lemma mem_avoidSet_iff {𝕏 : Set X} {d : X → ℝ} {x : X} :
    x ∈ avoidSet 𝕏 d ↔ x ∈ 𝕏 ∧ d x < 0 := Iff.rfl

/-- Membership in $\mathcal{X} \setminus \mathcal{X}_{\mathrm{avoid}}$ is equivalent to
$x \in \mathcal{X}$ and $d(x) \ge 0$. -/
lemma mem_diff_avoidSet_iff {𝕏 : Set X} {d : X → ℝ} {x : X} :
    x ∈ 𝕏 \ avoidSet 𝕏 d ↔ x ∈ 𝕏 ∧ 0 ≤ d x := by
  simp only [Set.mem_sdiff, mem_avoidSet_iff, not_and, not_lt]
  exact ⟨fun ⟨hx, hd⟩ ↦ ⟨hx, hd hx⟩, fun ⟨hx, hd⟩ ↦ ⟨hx, fun _ ↦ hd⟩⟩

/-- Discrete-time barrier difference
$\Delta h(x, u) \coloneqq h(f(x, u)) - h(x)$ along dynamics $f : X \to U \to X$. -/
def cbfDiff (f : X → U → X) (h : X → ℝ) (x : X) (u : U) : ℝ :=
  h (f x u) - h x

/-- Definitional characterization of `cbfDiff`. -/
theorem cbfDiff_def (f : X → U → X) (h : X → ℝ) (x : X) (u : U) :
    cbfDiff f h x u = h (f x u) - h x := rfl

@[simp, grind =]
lemma cbfDiff_apply (f : X → U → X) (h : X → ℝ) (x : X) (u : U) :
    cbfDiff f h x u = h (f x u) - h x := rfl

/-- A function $h : X \to \mathbb{R}$ is a *discrete-time control barrier function (CBF)* on its
$0$-superlevel set $\mathcal{X}_{\mathrm{safe}} \subseteq \mathcal{X}$ for the dynamics $f$ and
admissible control set $\mathcal{U}$ if for every $x \in \mathcal{X}_{\mathrm{safe}}$ there exist
$\gamma \in (0, 1]$ and $u \in \mathcal{U}$ such that $f(x, u) \in \mathcal{X}$ and
$\Delta h(x, u) \ge -\gamma h(x)$. -/
def IsDiscreteCBF (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h : X → ℝ) : Prop :=
  ∀ x ∈ safeSet 𝕏 h, ∃ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ u ∈ 𝕌,
    f x u ∈ 𝕏 ∧ -γ * h x ≤ cbfDiff f h x u

/-- Definitional characterization of `IsDiscreteCBF`. -/
theorem isDiscreteCBF_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (h : X → ℝ) :
    IsDiscreteCBF f 𝕏 𝕌 h =
      (∀ x ∈ safeSet 𝕏 h, ∃ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ u ∈ 𝕌,
        f x u ∈ 𝕏 ∧ -γ * h x ≤ cbfDiff f h x u) := rfl

@[simp, grind =]
lemma isDiscreteCBF_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h : X → ℝ} :
    IsDiscreteCBF f 𝕏 𝕌 h ↔
      ∀ x ∈ safeSet 𝕏 h, ∃ γ ∈ Set.Ioc (0 : ℝ) 1, ∃ u ∈ 𝕌,
        f x u ∈ 𝕏 ∧ -γ * h x ≤ cbfDiff f h x u := Iff.rfl

/-- If $h$ satisfies $h(f(x, \pi_s(x))) \ge h(x)$ with $\pi_s(x) \in \mathcal{U}$ and
$f(x, \pi_s(x)) \in \mathcal{X}$ for all $x \in \mathcal{X}_{\mathrm{safe}}$, then $h$ is a
discrete-time control barrier function (witnessed by any $\gamma \in (0, 1]$, e.g. $\gamma = 1$). -/
theorem isDiscreteCBF_of_recovery_policy {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h : X → ℝ}
    (π_s : X → U) (hπU : ∀ x ∈ safeSet 𝕏 h, π_s x ∈ 𝕌)
    (hfX : ∀ x ∈ safeSet 𝕏 h, f x (π_s x) ∈ 𝕏)
    (hmono : ∀ x ∈ safeSet 𝕏 h, h x ≤ h (f x (π_s x))) :
    IsDiscreteCBF f 𝕏 𝕌 h := by
  intro x hx
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, π_s x, hπU x hx, hfX x hx, ?_⟩
  rw [cbfDiff_apply]
  have hx0 : 0 ≤ h x := hx.2
  have hle : h x ≤ h (f x (π_s x)) := hmono x hx
  linarith

/-- The safe set $\mathcal{X}_{\mathrm{safe}} = \{x \in \mathcal{X} \mid h(x) \ge 0\}$ associated
with any discrete-time control barrier function $h$ is a controlled invariant set. -/
theorem IsDiscreteCBF.isControlledInvariant_safeSet
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) :
    IsControlledInvariant f 𝕏 𝕌 (safeSet 𝕏 h) := by
  refine ⟨safeSet_subset 𝕏 h, fun x hx ↦ ?_⟩
  rcases hcbf x hx with ⟨γ, ⟨hγ0, hγ1⟩, u, hu, hfx, hdiff⟩
  rw [cbfDiff_apply] at hdiff
  have h1γ : 0 ≤ (1 - γ) * h x := mul_nonneg (by linarith) hx.2
  refine ⟨u, hu, hfx, ?_⟩
  linarith

/-- Compatibility (consistency) condition between a control barrier function $h$ and a signed
distance function $d$ on $\mathcal{X}$: for every $x \in \mathcal{X}$,
$h(x) \ge 0 \implies d(x) \ge 0$. -/
def IsCompatibleCBF (𝕏 : Set X) (h d : X → ℝ) : Prop :=
  ∀ x ∈ 𝕏, 0 ≤ h x → 0 ≤ d x

/-- Definitional characterization of `IsCompatibleCBF`. -/
theorem isCompatibleCBF_def (𝕏 : Set X) (h d : X → ℝ) :
    IsCompatibleCBF 𝕏 h d = (∀ x ∈ 𝕏, 0 ≤ h x → 0 ≤ d x) := rfl

@[simp, grind =]
lemma isCompatibleCBF_iff {𝕏 : Set X} {h d : X → ℝ} :
    IsCompatibleCBF 𝕏 h d ↔ ∀ x ∈ 𝕏, 0 ≤ h x → 0 ≤ d x := Iff.rfl

/-- The inclusion
$\mathcal{X}_{\mathrm{safe}} \subseteq \mathcal{X} \setminus \mathcal{X}_{\mathrm{avoid}}$
holds if and only if $h$ and $d$ satisfy the compatibility condition
$h(x) \ge 0 \implies d(x) \ge 0$ for all $x \in \mathcal{X}$. -/
theorem safeSet_subset_diff_avoidSet_iff (𝕏 : Set X) (h d : X → ℝ) :
    safeSet 𝕏 h ⊆ 𝕏 \ avoidSet 𝕏 d ↔ IsCompatibleCBF 𝕏 h d := by
  refine ⟨fun hsub x hx hhx ↦ ?_, fun hcomp x hx ↦ ?_⟩
  · exact (mem_diff_avoidSet_iff.mp (hsub ⟨hx, hhx⟩)).2
  · exact mem_diff_avoidSet_iff.mpr ⟨hx.1, hcomp x hx.1 hx.2⟩

end ControlledInvariance

/-! ### Section III.B: Maximal controlled invariant subset -/

section MaximalControlledInvariant
variable {X U : Type*}

/-- The *maximal controlled invariant subset* of $\mathcal{P}_1 \subseteq X$ under dynamics
$f : X \to U \to X$ and admissible control set $\mathcal{U}$:
$\mathcal{P}_2 = \{x \in \mathcal{P}_1 \mid \exists \pi : \mathbb{N} \to U,\
(\forall t,\ \pi(t) \in \mathcal{U}) \land (\forall t,\ \phi_f^\pi(t, x) \in \mathcal{P}_1)\}$. -/
def maximalControlledInvariantSubset (f : X → U → X) (𝕌 : Set U) (P₁ : Set X) : Set X :=
  {x ∈ P₁ | ∃ π : ℕ → U, (∀ t, π t ∈ 𝕌) ∧ ∀ t, flow f π t x ∈ P₁}

/-- Definitional characterization of `maximalControlledInvariantSubset`. -/
theorem maximalControlledInvariantSubset_def (f : X → U → X) (𝕌 : Set U) (P₁ : Set X) :
    maximalControlledInvariantSubset f 𝕌 P₁ =
      {x ∈ P₁ | ∃ π : ℕ → U, (∀ t, π t ∈ 𝕌) ∧ ∀ t, flow f π t x ∈ P₁} := rfl

@[simp, grind =]
lemma mem_maximalControlledInvariantSubset_iff
    {f : X → U → X} {𝕌 : Set U} {P₁ : Set X} {x : X} :
    x ∈ maximalControlledInvariantSubset f 𝕌 P₁ ↔
      x ∈ P₁ ∧ ∃ π : ℕ → U, (∀ t, π t ∈ 𝕌) ∧ ∀ t, flow f π t x ∈ P₁ := Iff.rfl

/-- Since $\phi_f^\pi(0, x) = x$, a state $x$ belongs to
`maximalControlledInvariantSubset f 𝕌 P₁` if and only if there exists an admissible
infinite-horizon policy $\pi$ keeping $\phi_f^\pi(t, x) \in \mathcal{P}_1$ for all
$t \in \mathbb{N}$. -/
theorem mem_maximalControlledInvariantSubset_iff_exists_policy
    {f : X → U → X} {𝕌 : Set U} {P₁ : Set X} {x : X} :
    x ∈ maximalControlledInvariantSubset f 𝕌 P₁ ↔
      ∃ π : ℕ → U, (∀ t, π t ∈ 𝕌) ∧ ∀ t, flow f π t x ∈ P₁ := by
  refine ⟨fun h ↦ h.2, fun ⟨π, hπU, hπP⟩ ↦ ⟨?_, π, hπU, hπP⟩⟩
  simpa using hπP 0

/-- The maximal controlled invariant subset of $\mathcal{P}_1$ is contained in $\mathcal{P}_1$. -/
theorem maximalControlledInvariantSubset_subset (f : X → U → X) (𝕌 : Set U) (P₁ : Set X) :
    maximalControlledInvariantSubset f 𝕌 P₁ ⊆ P₁ :=
  fun _ hx ↦ hx.1

/-- Monotonicity of `maximalControlledInvariantSubset` with respect to $\mathcal{P}_1$. -/
theorem maximalControlledInvariantSubset_mono {f : X → U → X} {𝕌 : Set U} {P₁ P₂ : Set X}
    (hsub : P₁ ⊆ P₂) :
    maximalControlledInvariantSubset f 𝕌 P₁ ⊆ maximalControlledInvariantSubset f 𝕌 P₂ :=
  fun _ ⟨hx, π, hπU, hπP⟩ ↦ ⟨hsub hx, π, hπU, fun t ↦ hsub (hπP t)⟩

/-- If $\mathcal{P}_1 \subseteq \mathcal{X}$, then `maximalControlledInvariantSubset f 𝕌 P₁` is
a controlled invariant set in $\mathcal{X}$. -/
theorem isControlledInvariant_maximalControlledInvariantSubset
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {P₁ : Set X} (hP : P₁ ⊆ 𝕏) :
    IsControlledInvariant f 𝕏 𝕌 (maximalControlledInvariantSubset f 𝕌 P₁) := by
  refine ⟨(maximalControlledInvariantSubset_subset f 𝕌 P₁).trans hP, fun x ⟨_, π, hπU, hπP⟩ ↦ ?_⟩
  refine ⟨π 0, hπU 0, ?_, fun t ↦ π (t + 1), fun t ↦ hπU (t + 1), fun t ↦ ?_⟩
  · simpa [flow_succ] using hπP 1
  · rw [← flow_succ_eq_shift]
    exact hπP (t + 1)

/-- Every controlled invariant set $\mathcal{P} \subseteq \mathcal{P}_1$ is contained in
`maximalControlledInvariantSubset f 𝕌 P₁`. -/
theorem subset_maximalControlledInvariantSubset_of_isControlledInvariant
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {P P₁ : Set X}
    (hinv : IsControlledInvariant f 𝕏 𝕌 P) (hsub : P ⊆ P₁) :
    P ⊆ maximalControlledInvariantSubset f 𝕌 P₁ := by
  intro x hx
  rcases hinv.exists_infinite_policy hx with ⟨π, hπU, hπP⟩
  exact ⟨hsub hx, π, hπU, fun t ↦ hsub (hπP t)⟩

/-- For $\mathcal{P}_1 \subseteq \mathcal{X}$, `maximalControlledInvariantSubset f 𝕌 P₁` is the
greatest controlled invariant subset of $\mathcal{P}_1$. -/
theorem isGreatest_maximalControlledInvariantSubset
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {P₁ : Set X} (hP : P₁ ⊆ 𝕏) :
    IsGreatest {P : Set X | P ⊆ P₁ ∧ IsControlledInvariant f 𝕏 𝕌 P}
      (maximalControlledInvariantSubset f 𝕌 P₁) :=
  ⟨⟨maximalControlledInvariantSubset_subset f 𝕌 P₁,
    isControlledInvariant_maximalControlledInvariantSubset hP⟩,
    fun _ ⟨hsub, hinv⟩ ↦ subset_maximalControlledInvariantSubset_of_isControlledInvariant hinv hsub⟩

/-- The maximal controlled invariant safe subset
$\mathcal{X}_{\mathrm{safe}}^* \coloneqq
\mathrm{MCI}(\mathcal{X} \setminus \mathcal{X}_{\mathrm{avoid}})$
of the obstacle-free region $\mathcal{X} \setminus \mathcal{X}_{\mathrm{avoid}}$. -/
def maximalSafeSet (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (d : X → ℝ) : Set X :=
  maximalControlledInvariantSubset f 𝕌 (𝕏 \ avoidSet 𝕏 d)

/-- Definitional characterization of `maximalSafeSet`. -/
theorem maximalSafeSet_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (d : X → ℝ) :
    maximalSafeSet f 𝕏 𝕌 d = maximalControlledInvariantSubset f 𝕌 (𝕏 \ avoidSet 𝕏 d) := rfl

@[simp, grind =]
lemma mem_maximalSafeSet_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {d : X → ℝ} {x : X} :
    x ∈ maximalSafeSet f 𝕏 𝕌 d ↔
      (x ∈ 𝕏 ∧ 0 ≤ d x) ∧
        ∃ π : ℕ → U, (∀ t, π t ∈ 𝕌) ∧ ∀ t, flow f π t x ∈ 𝕏 ∧ 0 ≤ d (flow f π t x) := by
  simp only [maximalSafeSet, mem_maximalControlledInvariantSubset_iff, mem_diff_avoidSet_iff]

/-- Under a discrete-time CBF $h$ that is compatible with the signed distance function $d$, the
known safe set $\mathcal{X}_{\mathrm{safe}}$ is contained in the maximal controlled invariant safe
set $\mathcal{X}_{\mathrm{safe}}^*$:
$\mathcal{X}_{\mathrm{safe}} \subseteq \mathcal{X}_{\mathrm{safe}}^*$. -/
theorem safeSet_subset_maximalSafeSet
    {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {h d : X → ℝ}
    (hcbf : IsDiscreteCBF f 𝕏 𝕌 h) (hcomp : IsCompatibleCBF 𝕏 h d) :
    safeSet 𝕏 h ⊆ maximalSafeSet f 𝕏 𝕌 d :=
  subset_maximalControlledInvariantSubset_of_isControlledInvariant
    hcbf.isControlledInvariant_safeSet ((safeSet_subset_diff_avoidSet_iff 𝕏 h d).mpr hcomp)

end MaximalControlledInvariant

/-! ### Section III.C: Overview of baseline MPC-CBF formulations -/

section BaselineMPCFormulations
variable {X U : Type*}

/-- Finite-horizon MPC objective cost
$p(\phi_f^\pi(N, x_t)) + \sum_{k=0}^{N-1} q(\phi_f^\pi(k, x_t), \pi(k))$
with terminal cost $p : X \to \mathbb{R}$, stage cost $q : X \to U \to \mathbb{R}$, and
horizon $N$. -/
def mpcObjective (f : X → U → X) (p : X → ℝ) (q : X → U → ℝ) (N : ℕ)
    (x_t : X) (π : ℕ → U) : ℝ :=
  p (flow f π N x_t) + ∑ k ∈ Finset.range N, q (flow f π k x_t) (π k)

/-- Definitional characterization of `mpcObjective`. -/
theorem mpcObjective_def (f : X → U → X) (p : X → ℝ) (q : X → U → ℝ) (N : ℕ)
    (x_t : X) (π : ℕ → U) :
    mpcObjective f p q N x_t π =
      p (flow f π N x_t) + ∑ k ∈ Finset.range N, q (flow f π k x_t) (π k) := rfl

/-- Feasibility of a control trajectory $\pi : \mathbb{N} \to U$ for the vanilla finite-horizon
MPC problem (Problem 1) with state set $\mathcal{X}$, control set $\mathcal{U}$, terminal set
$\mathcal{X}_f$, and horizon $N$. -/
def IsVanillaMPCFeasible (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (N : ℕ) (x_t : X) (π : ℕ → U) : Prop :=
  (∀ k < N, flow f π k x_t ∈ 𝕏 ∧ π k ∈ 𝕌) ∧ flow f π N x_t ∈ 𝕏_f

/-- Definitional characterization of `IsVanillaMPCFeasible`. -/
theorem isVanillaMPCFeasible_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (N : ℕ) (x_t : X) (π : ℕ → U) :
    IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π =
      ((∀ k < N, flow f π k x_t ∈ 𝕏 ∧ π k ∈ 𝕌) ∧ flow f π N x_t ∈ 𝕏_f) := rfl

@[simp, grind =]
lemma isVanillaMPCFeasible_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {𝕏_f : Set X}
    {N : ℕ} {x_t : X} {π : ℕ → U} :
    IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ↔
      (∀ k < N, flow f π k x_t ∈ 𝕏 ∧ π k ∈ 𝕌) ∧ flow f π N x_t ∈ 𝕏_f := Iff.rfl

/-- Objective cost of NMPC-DCBF (Problem 2) with terminal Lyapunov weight $\beta$, terminal
function $V : X \to \mathbb{R}$, stage cost $q : X \to U \to \mathbb{R}$, slack penalty
$\psi : \mathbb{R} \to \mathbb{R}$, and slack trajectory $\omega : \mathbb{N} \to \mathbb{R}$. -/
def nmpcDCBFObjective (f : X → U → X) (β : ℝ) (V : X → ℝ) (q : X → U → ℝ) (ψ : ℝ → ℝ)
    (N M_cbf : ℕ) (x_t : X) (π : ℕ → U) (ω : ℕ → ℝ) : ℝ :=
  β * V (flow f π N x_t) +
    ∑ k ∈ Finset.range N, q (flow f π k x_t) (π k) +
    ∑ k ∈ Finset.range M_cbf, ψ (ω k)

/-- Definitional characterization of `nmpcDCBFObjective`. -/
theorem nmpcDCBFObjective_def (f : X → U → X) (β : ℝ) (V : X → ℝ) (q : X → U → ℝ) (ψ : ℝ → ℝ)
    (N M_cbf : ℕ) (x_t : X) (π : ℕ → U) (ω : ℕ → ℝ) :
    nmpcDCBFObjective f β V q ψ N M_cbf x_t π ω =
      β * V (flow f π N x_t) +
        ∑ k ∈ Finset.range N, q (flow f π k x_t) (π k) +
        ∑ k ∈ Finset.range M_cbf, ψ (ω k) := rfl

/-- Feasibility of $(\pi, \omega)$ for NMPC-DCBF (Problem 2) with horizon $N$, CBF horizon
$M_{\mathrm{CBF}} \le N$, decay rates $\gamma : \mathbb{N} \to \mathbb{R}$, and slack variables
$\omega_k \ge 0$ satisfying
$h(\mathbf{x}_{t+k+1|t}) \ge \omega_k (1 - \gamma_k) h(\mathbf{x}_{t+k|t})$
for $k < M_{\mathrm{CBF}}$. -/
def IsNMPCDCBFFeasible (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (h : X → ℝ) (γ : ℕ → ℝ) (N M_cbf : ℕ) (x_t : X) (π : ℕ → U) (ω : ℕ → ℝ) : Prop :=
  IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
    ∀ k < M_cbf, 0 ≤ ω k ∧ ω k * (1 - γ k) * h (flow f π k x_t) ≤ h (flow f π (k + 1) x_t)

/-- Definitional characterization of `IsNMPCDCBFFeasible`. -/
theorem isNMPCDCBFFeasible_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (h : X → ℝ) (γ : ℕ → ℝ) (N M_cbf : ℕ) (x_t : X) (π : ℕ → U) (ω : ℕ → ℝ) :
    IsNMPCDCBFFeasible f 𝕏 𝕌 𝕏_f h γ N M_cbf x_t π ω =
      (IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
        ∀ k < M_cbf, 0 ≤ ω k ∧
          ω k * (1 - γ k) * h (flow f π k x_t) ≤ h (flow f π (k + 1) x_t)) := rfl

@[simp, grind =]
lemma isNMPCDCBFFeasible_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {𝕏_f : Set X}
    {h : X → ℝ} {γ : ℕ → ℝ} {N M_cbf : ℕ} {x_t : X} {π : ℕ → U} {ω : ℕ → ℝ} :
    IsNMPCDCBFFeasible f 𝕏 𝕌 𝕏_f h γ N M_cbf x_t π ω ↔
      IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
        ∀ k < M_cbf, 0 ≤ ω k ∧
          ω k * (1 - γ k) * h (flow f π k x_t) ≤ h (flow f π (k + 1) x_t) := Iff.rfl

/-- When the slack variables $\omega_k$ are set to $0$, the NMPC-DCBF barrier constraint reduces to
$h(\mathbf{x}_{t+k+1|t}) \ge 0$ for all $k < M_{\mathrm{CBF}}$. -/
theorem isNMPCDCBFFeasible_zero_slack_iff
    (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (h : X → ℝ) (γ : ℕ → ℝ) (N M_cbf : ℕ) (x_t : X) (π : ℕ → U) :
    IsNMPCDCBFFeasible f 𝕏 𝕌 𝕏_f h γ N M_cbf x_t π (fun _ ↦ 0) ↔
      IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
        ∀ k < M_cbf, 0 ≤ h (flow f π (k + 1) x_t) := by
  simp

/-- Feasibility of $\pi$ for DTCBF-MPC (Problem 3) with transient constraint function
$H : X \to \mathbb{R}$, two-step quasi-CBF $h_2 : X \to \mathbb{R}$, decay rate $\gamma_N$, and
horizon $N \ge 2$. -/
def IsDTCBFMPCFeasible (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (H h₂ : X → ℝ) (γ_N : ℝ) (N : ℕ) (x_t : X) (π : ℕ → U) : Prop :=
  IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
    (∀ k, 1 ≤ k → k + 2 ≤ N → 0 ≤ H (flow f π k x_t)) ∧
    0 ≤ h₂ (flow f π (N - 1) x_t) ∧
    (1 - γ_N) * h₂ (flow f π (N - 1) x_t) ≤ h₂ (flow f π N x_t)

/-- Definitional characterization of `IsDTCBFMPCFeasible`. -/
theorem isDTCBFMPCFeasible_def (f : X → U → X) (𝕏 : Set X) (𝕌 : Set U) (𝕏_f : Set X)
    (H h₂ : X → ℝ) (γ_N : ℝ) (N : ℕ) (x_t : X) (π : ℕ → U) :
    IsDTCBFMPCFeasible f 𝕏 𝕌 𝕏_f H h₂ γ_N N x_t π =
      (IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
        (∀ k, 1 ≤ k → k + 2 ≤ N → 0 ≤ H (flow f π k x_t)) ∧
        0 ≤ h₂ (flow f π (N - 1) x_t) ∧
        (1 - γ_N) * h₂ (flow f π (N - 1) x_t) ≤ h₂ (flow f π N x_t)) := rfl

@[simp, grind =]
lemma isDTCBFMPCFeasible_iff {f : X → U → X} {𝕏 : Set X} {𝕌 : Set U} {𝕏_f : Set X}
    {H h₂ : X → ℝ} {γ_N : ℝ} {N : ℕ} {x_t : X} {π : ℕ → U} :
    IsDTCBFMPCFeasible f 𝕏 𝕌 𝕏_f H h₂ γ_N N x_t π ↔
      IsVanillaMPCFeasible f 𝕏 𝕌 𝕏_f N x_t π ∧
        (∀ k, 1 ≤ k → k + 2 ≤ N → 0 ≤ H (flow f π k x_t)) ∧
        0 ≤ h₂ (flow f π (N - 1) x_t) ∧
        (1 - γ_N) * h₂ (flow f π (N - 1) x_t) ≤ h₂ (flow f π N x_t) := Iff.rfl

end BaselineMPCFormulations

end Papers.arxiv_2605_05575
