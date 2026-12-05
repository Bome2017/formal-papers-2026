module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Soleymani, Georgios Piliouras,
   "Multiplicative Optimism for Constant Regret in Games", arXiv:2609.21976 (v1),
   https://arxiv.org/abs/2609.21976v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21976.Update

import Mathlib.Tactic.Linarith

/-!
# Discrete-Time MORM Learning Trajectories

This module defines the recursive discrete-time trajectories for **Multiplicatively Optimistic
Regret Matching** (`MORM`) under standard Lean axioms and proves their one-step recurrences,
cumulative summation identities, and uniform centered-utility bounds:

- **Fixed-rate self-play (`selfPlayCumUtil`, `selfPlayCenteredUtil`, `selfPlayStrategy`)**:
  coupled $n$-player self-play in a fixed strategic-form game $u$.
- **Open-loop utility sequence (`openLoopCumUtil`, `openLoopCenteredUtil`, `openLoopStrategy`)**:
  single-player fixed-rate MORM against an arbitrary sequence of utility vectors
  $\vec{\nu}^{(1)}, \vec{\nu}^{(2)}, \ldots$, together with `selfPlay_eq_openLoop`.
- **Adaptive safeguarded learner (`safeguardCumUtil`, `safeguardCenteredUtil`, `safeguardEta`,
  `safeguardStrategy`, `safeguardExcess`)**: single-player MORM with adaptive learning-rate
  safeguard against a causal history-dependent adversary.
- **Coupled safeguarded self-play (`coupledSafeguardCumUtil`, `coupledSafeguardCenteredUtil`,
  `coupledSafeguardEta`, `coupledSafeguardStrategy`)**: coupled $n$-player safeguarded self-play
  in a fixed game $u$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21976v1`):
- Section 2: equations `\eqref{eq:centered}`, `\eqref{eq:cumulative}`,
  `\eqref{eq:explicit-rule}`, and Algorithm 1.
- Appendix E.1: equations `\eqref{eq:safeguard-rule}` and
  `\eqref{eq:safeguard-rate}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21976

open Finset

/-! ### Coupled Fixed-Rate MORM Self-Play -/

section SelfPlayTrajectory

/-- Recursive pair `(U_i^(k+1), u_i^(k))` for coupled fixed-rate MORM self-play, starting at
`k = 0` with `(U_i^(1), u_i^(0)) = (0, 0)`. -/
noncomputable def selfPlayPair (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) : ℕ → ∀ i, (A i → ℝ) × (A i → ℝ)
  | 0 => fun _ ↦ (0, 0)
  | k + 1 =>
      let prev := selfPlayPair c η u k
      let x : ∀ i, Convexity.StdSimplex ℝ (A i) :=
        fun i ↦ mormResponse c η (prev i).1 (prev i).2
      let ν : ∀ i, A i → ℝ := fun i ↦ actionPayoff u i x
      let uCurr : ∀ i, A i → ℝ := fun i ↦ centeredUtility (x i) (ν i)
      fun i ↦ ((prev i).1 + uCurr i, uCurr i)

/-- Cumulative centered utility $\vec{U}_i^{(t)}$ before round $t$ ($t \ge 1$) in fixed-rate MORM
self-play. -/
noncomputable def selfPlayCumUtil (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : A i → ℝ :=
  (selfPlayPair c η u (t - 1) i).1

/-- Centered utility $\vec{u}_i^{(t)}$ after round $t$ ($\vec{u}_i^{(0)} = \vec{0}$) in
fixed-rate MORM self-play. -/
noncomputable def selfPlayCenteredUtil (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : A i → ℝ :=
  (selfPlayPair c η u t i).2

/-- Mixed strategy $\vec{x}_i^{(t)}$ played on round $t \ge 1$ in fixed-rate MORM self-play. -/
noncomputable def selfPlayStrategy (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : Convexity.StdSimplex ℝ (A i) :=
  mormResponse c η (selfPlayCumUtil c η u t i) (selfPlayCenteredUtil c η u (t - 1) i)

/-- Definitional equation for `selfPlayStrategy`. -/
theorem selfPlayStrategy_def (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) :
    selfPlayStrategy c η u t i =
      mormResponse c η (selfPlayCumUtil c η u t i) (selfPlayCenteredUtil c η u (t - 1) i) := by
  rfl

/-- Initial cumulative utility $\vec{U}_i^{(1)} = \vec{0}$ in fixed-rate MORM self-play. -/
@[simp]
theorem selfPlayCumUtil_one (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    selfPlayCumUtil c η u 1 i = 0 := by
  rfl

/-- Initial centered utility $\vec{u}_i^{(0)} = \vec{0}$ in fixed-rate MORM self-play. -/
@[simp]
theorem selfPlayCenteredUtil_zero (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    selfPlayCenteredUtil c η u 0 i = 0 := by
  rfl

/-- Initial mixed strategy $\vec{x}_i^{(1)}$ is uniform (`Convexity.StdSimplex.barycenter`). -/
@[simp]
theorem selfPlayStrategy_one (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    selfPlayStrategy c η u 1 i = Convexity.StdSimplex.barycenter := by
  simp [selfPlayStrategy]

/-- Round-$t$ centered utility recurrence for $t \ge 1$ in fixed-rate MORM self-play. -/
theorem selfPlayCenteredUtil_eq {c η : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    selfPlayCenteredUtil c η u t i =
      centeredUtility (selfPlayStrategy c η u t i)
        (actionPayoff u i (selfPlayStrategy c η u t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rfl

/-- Round-$t$ cumulative utility recurrence $\vec{U}_i^{(t+1)} = \vec{U}_i^{(t)} + \vec{u}_i^{(t)}$
for $t \ge 1$ in fixed-rate MORM self-play. -/
theorem selfPlayCumUtil_succ {c η : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    selfPlayCumUtil c η u (t + 1) i =
      selfPlayCumUtil c η u t i + selfPlayCenteredUtil c η u t i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rfl

/-- Summation identity $\vec{U}_i^{(T+1)} = \sum_{t=1}^T \vec{u}_i^{(t)}$ in fixed-rate MORM
self-play. -/
theorem selfPlayCumUtil_eq_sum (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (T : ℕ) (i : ι) :
    selfPlayCumUtil c η u (T + 1) i =
      ∑ t ∈ Finset.Ico 1 (T + 1), selfPlayCenteredUtil c η u t i := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1), ← ih,
        selfPlayCumUtil_succ u (by omega : 1 ≤ T + 1)]

/-- Every centered utility vector in fixed-rate self-play has sup norm at most $1$ when game
payoffs lie in $[0, 1]$. -/
theorem norm_selfPlayCenteredUtil_le_one (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {u : ι → (∀ j, A j) → ℝ} (hu : ∀ j a, u j a ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) (i : ι) :
    ‖selfPlayCenteredUtil c η u t i‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [selfPlayCenteredUtil_eq u ht i]
    exact norm_centeredUtility_le_one _ fun a ↦ actionPayoff_mem_Icc hu i _ a

end SelfPlayTrajectory

/-! ### Open-Loop Fixed-Rate Trajectory -/

section OpenLoopTrajectory

/-- Open-loop fixed-rate MORM trajectory `(U^(k+1), u^(k))` against an arbitrary sequence of
utility vectors $\vec{\nu}^{(1)}, \vec{\nu}^{(2)}, \ldots$. -/
noncomputable def openLoopPair (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) : ℕ → (A → ℝ) × (A → ℝ)
  | 0 => (0, 0)
  | k + 1 =>
      let prev := openLoopPair c η ν k
      let x := mormResponse c η prev.1 prev.2
      let uCurr := centeredUtility x (ν (k + 1))
      (prev.1 + uCurr, uCurr)

/-- Open-loop cumulative centered utility $\vec{U}^{(t)}$ before round $t \ge 1$. -/
noncomputable def openLoopCumUtil (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) (t : ℕ) : A → ℝ :=
  (openLoopPair c η ν (t - 1)).1

/-- Open-loop centered utility $\vec{u}^{(t)}$ ($\vec{u}^{(0)} = \vec{0}$). -/
noncomputable def openLoopCenteredUtil (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) (t : ℕ) : A → ℝ :=
  (openLoopPair c η ν t).2

/-- Open-loop played mixed strategy $\vec{x}^{(t)}$ on round $t \ge 1$. -/
noncomputable def openLoopStrategy (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) (t : ℕ) : Convexity.StdSimplex ℝ A :=
  mormResponse c η (openLoopCumUtil c η ν t) (openLoopCenteredUtil c η ν (t - 1))

/-- Definitional equation for `openLoopStrategy`. -/
theorem openLoopStrategy_def (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) (t : ℕ) :
    openLoopStrategy c η ν t =
      mormResponse c η (openLoopCumUtil c η ν t) (openLoopCenteredUtil c η ν (t - 1)) := by
  rfl

/-- Open-loop initial cumulative utility $\vec{U}^{(1)} = \vec{0}$. -/
@[simp]
theorem openLoopCumUtil_one (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) :
    openLoopCumUtil c η ν 1 = 0 := by
  rfl

/-- Open-loop initial centered utility $\vec{u}^{(0)} = \vec{0}$. -/
@[simp]
theorem openLoopCenteredUtil_zero (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) :
    openLoopCenteredUtil c η ν 0 = 0 := by
  rfl

/-- Open-loop initial mixed strategy $\vec{x}^{(1)}$ is uniform. -/
@[simp]
theorem openLoopStrategy_one (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) :
    openLoopStrategy c η ν 1 = Convexity.StdSimplex.barycenter := by
  simp [openLoopStrategy]

/-- Open-loop centered utility recurrence for $t \ge 1$. -/
theorem openLoopCenteredUtil_eq (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    openLoopCenteredUtil c η ν t = centeredUtility (openLoopStrategy c η ν t) (ν t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rfl

/-- Open-loop cumulative utility recurrence $\vec{U}^{(t+1)} = \vec{U}^{(t)} + \vec{u}^{(t)}$
for $t \ge 1$. -/
theorem openLoopCumUtil_succ (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    openLoopCumUtil c η ν (t + 1) = openLoopCumUtil c η ν t + openLoopCenteredUtil c η ν t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rfl

/-- Summation identity $\vec{U}^{(T+1)} = \sum_{t=1}^T \vec{u}^{(t)}$ in open-loop MORM. -/
theorem openLoopCumUtil_eq_sum (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (ν : ℕ → A → ℝ) (T : ℕ) :
    openLoopCumUtil c η ν (T + 1) =
      ∑ t ∈ Finset.Ico 1 (T + 1), openLoopCenteredUtil c η ν t := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1), ← ih,
        openLoopCumUtil_succ c η ν (by omega : 1 ≤ T + 1)]

/-- Every centered utility vector in the open-loop trajectory has sup norm at most $1$ when
$\vec{\nu}^{(t)} \in [0, 1]^A$ for all $t \ge 1$. -/
theorem norm_openLoopCenteredUtil_le_one (c η : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    {ν : ℕ → A → ℝ} (hν : ∀ t, 1 ≤ t → ∀ a, ν t a ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ‖openLoopCenteredUtil c η ν t‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [openLoopCenteredUtil_eq c η ν ht]
    exact norm_centeredUtility_le_one _ (hν t ht)

/-- Identification of player $i$'s fixed-rate self-play trajectory with the open-loop trajectory
driven by $\vec{\nu}_i^{(t)} = \mathrm{actionPayoff}\,u\,i\,\vec{x}^{(t)}$. -/
theorem selfPlay_eq_openLoop (c η : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    let ν : ℕ → A i → ℝ := fun t ↦ actionPayoff u i (selfPlayStrategy c η u t)
    ∀ k,
      selfPlayCumUtil c η u (k + 1) i = openLoopCumUtil c η ν (k + 1) ∧
      selfPlayCenteredUtil c η u k i = openLoopCenteredUtil c η ν k ∧
      selfPlayStrategy c η u (k + 1) i = openLoopStrategy c η ν (k + 1) := by
  intro ν k
  induction k with
  | zero =>
      refine ⟨rfl, rfl, ?_⟩
      simp [selfPlayStrategy, openLoopStrategy]
  | succ k ih =>
      obtain ⟨ihU, ihu, ihx⟩ := ih
      have hu_eq : selfPlayCenteredUtil c η u (k + 1) i = openLoopCenteredUtil c η ν (k + 1) := by
        rw [selfPlayCenteredUtil_eq u (by omega : 1 ≤ k + 1) i,
          openLoopCenteredUtil_eq c η ν (by omega : 1 ≤ k + 1), ihx]
      have hU_eq : selfPlayCumUtil c η u (k + 2) i = openLoopCumUtil c η ν (k + 2) := by
        rw [selfPlayCumUtil_succ u (by omega : 1 ≤ k + 1) i,
          openLoopCumUtil_succ c η ν (by omega : 1 ≤ k + 1), ihU, hu_eq]
      refine ⟨hU_eq, hu_eq, ?_⟩
      simp only [selfPlayStrategy, openLoopStrategy, Nat.add_sub_cancel, hU_eq, hu_eq]

end OpenLoopTrajectory

/-! ### Adaptive Safeguarded Single-Player and Coupled Self-Play Trajectories -/

section SafeguardTrajectory

/-- Adaptive safeguarded single-player MORM state `(U^(k+1), u^(k), η^(k+1), [x^(1), ..., x^(k)])`
against a causal adaptive adversary `adv : List (Convexity.StdSimplex ℝ A) → A → ℝ`. -/
noncomputable def safeguardTrace (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) :
    ℕ → (A → ℝ) × (A → ℝ) × ℝ × List (Convexity.StdSimplex ℝ A)
  | 0 => (0, 0, η₁, [])
  | k + 1 =>
      let prev := safeguardTrace c η₁ adv k
      let UCurr := prev.1
      let uPrev := prev.2.1
      let ηCurr := prev.2.2.1
      let hist := prev.2.2.2
      let xCurr := mormResponse c ηCurr UCurr uPrev
      let hist' := hist ++ [xCurr]
      let νCurr := adv hist'
      let uCurr := centeredUtility xCurr νCurr
      let UNext := UCurr + uCurr
      let δCurr := max (potential c (ηCurr • UNext) - 4 * c) 0
      let ηNext := ηCurr / (1 + δCurr / c)
      (UNext, uCurr, ηNext, hist')

/-- History list recorded after `k` rounds of `safeguardTrace` has length `k`. -/
theorem safeguardTrace_hist_length (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (k : ℕ) :
    (safeguardTrace c η₁ adv k).2.2.2.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [safeguardTrace, ih]

/-- Cumulative centered utility $\vec{U}^{(t)}$ before round $t \ge 1$ under safeguarded MORM. -/
noncomputable def safeguardCumUtil (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) : A → ℝ :=
  (safeguardTrace c η₁ adv (t - 1)).1

/-- Centered utility $\vec{u}^{(t)}$ after round $t$ ($\vec{u}^{(0)} = \vec{0}$) under
safeguarded MORM. -/
noncomputable def safeguardCenteredUtil (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) : A → ℝ :=
  (safeguardTrace c η₁ adv t).2.1

/-- Adaptive learning rate $\eta^{(t)}$ used on round $t \ge 1$ under safeguarded MORM. -/
noncomputable def safeguardEta (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) : ℝ :=
  (safeguardTrace c η₁ adv (t - 1)).2.2.1

/-- Mixed strategy $\vec{x}^{(t)}$ played on round $t \ge 1$ under safeguarded MORM. -/
noncomputable def safeguardStrategy (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) : Convexity.StdSimplex ℝ A :=
  mormResponse c (safeguardEta c η₁ adv t) (safeguardCumUtil c η₁ adv t)
    (safeguardCenteredUtil c η₁ adv (t - 1))

/-- Definitional equation for `safeguardStrategy`. -/
theorem safeguardStrategy_def (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) :
    safeguardStrategy c η₁ adv t =
      mormResponse c (safeguardEta c η₁ adv t) (safeguardCumUtil c η₁ adv t)
        (safeguardCenteredUtil c η₁ adv (t - 1)) := by
  rfl

/-- Potential excess $\delta^{(t)} = [\Psi(\eta^{(t)} \vec{U}^{(t+1)}) - 4c]_+$ after round
$t \ge 1$. -/
noncomputable def safeguardExcess (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) : ℝ :=
  max (potential c (safeguardEta c η₁ adv t • safeguardCumUtil c η₁ adv (t + 1)) - 4 * c) 0

/-- Definitional equation for `safeguardExcess`. -/
theorem safeguardExcess_def (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (t : ℕ) :
    safeguardExcess c η₁ adv t =
      max (potential c (safeguardEta c η₁ adv t • safeguardCumUtil c η₁ adv (t + 1)) - 4 * c)
        0 := by
  rfl

/-- Initial cumulative utility $\vec{U}^{(1)} = \vec{0}$ for safeguarded MORM. -/
@[simp]
theorem safeguardCumUtil_one (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) :
    safeguardCumUtil c η₁ adv 1 = 0 := by
  rfl

/-- Initial centered utility $\vec{u}^{(0)} = \vec{0}$ for safeguarded MORM. -/
@[simp]
theorem safeguardCenteredUtil_zero (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) :
    safeguardCenteredUtil c η₁ adv 0 = 0 := by
  rfl

/-- Initial learning rate $\eta^{(1)} = \eta_1$ for safeguarded MORM. -/
@[simp]
theorem safeguardEta_one (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) :
    safeguardEta c η₁ adv 1 = η₁ := by
  rfl

/-- Initial strategy $\vec{x}^{(1)}$ under safeguarded MORM is uniform. -/
@[simp]
theorem safeguardStrategy_one (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) :
    safeguardStrategy c η₁ adv 1 = Convexity.StdSimplex.barycenter := by
  simp [safeguardStrategy]

/-- Step recurrence for `safeguardCumUtil`, `safeguardCenteredUtil`, `safeguardExcess`, and
`safeguardEta` at any round $t \ge 1$. -/
theorem safeguard_step_eq (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    safeguardCumUtil c η₁ adv (t + 1) =
        safeguardCumUtil c η₁ adv t + safeguardCenteredUtil c η₁ adv t ∧
      safeguardCenteredUtil c η₁ adv t =
        centeredUtility (safeguardStrategy c η₁ adv t)
          (adv ((safeguardTrace c η₁ adv (t - 1)).2.2.2 ++ [safeguardStrategy c η₁ adv t])) ∧
      safeguardEta c η₁ adv (t + 1) =
        safeguardEta c η₁ adv t / (1 + safeguardExcess c η₁ adv t / c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  refine ⟨rfl, rfl, ?_⟩
  simp [safeguardEta, safeguardExcess, safeguardCumUtil, safeguardTrace]

/-- Summation identity $\vec{U}^{(T+1)} = \sum_{t=1}^T \vec{u}^{(t)}$ under safeguarded MORM. -/
theorem safeguardCumUtil_eq_sum (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    (adv : List (Convexity.StdSimplex ℝ A) → A → ℝ) (T : ℕ) :
    safeguardCumUtil c η₁ adv (T + 1) =
      ∑ t ∈ Finset.Ico 1 (T + 1), safeguardCenteredUtil c η₁ adv t := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1), ← ih,
        (safeguard_step_eq c η₁ adv (by omega : 1 ≤ T + 1)).1]

/-- Sup-norm bound $\|\vec{u}^{(t)}\|_\infty \le 1$ under safeguarded MORM whenever the adaptive
adversary outputs utilities in $[0, 1]^A$ on nonempty histories. -/
theorem norm_safeguardCenteredUtil_le_one (c η₁ : ℝ) {A : Type*} [Fintype A] [Nonempty A]
    {adv : List (Convexity.StdSimplex ℝ A) → A → ℝ}
    (hadv : ∀ hist, hist ≠ [] → ∀ a, adv hist a ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ‖safeguardCenteredUtil c η₁ adv t‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [(safeguard_step_eq c η₁ adv ht).2.1]
    exact norm_centeredUtility_le_one _ (hadv _ (List.append_ne_nil_of_right_ne_nil _ (by simp)))

/-- Coupled $n$-player safeguarded self-play state `(U_i^(k+1), u_i^(k), η_i^(k+1))` in a fixed
game `u`. -/
noncomputable def coupledSafeguardPair (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) : ℕ → ∀ i, (A i → ℝ) × (A i → ℝ) × ℝ
  | 0 => fun _ ↦ (0, 0, η₁)
  | k + 1 =>
      let prev := coupledSafeguardPair c η₁ u k
      let x : ∀ i, Convexity.StdSimplex ℝ (A i) :=
        fun i ↦ mormResponse c (prev i).2.2 (prev i).1 (prev i).2.1
      let ν : ∀ i, A i → ℝ := fun i ↦ actionPayoff u i x
      let uCurr : ∀ i, A i → ℝ := fun i ↦ centeredUtility (x i) (ν i)
      let UNext : ∀ i, A i → ℝ := fun i ↦ (prev i).1 + uCurr i
      let δCurr (i : ι) : ℝ := max (potential c ((prev i).2.2 • UNext i) - 4 * c) 0
      fun i ↦ (UNext i, uCurr i, (prev i).2.2 / (1 + δCurr i / c))

/-- Cumulative centered utility $\vec{U}_i^{(t)}$ before round $t \ge 1$ in coupled safeguarded
self-play. -/
noncomputable def coupledSafeguardCumUtil (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : A i → ℝ :=
  (coupledSafeguardPair c η₁ u (t - 1) i).1

/-- Centered utility $\vec{u}_i^{(t)}$ ($\vec{u}_i^{(0)} = \vec{0}$) in coupled safeguarded
self-play. -/
noncomputable def coupledSafeguardCenteredUtil (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : A i → ℝ :=
  (coupledSafeguardPair c η₁ u t i).2.1

/-- Round-$t$ learning rate $\eta_i^{(t)}$ ($t \ge 1$) in coupled safeguarded self-play. -/
noncomputable def coupledSafeguardEta (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : ℝ :=
  (coupledSafeguardPair c η₁ u (t - 1) i).2.2

/-- Mixed strategy $\vec{x}_i^{(t)}$ ($t \ge 1$) in coupled safeguarded self-play. -/
noncomputable def coupledSafeguardStrategy (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) : Convexity.StdSimplex ℝ (A i) :=
  mormResponse c (coupledSafeguardEta c η₁ u t i) (coupledSafeguardCumUtil c η₁ u t i)
    (coupledSafeguardCenteredUtil c η₁ u (t - 1) i)

/-- Definitional equation for `coupledSafeguardStrategy`. -/
theorem coupledSafeguardStrategy_def (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (t : ℕ) (i : ι) :
    coupledSafeguardStrategy c η₁ u t i =
      mormResponse c (coupledSafeguardEta c η₁ u t i) (coupledSafeguardCumUtil c η₁ u t i)
        (coupledSafeguardCenteredUtil c η₁ u (t - 1) i) := by
  rfl

/-- Initial state identities at $t = 1$ in coupled safeguarded self-play. -/
@[simp]
theorem coupledSafeguardCumUtil_one (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    coupledSafeguardCumUtil c η₁ u 1 i = 0 := by
  rfl

/-- Initial centered utility $\vec{u}_i^{(0)} = \vec{0}$ in coupled safeguarded self-play. -/
@[simp]
theorem coupledSafeguardCenteredUtil_zero (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    coupledSafeguardCenteredUtil c η₁ u 0 i = 0 := by
  rfl

/-- Initial learning rate $\eta_i^{(1)} = \eta_1$ in coupled safeguarded self-play. -/
@[simp]
theorem coupledSafeguardEta_one (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (i : ι) :
    coupledSafeguardEta c η₁ u 1 i = η₁ := by
  rfl

/-- Step recurrence for coupled $n$-player safeguarded self-play at round $t \ge 1$. -/
theorem coupledSafeguard_step_eq (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : ι) :
    coupledSafeguardCumUtil c η₁ u (t + 1) i =
        coupledSafeguardCumUtil c η₁ u t i + coupledSafeguardCenteredUtil c η₁ u t i ∧
      coupledSafeguardCenteredUtil c η₁ u t i =
        centeredUtility (coupledSafeguardStrategy c η₁ u t i)
          (actionPayoff u i (coupledSafeguardStrategy c η₁ u t)) ∧
      coupledSafeguardEta c η₁ u (t + 1) i =
        coupledSafeguardEta c η₁ u t i /
          (1 + max (potential c (coupledSafeguardEta c η₁ u t i •
            coupledSafeguardCumUtil c η₁ u (t + 1) i) - 4 * c) 0 / c) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  exact ⟨rfl, rfl, rfl⟩

/-- Summation identity $\vec{U}_i^{(T+1)} = \sum_{t=1}^T \vec{u}_i^{(t)}$ in coupled safeguarded
self-play. -/
theorem coupledSafeguardCumUtil_eq_sum (c η₁ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (T : ℕ) (i : ι) :
    coupledSafeguardCumUtil c η₁ u (T + 1) i =
      ∑ t ∈ Finset.Ico 1 (T + 1), coupledSafeguardCenteredUtil c η₁ u t i := by
  induction T with
  | zero => simp
  | succ T ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ T + 1), ← ih,
        (coupledSafeguard_step_eq c η₁ u (by omega : 1 ≤ T + 1) i).1]

end SafeguardTrajectory

end Papers.arxiv_2609_21976
