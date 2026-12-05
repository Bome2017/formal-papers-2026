module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Songita Das, Gourab Ghatak, Chen Quan,
   Geethu Joseph, "Information Age-Controllability Trade-offs in Communication-Constrained
   Networks", arXiv:2605.28399 (v1), https://arxiv.org/abs/2605.28399. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.RunLength
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete-Time Control Dynamics, SINR Acknowledgments, and Block Controllability

This module formalizes Section II and Definition 1 of Songita Das, Gourab Ghatak, Chen Quan,
and Geethu Joseph, *Information Age-Controllability Trade-offs in Communication-Constrained
Networks* (`arXiv:2605.28399v1`).

## Main declarations

- `Papers.arxiv_2605_28399.stateStep`, `Papers.arxiv_2605_28399.stateTraj`,
  `Papers.arxiv_2605_28399.stateTraj_add`: discrete-time linear plant evolution
  `x(t + 1) = A x(t) + B u(t) + v(t)` and its multi-step expansion.
- `Papers.arxiv_2605_28399.sinr`, `Papers.arxiv_2605_28399.ackIndicator`,
  `Papers.arxiv_2605_28399.ackIndicator_sinr_true_iff`: instantaneous SINR `Υ(t)` and
  binary acknowledgment indicator `G(t)`.
- `Papers.arxiv_2605_28399.stateEstimate`,
  `Papers.arxiv_2605_28399.stateEstimate_eq_sum`: acknowledgment-driven state estimator `x̂(t)`
  over a block of `T` slots.
- `Papers.arxiv_2605_28399.controllabilityMatrix`,
  `Papers.arxiv_2605_28399.matrixMoorePenrose`,
  `Papers.arxiv_2605_28399.plannedControlInputs`,
  `Papers.arxiv_2605_28399.stateEstimate_plannedControlInputs_of_all_ack`: `v`-step
  controllability matrix `Ψ`, its Moore-Penrose pseudoinverse `Ψ†`, target-steering control
  sequence, and exact target-reaching theorem under `v` consecutive successful transmissions.
- `Papers.arxiv_2605_28399.blockAckWord`, `Papers.arxiv_2605_28399.IsBlockControllable`,
  `Papers.arxiv_2605_28399.isBlockControllable_iff_exists_run`,
  `Papers.arxiv_2605_28399.stateEstimate_reaches_target_of_isBlockControllable`,
  `Papers.arxiv_2605_28399.instControllableIndicator`,
  `Papers.arxiv_2605_28399.IsCumulativelyControllable`: block controllability via contiguous
  runs of length `v`, connection to target steering, instantaneous indicator `Õ_k`, and cumulative
  controllability `O_k`.
- `Papers.arxiv_2605_28399.doubleIntegratorA`,
  `Papers.arxiv_2605_28399.doubleIntegratorB`,
  `Papers.arxiv_2605_28399.surjective_mulVec_controllabilityMatrix_doubleIntegrator`: concrete
  2-dimensional controllable discrete-time linear plant witness (`v = 2`).

## Source correspondence

- `main.tex` (`arXiv:2605.28399v1`):
  - Section II, Eq. (1) — `stateStep`, `stateTraj`, `stateTraj_add`.
  - Section II.A, Eqs. (2)–(3) — `sinr`, `ackIndicator`,
    `ackIndicator_sinr_true_iff`.
  - Section II.B, Eq. (4) — `stateEstimate`, `stateEstimate_eq_sum`.
  - Section II.B, Eq. (5) — `controllabilityMatrix`, `matrixMoorePenrose`,
    `plannedControlVector`, `plannedControlInputs`,
    `stateEstimate_plannedControlInputs_of_all_ack`.
  - Section III, Definition 1 — `blockAckWord`, `IsBlockControllable`,
    `isBlockControllable_iff_exists_run`, `stateEstimate_reaches_target_of_isBlockControllable`.
  - Section III, Definition 5 footnote 2 & Section III.A (Eq. (10)) —
    `instControllableIndicator`, `IsCumulativelyControllable`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_28399

/-! ### Discrete-time linear dynamical system (`\eqref{1}`) -/

section LinearPlant

variable {n m : ℕ}

/-- One-step state transition `x(t + 1) = A x(t) + B u(t) + v(t)` of the discrete-time linear
control system. -/
def stateStep (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  A.mulVec x + B.mulVec u + v

/-- Defining equation for `stateStep`. -/
theorem stateStep_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    stateStep A B x u v = A.mulVec x + B.mulVec u + v := rfl

@[simp, grind =]
theorem stateStep_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) (i : Fin n) :
    stateStep A B x u v i = A.mulVec x i + B.mulVec u i + v i := rfl

/-- Multi-step state trajectory `x(t)` generated recursively from initial state `x₀`, control
sequence `u`, and process noise sequence `v`. -/
def stateTraj (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => stateStep A B (stateTraj A B x₀ u v t) (u t) (v t)

@[simp, grind =]
theorem stateTraj_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) :
    stateTraj A B x₀ u v 0 = x₀ := rfl

@[simp, grind =]
theorem stateTraj_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) (t : ℕ) :
    stateTraj A B x₀ u v (t + 1) =
      A.mulVec (stateTraj A B x₀ u v t) + B.mulVec (u t) + v t := rfl

/-- Closed-form `d`-step state evolution starting at slot `t₀`. -/
theorem stateTraj_add (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ) (t₀ d : ℕ) :
    stateTraj A B x₀ u v (t₀ + d) =
      (A ^ d).mulVec (stateTraj A B x₀ u v t₀) +
        ∑ τ ∈ Finset.range d,
          (A ^ (d - τ - 1)).mulVec (B.mulVec (u (t₀ + τ)) + v (t₀ + τ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd0 : d + 1 - d - 1 = 0 := by omega
    rw [← Nat.add_assoc, stateTraj_succ, ih, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← pow_succ', Finset.sum_range_succ, hd0,
      pow_zero, Matrix.one_mulVec, Matrix.mulVec_sum, add_assoc, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hlt : τ < d := Finset.mem_range.mp hτ
    have hexp : d + 1 - τ - 1 = (d - τ - 1) + 1 := by omega
    rw [Matrix.mulVec_mulVec, hexp, pow_succ']

end LinearPlant

/-! ### SINR and transmission acknowledgment indicator (`\eqref{eq:2}`, `\eqref{3}`) -/

section SINRAndAck

/-- Instantaneous SINR `Υ(t)` at the typical actuator given channel access state `access₀`,
transmit power `ξ`, fading power gain `powerGain₀ = |h₀(t)|²`, link distance `r₀`, path-loss
exponent `α`, noise power `N₀`, and aggregate interference power `interf`. -/
def sinr (access₀ : Bool) (ξ powerGain₀ r₀ α N₀ interf : ℝ) : ℝ :=
  ((if access₀ then (1 : ℝ) else 0) * ξ * powerGain₀ * r₀ ^ (-α)) / (N₀ + interf)

/-- Defining equation for `sinr`. -/
theorem sinr_def (access₀ : Bool) (ξ powerGain₀ r₀ α N₀ interf : ℝ) :
    sinr access₀ ξ powerGain₀ r₀ α N₀ interf =
      ((if access₀ then (1 : ℝ) else 0) * ξ * powerGain₀ * r₀ ^ (-α)) / (N₀ + interf) := rfl

@[simp, grind =]
theorem sinr_false (ξ powerGain₀ r₀ α N₀ interf : ℝ) :
    sinr false ξ powerGain₀ r₀ α N₀ interf = 0 := by
  simp [sinr_def]

@[simp, grind =]
theorem sinr_true (ξ powerGain₀ r₀ α N₀ interf : ℝ) :
    sinr true ξ powerGain₀ r₀ α N₀ interf =
      (ξ * powerGain₀ * r₀ ^ (-α)) / (N₀ + interf) := by
  simp [sinr_def]

/-- Binary transmission acknowledgment `G(t)` returned by the typical actuator when comparing
`𝕀₀(S_t) Υ(t)` against the decoding threshold `γ`. -/
def ackIndicator (access₀ : Bool) (upsilon γ : ℝ) : Bool :=
  decide ((if access₀ then (1 : ℝ) else 0) * upsilon > γ)

/-- Defining equation for `ackIndicator`. -/
theorem ackIndicator_def (access₀ : Bool) (upsilon γ : ℝ) :
    ackIndicator access₀ upsilon γ =
      decide ((if access₀ then (1 : ℝ) else 0) * upsilon > γ) := rfl

@[simp]
theorem ackIndicator_false_of_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (upsilon : ℝ) :
    ackIndicator false upsilon γ = false := by
  simp [ackIndicator_def, not_lt.mpr hγ]

@[simp, grind =]
theorem ackIndicator_true_eq_decide (upsilon γ : ℝ) :
    ackIndicator true upsilon γ = decide (upsilon > γ) := by
  simp [ackIndicator_def]

theorem ackIndicator_true_eq_true_iff (upsilon γ : ℝ) :
    ackIndicator true upsilon γ = true ↔ upsilon > γ := by
  simp [ackIndicator_def]

/-- Under positive noise-plus-interference power `N₀ + interf > 0`, transmission succeeds on an
accessed slot if and only if the received signal power exceeds `γ (N₀ + interf)`. -/
theorem ackIndicator_sinr_true_iff {ξ powerGain₀ r₀ α N₀ interf γ : ℝ}
    (hden : 0 < N₀ + interf) :
    ackIndicator true (sinr true ξ powerGain₀ r₀ α N₀ interf) γ = true ↔
      ξ * powerGain₀ * r₀ ^ (-α) > γ * (N₀ + interf) := by
  rw [ackIndicator_true_eq_true_iff, sinr_true, gt_iff_lt, lt_div_iff₀ hden]

end SINRAndAck

/-! ### State estimator, controllability matrix, and target steering (`\eqref{4}`, `\eqref{6}`) -/

section EstimatorAndControllability

variable {n m : ℕ}

/-- Controller state estimate `x̂(t₀ + d)` computed from the sensed block-start state `x_start`,
past acknowledgment indicators `G`, and transmitted control inputs `u`. -/
def stateEstimate (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_start : Fin n → ℝ) (G : ℕ → Bool) (u : ℕ → Fin m → ℝ) (t₀ : ℕ) : ℕ → Fin n → ℝ
  | 0 => x_start
  | d + 1 =>
    A.mulVec (stateEstimate A B x_start G u t₀ d) +
      (if G (t₀ + d) then (1 : ℝ) else 0) • B.mulVec (u (t₀ + d))

@[simp, grind =]
theorem stateEstimate_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_start : Fin n → ℝ) (G : ℕ → Bool) (u : ℕ → Fin m → ℝ) (t₀ : ℕ) :
    stateEstimate A B x_start G u t₀ 0 = x_start := rfl

@[simp, grind =]
theorem stateEstimate_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_start : Fin n → ℝ) (G : ℕ → Bool) (u : ℕ → Fin m → ℝ) (t₀ d : ℕ) :
    stateEstimate A B x_start G u t₀ (d + 1) =
      A.mulVec (stateEstimate A B x_start G u t₀ d) +
        (if G (t₀ + d) then (1 : ℝ) else 0) • B.mulVec (u (t₀ + d)) := rfl

/-- Closed-form sum expansion of the controller state estimate (`\eqref{4}` for `t₀ = k T` and
`t = k T + d`). -/
theorem stateEstimate_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x_start : Fin n → ℝ) (G : ℕ → Bool) (u : ℕ → Fin m → ℝ) (t₀ d : ℕ) :
    stateEstimate A B x_start G u t₀ d =
      (A ^ d).mulVec x_start +
        ∑ τ ∈ Finset.range d,
          (A ^ (d - τ - 1)).mulVec
            ((if G (t₀ + τ) then (1 : ℝ) else 0) • B.mulVec (u (t₀ + τ))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd0 : d + 1 - d - 1 = 0 := by omega
    rw [stateEstimate_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, hd0, pow_zero, Matrix.one_mulVec,
      Matrix.mulVec_sum, add_assoc]
    congr 2
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hlt : τ < d := Finset.mem_range.mp hτ
    have hexp : d + 1 - τ - 1 = (d - τ - 1) + 1 := by omega
    rw [Matrix.mulVec_mulVec, hexp, pow_succ']

/-- Under `d` consecutive successful acknowledgments and zero process noise, the controller state
estimate matches the true plant trajectory. -/
theorem stateEstimate_eq_stateTraj_of_noise_free
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x₀ : Fin n → ℝ) (G : ℕ → Bool) (u : ℕ → Fin m → ℝ) (v : ℕ → Fin n → ℝ)
    (t₀ d : ℕ) (hG : ∀ τ < d, G (t₀ + τ) = true) (hv : ∀ τ < d, v (t₀ + τ) = 0) :
    stateEstimate A B (stateTraj A B x₀ u v t₀) G u t₀ d = stateTraj A B x₀ u v (t₀ + d) := by
  rw [stateEstimate_eq_sum, stateTraj_add]
  congr 1
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hlt : τ < d := Finset.mem_range.mp hτ
  simp [hG τ hlt, hv τ hlt]

/-- The `v`-step controllability matrix `Ψ = [A^{v-1} B  A^{v-2} B  ⋯  B] ∈ ℝ^{n × (v m)}`. -/
def controllabilityMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) : Matrix (Fin n) (Fin v × Fin m) ℝ :=
  Matrix.of fun i p ↦ ((A ^ (v - 1 - (p.1 : ℕ))) * B) i p.2

/-- Defining equation for `controllabilityMatrix`. -/
theorem controllabilityMatrix_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) :
    controllabilityMatrix A B v =
      Matrix.of fun i p ↦ ((A ^ (v - 1 - (p.1 : ℕ))) * B) i p.2 := rfl

@[simp, grind =]
theorem controllabilityMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) (i : Fin n) (p : Fin v × Fin m) :
    controllabilityMatrix A B v i p = ((A ^ (v - 1 - (p.1 : ℕ))) * B) i p.2 := rfl

/-- Action of `controllabilityMatrix A B v` on a stacked vector `U : Fin v × Fin m → ℝ` of `v`
control inputs. -/
theorem mulVec_controllabilityMatrix (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) (U : Fin v × Fin m → ℝ) :
    (controllabilityMatrix A B v).mulVec U =
      ∑ τ : Fin v, (A ^ (v - 1 - (τ : ℕ))).mulVec (B.mulVec fun j ↦ U (τ, j)) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [controllabilityMatrix_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

/-- The Moore-Penrose pseudoinverse `M† : Matrix β α ℝ` of an arbitrary real matrix
`M : Matrix α β ℝ`, constructed via the singular-value decomposition of the induced linear map
between finite-dimensional Euclidean spaces. -/
def matrixMoorePenrose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix α β ℝ) : Matrix β α ℝ :=
  let eβ := WithLp.linearEquiv 2 ℝ (β → ℝ)
  let eα := WithLp.linearEquiv 2 ℝ (α → ℝ)
  let T : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α :=
    eα.symm.toLinearMap.comp ((Matrix.mulVecLin M).comp eβ.toLinearMap)
  LinearMap.toMatrix' (eβ.toLinearMap.comp (T.moorePenroseInverse.comp eα.symm.toLinearMap))

/-- Defining equation for `matrixMoorePenrose`. -/
theorem matrixMoorePenrose_def {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix α β ℝ) :
    matrixMoorePenrose M =
      let eβ := WithLp.linearEquiv 2 ℝ (β → ℝ)
      let eα := WithLp.linearEquiv 2 ℝ (α → ℝ)
      let T : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α :=
        eα.symm.toLinearMap.comp ((Matrix.mulVecLin M).comp eβ.toLinearMap)
      LinearMap.toMatrix' (eβ.toLinearMap.comp (T.moorePenroseInverse.comp eα.symm.toLinearMap)) :=
  rfl

/-- Generalized-inverse identity `M (M† (M x)) = M x` for every real matrix `M`. -/
theorem mulVec_matrixMoorePenrose_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix α β ℝ) (x : β → ℝ) :
    M.mulVec ((matrixMoorePenrose M).mulVec (M.mulVec x)) = M.mulVec x := by
  let eβ := WithLp.linearEquiv 2 ℝ (β → ℝ)
  let eα := WithLp.linearEquiv 2 ℝ (α → ℝ)
  let T : EuclideanSpace ℝ β →ₗ[ℝ] EuclideanSpace ℝ α :=
    eα.symm.toLinearMap.comp ((Matrix.mulVecLin M).comp eβ.toLinearMap)
  have hmp := T.isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply (eβ.symm x)
  have h1 : (matrixMoorePenrose M).mulVec (M.mulVec x) =
      eβ (T.moorePenroseInverse (eα.symm (M.mulVec x))) := by
    rw [matrixMoorePenrose_def, LinearMap.toMatrix'_mulVec]
    rfl
  rw [h1]
  have h2 : M.mulVec (eβ (T.moorePenroseInverse (eα.symm (M.mulVec x)))) =
      eα (T (T.moorePenroseInverse (T (eβ.symm x)))) := by
    simp [T, eα, eβ]
  rw [h2, hmp]
  simp [T, eα, eβ]

/-- Right-inverse property `M (M† y) = y` whenever `M` has full row rank (i.e. `M.mulVec` is
surjective). -/
theorem matrixMoorePenrose_mulVec_of_surjective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] {M : Matrix α β ℝ} (hsurj : Function.Surjective M.mulVec)
    (y : α → ℝ) :
    M.mulVec ((matrixMoorePenrose M).mulVec y) = y := by
  obtain ⟨x, rfl⟩ := hsurj y
  exact mulVec_matrixMoorePenrose_mulVec M x

/-- Stacked `v`-slot control vector `Ψ† (x_des - A^v x̂)` from `\eqref{6}`. -/
def plannedControlVector (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) (x_hat x_des : Fin n → ℝ) : Fin v × Fin m → ℝ :=
  (matrixMoorePenrose (controllabilityMatrix A B v)).mulVec (x_des - (A ^ v).mulVec x_hat)

/-- Defining equation for `plannedControlVector`. -/
theorem plannedControlVector_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) (x_hat x_des : Fin n → ℝ) :
    plannedControlVector A B v x_hat x_des =
      (matrixMoorePenrose (controllabilityMatrix A B v)).mulVec
        (x_des - (A ^ v).mulVec x_hat) := rfl

/-- Individual slot control input `u(t + τ) ∈ ℝ^m` (`τ = 0, …, v - 1`) extracted from
`plannedControlVector`. -/
def plannedControlInputs (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) (x_hat x_des : Fin n → ℝ) (τ : Fin v) (j : Fin m) : ℝ :=
  plannedControlVector A B v x_hat x_des (τ, j)

/-- Defining equation for `plannedControlInputs`. -/
theorem plannedControlInputs_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v : ℕ) (x_hat x_des : Fin n → ℝ) (τ : Fin v) (j : Fin m) :
    plannedControlInputs A B v x_hat x_des τ j =
      plannedControlVector A B v x_hat x_des (τ, j) := rfl

/-- **Target-steering theorem (`\eqref{6}`).** If the `v`-step controllability matrix `Ψ` has
surjective `mulVec` and all `v` consecutive transmissions starting at slot `t₀` succeed
(`G(t₀ + τ) = true` for `0 ≤ τ < v`), then transmitting `plannedControlInputs` drives the
controller state estimate `x̂(t₀ + v)` to `x_des`. -/
theorem stateEstimate_plannedControlInputs_of_all_ack
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (v t₀ : ℕ) (x_hat x_des : Fin n → ℝ) (G : ℕ → Bool) (u : ℕ → Fin m → ℝ)
    (hctrl : Function.Surjective (controllabilityMatrix A B v).mulVec)
    (hG : ∀ τ : Fin v, G (t₀ + (τ : ℕ)) = true)
    (hu : ∀ τ : Fin v, u (t₀ + (τ : ℕ)) = plannedControlInputs A B v x_hat x_des τ) :
    stateEstimate A B x_hat G u t₀ v = x_des := by
  rw [stateEstimate_eq_sum]
  have hsum :
      (∑ τ ∈ Finset.range v,
        (A ^ (v - τ - 1)).mulVec
          ((if G (t₀ + τ) then (1 : ℝ) else 0) • B.mulVec (u (t₀ + τ)))) =
      ∑ τ : Fin v,
        (A ^ (v - 1 - (τ : ℕ))).mulVec
          (B.mulVec fun j ↦ plannedControlVector A B v x_hat x_des (τ, j)) := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hlt : τ < v := Finset.mem_range.mp hτ
    simp only [hlt, ↓reduceDIte, hG ⟨τ, hlt⟩, ↓reduceIte, one_smul, hu ⟨τ, hlt⟩]
    have hexp : v - τ - 1 = v - 1 - τ := by omega
    rw [hexp]
    rfl
  rw [hsum, ← mulVec_controllabilityMatrix, plannedControlVector_def,
    matrixMoorePenrose_mulVec_of_surjective hctrl]
  exact add_sub_cancel _ _

end EstimatorAndControllability

/-! ### Block controllability, run lengths, and controllability indicators (Definition 1) -/

section BlockControllability

/-- Binary acknowledgment word `{G(k T), G(k T + 1), …, G((k + 1) T - 1)}` of length `T` in
block `k`. -/
def blockAckWord (G : ℕ → Bool) (T k : ℕ) : List Bool :=
  (List.range T).map fun s ↦ G (k * T + s)

/-- Defining equation for `blockAckWord`. -/
theorem blockAckWord_def (G : ℕ → Bool) (T k : ℕ) :
    blockAckWord G T k = (List.range T).map fun s ↦ G (k * T + s) := rfl

@[simp, grind =]
theorem length_blockAckWord (G : ℕ → Bool) (T k : ℕ) :
    (blockAckWord G T k).length = T := by
  simp [blockAckWord_def]

/-- **Definition 1 (Block Controllability).** The typical system is *block controllable* in block
`k` if the acknowledgment sequence `{G(k T), …, G((k + 1) T - 1)}` contains a contiguous run of
at least `v` ones (`true`). -/
def IsBlockControllable (G : ℕ → Bool) (T v k : ℕ) : Prop :=
  v ≤ (blockAckWord G T k).longestRun true

/-- Defining equation for `IsBlockControllable`. -/
theorem isBlockControllable_def (G : ℕ → Bool) (T v k : ℕ) :
    IsBlockControllable G T v k = (v ≤ (blockAckWord G T k).longestRun true) := rfl

theorem isBlockControllable_iff (G : ℕ → Bool) (T v k : ℕ) :
    IsBlockControllable G T v k ↔ v ≤ (blockAckWord G T k).longestRun true := Iff.rfl

instance instDecidableIsBlockControllable (G : ℕ → Bool) (T v k : ℕ) :
    Decidable (IsBlockControllable G T v k) :=
  inferInstanceAs (Decidable (v ≤ (blockAckWord G T k).longestRun true))

private lemma le_leadingRun_iff_prefix {α : Type*} [DecidableEq α] (a : α) (v : ℕ)
    (w : List α) :
    v ≤ w.leadingRun a ↔ ∃ (hv : v ≤ w.length), ∀ j (hj : j < v), w[j]'(by omega) = a := by
  induction w generalizing v with
  | nil =>
    cases v with
    | zero => exact ⟨fun _ ↦ ⟨le_rfl, fun _ hj ↦ by omega⟩, fun _ ↦ le_rfl⟩
    | succ v =>
      exact ⟨fun h ↦ by simp at h, fun ⟨hv, _⟩ ↦ by simp at hv⟩
  | cons b w ih =>
    cases v with
    | zero => exact ⟨fun _ ↦ ⟨Nat.zero_le _, fun _ hj ↦ by omega⟩, fun _ ↦ Nat.zero_le _⟩
    | succ v =>
      by_cases hba : b = a
      · subst hba
        rw [List.leadingRun_cons_self, Nat.succ_le_succ_iff, ih]
        constructor
        · rintro ⟨hv, hpref⟩
          refine ⟨Nat.succ_le_succ hv, fun j hj ↦ ?_⟩
          cases j with
          | zero => rfl
          | succ j => exact hpref j (Nat.lt_of_succ_lt_succ hj)
        · rintro ⟨hv, hpref⟩
          exact ⟨Nat.le_of_succ_le_succ hv, fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)⟩
      · rw [List.leadingRun_cons_of_ne hba]
        exact ⟨fun h ↦ by omega, fun ⟨_, hpref⟩ ↦ False.elim (hba (hpref 0 (Nat.zero_lt_succ v)))⟩

/-- A list `w` has `v ≤ w.longestRun a` if and only if `w` contains a contiguous slice of `v`
copies of `a`. -/
theorem le_longestRun_iff_exists_run {α : Type*} [DecidableEq α] (a : α) (v : ℕ) (w : List α) :
    v ≤ w.longestRun a ↔ ∃ s, ∃ (hs : s + v ≤ w.length), ∀ j (hj : j < v), w[s + j] = a := by
  induction w with
  | nil =>
    cases v with
    | zero => exact ⟨fun _ ↦ ⟨0, le_rfl, fun _ hj ↦ by omega⟩, fun _ ↦ le_rfl⟩
    | succ v =>
      exact ⟨fun h ↦ by simp at h, fun ⟨s, hs, _⟩ ↦ by simp at hs⟩
  | cons b w ih =>
    rw [List.longestRun_cons, le_max_iff, le_leadingRun_iff_prefix, ih]
    constructor
    · rintro (⟨hv, hpref⟩ | ⟨s, hs, hrun⟩)
      · exact ⟨0, by simpa using hv, fun j hj ↦ by simpa using hpref j hj⟩
      · refine ⟨s + 1, by simp only [List.length_cons]; omega, fun j hj ↦ ?_⟩
        have hidx : (b :: w)[s + 1 + j]'(by simp only [List.length_cons]; omega) =
            w[s + j]'(by omega) := by
          have heq : s + 1 + j = (s + j) + 1 := by omega
          simp only [heq, List.getElem_cons_succ]
        rw [hidx]
        exact hrun j hj
    · rintro ⟨s, hs, hrun⟩
      cases s with
      | zero =>
        exact Or.inl ⟨by simp only [List.length_cons, zero_add] at hs; exact hs,
          fun j hj ↦ by simpa using hrun j hj⟩
      | succ s =>
        refine Or.inr ⟨s, by simp only [List.length_cons] at hs; omega, fun j hj ↦ ?_⟩
        have hidx : w[s + j]'(by simp only [List.length_cons] at hs; omega) =
            (b :: w)[s + 1 + j]'(by simp only [List.length_cons] at hs ⊢; omega) := by
          have heq : s + 1 + j = (s + j) + 1 := by omega
          simp only [heq, List.getElem_cons_succ]
        rw [hidx]
        exact hrun j hj

/-- Positional characterization of block controllability: `IsBlockControllable G T v k` holds if
and only if there is an offset `s` with `s + v ≤ T` such that slots `k T + s, …, k T + s + v - 1`
all succeed. -/
theorem isBlockControllable_iff_exists_run (G : ℕ → Bool) (T v k : ℕ) :
    IsBlockControllable G T v k ↔
      ∃ s, s + v ≤ T ∧ ∀ j < v, G (k * T + s + j) = true := by
  rw [isBlockControllable_iff, le_longestRun_iff_exists_run]
  constructor
  · rintro ⟨s, hs, hrun⟩
    rw [length_blockAckWord] at hs
    refine ⟨s, hs, fun j hj ↦ ?_⟩
    have hget := hrun j hj
    simp only [blockAckWord_def, List.getElem_map, List.getElem_range] at hget
    simpa [Nat.add_assoc] using hget
  · rintro ⟨s, hs, hrun⟩
    refine ⟨s, by rwa [length_blockAckWord], fun j hj ↦ ?_⟩
    simp only [blockAckWord_def, List.getElem_map, List.getElem_range]
    simpa [Nat.add_assoc] using hrun j hj

/-- Whenever block `k` is controllable (`IsBlockControllable G T v k`) and `Ψ` is surjective,
there exists an in-block start offset `s` (`s + v ≤ T`) such that applying `plannedControlInputs`
from `s` drives the state estimate to `x_des` at slot `k T + s + v`. -/
theorem stateEstimate_reaches_target_of_isBlockControllable {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (T v k : ℕ) (x_k x_des : Fin n → ℝ) (G : ℕ → Bool)
    (hctrl : Function.Surjective (controllabilityMatrix A B v).mulVec)
    (hbc : IsBlockControllable G T v k) :
    ∃ s, s + v ≤ T ∧
      let t₀ := k * T + s
      let x_hat := stateEstimate A B x_k G (fun _ _ ↦ 0) (k * T) s
      let u : ℕ → Fin m → ℝ := fun t ↦
        if h : t₀ ≤ t ∧ t < t₀ + v then
          plannedControlInputs A B v x_hat x_des ⟨t - t₀, by omega⟩
        else 0
      stateEstimate A B x_hat G u t₀ v = x_des := by
  obtain ⟨s, hs, hrun⟩ := (isBlockControllable_iff_exists_run G T v k).mp hbc
  refine ⟨s, hs, ?_⟩
  dsimp only
  apply stateEstimate_plannedControlInputs_of_all_ack
  · exact hctrl
  · intro τ
    simpa [Nat.add_assoc] using hrun τ.1 τ.2
  · intro τ
    have hmem : k * T + s ≤ k * T + s + τ.1 ∧ k * T + s + τ.1 < k * T + s + v :=
      ⟨Nat.le_add_right _ _, by omega⟩
    simp only [hmem, and_self, ↓reduceDIte]
    congr 1
    ext
    simp

/-- Instantaneous block-controllability indicator `Õ_k` (`k ≥ 1`), extended by the virtual
baseline `Õ_0 = true` at `k = 0` (Definition 5, footnote 2). -/
def instControllableIndicator (G : ℕ → Bool) (T v : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (IsBlockControllable G T v (k + 1))

@[simp, grind =]
theorem instControllableIndicator_zero (G : ℕ → Bool) (T v : ℕ) :
    instControllableIndicator G T v 0 = true := rfl

@[simp, grind =]
theorem instControllableIndicator_succ (G : ℕ → Bool) (T v k : ℕ) :
    instControllableIndicator G T v (k + 1) = decide (IsBlockControllable G T v (k + 1)) := rfl

/-- Cumulative block-controllability predicate `O_k = 1`, holding when at least one block in
`{1, …, k}` is block controllable (`O_0 = 0` at `k = 0`). -/
def IsCumulativelyControllable (G : ℕ → Bool) (T v k : ℕ) : Prop :=
  ∃ i ∈ Finset.Icc 1 k, IsBlockControllable G T v i

/-- Defining equation for `IsCumulativelyControllable`. -/
theorem isCumulativelyControllable_def (G : ℕ → Bool) (T v k : ℕ) :
    IsCumulativelyControllable G T v k =
      (∃ i ∈ Finset.Icc 1 k, IsBlockControllable G T v i) := rfl

@[simp]
theorem not_isCumulativelyControllable_zero (G : ℕ → Bool) (T v : ℕ) :
    ¬ IsCumulativelyControllable G T v 0 := by
  simp [isCumulativelyControllable_def]

theorem isCumulativelyControllable_succ_iff (G : ℕ → Bool) (T v k : ℕ) :
    IsCumulativelyControllable G T v (k + 1) ↔
      IsCumulativelyControllable G T v k ∨ IsBlockControllable G T v (k + 1) := by
  simp only [isCumulativelyControllable_def, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨hi1, hik⟩, hbc⟩
    rcases Nat.lt_or_eq_of_le hik with hlt | rfl
    · exact Or.inl ⟨i, ⟨hi1, Nat.lt_succ_iff.mp hlt⟩, hbc⟩
    · exact Or.inr hbc
  · rintro (⟨i, ⟨hi1, hik⟩, hbc⟩ | hbc)
    · exact ⟨i, ⟨hi1, Nat.le_succ_of_le hik⟩, hbc⟩
    · exact ⟨k + 1, ⟨Nat.succ_pos k, le_rfl⟩, hbc⟩

end BlockControllability

/-! ### Non-degenerate 2D controllable discrete-time linear plant witness -/

section ConcretePlantWitness

/-- State matrix `A = [[1, 1], [0, 1]]` of a 2-dimensional discrete-time double integrator. -/
def doubleIntegratorA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∨ i = j then 1 else 0

/-- Input matrix `B = [[0], [1]]` of a 2-dimensional discrete-time double integrator. -/
def doubleIntegratorB : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- The 2-step controllability matrix `Ψ = [A B, B]` of the double integrator has surjective
`mulVec`, so any target state `x_des ∈ ℝ²` is reachable in `v = 2` consecutive successful slots. -/
theorem surjective_mulVec_controllabilityMatrix_doubleIntegrator :
    Function.Surjective (controllabilityMatrix doubleIntegratorA doubleIntegratorB 2).mulVec := by
  intro y
  refine ⟨fun p ↦ if p.1 = 0 then y 0 else y 1 - y 0, ?_⟩
  ext i
  fin_cases i <;>
    simp [doubleIntegratorA, doubleIntegratorB, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.mul_apply]

end ConcretePlantWitness

end Papers.arxiv_2605_28399
