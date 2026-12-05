module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonuniform Time Meshes and Graded Mesh Regularity (`arXiv:2605.01305`, Section 2.2.1)

Formalization of Section 2.2.1 (`\label{graded_structure}`) and the discrete grid operators of
Section 2.2.2 of Himanshu Kumar Dwivedi, Matthias Ehrhardt, and Rajeev, *Alikhanov-XfPINNs:
Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs on Nonuniform Meshes*
(`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>).

## Main declarations

* `Papers.«arxiv-2605.01305».NonuniformTimeGrid`: strictly increasing temporal partitions
  $0 = t_0 < t_1 < \dots < t_K = T$, with `@[simp]` accessor `timeLevel` and lemmas
  `timeLevel_zero`, `timeLevel_last`, `timeLevel_nonneg`, `timeLevel_pos`,
  `timeLevel_strictMono`, `timeLevel_le_T`.
* `Papers.«arxiv-2605.01305».NonuniformTimeGrid.localStep` and
  `Papers.«arxiv-2605.01305».NonuniformTimeGrid.maxStep`: local time steps
  $\tau_k = t_k - t_{k-1}$ and maximum step size $\tau = \max_{1 \le k \le K} \tau_k$, with
  `localStep_pos`, `sum_localStep_eq_timeLevel`, `sum_localStep_eq_T`, `localStep_le_T`,
  `maxStep_pos`, `localStep_le_maxStep`, `exists_localStep_eq_maxStep`, and `maxStep_le_T`.
* `Papers.«arxiv-2605.01305».offsetParam` and
  `Papers.«arxiv-2605.01305».NonuniformTimeGrid.shiftedTimeLevel`: offset parameter
  $\theta = \alpha / 2$ and shifted time levels $t_{k-\theta} = \theta t_{k-1} + (1 - \theta) t_k$,
  with `offsetParam_pos`, `offsetParam_lt_half`, `one_sub_offsetParam_pos`,
  `one_sub_two_mul_offsetParam_pos`, `shiftedTimeLevel_eq_add`,
  `timeLevel_pred_lt_shiftedTimeLevel`, `shiftedTimeLevel_lt_timeLevel`,
  `sub_shiftedTimeLevel_eq`, and `shiftedTimeLevel_sub_eq`.
* `Papers.«arxiv-2605.01305».NonuniformTimeGrid.stepRatio`,
  `Papers.«arxiv-2605.01305».NonuniformTimeGrid.maxStepRatio`,
  `Papers.«arxiv-2605.01305».shiftedGridValue`, and `Papers.«arxiv-2605.01305».backwardDiff`:
  adjacent step ratios $\rho_k = \tau_k / \tau_{k+1}$, global bound $\rho$, shifted grid values
  $v^{k-\theta}$, and backward differences $\nabla_\tau v^k$.
* `Papers.«arxiv-2605.01305».MeshStepRatioBound` and
  `Papers.«arxiv-2605.01305».MeshGradedRegularity`: mesh conditions **M1** ($\rho \le 3/2$) and
  **M2**, together with `meshStepRatioBound_iff_maxStepRatio_le`,
  `localStep_le_three_halves_succ`, and `two_thirds_localStep_le_succ`.
* `Papers.«arxiv-2605.01305».gradedTimeGrid`: canonical graded mesh $t_n = T (n / K)^\gamma$ for
  $\gamma \ge 1$, with `gradedTimeGrid_timeLevel`, `gradedTimeGrid_satisfies_M1`,
  `gradedTimeGrid_satisfies_M2`, `gradedTimeGrid_firstStep`, `gradedTimeGrid_firstStep_rpow`, and
  uniform specializations `gradedTimeGrid_one_localStep`, `gradedTimeGrid_one_maxStep`,
  `gradedTimeGrid_one_stepRatio`, `gradedTimeGrid_one_satisfies_M2`.
* Non-vacuity and sharpness witnesses: `benchmarkGradedGrid` ($T = 1, K = 8, \alpha = 1/2,
  \gamma = 4$) with `benchmarkGradedGrid_satisfies_M1`, `benchmarkGradedGrid_satisfies_M2`,
  `benchmarkGradedGrid_firstStep`, `benchmarkGradedGrid_lastStep`; `geometricRatioTwoGrid` with
  `geometricRatioTwoGrid_not_M1` (step ratio $2$ failing **M1**); and `boundaryRatioGrid` with
  `boundaryRatioGrid_satisfies_M1` (attaining equality $\rho = 3/2$ in **M1**).

## Source correspondence

* `arXiv_preprint.tex`, Section 2.2.1 (graded mesh structure, **M1**, **M2**) and Section 2.2.2
  (weighted and backward difference operators).
-/

namespace Papers.arxiv_2605_01305

@[expose] public section

/-! ### 1. Nonuniform Time Grids and Time Levels -/

/-- A strictly increasing temporal partition $0 = t_0 < t_1 < \dots < t_K = T$ of $[0, T]$. -/
@[ext]
structure NonuniformTimeGrid (T : ℝ) (K : ℕ) where
  /-- Strictly increasing temporal grid nodes $t_0, t_1, \dots, t_K$. -/
  node : Fin (K + 1) → ℝ
  /-- Left endpoint condition $t_0 = 0$. -/
  node_zero : node ⟨0, Nat.zero_lt_succ K⟩ = 0
  /-- Right endpoint condition $t_K = T$. -/
  node_last : node ⟨K, Nat.lt_succ_self K⟩ = T
  /-- Strict monotonicity $t_0 < t_1 < \dots < t_K$. -/
  strictMono_node : StrictMono node

namespace NonuniformTimeGrid

section TimeLevels

variable {T : ℝ} {K : ℕ}

/-- Accessor for the $k$-th temporal node $t_k$ for $k \le K$. -/
@[simp]
def timeLevel (G : NonuniformTimeGrid T K) (k : ℕ) (hk : k ≤ K) : ℝ :=
  G.node ⟨k, Nat.lt_succ_of_le hk⟩

/-- The initial time level $t_0$ equals $0$. -/
theorem timeLevel_zero (G : NonuniformTimeGrid T K) :
    G.timeLevel 0 (Nat.zero_le K) = 0 :=
  G.node_zero

/-- The final time level $t_K$ equals $T$. -/
theorem timeLevel_last (G : NonuniformTimeGrid T K) :
    G.timeLevel K le_rfl = T :=
  G.node_last

/-- Congruence of `timeLevel` under equal index expressions. -/
theorem timeLevel_congr (G : NonuniformTimeGrid T K) {j k : ℕ} (hjk : j = k)
    (hj : j ≤ K) (hk : k ≤ K) :
    G.timeLevel j hj = G.timeLevel k hk := by
  subst hjk
  rfl

/-- Strict monotonicity $t_j < t_k$ for $j < k \le K$. -/
theorem timeLevel_strictMono (G : NonuniformTimeGrid T K) {j k : ℕ}
    (hj : j ≤ K) (hk : k ≤ K) (hjk : j < k) :
    G.timeLevel j hj < G.timeLevel k hk :=
  G.strictMono_node (Fin.mk_lt_mk.mpr hjk)

/-- Monotonicity $t_j \le t_k$ for $j \le k \le K$. -/
theorem timeLevel_mono (G : NonuniformTimeGrid T K) {j k : ℕ}
    (hj : j ≤ K) (hk : k ≤ K) (hjk : j ≤ k) :
    G.timeLevel j hj ≤ G.timeLevel k hk :=
  G.strictMono_node.monotone (Fin.mk_le_mk.mpr hjk)

/-- Every time level $t_k$ is nonnegative. -/
theorem timeLevel_nonneg (G : NonuniformTimeGrid T K) (k : ℕ) (hk : k ≤ K) :
    0 ≤ G.timeLevel k hk := by
  rw [← G.timeLevel_zero]
  exact G.timeLevel_mono (Nat.zero_le K) hk (Nat.zero_le k)

/-- Every positive-index time level $t_k$ ($1 \le k \le K$) is strictly positive. -/
theorem timeLevel_pos (G : NonuniformTimeGrid T K) {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    0 < G.timeLevel k hkK := by
  rw [← G.timeLevel_zero]
  exact G.timeLevel_strictMono (Nat.zero_le K) hkK hk1

/-- Every time level $t_k$ is bounded above by the horizon $T$. -/
theorem timeLevel_le_T (G : NonuniformTimeGrid T K) (k : ℕ) (hk : k ≤ K) :
    G.timeLevel k hk ≤ T :=
  calc G.timeLevel k hk ≤ G.timeLevel K le_rfl := G.timeLevel_mono hk le_rfl hk
    _ = T := G.timeLevel_last

/-- Every interior time level $t_k$ ($k < K$) is strictly less than $T$. -/
theorem timeLevel_lt_T (G : NonuniformTimeGrid T K) {k : ℕ} (hk : k < K) :
    G.timeLevel k hk.le < T :=
  calc G.timeLevel k hk.le < G.timeLevel K le_rfl := G.timeLevel_strictMono hk.le le_rfl hk
    _ = T := G.timeLevel_last

/-- The time horizon $T$ of any `NonuniformTimeGrid` is nonnegative. -/
theorem T_nonneg (G : NonuniformTimeGrid T K) : 0 ≤ T :=
  calc (0 : ℝ) ≤ G.timeLevel K le_rfl := G.timeLevel_nonneg K le_rfl
    _ = T := G.timeLevel_last

/-- For $K \ge 1$, the time horizon $T$ is strictly positive. -/
theorem T_pos (G : NonuniformTimeGrid T K) (hK : 1 ≤ K) : 0 < T :=
  calc (0 : ℝ) < G.timeLevel K le_rfl := G.timeLevel_pos hK le_rfl
    _ = T := G.timeLevel_last

end TimeLevels

/-! ### 2. Local Time Steps and Maximum Step Size -/

section LocalSteps

variable {T : ℝ} {K : ℕ}

/-- Local time step $\tau_k = t_k - t_{k-1}$ for $1 \le k \le K$. -/
def localStep (G : NonuniformTimeGrid T K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  G.node ⟨k, Nat.lt_succ_of_le hkK⟩ -
    G.node ⟨k - 1, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hk1 Nat.zero_lt_one) hkK)⟩

/-- Definitional unfolding of `localStep` in terms of `timeLevel`. -/
theorem localStep_def (G : NonuniformTimeGrid T K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.localStep k hk1 hkK =
      G.timeLevel k hkK - G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) :=
  rfl

/-- Every local time step $\tau_k$ ($1 \le k \le K$) is strictly positive. -/
theorem localStep_pos (G : NonuniformTimeGrid T K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    0 < G.localStep k hk1 hkK := by
  rw [localStep_def, sub_pos]
  exact G.timeLevel_strictMono ((Nat.sub_le k 1).trans hkK) hkK (Nat.sub_lt hk1 Nat.zero_lt_one)

/-- Every local time step $\tau_k$ ($1 \le k \le K$) is nonnegative. -/
theorem localStep_nonneg (G : NonuniformTimeGrid T K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    0 ≤ G.localStep k hk1 hkK :=
  (G.localStep_pos k hk1 hkK).le

/-- Telescoping sum of local time steps $\sum_{j=1}^n \tau_j = t_n$. -/
theorem sum_localStep_eq_timeLevel (G : NonuniformTimeGrid T K) (n : ℕ) (hn : n ≤ K) :
    (∑ k : Fin n,
      G.localStep (k.1 + 1) (Nat.le_add_left 1 k.1) (Nat.lt_of_lt_of_le k.2 hn)) =
      G.timeLevel n hn := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact G.timeLevel_zero.symm
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hm : m ≤ K := Nat.le_of_succ_le hn
    have hsum : (∑ i : Fin m, G.localStep (i.castSucc.1 + 1)
        (Nat.le_add_left 1 i.castSucc.1) (Nat.lt_of_lt_of_le i.castSucc.2 hn)) =
        G.timeLevel m hm :=
      ih hm
    have hstep : G.localStep (m + 1) (Nat.le_add_left 1 m) hn =
        G.timeLevel (m + 1) hn - G.timeLevel m hm := rfl
    simp only [Fin.val_last]
    rw [hsum, hstep, add_sub_cancel]

/-- Total telescoping identity $\sum_{k=1}^K \tau_k = T$. -/
theorem sum_localStep_eq_T (G : NonuniformTimeGrid T K) :
    (∑ k : Fin K, G.localStep (k.1 + 1) (Nat.le_add_left 1 k.1) k.2) = T :=
  (G.sum_localStep_eq_timeLevel K le_rfl).trans G.timeLevel_last

/-- Every local time step $\tau_k$ is bounded above by $T$. -/
theorem localStep_le_T (G : NonuniformTimeGrid T K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.localStep k hk1 hkK ≤ T := by
  rw [localStep_def]
  have h1 : G.timeLevel k hkK ≤ T := G.timeLevel_le_T k hkK
  have h2 : 0 ≤ G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) :=
    G.timeLevel_nonneg (k - 1) ((Nat.sub_le k 1).trans hkK)
  linarith

/-- Maximum step size $\tau = \max_{1 \le k \le K} \tau_k$ (and $0$ when $K = 0$). -/
noncomputable def maxStep (G : NonuniformTimeGrid T K) : ℝ :=
  if hK : 1 ≤ K then
    (Finset.Icc 1 K).attach.sup'
      (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hK))
      (fun k ↦ G.localStep k.1 (Finset.mem_Icc.mp k.2).1 (Finset.mem_Icc.mp k.2).2)
  else 0

/-- Every local time step $\tau_k$ is at most the maximum step size $\tau$. -/
theorem localStep_le_maxStep (G : NonuniformTimeGrid T K) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.localStep k hk1 hkK ≤ G.maxStep := by
  have hK : 1 ≤ K := hk1.trans hkK
  rw [maxStep]
  split_ifs
  exact Finset.le_sup'
    (fun j : {j // j ∈ Finset.Icc 1 K} ↦
      G.localStep j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
    (Finset.mem_attach _ ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkK⟩⟩)

/-- For $K \ge 1$, there exists an index $1 \le k \le K$ attaining $\tau_k = \tau$. -/
theorem exists_localStep_eq_maxStep (G : NonuniformTimeGrid T K) (hK : 1 ≤ K) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K), G.localStep k hk1 hkK = G.maxStep := by
  rw [maxStep]
  split_ifs
  obtain ⟨⟨k, hk⟩, _, hEq⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hK))
    (fun j : {j // j ∈ Finset.Icc 1 K} ↦
      G.localStep j.1 (Finset.mem_Icc.mp j.2).1 (Finset.mem_Icc.mp j.2).2)
  exact ⟨k, (Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2, hEq.symm⟩

/-- For $K \ge 1$, the maximum step size $\tau$ is strictly positive. -/
theorem maxStep_pos (G : NonuniformTimeGrid T K) (hK : 1 ≤ K) : 0 < G.maxStep :=
  calc 0 < G.localStep 1 le_rfl hK := G.localStep_pos 1 le_rfl hK
    _ ≤ G.maxStep := G.localStep_le_maxStep 1 le_rfl hK

/-- The maximum step size $\tau$ is nonnegative for every $K$. -/
theorem maxStep_nonneg (G : NonuniformTimeGrid T K) : 0 ≤ G.maxStep := by
  rw [maxStep]
  split_ifs with hK
  · have h1 := G.maxStep_pos hK
    rw [maxStep] at h1
    split_ifs at h1
    exact h1.le
  · exact le_rfl

/-- The maximum step size $\tau$ is bounded above by $T$. -/
theorem maxStep_le_T (G : NonuniformTimeGrid T K) : G.maxStep ≤ T := by
  by_cases hK : 1 ≤ K
  · obtain ⟨k, hk1, hkK, hk_eq⟩ := G.exists_localStep_eq_maxStep hK
    rw [← hk_eq]
    exact G.localStep_le_T k hk1 hkK
  · rw [maxStep]
    split_ifs
    exact G.T_nonneg

/-- Pigeonhole lower bound $T / K \le \tau$ on the maximum step size for $K \ge 1$. -/
theorem T_div_K_le_maxStep (G : NonuniformTimeGrid T K) (hK : 1 ≤ K) :
    T / (K : ℝ) ≤ G.maxStep := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [div_le_iff₀ hK_pos, mul_comm]
  calc T = ∑ k : Fin K, G.localStep (k.1 + 1) (Nat.le_add_left 1 k.1) k.2 :=
      G.sum_localStep_eq_T.symm
    _ ≤ ∑ _k : Fin K, G.maxStep := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact G.localStep_le_maxStep (k.1 + 1) (Nat.le_add_left 1 k.1) k.2
    _ = (K : ℝ) * G.maxStep := by simp

end LocalSteps

end NonuniformTimeGrid

/-! ### 3. Shifted Offset Parameter and Shifted Time Levels -/

section ShiftedParameters

/-- Shifted offset parameter $\theta = \alpha / 2$ associated with fractional order $\alpha$. -/
noncomputable def offsetParam (α : ℝ) : ℝ := α / 2

/-- Definitional unfolding of `offsetParam`. -/
theorem offsetParam_def (α : ℝ) : offsetParam α = α / 2 := rfl

/-- Positivity of the shifted offset parameter $\theta = \alpha / 2$ for $\alpha > 0$. -/
theorem offsetParam_pos {α : ℝ} (hα : 0 < α) : 0 < offsetParam α :=
  half_pos hα

/-- Upper bound $\theta < 1 / 2$ for $\alpha < 1$. -/
theorem offsetParam_lt_half {α : ℝ} (hα : α < 1) : offsetParam α < 1 / 2 := by
  rw [offsetParam_def]
  linarith

/-- Upper bound $\theta < 1$ for $\alpha < 1$. -/
theorem offsetParam_lt_one {α : ℝ} (hα : α < 1) : offsetParam α < 1 := by
  rw [offsetParam_def]
  linarith

/-- Positivity $1 - \theta > 0$ for $\alpha < 1$. -/
theorem one_sub_offsetParam_pos {α : ℝ} (hα : α < 1) : 0 < 1 - offsetParam α := by
  rw [offsetParam_def]
  linarith

/-- Positivity $1 - 2\theta = 1 - \alpha > 0$ for $\alpha < 1$. -/
theorem one_sub_two_mul_offsetParam_pos {α : ℝ} (hα : α < 1) :
    0 < 1 - 2 * offsetParam α := by
  rw [offsetParam_def]
  linarith

end ShiftedParameters

namespace NonuniformTimeGrid

section ShiftedTimeLevels

variable {T : ℝ} {K : ℕ}

/-- Shifted time level $t_{k-\theta} = \theta t_{k-1} + (1 - \theta) t_k$ for $1 \le k \le K$. -/
def shiftedTimeLevel (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) : ℝ :=
  θ * G.timeLevel (k - 1) (Nat.lt_of_lt_of_le (Nat.sub_lt hk1 Nat.zero_lt_one) hkK).le +
    (1 - θ) * G.timeLevel k hkK

/-- Definitional unfolding of `shiftedTimeLevel`. -/
theorem shiftedTimeLevel_def (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.shiftedTimeLevel θ k hk1 hkK =
      θ * G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + (1 - θ) * G.timeLevel k hkK :=
  rfl

/-- Expansion $t_{k-\theta} = t_{k-1} + (1 - \theta) \tau_k$. -/
theorem shiftedTimeLevel_eq_add (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.shiftedTimeLevel θ k hk1 hkK =
      G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) + (1 - θ) * G.localStep k hk1 hkK := by
  rw [shiftedTimeLevel_def, localStep_def]
  ring

/-- Distance from $t_{k-\theta}$ to $t_k$: $t_k - t_{k-\theta} = \theta \tau_k$. -/
theorem sub_shiftedTimeLevel_eq (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.timeLevel k hkK - G.shiftedTimeLevel θ k hk1 hkK = θ * G.localStep k hk1 hkK := by
  rw [shiftedTimeLevel_def, localStep_def]
  ring

/-- Distance from $t_{k-1}$ to $t_{k-\theta}$: $t_{k-\theta} - t_{k-1} = (1 - \theta) \tau_k$. -/
theorem shiftedTimeLevel_sub_eq (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.shiftedTimeLevel θ k hk1 hkK - G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) =
      (1 - θ) * G.localStep k hk1 hkK := by
  rw [shiftedTimeLevel_def, localStep_def]
  ring

/-- Strict lower bound $t_{k-1} < t_{k-\theta}$ for $\theta < 1$. -/
theorem timeLevel_pred_lt_shiftedTimeLevel (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hθ : θ < 1) :
    G.timeLevel (k - 1) ((Nat.sub_le k 1).trans hkK) < G.shiftedTimeLevel θ k hk1 hkK := by
  rw [shiftedTimeLevel_eq_add]
  nlinarith [G.localStep_pos k hk1 hkK]

/-- Strict upper bound $t_{k-\theta} < t_k$ for $\theta > 0$. -/
theorem shiftedTimeLevel_lt_timeLevel (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hθ : 0 < θ) :
    G.shiftedTimeLevel θ k hk1 hkK < G.timeLevel k hkK := by
  have hsub := G.sub_shiftedTimeLevel_eq θ k hk1 hkK
  have hpos : 0 < θ * G.localStep k hk1 hkK := mul_pos hθ (G.localStep_pos k hk1 hkK)
  linarith

/-- Strict positivity $t_{k-\theta} > 0$ for $\theta < 1$. -/
theorem shiftedTimeLevel_pos (G : NonuniformTimeGrid T K) (θ : ℝ) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k ≤ K) (hθ : θ < 1) :
    0 < G.shiftedTimeLevel θ k hk1 hkK :=
  (G.timeLevel_nonneg (k - 1) ((Nat.sub_le k 1).trans hkK)).trans_lt
    (G.timeLevel_pred_lt_shiftedTimeLevel θ k hk1 hkK hθ)

end ShiftedTimeLevels

/-! ### 4. Adjacent Step Ratios and Global Step Ratio Bound -/

section StepRatios

variable {T : ℝ} {K : ℕ}

/-- Adjacent step ratio $\rho_k = \tau_k / \tau_{k+1}$ for $1 \le k \le K - 1$. -/
noncomputable def stepRatio (G : NonuniformTimeGrid T K) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) : ℝ :=
  G.localStep k hk1 (Nat.le_of_succ_le hkK) /
    G.localStep (k + 1) (Nat.le_add_left 1 k) hkK

/-- Definitional unfolding of `stepRatio`. -/
theorem stepRatio_def (G : NonuniformTimeGrid T K) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    G.stepRatio k hk1 hkK =
      G.localStep k hk1 (Nat.le_of_succ_le hkK) /
        G.localStep (k + 1) (Nat.le_add_left 1 k) hkK :=
  rfl

/-- Every adjacent step ratio $\rho_k$ is strictly positive. -/
theorem stepRatio_pos (G : NonuniformTimeGrid T K) (k : ℕ)
    (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    0 < G.stepRatio k hk1 hkK :=
  div_pos (G.localStep_pos k hk1 (Nat.le_of_succ_le hkK))
    (G.localStep_pos (k + 1) (Nat.le_add_left 1 k) hkK)

/-- Global maximum adjacent step ratio $\rho = \max_{1 \le k \le K - 1} \rho_k$ for $K \ge 2$. -/
noncomputable def maxStepRatio (G : NonuniformTimeGrid T K) (hK : 2 ≤ K) : ℝ :=
  (Finset.Icc 1 (K - 1)).attach.sup'
    (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)))
    (fun k ↦ G.stepRatio k.1 (Finset.mem_Icc.mp k.2).1
      (Nat.add_le_of_le_sub (Nat.one_le_of_lt hK) (Finset.mem_Icc.mp k.2).2))

/-- Every adjacent step ratio $\rho_k$ is bounded above by $\rho$. -/
theorem stepRatio_le_maxStepRatio (G : NonuniformTimeGrid T K) (hK : 2 ≤ K)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    G.stepRatio k hk1 hkK ≤ G.maxStepRatio hK := by
  rw [maxStepRatio]
  exact Finset.le_sup'
    (fun j : {j // j ∈ Finset.Icc 1 (K - 1)} ↦ G.stepRatio j.1 (Finset.mem_Icc.mp j.2).1
      (Nat.add_le_of_le_sub (Nat.one_le_of_lt hK) (Finset.mem_Icc.mp j.2).2))
    (Finset.mem_attach _ ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_sub_of_add_le hkK⟩⟩)

/-- Existence of an index $1 \le k \le K - 1$ attaining $\rho_k = \rho$. -/
theorem exists_stepRatio_eq_maxStepRatio (G : NonuniformTimeGrid T K) (hK : 2 ≤ K) :
    ∃ (k : ℕ) (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K),
      G.stepRatio k hk1 hkK = G.maxStepRatio hK := by
  rw [maxStepRatio]
  obtain ⟨⟨k, hk⟩, _, hEq⟩ := Finset.exists_mem_eq_sup'
    (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr (Nat.le_sub_of_add_le hK)))
    (fun j : {j // j ∈ Finset.Icc 1 (K - 1)} ↦ G.stepRatio j.1 (Finset.mem_Icc.mp j.2).1
      (Nat.add_le_of_le_sub (Nat.one_le_of_lt hK) (Finset.mem_Icc.mp j.2).2))
  exact ⟨k, (Finset.mem_Icc.mp hk).1,
    Nat.add_le_of_le_sub (Nat.one_le_of_lt hK) (Finset.mem_Icc.mp hk).2, hEq.symm⟩

/-- For $K \ge 2$, the global step ratio $\rho$ is strictly positive. -/
theorem maxStepRatio_pos (G : NonuniformTimeGrid T K) (hK : 2 ≤ K) :
    0 < G.maxStepRatio hK :=
  calc 0 < G.stepRatio 1 le_rfl hK := G.stepRatio_pos 1 le_rfl hK
    _ ≤ G.maxStepRatio hK := G.stepRatio_le_maxStepRatio hK 1 le_rfl hK

end StepRatios

end NonuniformTimeGrid

/-! ### 5. Discrete Grid Function Operators -/

section GridOperators

/-- Shifted grid value $v^{k-\theta} = \theta v^{k-1} + (1 - \theta) v^k$. -/
def shiftedGridValue (v : ℕ → ℝ) (θ : ℝ) (k : ℕ) : ℝ :=
  θ * v (k - 1) + (1 - θ) * v k

/-- Definitional unfolding of `shiftedGridValue`. -/
theorem shiftedGridValue_def (v : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    shiftedGridValue v θ k = θ * v (k - 1) + (1 - θ) * v k :=
  rfl

/-- Backward difference operator $\nabla_\tau v^k = v^k - v^{k-1}$. -/
def backwardDiff (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  v k - v (k - 1)

/-- Definitional unfolding of `backwardDiff`. -/
theorem backwardDiff_def (v : ℕ → ℝ) (k : ℕ) :
    backwardDiff v k = v k - v (k - 1) :=
  rfl

/-- Expansion $v^{k-\theta} = v^{k-1} + (1 - \theta) \nabla_\tau v^k$. -/
theorem shiftedGridValue_eq_add_backwardDiff (v : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    shiftedGridValue v θ k = v (k - 1) + (1 - θ) * backwardDiff v k := by
  rw [shiftedGridValue_def, backwardDiff_def]
  ring

/-- Difference $v^k - v^{k-\theta} = \theta \nabla_\tau v^k$. -/
theorem sub_shiftedGridValue_eq (v : ℕ → ℝ) (θ : ℝ) (k : ℕ) :
    v k - shiftedGridValue v θ k = θ * backwardDiff v k := by
  rw [shiftedGridValue_def, backwardDiff_def]
  ring

end GridOperators

/-! ### 6. Mesh Regularity Conditions M1 and M2 -/

section MeshConditions

/-- Mesh condition **M1**: adjacent step ratios satisfy $\rho_k \le 3/2$ for all
$1 \le k \le K - 1$. -/
def MeshStepRatioBound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) : Prop :=
  ∀ k (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K), G.stepRatio k hk1 hkK ≤ 3 / 2

/-- Definitional unfolding of `MeshStepRatioBound`. -/
theorem meshStepRatioBound_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) :
    MeshStepRatioBound G =
      ∀ k (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K), G.stepRatio k hk1 hkK ≤ 3 / 2 :=
  rfl

/-- Characterization of `MeshStepRatioBound`. -/
@[simp, grind =]
theorem meshStepRatioBound_iff {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) :
    MeshStepRatioBound G ↔
      ∀ k (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K), G.stepRatio k hk1 hkK ≤ 3 / 2 :=
  Iff.rfl

/-- For $K \ge 2$, `MeshStepRatioBound G` is equivalent to $\rho \le 3/2$. -/
theorem meshStepRatioBound_iff_maxStepRatio_le {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (hK : 2 ≤ K) :
    MeshStepRatioBound G ↔ G.maxStepRatio hK ≤ 3 / 2 := by
  constructor
  · intro hM1
    obtain ⟨k, hk1, hkK, hk_eq⟩ := G.exists_stepRatio_eq_maxStepRatio hK
    rw [← hk_eq]
    exact hM1 k hk1 hkK
  · intro hmax k hk1 hkK
    exact (G.stepRatio_le_maxStepRatio hK k hk1 hkK).trans hmax

/-- Under **M1**, $\tau_k \le \frac{3}{2} \tau_{k+1}$ for all $1 \le k \le K - 1$. -/
theorem localStep_le_three_halves_succ {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    G.localStep k hk1 (Nat.le_of_succ_le hkK) ≤
      (3 / 2 : ℝ) * G.localStep (k + 1) (Nat.le_add_left 1 k) hkK := by
  have hpos := G.localStep_pos (k + 1) (Nat.le_add_left 1 k) hkK
  have hratio := hM1 k hk1 hkK
  rw [NonuniformTimeGrid.stepRatio_def, div_le_iff₀ hpos] at hratio
  exact hratio

/-- Under **M1**, $\frac{2}{3} \tau_k \le \tau_{k+1}$ (time steps decrease by at most $2/3$). -/
theorem two_thirds_localStep_le_succ {T : ℝ} {K : ℕ} {G : NonuniformTimeGrid T K}
    (hM1 : MeshStepRatioBound G) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    (2 / 3 : ℝ) * G.localStep k hk1 (Nat.le_of_succ_le hkK) ≤
      G.localStep (k + 1) (Nat.le_add_left 1 k) hkK := by
  linarith [localStep_le_three_halves_succ hM1 k hk1 hkK]

/-- Mesh condition **M2** (graded mesh regularity): there exist constants $C_1, C_2 > 0$ and a
grading exponent $\gamma \ge 1$ such that $\tau_n \le \tau \min\{1, C_1 t_n^{1 - 1/\gamma}\}$
for $1 \le n \le K$ and $t_n \le C_2 t_{n-1}$ for $2 \le n \le K$. -/
def MeshGradedRegularity {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) (γ C₁ C₂ : ℝ) : Prop :=
  0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ γ ∧
    (∀ n (hn1 : 1 ≤ n) (hnK : n ≤ K),
      G.localStep n hn1 hnK ≤ G.maxStep * min 1 (C₁ * (G.timeLevel n hnK) ^ (1 - 1 / γ))) ∧
    (∀ n (hn2 : 2 ≤ n) (hnK : n ≤ K),
      G.timeLevel n hnK ≤ C₂ * G.timeLevel (n - 1)
        (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hn2) Nat.zero_lt_one) hnK).le)

/-- Definitional unfolding of `MeshGradedRegularity`. -/
theorem meshGradedRegularity_def {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (γ C₁ C₂ : ℝ) :
    MeshGradedRegularity G γ C₁ C₂ =
      (0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ γ ∧
        (∀ n (hn1 : 1 ≤ n) (hnK : n ≤ K),
          G.localStep n hn1 hnK ≤
            G.maxStep * min 1 (C₁ * (G.timeLevel n hnK) ^ (1 - 1 / γ))) ∧
        (∀ n (hn2 : 2 ≤ n) (hnK : n ≤ K),
          G.timeLevel n hnK ≤ C₂ * G.timeLevel (n - 1)
            (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hn2) Nat.zero_lt_one) hnK).le)) :=
  rfl

/-- Characterization of `MeshGradedRegularity`. -/
@[simp, grind =]
theorem meshGradedRegularity_iff {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (γ C₁ C₂ : ℝ) :
    MeshGradedRegularity G γ C₁ C₂ ↔
      (0 < C₁ ∧ 0 < C₂ ∧ 1 ≤ γ ∧
        (∀ n (hn1 : 1 ≤ n) (hnK : n ≤ K),
          G.localStep n hn1 hnK ≤
            G.maxStep * min 1 (C₁ * (G.timeLevel n hnK) ^ (1 - 1 / γ))) ∧
        (∀ n (hn2 : 2 ≤ n) (hnK : n ≤ K),
          G.timeLevel n hnK ≤ C₂ * G.timeLevel (n - 1)
            (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.zero_lt_of_lt hn2) Nat.zero_lt_one) hnK).le)) :=
  Iff.rfl

end MeshConditions

/-! ### 7. Canonical Graded Temporal Meshes -/

section GradedTimeGrid

private lemma rpow_sub_rpow_le_mul_rpow {a b γ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hγ : 1 ≤ γ) :
    b ^ γ - a ^ γ ≤ γ * b ^ (γ - 1) * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp
  · rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hγ0 : γ ≠ 0 := by linarith
      rw [Real.zero_rpow hγ0, sub_zero, sub_zero, mul_assoc, ← Real.rpow_add_one hab_lt.ne',
        sub_add_cancel]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hab_lt.le γ) hγ
    · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ γ) (Set.Icc a b) := fun x hx ↦
        (Real.continuousAt_rpow_const x γ (Or.inl (ha_pos.trans_le hx.1).ne')).continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ico a b,
          HasDerivWithinAt (fun t : ℝ ↦ t ^ γ) (γ * x ^ (γ - 1)) (Set.Ici x) x := fun x hx ↦
        (Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans_le hx.1).ne')).hasDerivWithinAt
      have hbound : ∀ x ∈ Set.Ico a b, ‖γ * x ^ (γ - 1)‖ ≤ γ * b ^ (γ - 1) := by
        intro x hx
        have hx_pos : 0 < x := ha_pos.trans_le hx.1
        rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hx_pos.le _))]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hx_pos.le hx.2.le (sub_nonneg.mpr hγ)) (by linarith)
      have hmvt := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hbound b
        (Set.right_mem_Icc.mpr hab_lt.le)
      rw [Real.norm_eq_abs] at hmvt
      exact (le_abs_self _).trans hmvt

/-- Canonical graded temporal mesh $t_n = T (n / K)^\gamma$ for $T > 0$, $K \ge 1$, and
grading exponent $\gamma \ge 1$. -/
noncomputable def gradedTimeGrid {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {γ : ℝ} (hγ : 1 ≤ γ) : NonuniformTimeGrid T K where
  node i := T * ((i.1 : ℝ) / (K : ℝ)) ^ γ
  node_zero := by
    have hγ0 : γ ≠ 0 := by linarith
    simp [Real.zero_rpow hγ0]
  node_last := by
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hK0]
  strictMono_node := by
    intro i j hij
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hγ_pos : 0 < γ := by linarith
    refine mul_lt_mul_of_pos_left ?_ hT
    exact Real.rpow_lt_rpow (by positivity)
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hK_pos) hγ_pos

/-- Node evaluation formula for `gradedTimeGrid`. -/
@[simp]
theorem gradedTimeGrid_node {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {γ : ℝ} (hγ : 1 ≤ γ) (i : Fin (K + 1)) :
    (gradedTimeGrid hT hK hγ).node i = T * ((i.1 : ℝ) / (K : ℝ)) ^ γ :=
  rfl

/-- Time level formula $t_n = T (n / K)^\gamma$ for `gradedTimeGrid`. -/
theorem gradedTimeGrid_timeLevel {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {γ : ℝ} (hγ : 1 ≤ γ) (n : ℕ) (hn : n ≤ K) :
    (gradedTimeGrid hT hK hγ).timeLevel n hn = T * ((n : ℝ) / (K : ℝ)) ^ γ :=
  rfl

/-- Every graded temporal mesh with $\gamma \ge 1$ satisfies condition **M1** ($\rho \le 3/2$),
since convexity of $t \mapsto t^\gamma$ on $[0, \infty)$ implies $\tau_k \le \tau_{k+1}$, hence
$\rho_k \le 1 \le 3/2$. -/
theorem gradedTimeGrid_satisfies_M1 {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    MeshStepRatioBound (gradedTimeGrid hT hK hγ) := by
  intro k hk1 hkK
  let G := gradedTimeGrid hT hK hγ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hconv := convexOn_rpow hγ
  have ha_mem : ((k - 1 : ℕ) : ℝ) / (K : ℝ) ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hK_pos.le)
  have hb_mem : ((k + 1 : ℕ) : ℝ) / (K : ℝ) ∈ Set.Ici (0 : ℝ) :=
    Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg _) hK_pos.le)
  have hmid : (1 / 2 : ℝ) • (((k - 1 : ℕ) : ℝ) / (K : ℝ)) +
      (1 / 2 : ℝ) • (((k + 1 : ℕ) : ℝ) / (K : ℝ)) = (k : ℝ) / (K : ℝ) := by
    rw [smul_eq_mul, smul_eq_mul, Nat.cast_sub hk1]
    push_cast
    ring
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hineq := hconv.2 ha_mem hb_mem hhalf hhalf (by norm_num)
  rw [hmid, smul_eq_mul, smul_eq_mul] at hineq
  have hstep_le : G.localStep k hk1 (Nat.le_of_succ_le hkK) ≤
      G.localStep (k + 1) (Nat.le_add_left 1 k) hkK := by
    simp only [G, NonuniformTimeGrid.localStep_def, gradedTimeGrid_timeLevel,
      Nat.add_sub_cancel]
    have hpow_diff : ((k : ℝ) / (K : ℝ)) ^ γ - (((k - 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ ≤
        (((k + 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ - ((k : ℝ) / (K : ℝ)) ^ γ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hpow_diff hT.le
    linarith
  have hpos := G.localStep_pos (k + 1) (Nat.le_add_left 1 k) hkK
  have hratio_le_one : G.stepRatio k hk1 hkK ≤ 1 := by
    rw [NonuniformTimeGrid.stepRatio_def, div_le_one hpos]
    exact hstep_le
  linarith

/-- Every graded temporal mesh with $\gamma \ge 1$ satisfies condition **M2** with constants
$C_1 = \gamma T^{1/\gamma - 1}$ and $C_2 = 2^\gamma$. -/
theorem gradedTimeGrid_satisfies_M2 {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    MeshGradedRegularity (gradedTimeGrid hT hK hγ) γ (γ * T ^ (1 / γ - 1)) (2 ^ γ) := by
  let G := gradedTimeGrid hT hK hγ
  have hγ_pos : 0 < γ := by linarith
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  refine ⟨mul_pos hγ_pos (Real.rpow_pos_of_pos hT _),
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) γ, hγ, ?_, ?_⟩
  · intro n hn1 hnK
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hq_pos : 0 < (n : ℝ) / (K : ℝ) := div_pos hn_pos hK_pos
    have hmin1 : G.localStep n hn1 hnK ≤ G.maxStep * 1 := by
      rw [mul_one]
      exact G.localStep_le_maxStep n hn1 hnK
    have hstep_ub : G.localStep n hn1 hnK ≤
        (T / (K : ℝ)) * (γ * ((n : ℝ) / (K : ℝ)) ^ (γ - 1)) := by
      simp only [G, NonuniformTimeGrid.localStep_def, gradedTimeGrid_timeLevel]
      have hdiff := rpow_sub_rpow_le_mul_rpow
        (div_nonneg (Nat.cast_nonneg (n - 1)) hK_pos.le)
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) hK_pos.le) hγ
      have hsub_eq : (n : ℝ) / (K : ℝ) - ((n - 1 : ℕ) : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
        rw [Nat.cast_sub hn1]
        push_cast
        ring
      rw [hsub_eq] at hdiff
      calc T * ((n : ℝ) / (K : ℝ)) ^ γ - T * (((n - 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ
          = T * (((n : ℝ) / (K : ℝ)) ^ γ - (((n - 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ) := by ring
        _ ≤ T * (γ * ((n : ℝ) / (K : ℝ)) ^ (γ - 1) * (1 / (K : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiff hT.le
        _ = (T / (K : ℝ)) * (γ * ((n : ℝ) / (K : ℝ)) ^ (γ - 1)) := by ring
    have hC1_eq : (γ * T ^ (1 / γ - 1)) * (G.timeLevel n hnK) ^ (1 - 1 / γ) =
        γ * ((n : ℝ) / (K : ℝ)) ^ (γ - 1) := by
      rw [gradedTimeGrid_timeLevel,
        Real.mul_rpow hT.le (Real.rpow_nonneg hq_pos.le γ),
        ← Real.rpow_mul hq_pos.le]
      have hexp1 : γ * (1 - 1 / γ) = γ - 1 := by
        have hγ0 : γ ≠ 0 := hγ_pos.ne'
        field_simp
      rw [hexp1, show (γ * T ^ (1 / γ - 1)) * (T ^ (1 - 1 / γ) * ((n : ℝ) / (K : ℝ)) ^ (γ - 1)) =
        γ * (T ^ (1 / γ - 1) * T ^ (1 - 1 / γ)) * ((n : ℝ) / (K : ℝ)) ^ (γ - 1) by ring,
        ← Real.rpow_add hT, show (1 / γ - 1) + (1 - 1 / γ) = 0 by ring,
        Real.rpow_zero, mul_one]
    have hmin2 : G.localStep n hn1 hnK ≤
        G.maxStep * ((γ * T ^ (1 / γ - 1)) * (G.timeLevel n hnK) ^ (1 - 1 / γ)) := by
      rw [hC1_eq]
      refine hstep_ub.trans (mul_le_mul_of_nonneg_right (G.T_div_K_le_maxStep hK) ?_)
      exact mul_nonneg hγ_pos.le (Real.rpow_nonneg hq_pos.le _)
    rw [mul_min_of_nonneg _ _ G.maxStep_nonneg]
    exact le_min hmin1 hmin2
  · intro n hn2 hnK
    simp only [gradedTimeGrid_timeLevel]
    have hn_le : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      have hn2_r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hdiv_le : (n : ℝ) / (K : ℝ) ≤ 2 * (((n - 1 : ℕ) : ℝ) / (K : ℝ)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hn_le hK_pos.le
    have hpow_le : ((n : ℝ) / (K : ℝ)) ^ γ ≤
        (2 : ℝ) ^ γ * (((n - 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ := by
      rw [← Real.mul_rpow (by norm_num) (div_nonneg (Nat.cast_nonneg (n - 1)) hK_pos.le)]
      exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg n) hK_pos.le) hdiv_le hγ_pos.le
    calc T * ((n : ℝ) / (K : ℝ)) ^ γ
        ≤ T * ((2 : ℝ) ^ γ * (((n - 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ) :=
          mul_le_mul_of_nonneg_left hpow_le hT.le
      _ = (2 : ℝ) ^ γ * (T * (((n - 1 : ℕ) : ℝ) / (K : ℝ)) ^ γ) := by ring

/-- Exact initial step size formula $\tau_1 = T K^{-\gamma}$ for `gradedTimeGrid`. -/
theorem gradedTimeGrid_firstStep {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {γ : ℝ} (hγ : 1 ≤ γ) :
    (gradedTimeGrid hT hK hγ).localStep 1 le_rfl hK = T * (K : ℝ) ^ (-γ) := by
  rw [NonuniformTimeGrid.localStep_def, gradedTimeGrid_timeLevel,
    (gradedTimeGrid hT hK hγ).timeLevel_zero, sub_zero]
  simp [Real.inv_rpow (Nat.cast_nonneg K), Real.rpow_neg (Nat.cast_nonneg K)]

/-- Optimal grading identity: when $\gamma = 2 / \alpha$ ($0 < \alpha \le 2$), the initial step
satisfies $\tau_1^\alpha = T^\alpha K^{-2}$. -/
theorem gradedTimeGrid_firstStep_rpow {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    ((gradedTimeGrid hT hK ((one_le_div hα0).mpr hα2)).localStep 1 le_rfl hK) ^ α =
      T ^ α * (K : ℝ) ^ (-2 : ℝ) := by
  rw [gradedTimeGrid_firstStep,
    Real.mul_rpow hT.le (Real.rpow_nonneg (Nat.cast_nonneg K) _),
    ← Real.rpow_mul (Nat.cast_nonneg K)]
  have hexp : -(2 / α) * α = -2 := by
    have hα_ne : α ≠ 0 := hα0.ne'
    field_simp
  rw [hexp]

/-- Uniform mesh specialization ($\gamma = 1$): every local step equals $T / K$. -/
theorem gradedTimeGrid_one_localStep {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    (gradedTimeGrid hT hK le_rfl).localStep k hk1 hkK = T / (K : ℝ) := by
  simp only [NonuniformTimeGrid.localStep_def, gradedTimeGrid_timeLevel, Real.rpow_one]
  rw [Nat.cast_sub hk1]
  push_cast
  ring

/-- Uniform mesh specialization ($\gamma = 1$): the maximum step size equals $T / K$. -/
theorem gradedTimeGrid_one_maxStep {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K) :
    (gradedTimeGrid hT hK le_rfl).maxStep = T / (K : ℝ) := by
  obtain ⟨k, hk1, hkK, hk_eq⟩ := (gradedTimeGrid hT hK le_rfl).exists_localStep_eq_maxStep hK
  rw [← hk_eq, gradedTimeGrid_one_localStep]

/-- Uniform mesh specialization ($\gamma = 1$): every adjacent step ratio equals $1$. -/
theorem gradedTimeGrid_one_stepRatio {T : ℝ} (hT : 0 < T) {K : ℕ} (_hK : 2 ≤ K)
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k + 1 ≤ K) :
    (gradedTimeGrid hT (by omega : 1 ≤ K) le_rfl).stepRatio k hk1 hkK = 1 := by
  rw [NonuniformTimeGrid.stepRatio_def, gradedTimeGrid_one_localStep, gradedTimeGrid_one_localStep]
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  exact div_self (div_pos hT hK_pos).ne'

/-- Uniform mesh specialization ($\gamma = 1$) satisfies **M2** with $C_1 = 1$ and $C_2 = 2$. -/
theorem gradedTimeGrid_one_satisfies_M2 {T : ℝ} (hT : 0 < T) {K : ℕ} (hK : 1 ≤ K) :
    MeshGradedRegularity (gradedTimeGrid hT hK le_rfl) 1 1 2 := by
  have h := gradedTimeGrid_satisfies_M2 hT hK le_rfl
  simpa using h

end GradedTimeGrid

/-! ### 8. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Benchmark graded mesh at $T = 1$, $K = 8$, and $\gamma = 2 / \alpha = 4$ (for $\alpha = 1/2$).
-/
noncomputable def benchmarkGradedGrid : NonuniformTimeGrid 1 8 :=
  gradedTimeGrid zero_lt_one (by decide) (by norm_num : (1 : ℝ) ≤ 4)

/-- Definitional unfolding of `benchmarkGradedGrid`. -/
theorem benchmarkGradedGrid_def :
    benchmarkGradedGrid =
      gradedTimeGrid zero_lt_one (by decide) (by norm_num : (1 : ℝ) ≤ 4) := rfl

/-- At $\alpha = 1/2$, the shifted offset parameter is $\theta = 1/4 \in (0, 1/2)$. -/
theorem benchmarkGradedGrid_offsetParam :
    offsetParam (1 / 2) = 1 / 4 ∧ 0 < offsetParam (1 / 2) ∧ offsetParam (1 / 2) < 1 / 2 := by
  refine ⟨by norm_num [offsetParam_def], offsetParam_pos (by norm_num),
    offsetParam_lt_half (by norm_num)⟩

/-- The benchmark graded mesh satisfies **M1** ($\rho \le 3/2$). -/
theorem benchmarkGradedGrid_satisfies_M1 : MeshStepRatioBound benchmarkGradedGrid :=
  gradedTimeGrid_satisfies_M1 zero_lt_one (by decide) (by norm_num : (1 : ℝ) ≤ 4)

/-- The benchmark graded mesh satisfies **M2** with $\gamma = 4$, $C_1 = 4$, and $C_2 = 16$. -/
theorem benchmarkGradedGrid_satisfies_M2 :
    MeshGradedRegularity benchmarkGradedGrid 4 4 16 := by
  have h := gradedTimeGrid_satisfies_M2 zero_lt_one (by decide : 1 ≤ 8) (by norm_num : (1 : ℝ) ≤ 4)
  have hC1 : (4 : ℝ) * (1 : ℝ) ^ (1 / (4 : ℝ) - 1) = 4 := by norm_num
  have hC2 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
  rw [hC1, hC2] at h
  exact h

/-- On the benchmark graded mesh ($T = 1, K = 8, \gamma = 4$), the initial step is $\tau_1 = 1/4096$
and satisfies $\tau_1^{1/2} = 1/64 = T^{1/2} K^{-2}$. -/
theorem benchmarkGradedGrid_firstStep :
    benchmarkGradedGrid.localStep 1 le_rfl (by decide) = 1 / 4096 ∧
      (benchmarkGradedGrid.localStep 1 le_rfl (by decide)) ^ (1 / 2 : ℝ) = 1 / 64 := by
  have h1 : benchmarkGradedGrid.localStep 1 le_rfl (by decide) = 1 / 4096 := by
    rw [benchmarkGradedGrid, gradedTimeGrid_firstStep]
    norm_num
  refine ⟨h1, ?_⟩
  rw [h1]
  norm_num

/-- On the benchmark graded mesh ($T = 1, K = 8, \gamma = 4$), the final step is
$\tau_8 = 1695 / 4096$, illustrating strong clustering near $t = 0$. -/
theorem benchmarkGradedGrid_lastStep :
    benchmarkGradedGrid.localStep 8 (by decide) le_rfl = 1695 / 4096 := by
  rw [benchmarkGradedGrid, NonuniformTimeGrid.localStep_def, gradedTimeGrid_timeLevel,
    gradedTimeGrid_timeLevel]
  norm_num

/-- Sharpness witness failing **M1**: a 3-step geometric grid on $[0, 1]$ with nodes
$0 < 4/7 < 6/7 < 1$ and step sizes $4/7, 2/7, 1/7$ has constant adjacent step ratio
$\rho_1 = \rho_2 = 2 > 3/2$. -/
noncomputable def geometricRatioTwoGrid : NonuniformTimeGrid 1 3 where
  node i := ![0, 4 / 7, 6 / 7, 1] i
  node_zero := by norm_num
  node_last := by norm_num
  strictMono_node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- The geometric grid `geometricRatioTwoGrid` has adjacent step ratio $\rho_1 = 2$, global step
ratio $\rho = 2$, and violates `MeshStepRatioBound` (**M1**). -/
theorem geometricRatioTwoGrid_not_M1 :
    geometricRatioTwoGrid.stepRatio 1 le_rfl (by decide) = 2 ∧
      geometricRatioTwoGrid.maxStepRatio (by decide) = 2 ∧
      ¬ MeshStepRatioBound geometricRatioTwoGrid := by
  have h1 : geometricRatioTwoGrid.stepRatio 1 le_rfl (by decide) = 2 := by
    rw [NonuniformTimeGrid.stepRatio_def, NonuniformTimeGrid.localStep_def,
      NonuniformTimeGrid.localStep_def]
    simp [geometricRatioTwoGrid]
    norm_num
  have h2 : geometricRatioTwoGrid.stepRatio 2 (by decide) le_rfl = 2 := by
    rw [NonuniformTimeGrid.stepRatio_def, NonuniformTimeGrid.localStep_def,
      NonuniformTimeGrid.localStep_def]
    simp [geometricRatioTwoGrid]
    norm_num
  have hmax : geometricRatioTwoGrid.maxStepRatio (by decide) = 2 := by
    obtain ⟨k, hk1, hkK, hk_eq⟩ :=
      geometricRatioTwoGrid.exists_stepRatio_eq_maxStepRatio (by decide)
    rw [← hk_eq]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨h1, hmax, fun hM1 ↦ ?_⟩
  have hle := hM1 1 le_rfl (by decide)
  linarith

/-- Sharpness witness attaining equality in **M1**: a 3-step grid on $[0, 1]$ with nodes
$0 < 9/19 < 15/19 < 1$ and step sizes $9/19, 6/19, 4/19$ attains $\rho_1 = \rho_2 = 3/2$ and
satisfies `MeshStepRatioBound`. -/
noncomputable def boundaryRatioGrid : NonuniformTimeGrid 1 3 where
  node i := ![0, 9 / 19, 15 / 19, 1] i
  node_zero := by norm_num
  node_last := by norm_num
  strictMono_node := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num

/-- The boundary grid `boundaryRatioGrid` satisfies `MeshStepRatioBound` (**M1**) with exact
equality $\rho_1 = \rho = 3/2$. -/
theorem boundaryRatioGrid_satisfies_M1 :
    boundaryRatioGrid.stepRatio 1 le_rfl (by decide) = 3 / 2 ∧
      boundaryRatioGrid.maxStepRatio (by decide) = 3 / 2 ∧
      MeshStepRatioBound boundaryRatioGrid := by
  have h1 : boundaryRatioGrid.stepRatio 1 le_rfl (by decide) = 3 / 2 := by
    rw [NonuniformTimeGrid.stepRatio_def, NonuniformTimeGrid.localStep_def,
      NonuniformTimeGrid.localStep_def]
    simp [boundaryRatioGrid]
    norm_num
  have h2 : boundaryRatioGrid.stepRatio 2 (by decide) le_rfl = 3 / 2 := by
    rw [NonuniformTimeGrid.stepRatio_def, NonuniformTimeGrid.localStep_def,
      NonuniformTimeGrid.localStep_def]
    simp [boundaryRatioGrid]
    norm_num
  have hmax : boundaryRatioGrid.maxStepRatio (by decide) = 3 / 2 := by
    obtain ⟨k, hk1, hkK, hk_eq⟩ :=
      boundaryRatioGrid.exists_stepRatio_eq_maxStepRatio (by decide)
    rw [← hk_eq]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact h1
    · exact h2
  refine ⟨h1, hmax, ?_⟩
  rw [meshStepRatioBound_iff_maxStepRatio_le boundaryRatioGrid (by decide)]
  exact hmax.le

end Witnesses

end

end Papers.arxiv_2605_01305
