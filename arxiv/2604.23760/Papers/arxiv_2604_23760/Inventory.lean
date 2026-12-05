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

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2604_23760.InfiniteHorizon
public import Papers.arxiv_2604_23760.FiniteHorizon

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lost-Sales Inventory Management Example and HMM Demand-Regime Model

This module formalizes the numerical benchmark from Section IV of
Polatov and Sabag (`arXiv:2604.23760`) under standard Lean axioms: the lost-sales inventory
management control system on bounded finite state, order, and demand grids, the Zipkin (2008)
cost and discount parameter instantiation ($h = 1$, $p = 9$, $\gamma = 0.995$), the resulting
instantiations of the paper's Regret–Bellman contraction, value iteration, and infinite- and
finite-horizon dynamic programming optimality theorems, and the two-state Hidden Markov Model
(HMM) regime transition matrix with persistence probability $0.9$.

## Main declarations

* `Papers.arxiv_2604_23760.inventoryNextLevel`,
  `Papers.arxiv_2604_23760.inventoryNextLevel_val_of_le`: lost-sales inventory level update
  $s_{t+1} = \min(S_{\max}, (s_t - w_t)^+ + a_t)$ on `Fin (maxState + 1)` and exact agreement
  with $(s_t - w_t)^+ + a_t$ below capacity.
* `Papers.arxiv_2604_23760.inventoryStageCost`,
  `Papers.arxiv_2604_23760.inventoryReward`,
  `Papers.arxiv_2604_23760.abs_inventoryReward_le`: holding plus lost-sales penalty cost
  $c(s, a, w) = h(s - w)^+ + p(w - s)^+$, negated stage reward $r(s, a, w) = -c(s, a, w)$, and
  uniform stage-reward bound $h S_{\max} + p W_{\max}$.
* `Papers.arxiv_2604_23760.inventorySystem`,
  `Papers.arxiv_2604_23760.inventorySystem_rewardBound_le`: `DistDrivenSystem` instantiation of
  the lost-sales inventory problem and uniform `rewardBound` upper bound.
* `Papers.arxiv_2604_23760.zipkinHoldingCost`,
  `Papers.arxiv_2604_23760.zipkinPenaltyCost`,
  `Papers.arxiv_2604_23760.zipkinDiscountFactor`,
  `Papers.arxiv_2604_23760.zipkinInventorySystem`,
  `Papers.arxiv_2604_23760.zipkinInventorySystem_contractingWith`,
  `Papers.arxiv_2604_23760.zipkinInventorySystem_tendsto_valueIteration`,
  `Papers.arxiv_2604_23760.zipkinInventorySystem_optimalTrackingRegret_eq`,
  `Papers.arxiv_2604_23760.zipkinInventorySystem_finiteOptimalTrackingRegret_eq`: Zipkin (2008)
  benchmark parameters ($h = 1$, $p = 9$, $\gamma = 199/200$) and instantiations of the
  contraction, value-iteration, and infinite- and finite-horizon dynamic-programming optimality
  theorems.
* `Papers.arxiv_2604_23760.hmmRegimeTransition`,
  `Papers.arxiv_2604_23760.hmmRegimeTransition_row_sum`,
  `Papers.arxiv_2604_23760.hmmRegimeTransition_col_sum`,
  `Papers.arxiv_2604_23760.hmmRegimeTransition_stationary_uniform`: two-state HMM demand-regime
  transition matrix with persistence probability $0.9$, doubly-stochastic row/column sums, and
  uniform stationary distribution $(1/2, 1/2)$.

## Source correspondence

* Section IV (lost-sales inventory model and Zipkin (2008) parameters): `inventoryNextLevel`,
  `inventoryNextLevel_val_of_le`, `inventoryStageCost`, `inventoryReward`, `inventorySystem`,
  `zipkinHoldingCost`, `zipkinPenaltyCost`, `zipkinDiscountFactor`, `zipkinInventorySystem`,
  `zipkinInventorySystem_contractingWith`, `zipkinInventorySystem_tendsto_valueIteration`,
  `zipkinInventorySystem_optimalTrackingRegret_eq`,
  `zipkinInventorySystem_finiteOptimalTrackingRegret_eq`.
* Section IV (two-state HMM demand-regime model): `hmmRegimeTransition`,
  `hmmRegimeTransition_nonneg`, `hmmRegimeTransition_row_sum`, `hmmRegimeTransition_col_sum`,
  `hmmRegimeTransition_stationary_uniform`, `hmmRegimeTransition_self_mul`.
-/

public section

namespace Papers.arxiv_2604_23760

/-! ### 1. Lost-sales inventory dynamics, stage cost, and stage reward -/

/-- Next inventory level $s_{t+1} = \min(S_{\max}, (s_t - w_t)^+ + a_t)$ on the bounded grid
`Fin (maxState + 1)` with maximum stock `maxState`, maximum order `maxOrder`, and maximum demand
`maxDemand`. -/
def inventoryNextLevel (maxState maxOrder maxDemand : ℕ) (s : Fin (maxState + 1))
    (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) : Fin (maxState + 1) :=
  ⟨min maxState ((s.val - w.val) + a.val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Definitional unfolding of `inventoryNextLevel`. -/
lemma inventoryNextLevel_def (maxState maxOrder maxDemand : ℕ) (s : Fin (maxState + 1))
    (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) :
    inventoryNextLevel maxState maxOrder maxDemand s a w =
      ⟨min maxState ((s.val - w.val) + a.val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩ := by
  rfl

/-- Numeric value of `inventoryNextLevel` in `ℕ`. -/
@[simp] theorem inventoryNextLevel_val (maxState maxOrder maxDemand : ℕ) (s : Fin (maxState + 1))
    (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) :
    (inventoryNextLevel maxState maxOrder maxDemand s a w).val =
      min maxState ((s.val - w.val) + a.val) := by
  rfl

/-- Whenever post-demand stock plus order does not exceed `maxState`, `inventoryNextLevel`
agrees identically with $s_{t+1} = (s_t - w_t)^+ + a_t$. -/
theorem inventoryNextLevel_val_of_le {maxState maxOrder maxDemand : ℕ}
    (s : Fin (maxState + 1)) (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1))
    (hle : (s.val - w.val) + a.val ≤ maxState) :
    (inventoryNextLevel maxState maxOrder maxDemand s a w).val = (s.val - w.val) + a.val := by
  simp [Nat.min_eq_right hle]

/-- Sufficient condition `s.val + a.val ≤ maxState` for exact agreement with
$s_{t+1} = (s_t - w_t)^+ + a_t$ uniformly across all demands `w`. -/
theorem inventoryNextLevel_val_of_add_le {maxState maxOrder maxDemand : ℕ}
    (s : Fin (maxState + 1)) (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1))
    (hle : s.val + a.val ≤ maxState) :
    (inventoryNextLevel maxState maxOrder maxDemand s a w).val = (s.val - w.val) + a.val := by
  refine inventoryNextLevel_val_of_le s a w ?_
  have hsub : s.val - w.val ≤ s.val := Nat.sub_le s.val w.val
  linarith

/-- With zero order `a.val = 0`, the next inventory level is always `(s - w)^+`. -/
theorem inventoryNextLevel_val_of_order_zero {maxState maxOrder maxDemand : ℕ}
    (s : Fin (maxState + 1)) {a : Fin (maxOrder + 1)} (ha : a.val = 0)
    (w : Fin (maxDemand + 1)) :
    (inventoryNextLevel maxState maxOrder maxDemand s a w).val = s.val - w.val := by
  have hs : s.val ≤ maxState := Nat.le_of_lt_succ s.isLt
  have hsub : s.val - w.val ≤ maxState := le_trans (Nat.sub_le s.val w.val) hs
  rw [inventoryNextLevel_val_of_le s a w (by simp [ha, hsub]), ha, Nat.add_zero]

/-- Lost-sales inventory stage cost $c(s, a, w) = h (s - w)^+ + p (w - s)^+$ with holding cost
`h` and lost-sales penalty `p`. -/
def inventoryStageCost (h p : ℝ) (s w : ℕ) : ℝ :=
  h * ((s - w : ℕ) : ℝ) + p * ((w - s : ℕ) : ℝ)

/-- Definitional unfolding of `inventoryStageCost`. -/
lemma inventoryStageCost_def (h p : ℝ) (s w : ℕ) :
    inventoryStageCost h p s w = h * ((s - w : ℕ) : ℝ) + p * ((w - s : ℕ) : ℝ) := by
  rfl

/-- Stage cost vanishes when stock equals demand. -/
@[simp] theorem inventoryStageCost_self (h p : ℝ) (s : ℕ) : inventoryStageCost h p s s = 0 := by
  simp [inventoryStageCost]

/-- When stock satisfies `w ≤ s`, no sales are lost and only holding cost `h * (s - w)` is
incurred. -/
theorem inventoryStageCost_of_ge (h p : ℝ) {s w : ℕ} (hsw : w ≤ s) :
    inventoryStageCost h p s w = h * ((s - w : ℕ) : ℝ) := by
  simp [inventoryStageCost, Nat.sub_eq_zero_of_le hsw]

/-- When stock satisfies `s ≤ w`, no inventory remains and only lost-sales penalty `p * (w - s)`
is incurred. -/
theorem inventoryStageCost_of_le (h p : ℝ) {s w : ℕ} (hsw : s ≤ w) :
    inventoryStageCost h p s w = p * ((w - s : ℕ) : ℝ) := by
  simp [inventoryStageCost, Nat.sub_eq_zero_of_le hsw]

/-- Stage cost is non-negative whenever holding and penalty parameters satisfy `0 ≤ h` and
`0 ≤ p`. -/
theorem inventoryStageCost_nonneg {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s w : ℕ) :
    0 ≤ inventoryStageCost h p s w := by
  rw [inventoryStageCost_def]
  have h1 : 0 ≤ h * ((s - w : ℕ) : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
  have h2 : 0 ≤ p * ((w - s : ℕ) : ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
  linarith

/-- Uniform upper bound on `inventoryStageCost` over `s ≤ Smax` and `w ≤ Wmax`. -/
theorem inventoryStageCost_le {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) {Smax Wmax s w : ℕ}
    (hs : s ≤ Smax) (hw : w ≤ Wmax) :
    inventoryStageCost h p s w ≤ h * (Smax : ℝ) + p * (Wmax : ℝ) := by
  rw [inventoryStageCost_def]
  have hsw : ((s - w : ℕ) : ℝ) ≤ (Smax : ℝ) := by
    exact_mod_cast le_trans (Nat.sub_le s w) hs
  have hws : ((w - s : ℕ) : ℝ) ≤ (Wmax : ℝ) := by
    exact_mod_cast le_trans (Nat.sub_le w s) hw
  have h1 : h * ((s - w : ℕ) : ℝ) ≤ h * (Smax : ℝ) := mul_le_mul_of_nonneg_left hsw hh
  have h2 : p * ((w - s : ℕ) : ℝ) ≤ p * (Wmax : ℝ) := mul_le_mul_of_nonneg_left hws hp
  linarith

/-- Lost-sales inventory stage reward $r(s, a, w) = -c(s, a, w)$, converting cost minimization
into reward maximization. -/
def inventoryReward (h p : ℝ) (s w : ℕ) : ℝ :=
  -inventoryStageCost h p s w

/-- Definitional unfolding of `inventoryReward`. -/
lemma inventoryReward_def (h p : ℝ) (s w : ℕ) :
    inventoryReward h p s w = -inventoryStageCost h p s w := by
  rfl

/-- Stage reward vanishes when stock equals demand. -/
@[simp] theorem inventoryReward_self (h p : ℝ) (s : ℕ) : inventoryReward h p s s = 0 := by
  simp [inventoryReward]

/-- Stage reward is non-positive whenever `0 ≤ h` and `0 ≤ p`. -/
theorem inventoryReward_nonpos {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s w : ℕ) :
    inventoryReward h p s w ≤ 0 := by
  rw [inventoryReward_def]
  linarith [inventoryStageCost_nonneg hh hp s w]

/-- Absolute stage reward equals stage cost when `0 ≤ h` and `0 ≤ p`. -/
theorem abs_inventoryReward_eq_stageCost {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (s w : ℕ) :
    |inventoryReward h p s w| = inventoryStageCost h p s w := by
  rw [inventoryReward_def, abs_neg, abs_of_nonneg (inventoryStageCost_nonneg hh hp s w)]

/-- Uniform upper bound $|r(s, a, w)| \le h S_{\max} + p W_{\max}$ on the grid
`Fin (maxState + 1) × Fin (maxDemand + 1)`. -/
theorem abs_inventoryReward_le {maxState maxDemand : ℕ} {h p : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p)
    (s : Fin (maxState + 1)) (w : Fin (maxDemand + 1)) :
    |inventoryReward h p s.val w.val| ≤ h * (maxState : ℝ) + p * (maxDemand : ℝ) := by
  rw [abs_inventoryReward_eq_stageCost hh hp s.val w.val]
  exact inventoryStageCost_le hh hp (Nat.le_of_lt_succ s.isLt) (Nat.le_of_lt_succ w.isLt)

/-! ### 2. `DistDrivenSystem` instantiation for lost-sales inventory control -/

/-- Lost-sales inventory management problem formulated as a finite-alphabet `DistDrivenSystem`
on inventory states `Fin (maxState + 1)`, orders `Fin (maxOrder + 1)`, and demands
`Fin (maxDemand + 1)`. -/
def inventorySystem (maxState maxOrder maxDemand : ℕ) (h p : ℝ) :
    DistDrivenSystem (Fin (maxState + 1)) (Fin (maxOrder + 1)) (Fin (maxDemand + 1)) where
  step s a w := inventoryNextLevel maxState maxOrder maxDemand s a w
  reward s _ w := inventoryReward h p s.val w.val

/-- Transition projection of `inventorySystem`. -/
@[simp] theorem inventorySystem_step (maxState maxOrder maxDemand : ℕ) (h p : ℝ)
    (s : Fin (maxState + 1)) (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) :
    (inventorySystem maxState maxOrder maxDemand h p).step s a w =
      inventoryNextLevel maxState maxOrder maxDemand s a w := by
  rfl

/-- Stage-reward projection of `inventorySystem`. -/
@[simp] theorem inventorySystem_reward (maxState maxOrder maxDemand : ℕ) (h p : ℝ)
    (s : Fin (maxState + 1)) (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) :
    (inventorySystem maxState maxOrder maxDemand h p).reward s a w =
      inventoryReward h p s.val w.val := by
  rfl

/-- Uniform upper bound $(R_{\max}) \le h S_{\max} + p W_{\max}$ on the `rewardBound` of
`inventorySystem` for `0 ≤ h` and `0 ≤ p`. -/
theorem inventorySystem_rewardBound_le (maxState maxOrder maxDemand : ℕ) {h p : ℝ}
    (hh : 0 ≤ h) (hp : 0 ≤ p) :
    (inventorySystem maxState maxOrder maxDemand h p).rewardBound ≤
      h * (maxState : ℝ) + p * (maxDemand : ℝ) := by
  have hnonneg : 0 ≤ h * (maxState : ℝ) + p * (maxDemand : ℝ) := by
    have h1 : 0 ≤ h * (maxState : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
    have h2 : 0 ≤ p * (maxDemand : ℝ) := mul_nonneg hp (Nat.cast_nonneg _)
    linarith
  let cNN : NNReal := ⟨h * (maxState : ℝ) + p * (maxDemand : ℝ), hnonneg⟩
  rw [(inventorySystem maxState maxOrder maxDemand h p).rewardBound_def]
  change (((Finset.univ :
      Finset (Fin (maxState + 1) × Fin (maxOrder + 1) × Fin (maxDemand + 1))).sup fun q ↦
        ‖(inventorySystem maxState maxOrder maxDemand h p).reward q.1 q.2.1 q.2.2‖₊ : NNReal) :
      ℝ) ≤ (cNN : ℝ)
  rw [NNReal.coe_le_coe]
  refine Finset.sup_le fun q _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, inventorySystem_reward]
  exact abs_inventoryReward_le hh hp q.1 q.2.2

/-- Explicit upper bound on the absolute $\gamma$-discounted return of any policy on
`inventorySystem` for $0 \le \gamma < 1$. -/
theorem inventorySystem_abs_discountedReturn_le (maxState maxOrder maxDemand : ℕ) {h p γ : ℝ}
    (hh : 0 ≤ h) (hp : 0 ≤ p) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s₀ : Fin (maxState + 1))
    (π : Policy (Fin (maxState + 1)) (Fin (maxOrder + 1)) (Fin (maxDemand + 1)))
    (w : ℕ → Fin (maxDemand + 1)) :
    |(inventorySystem maxState maxOrder maxDemand h p).discountedReturn γ s₀ π w| ≤
      (h * (maxState : ℝ) + p * (maxDemand : ℝ)) / (1 - γ) := by
  have hγabs : |γ| < 1 := by rwa [abs_of_nonneg hγ₀]
  have hret := (inventorySystem maxState maxOrder maxDemand h p).abs_discountedReturn_le
    hγabs s₀ π w
  rw [abs_of_nonneg hγ₀] at hret
  refine hret.trans ?_
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  exact inventorySystem_rewardBound_le maxState maxOrder maxDemand hh hp

/-- Whenever `1 ≤ maxState` and `1 ≤ maxOrder`, `inventorySystem` has action-dependent state
transitions (`step 0 0 0 ≠ step 0 1 0`), witnessing that inventory dynamics genuinely depend on
the order action. -/
theorem inventorySystem_step_action_dependent {maxState maxOrder : ℕ} (maxDemand : ℕ) (h p : ℝ)
    (hS : 1 ≤ maxState) (hA : 1 ≤ maxOrder) :
    (inventorySystem maxState maxOrder maxDemand h p).step 0 ⟨0, Nat.zero_lt_succ _⟩ 0 ≠
      (inventorySystem maxState maxOrder maxDemand h p).step 0 ⟨1, Nat.succ_lt_succ hA⟩ 0 := by
  intro heq
  have hval := congrArg Fin.val heq
  simp [Nat.min_eq_right hS] at hval

/-! ### 3. Zipkin (2008) parameter instantiation and DP theorem instantiations -/

/-- Holding cost $h = 1$ from Zipkin (2008) used in Section IV. -/
def zipkinHoldingCost : ℝ := 1

/-- Definitional unfolding of `zipkinHoldingCost`. -/
lemma zipkinHoldingCost_def : zipkinHoldingCost = 1 := by rfl

/-- Non-negativity `0 ≤ zipkinHoldingCost`. -/
theorem zipkinHoldingCost_nonneg : 0 ≤ zipkinHoldingCost := by
  rw [zipkinHoldingCost_def]; norm_num

/-- Lost-sales penalty $p = 9$ from Zipkin (2008) used in Section IV. -/
def zipkinPenaltyCost : ℝ := 9

/-- Definitional unfolding of `zipkinPenaltyCost`. -/
lemma zipkinPenaltyCost_def : zipkinPenaltyCost = 9 := by rfl

/-- Non-negativity `0 ≤ zipkinPenaltyCost`. -/
theorem zipkinPenaltyCost_nonneg : 0 ≤ zipkinPenaltyCost := by
  rw [zipkinPenaltyCost_def]; norm_num

/-- Discount factor $\gamma = 0.995 = 199 / 200$ from Zipkin (2008) used in Section IV. -/
noncomputable def zipkinDiscountFactor : ℝ := 199 / 200

/-- Definitional unfolding of `zipkinDiscountFactor`. -/
lemma zipkinDiscountFactor_def : zipkinDiscountFactor = 199 / 200 := by rfl

/-- Non-negativity `0 ≤ zipkinDiscountFactor`. -/
theorem zipkinDiscountFactor_nonneg : 0 ≤ zipkinDiscountFactor := by
  rw [zipkinDiscountFactor_def]; norm_num

/-- Strict contraction inequality `zipkinDiscountFactor < 1`. -/
theorem zipkinDiscountFactor_lt_one : zipkinDiscountFactor < 1 := by
  rw [zipkinDiscountFactor_def]; norm_num

/-- Absolute contraction bound `|zipkinDiscountFactor| < 1`. -/
theorem abs_zipkinDiscountFactor_lt_one : |zipkinDiscountFactor| < 1 := by
  rw [zipkinDiscountFactor_def]; norm_num

/-- Lost-sales inventory system instantiated with the Zipkin (2008) cost parameters $h = 1$ and
$p = 9$. -/
def zipkinInventorySystem (maxState maxOrder maxDemand : ℕ) :
    DistDrivenSystem (Fin (maxState + 1)) (Fin (maxOrder + 1)) (Fin (maxDemand + 1)) :=
  inventorySystem maxState maxOrder maxDemand zipkinHoldingCost zipkinPenaltyCost

/-- Definitional unfolding of `zipkinInventorySystem`. -/
lemma zipkinInventorySystem_def (maxState maxOrder maxDemand : ℕ) :
    zipkinInventorySystem maxState maxOrder maxDemand =
      inventorySystem maxState maxOrder maxDemand zipkinHoldingCost zipkinPenaltyCost := by
  rfl

/-- Transition projection of `zipkinInventorySystem`. -/
@[simp] theorem zipkinInventorySystem_step (maxState maxOrder maxDemand : ℕ)
    (s : Fin (maxState + 1)) (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) :
    (zipkinInventorySystem maxState maxOrder maxDemand).step s a w =
      inventoryNextLevel maxState maxOrder maxDemand s a w := by
  rfl

/-- Stage-reward projection of `zipkinInventorySystem`. -/
@[simp] theorem zipkinInventorySystem_reward (maxState maxOrder maxDemand : ℕ)
    (s : Fin (maxState + 1)) (a : Fin (maxOrder + 1)) (w : Fin (maxDemand + 1)) :
    (zipkinInventorySystem maxState maxOrder maxDemand).reward s a w =
      inventoryReward zipkinHoldingCost zipkinPenaltyCost s.val w.val := by
  rfl

/-- Uniform upper bound $(R_{\max}) \le S_{\max} + 9 W_{\max}$ on the `rewardBound` of
`zipkinInventorySystem`. -/
theorem zipkinInventorySystem_rewardBound_le (maxState maxOrder maxDemand : ℕ) :
    (zipkinInventorySystem maxState maxOrder maxDemand).rewardBound ≤
      (maxState : ℝ) + 9 * (maxDemand : ℝ) := by
  have h := inventorySystem_rewardBound_le maxState maxOrder maxDemand
    zipkinHoldingCost_nonneg zipkinPenaltyCost_nonneg
  simpa [zipkinInventorySystem_def, zipkinHoldingCost_def, zipkinPenaltyCost_def] using h

/-- Contraction property of the Regret–Bellman operator $\mathcal{T}$ on `zipkinInventorySystem`
with contraction constant $\gamma = 199 / 200$. -/
theorem zipkinInventorySystem_contractingWith (maxState maxOrder maxDemand k : ℕ) :
    ContractingWith ⟨zipkinDiscountFactor, zipkinDiscountFactor_nonneg⟩
      ((zipkinInventorySystem maxState maxOrder maxDemand).regretBellmanOp k
        zipkinDiscountFactor) :=
  (zipkinInventorySystem maxState maxOrder maxDemand).contractingWith_regretBellmanOp k
    zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one

/-- Geometric convergence of Regret–Bellman value iteration $(\mathcal{T}^n J_0)_{n \ge 0}$ to
the unique fixed point $J_k^\star$ on `zipkinInventorySystem`. -/
theorem zipkinInventorySystem_tendsto_valueIteration (maxState maxOrder maxDemand k : ℕ)
    (J₀ : TrackingState (Fin (maxState + 1)) (Fin (maxDemand + 1)) k → ℝ) :
    Filter.Tendsto
      (fun n ↦
        ((zipkinInventorySystem maxState maxOrder maxDemand).regretBellmanOp k
          zipkinDiscountFactor)^[n] J₀)
      Filter.atTop
      (nhds ((zipkinInventorySystem maxState maxOrder maxDemand).regretBellmanFixedPoint k
        zipkinDiscountFactor zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one)) :=
  (zipkinInventorySystem maxState maxOrder maxDemand).tendsto_iterate_regretBellmanOp k
    zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one J₀

/-- Infinite-horizon dynamic-programming optimality for `zipkinInventorySystem`: the optimal
delayed-benchmark-tracking regret equals the prefix DP value $G_0(s_0)$. -/
theorem zipkinInventorySystem_optimalTrackingRegret_eq (maxState maxOrder maxDemand k : ℕ)
    (s₀ : Fin (maxState + 1)) :
    (zipkinInventorySystem maxState maxOrder maxDemand).optimalTrackingRegret
        zipkinDiscountFactor k s₀ =
      (zipkinInventorySystem maxState maxOrder maxDemand).prefixValueZero k
        zipkinDiscountFactor zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one s₀ :=
  (zipkinInventorySystem maxState maxOrder maxDemand).optimalTrackingRegret_eq_prefixValueZero k
    zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one s₀

/-- Universal lower bound $G_0(s_0) \le \mathrm{Reg}_k^\star(s_0)$ on unmodified infinite-horizon
causal regret for `zipkinInventorySystem`. -/
theorem zipkinInventorySystem_prefixValueZero_le_optimalRegret (maxState maxOrder maxDemand k : ℕ)
    (s₀ : Fin (maxState + 1)) :
    (zipkinInventorySystem maxState maxOrder maxDemand).prefixValueZero k
        zipkinDiscountFactor zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one s₀ ≤
      (zipkinInventorySystem maxState maxOrder maxDemand).optimalRegret
        zipkinDiscountFactor k s₀ :=
  (zipkinInventorySystem maxState maxOrder maxDemand).prefixValueZero_le_optimalRegret k
    zipkinDiscountFactor_nonneg zipkinDiscountFactor_lt_one s₀

/-- Finite-horizon dynamic-programming optimality for `zipkinInventorySystem`: the optimal
finite-horizon delayed-benchmark-tracking regret equals $G_0(s_0)$ for every $k \le T$. -/
theorem zipkinInventorySystem_finiteOptimalTrackingRegret_eq (maxState maxOrder maxDemand T k : ℕ)
    (hkT : k ≤ T) (s₀ : Fin (maxState + 1)) :
    (zipkinInventorySystem maxState maxOrder maxDemand).finiteOptimalTrackingRegret T k s₀ =
      (zipkinInventorySystem maxState maxOrder maxDemand).finitePrefixZero T k hkT s₀ :=
  DistDrivenSystem.finiteOptimalTrackingRegret_eq_finitePrefixZero
    (zipkinInventorySystem maxState maxOrder maxDemand) T k hkT s₀

/-- Universal lower bound $G_0(s_0) \le \mathrm{Reg}_{T,k}^\star(s_0)$ on unmodified finite-horizon
causal regret for `zipkinInventorySystem`. -/
theorem zipkinInventorySystem_finitePrefixZero_le_finiteOptimalRegret
    (maxState maxOrder maxDemand T k : ℕ) (hkT : k ≤ T) (s₀ : Fin (maxState + 1)) :
    (zipkinInventorySystem maxState maxOrder maxDemand).finitePrefixZero T k hkT s₀ ≤
      (zipkinInventorySystem maxState maxOrder maxDemand).finiteOptimalRegret T k s₀ :=
  (zipkinInventorySystem maxState maxOrder maxDemand).finitePrefixZero_le_finiteOptimalRegret
    T k hkT s₀

/-! ### 4. Two-state Hidden Markov Model demand-regime transition matrix -/

/-- Two-state Hidden Markov Model regime transition matrix with persistence probability $0.9$ in
each state (state `0` for the low-demand regime and state `1` for the high-demand regime). -/
noncomputable def hmmRegimeTransition : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (9 / 10 : ℝ) else (1 / 10 : ℝ)

/-- Definitional unfolding of `hmmRegimeTransition`. -/
lemma hmmRegimeTransition_def :
    hmmRegimeTransition = Matrix.of fun i j ↦ if i = j then (9 / 10 : ℝ) else (1 / 10 : ℝ) := by
  rfl

/-- Entrywise evaluation of `hmmRegimeTransition`. -/
@[simp] theorem hmmRegimeTransition_apply (i j : Fin 2) :
    hmmRegimeTransition i j = if i = j then (9 / 10 : ℝ) else (1 / 10 : ℝ) := by
  rfl

/-- Diagonal persistence entries `hmmRegimeTransition i i = 9 / 10`. -/
theorem hmmRegimeTransition_diag (i : Fin 2) : hmmRegimeTransition i i = 9 / 10 := by
  simp

/-- Off-diagonal regime-switching entries `hmmRegimeTransition i j = 1 / 10` for `i ≠ j`. -/
theorem hmmRegimeTransition_offDiag {i j : Fin 2} (hij : i ≠ j) :
    hmmRegimeTransition i j = 1 / 10 := by
  simp [hij]

/-- Symmetry `hmmRegimeTransition i j = hmmRegimeTransition j i` of the two-state regime chain. -/
theorem hmmRegimeTransition_symm (i j : Fin 2) :
    hmmRegimeTransition i j = hmmRegimeTransition j i := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Entrywise non-negativity `0 ≤ hmmRegimeTransition i j`. -/
theorem hmmRegimeTransition_nonneg (i j : Fin 2) : 0 ≤ hmmRegimeTransition i j := by
  fin_cases i <;> fin_cases j <;> norm_num

/-- Row-stochasticity: each row of `hmmRegimeTransition` sums to `1`. -/
theorem hmmRegimeTransition_row_sum (i : Fin 2) :
    ∑ j : Fin 2, hmmRegimeTransition i j = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> norm_num

/-- Column-stochasticity: each column of `hmmRegimeTransition` sums to `1`. -/
theorem hmmRegimeTransition_col_sum (j : Fin 2) :
    ∑ i : Fin 2, hmmRegimeTransition i j = 1 := by
  rw [Fin.sum_univ_two]
  fin_cases j <;> norm_num

/-- The uniform distribution `(1/2, 1/2)` over the low- and high-demand regimes is stationary
under `hmmRegimeTransition`. -/
theorem hmmRegimeTransition_stationary_uniform (j : Fin 2) :
    ∑ i : Fin 2, (1 / 2 : ℝ) * hmmRegimeTransition i j = 1 / 2 := by
  rw [Fin.sum_univ_two]
  fin_cases j <;> norm_num

/-- Two-step regime transition probabilities: persistence probability $41 / 50 = 0.82$ and
switching probability $9 / 50 = 0.18$. -/
theorem hmmRegimeTransition_self_mul (i j : Fin 2) :
    ∑ k : Fin 2, hmmRegimeTransition i k * hmmRegimeTransition k j =
      if i = j then (41 / 50 : ℝ) else (9 / 50 : ℝ) := by
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

end Papers.arxiv_2604_23760
