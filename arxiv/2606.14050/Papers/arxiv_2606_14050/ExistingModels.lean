module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Yinjun-Wang, Madeleine Udell,
   "Battery Bidding under Price Uncertainty in Wholesale Electricity Markets", arXiv:2606.14050,
   https://arxiv.org/abs/2606.14050. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existing Quantity-Only Battery Bidding Formulations

This module formalizes the two benchmark quantity-only battery bidding models reviewed in the
appendix of `arXiv:2606.14050`: the deterministic binary-mode linear program and the stochastic
dynamic programming Bellman recursion with first-order price threshold rules.

## Main declarations

- `Papers.arxiv_2606_14050.IsExistingDeterministicFeasible`,
  `Papers.arxiv_2606_14050.existingDeterministicObjective`,
  `Papers.arxiv_2606_14050.existingDeterministic_no_simultaneous_dispatch`: deterministic
  quantity-only MILP formulation and mutual exclusion of simultaneous charging and discharging.
- `Papers.arxiv_2606_14050.dpActionSet`, `Papers.arxiv_2606_14050.bellmanStepQ`,
  `Papers.arxiv_2606_14050.bellmanValueV`: stochastic dynamic programming action set and
  Bellman value recursion.
- `Papers.arxiv_2606_14050.bellman_discharge_threshold`,
  `Papers.arxiv_2606_14050.bellman_charge_threshold`: first-order necessary threshold
  conditions relating realized DAM prices to the marginal continuation value of stored energy.

## Source correspondence

Compiled source in `Appendix.tex` (`arXiv:2606.14050`):
- `\label{app_existing_work}` (`Appendix.tex:2-115`): existing battery modeling appendix.
- `\label{eq:existing_milp}` (`Appendix.tex:12-29`): deterministic quantity-only MILP.
- `\label{eq:existing_dp}` (`Appendix.tex:43-58`): stochastic DP quantity-only formulation.
- Bellman action set, post-decision value `Q_{t-1}`, and recursion `V_{t-1}`
  (`Appendix.tex:61-94`).
- Derivative price-threshold conditions (`Appendix.tex:95-114`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### Deterministic quantity-only MILP formulation -/

section ExistingDeterministicMILP

/-- Feasibility predicate for the deterministic quantity-only battery bidding MILP with binary
mode indicators `z_t ∈ {0, 1}` preventing simultaneous charging and discharging. -/
@[expose] noncomputable def IsExistingDeterministicFeasible {T : ℕ}
    (η s₀ sMin sMax xMax : ℝ)
    (xSell xBuy : Fin T → ℝ) (s : Fin (T + 1) → ℝ) (z : Fin T → ℝ) : Prop :=
  s 0 = s₀ ∧
  (∀ t : Fin T, s t.succ = s t.castSucc + η * xBuy t - (1 / η) * xSell t) ∧
  (∀ t : Fin T, sMin ≤ s t.succ ∧ s t.succ ≤ sMax) ∧
  (∀ t : Fin T, 0 ≤ xSell t ∧ xSell t ≤ xMax * (1 - z t)) ∧
  (∀ t : Fin T, 0 ≤ xBuy t ∧ xBuy t ≤ xMax * z t) ∧
  (∀ t : Fin T, z t = 0 ∨ z t = 1)

/-- Total deterministic arbitrage revenue `∑ t, λ_t * (xSell_t - xBuy_t)`. -/
@[expose] noncomputable def existingDeterministicObjective {T : ℕ}
    (lambdaDA : Fin T → ℝ) (xSell xBuy : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, lambdaDA t * (xSell t - xBuy t)

lemma existingDeterministicObjective_def {T : ℕ}
    (lambdaDA : Fin T → ℝ) (xSell xBuy : Fin T → ℝ) :
    existingDeterministicObjective lambdaDA xSell xBuy =
      ∑ t : Fin T, lambdaDA t * (xSell t - xBuy t) := rfl

/-- The binary mode constraint `z_t ∈ {0, 1}` enforces that a feasible deterministic dispatch
never simultaneously charges and discharges in hour `t`. -/
theorem existingDeterministic_no_simultaneous_dispatch {T : ℕ}
    {η s₀ sMin sMax xMax : ℝ}
    {xSell xBuy : Fin T → ℝ} {s : Fin (T + 1) → ℝ} {z : Fin T → ℝ}
    (hfeas : IsExistingDeterministicFeasible η s₀ sMin sMax xMax xSell xBuy s z)
    (t : Fin T) :
    xSell t = 0 ∨ xBuy t = 0 := by
  obtain ⟨_, _, _, hSell, hBuy, hz⟩ := hfeas
  rcases hz t with hz0 | hz1
  · right
    have h1 := (hBuy t).1
    have h2 := (hBuy t).2
    rw [hz0, mul_zero] at h2
    exact le_antisymm h2 h1
  · left
    have h1 := (hSell t).1
    have h2 := (hSell t).2
    rw [hz1, sub_self, mul_zero] at h2
    exact le_antisymm h2 h1

end ExistingDeterministicMILP

/-! ### Stochastic dynamic programming formulation and price thresholds -/

section ExistingStochasticDP

/-- Feasible single-period charge/discharge action set `A_t(sPrev, lam)` for the stochastic
dynamic programming formulation. -/
@[expose] noncomputable def dpActionSet (η sMin sMax xMax sPrev lam : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ |
    0 ≤ p.1 ∧ p.1 ≤ xMax ∧
    0 ≤ p.2 ∧ p.2 ≤ (if 0 < lam then xMax else 0) ∧
    sMin ≤ sPrev + η * p.1 - (1 / η) * p.2 ∧
    sPrev + η * p.1 - (1 / η) * p.2 ≤ sMax }

lemma mem_dpActionSet_iff {η sMin sMax xMax sPrev lam xBuy xSell : ℝ} :
    (xBuy, xSell) ∈ dpActionSet η sMin sMax xMax sPrev lam ↔
      0 ≤ xBuy ∧ xBuy ≤ xMax ∧
      0 ≤ xSell ∧ xSell ≤ (if 0 < lam then xMax else 0) ∧
      sMin ≤ sPrev + η * xBuy - (1 / η) * xSell ∧
      sPrev + η * xBuy - (1 / η) * xSell ≤ sMax :=
  Iff.rfl

/-- Post-decision Bellman value `Q_{t-1}(sPrev, lam)` given continuation value function `V`. -/
@[expose] noncomputable def bellmanStepQ (V : ℝ → ℝ) (η sMin sMax xMax sPrev lam : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ lam * (p.2 - p.1) + V (sPrev + η * p.1 - (1 / η) * p.2)) ''
    dpActionSet η sMin sMax xMax sPrev lam)

lemma bellmanStepQ_def (V : ℝ → ℝ) (η sMin sMax xMax sPrev lam : ℝ) :
    bellmanStepQ V η sMin sMax xMax sPrev lam =
      sSup ((fun p : ℝ × ℝ ↦ lam * (p.2 - p.1) + V (sPrev + η * p.1 - (1 / η) * p.2)) ''
        dpActionSet η sMin sMax xMax sPrev lam) := rfl

/-- Expected Bellman value function `V_{t-1}(sPrev) = ∑ ω, π ω * Q_{t-1}(sPrev, lam ω)` over a
finite scenario set `Ω`. -/
@[expose] noncomputable def bellmanValueV {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (lam : Ω → ℝ)
    (V : ℝ → ℝ) (η sMin sMax xMax sPrev : ℝ) : ℝ :=
  ∑ ω : Ω, π ω * bellmanStepQ V η sMin sMax xMax sPrev (lam ω)

lemma bellmanValueV_def {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (lam : Ω → ℝ)
    (V : ℝ → ℝ) (η sMin sMax xMax sPrev : ℝ) :
    bellmanValueV π lam V η sMin sMax xMax sPrev =
      ∑ ω : Ω, π ω * bellmanStepQ V η sMin sMax xMax sPrev (lam ω) := rfl

private lemma nonneg_deriv_of_left_max {g : ℝ → ℝ} {b x d : ℝ}
    (hx_pos : 0 < x) (hx_le : x ≤ b)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) b, g y ≤ g x)
    (hg_deriv : HasDerivAt g d x) : 0 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hslope := Metric.tendsto_nhdsWithin_nhds.mp hg_deriv.tendsto_slope_zero
  obtain ⟨δ, hδ, hball⟩ := hslope (-d / 2) (by linarith)
  let step := min (x / 2) (δ / 2)
  have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
  have hstep_ne : -step ∈ ({0}ᶜ : Set ℝ) := by
    simp [ne_of_gt hstep_pos]
  have hdist : dist (-step) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hstep_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbound := hball hstep_ne hdist
  rw [Real.dist_eq] at hbound
  have hle_x : g (x - step) ≤ g x := hmax (x - step) ⟨by
    have : step ≤ x / 2 := min_le_left _ _
    linarith, by linarith⟩
  have hslope_nonneg : 0 ≤ (-step)⁻¹ • (g (x + -step) - g x) := by
    rw [smul_eq_mul, inv_neg]
    have hnum : g (x + -step) - g x ≤ 0 := by
      have : x + -step = x - step := by ring
      rw [this]
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr (le_of_lt hstep_pos))) hnum
  have habs := (abs_lt.mp hbound).2
  linarith

/-- First-order necessary threshold condition for optimal discharging in the stochastic DP
model: if `x > 0` maximizes the single-period discharge objective
`y ↦ lam * y + V (sPrev - y / η)` on `[0, b]` and `V` has derivative `v` at `sPrev - x / η`,
then `lam ≥ (1 / η) * v`. -/
theorem bellman_discharge_threshold
    {V : ℝ → ℝ} {η sPrev lam b x v : ℝ}
    (hx_pos : 0 < x) (hx_le : x ≤ b)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) b,
      lam * y + V (sPrev - y / η) ≤ lam * x + V (sPrev - x / η))
    (hderiv : HasDerivAt V v (sPrev - x / η)) :
    (1 / η) * v ≤ lam := by
  let g : ℝ → ℝ := fun y ↦ lam * y + V (sPrev - y / η)
  have hg_deriv : HasDerivAt g (lam + v * (-(1 / η))) x := by
    have hlin : HasDerivAt (fun y ↦ lam * y) lam x := by
      simpa using (hasDerivAt_id x).const_mul lam
    have hsub : HasDerivAt (fun y ↦ sPrev - y / η) (-(1 / η)) x := by
      have hdiv : HasDerivAt (fun y ↦ y / η) (1 / η) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (1 / η)
      simpa using hdiv.const_sub sPrev
    exact hlin.add (hderiv.comp x hsub)
  have hnonneg := nonneg_deriv_of_left_max hx_pos hx_le hmax hg_deriv
  linarith [show v * (-(1 / η)) = -((1 / η) * v) by ring]

/-- First-order necessary threshold condition for optimal charging in the stochastic DP model:
if `x > 0` maximizes the single-period charge objective
`y ↦ -lam * y + V (sPrev + η * y)` on `[0, b]` and `V` has derivative `v` at `sPrev + η * x`,
then `lam ≤ η * v`. -/
theorem bellman_charge_threshold
    {V : ℝ → ℝ} {η sPrev lam b x v : ℝ}
    (hx_pos : 0 < x) (hx_le : x ≤ b)
    (hmax : ∀ y ∈ Set.Icc (0 : ℝ) b,
      -lam * y + V (sPrev + η * y) ≤ -lam * x + V (sPrev + η * x))
    (hderiv : HasDerivAt V v (sPrev + η * x)) :
    lam ≤ η * v := by
  let g : ℝ → ℝ := fun y ↦ -lam * y + V (sPrev + η * y)
  have hg_deriv : HasDerivAt g (-lam + v * η) x := by
    have hlin : HasDerivAt (fun y ↦ -lam * y) (-lam) x := by
      simpa using (hasDerivAt_id x).const_mul (-lam)
    have hadd : HasDerivAt (fun y ↦ sPrev + η * y) η x := by
      have hmul : HasDerivAt (fun y ↦ η * y) η x := by
        simpa using (hasDerivAt_id x).const_mul η
      simpa using hmul.const_add sPrev
    exact hlin.add (hderiv.comp x hadd)
  have hnonneg := nonneg_deriv_of_left_max hx_pos hx_le hmax hg_deriv
  linarith [show v * η = η * v by ring]

end ExistingStochasticDP

end Papers.arxiv_2606_14050

end
