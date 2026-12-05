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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Image

/-!
# Conceptual MILP Formulation for Stepwise Battery Bidding

This module formalizes the price-taking battery energy-arbitrage bidding model under finite
day-ahead market (DAM) price scenarios and a mean--CVaR risk-adjusted objective.

## Main declarations

- `Papers.arxiv_2606_14050.sellClear`, `Papers.arxiv_2606_14050.buyClear`: market-clearing
  indicator functions for stepwise sell and buy bids.
- `Papers.arxiv_2606_14050.sampledPrices`: finite support of sampled DAM prices at hour `t`.
- `Papers.arxiv_2606_14050.milpSellDispatch`, `Papers.arxiv_2606_14050.milpBuyDispatch`:
  cleared hourly discharge and charge quantities in scenario `ω`.
- `Papers.arxiv_2606_14050.milpScenarioRevenue`, `Papers.arxiv_2606_14050.cvarLoss`,
  `Papers.arxiv_2606_14050.meanCVaRObjective`: scenario revenue, Rockafellar--Uryasev CVaR
  auxiliary loss functional, and mean--CVaR objective.
- `Papers.arxiv_2606_14050.IsConceptualMILPFeasible`,
  `Papers.arxiv_2606_14050.IsConceptualMILPOptimal`: feasibility and optimality predicates for
  the conceptual mixed-integer linear program.
- `Papers.arxiv_2606_14050.exists_isConceptualMILPFeasible`,
  `Papers.arxiv_2606_14050.not_both_milpDispatch_pos_of_strictDeadband`: non-vacuity and
  no-simultaneous-clearing guarantees.

## Source correspondence

Compiled source in `Introduction.tex` (`arXiv:2606.14050`):
- `\label{sec:milp}` (`Introduction.tex:40-184`): conceptual MILP formulation.
- `\label{eq:power-limit}` (`Introduction.tex:56-63`): hourly charging and discharging power bounds.
- `\label{eq:deadband}` (`Introduction.tex:65-72`): sell-over-buy bid price deadband.
- `\label{eq:soc_indicator}` (`Introduction.tex:101-111`): expected state-of-charge dynamics.
- `\label{eq:profit_indicator}` (`Introduction.tex:115-124`): scenario revenue from cleared bids.
- `\label{eq:cvar}`, `\label{eq:cvar_auxiliary}` (`Introduction.tex:127-139`): Rockafellar--Uryasev
  CVaR penalty and auxiliary epigraph constraints.
- `\label{eq:milp}` (`Introduction.tex:145-183`): full conceptual MILP formulation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### Market-clearing indicators and sampled price support -/

section ClearingIndicators

/-- Market-clearing indicator for a sell bid at price `p` when realized DAM price is `lam`:
returns `1` if `p ≤ lam` and `0` otherwise. -/
@[expose] noncomputable def sellClear (p lam : ℝ) : ℝ :=
  if p ≤ lam then 1 else 0

/-- Market-clearing indicator for a buy bid at price `p` when realized DAM price is `lam`:
returns `1` if `lam ≤ p` and `0` otherwise. -/
@[expose] noncomputable def buyClear (p lam : ℝ) : ℝ :=
  if lam ≤ p then 1 else 0

lemma sellClear_def (p lam : ℝ) :
    sellClear p lam = if p ≤ lam then 1 else 0 := rfl

lemma buyClear_def (p lam : ℝ) :
    buyClear p lam = if lam ≤ p then 1 else 0 := rfl

@[simp] lemma sellClear_of_le {p lam : ℝ} (h : p ≤ lam) :
    sellClear p lam = 1 := by
  simp [sellClear_def, h]

@[simp] lemma sellClear_of_gt {p lam : ℝ} (h : lam < p) :
    sellClear p lam = 0 := by
  simp [sellClear_def, not_le_of_gt h]

@[simp] lemma buyClear_of_le {p lam : ℝ} (h : lam ≤ p) :
    buyClear p lam = 1 := by
  simp [buyClear_def, h]

@[simp] lemma buyClear_of_gt {p lam : ℝ} (h : p < lam) :
    buyClear p lam = 0 := by
  simp [buyClear_def, not_le_of_gt h]

lemma sellClear_nonneg (p lam : ℝ) : 0 ≤ sellClear p lam := by
  rw [sellClear_def]
  split_ifs <;> norm_num

lemma sellClear_le_one (p lam : ℝ) : sellClear p lam ≤ 1 := by
  rw [sellClear_def]
  split_ifs <;> norm_num

lemma buyClear_nonneg (p lam : ℝ) : 0 ≤ buyClear p lam := by
  rw [buyClear_def]
  split_ifs <;> norm_num

lemma buyClear_le_one (p lam : ℝ) : buyClear p lam ≤ 1 := by
  rw [buyClear_def]
  split_ifs <;> norm_num

/-- Raising a sell bid price weakly decreases its clearing indicator. -/
lemma sellClear_anti_price {p₁ p₂ lam : ℝ} (h : p₁ ≤ p₂) :
    sellClear p₂ lam ≤ sellClear p₁ lam := by
  by_cases h₂ : p₂ ≤ lam
  · rw [sellClear_of_le h₂, sellClear_of_le (le_trans h h₂)]
  · rw [sellClear_of_gt (lt_of_not_ge h₂)]
    exact sellClear_nonneg p₁ lam

/-- Raising a buy bid price weakly increases its clearing indicator. -/
lemma buyClear_mono_price {p₁ p₂ lam : ℝ} (h : p₁ ≤ p₂) :
    buyClear p₁ lam ≤ buyClear p₂ lam := by
  by_cases h₁ : lam ≤ p₁
  · rw [buyClear_of_le h₁, buyClear_of_le (le_trans h₁ h)]
  · rw [buyClear_of_gt (lt_of_not_ge h₁)]
    exact buyClear_nonneg p₂ lam

/-- Under a strict sell-over-buy deadband `pBuy < pSell`, a realized price cannot simultaneously
clear both the buy bid and the sell bid. -/
lemma not_both_clear_of_lt {pBuy pSell lam : ℝ} (h : pBuy < pSell) :
    sellClear pSell lam = 0 ∨ buyClear pBuy lam = 0 := by
  by_cases hs : pSell ≤ lam
  · right
    exact buyClear_of_gt (lt_of_lt_of_le h hs)
  · left
    exact sellClear_of_gt (lt_of_not_ge hs)

/-- Under a weak sell-over-buy deadband `pBuy ≤ pSell`, buy and sell bids cannot both clear
whenever the realized price does not coincide with the boundary price `pSell`. -/
lemma not_both_clear_of_le_ne {pBuy pSell lam : ℝ} (h : pBuy ≤ pSell) (hne : lam ≠ pSell) :
    sellClear pSell lam = 0 ∨ buyClear pBuy lam = 0 := by
  by_cases hs : pSell ≤ lam
  · right
    have hlt : pSell < lam := lt_of_le_of_ne hs (Ne.symm hne)
    exact buyClear_of_gt (lt_of_le_of_lt h hlt)
  · left
    exact sellClear_of_gt (lt_of_not_ge hs)

/-- The finite set `Λ_t` of distinct sampled DAM prices at hour `t`. -/
@[expose] noncomputable def sampledPrices {T : ℕ} {Ω : Type*} [Fintype Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) : Finset ℝ :=
  Finset.univ.image (lambdaDA t)

lemma sampledPrices_def {T : ℕ} {Ω : Type*} [Fintype Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) :
    sampledPrices lambdaDA t = Finset.univ.image (lambdaDA t) := rfl

@[simp] lemma mem_sampledPrices_iff {T : ℕ} {Ω : Type*} [Fintype Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p : ℝ) :
    p ∈ sampledPrices lambdaDA t ↔ ∃ ω : Ω, lambdaDA t ω = p := by
  simp [sampledPrices_def]

lemma lambdaDA_mem_sampledPrices {T : ℕ} {Ω : Type*} [Fintype Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (ω : Ω) :
    lambdaDA t ω ∈ sampledPrices lambdaDA t :=
  (mem_sampledPrices_iff lambdaDA t (lambdaDA t ω)).mpr ⟨ω, rfl⟩

lemma sampledPrices_nonempty {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) :
    (sampledPrices lambdaDA t).Nonempty := by
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  exact ⟨lambdaDA t ω, lambdaDA_mem_sampledPrices lambdaDA t ω⟩

end ClearingIndicators

/-! ### Scenario dispatch, revenue, CVaR loss, and conceptual MILP -/

section ConceptualMILP

/-- Cleared discharge (sell) quantity in hour `t` and scenario `ω`. -/
@[expose] noncomputable def milpSellDispatch {T : ℕ} {Ω : Type*} {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  ∑ n : Fin (nSell t), sellClear (pSell t n) (lambdaDA t ω) * xSell t n

/-- Cleared charge (buy) quantity in hour `t` and scenario `ω`. -/
@[expose] noncomputable def milpBuyDispatch {T : ℕ} {Ω : Type*} {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  ∑ n : Fin (nBuy t), buyClear (pBuy t n) (lambdaDA t ω) * xBuy t n

lemma milpSellDispatch_def {T : ℕ} {Ω : Type*} {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (ω : Ω) :
    milpSellDispatch lambdaDA xSell pSell t ω =
      ∑ n : Fin (nSell t), sellClear (pSell t n) (lambdaDA t ω) * xSell t n := rfl

lemma milpBuyDispatch_def {T : ℕ} {Ω : Type*} {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (ω : Ω) :
    milpBuyDispatch lambdaDA xBuy pBuy t ω =
      ∑ n : Fin (nBuy t), buyClear (pBuy t n) (lambdaDA t ω) * xBuy t n := rfl

lemma milpSellDispatch_nonneg {T : ℕ} {Ω : Type*} {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    {xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    (hx : ∀ t n, 0 ≤ xSell t n) (t : Fin T) (ω : Ω) :
    0 ≤ milpSellDispatch lambdaDA xSell pSell t ω := by
  rw [milpSellDispatch_def]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  exact mul_nonneg (sellClear_nonneg _ _) (hx t n)

lemma milpSellDispatch_le_sum {T : ℕ} {Ω : Type*} {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    {xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    (hx : ∀ t n, 0 ≤ xSell t n) (t : Fin T) (ω : Ω) :
    milpSellDispatch lambdaDA xSell pSell t ω ≤ ∑ n : Fin (nSell t), xSell t n := by
  rw [milpSellDispatch_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact mul_le_of_le_one_left (hx t n) (sellClear_le_one _ _)

lemma milpBuyDispatch_nonneg {T : ℕ} {Ω : Type*} {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    {xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    (hx : ∀ t n, 0 ≤ xBuy t n) (t : Fin T) (ω : Ω) :
    0 ≤ milpBuyDispatch lambdaDA xBuy pBuy t ω := by
  rw [milpBuyDispatch_def]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  exact mul_nonneg (buyClear_nonneg _ _) (hx t n)

lemma milpBuyDispatch_le_sum {T : ℕ} {Ω : Type*} {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    {xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    (hx : ∀ t n, 0 ≤ xBuy t n) (t : Fin T) (ω : Ω) :
    milpBuyDispatch lambdaDA xBuy pBuy t ω ≤ ∑ n : Fin (nBuy t), xBuy t n := by
  rw [milpBuyDispatch_def]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  exact mul_le_of_le_one_left (hx t n) (buyClear_le_one _ _)

/-- Under a strict sell-over-buy deadband `pBuy t m < pSell t n`, the battery cannot
simultaneously clear positive sell and buy quantities in the same hour and scenario. -/
theorem not_both_milpDispatch_pos_of_strictDeadband
    {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (hdead : ∀ (t : Fin T) (n : Fin (nSell t)) (m : Fin (nBuy t)), pBuy t m < pSell t n)
    (t : Fin T) (ω : Ω) :
    milpSellDispatch lambdaDA xSell pSell t ω = 0 ∨
      milpBuyDispatch lambdaDA xBuy pBuy t ω = 0 := by
  by_cases hSell : ∃ n : Fin (nSell t), pSell t n ≤ lambdaDA t ω
  · right
    obtain ⟨n₀, hn₀⟩ := hSell
    rw [milpBuyDispatch_def]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hlt : pBuy t m < lambdaDA t ω := lt_of_lt_of_le (hdead t n₀ m) hn₀
    rw [buyClear_of_gt hlt, zero_mul]
  · left
    push Not at hSell
    rw [milpSellDispatch_def]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [sellClear_of_gt (hSell n), zero_mul]

/-- Total scenario revenue `r_ω` across the horizon `[T]`. -/
@[expose] noncomputable def milpScenarioRevenue {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (ω : Ω) : ℝ :=
  ∑ t : Fin T, lambdaDA t ω *
    (milpSellDispatch lambdaDA xSell pSell t ω - milpBuyDispatch lambdaDA xBuy pBuy t ω)

lemma milpScenarioRevenue_def {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (ω : Ω) :
    milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy ω =
      ∑ t : Fin T, lambdaDA t ω *
        (milpSellDispatch lambdaDA xSell pSell t ω - milpBuyDispatch lambdaDA xBuy pBuy t ω) :=
  rfl

/-- Rockafellar--Uryasev CVaR loss functional `τ + (1 / (1 - α)) * ∑ ω, π ω * z ω` at confidence
level `α ∈ (0, 1)`. -/
@[expose] noncomputable def cvarLoss (α : ℝ) {Ω : Type*} [Fintype Ω]
    (π : Ω → ℝ) (τ : ℝ) (z : Ω → ℝ) : ℝ :=
  τ + (1 / (1 - α)) * ∑ ω : Ω, π ω * z ω

lemma cvarLoss_def (α : ℝ) {Ω : Type*} [Fintype Ω] (π : Ω → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    cvarLoss α π τ z = τ + (1 / (1 - α)) * ∑ ω : Ω, π ω * z ω := rfl

/-- Mean--CVaR objective `θ * ∑ ω, π ω * r ω - (1 - θ) * cvarLoss α π τ z`. -/
@[expose] noncomputable def meanCVaRObjective (α θ : ℝ) {Ω : Type*} [Fintype Ω]
    (π r : Ω → ℝ) (τ : ℝ) (z : Ω → ℝ) : ℝ :=
  θ * (∑ ω : Ω, π ω * r ω) - (1 - θ) * cvarLoss α π τ z

lemma meanCVaRObjective_def (α θ : ℝ) {Ω : Type*} [Fintype Ω]
    (π r : Ω → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    meanCVaRObjective α θ π r τ z =
      θ * (∑ ω : Ω, π ω * r ω) - (1 - θ) * cvarLoss α π τ z := rfl

/-- Primal feasibility predicate for the conceptual MILP formulation of stepwise battery
bidding under finite price scenarios and expected state-of-charge dynamics. -/
@[expose] noncomputable def IsConceptualMILPFeasible {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (η s₀ sMin sMax xMax : ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : Prop :=
  s 0 = s₀ ∧
  (∀ t : Fin T,
    s t.succ = s t.castSucc + ∑ ω : Ω, π ω *
      (η * milpBuyDispatch lambdaDA xBuy pBuy t ω -
        (1 / η) * milpSellDispatch lambdaDA xSell pSell t ω)) ∧
  (∀ t : Fin T, sMin ≤ s t.succ ∧ s t.succ ≤ sMax) ∧
  (∀ t : Fin T, (∀ n, 0 ≤ xSell t n) ∧ ∑ n : Fin (nSell t), xSell t n ≤ xMax) ∧
  (∀ t : Fin T, (∀ n, 0 ≤ xBuy t n) ∧ ∑ n : Fin (nBuy t), xBuy t n ≤ xMax) ∧
  (∀ (t : Fin T) (n : Fin (nSell t)) (m : Fin (nBuy t)), pBuy t m ≤ pSell t n) ∧
  (∀ ω : Ω, -milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy ω - τ ≤ z ω ∧ 0 ≤ z ω)

lemma isConceptualMILPFeasible_iff {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (η s₀ sMin sMax xMax : ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax xSell pSell xBuy pBuy s τ z ↔
      s 0 = s₀ ∧
      (∀ t : Fin T,
        s t.succ = s t.castSucc + ∑ ω : Ω, π ω *
          (η * milpBuyDispatch lambdaDA xBuy pBuy t ω -
            (1 / η) * milpSellDispatch lambdaDA xSell pSell t ω)) ∧
      (∀ t : Fin T, sMin ≤ s t.succ ∧ s t.succ ≤ sMax) ∧
      (∀ t : Fin T, (∀ n, 0 ≤ xSell t n) ∧ ∑ n : Fin (nSell t), xSell t n ≤ xMax) ∧
      (∀ t : Fin T, (∀ n, 0 ≤ xBuy t n) ∧ ∑ n : Fin (nBuy t), xBuy t n ≤ xMax) ∧
      (∀ (t : Fin T) (n : Fin (nSell t)) (m : Fin (nBuy t)), pBuy t m ≤ pSell t n) ∧
      (∀ ω : Ω, -milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy ω - τ ≤ z ω ∧ 0 ≤ z ω) :=
  Iff.rfl

/-- Primal optimality predicate for the conceptual MILP formulation. -/
@[expose] noncomputable def IsConceptualMILPOptimal {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (η s₀ sMin sMax xMax α θ : ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : Prop :=
  IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax xSell pSell xBuy pBuy s τ z ∧
  ∀ (xSell' pSell' : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy' pBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s' : Fin (T + 1) → ℝ) (τ' : ℝ) (z' : Ω → ℝ),
    IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax xSell' pSell' xBuy' pBuy' s' τ' z' →
    meanCVaRObjective α θ π (milpScenarioRevenue lambdaDA xSell' pSell' xBuy' pBuy') τ' z' ≤
      meanCVaRObjective α θ π (milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy) τ z

lemma isConceptualMILPOptimal_iff {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (η s₀ sMin sMax xMax α θ : ℝ)
    (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    IsConceptualMILPOptimal π lambdaDA η s₀ sMin sMax xMax α θ xSell pSell xBuy pBuy s τ z ↔
      IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax xSell pSell xBuy pBuy s τ z ∧
      ∀ (xSell' pSell' : ∀ t : Fin T, Fin (nSell t) → ℝ)
        (xBuy' pBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ)
        (s' : Fin (T + 1) → ℝ) (τ' : ℝ) (z' : Ω → ℝ),
        IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax xSell' pSell' xBuy' pBuy' s' τ' z' →
        meanCVaRObjective α θ π (milpScenarioRevenue lambdaDA xSell' pSell' xBuy' pBuy') τ' z' ≤
          meanCVaRObjective α θ π (milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy) τ z :=
  Iff.rfl

/-- Whenever `sMin ≤ s₀ ≤ sMax` and `0 ≤ xMax`, the zero-bid schedule is feasible for the
conceptual MILP. -/
theorem exists_isConceptualMILPFeasible {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    {η s₀ sMin sMax xMax : ℝ}
    (hs₀ : sMin ≤ s₀ ∧ s₀ ≤ sMax) (hxMax : 0 ≤ xMax) :
    ∃ (xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
      (xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
      (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ),
      IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax xSell pSell xBuy pBuy s τ z := by
  refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ s₀, 0, fun _ ↦ 0, ?_⟩
  refine ⟨rfl, ?_, fun _ ↦ hs₀, ?_, ?_, fun _ _ _ ↦ le_rfl, ?_⟩
  · intro t
    simp [milpBuyDispatch_def, milpSellDispatch_def]
  · intro t
    exact ⟨fun _ ↦ le_rfl, by simp [hxMax]⟩
  · intro t
    exact ⟨fun _ ↦ le_rfl, by simp [hxMax]⟩
  · intro ω
    simp [milpScenarioRevenue_def, milpSellDispatch_def, milpBuyDispatch_def]

end ConceptualMILP

end Papers.arxiv_2606_14050

end
