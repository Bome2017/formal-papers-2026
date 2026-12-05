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

public import Papers.arxiv_2606_14050.ExactLP
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Practical One-Sided LP Reformulation

This module formalizes Section 2.3 of `arXiv:2606.14050`: the practical linear programming
reformulation obtained by assigning each hour `t ∈ [T]` to one of three mutually exclusive
operating modes (`charge`, `discharge`, or `idle`) via binary indicators `a^{buy}_t, a^{sell}_t`
and precomputing the signed revenue-clearing and state-of-charge transition vectors.

## Main declarations

- `Papers.arxiv_2606_14050.IsValidHourlyMode`: binary mutual-exclusion condition
  `a^{buy}_t, a^{sell}_t ∈ {0, 1}` with `a^{buy}_t + a^{sell}_t ≤ 1`.
- `Papers.arxiv_2606_14050.practicalRevenueCoeff`,
  `Papers.arxiv_2606_14050.practicalSoCCoeff`: precomputed signed revenue-clearing vector
  `b_{t,ω}` and SoC-transition vector `b̃_{t,ω}` encoding both mode and clearing rules.
- `Papers.arxiv_2606_14050.practicalScenarioRevenue`,
  `Papers.arxiv_2606_14050.IsPracticalLPFeasible`,
  `Papers.arxiv_2606_14050.IsPracticalLPOptimal`: practical one-sided LP formulation.
- `Papers.arxiv_2606_14050.IsPracticalLPFeasible.to_isExactLPFeasible`,
  `Papers.arxiv_2606_14050.IsPracticalLPFeasible.to_isConceptualMILPFeasible`: exact lifting
  of practical one-sided LP schedules into the exact LP and conceptual MILP formulations.

## Source correspondence

Compiled source in `Introduction.tex` (`arXiv:2606.14050`):
- `\label{sec:practical_lp}` (`Introduction.tex:344-455`): practical one-sided LP reformulation.
- Mode indicators `a^{buy}_t, a^{sell}_t ∈ {0, 1}` with `a^{buy}_t + a^{sell}_t ≤ 1`
  (`Introduction.tex:354-358`).
- Precomputed vectors `b_{t,ω}` and `b̃_{t,ω}` (`Introduction.tex:367-392`).
- `\label{eq:lp2}` (`Introduction.tex:415-452`): practical LP reformulation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### Hourly operating modes and precomputed signed clearing vectors -/

section PracticalLPFormulation

/-- Mutual-exclusion condition on hourly operating mode indicators: each hour `t` is assigned to
discharge (`aSell t = 1, aBuy t = 0`), charge (`aBuy t = 1, aSell t = 0`), or idle
(`aBuy t = 0, aSell t = 0`). -/
@[expose] def IsValidHourlyMode {T : ℕ} (aBuy aSell : Fin T → ℝ) : Prop :=
  ∀ t : Fin T, (aBuy t = 0 ∨ aBuy t = 1) ∧ (aSell t = 0 ∨ aSell t = 1) ∧ aBuy t + aSell t ≤ 1

/-- Precomputed revenue-clearing vector entry
`b_{t,ω,n} = a^{sell}_t 𝕀{λ^{DA}_{t,ω} ≥ p̂_{t,n}} - a^{buy}_t 𝕀{λ^{DA}_{t,ω} ≤ p̂_{t,n}}`. -/
@[expose] noncomputable def practicalRevenueCoeff {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (aBuy aSell : Fin T → ℝ)
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nStep t)) : ℝ :=
  aSell t * sellClear (pHat t n) (lambdaDA t ω) -
    aBuy t * buyClear (pHat t n) (lambdaDA t ω)

/-- Precomputed SoC-transition vector entry
`b̃_{t,ω,n} = η a^{buy}_t 𝕀{λ^{DA}_{t,ω} ≤ p̂_{t,n}} -`
`(1/η) a^{sell}_t 𝕀{λ^{DA}_{t,ω} ≥ p̂_{t,n}}`. -/
@[expose] noncomputable def practicalSoCCoeff {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (η : ℝ) (aBuy aSell : Fin T → ℝ)
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nStep t)) : ℝ :=
  η * aBuy t * buyClear (pHat t n) (lambdaDA t ω) -
    (1 / η) * aSell t * sellClear (pHat t n) (lambdaDA t ω)

lemma practicalRevenueCoeff_def {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (aBuy aSell : Fin T → ℝ)
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nStep t)) :
    practicalRevenueCoeff lambdaDA aBuy aSell pHat t ω n =
      aSell t * sellClear (pHat t n) (lambdaDA t ω) -
        aBuy t * buyClear (pHat t n) (lambdaDA t ω) := rfl

lemma practicalSoCCoeff_def {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (η : ℝ) (aBuy aSell : Fin T → ℝ)
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nStep t)) :
    practicalSoCCoeff lambdaDA η aBuy aSell pHat t ω n =
      η * aBuy t * buyClear (pHat t n) (lambdaDA t ω) -
        (1 / η) * aSell t * sellClear (pHat t n) (lambdaDA t ω) := rfl

lemma practicalRevenueCoeff_of_discharge {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) {aBuy aSell : Fin T → ℝ}
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    {t : Fin T} (hBuy : aBuy t = 0) (hSell : aSell t = 1)
    (ω : Ω) (n : Fin (nStep t)) :
    practicalRevenueCoeff lambdaDA aBuy aSell pHat t ω n =
      sellClear (pHat t n) (lambdaDA t ω) := by
  simp [practicalRevenueCoeff_def, hBuy, hSell]

lemma practicalRevenueCoeff_of_charge {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) {aBuy aSell : Fin T → ℝ}
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    {t : Fin T} (hBuy : aBuy t = 1) (hSell : aSell t = 0)
    (ω : Ω) (n : Fin (nStep t)) :
    practicalRevenueCoeff lambdaDA aBuy aSell pHat t ω n =
      -buyClear (pHat t n) (lambdaDA t ω) := by
  simp [practicalRevenueCoeff_def, hBuy, hSell]

lemma practicalRevenueCoeff_of_idle {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) {aBuy aSell : Fin T → ℝ}
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    {t : Fin T} (hBuy : aBuy t = 0) (hSell : aSell t = 0)
    (ω : Ω) (n : Fin (nStep t)) :
    practicalRevenueCoeff lambdaDA aBuy aSell pHat t ω n = 0 := by
  simp [practicalRevenueCoeff_def, hBuy, hSell]

/-- Scenario revenue `r_ω` in the practical one-sided LP reformulation `\eqref{eq:lp2}`. -/
@[expose] def practicalScenarioRevenue {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (b : ∀ t : Fin T, Ω → Fin (nStep t) → ℝ)
    (x : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (ω : Ω) : ℝ :=
  ∑ t : Fin T, lambdaDA t ω * (∑ n : Fin (nStep t), b t ω n * x t n)

lemma practicalScenarioRevenue_def {T : ℕ} {Ω : Type*} {nStep : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (b : ∀ t : Fin T, Ω → Fin (nStep t) → ℝ)
    (x : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (ω : Ω) :
    practicalScenarioRevenue lambdaDA b x ω =
      ∑ t : Fin T, lambdaDA t ω * (∑ n : Fin (nStep t), b t ω n * x t n) := rfl

/-- Primal feasibility predicate for the practical one-sided LP reformulation `\eqref{eq:lp2}`. -/
@[expose] def IsPracticalLPFeasible {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nStep : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (b bTilde : ∀ t : Fin T, Ω → Fin (nStep t) → ℝ)
    (s₀ sMin sMax xMax : ℝ)
    (x : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : Prop :=
  s 0 = s₀ ∧
  (∀ t : Fin T,
    s t.succ = s t.castSucc + ∑ ω : Ω, π ω * (∑ n : Fin (nStep t), bTilde t ω n * x t n)) ∧
  (∀ t : Fin T, sMin ≤ s t.succ ∧ s t.succ ≤ sMax) ∧
  (∀ t : Fin T, ∑ n : Fin (nStep t), x t n ≤ xMax) ∧
  (∀ (t : Fin T) (n : Fin (nStep t)), 0 ≤ x t n) ∧
  (∀ ω : Ω, -practicalScenarioRevenue lambdaDA b x ω - τ ≤ z ω ∧ 0 ≤ z ω)

/-- Primal optimality predicate for the practical one-sided LP reformulation `\eqref{eq:lp2}`. -/
@[expose] noncomputable def IsPracticalLPOptimal {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nStep : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (b bTilde : ∀ t : Fin T, Ω → Fin (nStep t) → ℝ)
    (s₀ sMin sMax xMax α θ : ℝ)
    (x : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : Prop :=
  IsPracticalLPFeasible π lambdaDA b bTilde s₀ sMin sMax xMax x s τ z ∧
  ∀ (x' : ∀ t : Fin T, Fin (nStep t) → ℝ)
    (s' : Fin (T + 1) → ℝ) (τ' : ℝ) (z' : Ω → ℝ),
    IsPracticalLPFeasible π lambdaDA b bTilde s₀ sMin sMax xMax x' s' τ' z' →
    meanCVaRObjective α θ π (practicalScenarioRevenue lambdaDA b x') τ' z' ≤
      meanCVaRObjective α θ π (practicalScenarioRevenue lambdaDA b x) τ z

/-- Every feasible solution of the practical one-sided LP reformulation `\eqref{eq:lp2}` lifts
to a feasible solution of the exact two-sided LP `\eqref{eq:lp}` with identical scenario
revenues, state-of-charge trajectory, and objective value. -/
theorem IsPracticalLPFeasible.to_isExactLPFeasible
    {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nStep : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {aBuy aSell : Fin T → ℝ}
    (hmode : IsValidHourlyMode aBuy aSell)
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    {η s₀ sMin sMax xMax : ℝ}
    (hxMax : 0 ≤ xMax)
    {x : ∀ t : Fin T, Fin (nStep t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hfeas : IsPracticalLPFeasible π lambdaDA
      (practicalRevenueCoeff lambdaDA aBuy aSell pHat)
      (practicalSoCCoeff lambdaDA η aBuy aSell pHat)
      s₀ sMin sMax xMax x s τ z) :
    IsExactLPFeasible π lambdaDA
      (sellClearingMatrix lambdaDA pHat) (buyClearingMatrix lambdaDA pHat)
      η s₀ sMin sMax xMax
      (fun t n ↦ aSell t * x t n) (fun t n ↦ aBuy t * x t n) s τ z := by
  obtain ⟨hs0, hsoc, hsbnd, hxSum, hx0, hcvar⟩ := hfeas
  have hRevEq : ∀ ω,
      lpScenarioRevenue lambdaDA
          (sellClearingMatrix lambdaDA pHat) (buyClearingMatrix lambdaDA pHat)
          (fun t n ↦ aSell t * x t n) (fun t n ↦ aBuy t * x t n) ω =
        practicalScenarioRevenue lambdaDA
          (practicalRevenueCoeff lambdaDA aBuy aSell pHat) x ω := by
    intro ω
    simp only [lpScenarioRevenue_def, practicalScenarioRevenue_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [sellClearingMatrix_def, buyClearingMatrix_def, practicalRevenueCoeff_def]
    ring
  refine ⟨hs0, ?_, hsbnd, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hsoc t]
    congr 1
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [sellClearingMatrix_def, buyClearingMatrix_def, practicalSoCCoeff_def]
    ring
  · intro t
    rw [← Finset.mul_sum]
    rcases (hmode t).2.1 with hs0' | hs1'
    · simp [hs0', hxMax]
    · simpa [hs1'] using hxSum t
  · intro t
    rw [← Finset.mul_sum]
    rcases (hmode t).1 with hb0' | hb1'
    · simp [hb0', hxMax]
    · simpa [hb1'] using hxSum t
  · intro t n
    rcases (hmode t).2.1 with hs0' | hs1'
    · simp [hs0']
    · simpa [hs1'] using hx0 t n
  · intro t n
    rcases (hmode t).1 with hb0' | hb1'
    · simp [hb0']
    · simpa [hb1'] using hx0 t n
  · intro ω
    rw [hRevEq]
    exact hcvar ω

/-- Every feasible solution of the practical one-sided LP reformulation `\eqref{eq:lp2}` lifts
directly to a feasible solution of the conceptual MILP `\eqref{eq:milp}` with identical objective
value. -/
theorem IsPracticalLPFeasible.to_isConceptualMILPFeasible
    {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nStep : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {aBuy aSell : Fin T → ℝ}
    (hmode : IsValidHourlyMode aBuy aSell)
    (pHat : ∀ t : Fin T, Fin (nStep t) → ℝ)
    {η s₀ sMin sMax xMax : ℝ}
    (hxMax : 0 ≤ xMax)
    {x : ∀ t : Fin T, Fin (nStep t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hfeas : IsPracticalLPFeasible π lambdaDA
      (practicalRevenueCoeff lambdaDA aBuy aSell pHat)
      (practicalSoCCoeff lambdaDA η aBuy aSell pHat)
      s₀ sMin sMax xMax x s τ z) :
    ∃ (pSellL pBuyL : ∀ t : Fin T, Fin (nStep t) → ℝ),
      IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax
        (fun t n ↦ aSell t * x t n) pSellL
        (fun t n ↦ aBuy t * x t n) pBuyL s τ z ∧
      milpScenarioRevenue lambdaDA
          (fun t n ↦ aSell t * x t n) pSellL
          (fun t n ↦ aBuy t * x t n) pBuyL =
        practicalScenarioRevenue lambdaDA
          (practicalRevenueCoeff lambdaDA aBuy aSell pHat) x := by
  classical
  let pSellL : ∀ t : Fin T, Fin (nStep t) → ℝ := fun t n ↦
    if aSell t = 1 then pHat t n
    else if h : 0 < nStep t then
      (Finset.univ.image (pHat t)).max'
        ⟨pHat t ⟨0, h⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    else 0
  let pBuyL : ∀ t : Fin T, Fin (nStep t) → ℝ := fun t m ↦
    if aSell t = 1 then
      if h : 0 < nStep t then
        (Finset.univ.image (pHat t)).min'
          ⟨pHat t ⟨0, h⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      else 0
    else pHat t m
  have hfeasE := hfeas.to_isExactLPFeasible hmode pHat hxMax
  obtain ⟨hs0, hsoc, hsbnd, hxSellSum, hxBuySum, hxSell0, hxBuy0, hcvar⟩ := hfeasE
  have hSellDispEq : ∀ t ω,
      milpSellDispatch lambdaDA (fun t n ↦ aSell t * x t n) pSellL t ω =
        ∑ n : Fin (nStep t), sellClearingMatrix lambdaDA pHat t ω n * (aSell t * x t n) := by
    intro t ω
    simp only [milpSellDispatch_def, sellClearingMatrix_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases (hmode t).2.1 with hs0' | hs1'
    · simp [hs0']
    · have hp : pSellL t n = pHat t n := by simp [pSellL, hs1']
      rw [hp]
  have hBuyDispEq : ∀ t ω,
      milpBuyDispatch lambdaDA (fun t n ↦ aBuy t * x t n) pBuyL t ω =
        ∑ n : Fin (nStep t), buyClearingMatrix lambdaDA pHat t ω n * (aBuy t * x t n) := by
    intro t ω
    simp only [milpBuyDispatch_def, buyClearingMatrix_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases (hmode t).2.1 with hs0' | hs1'
    · have hp : pBuyL t m = pHat t m := by simp [pBuyL, hs0']
      rw [hp]
    · have hb0' : aBuy t = 0 := by
        have hsum := (hmode t).2.2
        rcases (hmode t).1 with hb0 | hb1
        · exact hb0
        · linarith
      simp [hb0']
  have hRevEq :
      milpScenarioRevenue lambdaDA
          (fun t n ↦ aSell t * x t n) pSellL
          (fun t n ↦ aBuy t * x t n) pBuyL =
        practicalScenarioRevenue lambdaDA
          (practicalRevenueCoeff lambdaDA aBuy aSell pHat) x := by
    funext ω
    simp only [milpScenarioRevenue_def, hSellDispEq, hBuyDispEq, practicalScenarioRevenue_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [sellClearingMatrix_def, buyClearingMatrix_def, practicalRevenueCoeff_def]
    ring
  refine ⟨pSellL, pBuyL,
    ⟨hs0, ?_, hsbnd, fun t ↦ ⟨hxSell0 t, hxSellSum t⟩, fun t ↦ ⟨hxBuy0 t, hxBuySum t⟩, ?_, ?_⟩,
    hRevEq⟩
  · intro t
    simpa [hSellDispEq, hBuyDispEq] using hsoc t
  · intro t n m
    have hpos : 0 < nStep t := Fin.pos n
    by_cases hs1 : aSell t = 1
    · have hpS : pSellL t n = pHat t n := by simp [pSellL, hs1]
      have hpB : pBuyL t m =
          (Finset.univ.image (pHat t)).min'
            ⟨pHat t ⟨0, hpos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
        simp [pBuyL, hs1, hpos]
      rw [hpB, hpS]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ n))
    · have hpB : pBuyL t m = pHat t m := by simp [pBuyL, hs1]
      have hpS : pSellL t n =
          (Finset.univ.image (pHat t)).max'
            ⟨pHat t ⟨0, hpos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
        simp [pSellL, hs1, hpos]
      rw [hpB, hpS]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
  · intro ω
    rw [hRevEq]
    have hRevLP :
        lpScenarioRevenue lambdaDA
            (sellClearingMatrix lambdaDA pHat) (buyClearingMatrix lambdaDA pHat)
            (fun t n ↦ aSell t * x t n) (fun t n ↦ aBuy t * x t n) ω =
          practicalScenarioRevenue lambdaDA
            (practicalRevenueCoeff lambdaDA aBuy aSell pHat) x ω := by
      simp only [lpScenarioRevenue_def, practicalScenarioRevenue_def]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      congr 1
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [sellClearingMatrix_def, buyClearingMatrix_def, practicalRevenueCoeff_def]
      ring
    rw [← hRevLP]
    exact hcvar ω

end PracticalLPFormulation

end Papers.arxiv_2606_14050

end
