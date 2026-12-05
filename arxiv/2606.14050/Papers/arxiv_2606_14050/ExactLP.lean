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

public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2606_14050.Model
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Grid Restriction Lemma and Exact LP Reformulation

This module formalizes Section 2.2 of `arXiv:2606.14050`: the grid-restriction lemma showing that
optimal bid prices in the conceptual MILP may be restricted to the finite support `Λ_t` of
sampled DAM prices, and the resulting exact linear programming reformulation with precomputed
clearing indicator matrices.

## Main declarations

- `Papers.arxiv_2606_14050.snapSellPrice`, `Papers.arxiv_2606_14050.snapSellQty`,
  `Papers.arxiv_2606_14050.snapBuyPrice`, `Papers.arxiv_2606_14050.snapBuyQty`:
  constructive grid-snapping maps onto `sampledPrices lambdaDA t`.
- `Papers.arxiv_2606_14050.exists_grid_restricted_optimal_of_isConceptualMILPOptimal`:
  existence of an optimal MILP solution whose bid prices all lie in `Λ_t`.
- `Papers.arxiv_2606_14050.sellClearingMatrix`, `Papers.arxiv_2606_14050.buyClearingMatrix`:
  precomputed binary clearing matrices `b^{sell}_{t,ω,n}` and `b^{buy}_{t,ω,n}`.
- `Papers.arxiv_2606_14050.lpScenarioRevenue`, `Papers.arxiv_2606_14050.IsExactLPFeasible`,
  `Papers.arxiv_2606_14050.IsExactLPOptimal`: exact linear programming reformulation.
- `Papers.arxiv_2606_14050.IsExactLPFeasible.to_isConceptualMILPFeasible`,
  `Papers.arxiv_2606_14050.exactLP_exact_reformulation`: exact equivalence between the LP
  reformulation and the conceptual MILP.

## Source correspondence

Compiled source in `Introduction.tex` (`arXiv:2606.14050`):
- `\label{sec:lp}` (`Introduction.tex:188-343`): exact LP reformulation subsection.
- `\label{prop:grid}` (`Introduction.tex:208-227`): grid restriction of optimal bid prices to `Λ_t`.
- Precomputed clearing vectors `b^{buy}_{t,ω}` and `b^{sell}_{t,ω}` (`Introduction.tex:244-260`).
- `\label{eq:lp}` (`Introduction.tex:291-338`): exact LP reformulation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### Grid-snapping construction and Lemma 2.1 -/

section GridRestriction

/-- Snaps a sell bid price `p` upward to the smallest sampled price `q ∈ Λ_t` with `p ≤ q`, or
to the largest sampled price in `Λ_t` when `p` exceeds all sampled prices. -/
@[expose] noncomputable def snapSellPrice {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p : ℝ) : ℝ :=
  if h : ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).Nonempty then
    ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).min' h
  else
    (sampledPrices lambdaDA t).max' (sampledPrices_nonempty lambdaDA t)

/-- Adjusts a sell bid quantity when snapping `p` to `Λ_t`: keeps `x` if at least one scenario
clears `p`, and sets the quantity to `0` if `p` never clears. -/
@[expose] noncomputable def snapSellQty {T : ℕ} {Ω : Type*} [Fintype Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p x : ℝ) : ℝ :=
  if ∃ ω : Ω, p ≤ lambdaDA t ω then x else 0

/-- Snaps a buy bid price `p` downward to the largest sampled price `q ∈ Λ_t` with `q ≤ p`, or
to the smallest sampled price in `Λ_t` when `p` lies below all sampled prices. -/
@[expose] noncomputable def snapBuyPrice {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p : ℝ) : ℝ :=
  if h : ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).Nonempty then
    ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).max' h
  else
    (sampledPrices lambdaDA t).min' (sampledPrices_nonempty lambdaDA t)

/-- Adjusts a buy bid quantity when snapping `p` to `Λ_t`: keeps `x` if at least one scenario
clears `p`, and sets the quantity to `0` if `p` never clears. -/
@[expose] noncomputable def snapBuyQty {T : ℕ} {Ω : Type*} [Fintype Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p x : ℝ) : ℝ :=
  if ∃ ω : Ω, lambdaDA t ω ≤ p then x else 0

lemma snapSellPrice_mem {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p : ℝ) :
    snapSellPrice lambdaDA t p ∈ sampledPrices lambdaDA t := by
  rw [snapSellPrice]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).1
  · exact Finset.max'_mem _ _

lemma snapBuyPrice_mem {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p : ℝ) :
    snapBuyPrice lambdaDA t p ∈ sampledPrices lambdaDA t := by
  rw [snapBuyPrice]
  split_ifs with h
  · exact (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · exact Finset.min'_mem _ _

lemma snapSell_clear_mul_eq {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p x : ℝ) (ω : Ω) :
    sellClear (snapSellPrice lambdaDA t p) (lambdaDA t ω) * snapSellQty lambdaDA t p x =
      sellClear p (lambdaDA t ω) * x := by
  by_cases hex : ∃ ω₀ : Ω, p ≤ lambdaDA t ω₀
  · have hfilt : ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).Nonempty := by
      obtain ⟨ω₀, hω₀⟩ := hex
      exact ⟨lambdaDA t ω₀, Finset.mem_filter.mpr ⟨lambdaDA_mem_sampledPrices lambdaDA t ω₀, hω₀⟩⟩
    have hprice : snapSellPrice lambdaDA t p =
        ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).min' hfilt := by
      simp [snapSellPrice, hfilt]
    have hqty : snapSellQty lambdaDA t p x = x := by
      simp [snapSellQty, hex]
    rw [hprice, hqty]
    have hp_le : p ≤ ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).min' hfilt :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
    by_cases hclear : p ≤ lambdaDA t ω
    · have hmem_filt : lambdaDA t ω ∈ (sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q) :=
        Finset.mem_filter.mpr ⟨lambdaDA_mem_sampledPrices lambdaDA t ω, hclear⟩
      have hmin_le : ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).min' hfilt ≤
          lambdaDA t ω := Finset.min'_le _ _ hmem_filt
      rw [sellClear_of_le hmin_le, sellClear_of_le hclear]
    · have hgt : lambdaDA t ω < p := lt_of_not_ge hclear
      have hgt' : lambdaDA t ω <
          ((sampledPrices lambdaDA t).filter (fun q ↦ p ≤ q)).min' hfilt :=
        lt_of_lt_of_le hgt hp_le
      rw [sellClear_of_gt hgt', sellClear_of_gt hgt]
  · have hqty : snapSellQty lambdaDA t p x = 0 := by
      simp [snapSellQty, hex]
    push Not at hex
    rw [hqty, mul_zero, sellClear_of_gt (hex ω), zero_mul]

lemma snapBuy_clear_mul_eq {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) (p x : ℝ) (ω : Ω) :
    buyClear (snapBuyPrice lambdaDA t p) (lambdaDA t ω) * snapBuyQty lambdaDA t p x =
      buyClear p (lambdaDA t ω) * x := by
  by_cases hex : ∃ ω₀ : Ω, lambdaDA t ω₀ ≤ p
  · have hfilt : ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).Nonempty := by
      obtain ⟨ω₀, hω₀⟩ := hex
      exact ⟨lambdaDA t ω₀, Finset.mem_filter.mpr ⟨lambdaDA_mem_sampledPrices lambdaDA t ω₀, hω₀⟩⟩
    have hprice : snapBuyPrice lambdaDA t p =
        ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).max' hfilt := by
      simp [snapBuyPrice, hfilt]
    have hqty : snapBuyQty lambdaDA t p x = x := by
      simp [snapBuyQty, hex]
    rw [hprice, hqty]
    have hle_p : ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).max' hfilt ≤ p :=
      (Finset.mem_filter.mp (Finset.max'_mem _ hfilt)).2
    by_cases hclear : lambdaDA t ω ≤ p
    · have hmem_filt : lambdaDA t ω ∈ (sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p) :=
        Finset.mem_filter.mpr ⟨lambdaDA_mem_sampledPrices lambdaDA t ω, hclear⟩
      have hle_max : lambdaDA t ω ≤
          ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).max' hfilt :=
        Finset.le_max' _ _ hmem_filt
      rw [buyClear_of_le hle_max, buyClear_of_le hclear]
    · have hgt : p < lambdaDA t ω := lt_of_not_ge hclear
      have hgt' : ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ p)).max' hfilt <
          lambdaDA t ω := lt_of_le_of_lt hle_p hgt
      rw [buyClear_of_gt hgt', buyClear_of_gt hgt]
  · have hqty : snapBuyQty lambdaDA t p x = 0 := by
      simp [snapBuyQty, hex]
    push Not at hex
    rw [hqty, mul_zero, buyClear_of_gt (hex ω), zero_mul]

/-- Snapping buy prices downward and sell prices upward onto `Λ_t` preserves the sell-over-buy
deadband `pBuy ≤ pSell`. -/
lemma snap_deadband {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lambdaDA : Fin T → Ω → ℝ) (t : Fin T) {pBuy pSell : ℝ} (hdead : pBuy ≤ pSell) :
    snapBuyPrice lambdaDA t pBuy ≤ snapSellPrice lambdaDA t pSell := by
  by_cases hS : ((sampledPrices lambdaDA t).filter (fun q ↦ pSell ≤ q)).Nonempty
  · by_cases hB : ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ pBuy)).Nonempty
    · have hB_le : snapBuyPrice lambdaDA t pBuy ≤ pBuy := by
        simp only [snapBuyPrice, hB, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.max'_mem _ hB)).2
      have hS_ge : pSell ≤ snapSellPrice lambdaDA t pSell := by
        simp only [snapSellPrice, hS, ↓reduceDIte]
        exact (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2
      exact le_trans hB_le (le_trans hdead hS_ge)
    · have hB_eq : snapBuyPrice lambdaDA t pBuy =
          (sampledPrices lambdaDA t).min' (sampledPrices_nonempty lambdaDA t) := by
        simp [snapBuyPrice, hB]
      rw [hB_eq]
      exact Finset.min'_le _ _ (snapSellPrice_mem lambdaDA t pSell)
  · have hS_eq : snapSellPrice lambdaDA t pSell =
        (sampledPrices lambdaDA t).max' (sampledPrices_nonempty lambdaDA t) := by
      simp [snapSellPrice, hS]
    rw [hS_eq]
    exact Finset.le_max' _ _ (snapBuyPrice_mem lambdaDA t pBuy)

/-- Lemma 2.1: there exists an optimal solution to the conceptual MILP
whose sell and buy bid prices all lie in the finite sampled price support `Λ_t`. -/
theorem exists_grid_restricted_optimal_of_isConceptualMILPOptimal
    {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {η s₀ sMin sMax xMax α θ : ℝ}
    {xSell pSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy pBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hopt : IsConceptualMILPOptimal π lambdaDA η s₀ sMin sMax xMax α θ
      xSell pSell xBuy pBuy s τ z) :
    ∃ (xSell' pSell' : ∀ t : Fin T, Fin (nSell t) → ℝ)
      (xBuy' pBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ),
      IsConceptualMILPOptimal π lambdaDA η s₀ sMin sMax xMax α θ
        xSell' pSell' xBuy' pBuy' s τ z ∧
      (∀ (t : Fin T) (n : Fin (nSell t)), pSell' t n ∈ sampledPrices lambdaDA t) ∧
      (∀ (t : Fin T) (m : Fin (nBuy t)), pBuy' t m ∈ sampledPrices lambdaDA t) := by
  let xSell' : ∀ t : Fin T, Fin (nSell t) → ℝ :=
    fun t n ↦ snapSellQty lambdaDA t (pSell t n) (xSell t n)
  let pSell' : ∀ t : Fin T, Fin (nSell t) → ℝ :=
    fun t n ↦ snapSellPrice lambdaDA t (pSell t n)
  let xBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ :=
    fun t m ↦ snapBuyQty lambdaDA t (pBuy t m) (xBuy t m)
  let pBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ :=
    fun t m ↦ snapBuyPrice lambdaDA t (pBuy t m)
  have hSellDisp : ∀ t ω,
      milpSellDispatch lambdaDA xSell' pSell' t ω =
        milpSellDispatch lambdaDA xSell pSell t ω := by
    intro t ω
    simp only [milpSellDispatch_def]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    exact snapSell_clear_mul_eq lambdaDA t (pSell t n) (xSell t n) ω
  have hBuyDisp : ∀ t ω,
      milpBuyDispatch lambdaDA xBuy' pBuy' t ω =
        milpBuyDispatch lambdaDA xBuy pBuy t ω := by
    intro t ω
    simp only [milpBuyDispatch_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    exact snapBuy_clear_mul_eq lambdaDA t (pBuy t m) (xBuy t m) ω
  have hRev : ∀ ω,
      milpScenarioRevenue lambdaDA xSell' pSell' xBuy' pBuy' ω =
        milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy ω := by
    intro ω
    simp only [milpScenarioRevenue_def, hSellDisp, hBuyDisp]
  obtain ⟨⟨hs0, hsoc, hsbnd, hxSell, hxBuy, hdead, hcvar⟩, hub⟩ := hopt
  refine ⟨xSell', pSell', xBuy', pBuy', ⟨⟨hs0, ?_, hsbnd, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro t
    simpa [hSellDisp, hBuyDisp] using hsoc t
  · intro t
    refine ⟨fun n ↦ ?_, ?_⟩
    · dsimp [xSell', snapSellQty]
      split_ifs
      · exact (hxSell t).1 n
      · exact le_rfl
    · refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_) (hxSell t).2
      dsimp [xSell', snapSellQty]
      split_ifs
      · exact le_rfl
      · exact (hxSell t).1 n
  · intro t
    refine ⟨fun m ↦ ?_, ?_⟩
    · dsimp [xBuy', snapBuyQty]
      split_ifs
      · exact (hxBuy t).1 m
      · exact le_rfl
    · refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) (hxBuy t).2
      dsimp [xBuy', snapBuyQty]
      split_ifs
      · exact le_rfl
      · exact (hxBuy t).1 m
  · intro t n m
    exact snap_deadband lambdaDA t (hdead t n m)
  · intro ω
    simpa [hRev] using hcvar ω
  · intro xSell2 pSell2 xBuy2 pBuy2 s2 τ2 z2 hfeas2
    have hobj :
        meanCVaRObjective α θ π (milpScenarioRevenue lambdaDA xSell' pSell' xBuy' pBuy') τ z =
          meanCVaRObjective α θ π (milpScenarioRevenue lambdaDA xSell pSell xBuy pBuy) τ z := by
      simp only [meanCVaRObjective_def, hRev]
    rw [hobj]
    exact hub xSell2 pSell2 xBuy2 pBuy2 s2 τ2 z2 hfeas2
  · intro t n
    exact snapSellPrice_mem lambdaDA t (pSell t n)
  · intro t m
    exact snapBuyPrice_mem lambdaDA t (pBuy t m)

end GridRestriction

/-! ### Exact LP reformulation with precomputed clearing matrices -/

section ExactLPFormulation

/-- Precomputed sell-clearing matrix entry
`b^{sell}_{t,ω,n} = 𝕀{λ^{DA}_{t,ω} ≥ p̂^{sell}_{t,(n)}}`. -/
@[expose] noncomputable def sellClearingMatrix {T : ℕ} {Ω : Type*} {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nSell t)) : ℝ :=
  sellClear (pHatSell t n) (lambdaDA t ω)

/-- Precomputed buy-clearing matrix entry
`b^{buy}_{t,ω,n} = 𝕀{λ^{DA}_{t,ω} ≤ p̂^{buy}_{t,(n)}}`. -/
@[expose] noncomputable def buyClearingMatrix {T : ℕ} {Ω : Type*} {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nBuy t)) : ℝ :=
  buyClear (pHatBuy t n) (lambdaDA t ω)

lemma sellClearingMatrix_def {T : ℕ} {Ω : Type*} {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nSell t)) :
    sellClearingMatrix lambdaDA pHatSell t ω n =
      sellClear (pHatSell t n) (lambdaDA t ω) := rfl

lemma buyClearingMatrix_def {T : ℕ} {Ω : Type*} {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (ω : Ω) (n : Fin (nBuy t)) :
    buyClearingMatrix lambdaDA pHatBuy t ω n =
      buyClear (pHatBuy t n) (lambdaDA t ω) := rfl

/-- Scenario revenue `r_ω` in the exact LP reformulation using precomputed clearing matrices. -/
@[expose] def lpScenarioRevenue {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (ω : Ω) : ℝ :=
  ∑ t : Fin T, lambdaDA t ω *
    ((∑ n : Fin (nSell t), bSell t ω n * xSell t n) -
      (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n))

lemma lpScenarioRevenue_def {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (ω : Ω) :
    lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω =
      ∑ t : Fin T, lambdaDA t ω *
        ((∑ n : Fin (nSell t), bSell t ω n * xSell t n) -
          (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n)) := rfl

lemma lpScenarioRevenue_eq_milpScenarioRevenue {T : ℕ} {Ω : Type*} {nSell nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (ω : Ω) :
    lpScenarioRevenue lambdaDA
        (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
        xSell xBuy ω =
      milpScenarioRevenue lambdaDA xSell pHatSell xBuy pHatBuy ω := by
  simp only [lpScenarioRevenue_def, milpScenarioRevenue_def, milpSellDispatch_def,
    milpBuyDispatch_def, sellClearingMatrix_def, buyClearingMatrix_def]

/-- Primal feasibility predicate for the exact LP reformulation `\eqref{eq:lp}`. -/
@[expose] def IsExactLPFeasible {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η s₀ sMin sMax xMax : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : Prop :=
  s 0 = s₀ ∧
  (∀ t : Fin T,
    s t.succ = s t.castSucc + ∑ ω : Ω, π ω *
      (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
        (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n))) ∧
  (∀ t : Fin T, sMin ≤ s t.succ ∧ s t.succ ≤ sMax) ∧
  (∀ t : Fin T, ∑ n : Fin (nSell t), xSell t n ≤ xMax) ∧
  (∀ t : Fin T, ∑ n : Fin (nBuy t), xBuy t n ≤ xMax) ∧
  (∀ (t : Fin T) (n : Fin (nSell t)), 0 ≤ xSell t n) ∧
  (∀ (t : Fin T) (n : Fin (nBuy t)), 0 ≤ xBuy t n) ∧
  (∀ ω : Ω, -lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω - τ ≤ z ω ∧ 0 ≤ z ω)

lemma isExactLPFeasible_iff {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η s₀ sMin sMax xMax : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z ↔
      s 0 = s₀ ∧
      (∀ t : Fin T,
        s t.succ = s t.castSucc + ∑ ω : Ω, π ω *
          (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
            (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n))) ∧
      (∀ t : Fin T, sMin ≤ s t.succ ∧ s t.succ ≤ sMax) ∧
      (∀ t : Fin T, ∑ n : Fin (nSell t), xSell t n ≤ xMax) ∧
      (∀ t : Fin T, ∑ n : Fin (nBuy t), xBuy t n ≤ xMax) ∧
      (∀ (t : Fin T) (n : Fin (nSell t)), 0 ≤ xSell t n) ∧
      (∀ (t : Fin T) (n : Fin (nBuy t)), 0 ≤ xBuy t n) ∧
      (∀ ω : Ω, -lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω - τ ≤ z ω ∧ 0 ≤ z ω) :=
  Iff.rfl

/-- Primal optimality predicate for the exact LP reformulation `\eqref{eq:lp}`. -/
@[expose] noncomputable def IsExactLPOptimal {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η s₀ sMin sMax xMax α θ : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : Prop :=
  IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z ∧
  ∀ (xSell' : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s' : Fin (T + 1) → ℝ) (τ' : ℝ) (z' : Ω → ℝ),
    IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell' xBuy' s' τ' z' →
    meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell' xBuy') τ' z' ≤
      meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy) τ z

lemma isExactLPOptimal_iff {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η s₀ sMin sMax xMax α θ : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) :
    IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z ↔
      IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z ∧
      ∀ (xSell' : ∀ t : Fin T, Fin (nSell t) → ℝ)
        (xBuy' : ∀ t : Fin T, Fin (nBuy t) → ℝ)
        (s' : Fin (T + 1) → ℝ) (τ' : ℝ) (z' : Ω → ℝ),
        IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell' xBuy' s' τ' z' →
        meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell' xBuy') τ' z' ≤
          meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy) τ z :=
  Iff.rfl

/-- Soundness of the exact LP reformulation: every feasible solution of `\eqref{eq:lp}` over
deadband-respecting candidate prices `(pHatSell, pHatBuy)` embeds directly into a feasible
solution of the conceptual MILP with the exact same objective value. -/
theorem IsExactLPFeasible.to_isConceptualMILPFeasible
    {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {η s₀ sMin sMax xMax : ℝ}
    {xSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hdead : ∀ (t : Fin T) (n : Fin (nSell t)) (m : Fin (nBuy t)),
      pHatBuy t m ≤ pHatSell t n)
    (hfeas : IsExactLPFeasible π lambdaDA
      (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
      η s₀ sMin sMax xMax xSell xBuy s τ z) :
    IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax
      xSell pHatSell xBuy pHatBuy s τ z := by
  obtain ⟨hs0, hsoc, hsbnd, hxSellSum, hxBuySum, hxSell0, hxBuy0, hcvar⟩ := hfeas
  refine ⟨hs0, ?_, hsbnd, fun t ↦ ⟨hxSell0 t, hxSellSum t⟩, fun t ↦ ⟨hxBuy0 t, hxBuySum t⟩,
    hdead, ?_⟩
  · intro t
    simpa [milpSellDispatch_def, milpBuyDispatch_def, sellClearingMatrix_def,
      buyClearingMatrix_def] using hsoc t
  · intro ω
    simpa [lpScenarioRevenue_eq_milpScenarioRevenue] using hcvar ω

/-- Exactness of the LP reformulation: if `(pHatSell, pHatBuy)` satisfies the deadband and
covers the sampled price grid `Λ_t` separated by a threshold `pSplit t` (every `p ∈ Λ_t` with
`p ≤ pSplit t` appears in `pHatBuy t` and every `p ∈ Λ_t` with `pSplit t < p` appears in
`pHatSell t`), then any grid-restricted MILP optimum separated by `pSplit` induces an optimal
solution of `\eqref{eq:lp}` with identical objective value. -/
theorem exactLP_exact_reformulation
    {T : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    (pSplit : Fin T → ℝ)
    (hdead : ∀ (t : Fin T) (n : Fin (nSell t)) (m : Fin (nBuy t)),
      pHatBuy t m ≤ pHatSell t n)
    (hcovSell : ∀ (t : Fin T) (p : ℝ),
      p ∈ sampledPrices lambdaDA t → pSplit t < p → ∃ n : Fin (nSell t), pHatSell t n = p)
    (hcovBuy : ∀ (t : Fin T) (p : ℝ),
      p ∈ sampledPrices lambdaDA t → p ≤ pSplit t → ∃ m : Fin (nBuy t), pHatBuy t m = p)
    {η s₀ sMin sMax xMax α θ : ℝ}
    {xSellM pSellM : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuyM pBuyM : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hoptM : IsConceptualMILPOptimal π lambdaDA η s₀ sMin sMax xMax α θ
      xSellM pSellM xBuyM pBuyM s τ z)
    (hsepSell : ∀ (t : Fin T) (n : Fin (nSell t)), pSplit t < pSellM t n)
    (hsepBuy : ∀ (t : Fin T) (m : Fin (nBuy t)), pBuyM t m ≤ pSplit t) :
    ∃ (xSellL : ∀ t : Fin T, Fin (nSell t) → ℝ)
      (xBuyL : ∀ t : Fin T, Fin (nBuy t) → ℝ),
      IsExactLPOptimal π lambdaDA
        (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
        η s₀ sMin sMax xMax α θ xSellL xBuyL s τ z ∧
      meanCVaRObjective α θ π
          (lpScenarioRevenue lambdaDA
            (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
            xSellL xBuyL) τ z =
        meanCVaRObjective α θ π
          (milpScenarioRevenue lambdaDA xSellM pSellM xBuyM pBuyM) τ z := by
  classical
  let activeSell : ∀ t : Fin T, Finset (Fin (nSell t)) :=
    fun t ↦ Finset.univ.filter (fun k ↦ ∃ ω : Ω, pSellM t k ≤ lambdaDA t ω)
  let activeBuy : ∀ t : Fin T, Finset (Fin (nBuy t)) :=
    fun t ↦ Finset.univ.filter (fun k ↦ ∃ ω : Ω, lambdaDA t ω ≤ pBuyM t k)
  have hmapSell : ∀ (t : Fin T) (k : Fin (nSell t)),
      k ∈ activeSell t →
        ∃ n : Fin (nSell t), pHatSell t n = snapSellPrice lambdaDA t (pSellM t k) := by
    intro t k hk
    obtain ⟨_, hex⟩ := Finset.mem_filter.mp hk
    have hfilt : ((sampledPrices lambdaDA t).filter (fun q ↦ pSellM t k ≤ q)).Nonempty := by
      obtain ⟨ω₀, hω₀⟩ := hex
      exact ⟨lambdaDA t ω₀, Finset.mem_filter.mpr ⟨lambdaDA_mem_sampledPrices lambdaDA t ω₀, hω₀⟩⟩
    have hq_mem := snapSellPrice_mem lambdaDA t (pSellM t k)
    have hq_ge : pSellM t k ≤ snapSellPrice lambdaDA t (pSellM t k) := by
      simp only [snapSellPrice, hfilt, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.min'_mem _ hfilt)).2
    exact hcovSell t _ hq_mem (lt_of_lt_of_le (hsepSell t k) hq_ge)
  have hmapBuy : ∀ (t : Fin T) (k : Fin (nBuy t)),
      k ∈ activeBuy t →
        ∃ m : Fin (nBuy t), pHatBuy t m = snapBuyPrice lambdaDA t (pBuyM t k) := by
    intro t k hk
    obtain ⟨_, hex⟩ := Finset.mem_filter.mp hk
    have hfilt : ((sampledPrices lambdaDA t).filter (fun q ↦ q ≤ pBuyM t k)).Nonempty := by
      obtain ⟨ω₀, hω₀⟩ := hex
      exact ⟨lambdaDA t ω₀, Finset.mem_filter.mpr ⟨lambdaDA_mem_sampledPrices lambdaDA t ω₀, hω₀⟩⟩
    have hq_mem := snapBuyPrice_mem lambdaDA t (pBuyM t k)
    have hq_le : snapBuyPrice lambdaDA t (pBuyM t k) ≤ pBuyM t k := by
      simp only [snapBuyPrice, hfilt, ↓reduceDIte]
      exact (Finset.mem_filter.mp (Finset.max'_mem _ hfilt)).2
    exact hcovBuy t _ hq_mem (le_trans hq_le (hsepBuy t k))
  let xSellL : ∀ t : Fin T, Fin (nSell t) → ℝ := fun t n ↦
    ∑ k ∈ activeSell t, if h : k ∈ activeSell t then
      if Classical.choose (hmapSell t k h) = n then xSellM t k else 0 else 0
  let xBuyL : ∀ t : Fin T, Fin (nBuy t) → ℝ := fun t m ↦
    ∑ k ∈ activeBuy t, if h : k ∈ activeBuy t then
      if Classical.choose (hmapBuy t k h) = m then xBuyM t k else 0 else 0
  have hSellSumEq : ∀ t, ∑ n : Fin (nSell t), xSellL t n = ∑ k ∈ activeSell t, xSellM t k := by
    intro t
    dsimp [xSellL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  have hBuySumEq : ∀ t, ∑ m : Fin (nBuy t), xBuyL t m = ∑ k ∈ activeBuy t, xBuyM t k := by
    intro t
    dsimp [xBuyL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  have hSellDispEq : ∀ t ω,
      (∑ n : Fin (nSell t), sellClearingMatrix lambdaDA pHatSell t ω n * xSellL t n) =
        milpSellDispatch lambdaDA xSellM pSellM t ω := by
    intro t ω
    dsimp [xSellL]
    simp only [Finset.mul_sum, sellClearingMatrix_def]
    rw [Finset.sum_comm]
    have hact :
        (∑ k ∈ activeSell t, ∑ n : Fin (nSell t),
          sellClear (pHatSell t n) (lambdaDA t ω) *
            if h : k ∈ activeSell t then
              if Classical.choose (hmapSell t k h) = n then xSellM t k else 0 else 0) =
        ∑ k ∈ activeSell t, sellClear (pSellM t k) (lambdaDA t ω) * xSellM t k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hex : ∃ ω' : Ω, pSellM t k ≤ lambdaDA t ω' := (Finset.mem_filter.mp hk).2
      have hidx : pHatSell t (Classical.choose (hmapSell t k hk)) =
          snapSellPrice lambdaDA t (pSellM t k) := Classical.choose_spec (hmapSell t k hk)
      have hsnap := snapSell_clear_mul_eq lambdaDA t (pSellM t k) (xSellM t k) ω
      have hqty : snapSellQty lambdaDA t (pSellM t k) (xSellM t k) = xSellM t k := by
        simp [snapSellQty, hex]
      rw [← hidx, hqty] at hsnap
      simpa [hk] using hsnap
    rw [hact, milpSellDispatch_def]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
    have hnot : ∀ ω' : Ω, lambdaDA t ω' < pSellM t k := by
      intro ω'
      by_contra hle
      push Not at hle
      exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨ω', hle⟩⟩)
    rw [sellClear_of_gt (hnot ω), zero_mul]
  have hBuyDispEq : ∀ t ω,
      (∑ m : Fin (nBuy t), buyClearingMatrix lambdaDA pHatBuy t ω m * xBuyL t m) =
        milpBuyDispatch lambdaDA xBuyM pBuyM t ω := by
    intro t ω
    dsimp [xBuyL]
    simp only [Finset.mul_sum, buyClearingMatrix_def]
    rw [Finset.sum_comm]
    have hact :
        (∑ k ∈ activeBuy t, ∑ m : Fin (nBuy t),
          buyClear (pHatBuy t m) (lambdaDA t ω) *
            if h : k ∈ activeBuy t then
              if Classical.choose (hmapBuy t k h) = m then xBuyM t k else 0 else 0) =
        ∑ k ∈ activeBuy t, buyClear (pBuyM t k) (lambdaDA t ω) * xBuyM t k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hex : ∃ ω' : Ω, lambdaDA t ω' ≤ pBuyM t k := (Finset.mem_filter.mp hk).2
      have hidx : pHatBuy t (Classical.choose (hmapBuy t k hk)) =
          snapBuyPrice lambdaDA t (pBuyM t k) := Classical.choose_spec (hmapBuy t k hk)
      have hsnap := snapBuy_clear_mul_eq lambdaDA t (pBuyM t k) (xBuyM t k) ω
      have hqty : snapBuyQty lambdaDA t (pBuyM t k) (xBuyM t k) = xBuyM t k := by
        simp [snapBuyQty, hex]
      rw [← hidx, hqty] at hsnap
      simpa [hk] using hsnap
    rw [hact, milpBuyDispatch_def]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk_not ↦ ?_
    have hnot : ∀ ω' : Ω, pBuyM t k < lambdaDA t ω' := by
      intro ω'
      by_contra hle
      push Not at hle
      exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨ω', hle⟩⟩)
    rw [buyClear_of_gt (hnot ω), zero_mul]
  have hRevEq : ∀ ω,
      lpScenarioRevenue lambdaDA
          (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
          xSellL xBuyL ω =
        milpScenarioRevenue lambdaDA xSellM pSellM xBuyM pBuyM ω := by
    intro ω
    simp only [lpScenarioRevenue_def, milpScenarioRevenue_def, hSellDispEq, hBuyDispEq]
  obtain ⟨⟨hs0, hsoc, hsbnd, hxSellM, hxBuyM, _, hcvar⟩, hubM⟩ := hoptM
  have hfeasL : IsExactLPFeasible π lambdaDA
      (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
      η s₀ sMin sMax xMax xSellL xBuyL s τ z := by
    refine ⟨hs0, ?_, hsbnd, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      simpa [hSellDispEq, hBuyDispEq] using hsoc t
    · intro t
      rw [hSellSumEq]
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ ↦ (hxSellM t).1 k)
        (hxSellM t).2
    · intro t
      rw [hBuySumEq]
      exact le_trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ ↦ (hxBuyM t).1 k)
        (hxBuyM t).2
    · intro t n
      refine Finset.sum_nonneg fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]
      split_ifs
      · exact (hxSellM t).1 k
      · exact le_rfl
    · intro t m
      refine Finset.sum_nonneg fun k hk ↦ ?_
      simp only [hk, ↓reduceDIte]
      split_ifs
      · exact (hxBuyM t).1 k
      · exact le_rfl
    · intro ω
      simpa [hRevEq] using hcvar ω
  have hobjEq :
      meanCVaRObjective α θ π
          (lpScenarioRevenue lambdaDA
            (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
            xSellL xBuyL) τ z =
        meanCVaRObjective α θ π
          (milpScenarioRevenue lambdaDA xSellM pSellM xBuyM pBuyM) τ z := by
    simp only [meanCVaRObjective_def, hRevEq]
  refine ⟨xSellL, xBuyL, ⟨hfeasL, ?_⟩, hobjEq⟩
  intro xSell2 xBuy2 s2 τ2 z2 hfeas2
  rw [hobjEq]
  have hfeas2M := hfeas2.to_isConceptualMILPFeasible hdead
  have hobj2 :
      meanCVaRObjective α θ π
          (lpScenarioRevenue lambdaDA
            (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
            xSell2 xBuy2) τ2 z2 =
        meanCVaRObjective α θ π
          (milpScenarioRevenue lambdaDA xSell2 pHatSell xBuy2 pHatBuy) τ2 z2 := by
    simp only [meanCVaRObjective_def, lpScenarioRevenue_eq_milpScenarioRevenue]
  rw [hobj2]
  exact hubM xSell2 pHatSell xBuy2 pHatBuy s2 τ2 z2 hfeas2M

end ExactLPFormulation

end Papers.arxiv_2606_14050

end
