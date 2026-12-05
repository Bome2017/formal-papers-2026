module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Baggiani, Martin Herdegen, Leandro
   Sanchez-Betancourt, "Competition between DEXs through Dynamic Fees", arXiv:2603.09669 (v1),
   https://arxiv.org/abs/2603.09669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TridiagonalExponential
public import PaperLib.Probability.Finance.MarketMaker
public import Papers.arxiv_2603_09669.Defs
public import Papers.arxiv_2603_09669.DuopolyHJB

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Independence.Integration

/-!
# Dynamic Fee Competition Between DEXs: Comparative Statics and Calibrations

Formalization of Remark 2.3, Section 3, and Section 4 of Baggiani, Herdegen, and
Sanchez-Betancourt (`arXiv:2603.09669v1`), proved under standard Lean axioms.

## Main declarations

- `weightedBenchmarkBuy`, `weightedBenchmarkSell`, `weightedBenchmarkBuy_mem_Icc`,
  `weightedBenchmarkSell_mem_Icc`, `weightedBenchmark_kappaComp_zero`,
  `controlledBuyIntensity_eq_weightedBenchmark`, `controlledSellIntensity_eq_weightedBenchmark`:
  switching thresholds (`main_New.tex:146,563`).
- `DexPool.scaleKappa`, `baselineBuySpread`, `baselineSellSpread`, `baselineBuySpread_scaleKappa`,
  `baselineSellSpread_scaleKappa`, `baselineBuySpread_strictAnti_aggKappa`,
  `baselineSellSpread_strictAnti_aggKappa`: `1 / k^a` scaling (Remark 2.3, `main_New.tex:487--493`).
- `TwoStateCompetitivePool`, `TwoStateCompetitivePool.ofDexPool`, `twoStateWeight`, `twoStateValue`,
  `twoStateOptBuyFee`, `twoStateOptSellFee`, `twoStateValue_hjb_solution`,
  `twoStateOptBuyFee_strictMono_oracle`, `twoStateOptSellFee_strictAnti_oracle`,
  `twoStateValue_second_deriv_pos`, `twoStateValue_second_deriv_pos_one`,
  `dexPool_twoState_oracle_comparative_statics`: two-state HJB and oracle comparative statics.
- `pathwiseSlippage`, `pathwiseConvexityCharge`, `pathwiseSlippage_eq_convexity_add_fee`,
  `pathwiseConvexityCharge_nonneg`, `duopoly_pathwise_slippage_eq_convexity_add_fee`,
  `integral_pathwiseSlippage_eq_convexity_add_fee`: slippage decomposition.
- `section3BenchmarkDuopoly`, `isDuopolyMarket_section3Benchmark`, `altCanonicalDuopoly`,
  `isDuopolyMarket_altCanonical`, `constantFeeBenchmark`, `constantFeeBenchmark_eq_optFees_avg`,
  `duopoly_orderStats_locationScale`, `duopoly_orderStats_iid_locationScale`: calibrations,
  constant-fee rule, and order-statistics dispersion (`main_New.tex:498--503, 669, 756--816`).
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix
namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok

/-! ### 1. Weighted-Average Switching Threshold and Effective Outside Option -/

/-- Weighted-average buy switching threshold combining oracle price `s` and `Q.buyRateAt j`. -/
def weightedBenchmarkBuy (P Q : DexPool) (s : ℝ) (j : Q.NodeIdx) : ℝ :=
  (P.kappaOracle / P.aggKappa) * s + (P.kappaComp / P.aggKappa) * Q.buyRateAt j
theorem weightedBenchmarkBuy_def : weightedBenchmarkBuy = fun P Q s j ↦
    (P.kappaOracle / P.aggKappa) * s + (P.kappaComp / P.aggKappa) * Q.buyRateAt j := by ext; rfl
@[simp, grind =] theorem weightedBenchmarkBuy_apply (P Q : DexPool) (s : ℝ) (j : Q.NodeIdx) :
    weightedBenchmarkBuy P Q s j =
      (P.kappaOracle / P.aggKappa) * s + (P.kappaComp / P.aggKappa) * Q.buyRateAt j := by rfl
/-- Weighted-average sell switching threshold combining oracle price `s` and `Q.sellRateAt j`. -/
def weightedBenchmarkSell (P Q : DexPool) (s : ℝ) (j : Q.NodeIdx) : ℝ :=
  (P.kappaOracle / P.aggKappa) * s + (P.kappaComp / P.aggKappa) * Q.sellRateAt j
theorem weightedBenchmarkSell_def : weightedBenchmarkSell = fun P Q s j ↦
    (P.kappaOracle / P.aggKappa) * s + (P.kappaComp / P.aggKappa) * Q.sellRateAt j := by ext; rfl
@[simp, grind =] theorem weightedBenchmarkSell_apply (P Q : DexPool) (s : ℝ) (j : Q.NodeIdx) :
    weightedBenchmarkSell P Q s j =
      (P.kappaOracle / P.aggKappa) * s + (P.kappaComp / P.aggKappa) * Q.sellRateAt j := by rfl

/-- The oracle and competitor weights sum to `1` whenever `P.aggKappa ≠ 0`. -/
theorem weightedBenchmark_weights_sum (P : DexPool) (hk : P.aggKappa ≠ 0) :
    P.kappaOracle / P.aggKappa + P.kappaComp / P.aggKappa = 1 := by
  rw [← add_div, ← DexPool.aggKappa_apply, div_self hk]
/-- For any competitive pool `P`, both switching weights lie in `(0, 1)`. -/
theorem weightedBenchmark_weights_mem_Ioo (P : DexPool) [IsCompetitivePool P] :
    P.kappaOracle / P.aggKappa ∈ Set.Ioo 0 1 ∧ P.kappaComp / P.aggKappa ∈ Set.Ioo 0 1 :=
  ⟨⟨div_pos IsCompetitivePool.kappaOracle_pos P.aggKappa_pos, (div_lt_one P.aggKappa_pos).mpr
      (by rw [DexPool.aggKappa_apply]; linarith [IsCompetitivePool.kappaComp_pos (P := P)])⟩,
   ⟨div_pos IsCompetitivePool.kappaComp_pos P.aggKappa_pos, (div_lt_one P.aggKappa_pos).mpr
      (by rw [DexPool.aggKappa_apply]; linarith [IsCompetitivePool.kappaOracle_pos (P := P)])⟩⟩
private lemma convex_comb_mem_Icc {w₁ w₂ a b : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hsum : w₁ + w₂ = 1) : w₁ * a + w₂ * b ∈ Set.Icc (min a b) (max a b) :=
  ⟨by linarith [mul_le_mul_of_nonneg_left (min_le_left a b) hw₁,
      mul_le_mul_of_nonneg_left (min_le_right a b) hw₂,
      show w₁ * min a b + w₂ * min a b = min a b by rw [← add_mul, hsum, one_mul]],
   by linarith [mul_le_mul_of_nonneg_left (le_max_left a b) hw₁,
      mul_le_mul_of_nonneg_left (le_max_right a b) hw₂,
      show w₁ * max a b + w₂ * max a b = max a b by rw [← add_mul, hsum, one_mul]]⟩
/-- Convex-hull bounds on `weightedBenchmarkBuy P Q s j` for any competitive pool `P`. -/
theorem weightedBenchmarkBuy_mem_Icc (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    (j : Q.NodeIdx) :
    weightedBenchmarkBuy P Q s j ∈ Set.Icc (min s (Q.buyRateAt j)) (max s (Q.buyRateAt j)) := by
  rw [weightedBenchmarkBuy_apply]; exact convex_comb_mem_Icc
    (weightedBenchmark_weights_mem_Ioo P).1.1.le (weightedBenchmark_weights_mem_Ioo P).2.1.le
    (weightedBenchmark_weights_sum P P.aggKappa_pos.ne')
/-- Convex-hull bounds on `weightedBenchmarkSell P Q s j` for any competitive pool `P`. -/
theorem weightedBenchmarkSell_mem_Icc (P Q : DexPool) [IsCompetitivePool P] (s : ℝ)
    (j : Q.NodeIdx) :
    weightedBenchmarkSell P Q s j ∈ Set.Icc (min s (Q.sellRateAt j)) (max s (Q.sellRateAt j)) := by
  rw [weightedBenchmarkSell_apply]; exact convex_comb_mem_Icc
    (weightedBenchmark_weights_mem_Ioo P).1.1.le (weightedBenchmark_weights_mem_Ioo P).2.1.le
    (weightedBenchmark_weights_sum P P.aggKappa_pos.ne')
/-- Monopoly limit: when `P.kappaComp = 0` and `P.kappaOracle ≠ 0`, both thresholds equal `s`. -/
theorem weightedBenchmark_kappaComp_zero (P Q : DexPool) (hk0 : P.kappaOracle ≠ 0)
    (hk1 : P.kappaComp = 0) (s : ℝ) (j : Q.NodeIdx) :
    weightedBenchmarkBuy P Q s j = s ∧ weightedBenchmarkSell P Q s j = s := by
  simp [DexPool.aggKappa_apply, hk1, hk0]
/-- Competitor-quote monotonicity: higher competing quotes strictly raise `weightedBenchmarkBuy`
and `weightedBenchmarkSell` for any competitive pool `P`. -/
theorem weightedBenchmark_strictMono_compQuote (P Q : DexPool) [IsCompetitivePool P]
    (s : ℝ) {j₁ j₂ : Q.NodeIdx} :
    (Q.buyRateAt j₁ < Q.buyRateAt j₂ →
      weightedBenchmarkBuy P Q s j₁ < weightedBenchmarkBuy P Q s j₂) ∧
    (Q.sellRateAt j₁ < Q.sellRateAt j₂ →
      weightedBenchmarkSell P Q s j₁ < weightedBenchmarkSell P Q s j₂) :=
  let hw := (weightedBenchmark_weights_mem_Ioo P).2.1
  ⟨fun h ↦ by simp only [weightedBenchmarkBuy_apply]; linarith [mul_lt_mul_of_pos_left h hw],
   fun h ↦ by simp only [weightedBenchmarkSell_apply]; linarith [mul_lt_mul_of_pos_left h hw]⟩
/-- Controlled buy arrival intensity centered at `weightedBenchmarkBuy P Q s j`. -/
theorem controlledBuyIntensity_eq_weightedBenchmark (P Q : DexPool) [IsCompetitivePool P]
    (s m : ℝ) (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledBuyIntensity P Q s 0 m i j = if 0 < i.val then
      P.lamBuy * Real.exp (P.aggKappa * (weightedBenchmarkBuy P Q s j - P.feeBuyRateAt i m) *
        P.buyDeltaAt i) else 0 := by
  rw [controlledBuyIntensity_apply, weightedBenchmarkBuy_apply]; split_ifs
  · congr 2; have hk := P.aggKappa_pos.ne'; rw [DexPool.aggKappa_apply] at hk ⊢; field_simp; ring
  · rfl
/-- Controlled sell arrival intensity centered at `weightedBenchmarkSell P Q s j`. -/
theorem controlledSellIntensity_eq_weightedBenchmark (P Q : DexPool) [IsCompetitivePool P]
    (s p : ℝ) (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledSellIntensity P Q s 0 p i j = if i.val < 2 * P.reserveGrid.halfLen then
      P.lamSell * Real.exp (P.aggKappa * (P.feeSellRateAt i p - weightedBenchmarkSell P Q s j) *
        P.sellDeltaAt i) else 0 := by
  rw [controlledSellIntensity_apply, weightedBenchmarkSell_apply]; split_ifs
  · congr 2; have hk := P.aggKappa_pos.ne'; rw [DexPool.aggKappa_apply] at hk ⊢; field_simp; ring
  · rfl

/-! ### 2. Aggregate Sensitivity Scaling `1 / k^a` -/

/-- Rescale a liquidity pool's oracle and competitor decay sensitivities by `c`. -/
def DexPool.scaleKappa (P : DexPool) (c : ℝ) : DexPool :=
  ⟨P.marketMaker, P.reserveGrid, P.lamBuy, P.lamSell, c * P.kappaOracle, c * P.kappaComp⟩
theorem DexPool.scaleKappa_def : DexPool.scaleKappa = fun P c ↦
    ⟨P.marketMaker, P.reserveGrid, P.lamBuy, P.lamSell, c * P.kappaOracle, c * P.kappaComp⟩ := by
  ext <;> rfl
@[simp, grind =] theorem DexPool.scaleKappa_apply (P : DexPool) (c : ℝ) : P.scaleKappa c =
    ⟨P.marketMaker, P.reserveGrid, P.lamBuy, P.lamSell, c * P.kappaOracle, c * P.kappaComp⟩ := by
  rfl
/-- Positive sensitivity scaling `c > 0` preserves `IsCompetitivePool`. -/
theorem isCompetitivePool_scaleKappa (P : DexPool) [hP : IsCompetitivePool P] {c : ℝ}
    (hc : 0 < c) : IsCompetitivePool (P.scaleKappa c) :=
  { cfmm := @IsCompetitivePool.cfmm P hP, grid := @IsCompetitivePool.grid P hP
    halfLen_pos := @IsCompetitivePool.halfLen_pos P hP, lamBuy_pos := hP.lamBuy_pos
    lamSell_pos := hP.lamSell_pos, kappaOracle_pos := mul_pos hc hP.kappaOracle_pos
    kappaComp_pos := mul_pos hc hP.kappaComp_pos }
/-- Scaling sensitivities by `c` multiplies `P.aggKappa` by `c`. -/
theorem DexPool.aggKappa_scaleKappa (P : DexPool) (c : ℝ) :
    (P.scaleKappa c).aggKappa = c * P.aggKappa := by
  rw [DexPool.aggKappa_apply, DexPool.scaleKappa_apply, DexPool.aggKappa_apply]; ring
/-- Invariance of switching thresholds under nonzero sensitivity scaling `c ≠ 0`. -/
theorem weightedBenchmark_scaleKappa (P Q : DexPool) {c : ℝ} (hc : c ≠ 0) (s : ℝ)
    (j : Q.NodeIdx) : weightedBenchmarkBuy (P.scaleKappa c) Q s j = weightedBenchmarkBuy P Q s j ∧
    weightedBenchmarkSell (P.scaleKappa c) Q s j = weightedBenchmarkSell P Q s j := by
  rw [weightedBenchmarkBuy_apply, weightedBenchmarkBuy_apply, weightedBenchmarkSell_apply,
    weightedBenchmarkSell_apply, DexPool.aggKappa_scaleKappa, DexPool.scaleKappa_apply]
  dsimp only; rw [mul_div_mul_left _ _ hc, mul_div_mul_left _ _ hc]; exact ⟨rfl, rfl⟩
/-- Zero-inventory baseline buy spread `1 / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i)`. -/
def baselineBuySpread (P : DexPool) (i : P.NodeIdx) : ℝ :=
  1 / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i)
theorem baselineBuySpread_def : baselineBuySpread = fun P i ↦
    1 / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i) := by ext; rfl
@[simp, grind =] theorem baselineBuySpread_apply (P : DexPool) (i : P.NodeIdx) :
    baselineBuySpread P i = 1 / (P.aggKappa * P.buyRateAt i * P.buyDeltaAt i) := by rfl
/-- Zero-inventory baseline sell spread `1 / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i)`. -/
def baselineSellSpread (P : DexPool) (i : P.NodeIdx) : ℝ :=
  1 / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i)
theorem baselineSellSpread_def : baselineSellSpread = fun P i ↦
    1 / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i) := by ext; rfl
@[simp, grind =] theorem baselineSellSpread_apply (P : DexPool) (i : P.NodeIdx) :
    baselineSellSpread P i = 1 / (P.aggKappa * P.sellRateAt i * P.sellDeltaAt i) := by rfl
private lemma grid_rate_delta_congr (P P' : DexPool) (hmm : P'.marketMaker = P.marketMaker)
    (hgrid : P'.reserveGrid = P.reserveGrid) {k : ℕ}
    (hk : k < 2 * P.reserveGrid.halfLen + 1) (hk' : k < 2 * P'.reserveGrid.halfLen + 1) :
    P'.buyRateAt ⟨k, hk'⟩ = P.buyRateAt ⟨k, hk⟩ ∧ P'.buyDeltaAt ⟨k, hk'⟩ = P.buyDeltaAt ⟨k, hk⟩ ∧
    P'.sellRateAt ⟨k, hk'⟩ = P.sellRateAt ⟨k, hk⟩ ∧
    P'.sellDeltaAt ⟨k, hk'⟩ = P.sellDeltaAt ⟨k, hk⟩ := by
  rcases P' with ⟨mm', grid', _⟩; dsimp only at hmm hgrid hk' ⊢; subst hmm hgrid
  exact ⟨rfl, rfl, rfl, rfl⟩
/-- Exact `1 / c` scaling of `baselineBuySpread` when sensitivities are scaled by `c`. -/
theorem baselineBuySpread_scaleKappa (P : DexPool) (c : ℝ) (i : P.NodeIdx) :
    baselineBuySpread (P.scaleKappa c) ⟨i.val, by simp [i.isLt]⟩ =
      (1 / c) * baselineBuySpread P i := by
  have h := grid_rate_delta_congr P (P.scaleKappa c) (by simp) (by simp) i.isLt (by simp [i.isLt])
  rw [baselineBuySpread_apply, baselineBuySpread_apply, P.aggKappa_scaleKappa c, h.1, h.2.1,
    mul_assoc c, mul_assoc c, one_div_mul_one_div]
/-- Exact `1 / c` scaling of `baselineSellSpread` when sensitivities are scaled by `c`. -/
theorem baselineSellSpread_scaleKappa (P : DexPool) (c : ℝ) (i : P.NodeIdx) :
    baselineSellSpread (P.scaleKappa c) ⟨i.val, by simp [i.isLt]⟩ =
      (1 / c) * baselineSellSpread P i := by
  have h := grid_rate_delta_congr P (P.scaleKappa c) (by simp) (by simp) i.isLt (by simp [i.isLt])
  rw [baselineSellSpread_apply, baselineSellSpread_apply, P.aggKappa_scaleKappa c, h.2.2.1, h.2.2.2,
    mul_assoc c, mul_assoc c, one_div_mul_one_div]
/-- Reducing aggregate sensitivity strictly increases `baselineBuySpread` at `0 < i.val`. -/
theorem baselineBuySpread_strictAnti_aggKappa (P P' : DexPool) [IsCompetitivePool P]
    [IsCompetitivePool P'] (hmm : P'.marketMaker = P.marketMaker)
    (hgrid : P'.reserveGrid = P.reserveGrid) {i : P.NodeIdx} (hi : 0 < i.val)
    (hk : P'.aggKappa < P.aggKappa) :
    baselineBuySpread P i < baselineBuySpread P' ⟨i.val, hgrid.symm ▸ i.isLt⟩ := by
  have h := grid_rate_delta_congr P P' hmm hgrid i.isLt (hgrid.symm ▸ i.isLt)
  have hc := mul_pos (P.buyRateAt_pos hi) (P.buyDeltaAt_pos hi)
  rw [baselineBuySpread_apply, baselineBuySpread_apply, h.1, h.2.1, mul_assoc, mul_assoc]
  exact one_div_lt_one_div_of_lt (mul_pos P'.aggKappa_pos hc) (mul_lt_mul_of_pos_right hk hc)
/-- Reducing aggregate sensitivity strictly increases `baselineSellSpread` at active sell
nodes `i.val < 2 * P.reserveGrid.halfLen`. -/
theorem baselineSellSpread_strictAnti_aggKappa (P P' : DexPool) [IsCompetitivePool P]
    [IsCompetitivePool P'] (hmm : P'.marketMaker = P.marketMaker)
    (hgrid : P'.reserveGrid = P.reserveGrid) {i : P.NodeIdx}
    (hi : i.val < 2 * P.reserveGrid.halfLen) (hk : P'.aggKappa < P.aggKappa) :
    baselineSellSpread P i < baselineSellSpread P' ⟨i.val, hgrid.symm ▸ i.isLt⟩ := by
  have h := grid_rate_delta_congr P P' hmm hgrid i.isLt (hgrid.symm ▸ i.isLt)
  have hc := mul_pos (P.sellRateAt_pos hi) (P.sellDeltaAt_pos hi)
  rw [baselineSellSpread_apply, baselineSellSpread_apply, h.2.2.1, h.2.2.2, mul_assoc, mul_assoc]
  exact one_div_lt_one_div_of_lt (mul_pos P'.aggKappa_pos hc) (mul_lt_mul_of_pos_right hk hc)

/-! ### 3. Two-State Competitive Pool, HJB Equations, and Oracle-Price Comparative Statics -/

/-- Two-state (`Fin 2`) competitive liquidity pool across adjacent nodes `(0, 1)`. -/
@[ext] structure TwoStateCompetitivePool where
  /-- Baseline buy arrival intensity at node `1`. -/ lamBuy : ℝ
  /-- Baseline sell arrival intensity at node `0`. -/ lamSell : ℝ
  /-- Oracle-price sensitivity parameter. -/ kappaOracle : ℝ
  /-- Competitor-quote sensitivity parameter. -/ kappaComp : ℝ
  /-- Discrete buy exchange rate `Z_-` at node `1`. -/ buyRate : ℝ
  /-- Discrete sell exchange rate `Z_+` at node `0`. -/ sellRate : ℝ
  /-- Risky-asset step size `Δ` between node `0` and node `1`. -/ stepDelta : ℝ
  /-- Positivity of `lamBuy`. -/ lamBuy_pos : 0 < lamBuy
  /-- Positivity of `lamSell`. -/ lamSell_pos : 0 < lamSell
  /-- Positivity of `kappaOracle`. -/ kappaOracle_pos : 0 < kappaOracle
  /-- Positivity of `kappaComp`. -/ kappaComp_pos : 0 < kappaComp
  /-- Positivity of `buyRate`. -/ buyRate_pos : 0 < buyRate
  /-- Positivity of `sellRate`. -/ sellRate_pos : 0 < sellRate
  /-- Positivity of `stepDelta`. -/ stepDelta_pos : 0 < stepDelta

/-- Aggregate exponential decay parameter `kappaOracle + kappaComp` of a two-state pool. -/
def TwoStateCompetitivePool.aggKappa (P : TwoStateCompetitivePool) : ℝ :=
  P.kappaOracle + P.kappaComp
theorem TwoStateCompetitivePool.aggKappa_def :
    TwoStateCompetitivePool.aggKappa = fun P ↦ P.kappaOracle + P.kappaComp := by ext; rfl
@[simp, grind =] theorem TwoStateCompetitivePool.aggKappa_apply (P : TwoStateCompetitivePool) :
    P.aggKappa = P.kappaOracle + P.kappaComp := by rfl
/-- Positivity of `P.aggKappa` for any two-state competitive pool `P`. -/
theorem TwoStateCompetitivePool.aggKappa_pos (P : TwoStateCompetitivePool) : 0 < P.aggKappa :=
  P.aggKappa_apply ▸ add_pos P.kappaOracle_pos P.kappaComp_pos

/-- Instantiation of `TwoStateCompetitivePool` from adjacent nodes `(j.castSucc, j.succ)`. -/
def TwoStateCompetitivePool.ofDexPool (P : DexPool) [IsCompetitivePool P]
    (j : Fin (2 * P.reserveGrid.halfLen)) : TwoStateCompetitivePool :=
  ⟨P.lamBuy, P.lamSell, P.kappaOracle, P.kappaComp, P.buyRateAt j.succ, P.sellRateAt j.castSucc,
    P.reserveGrid.stepDelta j, IsCompetitivePool.lamBuy_pos, IsCompetitivePool.lamSell_pos,
    IsCompetitivePool.kappaOracle_pos, IsCompetitivePool.kappaComp_pos,
    P.buyRateAt_pos (Nat.succ_pos j.val), P.sellRateAt_pos (Fin.val_castSucc j ▸ j.isLt),
    P.reserveGrid.stepDelta_pos j⟩
@[simp, grind =] theorem TwoStateCompetitivePool.ofDexPool_apply (P : DexPool)
    [IsCompetitivePool P] (j : Fin (2 * P.reserveGrid.halfLen)) :
    TwoStateCompetitivePool.ofDexPool P j =
      ⟨P.lamBuy, P.lamSell, P.kappaOracle, P.kappaComp, P.buyRateAt j.succ, P.sellRateAt j.castSucc,
        P.reserveGrid.stepDelta j, IsCompetitivePool.lamBuy_pos, IsCompetitivePool.lamSell_pos,
        IsCompetitivePool.kappaOracle_pos, IsCompetitivePool.kappaComp_pos,
        P.buyRateAt_pos (Nat.succ_pos j.val), P.sellRateAt_pos (Fin.val_castSucc j ▸ j.isLt),
        P.reserveGrid.stepDelta_pos j⟩ := by rfl
/-- Across an adjacent edge `j`, the induced buy rate and sell rate of `ofDexPool P j` agree. -/
theorem TwoStateCompetitivePool.ofDexPool_buyRate_eq_sellRate (P : DexPool) [IsCompetitivePool P]
    (j : Fin (2 * P.reserveGrid.halfLen)) : (TwoStateCompetitivePool.ofDexPool P j).buyRate =
      (TwoStateCompetitivePool.ofDexPool P j).sellRate := by
  rw [TwoStateCompetitivePool.ofDexPool_apply]; exact P.buyRateAt_succ_eq_sellRateAt j

/-- Superdiagonal transition rate `0 → 1` (taker sell order) for the two-state pool. -/
def twoStateGenUp (P : TwoStateCompetitivePool) (sCompSell s : ℝ) : Fin 1 → ℝ := fun _ ↦
  P.lamSell * Real.exp
    ((P.aggKappa * P.sellRate - P.kappaOracle * s - P.kappaComp * sCompSell) * P.stepDelta - 1)
theorem twoStateGenUp_def : twoStateGenUp = fun P sCompSell s _ ↦ P.lamSell * Real.exp
    ((P.aggKappa * P.sellRate - P.kappaOracle * s - P.kappaComp * sCompSell) *
      P.stepDelta - 1) := by ext; rfl
@[simp, grind =] theorem twoStateGenUp_apply (P : TwoStateCompetitivePool) (sCompSell s : ℝ)
    (r : Fin 1) : twoStateGenUp P sCompSell s r = P.lamSell * Real.exp
      ((P.aggKappa * P.sellRate - P.kappaOracle * s - P.kappaComp * sCompSell) *
        P.stepDelta - 1) := by rfl
/-- Subdiagonal transition rate `1 → 0` (taker buy order) for the two-state pool. -/
def twoStateGenDn (P : TwoStateCompetitivePool) (sCompBuy s : ℝ) : Fin 1 → ℝ := fun _ ↦
  P.lamBuy * Real.exp
    ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * P.buyRate) * P.stepDelta - 1)
theorem twoStateGenDn_def : twoStateGenDn = fun P sCompBuy s _ ↦ P.lamBuy * Real.exp
    ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * P.buyRate) *
      P.stepDelta - 1) := by ext; rfl
@[simp, grind =] theorem twoStateGenDn_apply (P : TwoStateCompetitivePool) (sCompBuy s : ℝ)
    (r : Fin 1) : twoStateGenDn P sCompBuy s r = P.lamBuy * Real.exp
      ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * P.buyRate) *
        P.stepDelta - 1) := by rfl

/-- Two-state Cole--Hopf matrix-exponential weight `w_i(τ, s)` for time-to-maturity `τ`. -/
def twoStateWeight (P : TwoStateCompetitivePool) (sCompBuy sCompSell s τ : ℝ) (i : Fin 2) : ℝ :=
  (NormedSpace.exp (τ • Matrix.tridiagGenerator
    (twoStateGenUp P sCompSell s) (twoStateGenDn P sCompBuy s)) *ᵥ (fun _ ↦ 1)) i
theorem twoStateWeight_def : twoStateWeight = fun P sCompBuy sCompSell s τ i ↦
    (NormedSpace.exp (τ • Matrix.tridiagGenerator
      (twoStateGenUp P sCompSell s) (twoStateGenDn P sCompBuy s)) *ᵥ (fun _ ↦ 1)) i := by ext; rfl
@[simp, grind =] theorem twoStateWeight_apply (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s τ : ℝ) (i : Fin 2) : twoStateWeight P sCompBuy sCompSell s τ i =
      (NormedSpace.exp (τ • Matrix.tridiagGenerator
        (twoStateGenUp P sCompSell s) (twoStateGenDn P sCompBuy s)) *ᵥ (fun _ ↦ 1)) i := by rfl
/-- At zero time-to-maturity `τ = 0`, `twoStateWeight` equals `1`. -/
theorem twoStateWeight_zero (P : TwoStateCompetitivePool) (sCompBuy sCompSell s : ℝ)
    (i : Fin 2) : twoStateWeight P sCompBuy sCompSell s 0 i = 1 := by
  rw [twoStateWeight_apply, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
/-- For `0 ≤ τ`, `twoStateWeight` is strictly positive at both states. -/
theorem twoStateWeight_pos (P : TwoStateCompetitivePool) (sCompBuy sCompSell s : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin 2) : 0 < twoStateWeight P sCompBuy sCompSell s τ i := by
  rw [twoStateWeight_apply]; exact Matrix.pos_exp_smul_mulVec_ones_of_nonneg
    (Matrix.tridiagGenerator_nonneg
      (fun r ↦ by rw [twoStateGenUp_apply]; exact (mul_pos P.lamSell_pos (Real.exp_pos _)).le)
      (fun r ↦ by rw [twoStateGenDn_apply]; exact (mul_pos P.lamBuy_pos (Real.exp_pos _)).le)) hτ i

/-- Two-state Cole--Hopf value function `v_i(τ, s, cash)` with time-to-maturity `τ` and `cash`. -/
def twoStateValue (P : TwoStateCompetitivePool) (sCompBuy sCompSell s τ : ℝ) (i : Fin 2)
    (cash : ℝ) : ℝ :=
  Real.coleHopfLogValue P.aggKappa (twoStateWeight P sCompBuy sCompSell s τ i) cash
theorem twoStateValue_def : twoStateValue = fun P sCompBuy sCompSell s τ i cash ↦
    Real.coleHopfLogValue P.aggKappa (twoStateWeight P sCompBuy sCompSell s τ i) cash := by ext; rfl
@[simp, grind =] theorem twoStateValue_apply (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s τ : ℝ) (i : Fin 2) (cash : ℝ) :
    twoStateValue P sCompBuy sCompSell s τ i cash =
      Real.coleHopfLogValue P.aggKappa (twoStateWeight P sCompBuy sCompSell s τ i) cash := by rfl
/-- At zero time-to-maturity `τ = 0`, `twoStateValue` equals the terminal cash account `cash`. -/
theorem twoStateValue_zero (P : TwoStateCompetitivePool) (sCompBuy sCompSell s : ℝ)
    (i : Fin 2) (cash : ℝ) : twoStateValue P sCompBuy sCompSell s 0 i cash = cash := by
  simp [Real.coleHopfLogValue_apply]

/-- Optimal feedback buy fee `m*(τ, s)` at node `1` of the two-state competitive pool. -/
def twoStateOptBuyFee (P : TwoStateCompetitivePool) (sCompBuy sCompSell s τ : ℝ) : ℝ :=
  Real.expTiltOpt P.aggKappa (P.buyRate * P.stepDelta)
    (twoStateValue P sCompBuy sCompSell s τ 0 0 - twoStateValue P sCompBuy sCompSell s τ 1 0)
theorem twoStateOptBuyFee_def : twoStateOptBuyFee = fun P sCompBuy sCompSell s τ ↦
    Real.expTiltOpt P.aggKappa (P.buyRate * P.stepDelta)
      (twoStateValue P sCompBuy sCompSell s τ 0 0 - twoStateValue P sCompBuy sCompSell s τ 1 0) :=
  by ext; rfl
@[simp, grind =] theorem twoStateOptBuyFee_apply (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s τ : ℝ) : twoStateOptBuyFee P sCompBuy sCompSell s τ =
      Real.expTiltOpt P.aggKappa (P.buyRate * P.stepDelta)
        (twoStateValue P sCompBuy sCompSell s τ 0 0 -
          twoStateValue P sCompBuy sCompSell s τ 1 0) := by rfl
/-- Optimal feedback sell fee `p*(τ, s)` at node `0` of the two-state competitive pool. -/
def twoStateOptSellFee (P : TwoStateCompetitivePool) (sCompBuy sCompSell s τ : ℝ) : ℝ :=
  Real.expTiltOpt P.aggKappa (P.sellRate * P.stepDelta)
    (twoStateValue P sCompBuy sCompSell s τ 1 0 - twoStateValue P sCompBuy sCompSell s τ 0 0)
theorem twoStateOptSellFee_def : twoStateOptSellFee = fun P sCompBuy sCompSell s τ ↦
    Real.expTiltOpt P.aggKappa (P.sellRate * P.stepDelta)
      (twoStateValue P sCompBuy sCompSell s τ 1 0 - twoStateValue P sCompBuy sCompSell s τ 0 0) :=
  by ext; rfl
@[simp, grind =] theorem twoStateOptSellFee_apply (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s τ : ℝ) : twoStateOptSellFee P sCompBuy sCompSell s τ =
      Real.expTiltOpt P.aggKappa (P.sellRate * P.stepDelta)
        (twoStateValue P sCompBuy sCompSell s τ 1 0 -
          twoStateValue P sCompBuy sCompSell s τ 0 0) := by rfl
/-- At `τ = 0`, `twoStateOptBuyFee` and `twoStateOptSellFee` equal the baseline spreads. -/
theorem twoStateOptFees_zero (P : TwoStateCompetitivePool) (sCompBuy sCompSell s : ℝ) :
    twoStateOptBuyFee P sCompBuy sCompSell s 0 = 1 / (P.aggKappa * (P.buyRate * P.stepDelta)) ∧
    twoStateOptSellFee P sCompBuy sCompSell s 0 =
      1 / (P.aggKappa * (P.sellRate * P.stepDelta)) := by simp [Real.expTiltOpt_apply]

/-- Controlled buy arrival intensity at node `1` of the two-state competitive pool. -/
def twoStateBuyIntensity (P : TwoStateCompetitivePool) (sCompBuy s m : ℝ) : ℝ :=
  P.lamBuy * Real.exp
    ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * ((1 + m) * P.buyRate)) *
      P.stepDelta)
theorem twoStateBuyIntensity_def : twoStateBuyIntensity = fun P sCompBuy s m ↦ P.lamBuy *
    Real.exp ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * ((1 + m) * P.buyRate)) *
      P.stepDelta) := by ext; rfl
@[simp, grind =] theorem twoStateBuyIntensity_apply (P : TwoStateCompetitivePool)
    (sCompBuy s m : ℝ) : twoStateBuyIntensity P sCompBuy s m = P.lamBuy * Real.exp
      ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * ((1 + m) * P.buyRate)) *
        P.stepDelta) := by rfl
/-- Controlled sell arrival intensity at node `0` of the two-state competitive pool. -/
def twoStateSellIntensity (P : TwoStateCompetitivePool) (sCompSell s p : ℝ) : ℝ :=
  P.lamSell * Real.exp
    ((P.aggKappa * ((1 - p) * P.sellRate) - P.kappaOracle * s - P.kappaComp * sCompSell) *
      P.stepDelta)
theorem twoStateSellIntensity_def : twoStateSellIntensity = fun P sCompSell s p ↦ P.lamSell *
    Real.exp ((P.aggKappa * ((1 - p) * P.sellRate) - P.kappaOracle * s - P.kappaComp * sCompSell) *
      P.stepDelta) := by ext; rfl
@[simp, grind =] theorem twoStateSellIntensity_apply (P : TwoStateCompetitivePool)
    (sCompSell s p : ℝ) : twoStateSellIntensity P sCompSell s p = P.lamSell * Real.exp
      ((P.aggKappa * ((1 - p) * P.sellRate) - P.kappaOracle * s - P.kappaComp * sCompSell) *
        P.stepDelta) := by rfl

/-- HJB residual for the two-state competitive pool at state `i : Fin 2`. -/
def twoStateHJBResidual (P : TwoStateCompetitivePool) (sCompBuy sCompSell s dv_dt : ℝ)
    (v : Fin 2 → ℝ) (i : Fin 2) : ℝ := dv_dt + if i = 0 then
    ⨆ p : ℝ, twoStateSellIntensity P sCompSell s p * (v 1 - v 0 + p * P.sellRate * P.stepDelta)
  else ⨆ m : ℝ, twoStateBuyIntensity P sCompBuy s m * (v 0 - v 1 + m * P.buyRate * P.stepDelta)
theorem twoStateHJBResidual_def : twoStateHJBResidual = fun P sCompBuy sCompSell s dv_dt v i ↦
    dv_dt + if i = 0 then
      ⨆ p : ℝ, twoStateSellIntensity P sCompSell s p * (v 1 - v 0 + p * P.sellRate * P.stepDelta)
    else ⨆ m : ℝ, twoStateBuyIntensity P sCompBuy s m *
      (v 0 - v 1 + m * P.buyRate * P.stepDelta) := by ext; rfl
@[simp, grind =] theorem twoStateHJBResidual_apply (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s dv_dt : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    twoStateHJBResidual P sCompBuy sCompSell s dv_dt v i = dv_dt + if i = 0 then
      ⨆ p : ℝ, twoStateSellIntensity P sCompSell s p * (v 1 - v 0 + p * P.sellRate * P.stepDelta)
    else ⨆ m : ℝ, twoStateBuyIntensity P sCompBuy s m *
      (v 0 - v 1 + m * P.buyRate * P.stepDelta) := by rfl

private lemma twoStateSellObj_eq_expTiltObj (P : TwoStateCompetitivePool) (sCompSell s dv p : ℝ) :
    twoStateSellIntensity P sCompSell s p * (dv + p * P.sellRate * P.stepDelta) =
      Real.expTiltObj (twoStateGenUp P sCompSell s 0 * Real.exp 1) P.aggKappa
        (P.sellRate * P.stepDelta) dv p := by
  rw [twoStateSellIntensity_apply, Real.expTiltObj_apply, twoStateGenUp_apply]
  rw [show (P.aggKappa * ((1 - p) * P.sellRate) - P.kappaOracle * s - P.kappaComp * sCompSell) *
      P.stepDelta = ((P.aggKappa * P.sellRate - P.kappaOracle * s - P.kappaComp * sCompSell) *
      P.stepDelta - 1) + (1 + -P.aggKappa * (P.sellRate * P.stepDelta) * p) by ring,
    Real.exp_add, Real.exp_add]; ring
private lemma twoStateBuyObj_eq_expTiltObj (P : TwoStateCompetitivePool) (sCompBuy s dv m : ℝ) :
    twoStateBuyIntensity P sCompBuy s m * (dv + m * P.buyRate * P.stepDelta) =
      Real.expTiltObj (twoStateGenDn P sCompBuy s 0 * Real.exp 1) P.aggKappa
        (P.buyRate * P.stepDelta) dv m := by
  rw [twoStateBuyIntensity_apply, Real.expTiltObj_apply, twoStateGenDn_apply]
  rw [show (P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * ((1 + m) * P.buyRate)) *
      P.stepDelta = ((P.kappaOracle * s + P.kappaComp * sCompBuy - P.aggKappa * P.buyRate) *
      P.stepDelta - 1) + (1 + -P.aggKappa * (P.buyRate * P.stepDelta) * m) by ring,
    Real.exp_add, Real.exp_add]; ring

/-- **Two-state Cole--Hopf HJB solution theorem**: `twoStateValue` satisfies the terminal
condition, solves the two-state HJB equation at both states for `t ≤ T`, and
`twoStateOptSellFee` / `twoStateOptBuyFee` attain the Hamiltonian suprema independently of
`cash`. -/
theorem twoStateValue_hjb_solution (P : TwoStateCompetitivePool) (sCompBuy sCompSell s T cash : ℝ) :
    let V : ℝ → Fin 2 → ℝ := fun t i ↦ twoStateValue P sCompBuy sCompSell s (T - t) i cash
    (∀ i : Fin 2, V T i = cash) ∧
    (∀ t ≤ T, ∀ i : Fin 2, ∃ dV_dt : ℝ, HasDerivAt (fun u ↦ V u i) dV_dt t ∧
      twoStateHJBResidual P sCompBuy sCompSell s dV_dt (V t) i = 0) ∧
    (∀ t ≤ T, let pStar := twoStateOptSellFee P sCompBuy sCompSell s (T - t)
      twoStateSellIntensity P sCompSell s pStar * (V t 1 - V t 0 + pStar * P.sellRate * P.stepDelta)
        = ⨆ p : ℝ, twoStateSellIntensity P sCompSell s p *
          (V t 1 - V t 0 + p * P.sellRate * P.stepDelta)) ∧
    (∀ t ≤ T, let mStar := twoStateOptBuyFee P sCompBuy sCompSell s (T - t)
      twoStateBuyIntensity P sCompBuy s mStar * (V t 0 - V t 1 + mStar * P.buyRate * P.stepDelta) =
        ⨆ m : ℝ, twoStateBuyIntensity P sCompBuy s m *
          (V t 0 - V t 1 + m * P.buyRate * P.stepDelta)) := by
  intro V
  have hch := fun t htT c i ↦ Matrix.coleHopf_tridiag_hjb (twoStateGenUp P sCompSell s)
    (twoStateGenDn P sCompBuy s)
    (fun r ↦ by rw [twoStateGenUp_apply]; exact (mul_pos P.lamSell_pos (Real.exp_pos _)).le)
    (fun r ↦ by rw [twoStateGenDn_apply]; exact (mul_pos P.lamBuy_pos (Real.exp_pos _)).le)
    P.aggKappa_pos (fun _ ↦ P.sellRate * P.stepDelta) (fun _ ↦ P.buyRate * P.stepDelta)
    (fun _ ↦ (mul_pos P.sellRate_pos P.stepDelta_pos).ne')
    (fun _ ↦ (mul_pos P.buyRate_pos P.stepDelta_pos).ne') T t htT c i
  have hV_eq (t c : ℝ) (i : Fin 2) : twoStateValue P sCompBuy sCompSell s (T - t) i c =
      Real.coleHopfLogValue P.aggKappa ((NormedSpace.exp ((T - t) • Matrix.tridiagGenerator
        (twoStateGenUp P sCompSell s) (twoStateGenDn P sCompBuy s)) *ᵥ (fun _ ↦ 1)) i) c := by
    rw [twoStateValue_apply, twoStateWeight_apply]
  refine ⟨fun i ↦ by simp [V], fun t htT i ↦ ⟨_, (funext fun u ↦ hV_eq u cash i) ▸
    (hch t htT cash i).2.1, ?_⟩, fun t htT ↦ ?_, fun t htT ↦ ?_⟩
  · rw [twoStateHJBResidual_apply]; fin_cases i
    · change _ + (if (0 : Fin 2) = 0 then _ else _) = 0
      rw [ite_eq_left rfl, iSup_congr fun p ↦ twoStateSellObj_eq_expTiltObj P sCompSell s _ p]
      dsimp only [V]; simp_rw [hV_eq t cash]; simp only [Fin.isValue, Nat.lt_one_iff, ↓reduceDIte,
        zero_add, Fin.mk_one, lt_self_iff_false, add_zero, Fin.zero_eta]; exact neg_add_cancel _
    · change _ + (if (1 : Fin 2) = 0 then _ else _) = 0
      rw [ite_eq_right one_ne_zero,
        iSup_congr fun m ↦ twoStateBuyObj_eq_expTiltObj P sCompBuy s _ m]
      dsimp only [V]; simp_rw [hV_eq t cash]; simp only [Fin.isValue, Nat.lt_one_iff, one_ne_zero,
        ↓reduceDIte, Nat.lt_add_one, Nat.sub_self, Fin.zero_eta, zero_add, Fin.mk_one]
      exact neg_add_cancel _
  · intro pStar; simp_rw [twoStateSellObj_eq_expTiltObj P sCompSell s (V t 1 - V t 0)]
    dsimp only [V, pStar]; simp_rw [twoStateOptSellFee_apply, hV_eq t 0, hV_eq t cash]
    have heq := (hch t htT 0 (0 : Fin 2)).2.2.2.2.1 Nat.zero_lt_one 0 cash
    have hsup := (hch t htT cash (0 : Fin 2)).2.2.1 Nat.zero_lt_one
    simp only [Fin.isValue, Fin.val_zero, zero_add, Fin.mk_one, Fin.zero_eta] at heq hsup; rwa [heq]
  · intro mStar; simp_rw [twoStateBuyObj_eq_expTiltObj P sCompBuy s (V t 0 - V t 1)]
    dsimp only [V, mStar]; simp_rw [twoStateOptBuyFee_apply, hV_eq t 0, hV_eq t cash]
    have heq := (hch t htT 0 (1 : Fin 2)).2.2.2.2.2 Nat.zero_lt_one 0 cash
    have hsup := (hch t htT cash (1 : Fin 2)).2.2.2.1 Nat.zero_lt_one
    simp only [Fin.isValue, Fin.val_one, Nat.sub_self, Fin.zero_eta] at heq hsup; rwa [heq]
private noncomputable def twoStateBaseUp (P : TwoStateCompetitivePool) (sCompSell : ℝ) : ℝ :=
  P.lamSell * Real.exp ((P.aggKappa * P.sellRate - P.kappaComp * sCompSell) * P.stepDelta - 1)
private noncomputable def twoStateBaseDn (P : TwoStateCompetitivePool) (sCompBuy : ℝ) : ℝ :=
  P.lamBuy * Real.exp ((P.kappaComp * sCompBuy - P.aggKappa * P.buyRate) * P.stepDelta - 1)
private lemma twoStateBaseUp_pos (P : TwoStateCompetitivePool) (sCompSell : ℝ) :
    0 < twoStateBaseUp P sCompSell := mul_pos P.lamSell_pos (Real.exp_pos _)
private lemma twoStateBaseDn_pos (P : TwoStateCompetitivePool) (sCompBuy : ℝ) :
    0 < twoStateBaseDn P sCompBuy := mul_pos P.lamBuy_pos (Real.exp_pos _)
private lemma twoStateGenUp_eq_expRate (P : TwoStateCompetitivePool) (sCompSell s : ℝ) :
    twoStateGenUp P sCompSell s = fun _ : Fin 1 ↦
      twoStateBaseUp P sCompSell * Real.exp (-(P.kappaOracle * P.stepDelta) * s) := by
  ext _; rw [twoStateGenUp_apply, twoStateBaseUp, mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma twoStateGenDn_eq_expRate (P : TwoStateCompetitivePool) (sCompBuy s : ℝ) :
    twoStateGenDn P sCompBuy s = fun _ : Fin 1 ↦
      twoStateBaseDn P sCompBuy * Real.exp ((P.kappaOracle * P.stepDelta) * s) := by
  ext _; rw [twoStateGenDn_apply, twoStateBaseDn, mul_assoc, ← Real.exp_add]; congr 2; ring
private lemma twoStateOptBuyFee_eq_log_ratio (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : twoStateOptBuyFee P sCompBuy sCompSell s τ =
      (1 + Real.log (twoStateWeight P sCompBuy sCompSell s τ 1 /
        twoStateWeight P sCompBuy sCompSell s τ 0)) / (P.aggKappa * (P.buyRate * P.stepDelta)) := by
  have hw0 := twoStateWeight_pos P sCompBuy sCompSell s hτ 0
  have hw1 := twoStateWeight_pos P sCompBuy sCompSell s hτ 1
  rw [twoStateOptBuyFee_apply, Real.expTiltOpt_apply, twoStateValue_apply, twoStateValue_apply,
    Real.coleHopfLogValue_sub_eq hw0 hw1 0, Real.log_div hw0.ne' hw1.ne',
    Real.log_div hw1.ne' hw0.ne']; have hk := P.aggKappa_pos.ne'; congr 1; field_simp; ring
private lemma twoStateOptSellFee_eq_log_ratio (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell s : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) : twoStateOptSellFee P sCompBuy sCompSell s τ =
      (1 - Real.log (twoStateWeight P sCompBuy sCompSell s τ 1 /
        twoStateWeight P sCompBuy sCompSell s τ 0)) /
        (P.aggKappa * (P.sellRate * P.stepDelta)) := by
  have hw0 := twoStateWeight_pos P sCompBuy sCompSell s hτ 0
  have hw1 := twoStateWeight_pos P sCompBuy sCompSell s hτ 1
  rw [twoStateOptSellFee_apply, Real.expTiltOpt_apply, twoStateValue_apply, twoStateValue_apply,
    Real.coleHopfLogValue_sub_eq hw1 hw0 0]; have hk := P.aggKappa_pos.ne'; congr 1; field_simp
private lemma twoStateWeight_log_ratio_strictMono (P : TwoStateCompetitivePool)
    (sCompBuy sCompSell : ℝ) {τ : ℝ} (hτ : 0 < τ) : StrictMono fun s : ℝ ↦
      Real.log (twoStateWeight P sCompBuy sCompSell s τ 1 /
        twoStateWeight P sCompBuy sCompSell s τ 0) := by
  have hmono : StrictMono fun s : ℝ ↦
      twoStateWeight P sCompBuy sCompSell s τ 1 / twoStateWeight P sCompBuy sCompSell s τ 0 := by
    convert @Matrix.strictMono_ratio_exp_sub_smul_tridiagGenerator_finTwo
      (twoStateBaseUp P sCompSell) (twoStateBaseDn P sCompBuy) (P.kappaOracle * P.stepDelta) τ
      (twoStateBaseUp_pos P sCompSell) (twoStateBaseDn_pos P sCompBuy)
      (mul_pos P.kappaOracle_pos P.stepDelta_pos) hτ using 2 with s
    simp_rw [twoStateWeight_apply, twoStateGenUp_eq_expRate, twoStateGenDn_eq_expRate]
  exact fun s₁ s₂ hs ↦ Real.log_lt_log (div_pos (twoStateWeight_pos P sCompBuy sCompSell s₁ hτ.le 1)
    (twoStateWeight_pos P sCompBuy sCompSell s₁ hτ.le 0)) (hmono hs)
/-- **Strict oracle-price monotonicity of the optimal buy fee**: in the two-state competitive
pool with `τ > 0`, `s ↦ twoStateOptBuyFee P sCompBuy sCompSell s τ` is strictly increasing. -/
theorem twoStateOptBuyFee_strictMono_oracle (P : TwoStateCompetitivePool) (sCompBuy sCompSell : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : StrictMono fun s ↦ twoStateOptBuyFee P sCompBuy sCompSell s τ :=
  fun s₁ s₂ hs ↦ by
    dsimp only; rw [twoStateOptBuyFee_eq_log_ratio P sCompBuy sCompSell s₁ hτ.le,
      twoStateOptBuyFee_eq_log_ratio P sCompBuy sCompSell s₂ hτ.le]
    exact div_lt_div_of_pos_right
      (add_lt_add_right (twoStateWeight_log_ratio_strictMono P sCompBuy sCompSell hτ hs) 1)
      (mul_pos P.aggKappa_pos (mul_pos P.buyRate_pos P.stepDelta_pos))
/-- **Strict oracle-price antitonicity of the optimal sell fee**: in the two-state competitive
pool with `τ > 0`, `s ↦ twoStateOptSellFee P sCompBuy sCompSell s τ` is strictly decreasing. -/
theorem twoStateOptSellFee_strictAnti_oracle (P : TwoStateCompetitivePool) (sCompBuy sCompSell : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : StrictAnti fun s ↦ twoStateOptSellFee P sCompBuy sCompSell s τ :=
  fun s₁ s₂ hs ↦ by
    dsimp only; rw [twoStateOptSellFee_eq_log_ratio P sCompBuy sCompSell s₁ hτ.le,
      twoStateOptSellFee_eq_log_ratio P sCompBuy sCompSell s₂ hτ.le]
    exact div_lt_div_of_pos_right
      (sub_lt_sub_left (twoStateWeight_log_ratio_strictMono P sCompBuy sCompSell hτ hs) 1)
      (mul_pos P.aggKappa_pos (mul_pos P.sellRate_pos P.stepDelta_pos))
private lemma second_deriv_log_gen_pos {k a b : ℝ} (hk : 0 < k) (ha : 0 < a) (hb : 0 < b)
    (r s : ℝ) (hr : r ≠ 0) {τ : ℝ} (hτ : 0 < τ) : 0 < deriv (deriv fun s' ↦ (1 / k) *
      Real.log ((NormedSpace.exp (τ • Matrix.tridiagGenerator (fun _ : Fin 1 ↦
        a * Real.exp (-r * s')) (fun _ : Fin 1 ↦ b * Real.exp (r * s'))) *ᵥ (fun _ ↦ 1)) 0)) s := by
  have hf1 := fun u ↦ (Matrix.hasDerivAt_log_exp_smul_tridiagGenerator_finTwo_zero
    ha hb r hτ.le u).differentiableAt
  have hd2 := Matrix.hasDerivAt_deriv_log_exp_smul_tridiagGenerator_finTwo_zero ha hb r hτ.le s
  have hω : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr (mul_pos ha hb)
  have hS := div_pos (Real.sinh_pos_iff.mpr (mul_pos hτ hω)) hω
  have hC := Real.cosh_pos (τ * Real.sqrt (a * b))
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  rw [show (deriv fun u ↦ (1 / k) * Real.log _) = fun u ↦ (1 / k) * deriv _ u from
    funext fun u ↦ deriv_const_mul (1 / k) (hf1 u), deriv_const_mul (1 / k) hd2.differentiableAt]
  exact mul_pos (one_div_pos.mpr hk) (hd2.deriv ▸ by positivity)

/-- **Strict convexity of the two-state value function in the oracle price `s`** (at node `0`):
for `τ > 0`, `0 < deriv (deriv fun s' ↦ twoStateValue P sCompBuy sCompSell s' τ 0 0) s`. -/
theorem twoStateValue_second_deriv_pos (P : TwoStateCompetitivePool) (sCompBuy sCompSell s : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < deriv (deriv fun s' ↦ twoStateValue P sCompBuy sCompSell s' τ 0 0) s := by
  have hv_eq : (fun s' ↦ twoStateValue P sCompBuy sCompSell s' τ 0 0) = fun s' ↦ (1 / P.aggKappa) *
      Real.log ((NormedSpace.exp (τ • Matrix.tridiagGenerator (fun _ : Fin 1 ↦
        twoStateBaseUp P sCompSell * Real.exp (-(P.kappaOracle * P.stepDelta) * s')) (fun _ : Fin 1
        ↦ twoStateBaseDn P sCompBuy * Real.exp ((P.kappaOracle * P.stepDelta) * s'))) *ᵥ
        (fun _ ↦ 1)) 0) := funext fun s' ↦ by
    rw [twoStateValue_apply, Real.coleHopfLogValue_apply, zero_add, twoStateWeight_apply,
      twoStateGenUp_eq_expRate, twoStateGenDn_eq_expRate]
  rw [hv_eq]; exact second_deriv_log_gen_pos P.aggKappa_pos (twoStateBaseUp_pos P sCompSell)
    (twoStateBaseDn_pos P sCompBuy) _ s (mul_pos P.kappaOracle_pos P.stepDelta_pos).ne' hτ
/-- **Strict convexity of the two-state value function in the oracle price `s`** (at node `1`):
for `τ > 0`, `0 < deriv (deriv fun s' ↦ twoStateValue P sCompBuy sCompSell s' τ 1 0) s`. -/
theorem twoStateValue_second_deriv_pos_one (P : TwoStateCompetitivePool) (sCompBuy sCompSell s : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    0 < deriv (deriv fun s' ↦ twoStateValue P sCompBuy sCompSell s' τ 1 0) s := by
  let a₀ := twoStateBaseUp P sCompSell; let b₀ := twoStateBaseDn P sCompBuy
  let r := P.kappaOracle * P.stepDelta
  have ha₀ := twoStateBaseUp_pos P sCompSell; have hb₀ := twoStateBaseDn_pos P sCompBuy
  have hr : 0 < r := mul_pos P.kappaOracle_pos P.stepDelta_pos
  have hv_eq : (fun s' ↦ twoStateValue P sCompBuy sCompSell s' τ 1 0) = fun s' ↦ (1 / P.aggKappa) *
      Real.log ((NormedSpace.exp (τ • Matrix.tridiagGenerator (fun _ : Fin 1 ↦ b₀ * Real.exp
        (-(-r) * s')) (fun _ : Fin 1 ↦ a₀ * Real.exp (-r * s'))) *ᵥ (fun _ ↦ 1)) 0) :=
    funext fun s' ↦ by
      rw [twoStateValue_apply, Real.coleHopfLogValue_apply, zero_add, twoStateWeight_apply,
        twoStateGenUp_eq_expRate, twoStateGenDn_eq_expRate]
      have ha_s : 0 < a₀ * Real.exp (-r * s') := mul_pos ha₀ (Real.exp_pos _)
      have hb_s : 0 < b₀ * Real.exp (r * s') := mul_pos hb₀ (Real.exp_pos _)
      rw [Matrix.exp_smul_tridiagGenerator_finTwo_apply_one ha_s hb_s τ,
        Matrix.exp_smul_tridiagGenerator_finTwo_apply_zero (by simpa using hb_s) ha_s τ,
        show (a₀ * Real.exp (-r * s')) * (b₀ * Real.exp (r * s')) = a₀ * b₀ by
          rw [mul_mul_mul_comm, ← Real.exp_add, show -r * s' + r * s' = 0 by ring,
            Real.exp_zero, mul_one],
        show (b₀ * Real.exp (-(-r) * s')) * (a₀ * Real.exp (-r * s')) = a₀ * b₀ by
          rw [mul_mul_mul_comm, ← Real.exp_add, show -(-r) * s' + -r * s' = 0 by ring,
            Real.exp_zero, mul_one, mul_comm b₀ a₀], neg_neg]
  rw [hv_eq]; exact second_deriv_log_gen_pos P.aggKappa_pos hb₀ ha₀ (-r) s (neg_ne_zero.mpr hr.ne')
    hτ

/-- **Adjacent-edge two-state oracle comparative statics on `DuopolyMarket`**: for any adjacent
reserve-grid edge `(r.castSucc, r.succ)` of `M.poolA` and competitor node `j` of `M.poolB`, the
induced two-state pool `TwoStateCompetitivePool.ofDexPool M.poolA r` matches `approxGenUpA` /
`approxGenDnA` and `controlledBuyIntensity` / `controlledSellIntensity` (with `ζ = 0`), solves its
HJB equation, has strictly increasing optimal buy fee and strictly decreasing optimal sell fee in
the oracle price `s`, and has strictly positive second `s`-derivatives at both states (`t < T`). -/
theorem dexPool_twoState_oracle_comparative_statics (M : DuopolyMarket) [IsDuopolyMarket M]
    (r : Fin (2 * M.poolA.reserveGrid.halfLen)) (j : M.poolB.NodeIdx) {t : ℝ}
    (ht : t < M.horizon) :
    let P₂ := TwoStateCompetitivePool.ofDexPool M.poolA r
    let sCompBuy := M.poolB.buyRateAt j
    let sCompSell := M.poolB.sellRateAt j
    let τ := M.horizon - t
    (∀ s : ℝ, twoStateGenUp P₂ sCompSell s 0 = approxGenUpA M s j r ∧
      twoStateGenDn P₂ sCompBuy s 0 = approxGenDnA M s j r) ∧
    (∀ s m p : ℝ,
      twoStateBuyIntensity P₂ sCompBuy s m =
        controlledBuyIntensity M.poolA M.poolB s 0 m r.succ j ∧
      twoStateSellIntensity P₂ sCompSell s p =
        controlledSellIntensity M.poolA M.poolB s 0 p r.castSucc j) ∧
    StrictMono (fun s ↦ twoStateOptBuyFee P₂ sCompBuy sCompSell s τ) ∧
    StrictAnti (fun s ↦ twoStateOptSellFee P₂ sCompBuy sCompSell s τ) ∧
    (∀ s : ℝ,
      0 < deriv (deriv fun s' ↦ twoStateValue P₂ sCompBuy sCompSell s' τ 0 0) s ∧
      0 < deriv (deriv fun s' ↦ twoStateValue P₂ sCompBuy sCompSell s' τ 1 0) s) := by
  intro P₂ sCompBuy sCompSell τ
  have hτ : 0 < τ := sub_pos.mpr ht
  have hsd : M.poolA.sellDeltaAt r.castSucc = M.poolA.reserveGrid.stepDelta r := by
    rw [DexPool.sellDeltaAt_apply, ProbabilityTheory.ReserveGrid.sellDeltaAt_castSucc]
  have hbd : M.poolA.buyDeltaAt r.succ = M.poolA.reserveGrid.stepDelta r := by
    rw [DexPool.buyDeltaAt_apply, ProbabilityTheory.ReserveGrid.buyDeltaAt_succ]
  refine ⟨fun s ↦ ⟨?_, ?_⟩, fun s m p ↦ ⟨?_, ?_⟩,
    twoStateOptBuyFee_strictMono_oracle P₂ sCompBuy sCompSell hτ,
    twoStateOptSellFee_strictAnti_oracle P₂ sCompBuy sCompSell hτ,
    fun s ↦ ⟨twoStateValue_second_deriv_pos P₂ sCompBuy sCompSell s hτ,
      twoStateValue_second_deriv_pos_one P₂ sCompBuy sCompSell s hτ⟩⟩
  · rw [twoStateGenUp_apply, approxGenUpA_apply, hsd]
    simp only [P₂, sCompSell, TwoStateCompetitivePool.ofDexPool_apply,
      TwoStateCompetitivePool.aggKappa_apply, DexPool.aggKappa_apply]
  · rw [twoStateGenDn_apply, approxGenDnA_apply, hbd]
    simp only [P₂, sCompBuy, TwoStateCompetitivePool.ofDexPool_apply,
      TwoStateCompetitivePool.aggKappa_apply, DexPool.aggKappa_apply]
  · rw [twoStateBuyIntensity_apply, controlledBuyIntensity_apply,
      ite_eq_left (show 0 < (r.succ).val by rw [Fin.val_succ]; exact Nat.succ_pos r.val), hbd,
      DexPool.feeBuyRateAt_apply]
    simp only [P₂, sCompBuy, TwoStateCompetitivePool.ofDexPool_apply,
      TwoStateCompetitivePool.aggKappa_apply]; congr 2; ring
  · rw [twoStateSellIntensity_apply, controlledSellIntensity_apply,
      ite_eq_left (Fin.val_castSucc r ▸ r.isLt), hsd, DexPool.feeSellRateAt_apply]
    simp only [P₂, sCompSell, TwoStateCompetitivePool.ofDexPool_apply,
      TwoStateCompetitivePool.aggKappa_apply]; congr 2; ring

/-! ### 4. Pathwise and Expected Execution Slippage Decomposition -/

/-- Pathwise execution slippage of pool `P` over `(t, T]`. -/
def pathwiseSlippage {Ω : Type*} (P : DexPool) (τBuy τSell : ℕ → Ω → ℝ)
    (yLeft : ℝ → Ω → P.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.jumpIntegralOn τBuy (fun u ω' ↦ (P.feeBuyRateAt (yLeft u ω') (feeBuy u ω') -
    P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) t T ω +
  ProbabilityTheory.jumpIntegralOn τSell (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
    P.feeSellRateAt (yLeft u ω') (feeSell u ω')) * P.sellDeltaAt (yLeft u ω')) t T ω
theorem pathwiseSlippage_def {Ω : Type*} : @pathwiseSlippage Ω = fun P τBuy τSell yLeft feeBuy
    feeSell t T ω ↦ ProbabilityTheory.jumpIntegralOn τBuy (fun u ω' ↦ (P.feeBuyRateAt (yLeft u ω')
      (feeBuy u ω') - P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) t T ω +
    ProbabilityTheory.jumpIntegralOn τSell (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
      P.feeSellRateAt (yLeft u ω') (feeSell u ω')) * P.sellDeltaAt (yLeft u ω')) t T ω := by
  ext; rfl
@[simp, grind =] theorem pathwiseSlippage_apply {Ω : Type*} (P : DexPool)
    (τBuy τSell : ℕ → Ω → ℝ) (yLeft : ℝ → Ω → P.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ) (t T : ℝ)
    (ω : Ω) : pathwiseSlippage P τBuy τSell yLeft feeBuy feeSell t T ω =
      ProbabilityTheory.jumpIntegralOn τBuy (fun u ω' ↦ (P.feeBuyRateAt (yLeft u ω')
        (feeBuy u ω') - P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) t T ω +
      ProbabilityTheory.jumpIntegralOn τSell (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
        P.feeSellRateAt (yLeft u ω') (feeSell u ω')) * P.sellDeltaAt (yLeft u ω')) t T ω := by rfl
/-- Fee-independent pathwise convexity charge of pool `P` over `(t, T]`. -/
def pathwiseConvexityCharge {Ω : Type*} (P : DexPool) (τBuy τSell : ℕ → Ω → ℝ)
    (yLeft : ℝ → Ω → P.NodeIdx) (t T : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.jumpIntegralOn τBuy (fun u ω' ↦ (P.buyRateAt (yLeft u ω') -
    P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) t T ω +
  ProbabilityTheory.jumpIntegralOn τSell (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
    P.sellRateAt (yLeft u ω')) * P.sellDeltaAt (yLeft u ω')) t T ω
theorem pathwiseConvexityCharge_def {Ω : Type*} : @pathwiseConvexityCharge Ω = fun P τBuy τSell
    yLeft t T ω ↦ ProbabilityTheory.jumpIntegralOn τBuy (fun u ω' ↦ (P.buyRateAt (yLeft u ω') -
      P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) t T ω +
    ProbabilityTheory.jumpIntegralOn τSell (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
      P.sellRateAt (yLeft u ω')) * P.sellDeltaAt (yLeft u ω')) t T ω := by ext; rfl
@[simp, grind =] theorem pathwiseConvexityCharge_apply {Ω : Type*} (P : DexPool)
    (τBuy τSell : ℕ → Ω → ℝ) (yLeft : ℝ → Ω → P.NodeIdx) (t T : ℝ) (ω : Ω) :
    pathwiseConvexityCharge P τBuy τSell yLeft t T ω =
      ProbabilityTheory.jumpIntegralOn τBuy (fun u ω' ↦ (P.buyRateAt (yLeft u ω') -
        P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) t T ω +
      ProbabilityTheory.jumpIntegralOn τSell (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
        P.sellRateAt (yLeft u ω')) * P.sellDeltaAt (yLeft u ω')) t T ω := by rfl

/-- Single-pool pathwise slippage decomposition:
`pathwiseSlippage = pathwiseConvexityCharge + cumFeeRevenue`. -/
theorem pathwiseSlippage_eq_convexity_add_fee {Ω : Type*} (P : DexPool) (τBuy τSell : ℕ → Ω → ℝ)
    (yLeft : ℝ → Ω → P.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    pathwiseSlippage P τBuy τSell yLeft feeBuy feeSell t T ω =
      pathwiseConvexityCharge P τBuy τSell yLeft t T ω +
      cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω := by
  rw [pathwiseSlippage_apply, pathwiseConvexityCharge_apply, cumFeeRevenue_apply]
  have hbuy : (fun u ω' ↦ (P.feeBuyRateAt (yLeft u ω') (feeBuy u ω') -
      P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω')) = fun u ω' ↦
      (P.buyRateAt (yLeft u ω') - P.marginalRateAt (yLeft u ω')) * P.buyDeltaAt (yLeft u ω') +
      feeBuy u ω' * P.buyRateAt (yLeft u ω') * P.buyDeltaAt (yLeft u ω') :=
    funext₂ fun u ω' ↦ P.feeBuyRateAt_def _ _ ▸ ProbabilityTheory.buySlippage_eq_convexity_add_fee
      (P.marginalRateAt (yLeft u ω')) (P.buyRateAt (yLeft u ω')) (feeBuy u ω')
      (P.buyDeltaAt (yLeft u ω'))
  have hsell : (fun u ω' ↦ (P.marginalRateAt (yLeft u ω') -
      P.feeSellRateAt (yLeft u ω') (feeSell u ω')) * P.sellDeltaAt (yLeft u ω')) = fun u ω' ↦
      (P.marginalRateAt (yLeft u ω') - P.sellRateAt (yLeft u ω')) * P.sellDeltaAt (yLeft u ω') +
      feeSell u ω' * P.sellRateAt (yLeft u ω') * P.sellDeltaAt (yLeft u ω') :=
    funext₂ fun u ω' ↦ P.feeSellRateAt_def _ _ ▸ ProbabilityTheory.sellSlippage_eq_convexity_add_fee
      (P.marginalRateAt (yLeft u ω')) (P.sellRateAt (yLeft u ω')) (feeSell u ω')
      (P.sellDeltaAt (yLeft u ω'))
  rw [hbuy, hsell, ProbabilityTheory.jumpIntegralOn_add, ProbabilityTheory.jumpIntegralOn_add]; ring

/-- Nonnegativity of `pathwiseConvexityCharge` for strictly convex differentiable CFMMs on
interior grid nodes. -/
theorem pathwiseConvexityCharge_nonneg {Ω : Type*} (P : DexPool) [IsCompetitivePool P]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) P.marketMaker.levelFun)
    (hdiff : DifferentiableOn ℝ P.marketMaker.levelFun (Set.Ioi 0))
    (τBuy τSell : ℕ → Ω → ℝ) (yLeft : ℝ → Ω → P.NodeIdx) (t T : ℝ) (ω : Ω)
    (hτBuy : ProbabilityTheory.IsOrderlyJumpSeq (fun k ↦ τBuy k ω))
    (hτSell : ProbabilityTheory.IsOrderlyJumpSeq (fun k ↦ τSell k ω))
    (hy_int : ∀ u ∈ Set.Ioc t T,
      0 < (yLeft u ω).val ∧ (yLeft u ω).val < 2 * P.reserveGrid.halfLen) :
    0 ≤ pathwiseConvexityCharge P τBuy τSell yLeft t T ω := by
  rw [pathwiseConvexityCharge_apply]; exact add_nonneg
    (ProbabilityTheory.jumpIntegralOn_nonneg hτBuy fun u hu ↦ mul_nonneg
      (sub_pos.mpr (P.sellRateAt_lt_marginalRateAt_lt_buyRateAt hconv hdiff (hy_int u hu).1
        (hy_int u hu).2).2).le (P.buyDeltaAt_pos (hy_int u hu).1).le)
    (ProbabilityTheory.jumpIntegralOn_nonneg hτSell fun u hu ↦ mul_nonneg
      (sub_pos.mpr (P.sellRateAt_lt_marginalRateAt_lt_buyRateAt hconv hdiff (hy_int u hu).1
        (hy_int u hu).2).1).le (P.sellDeltaAt_pos (hy_int u hu).2).le)

/-- **Duopoly pathwise slippage decomposition**: total pathwise execution slippage across both
pools `M.poolA` and `M.poolB` equals total convexity charge plus total cumulative fee revenue. -/
theorem duopoly_pathwise_slippage_eq_convexity_add_fee {Ω : Type*} (M : DuopolyMarket)
    (τBuyA τSellA τBuyB τSellB : ℕ → Ω → ℝ) (yLeftA : ℝ → Ω → M.poolA.NodeIdx)
    (yLeftB : ℝ → Ω → M.poolB.NodeIdx) (feeBuyA feeSellA feeBuyB feeSellB : ℝ → Ω → ℝ)
    (t T : ℝ) (ω : Ω) :
    pathwiseSlippage M.poolA τBuyA τSellA yLeftA feeBuyA feeSellA t T ω +
      pathwiseSlippage M.poolB τBuyB τSellB yLeftB feeBuyB feeSellB t T ω =
      (pathwiseConvexityCharge M.poolA τBuyA τSellA yLeftA t T ω +
        pathwiseConvexityCharge M.poolB τBuyB τSellB yLeftB t T ω) +
      (cumFeeRevenue M.poolA τBuyA τSellA yLeftA feeBuyA feeSellA t T ω +
        cumFeeRevenue M.poolB τBuyB τSellB yLeftB feeBuyB feeSellB t T ω) := by
  rw [pathwiseSlippage_eq_convexity_add_fee M.poolA, pathwiseSlippage_eq_convexity_add_fee M.poolB]
  ring

private lemma integrable_fee_mul_node {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {μ : Measure Ω} [IsProbabilityMeasure μ] (P : DexPool)
    {τ : ℕ → Ω → ℝ} {r : ℝ → Ω → ℝ} {yLeft : ℝ → Ω → P.NodeIdx} {fee : ℝ → Ω → ℝ} {t T : ℝ}
    (hτ_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τ)
    (hτ_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun k ↦ τ k ω))
    (hr : ProbabilityTheory.IsStochasticIntensity ℱ μ (ProbabilityTheory.seqCountingProcess τ) r)
    (hyLeft_adap : Adapted ℱ yLeft)
    (hyLeft_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ yLeft s ω) (Set.Iic u) u)
    (hfee_adap : Adapted ℱ fee) (hfee_bdd : ∃ C : ℝ, ∀ u ω, |fee u ω| ≤ C)
    (hfee_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ fee s ω) (Set.Iic u) u)
    (g : P.NodeIdx → ℝ) (ht : 0 ≤ t) (htT : t ≤ T) : Integrable
      (fun ω ↦ ProbabilityTheory.jumpIntegralOn τ (fun u ω' ↦ fee u ω' * g (yLeft u ω')) t T ω)
      μ :=
  let ⟨C, hC⟩ := bdd_fee_mul_node P yLeft hfee_bdd g
  (ProbabilityTheory.integrable_and_integral_jumpIntegralOn_eq_on_Ioc
    (H := fun u ω ↦ fee u ω * g (yLeft u ω)) hτ_adap hτ_ord hr
    (fun u _ ↦ adapted_fee_mul_node P hyLeft_adap hfee_adap g u) ⟨C, fun u _ ω ↦ hC u ω⟩
    (fun ω u hu ↦ continuousWithinAt_fee_mul_node P hyLeft_lc hfee_lc g ω u
      ⟨ht.trans_lt hu.1, hu.2⟩) ht htT).1

/-- Expected slippage decomposition for a single pool `P` under stochastic intensity
integrability hypotheses. -/
theorem integral_pathwiseSlippage_eq_convexity_add_fee {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {μ : Measure Ω} [IsProbabilityMeasure μ] (P : DexPool)
    {τBuy τSell : ℕ → Ω → ℝ} {rBuy rSell : ℝ → Ω → ℝ} {yLeft : ℝ → Ω → P.NodeIdx}
    {feeBuy feeSell : ℝ → Ω → ℝ} {t T : ℝ}
    (hτBuy_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τBuy)
    (hτSell_adap : ProbabilityTheory.IsAdaptedStoppingSeq ℱ τSell)
    (hτBuy_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun k ↦ τBuy k ω))
    (hτSell_ord : ∀ ω, ProbabilityTheory.IsOrderlyJumpSeq (fun k ↦ τSell k ω))
    (hrBuy : ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess τBuy) rBuy)
    (hrSell : ProbabilityTheory.IsStochasticIntensity ℱ μ
      (ProbabilityTheory.seqCountingProcess τSell) rSell)
    (hyLeft_adap : Adapted ℱ yLeft)
    (hyLeft_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ yLeft s ω) (Set.Iic u) u)
    (hfeeBuy_adap : Adapted ℱ feeBuy) (hfeeSell_adap : Adapted ℱ feeSell)
    (hfeeBuy_bdd : ∃ C : ℝ, ∀ u ω, |feeBuy u ω| ≤ C)
    (hfeeSell_bdd : ∃ C : ℝ, ∀ u ω, |feeSell u ω| ≤ C)
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ feeBuy s ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ feeSell s ω) (Set.Iic u) u)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ ω, pathwiseSlippage P τBuy τSell yLeft feeBuy feeSell t T ω ∂μ =
      (∫ ω, pathwiseConvexityCharge P τBuy τSell yLeft t T ω ∂μ) +
      (∫ ω, cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω ∂μ) := by
  have hconst_bdd : ∃ C : ℝ, ∀ _ : ℝ, ∀ _ : Ω, |(1 : ℝ)| ≤ C := ⟨1, fun _ _ ↦ by norm_num⟩
  have hint_conv : Integrable (fun ω ↦ pathwiseConvexityCharge P τBuy τSell yLeft t T ω) μ :=
    ((integrable_fee_mul_node P hτBuy_adap hτBuy_ord hrBuy hyLeft_adap hyLeft_lc
      (fun _ ↦ measurable_const) hconst_bdd (fun _ _ _ ↦ continuousWithinAt_const)
      (fun i ↦ (P.buyRateAt i - P.marginalRateAt i) * P.buyDeltaAt i) ht htT).add
     (integrable_fee_mul_node P hτSell_adap hτSell_ord hrSell hyLeft_adap hyLeft_lc
      (fun _ ↦ measurable_const) hconst_bdd (fun _ _ _ ↦ continuousWithinAt_const)
      (fun i ↦ (P.marginalRateAt i - P.sellRateAt i) * P.sellDeltaAt i) ht htT)).congr
      (Eventually.of_forall fun ω ↦ by simp only [pathwiseConvexityCharge_apply, Pi.add_apply,
        one_mul])
  have hint_fee : Integrable (fun ω ↦ cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω) μ :=
    ((integrable_fee_mul_node P hτBuy_adap hτBuy_ord hrBuy hyLeft_adap hyLeft_lc
      hfeeBuy_adap hfeeBuy_bdd hfeeBuy_lc (fun i ↦ P.buyRateAt i * P.buyDeltaAt i) ht htT).add
     (integrable_fee_mul_node P hτSell_adap hτSell_ord hrSell hyLeft_adap hyLeft_lc
      hfeeSell_adap hfeeSell_bdd hfeeSell_lc (fun i ↦ P.sellRateAt i * P.sellDeltaAt i) ht htT)
      ).congr (Eventually.of_forall fun ω ↦ by simp only [cumFeeRevenue_apply, Pi.add_apply,
        mul_assoc])
  rw [funext fun ω ↦ pathwiseSlippage_eq_convexity_add_fee P τBuy τSell yLeft feeBuy feeSell t T ω,
    integral_add hint_conv hint_fee]

/-! ### 5. Benchmark Calibrations, Constant-Fee Rule, and Order-Statistics Dispersion -/

/-- Benchmark symmetric CPMM pool (`p = 5000, z₀ = 100, δ = 0.1, N = 20, λ = 50, k = 2`). -/
def section3BenchmarkPool : DexPool := cpmmPool 5000 100 (1 / 10) 20 50 50 2 2
theorem section3BenchmarkPool_def :
    section3BenchmarkPool = cpmmPool 5000 100 (1 / 10) 20 50 50 2 2 := by rfl
@[simp, grind =] theorem section3BenchmarkPool_apply :
    section3BenchmarkPool = cpmmPool 5000 100 (1 / 10) 20 50 50 2 2 := by rfl
/-- `section3BenchmarkPool` satisfies `IsCompetitivePool`. -/
theorem isCompetitivePool_section3BenchmarkPool : IsCompetitivePool section3BenchmarkPool := by
  rw [section3BenchmarkPool_apply]; exact isCompetitivePool_cpmmPool (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
/-- Benchmark symmetric CPMM duopoly market (`T = 1, S₀ = 100, σ = 0`). -/
def section3BenchmarkDuopoly : DuopolyMarket :=
  cpmmDuopolyMarket 1 section3BenchmarkPool section3BenchmarkPool 100 0
theorem section3BenchmarkDuopoly_def : section3BenchmarkDuopoly =
    cpmmDuopolyMarket 1 section3BenchmarkPool section3BenchmarkPool 100 0 := by rfl
@[simp, grind =] theorem section3BenchmarkDuopoly_apply : section3BenchmarkDuopoly =
    cpmmDuopolyMarket 1 section3BenchmarkPool section3BenchmarkPool 100 0 := by rfl
/-- Joint non-vacuity witness: `section3BenchmarkDuopoly` satisfies `IsDuopolyMarket`. -/
theorem isDuopolyMarket_section3Benchmark : IsDuopolyMarket section3BenchmarkDuopoly := by
  have := isCompetitivePool_section3BenchmarkPool
  rw [section3BenchmarkDuopoly_apply]; exact isDuopolyMarket_cpmmDuopolyMarket (by norm_num) 100 0

/-- Alternative canonical pool (`p = 5000, z₀ = 100, δ = 0.2, N = 20, λ = 25, k = 1`). -/
def altCanonicalPool : DexPool := cpmmPool 5000 100 (1 / 5) 20 25 25 1 1
theorem altCanonicalPool_def :
    altCanonicalPool = cpmmPool 5000 100 (1 / 5) 20 25 25 1 1 := by rfl
@[simp, grind =] theorem altCanonicalPool_apply :
    altCanonicalPool = cpmmPool 5000 100 (1 / 5) 20 25 25 1 1 := by rfl
/-- `altCanonicalPool` satisfies `IsCompetitivePool`. -/
theorem isCompetitivePool_altCanonicalPool : IsCompetitivePool altCanonicalPool := by
  rw [altCanonicalPool_apply]; exact isCompetitivePool_cpmmPool (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-- Alternative canonical duopoly calibration (`T = 1, S₀ = 100, σ = 0`). -/
def altCanonicalDuopoly : DuopolyMarket :=
  cpmmDuopolyMarket 1 altCanonicalPool altCanonicalPool 100 0
theorem altCanonicalDuopoly_def :
    altCanonicalDuopoly = cpmmDuopolyMarket 1 altCanonicalPool altCanonicalPool 100 0 := by rfl
@[simp, grind =] theorem altCanonicalDuopoly_apply :
    altCanonicalDuopoly = cpmmDuopolyMarket 1 altCanonicalPool altCanonicalPool 100 0 := by rfl
/-- `altCanonicalDuopoly` satisfies `IsDuopolyMarket`. -/
theorem isDuopolyMarket_altCanonical : IsDuopolyMarket altCanonicalDuopoly := by
  have := isCompetitivePool_altCanonicalPool
  rw [altCanonicalDuopoly_apply]; exact isDuopolyMarket_cpmmDuopolyMarket (by norm_num) 100 0

/-- Constant-fee benchmark `c^a = (p*(t, y^{a,0}, y^{b,0}) + m*(t, y^{a,0}, y^{b,0})) / 2`
averaging optimal feedback sell and buy fees of `M.poolA` at `(centerIdx, centerIdx)`. -/
def constantFeeBenchmark (M : DuopolyMarket) (s t : ℝ) : ℝ :=
  (duopolyOptSellFeeA M s t M.poolA.centerIdx M.poolB.centerIdx +
    duopolyOptBuyFeeA M s t M.poolA.centerIdx M.poolB.centerIdx) / 2
theorem constantFeeBenchmark_def : constantFeeBenchmark = fun M s t ↦
    (duopolyOptSellFeeA M s t M.poolA.centerIdx M.poolB.centerIdx +
      duopolyOptBuyFeeA M s t M.poolA.centerIdx M.poolB.centerIdx) / 2 := by ext; rfl
@[simp, grind =] theorem constantFeeBenchmark_apply (M : DuopolyMarket) (s t : ℝ) :
    constantFeeBenchmark M s t = (duopolyOptSellFeeA M s t M.poolA.centerIdx M.poolB.centerIdx +
      duopolyOptBuyFeeA M s t M.poolA.centerIdx M.poolB.centerIdx) / 2 := by rfl
/-- Equivalence of `constantFeeBenchmark` with the average of `optSellFee` and `optBuyFee` at the
Cole--Hopf value differences when `t ≤ M.horizon`. -/
theorem constantFeeBenchmark_eq_optFees_avg (M : DuopolyMarket) [IsDuopolyMarket M] (s : ℝ)
    {t : ℝ} (ht : t ≤ M.horizon) (cashA : ℝ) :
    let i₀ := M.poolA.centerIdx
    let j₀ := M.poolB.centerIdx
    constantFeeBenchmark M s t =
      (optSellFee M.poolA i₀ (duopolyApproxValueA M s t (M.poolA.sellNextIdx i₀) j₀ cashA -
          duopolyApproxValueA M s t i₀ j₀ cashA) +
       optBuyFee M.poolA i₀ (duopolyApproxValueA M s t (M.poolA.buyNextIdx i₀) j₀ cashA -
          duopolyApproxValueA M s t i₀ j₀ cashA)) / 2 := by
  intro i₀ j₀
  rw [constantFeeBenchmark_apply, duopolyOptSellFeeA_eq_optSellFee M s ht i₀ j₀ cashA,
    duopolyOptBuyFeeA_eq_optBuyFee M s ht i₀ j₀ cashA]

/-- **Order-statistics dispersion monotonicity in location-scale families**: for zero-mean
integrable standardized quotes `U₁, U₂` with positive expected dispersion `0 < 𝔼[|U₁ - U₂|]`,
`σ ↦ 𝔼[min(μ + σ U₁, μ + σ U₂)]` is strictly decreasing on `[0, ∞)` and
`σ ↦ 𝔼[max(μ + σ U₁, μ + σ U₂)]` is strictly increasing on `[0, ∞)`. -/
theorem duopoly_orderStats_locationScale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U₁ U₂ : Ω → ℝ} (hU₁ : Integrable U₁ P) (hU₂ : Integrable U₂ P)
    (hmean₁ : ∫ ω, U₁ ω ∂P = 0) (hmean₂ : ∫ ω, U₂ ω ∂P = 0) (hdisp : 0 < ∫ ω, |U₁ ω - U₂ ω| ∂P)
    (μ : ℝ) : StrictAntiOn (fun σ : ℝ ↦ ∫ ω, min (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) ∧
    StrictMonoOn (fun σ : ℝ ↦ ∫ ω, max (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) :=
  ⟨ProbabilityTheory.strictAntiOn_integral_min_locationScale P hU₁ hU₂ hmean₁ hmean₂ hdisp μ,
   ProbabilityTheory.strictMonoOn_integral_max_locationScale P hU₁ hU₂ hmean₁ hmean₂ hdisp μ⟩

/-- **Independent square-integrable order-statistics dispersion monotonicity**: if `U₁, U₂` are
independent square-integrable random variables with mean `0` and `0 < Var[U₁; P]`, then
`σ ↦ 𝔼[min(μ + σ U₁, μ + σ U₂)]` is strictly decreasing on `[0, ∞)` and
`σ ↦ 𝔼[max(μ + σ U₁, μ + σ U₂)]` is strictly increasing on `[0, ∞)`. -/
theorem duopoly_orderStats_iid_locationScale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {U₁ U₂ : Ω → ℝ} (hindep : IndepFun U₁ U₂ P) (hU₁ : MemLp U₁ 2 P)
    (hU₂ : MemLp U₂ 2 P) (hmean₁ : ∫ ω, U₁ ω ∂P = 0) (hmean₂ : ∫ ω, U₂ ω ∂P = 0)
    (hvar₁ : 0 < Var[U₁; P]) (μ : ℝ) :
    StrictAntiOn (fun σ : ℝ ↦ ∫ ω, min (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) ∧
    StrictMonoOn (fun σ : ℝ ↦ ∫ ω, max (μ + σ * U₁ ω) (μ + σ * U₂ ω) ∂P) (Set.Ici 0) := by
  have hint₁ := hU₁.integrable one_le_two; have hint₂ := hU₂.integrable one_le_two
  refine duopoly_orderStats_locationScale P hint₁ hint₂ hmean₁ hmean₂ ?_ μ
  by_contra hle; push Not at hle
  have hzero := le_antisymm hle (integral_nonneg fun ω ↦ abs_nonneg _)
  have hae_eq : U₁ =ᵐ[P] U₂ :=
    ((integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ abs_nonneg _)
      (hint₁.sub hint₂).abs).mp hzero).mono fun ω hω ↦ sub_eq_zero.mp (abs_eq_zero.mp hω)
  have hmul_eq : ∫ ω, (U₁ * U₂) ω ∂P = ∫ ω, (U₁ ω - 0) ^ 2 ∂P := integral_congr_ae
    (hae_eq.mono fun ω hω ↦ by dsimp only [Pi.mul_apply]; rw [← hω, sub_zero, sq])
  have hvar_eq : Var[U₁; P] = ∫ ω, (U₁ ω - 0) ^ 2 ∂P :=
    hmean₁ ▸ variance_eq_integral hU₁.aestronglyMeasurable.aemeasurable
  exact hvar₁.ne' (by rw [hvar_eq, ← hmul_eq,
    hindep.integral_mul_eq_mul_integral hU₁.aestronglyMeasurable hU₂.aestronglyMeasurable,
    hmean₁, zero_mul])

end Papers.arxiv_2603_09669
end
