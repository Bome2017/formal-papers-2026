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

public import PaperLib.Probability.Finance.MarketMaker
public import Papers.arxiv_2603_09669.Defs
public import Papers.arxiv_2603_09669.DuopolyHJB
public import Papers.arxiv_2603_09669.MultiplayerHJB
public import Papers.arxiv_2603_09669.ComparativeStatics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Independence.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Source Discrepancy Witnesses

Compiling Lean 4 counterexamples on genuine market carriers (`DexPool`, `DuopolyMarket`,
`MultiplayerMarket`, and `ProbabilityTheory.twoPointPMF` / `ProbabilityTheory.prodBoolPMF`)
documenting the four compiled-source discrepancies in `arXiv:2603.09669v1` alongside their
repaired statements, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.09669».erratum1_negative_sellDelta_counterexample`: on
  `section3BenchmarkPool`, evaluating $\Delta_+^i(y^{i,j}) := y^{i,j} - y^{i,j+1}$ produces
  negative step sizes and negative sell exchange rates, whereas `DexPool.sellDeltaAt` satisfies
  positivity, rate adjacency, and strict bid--mid--ask ordering.
- `Papers.«arxiv-2603.09669».erratum1b_nonconvex_cfmm_spread_reversal`: without strict convexity
  of the CFMM level curve $\varphi$, a smooth competitive `DexPool` with strictly increasing trading
  function can reverse the bid--mid--ask ordering to
  `P.buyRateAt i < P.marginalRateAt i < P.sellRateAt i`.
- `Papers.«arxiv-2603.09669».erratum2_theorem2_1_missing_delta_and_terminal_counterexample`: on
  `section3BenchmarkDuopoly`, omitting $\Delta_\pm^a$ on the first exponent term of the
  approximated HJB leaves a nonzero PDE residual for `duopolyApproxValueA`, and at `t = M.horizon`
  with `cashA = cashB = 1` the terminal values equal `1 ≠ 0`.
- `Papers.«arxiv-2603.09669».erratum3_unconstrained_iid_orderStats_counterexample`: two zero-mean
  square-integrable i.i.d. laws on `Bool × Bool` with strictly increasing variance simultaneously
  reverse both expected minimum and expected maximum orderings outside a common location-scale
  family.
- `Papers.«arxiv-2603.09669».erratum4_multiplayer_index_and_delta_counterexample`: on both
  heterogeneous and symmetric three-player `MultiplayerMarket 3` calibrations, restricting
  generator entries to `0 ≤ i ≤ j` changes `multiplayerApproxWeight` and breaks the HJB PDE, and
  omitting $\Delta_\pm^h$ on the first HJB exponent term leaves a nonzero residual.

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`), lines 185--258,
  439--476, 756--758, and 1043--1112.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology Matrix

namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok IsMultiplayerMarket.pools_ok

/-! ### 1. Erratum #1: Sell Step-Size Sign Convention (`main_New.tex:227--258`) -/

/-- On `section3BenchmarkPool` (and at every active sell node `j.val < 2 * halfLen`), defining the
sell step as `y^{i,j} - y^{i,j+1}` yields a strictly negative step size and a strictly negative
sell exchange rate `-P.sellRateAt j < 0`, violating `0 < Z_+ < Z < Z_-` and `Z_-^{j+1} = Z_+^j`,
whereas `DexPool.sellDeltaAt` (`y^{i,j+1} - y^{i,j}`) satisfies all three properties. -/
theorem erratum1_negative_sellDelta_counterexample :
    let P := section3BenchmarkPool
    IsCompetitivePool P ∧
    (∀ (j : P.NodeIdx) (hj : j.val < 2 * P.reserveGrid.halfLen),
      let jNext : P.NodeIdx := ⟨j.val + 1, by omega⟩
      let badSellDelta : ℝ := P.reserveY j - P.reserveY jNext
      let badSellRate : ℝ := (P.reserveX j - P.reserveX jNext) / badSellDelta
      badSellDelta < 0 ∧ badSellRate = -P.sellRateAt j ∧ badSellRate < 0 ∧
      ¬ (0 < badSellRate ∧ badSellRate < P.marginalRateAt j ∧ P.marginalRateAt j < P.buyRateAt j)) ∧
    (let j₀ := P.centerIdx
     let j₀Next : P.NodeIdx := ⟨j₀.val + 1, by
       have : IsCompetitivePool P := isCompetitivePool_section3BenchmarkPool
       have := P.centerIdx_val_lt; omega⟩
     let badSellDelta₀ : ℝ := P.reserveY j₀ - P.reserveY j₀Next
     let badSellRate₀ : ℝ := (P.reserveX j₀ - P.reserveX j₀Next) / badSellDelta₀
     badSellDelta₀ < 0 ∧ badSellRate₀ < 0 ∧ badSellRate₀ ≠ P.buyRateAt j₀Next ∧
     0 < P.sellDeltaAt j₀ ∧ 0 < P.sellRateAt j₀ ∧
     P.buyRateAt j₀Next = P.sellRateAt j₀ ∧
     P.sellRateAt j₀ < P.marginalRateAt j₀ ∧ P.marginalRateAt j₀ < P.buyRateAt j₀) := by
  intro P
  have hP : IsCompetitivePool P := isCompetitivePool_section3BenchmarkPool
  have hbad : ∀ (j : P.NodeIdx) (hj : j.val < 2 * P.reserveGrid.halfLen),
      let jNext : P.NodeIdx := ⟨j.val + 1, by omega⟩
      let badSellDelta : ℝ := P.reserveY j - P.reserveY jNext
      let badSellRate : ℝ := (P.reserveX j - P.reserveX jNext) / badSellDelta
      badSellDelta < 0 ∧ badSellRate = -P.sellRateAt j ∧ badSellRate < 0 ∧
      ¬ (0 < badSellRate ∧ badSellRate < P.marginalRateAt j ∧
        P.marginalRateAt j < P.buyRateAt j) := by
    intro j hj jNext badSellDelta badSellRate
    have hy_lt : P.reserveY j < P.reserveY jNext := by
      rw [DexPool.reserveY_apply, DexPool.reserveY_apply]
      exact ProbabilityTheory.IsReserveGrid.strictMono_grid (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hdelta_neg : badSellDelta < 0 := sub_neg.mpr hy_lt
    have hrate_eq : badSellRate = -P.sellRateAt j := by
      dsimp only [badSellRate, badSellDelta]
      rw [DexPool.sellRateAt_apply, ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt_apply,
        dite_eq_left_of_eq_true (eq_true hj),
        ProbabilityTheory.ConstantFunctionMarketMaker.sellRate_apply,
        ProbabilityTheory.ReserveGrid.stepDelta_apply, DexPool.reserveX_apply,
        DexPool.reserveX_apply, DexPool.reserveY_apply, DexPool.reserveY_apply]
      have hcs : (⟨j.val, hj⟩ : Fin (2 * P.reserveGrid.halfLen)).castSucc = j :=
        Fin.ext (Fin.val_castSucc _)
      have hsc : (⟨j.val, hj⟩ : Fin (2 * P.reserveGrid.halfLen)).succ = jNext := rfl
      rw [hcs, hsc, ← neg_sub (P.reserveGrid.grid jNext), div_neg]
    have hrate_neg : badSellRate < 0 := hrate_eq ▸ neg_lt_zero.mpr (P.sellRateAt_pos hj)
    exact ⟨hdelta_neg, hrate_eq, hrate_neg, fun h ↦ (lt_asymm hrate_neg h.1).elim⟩
  refine ⟨hP, hbad, ?_⟩
  intro j₀ j₀Next badSellDelta₀ badSellRate₀
  have hj₀_pos : 0 < j₀.val := P.centerIdx_val_pos
  have hj₀_lt : j₀.val < 2 * P.reserveGrid.halfLen := P.centerIdx_val_lt
  obtain ⟨hd_neg, _, hr_neg, _⟩ := hbad j₀ hj₀_lt
  have hadj : P.buyRateAt j₀Next = P.sellRateAt j₀ := by
    have h1 := P.buyRateAt_succ_eq_sellRateAt ⟨j₀.val, hj₀_lt⟩
    have hcs : (⟨j₀.val, hj₀_lt⟩ : Fin (2 * P.reserveGrid.halfLen)).castSucc = j₀ :=
      Fin.ext (Fin.val_castSucc _)
    rwa [show (⟨j₀.val, hj₀_lt⟩ : Fin (2 * P.reserveGrid.halfLen)).succ = j₀Next from rfl, hcs]
      at h1
  have hne : badSellRate₀ ≠ P.buyRateAt j₀Next := by
    have hpos : 0 < P.buyRateAt j₀Next := hadj.symm ▸ P.sellRateAt_pos hj₀_lt
    linarith
  have hconv : StrictConvexOn ℝ (Set.Ioi 0) P.marketMaker.levelFun := by
    dsimp only [P]; rw [section3BenchmarkPool_apply, cpmmPool_apply]
    exact ProbabilityTheory.strictConvexOn_cpmmMarketMaker (by norm_num)
  have hdiff : DifferentiableOn ℝ P.marketMaker.levelFun (Set.Ioi 0) := by
    dsimp only [P]; rw [section3BenchmarkPool_apply, cpmmPool_apply]
    exact ProbabilityTheory.differentiableOn_cpmmMarketMaker 5000
  obtain ⟨hsell_lt, hmarg_lt⟩ :=
    P.sellRateAt_lt_marginalRateAt_lt_buyRateAt hconv hdiff hj₀_pos hj₀_lt
  exact ⟨hd_neg, hr_neg, hne, P.sellDeltaAt_pos hj₀_lt, P.sellRateAt_pos hj₀_lt,
    hadj, hsell_lt, hmarg_lt⟩

private def nonconvexCFMM : ProbabilityTheory.ConstantFunctionMarketMaker :=
  ⟨fun x y ↦ x * (1 + y ^ 2), 1, fun y ↦ 1 / (1 + y ^ 2)⟩

private lemma isCFMM_nonconvexCFMM : ProbabilityTheory.IsCFMM nonconvexCFMM where
  depth_pos := by dsimp [nonconvexCFMM]; norm_num
  levelFun_pos := fun {y} _ ↦ by dsimp [nonconvexCFMM]; positivity
  tradingFun_levelFun := fun {y} _ ↦ by
    dsimp [nonconvexCFMM]
    exact div_mul_cancel₀ 1 (by positivity)
  tradingFun_strictMono_left := fun {y} _ x₁ _ x₂ _ hx ↦ by
    dsimp [nonconvexCFMM]
    exact mul_lt_mul_of_pos_right hx (by positivity)
  tradingFun_strictMono_right := fun {x} hx y₁ hy₁ y₂ _ hy ↦ by
    dsimp [nonconvexCFMM]
    have hy₁_pos : 0 < y₁ := hy₁
    exact mul_lt_mul_of_pos_left (by nlinarith) hx

private def nonconvexGrid : ProbabilityTheory.ReserveGrid :=
  ⟨1, ![1 / 10, 2 / 10, 3 / 10]⟩

private lemma isReserveGrid_nonconvexGrid : ProbabilityTheory.IsReserveGrid nonconvexGrid where
  zero_lt_base := by dsimp [nonconvexGrid]; norm_num
  strictMono_grid := by
    intro i j hij
    dsimp [nonconvexGrid] at i j ⊢
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num

private def nonconvexPool : DexPool :=
  ⟨nonconvexCFMM, nonconvexGrid, 50, 50, 2, 2⟩

private lemma isCompetitivePool_nonconvexPool : IsCompetitivePool nonconvexPool where
  cfmm := isCFMM_nonconvexCFMM
  grid := isReserveGrid_nonconvexGrid
  halfLen_pos := by dsimp [nonconvexPool, nonconvexGrid]; norm_num
  lamBuy_pos := by dsimp [nonconvexPool]; norm_num
  lamSell_pos := by dsimp [nonconvexPool]; norm_num
  kappaOracle_pos := by dsimp [nonconvexPool]; norm_num
  kappaComp_pos := by dsimp [nonconvexPool]; norm_num

private lemma hasDerivAt_nonconvexLevel (y : ℝ) :
    HasDerivAt nonconvexPool.marketMaker.levelFun (-(2 * y) / (1 + y ^ 2) ^ 2) y := by
  have hfun : nonconvexPool.marketMaker.levelFun = fun t : ℝ ↦ (1 + t ^ 2)⁻¹ := by
    ext t; dsimp [nonconvexPool, nonconvexCFMM]; rw [one_div]
  rw [hfun]
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * y) y := by
    convert (hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_pow 2 y) using 1
    ring
  exact hpoly.inv (by positivity)

private lemma differentiableOn_nonconvexLevel :
    DifferentiableOn ℝ nonconvexPool.marketMaker.levelFun (Set.Ioi 0) :=
  fun y _ ↦ (hasDerivAt_nonconvexLevel y).differentiableAt.differentiableWithinAt

/-- Without strict convexity of the CFMM level curve `φ`, a smooth competitive `DexPool` with
strictly increasing trading function `(x, y) ↦ x * (1 + y ^ 2)` reverses the strict bid--mid--ask
spread ordering `P.sellRateAt i < P.marginalRateAt i < P.buyRateAt i` of
`DexPool.sellRateAt_lt_marginalRateAt_lt_buyRateAt` at the interior center node `P.centerIdx`. -/
theorem erratum1b_nonconvex_cfmm_spread_reversal :
    ∃ P : DexPool,
      IsCompetitivePool P ∧
      DifferentiableOn ℝ P.marketMaker.levelFun (Set.Ioi 0) ∧
      let i := P.centerIdx
      0 < i.val ∧ i.val < 2 * P.reserveGrid.halfLen ∧
      P.buyRateAt i < P.marginalRateAt i ∧ P.marginalRateAt i < P.sellRateAt i ∧
      ¬ StrictConvexOn ℝ (Set.Ioi 0) P.marketMaker.levelFun := by
  refine ⟨nonconvexPool, isCompetitivePool_nonconvexPool, differentiableOn_nonconvexLevel, ?_⟩
  dsimp only
  let i := nonconvexPool.centerIdx
  have hi0 : 0 < i.val := by dsimp [i, nonconvexPool, nonconvexGrid]; decide
  have hi1 : i.val < 2 * nonconvexPool.reserveGrid.halfLen := by
    dsimp [i, nonconvexPool, nonconvexGrid]; decide
  have hbuy : nonconvexPool.buyRateAt i = 375 / 1313 := by
    rw [DexPool.buyRateAt_apply, ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt_apply,
      dite_eq_left_of_eq_true (eq_true hi0),
      ProbabilityTheory.ConstantFunctionMarketMaker.buyRate_apply,
      ProbabilityTheory.ReserveGrid.stepDelta_apply]
    dsimp [i, nonconvexPool, nonconvexCFMM, nonconvexGrid]
    norm_num
  have hmarg : nonconvexPool.marginalRateAt i = 125 / 338 := by
    rw [DexPool.marginalRateAt_apply,
      ProbabilityTheory.ConstantFunctionMarketMaker.marginalRate_apply, DexPool.reserveY_apply]
    have hy : nonconvexPool.reserveGrid.grid i = 2 / 10 := by
      dsimp [i, nonconvexPool, nonconvexGrid]
    rw [hy, (hasDerivAt_nonconvexLevel (2 / 10)).deriv]
    norm_num
  have hsell : nonconvexPool.sellRateAt i = 625 / 1417 := by
    rw [DexPool.sellRateAt_apply, ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt_apply,
      dite_eq_left_of_eq_true (eq_true hi1),
      ProbabilityTheory.ConstantFunctionMarketMaker.sellRate_apply,
      ProbabilityTheory.ReserveGrid.stepDelta_apply]
    dsimp [i, nonconvexPool, nonconvexCFMM, nonconvexGrid]
    norm_num
  refine ⟨hi0, hi1, ?_, ?_, ?_⟩
  · rw [hbuy, hmarg]; norm_num
  · rw [hmarg, hsell]; norm_num
  · intro hconv
    have hord := @DexPool.sellRateAt_lt_marginalRateAt_lt_buyRateAt nonconvexPool
      isCompetitivePool_nonconvexPool hconv differentiableOn_nonconvexLevel i hi0 hi1
    rw [hbuy, hmarg, hsell] at hord
    linarith [hord.1, hord.2]

/-! ### 2. Erratum #2: Theorem 2.1 Unscaled Exponent and Terminal Value (`main_New.tex:439--476`) -/

private lemma exp_smul_tridiag_mulVec_ones_le {m : ℕ} {α β : Fin m → ℝ} {B τ : ℝ} (hB : 0 ≤ B)
    (hα_nn : ∀ r, 0 ≤ α r) (hβ_nn : ∀ r, 0 ≤ β r) (hα : ∀ r, α r ≤ B) (hβ : ∀ r, β r ≤ B)
    (hτ : 0 ≤ τ) (i : Fin (m + 1)) :
    (NormedSpace.exp (τ • Matrix.tridiagGenerator α β) *ᵥ (fun _ ↦ 1)) i ≤
      Real.exp (2 * τ * B) := by
  set A := Matrix.tridiagGenerator α β
  have hA := Matrix.tridiagGenerator_nonneg hα_nn hβ_nn
  have hrow : ∀ r : Fin (m + 1), ∑ j, A r j ≤ 2 * B := fun r ↦ by
    have hsum : ∑ j, A r j = (A *ᵥ (fun _ ↦ 1)) r := by
      change _ = ∑ j, A r j * 1; simp
    rw [hsum, Matrix.tridiagGenerator_mulVec]
    have h1 : (if hup : r.val < m then α ⟨r.val, hup⟩ * 1 else 0) ≤ B := by
      split_ifs with hup; · simpa using hα ⟨r.val, hup⟩
      · exact hB
    have h2 : (if hdn : 0 < r.val then β ⟨r.val - 1, by omega⟩ * 1 else 0) ≤ B := by
      split_ifs with hdn; · simpa using hβ ⟨r.val - 1, by omega⟩
      · exact hB
    linarith
  have hpow : ∀ k : ℕ, ∀ r, ∑ j, ((τ • A) ^ k) r j ≤ (2 * τ * B) ^ k := fun k ↦ by
    induction k with
    | zero => intro r; simp [Matrix.one_apply]
    | succ k ih =>
      intro r
      have hrw : ∑ j, ((τ • A) ^ (k + 1)) r j =
          ∑ q, ((τ • A) ^ k) r q * (τ * ∑ j, A q j) := by
        simp_rw [pow_succ, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hrw, pow_succ]
      calc ∑ q, ((τ • A) ^ k) r q * (τ * ∑ j, A q j)
          ≤ ∑ q, ((τ • A) ^ k) r q * (2 * τ * B) :=
            Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
              (by nlinarith [hrow q])
              (Matrix.pow_nonneg_of_nonneg (fun p q' ↦ mul_nonneg hτ (hA p q')) k r q)
        _ = (∑ q, ((τ • A) ^ k) r q) * (2 * τ * B) := (Finset.sum_mul _ _ _).symm
        _ ≤ (2 * τ * B) ^ k * (2 * τ * B) := mul_le_mul_of_nonneg_right (ih r) (by positivity)
  have hsum_row : HasSum (fun k : ℕ ↦ ∑ j, (Nat.factorial k : ℚ)⁻¹ • ((τ • A) ^ k) i j)
      ((NormedSpace.exp (τ • A) *ᵥ (fun _ ↦ 1)) i) := by
    change HasSum _ (∑ j, (NormedSpace.exp (τ • A)) i j * 1)
    simp only [mul_one]
    exact hasSum_sum fun j _ ↦ Matrix.exp_series_hasSum_exp_apply (τ • A) i j
  have hexp_sum : HasSum (fun k : ℕ ↦ (Nat.factorial k : ℚ)⁻¹ • (2 * τ * B) ^ k)
      (Real.exp (2 * τ * B)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (2 * τ * B)
  refine le_of_tendsto_of_tendsto hsum_row.tendsto_sum_nat hexp_sum.tendsto_sum_nat
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun k _ ↦ ?_)
  simp_rw [Rat.smul_def, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hpow k i) (by positivity)

private lemma exp_three_halves_lt_five : Real.exp (3 / 2 : ℝ) < 5 := by
  have hsq : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have he3 : Real.exp 3 < 25 := by
    have hsum : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
    rw [hsum]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, sq_nonneg (Real.exp 1)]
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

private lemma cpmm_grid_step_and_rate_bounds {N : ℕ} (hN : N ≤ 20) (hN_pos : 0 < N) :
    let P := cpmmPool 5000 100 (1 / 10) N 50 50 2 2
    (∀ r : Fin (2 * P.reserveGrid.halfLen),
      0 < P.reserveGrid.stepDelta r ∧ P.reserveGrid.stepDelta r < 3 / 10 ∧
      100 - (1 / 10 : ℝ) * N ≤ P.sellRateAt r.castSucc ∧
      P.sellRateAt r.castSucc ≤ 100 + (1 / 10 : ℝ) * N ∧
      100 - (1 / 10 : ℝ) * N ≤ P.buyRateAt r.succ ∧
      P.buyRateAt r.succ ≤ 100 + (1 / 10 : ℝ) * N) ∧
    0 < P.buyDeltaAt P.centerIdx ∧ P.buyDeltaAt P.centerIdx < 3 / 10 ∧
    0 < P.sellDeltaAt P.centerIdx ∧ P.sellDeltaAt P.centerIdx < 3 / 10 ∧
    999 / 10 < P.sellRateAt P.centerIdx ∧ P.sellRateAt P.centerIdx < 100 ∧
    100 < P.buyRateAt P.centerIdx ∧ P.buyRateAt P.centerIdx < 1001 / 10 := by
  intro P
  have hN_real : (N : ℝ) ≤ 20 := Nat.cast_le.mpr hN
  have hP : IsCompetitivePool P := isCompetitivePool_cpmmPool (by norm_num) (by norm_num)
    (by linarith) hN_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hhalf : P.reserveGrid.halfLen = N := rfl
  have hhz : (0 : ℝ) < 100 - (1 / 10 : ℝ) * N := by linarith
  have hgrid_val : ∀ k : Fin (2 * P.reserveGrid.halfLen + 1),
      P.reserveGrid.grid k = 5000 / Real.sqrt (100 - (1 / 10 : ℝ) * ((k.val : ℝ) - N)) := by
    intro k
    have heq := ProbabilityTheory.cpmmPriceGrid_grid 5000 100 (1 / 10) N ⟨k.val, k.isLt⟩
    rw [Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)] at heq
    exact heq
  have hsr_val : ∀ r : Fin (2 * P.reserveGrid.halfLen),
      P.sellRateAt r.castSucc = Real.sqrt ((100 - (1 / 10 : ℝ) * ((r.val : ℝ) - N)) *
        (100 - (1 / 10 : ℝ) * ((r.val : ℝ) + 1 - N))) := by
    intro r
    rw [DexPool.sellRateAt_apply,
      ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt_castSucc]
    exact ProbabilityTheory.sellRate_cpmmPriceGrid (p := 5000) (z₀ := 100) (δ := 1 / 10) (N := N)
      (by norm_num) (by norm_num) hhz ⟨r.val, r.isLt⟩
  have hall : ∀ r : Fin (2 * P.reserveGrid.halfLen),
      0 < P.reserveGrid.stepDelta r ∧ P.reserveGrid.stepDelta r < 3 / 10 ∧
      100 - (1 / 10 : ℝ) * N ≤ P.sellRateAt r.castSucc ∧
      P.sellRateAt r.castSucc ≤ 100 + (1 / 10 : ℝ) * N ∧
      100 - (1 / 10 : ℝ) * N ≤ P.buyRateAt r.succ ∧
      P.buyRateAt r.succ ≤ 100 + (1 / 10 : ℝ) * N := fun r ↦ by
    have hr_lt : r.val < 2 * N := r.isLt
    have hr_nat : (r.val : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hr_lt
    set z₁ : ℝ := 100 - (1 / 10 : ℝ) * ((r.val : ℝ) - N)
    set z₂ : ℝ := 100 - (1 / 10 : ℝ) * ((r.val : ℝ) + 1 - N)
    have hz₂_lo : 100 - (1 / 10 : ℝ) * N ≤ z₂ := by dsimp [z₂]; linarith
    have hz₁_hi : z₁ ≤ 100 + (1 / 10 : ℝ) * N := by
      have : (0 : ℝ) ≤ r.val := Nat.cast_nonneg _; dsimp [z₁]; linarith
    have hz_diff : z₁ - z₂ = 1 / 10 := by dsimp [z₁, z₂]; ring
    have hz₁_pos : 0 < z₁ := by linarith
    have hz₂_pos : 0 < z₂ := by linarith
    have hstep_eq : P.reserveGrid.stepDelta r =
        500 / (Real.sqrt z₁ * Real.sqrt z₂ * (Real.sqrt z₁ + Real.sqrt z₂)) := by
      rw [ProbabilityTheory.ReserveGrid.stepDelta_apply, hgrid_val r.succ, hgrid_val r.castSucc]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      change 5000 / Real.sqrt z₂ - 5000 / Real.sqrt z₁ = _
      have hs1 : 0 < Real.sqrt z₁ := Real.sqrt_pos.mpr hz₁_pos
      have hs2 : 0 < Real.sqrt z₂ := Real.sqrt_pos.mpr hz₂_pos
      have hsq : (Real.sqrt z₁ - Real.sqrt z₂) * (Real.sqrt z₁ + Real.sqrt z₂) = 1 / 10 := by
        calc (Real.sqrt z₁ - Real.sqrt z₂) * (Real.sqrt z₁ + Real.sqrt z₂)
            = Real.sqrt z₁ ^ 2 - Real.sqrt z₂ ^ 2 := by ring
          _ = z₁ - z₂ := by rw [Real.sq_sqrt hz₁_pos.le, Real.sq_sqrt hz₂_pos.le]
          _ = 1 / 10 := hz_diff
      field_simp; linarith
    have hstep_lt : P.reserveGrid.stepDelta r < 3 / 10 := by
      rw [hstep_eq]
      have hs1_gt : 49 / 5 < Real.sqrt z₁ := by rw [Real.lt_sqrt (by norm_num)]; linarith
      have hs2_gt : 49 / 5 < Real.sqrt z₂ := by rw [Real.lt_sqrt (by norm_num)]; linarith
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_lt_mul_of_pos_left hs2_gt (by linarith : 0 < Real.sqrt z₁)]
    have hr_lo : 100 - (1 / 10 : ℝ) * N ≤ Real.sqrt (z₁ * z₂) := by
      rw [Real.le_sqrt (by linarith) (by positivity)]; nlinarith
    have hr_hi : Real.sqrt (z₁ * z₂) ≤ 100 + (1 / 10 : ℝ) * N := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [P.buyRateAt_succ_eq_sellRateAt r, hsr_val r]
    exact ⟨P.reserveGrid.stepDelta_pos r, hstep_lt, hr_lo, hr_hi, hr_lo, hr_hi⟩
  let rSell : Fin (2 * P.reserveGrid.halfLen) := ⟨N, by rw [hhalf]; omega⟩
  let rBuy : Fin (2 * P.reserveGrid.halfLen) := ⟨N - 1, by rw [hhalf]; omega⟩
  have hcs_eq : rSell.castSucc = P.centerIdx := by
    ext; simp [rSell, DexPool.centerIdx_apply, hhalf]
  have hsc_eq : rBuy.succ = P.centerIdx := by
    ext; simp only [rBuy, Fin.val_succ, DexPool.centerIdx_apply, hhalf]; omega
  have hbd_eq : P.buyDeltaAt P.centerIdx = P.reserveGrid.stepDelta rBuy := by
    rw [← hsc_eq, DexPool.buyDeltaAt_apply, ProbabilityTheory.ReserveGrid.buyDeltaAt_succ]
  have hsd_eq : P.sellDeltaAt P.centerIdx = P.reserveGrid.stepDelta rSell := by
    rw [← hcs_eq, DexPool.sellDeltaAt_apply, ProbabilityTheory.ReserveGrid.sellDeltaAt_castSucc]
  have hsr_c : P.sellRateAt P.centerIdx = Real.sqrt (100 * (999 / 10)) := by
    rw [← hcs_eq, hsr_val rSell]; congr 1; dsimp [rSell]; ring
  have hbr_c : P.buyRateAt P.centerIdx = Real.sqrt ((1001 / 10) * 100) := by
    rw [← hsc_eq, P.buyRateAt_succ_eq_sellRateAt rBuy, hsr_val rBuy]; congr 1
    dsimp [rBuy]; rw [Nat.cast_sub hN_pos]; ring
  refine ⟨hall, hbd_eq ▸ (hall rBuy).1, hbd_eq ▸ (hall rBuy).2.1,
    hsd_eq ▸ (hall rSell).1, hsd_eq ▸ (hall rSell).2.1, ?_, ?_, ?_, ?_⟩
  · rw [hsr_c, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [hsr_c, Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [hbr_c, Real.lt_sqrt (by norm_num)]; norm_num
  · rw [hbr_c, Real.sqrt_lt' (by norm_num)]; norm_num

private lemma unscaled_hjb_residual_ne_zero {dv_dt lam k cBuy dBuy zBuy cSell dSell zSell
    wB w0 wS cash : ℝ} (hlam : 0 < lam) (hk : 0 < k) (hdb : 0 < zBuy * dBuy)
    (hds : 0 < zSell * dSell) (hw0 : 1 ≤ w0) (hwB : 1 ≤ wB) (hwS_pos : 0 < wS)
    (hwS : wS ≤ Real.exp 250)
    (hcBuy_le : (cBuy - k * zBuy) * dBuy - 1 ≤ 0)
    (hcSell_le : (k * zSell - cSell) * dSell - 1 ≤ 0)
    (hcBuy_big : 275 ≤ cBuy - k * zBuy * dBuy - 1)
    (hres : dv_dt +
      (lam / k) * Real.exp ((cBuy - k * zBuy) * dBuy + k * (Real.coleHopfLogValue k wB cash -
        Real.coleHopfLogValue k w0 cash) - 1) +
      (lam / k) * Real.exp ((k * zSell - cSell) * dSell + k * (Real.coleHopfLogValue k wS cash -
        Real.coleHopfLogValue k w0 cash) - 1) = 0) :
    dv_dt +
      (⨆ m : ℝ, lam * Real.exp (cBuy - k * (1 + m) * zBuy * dBuy) *
        (Real.coleHopfLogValue k wB cash - Real.coleHopfLogValue k w0 cash + m * zBuy * dBuy)) +
      (⨆ p : ℝ, lam * Real.exp (-cSell + k * (1 - p) * zSell * dSell) *
        (Real.coleHopfLogValue k wS cash - Real.coleHopfLogValue k w0 cash + p * zSell * dSell))
      ≠ 0 := by
  set dvB := Real.coleHopfLogValue k wB cash - Real.coleHopfLogValue k w0 cash
  set dvS := Real.coleHopfLogValue k wS cash - Real.coleHopfLogValue k w0 cash
  have hw0_pos : 0 < w0 := lt_of_lt_of_le zero_lt_one hw0
  have hwB_pos : 0 < wB := lt_of_lt_of_le zero_lt_one hwB
  have hexp_dvB : Real.exp (k * dvB) = wB / w0 :=
    Real.exp_mul_coleHopfLogValue_sub hk.ne' hwB_pos hw0_pos cash
  have hexp_dvS : Real.exp (k * dvS) = wS / w0 :=
    Real.exp_mul_coleHopfLogValue_sub hk.ne' hwS_pos hw0_pos cash
  have hbuy_unscaled : (⨆ m : ℝ, lam * Real.exp (cBuy - k * (1 + m) * zBuy * dBuy) *
      (dvB + m * zBuy * dBuy)) =
      (lam / k) * Real.exp (cBuy - k * zBuy * dBuy - 1) * (wB / w0) := by
    have hc : (⨆ m : ℝ, lam * Real.exp (cBuy - k * (1 + m) * zBuy * dBuy) *
        (dvB + m * zBuy * dBuy)) = ⨆ m : ℝ,
        Real.expTiltObj (lam * Real.exp (cBuy - k * zBuy * dBuy)) k (zBuy * dBuy) dvB m :=
      iSup_congr fun m ↦ by
        rw [Real.expTiltObj_apply, show cBuy - k * (1 + m) * zBuy * dBuy =
          (cBuy - k * zBuy * dBuy) + (-k * (zBuy * dBuy) * m) by ring, Real.exp_add]; ring
    rw [hc, Real.iSup_expTiltObj (mul_nonneg hlam.le (Real.exp_pos _).le) hk hdb.ne' dvB,
      show k * dvB - 1 = -1 + k * dvB by ring, Real.exp_add, hexp_dvB]
    calc lam * Real.exp (cBuy - k * zBuy * dBuy) / k * (Real.exp (-1) * (wB / w0))
        = (lam / k) * (Real.exp (cBuy - k * zBuy * dBuy) * Real.exp (-1)) * (wB / w0) := by ring
      _ = (lam / k) * Real.exp (cBuy - k * zBuy * dBuy - 1) * (wB / w0) := by
          rw [← Real.exp_add]; ring_nf
  have hsell_unscaled_pos : 0 < (⨆ p : ℝ, lam * Real.exp (-cSell + k * (1 - p) * zSell * dSell) *
      (dvS + p * zSell * dSell)) := by
    have hc : (⨆ p : ℝ, lam * Real.exp (-cSell + k * (1 - p) * zSell * dSell) *
        (dvS + p * zSell * dSell)) = ⨆ p : ℝ,
        Real.expTiltObj (lam * Real.exp (-cSell + k * zSell * dSell)) k (zSell * dSell) dvS p :=
      iSup_congr fun p ↦ by
        rw [Real.expTiltObj_apply, show -cSell + k * (1 - p) * zSell * dSell =
          (-cSell + k * zSell * dSell) + (-k * (zSell * dSell) * p) by ring, Real.exp_add]; ring
    rw [hc, Real.iSup_expTiltObj (mul_nonneg hlam.le (Real.exp_pos _).le) hk hds.ne' dvS]
    positivity
  have hlk_pos : 0 < lam / k := div_pos hlam hk
  have hs_buy : (lam / k) * Real.exp ((cBuy - k * zBuy) * dBuy + k * dvB - 1) ≤
      (lam / k) * (wB / w0) := by
    rw [show (cBuy - k * zBuy) * dBuy + k * dvB - 1 =
      ((cBuy - k * zBuy) * dBuy - 1) + k * dvB by ring, Real.exp_add, hexp_dvB, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hlk_pos.le (Real.exp_le_one_iff.mpr hcBuy_le))
      (div_pos hwB_pos hw0_pos).le
  have hs_sell : (lam / k) * Real.exp ((k * zSell - cSell) * dSell + k * dvS - 1) ≤
      (lam / k) * (Real.exp 250 / w0) := by
    rw [show (k * zSell - cSell) * dSell + k * dvS - 1 =
      ((k * zSell - cSell) * dSell - 1) + k * dvS by ring, Real.exp_add, hexp_dvS, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hlk_pos.le (Real.exp_le_one_iff.mpr hcSell_le))
      (div_pos hwS_pos hw0_pos).le).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hwS hw0_pos.le) hlk_pos.le)
  have he275 : Real.exp 250 + 1 < Real.exp 275 := by
    have h1 : 1 ≤ Real.exp 250 := Real.one_le_exp (by norm_num)
    have h2 : 2 < Real.exp 25 := Real.exp_one_gt_two.trans (Real.exp_lt_exp.mpr (by norm_num))
    calc Real.exp 250 + 1 ≤ 2 * Real.exp 250 := by linarith
      _ < Real.exp 25 * Real.exp 250 := mul_lt_mul_of_pos_right h2 (Real.exp_pos 250)
      _ = Real.exp 275 := by rw [← Real.exp_add]; norm_num
  have hnum : wB + Real.exp 250 < Real.exp 275 * wB := by nlinarith [Real.exp_pos 250]
  have hgt : (lam / k) * (wB / w0) + (lam / k) * (Real.exp 250 / w0) <
      (lam / k) * Real.exp (cBuy - k * zBuy * dBuy - 1) * (wB / w0) := by
    calc (lam / k) * (wB / w0) + (lam / k) * (Real.exp 250 / w0)
        = (lam / k) * ((wB + Real.exp 250) / w0) := by ring
      _ < (lam / k) * (Real.exp 275 * (wB / w0)) :=
          mul_lt_mul_of_pos_left
            (by rw [← mul_div_assoc]; exact div_lt_div_of_pos_right hnum hw0_pos) hlk_pos
      _ ≤ (lam / k) * Real.exp (cBuy - k * zBuy * dBuy - 1) * (wB / w0) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr hcBuy_big) (div_pos hwB_pos hw0_pos).le) hlk_pos.le
  rw [hbuy_unscaled]
  linarith

/-- On `section3BenchmarkDuopoly` at `s = 100`, `t = 1 / 2`, `i₀ = M.poolA.centerIdx`,
`j₀ = M.poolB.centerIdx`, and `cashA = cashB = 1`:
1. Omitting the step sizes `Δ_-^a` and `Δ_+^a` on the first exponent term of the approximated HJB
   equation yields a strictly nonzero residual (`≠ 0`) when evaluated at `duopolyApproxValueA`,
   whereas the repaired HJB residual `duopolyApproxHJBResidualA` is `0`.
2. At terminal time `t = M.horizon`, `duopolyApproxValueA` and `duopolyApproxValueB` at
   `cashA = cashB = 1` equal `1 ≠ 0`, matching `= cashA` and `= cashB` rather than `= 0`. -/
theorem erratum2_theorem2_1_missing_delta_and_terminal_counterexample :
    let M := section3BenchmarkDuopoly
    let PA := M.poolA
    let PB := M.poolB
    let i₀ := PA.centerIdx
    let j₀ := PB.centerIdx
    IsDuopolyMarket M ∧
    duopolyApproxValueA M 100 M.horizon i₀ j₀ 1 = 1 ∧
    duopolyApproxValueA M 100 M.horizon i₀ j₀ 1 ≠ 0 ∧
    duopolyApproxValueB M 100 M.horizon i₀ j₀ 1 = 1 ∧
    duopolyApproxValueB M 100 M.horizon i₀ j₀ 1 ≠ 0 ∧
    (∃ dVa_dt : ℝ,
      HasDerivAt (fun u ↦ duopolyApproxValueA M 100 u i₀ j₀ 1) dVa_dt (1 / 2) ∧
      duopolyApproxHJBResidualA M dVa_dt
        (fun i' j' ↦ duopolyApproxValueA M 100 (1 / 2) i' j' 1) 100 i₀ j₀ = 0 ∧
      let unscaledBuySup : ℝ := ⨆ m : ℝ, PA.lamBuy * Real.exp
        ((PA.kappaOracle * 100 + PA.kappaComp * PB.buyRateAt j₀) -
          PA.aggKappa * (1 + m) * PA.buyRateAt i₀ * PA.buyDeltaAt i₀) *
        (duopolyApproxValueA M 100 (1 / 2) (PA.buyNextIdx i₀) j₀
          (1 + m * PA.buyRateAt i₀ * PA.buyDeltaAt i₀) -
          duopolyApproxValueA M 100 (1 / 2) i₀ j₀ 1)
      let unscaledSellSup : ℝ := ⨆ p : ℝ, PA.lamSell * Real.exp
        (-(PA.kappaOracle * 100 + PA.kappaComp * PB.sellRateAt j₀) +
          PA.aggKappa * (1 - p) * PA.sellRateAt i₀ * PA.sellDeltaAt i₀) *
        (duopolyApproxValueA M 100 (1 / 2) (PA.sellNextIdx i₀) j₀
          (1 + p * PA.sellRateAt i₀ * PA.sellDeltaAt i₀) -
          duopolyApproxValueA M 100 (1 / 2) i₀ j₀ 1)
      dVa_dt + unscaledBuySup + unscaledSellSup ≠ 0) := by
  intro M PA PB i₀ j₀
  have hM : IsDuopolyMarket M := isDuopolyMarket_section3Benchmark
  have hPA_eq : PA = cpmmPool 5000 100 (1 / 10) 20 50 50 2 2 := by
    dsimp only [PA, M]
    rw [section3BenchmarkDuopoly_apply, cpmmDuopolyMarket_apply, section3BenchmarkPool_apply]
  have hPB_eq : PB = cpmmPool 5000 100 (1 / 10) 20 50 50 2 2 := by
    dsimp only [PB, M]
    rw [section3BenchmarkDuopoly_apply, cpmmDuopolyMarket_apply, section3BenchmarkPool_apply]
  have hM_hor : M.horizon = 1 := by
    dsimp only [M]; rw [section3BenchmarkDuopoly_apply, cpmmDuopolyMarket_apply]
  have hthm := duopoly_nash_equilibrium_theorem M 100
  obtain ⟨dVa_dt, hderiv, hres, _⟩ :=
    hthm.2.2.1 (1 / 2) (by rw [hM_hor]; norm_num) i₀ j₀ 1
  refine ⟨hM, hthm.1 i₀ j₀ 1, by linarith [hthm.1 i₀ j₀ 1],
    hthm.2.1 i₀ j₀ 1, by linarith [hthm.2.1 i₀ j₀ 1], dVa_dt, hderiv, hres, ?_⟩
  intro unscaledBuySup unscaledSellSup
  have hbA := cpmm_grid_step_and_rate_bounds (N := 20) le_rfl (by norm_num)
  have hbB := cpmm_grid_step_and_rate_bounds (N := 20) le_rfl (by norm_num)
  dsimp only at hbA hbB
  rw [← hPA_eq] at hbA; rw [← hPB_eq] at hbB
  obtain ⟨hallA, hbd_pos, hbd_lt, hsd_pos, hsd_lt, hsellA_gt, hsellA_lt, hbuyA_gt, hbuyA_lt⟩ := hbA
  obtain ⟨_, _, _, _, _, hsellB_gt, hsellB_lt, hbuyB_gt, hbuyB_lt⟩ := hbB
  have hk_vals : PA.kappaOracle = 2 ∧ PA.kappaComp = 2 ∧ PA.aggKappa = 4 ∧
      PA.lamBuy = 50 ∧ PA.lamSell = 50 := by
    rw [DexPool.aggKappa_apply, hPA_eq, cpmmPool_apply]; norm_num
  have hα_le : ∀ r, approxGenUpA M 100 j₀ r ≤ 250 := fun r ↦ by
    rw [approxGenUpA_apply]
    change PA.lamSell * Real.exp ((PA.aggKappa * PA.sellRateAt r.castSucc -
      PA.kappaOracle * 100 - PA.kappaComp * PB.sellRateAt j₀) * PA.sellDeltaAt r.castSucc - 1) ≤ 250
    have hsd_r : PA.sellDeltaAt r.castSucc = PA.reserveGrid.stepDelta r := by
      rw [DexPool.sellDeltaAt_apply, ProbabilityTheory.ReserveGrid.sellDeltaAt_castSucc]
    have hexp_le : (PA.aggKappa * PA.sellRateAt r.castSucc - PA.kappaOracle * 100 -
        PA.kappaComp * PB.sellRateAt j₀) * PA.sellDeltaAt r.castSucc - 1 ≤ 3 / 2 := by
      rw [hsd_r, hk_vals.1, hk_vals.2.1, hk_vals.2.2.1]
      have hhi := (hallA r).2.2.2.1; push_cast at hhi
      nlinarith [(hallA r).1, (hallA r).2.1]
    rw [hk_vals.2.2.2.2]
    nlinarith [Real.exp_le_exp.mpr hexp_le, exp_three_halves_lt_five]
  have hβ_le : ∀ r, approxGenDnA M 100 j₀ r ≤ 250 := fun r ↦ by
    rw [approxGenDnA_apply]
    change PA.lamBuy * Real.exp ((PA.kappaOracle * 100 + PA.kappaComp * PB.buyRateAt j₀ -
      PA.aggKappa * PA.buyRateAt r.succ) * PA.buyDeltaAt r.succ - 1) ≤ 250
    have hbd_r : PA.buyDeltaAt r.succ = PA.reserveGrid.stepDelta r := by
      rw [DexPool.buyDeltaAt_apply, ProbabilityTheory.ReserveGrid.buyDeltaAt_succ]
    have hexp_le : (PA.kappaOracle * 100 + PA.kappaComp * PB.buyRateAt j₀ -
        PA.aggKappa * PA.buyRateAt r.succ) * PA.buyDeltaAt r.succ - 1 ≤ 3 / 2 := by
      rw [hbd_r, hk_vals.1, hk_vals.2.1, hk_vals.2.2.1]
      have hlo := (hallA r).2.2.2.2.1; push_cast at hlo
      nlinarith [(hallA r).1, (hallA r).2.1]
    rw [hk_vals.2.2.2.1]
    nlinarith [Real.exp_le_exp.mpr hexp_le, exp_three_halves_lt_five]
  have hw_ge : ∀ k, 1 ≤ duopolyApproxWeightA M 100 (1 / 2) k j₀ := fun k ↦ by
    rw [duopolyApproxWeightA_apply, hM_hor]
    exact Matrix.one_le_exp_smul_mulVec_ones_of_nonneg
      (Matrix.tridiagGenerator_nonneg (fun r ↦ (approxGenUpA_pos M 100 j₀ r).le)
        (fun r ↦ (approxGenDnA_pos M 100 j₀ r).le)) (by norm_num) k
  have hwS_le : duopolyApproxWeightA M 100 (1 / 2) (PA.sellNextIdx i₀) j₀ ≤ Real.exp 250 := by
    rw [duopolyApproxWeightA_apply, hM_hor]
    exact (exp_smul_tridiag_mulVec_ones_le (by norm_num)
      (fun r ↦ (approxGenUpA_pos M 100 j₀ r).le) (fun r ↦ (approxGenDnA_pos M 100 j₀ r).le)
      hα_le hβ_le (by norm_num) _).trans_eq (by congr 1; norm_num)
  have hres_eq := hres
  rw [duopoly_approxHJB_reduced_eqA, ite_eq_left_of_eq_true _ _ (eq_true PA.centerIdx_val_pos),
    ite_eq_left_of_eq_true _ _ (eq_true PA.centerIdx_val_lt)] at hres_eq
  simp only [duopolyApproxValueA_apply] at hres_eq
  have hls_eq : M.poolA.lamSell = PA.lamBuy := by
    change PA.lamSell = PA.lamBuy; linarith [hk_vals.2.2.2.1, hk_vals.2.2.2.2]
  rw [hls_eq, sub_sub (M.poolA.aggKappa * M.poolA.sellRateAt i₀) _ _] at hres_eq
  have hub_rw : unscaledBuySup = ⨆ m : ℝ, PA.lamBuy * Real.exp
      ((PA.kappaOracle * 100 + PA.kappaComp * PB.buyRateAt j₀) -
        PA.aggKappa * (1 + m) * PA.buyRateAt i₀ * PA.buyDeltaAt i₀) *
      (Real.coleHopfLogValue PA.aggKappa
        (duopolyApproxWeightA M 100 (1 / 2) (PA.buyNextIdx i₀) j₀) 1 -
       Real.coleHopfLogValue PA.aggKappa (duopolyApproxWeightA M 100 (1 / 2) i₀ j₀) 1 +
       m * PA.buyRateAt i₀ * PA.buyDeltaAt i₀) :=
    iSup_congr fun m ↦ by
      rw [duopolyApproxValueA_cash_shift_sub, duopolyApproxValueA_apply, duopolyApproxValueA_apply]
  have hus_rw : unscaledSellSup = ⨆ p : ℝ, PA.lamSell * Real.exp
      (-(PA.kappaOracle * 100 + PA.kappaComp * PB.sellRateAt j₀) +
        PA.aggKappa * (1 - p) * PA.sellRateAt i₀ * PA.sellDeltaAt i₀) *
      (Real.coleHopfLogValue PA.aggKappa
        (duopolyApproxWeightA M 100 (1 / 2) (PA.sellNextIdx i₀) j₀) 1 -
       Real.coleHopfLogValue PA.aggKappa (duopolyApproxWeightA M 100 (1 / 2) i₀ j₀) 1 +
       p * PA.sellRateAt i₀ * PA.sellDeltaAt i₀) :=
    iSup_congr fun p ↦ by
      rw [duopolyApproxValueA_cash_shift_sub, duopolyApproxValueA_apply, duopolyApproxValueA_apply]
  rw [hub_rw, hus_rw, hls_eq]
  exact unscaled_hjb_residual_ne_zero IsCompetitivePool.lamBuy_pos PA.aggKappa_pos
    (mul_pos (PA.buyRateAt_pos PA.centerIdx_val_pos) hbd_pos)
    (mul_pos (PA.sellRateAt_pos PA.centerIdx_val_lt) hsd_pos)
    (hw_ge i₀) (hw_ge (PA.buyNextIdx i₀)) (lt_of_lt_of_le zero_lt_one (hw_ge (PA.sellNextIdx i₀)))
    hwS_le (by rw [hk_vals.1, hk_vals.2.1, hk_vals.2.2.1]; nlinarith)
    (by rw [hk_vals.1, hk_vals.2.1, hk_vals.2.2.1]; nlinarith)
    (by rw [hk_vals.1, hk_vals.2.1, hk_vals.2.2.1]; nlinarith) hres_eq

/-! ### 3. Erratum #3: Unconstrained i.i.d. Order-Statistics Remark (`main_New.tex:756--758`) -/

/-- Outside a common location-scale family, increasing variance across zero-mean square-integrable
i.i.d. pairs can simultaneously strictly increase `𝔼[min]` and strictly decrease `𝔼[max]`, showing
that variance-monotonicity of two-sample order statistics requires the location-scale structure
established in `duopoly_orderStats_iid_locationScale`. -/
theorem erratum3_unconstrained_iid_orderStats_counterexample :
    ∃ (P₁ P₂ : Measure (Bool × Bool)) (X₁ Y₁ X₂ Y₂ : Bool × Bool → ℝ),
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      IndepFun X₁ Y₁ P₁ ∧ IdentDistrib X₁ Y₁ P₁ P₁ ∧ MemLp X₁ 2 P₁ ∧ MemLp Y₁ 2 P₁ ∧
      IndepFun X₂ Y₂ P₂ ∧ IdentDistrib X₂ Y₂ P₂ P₂ ∧ MemLp X₂ 2 P₂ ∧ MemLp Y₂ 2 P₂ ∧
      ∫ ω, X₁ ω ∂P₁ = 0 ∧ ∫ ω, Y₁ ω ∂P₁ = 0 ∧
      ∫ ω, X₂ ω ∂P₂ = 0 ∧ ∫ ω, Y₂ ω ∂P₂ = 0 ∧
      Var[X₁; P₁] < Var[X₂; P₂] ∧
      ∫ ω, min (X₁ ω) (Y₁ ω) ∂P₁ < ∫ ω, min (X₂ ω) (Y₂ ω) ∂P₂ ∧
      IndepFun (-X₁) (-Y₁) P₁ ∧ IdentDistrib (-X₁) (-Y₁) P₁ P₁ ∧
      MemLp (-X₁) 2 P₁ ∧ MemLp (-Y₁) 2 P₁ ∧
      IndepFun (-X₂) (-Y₂) P₂ ∧ IdentDistrib (-X₂) (-Y₂) P₂ P₂ ∧
      MemLp (-X₂) 2 P₂ ∧ MemLp (-Y₂) 2 P₂ ∧
      ∫ ω, (-X₁) ω ∂P₁ = 0 ∧ ∫ ω, (-Y₁) ω ∂P₁ = 0 ∧
      ∫ ω, (-X₂) ω ∂P₂ = 0 ∧ ∫ ω, (-Y₂) ω ∂P₂ = 0 ∧
      Var[-X₁; P₁] < Var[-X₂; P₂] ∧
      ∫ ω, max ((-X₂) ω) ((-Y₂) ω) ∂P₂ < ∫ ω, max ((-X₁) ω) ((-Y₁) ω) ∂P₁ := by
  obtain ⟨P₁, P₂, X₁, Y₁, X₂, Y₂, hP₁, hP₂, hi₁, hid₁, hmX₁, hmY₁,
    hi₂, hid₂, hmX₂, hmY₂, hEX₁, hEY₁, hEX₂, hEY₂, hvar, hmin⟩ :=
    ProbabilityTheory.exists_iid_twoPoint_variance_lt_and_integral_min_lt
  refine ⟨P₁, P₂, X₁, Y₁, X₂, Y₂, hP₁, hP₂, hi₁, hid₁, hmX₁, hmY₁,
    hi₂, hid₂, hmX₂, hmY₂, hEX₁, hEY₁, hEX₂, hEY₂, hvar, hmin,
    hi₁.comp measurable_neg measurable_neg, hid₁.comp measurable_neg, hmX₁.neg, hmY₁.neg,
    hi₂.comp measurable_neg measurable_neg, hid₂.comp measurable_neg, hmX₂.neg, hmY₂.neg,
    by simp [Pi.neg_apply, integral_neg, hEX₁], by simp [Pi.neg_apply, integral_neg, hEY₁],
    by simp [Pi.neg_apply, integral_neg, hEX₂], by simp [Pi.neg_apply, integral_neg, hEY₂],
    by rwa [variance_neg, variance_neg], ?_⟩
  have hmax₁ : (fun ω ↦ max ((-X₁) ω) ((-Y₁) ω)) = fun ω ↦ -min (X₁ ω) (Y₁ ω) := by
    ext ω; simp [Pi.neg_apply, max_neg_neg]
  have hmax₂ : (fun ω ↦ max ((-X₂) ω) ((-Y₂) ω)) = fun ω ↦ -min (X₂ ω) (Y₂ ω) := by
    ext ω; simp [Pi.neg_apply, max_neg_neg]
  rw [hmax₁, hmax₂, integral_neg, integral_neg]
  linarith

/-! ### 4. Erratum #4: Multi-Player Index and Exponent Discrepancies (`main_New.tex:1043--1112`) -/

/-- Three-player CPMM market calibration parameterized by grid half-lengths `Ns : Fin 3 → ℕ`,
used in `erratum4_multiplayer_index_and_delta_counterexample` for both heterogeneous (`1, 2, 3`)
and symmetric (`2, 2, 2`) pool depths. -/
def erratum4Market (Ns : Fin 3 → ℕ) : MultiplayerMarket 3 where
  horizon := 1
  pools h := cpmmPool 5000 100 (1 / 10) (Ns h) 50 50 2 2
  kappaPair h m := if h = m then 0 else 2
  oracleInit := 100
  oracleVol := 0

theorem erratum4Market_def : erratum4Market = fun Ns ↦
    { horizon := 1
      pools := fun h ↦ cpmmPool 5000 100 (1 / 10) (Ns h) 50 50 2 2
      kappaPair := fun h m ↦ if h = m then 0 else 2
      oracleInit := 100
      oracleVol := 0 } := by funext Ns; rfl

@[simp, grind =] theorem erratum4Market_apply (Ns : Fin 3 → ℕ) : erratum4Market Ns =
    { horizon := 1
      pools := fun h ↦ cpmmPool 5000 100 (1 / 10) (Ns h) 50 50 2 2
      kappaPair := fun h m ↦ if h = m then 0 else 2
      oracleInit := 100
      oracleVol := 0 } := by rfl

private lemma erratum4Market_pools (Ns : Fin 3 → ℕ) (h : Fin 3) :
    (erratum4Market Ns).pools h = cpmmPool 5000 100 (1 / 10) (Ns h) 50 50 2 2 := by
  rw [erratum4Market_apply]

private lemma erratum4Market_halfLen (Ns : Fin 3 → ℕ) (h : Fin 3) :
    ((erratum4Market Ns).pools h).reserveGrid.halfLen = Ns h := by
  rw [erratum4Market_pools, cpmmPool_apply, ProbabilityTheory.cpmmPriceGrid_halfLen]

private lemma erratum4Market_isMultiplayer (Ns : Fin 3 → ℕ) (hNs_pos : ∀ h, 0 < Ns h)
    (hNs_le : ∀ h, Ns h ≤ 3) : IsMultiplayerMarket (erratum4Market Ns) where
  horizon_pos := by rw [erratum4Market_apply]; norm_num
  pools_ok h := by
    rw [erratum4Market_pools]
    exact isCompetitivePool_cpmmPool (by norm_num) (by norm_num)
      (by have : (Ns h : ℝ) ≤ 3 := Nat.cast_le.mpr (hNs_le h); linarith) (hNs_pos h)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  kappaPair_pos h m hm := by
    rw [erratum4Market_apply]; dsimp
    rw [ite_eq_right_of_eq_false _ _ (eq_false hm.symm)]; norm_num

private lemma erratum4Market_upper_fail (Ns : Fin 3 → ℕ) (hNs_pos : ∀ h, 0 < Ns h)
    (hNs_le : ∀ h, Ns h ≤ 3) :
    let G := erratum4Market Ns
    let comp : ∀ m : Fin 3, m ≠ 0 → (G.pools m).NodeIdx := fun m _ ↦ (G.pools m).centerIdx
    let i₁ : (G.pools 0).NodeIdx := ⟨1, by
      have := hNs_pos 0; have := erratum4Market_halfLen Ns 0; dsimp [G]; omega⟩
    let A_full := Matrix.tridiagGenerator (multiplayerGenUp G 0 100 comp)
      (multiplayerGenDn G 0 100 comp)
    let A_upper := Matrix.tridiagGenerator (multiplayerGenUp G 0 100 comp) (fun _ ↦ 0)
    let w_upper : ℝ → (G.pools 0).NodeIdx → ℝ := fun u j ↦
      (NormedSpace.exp ((G.horizon - u) • A_upper) *ᵥ (fun _ ↦ 1)) j
    let v_upper : ℝ → (G.pools 0).NodeIdx → ℝ := fun u j ↦
      Real.coleHopfLogValue (G.aggKappa 0) (w_upper u j) 0
    0 < A_full i₁ 0 ∧ A_upper i₁ 0 = 0 ∧
    w_upper (1 / 2) i₁ < multiplayerApproxWeight G 0 100 (1 / 2) i₁ comp ∧
    (∃ dv_up_dt : ℝ,
      HasDerivAt (fun u ↦ v_upper u i₁) dv_up_dt (1 / 2) ∧
      multiplayerApproxHJBResidual G 0 dv_up_dt (fun y' ↦ v_upper (1 / 2) (y' 0))
        100 (multiplayerState 0 i₁ comp) ≠ 0) := by
  intro G comp i₁ A_full A_upper w_upper v_upper
  have hG : IsMultiplayerMarket G := erratum4Market_isMultiplayer Ns hNs_pos hNs_le
  have : IsCompetitivePool (G.pools 0) := hG.pools_ok 0
  have hG_hor : G.horizon = 1 := by dsimp [G]; rw [erratum4Market_apply]
  have hk0_pos : 0 < G.aggKappa 0 := G.aggKappa_pos 0
  have hα_pos : ∀ r, 0 < multiplayerGenUp G 0 100 comp r := fun r ↦ by
    rw [multiplayerGenUp_apply]
    have : 0 < (G.pools 0).lamSell := IsCompetitivePool.lamSell_pos
    positivity
  have hβ_pos : ∀ r, 0 < multiplayerGenDn G 0 100 comp r := fun r ↦ by
    rw [multiplayerGenDn_apply]
    have : 0 < (G.pools 0).lamBuy := IsCompetitivePool.lamBuy_pos
    positivity
  have h0_lt : 0 < 2 * (G.pools 0).reserveGrid.halfLen := by
    have := hNs_pos 0; have := erratum4Market_halfLen Ns 0; dsimp [G]; omega
  have hA_full_10 : A_full i₁ 0 = multiplayerGenDn G 0 100 comp ⟨0, h0_lt⟩ := by
    dsimp only [A_full]
    have h1 : i₁ = (⟨0, h0_lt⟩ : Fin (2 * (G.pools 0).reserveGrid.halfLen)).succ := by
      ext; simp [i₁]
    have h0 : (0 : (G.pools 0).NodeIdx) =
        (⟨0, h0_lt⟩ : Fin (2 * (G.pools 0).reserveGrid.halfLen)).castSucc := by ext; simp
    rw [h1, h0, Matrix.tridiagGenerator_succ_castSucc]
  have hA_up_10 : A_upper i₁ 0 = 0 := by
    dsimp only [A_upper]
    rw [Matrix.tridiagGenerator_apply]
    have h1 : ¬ ((0 : (G.pools 0).NodeIdx).val = i₁.val + 1) := by simp [i₁]
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    split_ifs <;> rfl
  have hw_lt : w_upper (1 / 2) i₁ < multiplayerApproxWeight G 0 100 (1 / 2) i₁ comp := by
    rw [multiplayerApproxWeight_apply]
    dsimp only [w_upper, A_full]
    set τ : ℝ := G.horizon - 1 / 2
    have hτ : τ = 1 / 2 := by dsimp [τ]; rw [hG_hor]; norm_num
    have hup_nn : ∀ p q, 0 ≤ (τ • A_upper) p q := fun p q ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, hτ]
      exact mul_nonneg (by norm_num)
        (Matrix.tridiagGenerator_nonneg (fun x ↦ (hα_pos x).le) (fun _ ↦ le_rfl) p q)
    have hfull_nn : ∀ p q, 0 ≤ (τ • A_full) p q := fun p q ↦ by
      simp only [Matrix.smul_apply, smul_eq_mul, hτ]
      exact mul_nonneg (by norm_num)
        (Matrix.tridiagGenerator_nonneg (fun x ↦ (hα_pos x).le) (fun x ↦ (hβ_pos x).le) p q)
    have hpow_le : ∀ k : ℕ, ∀ r s', ((τ • A_upper) ^ k) r s' ≤ ((τ • A_full) ^ k) r s' := by
      intro k; induction k with
      | zero => intro r s'; simp
      | succ k ih =>
        intro r s'
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        refine Finset.sum_le_sum fun m _ ↦ ?_
        have hentry : (τ • A_upper) m s' ≤ (τ • A_full) m s' := by
          simp only [Matrix.smul_apply, smul_eq_mul, hτ]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          dsimp only [A_upper, A_full]
          rw [Matrix.tridiagGenerator_apply, Matrix.tridiagGenerator_apply]
          split_ifs
          · exact le_rfl
          · exact (hβ_pos _).le
          · exact le_rfl
        exact mul_le_mul (ih r m) hentry (hup_nn m s')
          (Matrix.pow_nonneg_of_nonneg hfull_nn k r m)
    change ∑ s', (NormedSpace.exp (τ • A_upper)) i₁ s' * 1 <
      ∑ s', (NormedSpace.exp (τ • A_full)) i₁ s' * 1
    simp only [mul_one]
    have hle_entry : ∀ s', (NormedSpace.exp (τ • A_upper)) i₁ s' ≤
        (NormedSpace.exp (τ • A_full)) i₁ s' := fun s' ↦
      le_of_tendsto_of_tendsto
        (Matrix.exp_series_hasSum_exp_apply (τ • A_upper) i₁ s').tendsto_sum_nat
        (Matrix.exp_series_hasSum_exp_apply (τ • A_full) i₁ s').tendsto_sum_nat
        (Filter.Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun k _ ↦ by
          rw [Rat.smul_def, Rat.smul_def]
          exact mul_le_mul_of_nonneg_left (hpow_le k i₁ s') (by positivity))
    have hlt_zero : (NormedSpace.exp (τ • A_upper)) i₁ 0 <
        (NormedSpace.exp (τ • A_full)) i₁ 0 := by
      have hs1 := Matrix.exp_series_hasSum_exp_apply (τ • A_upper) i₁ 0
      have hs2 := Matrix.exp_series_hasSum_exp_apply (τ • A_full) i₁ 0
      have h1_shift := hs1.add (hasSum_ite_eq 1 ((1 / 2) * A_full i₁ 0))
      have hgap : (NormedSpace.exp (τ • A_upper)) i₁ 0 + (1 / 2) * A_full i₁ 0 ≤
          (NormedSpace.exp (τ • A_full)) i₁ 0 :=
        le_of_tendsto_of_tendsto h1_shift.tendsto_sum_nat hs2.tendsto_sum_nat
          (Filter.Eventually.of_forall fun _ ↦ Finset.sum_le_sum fun k _ ↦ by
            by_cases hk1 : k = 1
            · subst hk1
              simp [Matrix.smul_apply, smul_eq_mul, hτ, hA_up_10]
            · simp only [hk1, ↓reduceIte, add_zero, Rat.smul_def]
              exact mul_le_mul_of_nonneg_left (hpow_le k i₁ 0) (by positivity))
      linarith [hA_full_10 ▸ hβ_pos ⟨0, h0_lt⟩]
    exact Finset.sum_lt_sum (fun s' _ ↦ hle_entry s') ⟨0, Finset.mem_univ 0, hlt_zero⟩
  refine ⟨hA_full_10 ▸ hβ_pos _, hA_up_10, hw_lt, ?_⟩
  have hderiv_up := Matrix.hasDerivAt_coleHopfLogValue_exp_sub_smul
    (multiplayerGenUp G 0 100 comp) (fun _ ↦ 0)
    (fun r ↦ (hα_pos r).le) (fun _ ↦ le_rfl) hk0_pos.ne'
    G.horizon (1 / 2) (by rw [hG_hor]; norm_num) 0 i₁
  dsimp only at hderiv_up
  refine ⟨_, hderiv_up, ?_⟩
  rw [multiplayer_approxHJB_reduced_eq]
  set y₁ := multiplayerState 0 i₁ comp
  have hy1 : y₁ 0 = i₁ := multiplayerState_self 0 i₁ comp
  have hi1_pos : 0 < (y₁ 0).val := by rw [hy1]; simp [i₁]
  have hi1_pos' : 0 < i₁.val := by simp [i₁]
  rw [dite_eq_left_of_eq_true (eq_true hi1_pos'), zero_div, zero_mul, add_zero,
    ite_eq_left_of_eq_true _ _ (eq_true hi1_pos)]
  have hsell_match :
      (if (y₁ 0).val < 2 * (G.pools 0).reserveGrid.halfLen then
        ((G.pools 0).lamSell / G.aggKappa 0) * Real.exp
          ((G.aggKappa 0 * (G.pools 0).sellRateAt (y₁ 0) - (G.pools 0).kappaOracle * 100 -
            ∑ m ∈ Finset.univ.erase 0, G.kappaPair 0 m * (G.pools m).sellRateAt (y₁ m)) *
            (G.pools 0).sellDeltaAt (y₁ 0) +
            G.aggKappa 0 * (v_upper (1 / 2) (Function.update y₁ 0
              ((G.pools 0).sellNextIdx (y₁ 0)) 0) - v_upper (1 / 2) (y₁ 0)) - 1) else 0) =
      (if hup : i₁.val < 2 * (G.pools 0).reserveGrid.halfLen then
        (multiplayerGenUp G 0 100 comp ⟨i₁.val, hup⟩ / G.aggKappa 0) *
          Real.exp (G.aggKappa 0 * (v_upper (1 / 2) ⟨i₁.val + 1, by omega⟩ -
            v_upper (1 / 2) i₁)) else 0) := by
    by_cases hup : i₁.val < 2 * (G.pools 0).reserveGrid.halfLen
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hy1 ▸ hup)),
        dite_eq_left_of_eq_true (eq_true hup), hy1, Function.update_self]
      set i₁_next : (G.pools 0).NodeIdx := ⟨i₁.val + 1, by omega⟩
      have hsn : (G.pools 0).sellNextIdx i₁ = i₁_next := by
        rw [DexPool.sellNextIdx_apply, dite_eq_left_of_eq_true (eq_true hup)]
      have hcs : (⟨i₁.val, hup⟩ : Fin (2 * (G.pools 0).reserveGrid.halfLen)).castSucc = i₁ :=
        Fin.ext (Fin.val_castSucc _)
      have hsum : (∑ m ∈ Finset.univ.erase (0 : Fin 3),
          G.kappaPair 0 m * (G.pools m).sellRateAt (y₁ m)) =
        ∑ m ∈ Finset.univ.erase (0 : Fin 3),
          if hm : m ≠ 0 then G.kappaPair 0 m * (G.pools m).sellRateAt (comp m hm) else 0 :=
        Finset.sum_congr rfl fun m hm ↦ by
          have hne := (Finset.mem_erase.mp hm).1
          rw [dite_eq_left_of_eq_true (eq_true hne)]
          exact congrArg (G.kappaPair 0 m * (G.pools m).sellRateAt ·)
            (multiplayerState_of_ne 0 i₁ comp hne)
      set dv_up := v_upper (1 / 2) i₁_next - v_upper (1 / 2) i₁
      rw [hsn, multiplayerGenUp_apply, hcs, hsum, div_mul_eq_mul_div, div_mul_eq_mul_div,
        mul_assoc, ← Real.exp_add]
      exact congrArg (fun x ↦ (G.pools 0).lamSell * Real.exp x / G.aggKappa 0) (by ring)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (hy1 ▸ hup)),
        dite_eq_right_of_eq_false (eq_false hup)]
  change (- _) + _ + _ ≠ 0
  rw [hsell_match]
  have hlam_pos : 0 < (G.pools 0).lamBuy := IsCompetitivePool.lamBuy_pos
  have hbuy_pos : 0 < ((G.pools 0).lamBuy / G.aggKappa 0) * Real.exp
      (((G.pools 0).kappaOracle * 100 +
        (∑ m ∈ Finset.univ.erase 0, G.kappaPair 0 m * (G.pools m).buyRateAt (y₁ m)) -
        G.aggKappa 0 * (G.pools 0).buyRateAt (y₁ 0)) * (G.pools 0).buyDeltaAt (y₁ 0) +
        G.aggKappa 0 * (v_upper (1 / 2) (Function.update y₁ 0
          ((G.pools 0).buyNextIdx (y₁ 0)) 0) - v_upper (1 / 2) (y₁ 0)) - 1) := by positivity
  linarith

private lemma pair_sum_sell_bounds {x y : ℝ} (hx0 : 999 / 10 < x) (hx1 : x < 100)
    (hy0 : 999 / 10 < y) (hy1 : y < 100) :
    1998 / 5 < 2 * x + 2 * y ∧ 2 * x + 2 * y < 400 :=
  ⟨by linarith, by linarith⟩

private lemma pair_sum_buy_bounds {x y : ℝ} (hx0 : 100 < x) (hx1 : x < 1001 / 10)
    (hy0 : 100 < y) (hy1 : y < 1001 / 10) :
    400 < 2 * x + 2 * y ∧ 2 * x + 2 * y < 2002 / 5 :=
  ⟨by linarith, by linarith⟩

private lemma sell_rate_hi {r n : ℝ} (hr : r ≤ 100 + (1 / 10 : ℝ) * n) (hn : n ≤ 3) :
    r ≤ 1003 / 10 := by
  linarith

private lemma sell_exp_arg_le {r S d : ℝ} (hr : r ≤ 1003 / 10) (hS : 1998 / 5 < S)
    (hd0 : 0 < d) (hd1 : d < 3 / 10) :
    (6 * r - 2 * 100 - S) * d - 1 ≤ 3 / 2 := by
  nlinarith

private lemma buy_rate_lo {r n : ℝ} (hr : 100 - (1 / 10 : ℝ) * n ≤ r) (hn : n ≤ 3) :
    997 / 10 ≤ r := by
  linarith

private lemma buy_exp_arg_le {r S d : ℝ} (hr : 997 / 10 ≤ r) (hS : S < 2002 / 5)
    (hd0 : 0 < d) (hd1 : d < 3 / 10) :
    (2 * 100 + S - 6 * r) * d - 1 ≤ 3 / 2 := by
  nlinarith

private lemma fifty_mul_exp_le_250 {x : ℝ} (hx : x ≤ 3 / 2) :
    50 * Real.exp x ≤ 250 := by
  have he : Real.exp x ≤ 5 := (Real.exp_le_exp.mpr hx).trans exp_three_halves_lt_five.le
  linarith

private lemma unscaled_buy_cond1 {S z d : ℝ} (hS : S < 2002 / 5) (hz : 100 < z)
    (hd0 : 0 < d) (hd1 : d < 3 / 10) :
    (2 * 100 + S - 6 * z) * d - 1 ≤ 0 := by
  nlinarith

private lemma unscaled_sell_cond1 {S z d : ℝ} (hS : 1998 / 5 < S) (hz : z < 100)
    (hd0 : 0 < d) (hd1 : d < 3 / 10) :
    (6 * z - (2 * 100 + S)) * d - 1 ≤ 0 := by
  nlinarith

private lemma unscaled_buy_cond2 {S z d : ℝ} (hS : 400 < S) (hz0 : 100 < z) (hz1 : z < 1001 / 10)
    (hd1 : d < 3 / 10) :
    275 ≤ 2 * 100 + S - 6 * z * d - 1 := by
  nlinarith

private lemma erratum4Market_unscaled_fail (Ns : Fin 3 → ℕ) (hNs_pos : ∀ h, 0 < Ns h)
    (hNs_le : ∀ h, Ns h ≤ 3) :
    let G := erratum4Market Ns
    let comp : ∀ m : Fin 3, m ≠ 0 → (G.pools m).NodeIdx := fun m _ ↦ (G.pools m).centerIdx
    let i₀ : (G.pools 0).NodeIdx := (G.pools 0).centerIdx
    ∃ dv_dt : ℝ,
      HasDerivAt (fun u ↦ multiplayerApproxValue G 0 100 u i₀ comp 0) dv_dt (1 / 2) ∧
      multiplayerApproxHJBResidual G 0 dv_dt
        (fun y' ↦ multiplayerApproxValue G 0 100 (1 / 2) (y' 0) (fun m _ ↦ y' m) 0)
        100 (multiplayerState 0 i₀ comp) = 0 ∧
      let y₀ := multiplayerState 0 i₀ comp
      let unscaledBuySup : ℝ := ⨆ mFee : ℝ, (G.pools 0).lamBuy * Real.exp
        (((G.pools 0).kappaOracle * 100 +
          ∑ m ∈ Finset.univ.erase (0 : Fin 3), G.kappaPair 0 m * (G.pools m).buyRateAt (y₀ m)) -
          G.aggKappa 0 * (1 + mFee) * (G.pools 0).buyRateAt i₀ * (G.pools 0).buyDeltaAt i₀) *
        (multiplayerApproxValue G 0 100 (1 / 2) ((G.pools 0).buyNextIdx i₀) comp 0 -
          multiplayerApproxValue G 0 100 (1 / 2) i₀ comp 0 +
          mFee * (G.pools 0).buyRateAt i₀ * (G.pools 0).buyDeltaAt i₀)
      let unscaledSellSup : ℝ := ⨆ pFee : ℝ, (G.pools 0).lamSell * Real.exp
        (-((G.pools 0).kappaOracle * 100 +
          ∑ m ∈ Finset.univ.erase (0 : Fin 3), G.kappaPair 0 m * (G.pools m).sellRateAt (y₀ m)) +
          G.aggKappa 0 * (1 - pFee) * (G.pools 0).sellRateAt i₀ * (G.pools 0).sellDeltaAt i₀) *
        (multiplayerApproxValue G 0 100 (1 / 2) ((G.pools 0).sellNextIdx i₀) comp 0 -
          multiplayerApproxValue G 0 100 (1 / 2) i₀ comp 0 +
          pFee * (G.pools 0).sellRateAt i₀ * (G.pools 0).sellDeltaAt i₀)
      dv_dt + unscaledBuySup + unscaledSellSup ≠ 0 := by
  intro G comp i₀
  have hG : IsMultiplayerMarket G := erratum4Market_isMultiplayer Ns hNs_pos hNs_le
  have : IsCompetitivePool (G.pools 0) := hG.pools_ok 0
  have hG_hor : G.horizon = 1 := by dsimp [G]; rw [erratum4Market_apply]
  have hE0 : (Finset.univ.erase (0 : Fin 3) : Finset (Fin 3)) = {1, 2} := by decide
  have hp0_eq : G.pools 0 = cpmmPool 5000 100 (1 / 10) (Ns 0) 50 50 2 2 :=
    erratum4Market_pools Ns 0
  have hp1_eq : G.pools 1 = cpmmPool 5000 100 (1 / 10) (Ns 1) 50 50 2 2 :=
    erratum4Market_pools Ns 1
  have hp2_eq : G.pools 2 = cpmmPool 5000 100 (1 / 10) (Ns 2) 50 50 2 2 :=
    erratum4Market_pools Ns 2
  have hk12 : G.kappaPair 0 1 = 2 ∧ G.kappaPair 0 2 = 2 := by
    dsimp [G]; rw [erratum4Market_apply]
    exact ⟨ite_eq_right_of_eq_false (0 : ℝ) 2 (eq_false (by decide : ¬ (0 : Fin 3) = 1)),
      ite_eq_right_of_eq_false (0 : ℝ) 2 (eq_false (by decide : ¬ (0 : Fin 3) = 2))⟩
  have hk0 : G.aggKappa 0 = 6 := by
    rw [MultiplayerMarket.aggKappa_apply, hE0, Finset.sum_pair (by decide),
      hk12.1, hk12.2, hp0_eq, cpmmPool_apply]
    norm_num
  have hk0_pos : 0 < G.aggKappa 0 := by rw [hk0]; norm_num
  have hα_pos : ∀ r, 0 < multiplayerGenUp G 0 100 comp r := fun r ↦ by
    rw [multiplayerGenUp_apply]
    have : 0 < (G.pools 0).lamSell := IsCompetitivePool.lamSell_pos; positivity
  have hβ_pos : ∀ r, 0 < multiplayerGenDn G 0 100 comp r := fun r ↦ by
    rw [multiplayerGenDn_apply]
    have : 0 < (G.pools 0).lamBuy := IsCompetitivePool.lamBuy_pos; positivity
  obtain ⟨dv_dt, hderiv_v, hres_v⟩ := (multiplayer_nash_equilibrium_theorem G 0 100 comp).2.1
    (1 / 2) (by rw [hG_hor]; norm_num) i₀ 0
  refine ⟨dv_dt, hderiv_v, hres_v, ?_⟩
  intro y₀ unscaledBuySup unscaledSellSup
  have hb0 := cpmm_grid_step_and_rate_bounds ((hNs_le 0).trans (by norm_num)) (hNs_pos 0)
  have hb1 := cpmm_grid_step_and_rate_bounds ((hNs_le 1).trans (by norm_num)) (hNs_pos 1)
  have hb2 := cpmm_grid_step_and_rate_bounds ((hNs_le 2).trans (by norm_num)) (hNs_pos 2)
  dsimp only at hb0 hb1 hb2
  rw [← hp0_eq] at hb0; rw [← hp1_eq] at hb1; rw [← hp2_eq] at hb2
  obtain ⟨hall0, hbd0_pos, hbd0_lt, hsd0_pos, hsd0_lt, hs0_gt, hs0_lt, hb0_gt, hb0_lt⟩ := hb0
  obtain ⟨_, _, _, _, _, hs1_gt, hs1_lt, hb1_gt, hb1_lt⟩ := hb1
  obtain ⟨_, _, _, _, _, hs2_gt, hs2_lt, hb2_gt, hb2_lt⟩ := hb2
  have hN0_le : (Ns 0 : ℝ) ≤ 3 := Nat.cast_le.mpr (hNs_le 0)
  have hpool0_params : (G.pools 0).kappaOracle = 2 ∧ (G.pools 0).lamBuy = 50 ∧
      (G.pools 0).lamSell = 50 := by
    rw [hp0_eq, cpmmPool_apply]; exact ⟨rfl, rfl, rfl⟩
  set S_sell : ℝ := ∑ m ∈ Finset.univ.erase (0 : Fin 3),
    if hm : m ≠ 0 then G.kappaPair 0 m * (G.pools m).sellRateAt (comp m hm) else 0
  set S_buy : ℝ := ∑ m ∈ Finset.univ.erase (0 : Fin 3),
    if hm : m ≠ 0 then G.kappaPair 0 m * (G.pools m).buyRateAt (comp m hm) else 0
  have hcomp_sell_bounds : 1998 / 5 < S_sell ∧ S_sell < 400 := by
    have hS : S_sell = 2 * (G.pools 1).sellRateAt (G.pools 1).centerIdx +
        2 * (G.pools 2).sellRateAt (G.pools 2).centerIdx := by
      dsimp only [S_sell]; rw [hE0, Finset.sum_pair (by decide),
        dite_eq_left_of_eq_true (eq_true (by decide)),
        dite_eq_left_of_eq_true (eq_true (by decide)), hk12.1, hk12.2]
    rw [hS]
    exact pair_sum_sell_bounds hs1_gt hs1_lt hs2_gt hs2_lt
  have hcomp_buy_bounds : 400 < S_buy ∧ S_buy < 2002 / 5 := by
    have hS : S_buy = 2 * (G.pools 1).buyRateAt (G.pools 1).centerIdx +
        2 * (G.pools 2).buyRateAt (G.pools 2).centerIdx := by
      dsimp only [S_buy]; rw [hE0, Finset.sum_pair (by decide),
        dite_eq_left_of_eq_true (eq_true (by decide)),
        dite_eq_left_of_eq_true (eq_true (by decide)), hk12.1, hk12.2]
    rw [hS]
    exact pair_sum_buy_bounds hb1_gt hb1_lt hb2_gt hb2_lt
  have hα_le : ∀ r, multiplayerGenUp G 0 100 comp r ≤ 250 := fun r ↦ by
    rw [multiplayerGenUp_apply]
    have hsd_r : (G.pools 0).sellDeltaAt r.castSucc = (G.pools 0).reserveGrid.stepDelta r := by
      rw [DexPool.sellDeltaAt_apply, ProbabilityTheory.ReserveGrid.sellDeltaAt_castSucc]
    have hr_hi : (G.pools 0).sellRateAt r.castSucc ≤ 1003 / 10 :=
      sell_rate_hi (hall0 r).2.2.2.1 hN0_le
    have hexp_le : (G.aggKappa 0 * (G.pools 0).sellRateAt r.castSucc -
        (G.pools 0).kappaOracle * 100 - S_sell) *
        (G.pools 0).sellDeltaAt r.castSucc - 1 ≤ 3 / 2 := by
      rw [hsd_r, hk0, hpool0_params.1]
      exact sell_exp_arg_le hr_hi hcomp_sell_bounds.1 (hall0 r).1 (hall0 r).2.1
    rw [hpool0_params.2.2]
    exact fifty_mul_exp_le_250 hexp_le
  have hβ_le : ∀ r, multiplayerGenDn G 0 100 comp r ≤ 250 := fun r ↦ by
    rw [multiplayerGenDn_apply]
    have hbd_r : (G.pools 0).buyDeltaAt r.succ = (G.pools 0).reserveGrid.stepDelta r := by
      rw [DexPool.buyDeltaAt_apply, ProbabilityTheory.ReserveGrid.buyDeltaAt_succ]
    have hr_lo : 997 / 10 ≤ (G.pools 0).buyRateAt r.succ :=
      buy_rate_lo (hall0 r).2.2.2.2.1 hN0_le
    have hexp_le : ((G.pools 0).kappaOracle * 100 + S_buy -
        G.aggKappa 0 * (G.pools 0).buyRateAt r.succ) *
        (G.pools 0).buyDeltaAt r.succ - 1 ≤ 3 / 2 := by
      rw [hbd_r, hk0, hpool0_params.1]
      exact buy_exp_arg_le hr_lo hcomp_buy_bounds.2 (hall0 r).1 (hall0 r).2.1
    rw [hpool0_params.2.1]
    exact fifty_mul_exp_le_250 hexp_le
  have hw_ge : ∀ k, 1 ≤ multiplayerApproxWeight G 0 100 (1 / 2) k comp := fun k ↦ by
    rw [multiplayerApproxWeight_apply]
    have hτ_nn : 0 ≤ G.horizon - 1 / 2 := by rw [hG_hor]; norm_num
    exact Matrix.one_le_exp_smul_mulVec_ones_of_nonneg
      (Matrix.tridiagGenerator_nonneg (fun r ↦ (hα_pos r).le) (fun r ↦ (hβ_pos r).le)) hτ_nn k
  have hwS_le : multiplayerApproxWeight G 0 100 (1 / 2) ((G.pools 0).sellNextIdx i₀) comp ≤
      Real.exp 250 := by
    rw [multiplayerApproxWeight_apply, show G.horizon - 1 / 2 = 1 / 2 by rw [hG_hor]; norm_num]
    have hbound := exp_smul_tridiag_mulVec_ones_le (by norm_num)
      (fun r ↦ (hα_pos r).le) (fun r ↦ (hβ_pos r).le) hα_le hβ_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) ((G.pools 0).sellNextIdx i₀)
    rwa [show (2 : ℝ) * (1 / 2) * 250 = 250 by norm_num] at hbound
  have hy0_self : multiplayerState 0 i₀ comp 0 = i₀ := multiplayerState_self 0 i₀ comp
  have hcomp_upd : ∀ j : (G.pools 0).NodeIdx,
      (fun m (hm : m ≠ 0) ↦ Function.update (multiplayerState 0 i₀ comp) 0 j m) = comp := fun j ↦
    funext fun m ↦ funext fun hm ↦
      (Function.update_of_ne hm _ _).trans (multiplayerState_of_ne 0 i₀ comp hm)
  have hcomp_y0 : (fun m (hm : m ≠ 0) ↦ multiplayerState 0 i₀ comp m) = comp :=
    funext fun m ↦ funext fun hm ↦ multiplayerState_of_ne 0 i₀ comp hm
  have hsum_buy_eq : (∑ m ∈ Finset.univ.erase (0 : Fin 3),
      G.kappaPair 0 m * (G.pools m).buyRateAt (y₀ m)) = S_buy :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hne := (Finset.mem_erase.mp hm).1
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact congrArg (G.kappaPair 0 m * (G.pools m).buyRateAt ·)
        (multiplayerState_of_ne 0 i₀ comp hne)
  have hsum_sell_eq : (∑ m ∈ Finset.univ.erase (0 : Fin 3),
      G.kappaPair 0 m * (G.pools m).sellRateAt (y₀ m)) = S_sell :=
    Finset.sum_congr rfl fun m hm ↦ by
      have hne := (Finset.mem_erase.mp hm).1
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact congrArg (G.kappaPair 0 m * (G.pools m).sellRateAt ·)
        (multiplayerState_of_ne 0 i₀ comp hne)
  have hv_ch : ∀ j : (G.pools 0).NodeIdx,
      multiplayerApproxValue G 0 100 (1 / 2) j comp 0 =
        Real.coleHopfLogValue (G.aggKappa 0) (multiplayerApproxWeight G 0 100 (1 / 2) j comp) 0 :=
    fun j ↦ by rw [multiplayerApproxValue_apply, Real.coleHopfLogValue_apply]
  have hres_eq := hres_v
  rw [multiplayer_approxHJB_reduced_eq] at hres_eq
  simp only [Function.update_self, hcomp_upd, hcomp_y0, hy0_self] at hres_eq
  have hi0_pos : 0 < i₀.val := (G.pools 0).centerIdx_val_pos
  have hi0_lt : i₀.val < 2 * (G.pools 0).reserveGrid.halfLen := (G.pools 0).centerIdx_val_lt
  rw [ite_eq_left_of_eq_true _ _ (eq_true hi0_pos),
    ite_eq_left_of_eq_true _ _ (eq_true hi0_lt)] at hres_eq
  simp_rw [hv_ch] at hres_eq
  have hls_eq : (G.pools 0).lamSell = (G.pools 0).lamBuy :=
    hpool0_params.2.2.trans hpool0_params.2.1.symm
  rw [hls_eq, sub_sub (G.aggKappa 0 * (G.pools 0).sellRateAt i₀) _ _] at hres_eq
  have hub_rw : unscaledBuySup = ⨆ mFee : ℝ, (G.pools 0).lamBuy * Real.exp
      (((G.pools 0).kappaOracle * 100 +
        ∑ m ∈ Finset.univ.erase (0 : Fin 3), G.kappaPair 0 m * (G.pools m).buyRateAt (y₀ m)) -
        G.aggKappa 0 * (1 + mFee) * (G.pools 0).buyRateAt i₀ * (G.pools 0).buyDeltaAt i₀) *
      (Real.coleHopfLogValue (G.aggKappa 0)
        (multiplayerApproxWeight G 0 100 (1 / 2) ((G.pools 0).buyNextIdx i₀) comp) 0 -
       Real.coleHopfLogValue (G.aggKappa 0)
        (multiplayerApproxWeight G 0 100 (1 / 2) i₀ comp) 0 +
       mFee * (G.pools 0).buyRateAt i₀ * (G.pools 0).buyDeltaAt i₀) :=
    iSup_congr fun mFee ↦ by rw [hv_ch, hv_ch]
  have hus_rw : unscaledSellSup = ⨆ pFee : ℝ, (G.pools 0).lamSell * Real.exp
      (-((G.pools 0).kappaOracle * 100 +
        ∑ m ∈ Finset.univ.erase (0 : Fin 3), G.kappaPair 0 m * (G.pools m).sellRateAt (y₀ m)) +
        G.aggKappa 0 * (1 - pFee) * (G.pools 0).sellRateAt i₀ * (G.pools 0).sellDeltaAt i₀) *
      (Real.coleHopfLogValue (G.aggKappa 0)
        (multiplayerApproxWeight G 0 100 (1 / 2) ((G.pools 0).sellNextIdx i₀) comp) 0 -
       Real.coleHopfLogValue (G.aggKappa 0)
        (multiplayerApproxWeight G 0 100 (1 / 2) i₀ comp) 0 +
       pFee * (G.pools 0).sellRateAt i₀ * (G.pools 0).sellDeltaAt i₀) :=
    iSup_congr fun pFee ↦ by rw [hv_ch, hv_ch]
  rw [hub_rw, hus_rw, hls_eq]
  exact unscaled_hjb_residual_ne_zero IsCompetitivePool.lamBuy_pos hk0_pos
    (mul_pos ((G.pools 0).buyRateAt_pos hi0_pos) hbd0_pos)
    (mul_pos ((G.pools 0).sellRateAt_pos hi0_lt) hsd0_pos)
    (hw_ge i₀) (hw_ge ((G.pools 0).buyNextIdx i₀))
    (lt_of_lt_of_le zero_lt_one (hw_ge ((G.pools 0).sellNextIdx i₀))) hwS_le
    (by rw [hsum_buy_eq, hk0, hpool0_params.1]
        exact unscaled_buy_cond1 hcomp_buy_bounds.2 hb0_gt hbd0_pos hbd0_lt)
    (by rw [hsum_sell_eq, hk0, hpool0_params.1]
        exact unscaled_sell_cond1 hcomp_sell_bounds.1 hs0_lt hsd0_pos hsd0_lt)
    (by rw [hsum_buy_eq, hk0, hpool0_params.1]
        exact unscaled_buy_cond2 hcomp_buy_bounds.1 hb0_gt hb0_lt hbd0_lt)
    hres_eq

/-- On both a heterogeneous three-player CPMM market (`Ns = (1, 2, 3)`) and a symmetric
three-player CPMM market (`Ns = (2, 2, 2)`):
1. Restricting generator entries to `0 ≤ i ≤ j` drops the positive subdiagonal entry `A_{1,0} > 0`,
   strictly decreases `multiplayerApproxWeight` at `(t = 1 / 2, 1)`, and leaves a nonzero residual
   in `multiplayerApproxHJBResidual`.
2. Omitting `Δ_\pm^h` on the first exponent term of the approximated multi-player HJB equation
   leaves a strictly nonzero residual (`≠ 0`) when evaluated at `multiplayerApproxValue`, whereas
   the repaired residual is `0`. -/
theorem erratum4_multiplayer_index_and_delta_counterexample :
    ∀ Ns ∈ ({(fun h : Fin 3 ↦ h.val + 1), (fun _ : Fin 3 ↦ 2)} : Set (Fin 3 → ℕ)),
      ∃ (hNs : ∀ h, 0 < Ns h),
      let G := erratum4Market Ns
      let comp : ∀ m : Fin 3, m ≠ 0 → (G.pools m).NodeIdx := fun m _ ↦ (G.pools m).centerIdx
      let i₁ : (G.pools 0).NodeIdx := ⟨1, by
        have := hNs 0; have := erratum4Market_halfLen Ns 0; dsimp [G]; omega⟩
      let i₀ : (G.pools 0).NodeIdx := (G.pools 0).centerIdx
      let A_full := Matrix.tridiagGenerator (multiplayerGenUp G 0 100 comp)
        (multiplayerGenDn G 0 100 comp)
      let A_upper := Matrix.tridiagGenerator (multiplayerGenUp G 0 100 comp) (fun _ ↦ 0)
      let w_upper : ℝ → (G.pools 0).NodeIdx → ℝ := fun u j ↦
        (NormedSpace.exp ((G.horizon - u) • A_upper) *ᵥ (fun _ ↦ 1)) j
      let v_upper : ℝ → (G.pools 0).NodeIdx → ℝ := fun u j ↦
        Real.coleHopfLogValue (G.aggKappa 0) (w_upper u j) 0
      IsMultiplayerMarket G ∧
      0 < A_full i₁ 0 ∧ A_upper i₁ 0 = 0 ∧
      w_upper (1 / 2) i₁ < multiplayerApproxWeight G 0 100 (1 / 2) i₁ comp ∧
      (∃ dv_up_dt : ℝ,
        HasDerivAt (fun u ↦ v_upper u i₁) dv_up_dt (1 / 2) ∧
        multiplayerApproxHJBResidual G 0 dv_up_dt (fun y' ↦ v_upper (1 / 2) (y' 0))
          100 (multiplayerState 0 i₁ comp) ≠ 0) ∧
      (∃ dv_dt : ℝ,
        HasDerivAt (fun u ↦ multiplayerApproxValue G 0 100 u i₀ comp 0) dv_dt (1 / 2) ∧
        multiplayerApproxHJBResidual G 0 dv_dt
          (fun y' ↦ multiplayerApproxValue G 0 100 (1 / 2) (y' 0) (fun m _ ↦ y' m) 0)
          100 (multiplayerState 0 i₀ comp) = 0 ∧
        let y₀ := multiplayerState 0 i₀ comp
        let unscaledBuySup : ℝ := ⨆ mFee : ℝ, (G.pools 0).lamBuy * Real.exp
          (((G.pools 0).kappaOracle * 100 +
            ∑ m ∈ Finset.univ.erase (0 : Fin 3), G.kappaPair 0 m * (G.pools m).buyRateAt (y₀ m)) -
            G.aggKappa 0 * (1 + mFee) * (G.pools 0).buyRateAt i₀ * (G.pools 0).buyDeltaAt i₀) *
          (multiplayerApproxValue G 0 100 (1 / 2) ((G.pools 0).buyNextIdx i₀) comp 0 -
            multiplayerApproxValue G 0 100 (1 / 2) i₀ comp 0 +
            mFee * (G.pools 0).buyRateAt i₀ * (G.pools 0).buyDeltaAt i₀)
        let unscaledSellSup : ℝ := ⨆ pFee : ℝ, (G.pools 0).lamSell * Real.exp
          (-((G.pools 0).kappaOracle * 100 +
            ∑ m ∈ Finset.univ.erase (0 : Fin 3), G.kappaPair 0 m * (G.pools m).sellRateAt (y₀ m)) +
            G.aggKappa 0 * (1 - pFee) * (G.pools 0).sellRateAt i₀ * (G.pools 0).sellDeltaAt i₀) *
          (multiplayerApproxValue G 0 100 (1 / 2) ((G.pools 0).sellNextIdx i₀) comp 0 -
            multiplayerApproxValue G 0 100 (1 / 2) i₀ comp 0 +
            pFee * (G.pools 0).sellRateAt i₀ * (G.pools 0).sellDeltaAt i₀)
        dv_dt + unscaledBuySup + unscaledSellSup ≠ 0) := by
  intro Ns hNs_mem
  rcases hNs_mem with rfl | rfl
  · have hpos : ∀ h : Fin 3, 0 < h.val + 1 := fun h ↦ Nat.succ_pos h.val
    have hle : ∀ h : Fin 3, h.val + 1 ≤ 3 := fun h ↦ by omega
    obtain ⟨h1, h2, h3, h4⟩ := erratum4Market_upper_fail _ hpos hle
    exact ⟨hpos, erratum4Market_isMultiplayer _ hpos hle, h1, h2, h3, h4,
      erratum4Market_unscaled_fail _ hpos hle⟩
  · have hpos : ∀ _ : Fin 3, 0 < 2 := fun _ ↦ Nat.zero_lt_two
    have hle : ∀ _ : Fin 3, 2 ≤ 3 := fun _ ↦ by norm_num
    obtain ⟨h1, h2, h3, h4⟩ := erratum4Market_upper_fail _ hpos hle
    exact ⟨hpos, erratum4Market_isMultiplayer _ hpos hle, h1, h2, h3, h4,
      erratum4Market_unscaled_fail _ hpos hle⟩

end Papers.arxiv_2603_09669

end
