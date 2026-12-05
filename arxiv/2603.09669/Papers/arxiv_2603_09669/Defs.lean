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

public import PaperLib.Probability.Control.JumpControl
public import PaperLib.Probability.Finance.MarketMaker
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Probability.PointProcess.CountingIntensity.Survival
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Liquidity Pools and Intensities

Foundational liquidity pool and market structures, finite reserve-grid indexing, discrete and
marginal exchange rates, controlled order-flow intensities, and cumulative fee revenue martingale
compensator identities for dynamic fee competition between constant-function market makers
(Section 2 and Appendix A of Baggiani, Herdegen, and Sanchez-Betancourt, `arXiv:2603.09669v1`).

## Main declarations

- `Papers.«arxiv-2603.09669».DexPool`, `Papers.«arxiv-2603.09669».IsCompetitivePool`,
  `Papers.«arxiv-2603.09669».DexPool.aggKappa`: single liquidity pool with CFMM invariant, finite
  reserve grid, baseline arrival rates, and exponential decay sensitivities.
- `Papers.«arxiv-2603.09669».DuopolyMarket`, `Papers.«arxiv-2603.09669».IsDuopolyMarket`,
  `Papers.«arxiv-2603.09669».MultiplayerMarket`,
  `Papers.«arxiv-2603.09669».IsMultiplayerMarket`: finite-horizon two-player and $M$-player
  competitive DEX markets, together with concrete CPMM constructors (`cpmmPool`,
  `cpmmDuopolyMarket`).
- `Papers.«arxiv-2603.09669».DexPool.NodeIdx`, `Papers.«arxiv-2603.09669».DexPool.centerIdx`,
  `Papers.«arxiv-2603.09669».DexPool.buyNextIdx`,
  `Papers.«arxiv-2603.09669».DexPool.sellNextIdx`,
  `Papers.«arxiv-2603.09669».DexPool.reserveY`, `Papers.«arxiv-2603.09669».DexPool.reserveX`,
  `Papers.«arxiv-2603.09669».DexPool.marginalRateAt`,
  `Papers.«arxiv-2603.09669».DexPool.buyRateAt`,
  `Papers.«arxiv-2603.09669».DexPool.sellRateAt`,
  `Papers.«arxiv-2603.09669».DexPool.buyDeltaAt`,
  `Papers.«arxiv-2603.09669».DexPool.sellDeltaAt`,
  `Papers.«arxiv-2603.09669».DexPool.feeBuyRateAt`,
  `Papers.«arxiv-2603.09669».DexPool.feeSellRateAt`: grid transitions, exchange rates, step
  sizes, positivity bounds, boundary identities, and strict bid--mid--ask ordering.
- `Papers.«arxiv-2603.09669».controlledBuyIntensity`,
  `Papers.«arxiv-2603.09669».controlledSellIntensity`: controlled buy and sell arrival
  intensities and their monopoly reduction (`kappaComp = 0`).
- `Papers.«arxiv-2603.09669».cumFeeRevenue`,
  `Papers.«arxiv-2603.09669».integral_cumFeeRevenue_eq`: pathwise cumulative fee revenue and its
  martingale compensator expectation identity.

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`):
  - Section 2 (`\label{section: two players model}`, lines 183--293): pool and duopoly setup,
    reserve grids (`\eqref{eq: grid for asset Y}`), exchange rates $Z^i, Z_-^i, Z_+^i$, fee-adjusted
    exchange rates $Z_-^{i,\feeLTbuys^i}, Z_+^{i,\feeLTsells^i}$, controlled intensities
    $\lambda_t^{i,\pm,\fees}$, and cumulative fee cash $\Cash_t^{i,\fees^i}$.
  - Section 3 (`\label{section: two player models numerical results}`, lines 496--503): CPMM
    calibration `cpmmPool`, `cpmmDuopolyMarket`.
  - Appendix A (`\label{section: M-player model}`, lines 825--895): multi-player market
    `MultiplayerMarket` and aggregate sensitivity $k^h = k^{h,0} + \sum_{m \neq h} k^{h,m}$.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2603_09669

/-! ### 1. Pool, Duopoly, and Multi-Player Market Specifications -/

section Specifications

/-- Specification of a single decentralized exchange liquidity pool with CFMM invariant, finite
risky-asset reserve grid, baseline arrival rates, and exponential decay sensitivities. -/
@[ext]
structure DexPool where
  /-- Constant-function market maker trading invariant and level curve. -/
  marketMaker : ProbabilityTheory.ConstantFunctionMarketMaker
  /-- Finite increasing grid of risky-asset reserve levels. -/
  reserveGrid : ProbabilityTheory.ReserveGrid
  /-- Baseline arrival intensity of liquidity-taker buy orders. -/
  lamBuy : ℝ
  /-- Baseline arrival intensity of liquidity-taker sell orders. -/
  lamSell : ℝ
  /-- Exponential decay parameter measuring sensitivity to the oracle reference price. -/
  kappaOracle : ℝ
  /-- Exponential decay parameter measuring sensitivity to the competing pool's quote. -/
  kappaComp : ℝ

/-- Validity predicate for a competitive liquidity pool. -/
class IsCompetitivePool (P : DexPool) : Prop where
  /-- The pool's trading function and level curve satisfy the CFMM axioms. -/
  [cfmm : ProbabilityTheory.IsCFMM P.marketMaker]
  /-- The pool's risky-asset reserve grid is positive and strictly increasing. -/
  [grid : ProbabilityTheory.IsReserveGrid P.reserveGrid]
  /-- The grid half-length is strictly positive so interior inventory nodes exist. -/
  halfLen_pos : 0 < P.reserveGrid.halfLen
  /-- Baseline buy order arrival intensity is strictly positive. -/
  lamBuy_pos : 0 < P.lamBuy
  /-- Baseline sell order arrival intensity is strictly positive. -/
  lamSell_pos : 0 < P.lamSell
  /-- Oracle price sensitivity parameter is strictly positive. -/
  kappaOracle_pos : 0 < P.kappaOracle
  /-- Competitor quote sensitivity parameter is strictly positive. -/
  kappaComp_pos : 0 < P.kappaComp

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid

/-- Aggregate exponential decay parameter `kappaOracle + kappaComp` of a liquidity pool. -/
@[expose] def DexPool.aggKappa (P : DexPool) : ℝ := P.kappaOracle + P.kappaComp

/-- Definitional unfolding of `DexPool.aggKappa`. -/
theorem DexPool.aggKappa_def (P : DexPool) : P.aggKappa = P.kappaOracle + P.kappaComp := rfl

/-- Evaluation formula for `DexPool.aggKappa`. -/
@[simp, grind =]
theorem DexPool.aggKappa_apply (P : DexPool) : P.aggKappa = P.kappaOracle + P.kappaComp := rfl

/-- Positivity of `P.aggKappa` for any competitive pool `P`. -/
theorem DexPool.aggKappa_pos (P : DexPool) [IsCompetitivePool P] : 0 < P.aggKappa :=
  add_pos IsCompetitivePool.kappaOracle_pos IsCompetitivePool.kappaComp_pos

/-- Specification of a finite-horizon two-player decentralized exchange duopoly market. -/
@[ext]
structure DuopolyMarket where
  /-- Finite trading horizon `T`. -/
  horizon : ℝ
  /-- First competing liquidity pool. -/
  poolA : DexPool
  /-- Second competing liquidity pool. -/
  poolB : DexPool
  /-- Initial oracle midprice `S₀`. -/
  oracleInit : ℝ
  /-- Volatility parameter `σ` of the oracle midprice process. -/
  oracleVol : ℝ

/-- Validity predicate for a competitive two-player duopoly market. -/
class IsDuopolyMarket (M : DuopolyMarket) : Prop where
  /-- Trading horizon is strictly positive. -/
  horizon_pos : 0 < M.horizon
  /-- First pool satisfies the competitive pool conditions. -/
  [poolA_ok : IsCompetitivePool M.poolA]
  /-- Second pool satisfies the competitive pool conditions. -/
  [poolB_ok : IsCompetitivePool M.poolB]

attribute [local instance] IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok

/-- Specification of a finite-horizon `NPlayers`-player decentralized exchange market with pairwise
cross-pool decay weights `kappaPair h m` between player `h` and competitor `m`. -/
@[ext]
structure MultiplayerMarket (NPlayers : ℕ) where
  /-- Finite trading horizon `T`. -/
  horizon : ℝ
  /-- Competing liquidity pools indexed by `Fin NPlayers`. -/
  pools : Fin NPlayers → DexPool
  /-- Pairwise cross-pool sensitivity `k^{h,m}` of player `h` to competitor `m`. -/
  kappaPair : Fin NPlayers → Fin NPlayers → ℝ
  /-- Initial oracle midprice `S₀`. -/
  oracleInit : ℝ
  /-- Volatility parameter `σ` of the oracle midprice process. -/
  oracleVol : ℝ

/-- Validity predicate for a competitive `NPlayers`-player decentralized exchange market. -/
class IsMultiplayerMarket {NPlayers : ℕ} (G : MultiplayerMarket NPlayers) : Prop where
  /-- Trading horizon is strictly positive. -/
  horizon_pos : 0 < G.horizon
  /-- Every participating liquidity pool satisfies the competitive pool conditions. -/
  pools_ok : ∀ h : Fin NPlayers, IsCompetitivePool (G.pools h)
  /-- All cross-pool sensitivity parameters `k^{h,m}` (`m ≠ h`) are strictly positive. -/
  kappaPair_pos : ∀ h m : Fin NPlayers, m ≠ h → 0 < G.kappaPair h m

attribute [local instance] IsMultiplayerMarket.pools_ok

/-- Aggregate exponential decay sensitivity `k^h = k^{h,0} + ∑_{m ≠ h} k^{h,m}` for player `h`
in a multi-player decentralized exchange market. -/
@[expose] def MultiplayerMarket.aggKappa {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) : ℝ :=
  (G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m

/-- Definitional unfolding of `MultiplayerMarket.aggKappa`. -/
theorem MultiplayerMarket.aggKappa_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) :
    G.aggKappa h = (G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m := rfl

/-- Evaluation formula for `MultiplayerMarket.aggKappa`. -/
@[simp, grind =]
theorem MultiplayerMarket.aggKappa_apply {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) :
    G.aggKappa h = (G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m := rfl

/-- Strict positivity of `G.aggKappa h` for any player `h` in a valid multi-player market. -/
theorem MultiplayerMarket.aggKappa_pos {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) : 0 < G.aggKappa h := by
  have hk0 : 0 < (G.pools h).kappaOracle := (IsMultiplayerMarket.pools_ok h).kappaOracle_pos
  have hsum : 0 ≤ ∑ m ∈ Finset.univ.erase h, G.kappaPair h m :=
    Finset.sum_nonneg fun m hm ↦
      (IsMultiplayerMarket.kappaPair_pos h m (Finset.mem_erase.mp hm).1).le
  rw [MultiplayerMarket.aggKappa_apply]
  linarith

/-- Concrete constant-product market maker (CPMM) pool specification. -/
@[expose] def cpmmPool (p z₀ δ : ℝ) (N : ℕ)
    (lamBuy lamSell kappaOracle kappaComp : ℝ) : DexPool :=
  ⟨ProbabilityTheory.cpmmMarketMaker p, ProbabilityTheory.cpmmPriceGrid p z₀ δ N,
    lamBuy, lamSell, kappaOracle, kappaComp⟩

/-- Definitional unfolding of `cpmmPool`. -/
theorem cpmmPool_def (p z₀ δ : ℝ) (N : ℕ) (lamBuy lamSell kappaOracle kappaComp : ℝ) :
    cpmmPool p z₀ δ N lamBuy lamSell kappaOracle kappaComp =
      ⟨ProbabilityTheory.cpmmMarketMaker p, ProbabilityTheory.cpmmPriceGrid p z₀ δ N,
        lamBuy, lamSell, kappaOracle, kappaComp⟩ := rfl

/-- Evaluation formula for `cpmmPool`. -/
@[simp, grind =]
theorem cpmmPool_apply (p z₀ δ : ℝ) (N : ℕ) (lamBuy lamSell kappaOracle kappaComp : ℝ) :
    cpmmPool p z₀ δ N lamBuy lamSell kappaOracle kappaComp =
      ⟨ProbabilityTheory.cpmmMarketMaker p, ProbabilityTheory.cpmmPriceGrid p z₀ δ N,
        lamBuy, lamSell, kappaOracle, kappaComp⟩ := rfl

/-- Every `cpmmPool` with positive parameters and `0 < z₀ - δ * N` is competitive. -/
theorem isCompetitivePool_cpmmPool {p z₀ δ : ℝ} {N : ℕ}
    {lamBuy lamSell kappaOracle kappaComp : ℝ}
    (hp : 0 < p) (hδ : 0 < δ) (hz : 0 < z₀ - δ * N) (hN : 0 < N)
    (hlamB : 0 < lamBuy) (hlamS : 0 < lamSell) (hk0 : 0 < kappaOracle) (hk1 : 0 < kappaComp) :
    IsCompetitivePool (cpmmPool p z₀ δ N lamBuy lamSell kappaOracle kappaComp) where
  cfmm := ProbabilityTheory.isCFMM_cpmmMarketMaker hp
  grid := ProbabilityTheory.isReserveGrid_cpmmPriceGrid hp hδ hz
  halfLen_pos := hN
  lamBuy_pos := hlamB
  lamSell_pos := hlamS
  kappaOracle_pos := hk0
  kappaComp_pos := hk1

/-- Concrete two-player duopoly market built from two competitive pools. -/
@[expose] def cpmmDuopolyMarket (horizon : ℝ) (poolA poolB : DexPool)
    (oracleInit oracleVol : ℝ) : DuopolyMarket :=
  ⟨horizon, poolA, poolB, oracleInit, oracleVol⟩

/-- Definitional unfolding of `cpmmDuopolyMarket`. -/
theorem cpmmDuopolyMarket_def (horizon : ℝ) (poolA poolB : DexPool)
    (oracleInit oracleVol : ℝ) :
    cpmmDuopolyMarket horizon poolA poolB oracleInit oracleVol =
      ⟨horizon, poolA, poolB, oracleInit, oracleVol⟩ := rfl

/-- Evaluation formula for `cpmmDuopolyMarket`. -/
@[simp, grind =]
theorem cpmmDuopolyMarket_apply (horizon : ℝ) (poolA poolB : DexPool)
    (oracleInit oracleVol : ℝ) :
    cpmmDuopolyMarket horizon poolA poolB oracleInit oracleVol =
      ⟨horizon, poolA, poolB, oracleInit, oracleVol⟩ := rfl

/-- Validity of `cpmmDuopolyMarket` when `0 < horizon` and both pools are competitive. -/
theorem isDuopolyMarket_cpmmDuopolyMarket {horizon : ℝ} {poolA poolB : DexPool}
    (hT : 0 < horizon) [hA : IsCompetitivePool poolA] [hB : IsCompetitivePool poolB]
    (oracleInit oracleVol : ℝ) :
    IsDuopolyMarket (cpmmDuopolyMarket horizon poolA poolB oracleInit oracleVol) where
  horizon_pos := hT
  poolA_ok := hA
  poolB_ok := hB

end Specifications

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsDuopolyMarket.poolA_ok IsDuopolyMarket.poolB_ok IsMultiplayerMarket.pools_ok

/-! ### 2. Grid Indexing, Step Transitions, and Exchange Rates -/

section GridAndRates

/-- Finite inventory grid index type `Fin (2 * N + 1)` for a pool `P` with half-length `N`. -/
abbrev DexPool.NodeIdx (P : DexPool) : Type := Fin (2 * P.reserveGrid.halfLen + 1)

/-- Center inventory index `N` corresponding to the initial risky-asset reserve `y^0`. -/
@[expose] def DexPool.centerIdx (P : DexPool) : P.NodeIdx := ⟨P.reserveGrid.halfLen, by omega⟩

/-- Definitional unfolding of `DexPool.centerIdx`. -/
theorem DexPool.centerIdx_def (P : DexPool) :
    P.centerIdx = ⟨P.reserveGrid.halfLen, by omega⟩ := rfl

/-- Evaluation formula for `DexPool.centerIdx`. -/
@[simp, grind =]
theorem DexPool.centerIdx_apply (P : DexPool) :
    P.centerIdx = ⟨P.reserveGrid.halfLen, by omega⟩ := rfl

/-- Positivity of `P.centerIdx.val` for any competitive pool `P`. -/
theorem DexPool.centerIdx_val_pos (P : DexPool) [IsCompetitivePool P] : 0 < P.centerIdx.val :=
  IsCompetitivePool.halfLen_pos

/-- Upper bound `P.centerIdx.val < 2 * P.reserveGrid.halfLen` for any competitive pool `P`. -/
theorem DexPool.centerIdx_val_lt (P : DexPool) [IsCompetitivePool P] :
    P.centerIdx.val < 2 * P.reserveGrid.halfLen := by
  have hN : 0 < P.reserveGrid.halfLen := IsCompetitivePool.halfLen_pos
  rw [DexPool.centerIdx_apply]; dsimp; omega

/-- Inventory index transition `i ↦ i - 1` when a taker buys risky asset from pool `P`. -/
@[expose] def DexPool.buyNextIdx (P : DexPool) (i : P.NodeIdx) : P.NodeIdx :=
  ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `DexPool.buyNextIdx`. -/
theorem DexPool.buyNextIdx_def (P : DexPool) (i : P.NodeIdx) :
    P.buyNextIdx i = ⟨i.val - 1, by omega⟩ := rfl

/-- Evaluation formula for `DexPool.buyNextIdx`. -/
@[simp, grind =]
theorem DexPool.buyNextIdx_apply (P : DexPool) (i : P.NodeIdx) :
    P.buyNextIdx i = ⟨i.val - 1, by omega⟩ := rfl

/-- Inventory index transition `i ↦ i + 1` when a taker sells risky asset to pool `P`. -/
@[expose] def DexPool.sellNextIdx (P : DexPool) (i : P.NodeIdx) : P.NodeIdx :=
  if h : i.val < 2 * P.reserveGrid.halfLen then ⟨i.val + 1, by omega⟩ else i

/-- Definitional unfolding of `DexPool.sellNextIdx`. -/
theorem DexPool.sellNextIdx_def (P : DexPool) (i : P.NodeIdx) :
    P.sellNextIdx i =
      if h : i.val < 2 * P.reserveGrid.halfLen then ⟨i.val + 1, by omega⟩ else i := rfl

/-- Evaluation formula for `DexPool.sellNextIdx`. -/
@[simp, grind =]
theorem DexPool.sellNextIdx_apply (P : DexPool) (i : P.NodeIdx) :
    P.sellNextIdx i =
      if h : i.val < 2 * P.reserveGrid.halfLen then ⟨i.val + 1, by omega⟩ else i := rfl

/-- Link between `DexPool.buyNextIdx` and `Fin.succ` / `Fin.castSucc`. -/
theorem DexPool.buyNextIdx_succ (P : DexPool) (j : Fin (2 * P.reserveGrid.halfLen)) :
    P.buyNextIdx j.succ = j.castSucc := by
  ext; simp [Fin.val_castSucc]

/-- Link between `DexPool.sellNextIdx` and `Fin.castSucc` / `Fin.succ`. -/
theorem DexPool.sellNextIdx_castSucc (P : DexPool) (j : Fin (2 * P.reserveGrid.halfLen)) :
    P.sellNextIdx j.castSucc = j.succ := by
  have hj : (j.castSucc : P.NodeIdx).val < 2 * P.reserveGrid.halfLen :=
    Fin.val_castSucc j ▸ j.isLt
  rw [DexPool.sellNextIdx_apply, dite_eq_left hj]; ext; simp [Fin.val_castSucc]

/-- At the lower boundary `0`, `P.buyNextIdx 0 = 0`. -/
theorem DexPool.buyNextIdx_zero (P : DexPool) : P.buyNextIdx 0 = 0 := by ext; simp

/-- At the upper boundary `2 * halfLen`, `P.sellNextIdx` fixes the boundary index. -/
theorem DexPool.sellNextIdx_last (P : DexPool) :
    P.sellNextIdx ⟨2 * P.reserveGrid.halfLen, Nat.lt_succ_self _⟩ =
      ⟨2 * P.reserveGrid.halfLen, Nat.lt_succ_self _⟩ := by
  rw [DexPool.sellNextIdx_apply, dite_eq_right (by dsimp; omega)]

/-- On `0 < i.val`, `P.sellNextIdx (P.buyNextIdx i) = i`. -/
theorem DexPool.sellNextIdx_buyNextIdx (P : DexPool) {i : P.NodeIdx} (hi : 0 < i.val) :
    P.sellNextIdx (P.buyNextIdx i) = i := by
  rw [DexPool.buyNextIdx_apply, DexPool.sellNextIdx_apply, dite_eq_left (by dsimp; omega)]
  ext; dsimp; omega

/-- On `i.val < 2 * P.reserveGrid.halfLen`, `P.buyNextIdx (P.sellNextIdx i) = i`. -/
theorem DexPool.buyNextIdx_sellNextIdx (P : DexPool) {i : P.NodeIdx}
    (hi : i.val < 2 * P.reserveGrid.halfLen) : P.buyNextIdx (P.sellNextIdx i) = i := by
  rw [DexPool.sellNextIdx_apply, dite_eq_left hi, DexPool.buyNextIdx_apply]; ext; simp

/-- Risky-asset reserve level `y` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.reserveY (P : DexPool) (i : P.NodeIdx) : ℝ := P.reserveGrid.grid i

/-- Definitional unfolding of `DexPool.reserveY`. -/
theorem DexPool.reserveY_def (P : DexPool) (i : P.NodeIdx) :
    P.reserveY i = P.reserveGrid.grid i := rfl

/-- Evaluation formula for `DexPool.reserveY`. -/
@[simp, grind =]
theorem DexPool.reserveY_apply (P : DexPool) (i : P.NodeIdx) :
    P.reserveY i = P.reserveGrid.grid i := rfl

/-- Numéraire reserve level `x = φ(y)` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.reserveX (P : DexPool) (i : P.NodeIdx) : ℝ :=
  P.marketMaker.levelFun (P.reserveY i)

/-- Definitional unfolding of `DexPool.reserveX`. -/
theorem DexPool.reserveX_def (P : DexPool) (i : P.NodeIdx) :
    P.reserveX i = P.marketMaker.levelFun (P.reserveY i) := rfl

/-- Evaluation formula for `DexPool.reserveX`. -/
@[simp, grind =]
theorem DexPool.reserveX_apply (P : DexPool) (i : P.NodeIdx) :
    P.reserveX i = P.marketMaker.levelFun (P.reserveY i) := rfl

/-- Marginal exchange rate `-φ'(y)` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.marginalRateAt (P : DexPool) (i : P.NodeIdx) : ℝ :=
  P.marketMaker.marginalRate (P.reserveY i)

/-- Definitional unfolding of `DexPool.marginalRateAt`. -/
theorem DexPool.marginalRateAt_def (P : DexPool) (i : P.NodeIdx) :
    P.marginalRateAt i = P.marketMaker.marginalRate (P.reserveY i) := rfl

/-- Evaluation formula for `DexPool.marginalRateAt`. -/
@[simp, grind =]
theorem DexPool.marginalRateAt_apply (P : DexPool) (i : P.NodeIdx) :
    P.marginalRateAt i = P.marketMaker.marginalRate (P.reserveY i) := rfl

/-- Discrete buy exchange rate `Z_-(y)` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.buyRateAt (P : DexPool) (i : P.NodeIdx) : ℝ :=
  P.marketMaker.buyRateAt P.reserveGrid i

/-- Definitional unfolding of `DexPool.buyRateAt`. -/
theorem DexPool.buyRateAt_def (P : DexPool) (i : P.NodeIdx) :
    P.buyRateAt i = P.marketMaker.buyRateAt P.reserveGrid i := rfl

/-- Evaluation formula for `DexPool.buyRateAt`. -/
@[simp, grind =]
theorem DexPool.buyRateAt_apply (P : DexPool) (i : P.NodeIdx) :
    P.buyRateAt i = P.marketMaker.buyRateAt P.reserveGrid i := rfl

/-- Discrete sell exchange rate `Z_+(y)` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.sellRateAt (P : DexPool) (i : P.NodeIdx) : ℝ :=
  P.marketMaker.sellRateAt P.reserveGrid i

/-- Definitional unfolding of `DexPool.sellRateAt`. -/
theorem DexPool.sellRateAt_def (P : DexPool) (i : P.NodeIdx) :
    P.sellRateAt i = P.marketMaker.sellRateAt P.reserveGrid i := rfl

/-- Evaluation formula for `DexPool.sellRateAt`. -/
@[simp, grind =]
theorem DexPool.sellRateAt_apply (P : DexPool) (i : P.NodeIdx) :
    P.sellRateAt i = P.marketMaker.sellRateAt P.reserveGrid i := rfl

/-- Risky-asset buy step size `Δ_-(y)` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.buyDeltaAt (P : DexPool) (i : P.NodeIdx) : ℝ :=
  P.reserveGrid.buyDeltaAt i

/-- Definitional unfolding of `DexPool.buyDeltaAt`. -/
theorem DexPool.buyDeltaAt_def (P : DexPool) (i : P.NodeIdx) :
    P.buyDeltaAt i = P.reserveGrid.buyDeltaAt i := rfl

/-- Evaluation formula for `DexPool.buyDeltaAt`. -/
@[simp, grind =]
theorem DexPool.buyDeltaAt_apply (P : DexPool) (i : P.NodeIdx) :
    P.buyDeltaAt i = P.reserveGrid.buyDeltaAt i := rfl

/-- Risky-asset sell step size `Δ_+(y)` at inventory node `i` of pool `P`. -/
@[expose] def DexPool.sellDeltaAt (P : DexPool) (i : P.NodeIdx) : ℝ :=
  P.reserveGrid.sellDeltaAt i

/-- Definitional unfolding of `DexPool.sellDeltaAt`. -/
theorem DexPool.sellDeltaAt_def (P : DexPool) (i : P.NodeIdx) :
    P.sellDeltaAt i = P.reserveGrid.sellDeltaAt i := rfl

/-- Evaluation formula for `DexPool.sellDeltaAt`. -/
@[simp, grind =]
theorem DexPool.sellDeltaAt_apply (P : DexPool) (i : P.NodeIdx) :
    P.sellDeltaAt i = P.reserveGrid.sellDeltaAt i := rfl

/-- Fee-adjusted buy execution rate `(1 + m) * Z_-(y)` at inventory node `i` with fee `m`. -/
@[expose] def DexPool.feeBuyRateAt (P : DexPool) (i : P.NodeIdx) (m : ℝ) : ℝ :=
  ProbabilityTheory.feeBuyRate (P.buyRateAt i) m

/-- Definitional unfolding of `DexPool.feeBuyRateAt`. -/
theorem DexPool.feeBuyRateAt_def (P : DexPool) (i : P.NodeIdx) (m : ℝ) :
    P.feeBuyRateAt i m = ProbabilityTheory.feeBuyRate (P.buyRateAt i) m := rfl

/-- Evaluation formula for `DexPool.feeBuyRateAt`. -/
@[simp, grind =]
theorem DexPool.feeBuyRateAt_apply (P : DexPool) (i : P.NodeIdx) (m : ℝ) :
    P.feeBuyRateAt i m = (1 + m) * P.buyRateAt i := rfl

/-- Fee-adjusted sell execution rate `(1 - p) * Z_+(y)` at inventory node `i` with fee `p`. -/
@[expose] def DexPool.feeSellRateAt (P : DexPool) (i : P.NodeIdx) (p : ℝ) : ℝ :=
  ProbabilityTheory.feeSellRate (P.sellRateAt i) p

/-- Definitional unfolding of `DexPool.feeSellRateAt`. -/
theorem DexPool.feeSellRateAt_def (P : DexPool) (i : P.NodeIdx) (p : ℝ) :
    P.feeSellRateAt i p = ProbabilityTheory.feeSellRate (P.sellRateAt i) p := rfl

/-- Evaluation formula for `DexPool.feeSellRateAt`. -/
@[simp, grind =]
theorem DexPool.feeSellRateAt_apply (P : DexPool) (i : P.NodeIdx) (p : ℝ) :
    P.feeSellRateAt i p = (1 - p) * P.sellRateAt i := rfl

/-- Positivity of risky-asset reserves at every node of a competitive pool. -/
theorem DexPool.reserveY_pos (P : DexPool) [IsCompetitivePool P] (i : P.NodeIdx) :
    0 < P.reserveY i := by
  rw [DexPool.reserveY_apply]
  exact P.reserveGrid.pos i

/-- Positivity of numéraire reserves at every node of a competitive pool. -/
theorem DexPool.reserveX_pos (P : DexPool) [IsCompetitivePool P] (i : P.NodeIdx) :
    0 < P.reserveX i := by
  rw [DexPool.reserveX_apply]
  exact ProbabilityTheory.IsCFMM.levelFun_pos (P.reserveY_pos i)

/-- Strict antitonicity of numéraire reserves along the risky-asset grid of a competitive pool. -/
theorem DexPool.reserveX_strictAnti (P : DexPool) [IsCompetitivePool P] :
    StrictAnti P.reserveX := by
  intro i j hij
  rw [DexPool.reserveX_apply, DexPool.reserveX_apply, DexPool.reserveY_apply,
    DexPool.reserveY_apply]
  exact P.marketMaker.reserveX_strictAnti P.reserveGrid hij

/-- Positivity of `P.buyRateAt i` on all non-minimum inventory nodes `0 < i.val`. -/
theorem DexPool.buyRateAt_pos (P : DexPool) [IsCompetitivePool P] {i : P.NodeIdx}
    (hi : 0 < i.val) : 0 < P.buyRateAt i := by
  rw [DexPool.buyRateAt_apply, ProbabilityTheory.ConstantFunctionMarketMaker.buyRateAt_apply,
    dite_eq_left hi]
  exact P.marketMaker.buyRate_pos P.reserveGrid ⟨i.val - 1, by omega⟩

/-- Positivity of `P.sellRateAt i` on all non-maximum inventory nodes. -/
theorem DexPool.sellRateAt_pos (P : DexPool) [IsCompetitivePool P] {i : P.NodeIdx}
    (hi : i.val < 2 * P.reserveGrid.halfLen) : 0 < P.sellRateAt i := by
  rw [DexPool.sellRateAt_apply, ProbabilityTheory.ConstantFunctionMarketMaker.sellRateAt_apply,
    dite_eq_left hi]
  exact P.marketMaker.sellRate_pos P.reserveGrid ⟨i.val, hi⟩

/-- Positivity of `P.buyDeltaAt i` on all non-minimum inventory nodes `0 < i.val`. -/
theorem DexPool.buyDeltaAt_pos (P : DexPool) [IsCompetitivePool P] {i : P.NodeIdx}
    (hi : 0 < i.val) : 0 < P.buyDeltaAt i := by
  rw [DexPool.buyDeltaAt_apply, ProbabilityTheory.ReserveGrid.buyDeltaAt_apply, dite_eq_left hi]
  exact P.reserveGrid.stepDelta_pos ⟨i.val - 1, by omega⟩

/-- Positivity of `P.sellDeltaAt i` on all non-maximum inventory nodes. -/
theorem DexPool.sellDeltaAt_pos (P : DexPool) [IsCompetitivePool P] {i : P.NodeIdx}
    (hi : i.val < 2 * P.reserveGrid.halfLen) : 0 < P.sellDeltaAt i := by
  rw [DexPool.sellDeltaAt_apply, ProbabilityTheory.ReserveGrid.sellDeltaAt_apply, dite_eq_left hi]
  exact P.reserveGrid.stepDelta_pos ⟨i.val, hi⟩

/-- Boundary evaluation `P.buyRateAt 0 = 0`. -/
theorem DexPool.buyRateAt_zero (P : DexPool) : P.buyRateAt 0 = 0 := by
  rw [DexPool.buyRateAt_apply]
  exact P.marketMaker.buyRateAt_zero P.reserveGrid

/-- Boundary evaluation `P.sellRateAt ⟨2 * P.reserveGrid.halfLen, _⟩ = 0`. -/
theorem DexPool.sellRateAt_last (P : DexPool) :
    P.sellRateAt ⟨2 * P.reserveGrid.halfLen, Nat.lt_succ_self _⟩ = 0 := by
  rw [DexPool.sellRateAt_apply]
  exact P.marketMaker.sellRateAt_last P.reserveGrid

/-- Boundary evaluation `P.buyDeltaAt 0 = 0`. -/
theorem DexPool.buyDeltaAt_zero (P : DexPool) : P.buyDeltaAt 0 = 0 := by
  rw [DexPool.buyDeltaAt_apply]
  exact P.reserveGrid.buyDeltaAt_zero

/-- Boundary evaluation `P.sellDeltaAt ⟨2 * P.reserveGrid.halfLen, _⟩ = 0`. -/
theorem DexPool.sellDeltaAt_last (P : DexPool) :
    P.sellDeltaAt ⟨2 * P.reserveGrid.halfLen, Nat.lt_succ_self _⟩ = 0 := by
  rw [DexPool.sellDeltaAt_apply]
  exact P.reserveGrid.sellDeltaAt_last

/-- Adjacency identity between buy and sell exchange rates. -/
theorem DexPool.buyRateAt_succ_eq_sellRateAt (P : DexPool)
    (j : Fin (2 * P.reserveGrid.halfLen)) : P.buyRateAt j.succ = P.sellRateAt j.castSucc := by
  rw [DexPool.buyRateAt_apply, DexPool.sellRateAt_apply]
  exact P.marketMaker.buyRateAt_succ_eq_sellRateAt P.reserveGrid j

/-- Strict bid--mid--ask ordering `P.sellRateAt i < P.marginalRateAt i < P.buyRateAt i`. -/
theorem DexPool.sellRateAt_lt_marginalRateAt_lt_buyRateAt (P : DexPool) [IsCompetitivePool P]
    (hconv : StrictConvexOn ℝ (Set.Ioi 0) P.marketMaker.levelFun)
    (hdiff : DifferentiableOn ℝ P.marketMaker.levelFun (Set.Ioi 0))
    {i : P.NodeIdx} (hi₀ : 0 < i.val) (hi₁ : i.val < 2 * P.reserveGrid.halfLen) :
    P.sellRateAt i < P.marginalRateAt i ∧ P.marginalRateAt i < P.buyRateAt i := by
  rw [DexPool.sellRateAt_apply, DexPool.marginalRateAt_apply, DexPool.buyRateAt_apply,
    DexPool.reserveY_apply]
  exact P.marketMaker.sellRateAt_lt_marginalRate_lt_buyRateAt P.reserveGrid hconv hdiff hi₀ hi₁

end GridAndRates

/-! ### 3. Controlled Order-Flow Intensities, Monopoly Reduction, and Cumulative Fee Cash -/

section IntensitiesAndCash

/-- Controlled arrival intensity of liquidity-taker buy orders to pool `P` competing against `Q`. -/
@[expose] def controlledBuyIntensity (P Q : DexPool) (s ζ m : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) : ℝ :=
  if 0 < i.val then P.lamBuy * Real.exp ((P.kappaOracle * ((s - ζ) - P.feeBuyRateAt i m) +
    P.kappaComp * (Q.buyRateAt j - P.feeBuyRateAt i m)) * P.buyDeltaAt i) else 0

/-- Definitional unfolding of `controlledBuyIntensity`. -/
theorem controlledBuyIntensity_def (P Q : DexPool) (s ζ m : ℝ) (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledBuyIntensity P Q s ζ m i j = if 0 < i.val then P.lamBuy * Real.exp
      ((P.kappaOracle * ((s - ζ) - P.feeBuyRateAt i m) +
        P.kappaComp * (Q.buyRateAt j - P.feeBuyRateAt i m)) * P.buyDeltaAt i) else 0 := rfl

/-- Evaluation formula for `controlledBuyIntensity`. -/
@[simp, grind =]
theorem controlledBuyIntensity_apply (P Q : DexPool) (s ζ m : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledBuyIntensity P Q s ζ m i j = if 0 < i.val then P.lamBuy * Real.exp
      ((P.kappaOracle * ((s - ζ) - P.feeBuyRateAt i m) +
        P.kappaComp * (Q.buyRateAt j - P.feeBuyRateAt i m)) * P.buyDeltaAt i) else 0 := rfl

/-- Controlled arrival intensity of liquidity-taker sell orders to pool `P` competing against
pool `Q`. -/
@[expose] def controlledSellIntensity (P Q : DexPool) (s ζ p : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) : ℝ :=
  if i.val < 2 * P.reserveGrid.halfLen then P.lamSell * Real.exp
    ((P.kappaOracle * (P.feeSellRateAt i p - (s + ζ)) +
      P.kappaComp * (P.feeSellRateAt i p - Q.sellRateAt j)) * P.sellDeltaAt i) else 0

/-- Definitional unfolding of `controlledSellIntensity`. -/
theorem controlledSellIntensity_def (P Q : DexPool) (s ζ p : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledSellIntensity P Q s ζ p i j = if i.val < 2 * P.reserveGrid.halfLen then
      P.lamSell * Real.exp ((P.kappaOracle * (P.feeSellRateAt i p - (s + ζ)) +
        P.kappaComp * (P.feeSellRateAt i p - Q.sellRateAt j)) * P.sellDeltaAt i) else 0 := rfl

/-- Evaluation formula for `controlledSellIntensity`. -/
@[simp, grind =]
theorem controlledSellIntensity_apply (P Q : DexPool) (s ζ p : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledSellIntensity P Q s ζ p i j = if i.val < 2 * P.reserveGrid.halfLen then
      P.lamSell * Real.exp ((P.kappaOracle * (P.feeSellRateAt i p - (s + ζ)) +
        P.kappaComp * (P.feeSellRateAt i p - Q.sellRateAt j)) * P.sellDeltaAt i) else 0 := rfl

/-- Nonnegativity of `controlledBuyIntensity` for any competitive pool `P`. -/
theorem controlledBuyIntensity_nonneg (P Q : DexPool) [IsCompetitivePool P] (s ζ m : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) : 0 ≤ controlledBuyIntensity P Q s ζ m i j := by
  rw [controlledBuyIntensity_apply]; split_ifs
  · exact mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le
  · exact le_rfl

/-- Nonnegativity of `controlledSellIntensity` for any competitive pool `P`. -/
theorem controlledSellIntensity_nonneg (P Q : DexPool) [IsCompetitivePool P] (s ζ p : ℝ)
    (i : P.NodeIdx) (j : Q.NodeIdx) : 0 ≤ controlledSellIntensity P Q s ζ p i j := by
  rw [controlledSellIntensity_apply]; split_ifs
  · exact mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `controlledBuyIntensity` when `0 < i.val`. -/
theorem controlledBuyIntensity_pos (P Q : DexPool) [IsCompetitivePool P] (s ζ m : ℝ)
    {i : P.NodeIdx} (hi : 0 < i.val) (j : Q.NodeIdx) :
    0 < controlledBuyIntensity P Q s ζ m i j := by
  rw [controlledBuyIntensity_apply, ite_eq_left hi]
  exact mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _)

/-- Strict positivity of `controlledSellIntensity` when `i.val < 2 * P.reserveGrid.halfLen`. -/
theorem controlledSellIntensity_pos (P Q : DexPool) [IsCompetitivePool P] (s ζ p : ℝ)
    {i : P.NodeIdx} (hi : i.val < 2 * P.reserveGrid.halfLen) (j : Q.NodeIdx) :
    0 < controlledSellIntensity P Q s ζ p i j := by
  rw [controlledSellIntensity_apply, ite_eq_left hi]
  exact mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _)

/-- Boundary vanishing of `controlledBuyIntensity` at `i = 0`. -/
theorem controlledBuyIntensity_zero (P Q : DexPool) (s ζ m : ℝ) (j : Q.NodeIdx) :
    controlledBuyIntensity P Q s ζ m 0 j = 0 := by
  rw [controlledBuyIntensity_apply]; simp

/-- Boundary vanishing of `controlledSellIntensity` at `i = 2 * P.reserveGrid.halfLen`. -/
theorem controlledSellIntensity_last (P Q : DexPool) (s ζ p : ℝ) (j : Q.NodeIdx) :
    controlledSellIntensity P Q s ζ p ⟨2 * P.reserveGrid.halfLen, Nat.lt_succ_self _⟩ j = 0 := by
  rw [controlledSellIntensity_apply]; simp

/-- Monopoly reduction of the buy arrival intensity when `P.kappaComp = 0`. -/
theorem controlledBuyIntensity_kappaComp_zero (P Q : DexPool) (hk : P.kappaComp = 0)
    (s ζ m : ℝ) (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledBuyIntensity P Q s ζ m i j = if 0 < i.val then
      P.lamBuy * Real.exp (P.kappaOracle * ((s - ζ) - P.feeBuyRateAt i m) * P.buyDeltaAt i)
    else 0 := by
  rw [controlledBuyIntensity_apply, hk]; split_ifs <;> simp

/-- Monopoly reduction of the sell arrival intensity when `P.kappaComp = 0`. -/
theorem controlledSellIntensity_kappaComp_zero (P Q : DexPool) (hk : P.kappaComp = 0)
    (s ζ p : ℝ) (i : P.NodeIdx) (j : Q.NodeIdx) :
    controlledSellIntensity P Q s ζ p i j = if i.val < 2 * P.reserveGrid.halfLen then
      P.lamSell * Real.exp (P.kappaOracle * (P.feeSellRateAt i p - (s + ζ)) * P.sellDeltaAt i)
    else 0 := by
  rw [controlledSellIntensity_apply, hk]; split_ifs <;> simp

/-- Cumulative fee revenue collected by pool `P` over `(t, T]`. -/
@[expose] def cumFeeRevenue {Ω : Type*} (P : DexPool) (τBuy τSell : ℕ → Ω → ℝ)
    (yLeft : ℝ → Ω → P.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.jumpIntegralOn τBuy
    (fun u ω' ↦ feeBuy u ω' * P.buyRateAt (yLeft u ω') * P.buyDeltaAt (yLeft u ω')) t T ω +
  ProbabilityTheory.jumpIntegralOn τSell
    (fun u ω' ↦ feeSell u ω' * P.sellRateAt (yLeft u ω') * P.sellDeltaAt (yLeft u ω')) t T ω

/-- Definitional unfolding of `cumFeeRevenue`. -/
theorem cumFeeRevenue_def {Ω : Type*} (P : DexPool) (τBuy τSell : ℕ → Ω → ℝ)
    (yLeft : ℝ → Ω → P.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω =
      ProbabilityTheory.jumpIntegralOn τBuy
        (fun u ω' ↦ feeBuy u ω' * P.buyRateAt (yLeft u ω') * P.buyDeltaAt (yLeft u ω')) t T ω +
      ProbabilityTheory.jumpIntegralOn τSell
        (fun u ω' ↦ feeSell u ω' * P.sellRateAt (yLeft u ω') * P.sellDeltaAt (yLeft u ω'))
        t T ω := rfl

/-- Pointwise evaluation formula for `cumFeeRevenue`. -/
@[simp, grind =]
theorem cumFeeRevenue_apply {Ω : Type*} (P : DexPool) (τBuy τSell : ℕ → Ω → ℝ)
    (yLeft : ℝ → Ω → P.NodeIdx) (feeBuy feeSell : ℝ → Ω → ℝ) (t T : ℝ) (ω : Ω) :
    cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω =
      ProbabilityTheory.jumpIntegralOn τBuy
        (fun u ω' ↦ feeBuy u ω' * P.buyRateAt (yLeft u ω') * P.buyDeltaAt (yLeft u ω')) t T ω +
      ProbabilityTheory.jumpIntegralOn τSell
        (fun u ω' ↦ feeSell u ω' * P.sellRateAt (yLeft u ω') * P.sellDeltaAt (yLeft u ω'))
        t T ω := rfl

/-- Helper: adaptedness of `u ↦ fee u ω * g (yLeft u ω)` for discrete-valued `yLeft`. -/
theorem adapted_fee_mul_node {Ω : Type*} {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    (P : DexPool) {yLeft : ℝ → Ω → P.NodeIdx} (hyLeft : Adapted ℱ yLeft)
    {fee : ℝ → Ω → ℝ} (hfee : Adapted ℱ fee) (g : P.NodeIdx → ℝ) :
    Adapted ℱ (fun u ω ↦ fee u ω * g (yLeft u ω)) :=
  fun u ↦ (hfee u).mul (Measurable.of_discrete.comp (hyLeft u))

/-- Helper: uniform bound on `fee u ω * g (yLeft u ω)` over `P.NodeIdx`. -/
theorem bdd_fee_mul_node {Ω : Type*} (P : DexPool) (yLeft : ℝ → Ω → P.NodeIdx)
    {fee : ℝ → Ω → ℝ} (hfee : ∃ C : ℝ, ∀ u ω, |fee u ω| ≤ C) (g : P.NodeIdx → ℝ) :
    ∃ C' : ℝ, ∀ u ω, |fee u ω * g (yLeft u ω)| ≤ C' := by
  obtain ⟨C, hC⟩ := hfee
  refine ⟨max C 0 * ∑ i : P.NodeIdx, |g i|, fun u ω ↦ ?_⟩; rw [abs_mul]
  exact mul_le_mul ((hC u ω).trans (le_max_left C 0))
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j)) (Finset.mem_univ (yLeft u ω)))
    (abs_nonneg _) (le_max_right C 0)

/-- Helper: left-continuity of `s ↦ fee s ω * g (yLeft s ω)` on `(0, T]`. -/
theorem continuousWithinAt_fee_mul_node {Ω : Type*} (P : DexPool) {T : ℝ}
    {yLeft : ℝ → Ω → P.NodeIdx}
    (hyLeft : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ yLeft s ω) (Set.Iic u) u)
    {fee : ℝ → Ω → ℝ}
    (hfee : ∀ ω, ∀ u ∈ Set.Ioc 0 T, ContinuousWithinAt (fun s ↦ fee s ω) (Set.Iic u) u)
    (g : P.NodeIdx → ℝ) :
    ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s ↦ fee s ω * g (yLeft s ω)) (Set.Iic u) u :=
  fun ω u hu ↦ (hfee ω u hu).mul
    ((continuous_of_discreteTopology).continuousAt.comp_continuousWithinAt (hyLeft ω u hu))

/-- Martingale compensator expectation identity for `cumFeeRevenue`. -/
theorem integral_cumFeeRevenue_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (P : DexPool) {τBuy τSell : ℕ → Ω → ℝ} {rBuy rSell : ℝ → Ω → ℝ}
    {yLeft : ℝ → Ω → P.NodeIdx} {feeBuy feeSell : ℝ → Ω → ℝ} {t T : ℝ}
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
    (hfeeBuy_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s ↦ feeBuy s ω) (Set.Iic u) u)
    (hfeeSell_lc : ∀ ω, ∀ u ∈ Set.Ioc 0 T,
      ContinuousWithinAt (fun s ↦ feeSell s ω) (Set.Iic u) u)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    ∫ ω, cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω ∂μ =
      ∫ ω, (∫ u in Set.Ioc t T,
        (feeBuy u ω * P.buyRateAt (yLeft u ω) * P.buyDeltaAt (yLeft u ω)) * rBuy u ω +
        (feeSell u ω * P.sellRateAt (yLeft u ω) * P.sellDeltaAt (yLeft u ω)) * rSell u ω) ∂μ := by
  let gBuy : P.NodeIdx → ℝ := fun i ↦ P.buyRateAt i * P.buyDeltaAt i
  let gSell : P.NodeIdx → ℝ := fun i ↦ P.sellRateAt i * P.sellDeltaAt i
  let HBuy : ℝ → Ω → ℝ := fun u ω ↦ feeBuy u ω * gBuy (yLeft u ω)
  let HSell : ℝ → Ω → ℝ := fun u ω ↦ feeSell u ω * gSell (yLeft u ω)
  have hBuyProp := ProbabilityTheory.integrable_and_integral_jumpIntegralOn_eq_on_Ioc (H := HBuy)
    hτBuy_adap hτBuy_ord hrBuy (fun u _ ↦ adapted_fee_mul_node P hyLeft_adap hfeeBuy_adap gBuy u)
    (let ⟨C, hC⟩ := bdd_fee_mul_node P yLeft hfeeBuy_bdd gBuy; ⟨C, fun u _ ω ↦ hC u ω⟩)
    (fun ω u hu ↦ continuousWithinAt_fee_mul_node P hyLeft_lc hfeeBuy_lc gBuy ω u
      ⟨ht.trans_lt hu.1, hu.2⟩) ht htT
  have hSellProp := ProbabilityTheory.integrable_and_integral_jumpIntegralOn_eq_on_Ioc (H := HSell)
    hτSell_adap hτSell_ord hrSell
    (fun u _ ↦ adapted_fee_mul_node P hyLeft_adap hfeeSell_adap gSell u)
    (let ⟨C, hC⟩ := bdd_fee_mul_node P yLeft hfeeSell_bdd gSell; ⟨C, fun u _ ω ↦ hC u ω⟩)
    (fun ω u hu ↦ continuousWithinAt_fee_mul_node P hyLeft_lc hfeeSell_lc gSell ω u
      ⟨ht.trans_lt hu.1, hu.2⟩) ht htT
  have hL : (fun ω ↦ cumFeeRevenue P τBuy τSell yLeft feeBuy feeSell t T ω) =
      fun ω ↦ ProbabilityTheory.jumpIntegralOn τBuy HBuy t T ω +
        ProbabilityTheory.jumpIntegralOn τSell HSell t T ω := by
    ext ω; simp only [cumFeeRevenue_apply, HBuy, HSell, gBuy, gSell, mul_assoc]
  rw [hL, integral_add hBuyProp.1 hSellProp.1, hBuyProp.2.2.2, hSellProp.2.2.2,
    ← integral_add hBuyProp.2.1 hSellProp.2.1]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only; rw [← integral_add (hBuyProp.2.2.1 ω) (hSellProp.2.2.1 ω)]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
  dsimp only [HBuy, HSell, gBuy, gSell]; ring

end IntensitiesAndCash

end Papers.arxiv_2603_09669

end
