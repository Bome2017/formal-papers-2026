module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustín Muñoz González,
   "Complex Markets and Mean Field Games: Beyond Basic Models", arXiv:2603.17539 (v1),
   https://arxiv.org/abs/2603.17539. Original paper copyright (c) 2026 Agustín Muñoz González,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, derivations, and statements translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrageur Optimization and No-Arbitrage Conditions in a Constant-Product AMM

This module formalizes the arbitrageur model in a constant-product automated market maker (AMM)
with proportional pool fee $\tau$ ($\phi = 1 - \tau$), pool reserves $(R_\alpha, R_\beta)$,
constant-product invariant $k = R_\alpha R_\beta$, internal pool spot price
$m_u = R_\beta / R_\alpha$, and external reference market price $m_p$.

1. **Marginal round-trip arbitrage and no-arbitrage bounds**:
   We formalize the marginal USDT-to-ETH-to-USDT round-trip proceeds
   (`Papers.«arxiv-2603.17539».arbMarginalEthOut`,
   `Papers.«arxiv-2603.17539».arbMarginalUsdtProceeds`), the
   symmetric ETH-first marginal round-trip (`Papers.«arxiv-2603.17539».arbMarginalEthProceeds`), the
   linearized no-arbitrage band $(1 - \tau) m_p \le m_u \le (1 + \tau) m_p$
   (`Papers.«arxiv-2603.17539».IsLinearizedNoArbitrage`), and the exact multiplicative no-arbitrage
   band
   $(1 - \tau) m_p \le m_u$ and $(1 - \tau) m_u \le m_p$
   (`Papers.«arxiv-2603.17539».IsExactNoArbitrage`).
   We prove that the linearized condition implies the exact condition whenever $\tau \le 1$ and
   $0 \le m_p$, coincides with $m_u = m_p$ at $\tau = 0$, and is strictly stronger than the exact
   multiplicative condition for every $\tau \in (0, 1)$ and $m_p > 0$.

2. **Constrained and convex-reduced arbitrageur optimization**:
   We formalize the two-variable constant-product arbitrage problem
   (`Papers.«arxiv-2603.17539».arbObjective`, `Papers.«arxiv-2603.17539».IsArbConstraint`),
   automatic strict
   reserve preservation $\Delta_\alpha < R_\alpha$
   (`Papers.«arxiv-2603.17539».IsArbConstraint.lt_reserve`),
   elimination of $\Delta_\beta$ via `Papers.«arxiv-2603.17539».arbRequiredInput`, exact
   equivalence with
   the one-variable problem on $[0, R_\alpha)$
   (`Papers.«arxiv-2603.17539».isArbConstraint_iff_eq_arbRequiredInput`), strict convexity of
   `Papers.«arxiv-2603.17539».arbRequiredInput`, and strict concavity of the reduced objective
   `Papers.«arxiv-2603.17539».arbReducedObjective` on $[0, R_\alpha)$.

3. **Closed-form optimal arbitrage trade and zero-trade regime**:
   We formalize the Angeris et al. stationary pair (`Papers.«arxiv-2603.17539».arbOptAlpha`,
   `Papers.«arxiv-2603.17539».arbOptBeta`), prove that nonnegativity and feasibility hold if and
   only if
   $m_u \le \phi m_p$ (`Papers.«arxiv-2603.17539».arbOpt_nonneg_iff`,
   `Papers.«arxiv-2603.17539».isArbConstraint_arbOpt_iff`), establish unique global optimality on
   both the
   reduced domain $[0, R_\alpha)$ and the full constrained set via an exact completing-the-square
   identity (`Papers.«arxiv-2603.17539».arbReducedObjective_sub_eq_sq`,
   `Papers.«arxiv-2603.17539».arbOptAlpha_mem_Ico_and_reduced_optimal`,
   `Papers.«arxiv-2603.17539».isArbConstraint_arbOpt_and_optimal`), compute the closed-form optimal
   profit
   and post-trade marginal price $\phi m_p$, and prove that in the opposite regime
   $\phi m_p \le m_u$ the zero trade $(0, 0)$ is the unique feasible global maximizer while
   $(\Delta_\alpha^*, \Delta_\beta^*)$ has strictly negative components whenever $\phi m_p < m_u$.

## Main declarations

* `Papers.«arxiv-2603.17539».arbMarginalEthOut`,
  `Papers.«arxiv-2603.17539».arbMarginalUsdtProceeds`,
  `Papers.«arxiv-2603.17539».arbMarginalEthProceeds`: marginal round-trip outputs and proceeds.
* `Papers.«arxiv-2603.17539».arbMarginalEthOut_mul_eq`,
  `Papers.«arxiv-2603.17539».arbMarginalUsdtProceeds_gt_iff`,
  `Papers.«arxiv-2603.17539».arbMarginalEthProceeds_gt_iff`,
  `Papers.«arxiv-2603.17539».arbMarginalEthProceeds_gt_iff_div`: marginal profitability
  characterizations.
* `Papers.«arxiv-2603.17539».IsLinearizedNoArbitrage`,
  `Papers.«arxiv-2603.17539».IsExactNoArbitrage`,
  `Papers.«arxiv-2603.17539».IsLinearizedNoArbitrage.isExactNoArbitrage`,
  `Papers.«arxiv-2603.17539».isLinearizedNoArbitrage_zero_iff`,
  `Papers.«arxiv-2603.17539».exists_exact_not_linearized_noArbitrage`: linearized and exact
  no-arbitrage
  predicates and their comparison.
* `Papers.«arxiv-2603.17539».arbObjective`, `Papers.«arxiv-2603.17539».IsArbConstraint`,
  `Papers.«arxiv-2603.17539».IsArbConstraint.lt_reserve`,
  `Papers.«arxiv-2603.17539».arbRequiredInput`,
  `Papers.«arxiv-2603.17539».isArbConstraint_iff_eq_arbRequiredInput`: two-variable and one-variable
  arbitrage optimization formulations and their equivalence.
* `Papers.«arxiv-2603.17539».strictConvexOn_arbRequiredInput`,
  `Papers.«arxiv-2603.17539».arbReducedObjective`,
  `Papers.«arxiv-2603.17539».strictConcaveOn_arbReducedObjective`: strict convexity of required
  input and
  strict concavity of the reduced objective on $[0, R_\alpha)$.
* `Papers.«arxiv-2603.17539».arbOptAlpha`, `Papers.«arxiv-2603.17539».arbOptBeta`,
  `Papers.«arxiv-2603.17539».arbOpt_nonneg_iff`,
  `Papers.«arxiv-2603.17539».isArbConstraint_arbOpt_iff`,
  `Papers.«arxiv-2603.17539».arbOptAlpha_mem_Ico_and_reduced_optimal`,
  `Papers.«arxiv-2603.17539».isArbConstraint_arbOpt_and_optimal`,
  `Papers.«arxiv-2603.17539».arbObjective_arbOpt`,
  `Papers.«arxiv-2603.17539».arbPostTradePrice_arbOpt`:
  closed-form optimal arbitrage trade, feasibility equivalence, unique optimality, optimal profit,
  and post-trade pool price.
* `Papers.«arxiv-2603.17539».arbObjective_nonpos_of_le_poolPrice`,
  `Papers.«arxiv-2603.17539».arbObjective_eq_zero_iff_of_le_poolPrice`,
  `Papers.«arxiv-2603.17539».arbOpt_lt_zero_and_not_constraint_of_lt_poolPrice`,
  `Papers.«arxiv-2603.17539».exists_infeasible_arbOpt_of_le_poolPrice`: unique optimality of zero
  trade
  when $\phi m_p \le m_u$ and strict infeasibility of the unconstrained stationary formula when
  $\phi m_p < m_u$.

## Source correspondence

Corresponds to `Parts/Agents/Arbitrageur.tex` (`arXiv:2603.17539v1`,
Section 2.3.1):
* `\label{Pool 3: Condicion de no arbitraje}`: `Papers.«arxiv-2603.17539».arbMarginalEthOut`,
  `Papers.«arxiv-2603.17539».arbMarginalUsdtProceeds`,
  `Papers.«arxiv-2603.17539».arbMarginalUsdtProceeds_gt_iff`,
  `Papers.«arxiv-2603.17539».arbMarginalEthProceeds`,
  `Papers.«arxiv-2603.17539».IsLinearizedNoArbitrage`,
  `Papers.«arxiv-2603.17539».IsExactNoArbitrage`,
  `Papers.«arxiv-2603.17539».IsLinearizedNoArbitrage.isExactNoArbitrage`,
  `Papers.«arxiv-2603.17539».exists_exact_not_linearized_noArbitrage`.
* `\label{Pool 3: Arbitrator: Problema de optimizacion}`: `Papers.«arxiv-2603.17539».arbObjective`,
  `Papers.«arxiv-2603.17539».IsArbConstraint`,
  `Papers.«arxiv-2603.17539».IsArbConstraint.lt_reserve`.
* `\label{Pool 3: Arbitrator: Problema de optimizacion convexo}`:
  `Papers.«arxiv-2603.17539».arbRequiredInput`,
  `Papers.«arxiv-2603.17539».isArbConstraint_iff_eq_arbRequiredInput`,
  `Papers.«arxiv-2603.17539».strictConvexOn_arbRequiredInput`,
  `Papers.«arxiv-2603.17539».arbReducedObjective`,
  `Papers.«arxiv-2603.17539».strictConcaveOn_arbReducedObjective`.
* `\label{Pool 3: solucion optima arbitrador}`: `Papers.«arxiv-2603.17539».arbOptAlpha`,
  `Papers.«arxiv-2603.17539».arbOptBeta`, `Papers.«arxiv-2603.17539».arbOpt_nonneg_iff`,
  `Papers.«arxiv-2603.17539».isArbConstraint_arbOpt_and_optimal`,
  `Papers.«arxiv-2603.17539».arbObjective_arbOpt`,
  `Papers.«arxiv-2603.17539».arbPostTradePrice_arbOpt`,
  `Papers.«arxiv-2603.17539».arbObjective_nonpos_of_le_poolPrice`,
  `Papers.«arxiv-2603.17539».arbObjective_eq_zero_iff_of_le_poolPrice`,
  `Papers.«arxiv-2603.17539».arbOpt_lt_zero_and_not_constraint_of_lt_poolPrice`.

## Formalization notes

1. In `Parts/Agents/Arbitrageur.tex`, lines 19--23 (`\label{Pool 3: Condicion de no arbitraje}`,
   `arXiv:2603.17539v1`), starting from ETH instead of USDT is stated to yield the upper bound
   $m_u \le (1 + \tau) m_p$, giving the linearized band $(1 - \tau) m_p \le m_u \le (1 + \tau) m_p$
   (`IsLinearizedNoArbitrage`). Under exact round-trip ETH-first proceeds
   $(1 - \tau)\Delta_\alpha m_u / m_p$, the exact upper no-arbitrage bound is
   $(1 - \tau) m_u \le m_p$, i.e. $m_u \le m_p / (1 - \tau)$ (`IsExactNoArbitrage`,
   `Papers.«arxiv-2603.17539».isExactNoArbitrage_iff_marginal_le`), which is strictly weaker than
   $m_u \le (1 + \tau) m_p$ for all $\tau \in (0, 1)$ and $m_p > 0$ (witnessed concretely by
   `Papers.«arxiv-2603.17539».exists_exact_not_linearized_noArbitrage`).
2. In `Parts/Agents/Arbitrageur.tex`, line 59 (`arXiv:2603.17539v1`, immediately following
   `\label{Pool 3: solucion optima arbitrador}`), the prose side condition attached to the
   closed-form solution $(\Delta_\alpha^*, \Delta_\beta^*)$ is written as $\phi m_p \le m_u$ (where
   $m_u = R_\beta / R_\alpha$ and $k = R_\alpha R_\beta$). The inequality direction is reversed
   relative to the marginal profitability condition $(1 - \tau) m_p > m_u$ derived in lines 13--17
   of the same subsection (and Angeris et al., 2019): nonnegativity $0 \le \Delta_\alpha^*$ and
   $0 \le \Delta_\beta^*$ (hence feasibility in the constrained problem) holds if and only if
   $m_u \le \phi m_p$ (`Papers.«arxiv-2603.17539».arbOpt_nonneg_iff`,
   `Papers.«arxiv-2603.17539».isArbConstraint_arbOpt_iff`). Whenever $\phi m_p < m_u$, both
   $\Delta_\alpha^* < 0$ and $\Delta_\beta^* < 0$
   (`Papers.«arxiv-2603.17539».arbOpt_lt_zero_and_not_constraint_of_lt_poolPrice`, witnessed on
   concrete positive reserves and prices by
   `Papers.«arxiv-2603.17539».exists_infeasible_arbOpt_of_le_poolPrice`), and across the entire
   regime $\phi m_p \le m_u$ the zero trade $(0, 0)$ is the unique global maximizer on the feasible
   set (`Papers.«arxiv-2603.17539».arbObjective_nonpos_of_le_poolPrice`,
   `Papers.«arxiv-2603.17539».arbObjective_eq_zero_iff_of_le_poolPrice`).
-/

@[expose] public section
noncomputable section

open Real Set

namespace Papers.arxiv_2603_17539

/-! ### 1. Marginal round-trip arbitrage and no-arbitrage conditions -/

section MarginalNoArbitrage

/-- Marginal ETH output $\phi \Delta_\beta / m_u$ obtained by exchanging $\Delta_\beta$ units of
USDT in a pool with fee-retention factor $\phi$ and internal spot price $m_u$. -/
def arbMarginalEthOut (φ Δβ mu : ℝ) : ℝ :=
  φ * Δβ / mu

theorem arbMarginalEthOut_def (φ Δβ mu : ℝ) :
    arbMarginalEthOut φ Δβ mu = φ * Δβ / mu :=
  rfl

@[simp, grind =]
theorem arbMarginalEthOut_zero_left (Δβ mu : ℝ) :
    arbMarginalEthOut 0 Δβ mu = 0 := by
  simp [arbMarginalEthOut]

@[simp, grind =]
theorem arbMarginalEthOut_zero_mid (φ mu : ℝ) :
    arbMarginalEthOut φ 0 mu = 0 := by
  simp [arbMarginalEthOut]

@[simp, grind =]
theorem arbMarginalEthOut_zero_right (φ Δβ : ℝ) :
    arbMarginalEthOut φ Δβ 0 = 0 := by
  simp [arbMarginalEthOut]

/-- Marginal USDT proceeds $\phi \Delta_\beta (m_p / m_u)$ from swapping $\Delta_\beta$ USDT for
ETH in the pool at spot price $m_u$ (with fee factor $\phi$) and selling the resulting ETH on the
external market at price $m_p$. -/
def arbMarginalUsdtProceeds (φ Δβ mp mu : ℝ) : ℝ :=
  φ * Δβ * (mp / mu)

theorem arbMarginalUsdtProceeds_def (φ Δβ mp mu : ℝ) :
    arbMarginalUsdtProceeds φ Δβ mp mu = φ * Δβ * (mp / mu) :=
  rfl

@[simp, grind =]
theorem arbMarginalUsdtProceeds_zero_left (Δβ mp mu : ℝ) :
    arbMarginalUsdtProceeds 0 Δβ mp mu = 0 := by
  simp [arbMarginalUsdtProceeds]

@[simp, grind =]
theorem arbMarginalUsdtProceeds_zero_mid (φ mp mu : ℝ) :
    arbMarginalUsdtProceeds φ 0 mp mu = 0 := by
  simp [arbMarginalUsdtProceeds]

/-- Selling the marginal ETH output `arbMarginalEthOut φ Δβ mu` at external price $m_p$ yields the
marginal USDT proceeds `arbMarginalUsdtProceeds φ Δβ mp mu`. -/
theorem arbMarginalEthOut_mul_eq (φ Δβ mp mu : ℝ) :
    arbMarginalEthOut φ Δβ mu * mp = arbMarginalUsdtProceeds φ Δβ mp mu := by
  rw [arbMarginalEthOut_def, arbMarginalUsdtProceeds_def]
  ring

/-- For $\Delta_\beta > 0$, the marginal USDT-first round-trip trade is strictly profitable if and
only if $\phi (m_p / m_u) > 1$. -/
theorem arbMarginalUsdtProceeds_gt_iff_ratio {φ Δβ mp mu : ℝ} (hΔβ : 0 < Δβ) :
    arbMarginalUsdtProceeds φ Δβ mp mu > Δβ ↔ φ * (mp / mu) > 1 := by
  rw [arbMarginalUsdtProceeds_def]
  constructor <;> intro h <;> nlinarith

/-- For $\Delta_\beta > 0$ and pool spot price $m_u > 0$, the marginal USDT-first round-trip trade
with fee $\tau$ ($\phi = 1 - \tau$) is strictly profitable if and only if $(1 - \tau) m_p > m_u$. -/
theorem arbMarginalUsdtProceeds_gt_iff {τ Δβ mp mu : ℝ} (hΔβ : 0 < Δβ) (hmu : 0 < mu) :
    arbMarginalUsdtProceeds (1 - τ) Δβ mp mu > Δβ ↔ (1 - τ) * mp > mu := by
  rw [arbMarginalUsdtProceeds_gt_iff_ratio hΔβ, ← mul_div_assoc, gt_iff_lt, gt_iff_lt,
    one_lt_div hmu]

/-- Symmetric marginal ETH proceeds $\phi \Delta_\alpha (m_u / m_p)$ from swapping $\Delta_\alpha$
ETH for USDT in the pool at spot price $m_u$ (with fee factor $\phi$) and repurchasing ETH on the
external market at price $m_p$. -/
def arbMarginalEthProceeds (φ Δα mp mu : ℝ) : ℝ :=
  φ * Δα * (mu / mp)

theorem arbMarginalEthProceeds_def (φ Δα mp mu : ℝ) :
    arbMarginalEthProceeds φ Δα mp mu = φ * Δα * (mu / mp) :=
  rfl

@[simp, grind =]
theorem arbMarginalEthProceeds_zero_left (Δα mp mu : ℝ) :
    arbMarginalEthProceeds 0 Δα mp mu = 0 := by
  simp [arbMarginalEthProceeds]

@[simp, grind =]
theorem arbMarginalEthProceeds_zero_mid (φ mp mu : ℝ) :
    arbMarginalEthProceeds φ 0 mp mu = 0 := by
  simp [arbMarginalEthProceeds]

/-- For $\Delta_\alpha > 0$ and external price $m_p > 0$, the symmetric ETH-first marginal
round-trip trade with fee $\tau$ is strictly profitable if and only if $(1 - \tau) m_u > m_p$. -/
theorem arbMarginalEthProceeds_gt_iff {τ Δα mp mu : ℝ} (hΔα : 0 < Δα) (hmp : 0 < mp) :
    arbMarginalEthProceeds (1 - τ) Δα mp mu > Δα ↔ (1 - τ) * mu > mp := by
  rw [arbMarginalEthProceeds_def]
  have h_ratio : (1 - τ) * Δα * (mu / mp) > Δα ↔ (1 - τ) * (mu / mp) > 1 := by
    constructor <;> intro h <;> nlinarith
  rw [h_ratio, ← mul_div_assoc, gt_iff_lt, gt_iff_lt, one_lt_div hmp]

/-- For $\Delta_\alpha > 0$, $m_p > 0$, and fee $\tau < 1$, the symmetric ETH-first marginal
round-trip trade is strictly profitable if and only if $m_u > m_p / (1 - \tau)$. -/
theorem arbMarginalEthProceeds_gt_iff_div {τ Δα mp mu : ℝ}
    (hΔα : 0 < Δα) (hmp : 0 < mp) (hτ : τ < 1) :
    arbMarginalEthProceeds (1 - τ) Δα mp mu > Δα ↔ mu > mp / (1 - τ) := by
  rw [arbMarginalEthProceeds_gt_iff hΔα hmp, gt_iff_lt, gt_iff_lt,
    div_lt_iff₀' (sub_pos.mpr hτ)]

/-- The linearized symmetric no-arbitrage band $(1 - \tau) m_p \le m_u \le (1 + \tau) m_p$
around the external market price $m_p$. -/
def IsLinearizedNoArbitrage (τ mp mu : ℝ) : Prop :=
  (1 - τ) * mp ≤ mu ∧ mu ≤ (1 + τ) * mp

@[simp, grind =]
theorem isLinearizedNoArbitrage_iff {τ mp mu : ℝ} :
    IsLinearizedNoArbitrage τ mp mu ↔ (1 - τ) * mp ≤ mu ∧ mu ≤ (1 + τ) * mp :=
  Iff.rfl

/-- The exact multiplicative marginal no-arbitrage band $(1 - \tau) m_p \le m_u$ and
$(1 - \tau) m_u \le m_p$ ruling out profitable marginal round-trips in either direction. -/
def IsExactNoArbitrage (τ mp mu : ℝ) : Prop :=
  (1 - τ) * mp ≤ mu ∧ (1 - τ) * mu ≤ mp

@[simp, grind =]
theorem isExactNoArbitrage_iff {τ mp mu : ℝ} :
    IsExactNoArbitrage τ mp mu ↔ (1 - τ) * mp ≤ mu ∧ (1 - τ) * mu ≤ mp :=
  Iff.rfl

/-- For $\Delta_\alpha > 0$, $\Delta_\beta > 0$, $m_p > 0$, and $m_u > 0$, `IsExactNoArbitrage`
holds if and only if neither the USDT-first nor the ETH-first marginal round-trip is strictly
profitable. -/
theorem isExactNoArbitrage_iff_marginal_le {τ Δα Δβ mp mu : ℝ}
    (hΔα : 0 < Δα) (hΔβ : 0 < Δβ) (hmp : 0 < mp) (hmu : 0 < mu) :
    IsExactNoArbitrage τ mp mu ↔
      arbMarginalUsdtProceeds (1 - τ) Δβ mp mu ≤ Δβ ∧
        arbMarginalEthProceeds (1 - τ) Δα mp mu ≤ Δα := by
  simp only [isExactNoArbitrage_iff, ← not_lt, ← gt_iff_lt,
    arbMarginalUsdtProceeds_gt_iff hΔβ hmu, arbMarginalEthProceeds_gt_iff hΔα hmp]

/-- Whenever $\tau \le 1$ and $0 \le m_p$, the linearized no-arbitrage band
$(1 - \tau) m_p \le m_u \le (1 + \tau) m_p$ implies the exact multiplicative no-arbitrage band
$(1 - \tau) m_p \le m_u$ and $(1 - \tau) m_u \le m_p$, since
$(1 - \tau)(1 + \tau) = 1 - \tau^2 \le 1$. -/
theorem IsLinearizedNoArbitrage.isExactNoArbitrage {τ mp mu : ℝ}
    (h : IsLinearizedNoArbitrage τ mp mu) (hτ : τ ≤ 1) (hmp : 0 ≤ mp) :
    IsExactNoArbitrage τ mp mu := by
  refine ⟨h.1, ?_⟩
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ
  have h2 : (1 - τ) * mu ≤ (1 - τ) * ((1 + τ) * mp) :=
    mul_le_mul_of_nonneg_left h.2 h1
  have h3 : 0 ≤ τ ^ 2 * mp := mul_nonneg (sq_nonneg τ) hmp
  linarith [show (1 - τ) * ((1 + τ) * mp) = mp - τ ^ 2 * mp by ring]

/-- At zero pool fee ($\tau = 0$), the linearized no-arbitrage band collapses to equality of pool
and external prices $m_u = m_p$. -/
@[grind =]
theorem isLinearizedNoArbitrage_zero_iff {mp mu : ℝ} :
    IsLinearizedNoArbitrage 0 mp mu ↔ mu = mp := by
  simp only [isLinearizedNoArbitrage_iff, sub_zero, add_zero, one_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- At zero pool fee ($\tau = 0$), the exact no-arbitrage band likewise collapses to $m_u = m_p$. -/
@[grind =]
theorem isExactNoArbitrage_zero_iff {mp mu : ℝ} :
    IsExactNoArbitrage 0 mp mu ↔ mu = mp := by
  simp only [isExactNoArbitrage_iff, sub_zero, one_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- For every strictly positive fee $\tau \in (0, 1)$ and external price $m_p > 0$, the exact
no-arbitrage band is strictly wider on the upper side than the linearized approximation
$(1 + \tau) m_p < m_p / (1 - \tau)$: there exists a pool price $m_u > 0$ satisfying
`IsExactNoArbitrage τ mp mu` while violating `IsLinearizedNoArbitrage τ mp mu`. -/
theorem exists_exact_not_linearized_noArbitrage {τ mp : ℝ}
    (hτ : τ ∈ Ioo 0 1) (hmp : 0 < mp) :
    ∃ mu > 0, IsExactNoArbitrage τ mp mu ∧ ¬IsLinearizedNoArbitrage τ mp mu := by
  have hτ0 : 0 < τ := hτ.1
  have hτ1 : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hgap : (1 + τ) * mp < mp / (1 - τ) := by
    rw [lt_div_iff₀' hτ1]
    have hsq : 0 < τ ^ 2 * mp := by positivity
    linarith [show (1 - τ) * ((1 + τ) * mp) = mp - τ ^ 2 * mp by ring]
  refine ⟨((1 + τ) * mp + mp / (1 - τ)) / 2, ?_, ?_, ?_⟩
  · have hpos : 0 < (1 + τ) * mp := by positivity
    linarith
  · rw [isExactNoArbitrage_iff]
    have hτmp : 0 < τ * mp := mul_pos hτ0 hmp
    refine ⟨by linarith, ?_⟩
    have hupper : ((1 + τ) * mp + mp / (1 - τ)) / 2 < mp / (1 - τ) := by linarith
    exact ((lt_div_iff₀' hτ1).mp hupper).le
  · rw [isLinearizedNoArbitrage_iff]
    intro ⟨_, hle⟩
    linarith

end MarginalNoArbitrage

/-! ### 2. Constrained and convex-reduced arbitrageur optimization -/

section OptimizationProblem

/-- The arbitrageur's net USDT profit objective $m_p \Delta_\alpha - \Delta_\beta$ when receiving
$\Delta_\alpha$ units of ETH from the pool in exchange for $\Delta_\beta$ units of USDT and
valuing ETH at the external market price $m_p$. -/
def arbObjective (mp Δα Δβ : ℝ) : ℝ :=
  mp * Δα - Δβ

theorem arbObjective_def (mp Δα Δβ : ℝ) :
    arbObjective mp Δα Δβ = mp * Δα - Δβ :=
  rfl

@[simp, grind =]
theorem arbObjective_zero_zero (mp : ℝ) :
    arbObjective mp 0 0 = 0 := by
  simp [arbObjective]

/-- Feasibility predicate for the arbitrageur's constant-product trade
$(\Delta_\alpha, \Delta_\beta)$: nonnegative trade amounts $\Delta_\alpha \ge 0$ and
$\Delta_\beta \ge 0$ satisfying $(R_\alpha - \Delta_\alpha)(R_\beta + \phi \Delta_\beta) = k$. -/
def IsArbConstraint (Rα Rβ φ k Δα Δβ : ℝ) : Prop :=
  0 ≤ Δα ∧ 0 ≤ Δβ ∧ (Rα - Δα) * (Rβ + φ * Δβ) = k

@[simp, grind =]
theorem isArbConstraint_iff {Rα Rβ φ k Δα Δβ : ℝ} :
    IsArbConstraint Rα Rβ φ k Δα Δβ ↔
      0 ≤ Δα ∧ 0 ≤ Δβ ∧ (Rα - Δα) * (Rβ + φ * Δβ) = k :=
  Iff.rfl

/-- The zero trade $(0, 0)$ satisfies `IsArbConstraint` whenever $k = R_\alpha R_\beta$. -/
theorem isArbConstraint_zero_zero (Rα Rβ φ : ℝ) :
    IsArbConstraint Rα Rβ φ (Rα * Rβ) 0 0 := by
  simp [IsArbConstraint]

/-- Any feasible constant-product arbitrage trade with $R_\beta > 0$, $\phi \ge 0$, and $k > 0$
strictly preserves positive ETH reserves, i.e., $\Delta_\alpha < R_\alpha$. -/
theorem IsArbConstraint.lt_reserve {Rα Rβ φ k Δα Δβ : ℝ}
    (h : IsArbConstraint Rα Rβ φ k Δα Δβ) (hRβ : 0 < Rβ) (hφ : 0 ≤ φ) (hk : 0 < k) :
    Δα < Rα := by
  have hβ_pos : 0 < Rβ + φ * Δβ := add_pos_of_pos_of_nonneg hRβ (mul_nonneg hφ h.2.1)
  have hprod : 0 < (Rα - Δα) * (Rβ + φ * Δβ) := hk.trans_eq h.2.2.symm
  have hsub : 0 < Rα - Δα := pos_of_mul_pos_left hprod hβ_pos.le
  linarith

/-- Required USDT input $\phi^{-1} (k / (R_\alpha - \Delta_\alpha) - R_\beta)$ needed to withdraw
$\Delta_\alpha$ units of ETH from a constant-product pool with invariant $k$ and fee-retention
factor $\phi$. -/
def arbRequiredInput (Rα Rβ φ k Δα : ℝ) : ℝ :=
  φ⁻¹ * (k / (Rα - Δα) - Rβ)

theorem arbRequiredInput_def (Rα Rβ φ k Δα : ℝ) :
    arbRequiredInput Rα Rβ φ k Δα = φ⁻¹ * (k / (Rα - Δα) - Rβ) :=
  rfl

@[simp, grind =]
theorem arbRequiredInput_zero_of_ne_zero {Rα Rβ φ : ℝ} (hRα : Rα ≠ 0) :
    arbRequiredInput Rα Rβ φ (Rα * Rβ) 0 = 0 := by
  simp [arbRequiredInput, hRα]

/-- Every feasible constant-product trade $(\Delta_\alpha, \Delta_\beta)$ with $R_\beta > 0$,
$\phi > 0$, and $k > 0$ determines $\Delta_\beta$ as `arbRequiredInput Rα Rβ φ k Δα`. -/
theorem IsArbConstraint.eq_arbRequiredInput {Rα Rβ φ k Δα Δβ : ℝ}
    (h : IsArbConstraint Rα Rβ φ k Δα Δβ) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hk : 0 < k) :
    Δβ = arbRequiredInput Rα Rβ φ k Δα := by
  have hlt : Δα < Rα := h.lt_reserve hRβ hφ.le hk
  have hsub : Rα - Δα ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hφ_ne : φ ≠ 0 := hφ.ne'
  have hdiv : Rβ + φ * Δβ = k / (Rα - Δα) := by
    rw [eq_div_iff hsub, mul_comm, h.2.2]
  rw [arbRequiredInput_def]
  calc
    Δβ = φ⁻¹ * (φ * Δβ) := by rw [inv_mul_cancel_left₀ hφ_ne]
    _ = φ⁻¹ * (k / (Rα - Δα) - Rβ) := by congr 1; linarith

/-- On $[0, R_\alpha)$ with $k = R_\alpha R_\beta$, $R_\beta \ge 0$, and $\phi \ge 0$, the required
USDT input `arbRequiredInput` is automatically nonnegative. -/
theorem arbRequiredInput_nonneg {Rα Rβ φ k Δα : ℝ}
    (hRβ : 0 ≤ Rβ) (hφ : 0 ≤ φ) (hk : k = Rα * Rβ) (hΔα : Δα ∈ Ico 0 Rα) :
    0 ≤ arbRequiredInput Rα Rβ φ k Δα := by
  have h0 : 0 ≤ Δα := hΔα.1
  have hsub : 0 < Rα - Δα := sub_pos.mpr hΔα.2
  rw [arbRequiredInput_def, hk]
  have hrewrite : Rα * Rβ / (Rα - Δα) - Rβ = Rβ * Δα / (Rα - Δα) := by
    field_simp [hsub.ne']
    ring
  rw [hrewrite]
  positivity

/-- For $R_\alpha > 0$, $R_\beta > 0$, $\phi > 0$, and $k = R_\alpha R_\beta$, the two-variable
constraint `IsArbConstraint Rα Rβ φ k Δα Δβ` is equivalent to $\Delta_\alpha \in [0, R_\alpha)$
together with $\Delta_\beta = \mathrm{arbRequiredInput}(R_\alpha, R_\beta, \phi, k, \Delta_\alpha)$
on the pool domain. -/
theorem isArbConstraint_iff_eq_arbRequiredInput {Rα Rβ φ k Δα Δβ : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hk : k = Rα * Rβ) :
    IsArbConstraint Rα Rβ φ k Δα Δβ ↔
      Δα ∈ Ico 0 Rα ∧ Δβ = arbRequiredInput Rα Rβ φ k Δα := by
  have hk_pos : 0 < k := by rw [hk]; positivity
  constructor
  · intro h
    exact ⟨⟨h.1, h.lt_reserve hRβ hφ.le hk_pos⟩, h.eq_arbRequiredInput hRβ hφ hk_pos⟩
  · rintro ⟨hΔα, rfl⟩
    refine ⟨hΔα.1, arbRequiredInput_nonneg hRβ.le hφ.le hk hΔα, ?_⟩
    have hsub : Rα - Δα ≠ 0 := (sub_pos.mpr hΔα.2).ne'
    have hφ_ne : φ ≠ 0 := hφ.ne'
    rw [arbRequiredInput_def]
    field_simp [hsub, hφ_ne]
    ring

/-- For $\phi > 0$ and $k > 0$, the required USDT input `arbRequiredInput Rα Rβ φ k` is strictly
convex on $[0, R_\alpha)$. -/
theorem strictConvexOn_arbRequiredInput (Rα Rβ : ℝ) {φ k : ℝ} (hφ : 0 < φ) (hk : 0 < k) :
    StrictConvexOn ℝ (Ico 0 Rα) (arbRequiredInput Rα Rβ φ k) := by
  refine ⟨convex_Ico 0 Rα, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  simp only [smul_eq_mul, arbRequiredInput_def]
  have hu : 0 < Rα - x := sub_pos.mpr hx.2
  have hv : 0 < Rα - y := sub_pos.mpr hy.2
  have huv : (Rα - x) - (Rα - y) ≠ 0 := by
    rw [sub_sub_sub_cancel_left]
    exact sub_ne_zero.mpr hxy.symm
  have hw_eq : Rα - (a * x + b * y) = a * (Rα - x) + b * (Rα - y) := by
    calc
      Rα - (a * x + b * y) = (a + b) * Rα - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (Rα - x) + b * (Rα - y) := by ring
  rw [hw_eq]
  generalize Rα - x = u at hu huv ⊢
  generalize Rα - y = v at hv huv ⊢
  have hw : 0 < a * u + b * v := by positivity
  have hinv : 1 / (a * u + b * v) < a * (1 / u) + b * (1 / v) := by
    have hdiff_inv :
        a * (1 / u) + b * (1 / v) - 1 / (a * u + b * v) =
          a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by
      have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
      field_simp [hu.ne', hv.ne', hw.ne']
      linear_combination u * v * h1
    have hsq : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero huv
    have hpos : 0 < a * b * (u - v) ^ 2 / (u * v * (a * u + b * v)) := by positivity
    linarith
  have hcoeff : 0 < φ⁻¹ * k := by positivity
  have hscaled :
      (φ⁻¹ * k) * (1 / (a * u + b * v)) < (φ⁻¹ * k) * (a * (1 / u) + b * (1 / v)) :=
    mul_lt_mul_of_pos_left hinv hcoeff
  have hRβ_eq : φ⁻¹ * Rβ = (a + b) * (φ⁻¹ * Rβ) := by rw [hab, one_mul]
  linarith [show φ⁻¹ * (k / (a * u + b * v) - Rβ) =
      (φ⁻¹ * k) * (1 / (a * u + b * v)) - φ⁻¹ * Rβ by ring,
    show a * (φ⁻¹ * (k / u - Rβ)) + b * (φ⁻¹ * (k / v - Rβ)) =
      (φ⁻¹ * k) * (a * (1 / u) + b * (1 / v)) - (a + b) * (φ⁻¹ * Rβ) by ring]

/-- One-variable reduced arbitrage objective
$m_p \Delta_\alpha - \phi^{-1}(k / (R_\alpha - \Delta_\alpha) - R_\beta)$ obtained by substituting
`arbRequiredInput` into `arbObjective`. -/
def arbReducedObjective (mp Rα Rβ φ k Δα : ℝ) : ℝ :=
  mp * Δα - arbRequiredInput Rα Rβ φ k Δα

theorem arbReducedObjective_def (mp Rα Rβ φ k Δα : ℝ) :
    arbReducedObjective mp Rα Rβ φ k Δα = mp * Δα - arbRequiredInput Rα Rβ φ k Δα :=
  rfl

/-- `arbReducedObjective` agrees with `arbObjective` evaluated at `arbRequiredInput`. -/
theorem arbReducedObjective_eq_arbObjective (mp Rα Rβ φ k Δα : ℝ) :
    arbReducedObjective mp Rα Rβ φ k Δα =
      arbObjective mp Δα (arbRequiredInput Rα Rβ φ k Δα) :=
  rfl

@[simp, grind =]
theorem arbReducedObjective_zero_of_ne_zero (mp : ℝ) {Rα Rβ φ : ℝ} (hRα : Rα ≠ 0) :
    arbReducedObjective mp Rα Rβ φ (Rα * Rβ) 0 = 0 := by
  simp [arbReducedObjective, hRα]

/-- For $\phi > 0$ and $k > 0$, the reduced objective `arbReducedObjective mp Rα Rβ φ k` is
strictly concave on $[0, R_\alpha)$. -/
theorem strictConcaveOn_arbReducedObjective (mp Rα Rβ : ℝ) {φ k : ℝ}
    (hφ : 0 < φ) (hk : 0 < k) :
    StrictConcaveOn ℝ (Ico 0 Rα) (arbReducedObjective mp Rα Rβ φ k) := by
  have hconv := strictConvexOn_arbRequiredInput Rα Rβ hφ hk
  refine ⟨convex_Ico 0 Rα, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hstrict := hconv.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul, arbReducedObjective_def] at hstrict ⊢
  linarith

end OptimizationProblem

/-! ### 3. Closed-form optimal arbitrage solution and zero-trade regime -/

section OptimalSolution

/-- Closed-form stationary ETH output $\Delta_\alpha^* = R_\alpha - \sqrt{k / (\phi m_p)}$ for the
constant-product arbitrage problem. -/
def arbOptAlpha (Rα φ mp k : ℝ) : ℝ :=
  Rα - √(k / (φ * mp))

theorem arbOptAlpha_def (Rα φ mp k : ℝ) :
    arbOptAlpha Rα φ mp k = Rα - √(k / (φ * mp)) :=
  rfl

/-- Closed-form stationary USDT input $\Delta_\beta^* = \phi^{-1}(\sqrt{\phi m_p k} - R_\beta)$ for
the constant-product arbitrage problem. -/
def arbOptBeta (Rβ φ mp k : ℝ) : ℝ :=
  φ⁻¹ * (√(φ * mp * k) - Rβ)

theorem arbOptBeta_def (Rβ φ mp k : ℝ) :
    arbOptBeta Rβ φ mp k = φ⁻¹ * (√(φ * mp * k) - Rβ) :=
  rfl

/-- When $\phi > 0$, $m_p > 0$, and $k > 0$, the stationary ETH trade `arbOptAlpha` strictly
preserves positive reserves ($\Delta_\alpha^* < R_\alpha$). -/
theorem arbOptAlpha_lt_reserve (Rα : ℝ) {φ mp k : ℝ}
    (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k) :
    arbOptAlpha Rα φ mp k < Rα := by
  rw [arbOptAlpha_def, sub_lt_self_iff]
  exact Real.sqrt_pos_of_pos (by positivity)

/-- Evaluating `arbRequiredInput` at `arbOptAlpha` yields `arbOptBeta` whenever $\phi > 0$,
$m_p > 0$, and $k > 0$. -/
theorem arbRequiredInput_arbOptAlpha (Rα Rβ : ℝ) {φ mp k : ℝ}
    (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k) :
    arbRequiredInput Rα Rβ φ k (arbOptAlpha Rα φ mp k) = arbOptBeta Rβ φ mp k := by
  rw [arbRequiredInput_def, arbOptAlpha_def, arbOptBeta_def, sub_sub_cancel]
  have hφmp : 0 < φ * mp := mul_pos hφ hmp
  have hquot : k / √(k / (φ * mp)) = √(φ * mp * k) := by
    rw [Real.sqrt_div hk.le, div_div_eq_mul_div]
    have hsqrt_k : 0 < √k := Real.sqrt_pos_of_pos hk
    rw [div_eq_iff hsqrt_k.ne']
    calc
      k * √(φ * mp) = (√k * √k) * √(φ * mp) := by rw [Real.mul_self_sqrt hk.le]
      _ = √(φ * mp * k) * √k := by rw [Real.sqrt_mul hφmp.le]; ring
  rw [hquot]

/-- For $R_\alpha > 0$, $\phi > 0$, $m_p > 0$, $k = R_\alpha R_\beta$, and pool price
$m_u = R_\beta / R_\alpha$, the closed-form ETH trade `arbOptAlpha` is nonnegative if and only if
$m_u \le \phi m_p$. -/
theorem arbOptAlpha_nonneg_iff {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hφ : 0 < φ) (hmp : 0 < mp) (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) :
    0 ≤ arbOptAlpha Rα φ mp k ↔ mu ≤ φ * mp := by
  have hφmp : 0 < φ * mp := mul_pos hφ hmp
  rw [arbOptAlpha_def, sub_nonneg, Real.sqrt_le_left hRα.le, div_le_iff₀ hφmp, hk, hmu,
    div_le_iff₀ hRα]
  constructor <;> intro h
  · exact le_of_mul_le_mul_right (by linarith) hRα
  · nlinarith

/-- For $R_\alpha > 0$, $R_\beta > 0$, $\phi > 0$, $k = R_\alpha R_\beta$, and pool price
$m_u = R_\beta / R_\alpha$, the closed-form USDT input `arbOptBeta` is nonnegative if and only if
$m_u \le \phi m_p$. -/
theorem arbOptBeta_nonneg_iff {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) :
    0 ≤ arbOptBeta Rβ φ mp k ↔ mu ≤ φ * mp := by
  rw [arbOptBeta_def, mul_nonneg_iff_of_pos_left (inv_pos.mpr hφ), sub_nonneg,
    Real.le_sqrt' hRβ, hk, hmu, div_le_iff₀ hRα]
  constructor <;> intro h
  · exact le_of_mul_le_mul_right (by linarith) hRβ
  · nlinarith

/-- Joint nonnegativity characterization for the stationary arbitrage pair: under positive reserves
$R_\alpha, R_\beta > 0$, fee factor $\phi > 0$, external price $m_p > 0$, $k = R_\alpha R_\beta$,
and $m_u = R_\beta / R_\alpha$, each of `0 ≤ arbOptAlpha` and `0 ≤ arbOptBeta` holds if and only
if $m_u \le \phi m_p$. -/
theorem arbOpt_nonneg_iff {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) :
    (0 ≤ arbOptAlpha Rα φ mp k ↔ mu ≤ φ * mp) ∧
      (0 ≤ arbOptBeta Rβ φ mp k ↔ mu ≤ φ * mp) :=
  ⟨arbOptAlpha_nonneg_iff hRα hφ hmp hk hmu, arbOptBeta_nonneg_iff hRα hRβ hφ hk hmu⟩

/-- For $R_\alpha > 0$, $R_\beta > 0$, $\phi > 0$, $m_p > 0$, $k = R_\alpha R_\beta$, and
$m_u = R_\beta / R_\alpha$, the closed-form pair `(arbOptAlpha, arbOptBeta)` satisfies
`IsArbConstraint` if and only if $m_u \le \phi m_p$. -/
theorem isArbConstraint_arbOpt_iff {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) :
    IsArbConstraint Rα Rβ φ k (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) ↔ mu ≤ φ * mp := by
  have hk_pos : 0 < k := by rw [hk]; positivity
  rw [isArbConstraint_iff_eq_arbRequiredInput hRα hRβ hφ hk,
    arbRequiredInput_arbOptAlpha Rα Rβ hφ hmp hk_pos]
  simp only [mem_Ico, arbOptAlpha_lt_reserve Rα hφ hmp hk_pos, and_true,
    arbOptAlpha_nonneg_iff hRα hφ hmp hk hmu]

/-- Whenever $m_u \le \phi m_p$ (with $R_\alpha, R_\beta, \phi, m_p > 0$, $k = R_\alpha R_\beta$,
and $m_u = R_\beta / R_\alpha$), `(arbOptAlpha, arbOptBeta)` is a feasible constant-product
arbitrage trade. -/
theorem isArbConstraint_arbOpt {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hmu_le : mu ≤ φ * mp) :
    IsArbConstraint Rα Rβ φ k (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) :=
  (isArbConstraint_arbOpt_iff hRα hRβ hφ hmp hk hmu).mpr hmu_le

private lemma mul_sqrt_div_eq {φ mp k : ℝ} (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 ≤ k) :
    mp * √(k / (φ * mp)) = φ⁻¹ * √(φ * mp * k) := by
  have hφmp : 0 < φ * mp := mul_pos hφ hmp
  have hsqrt_pos : 0 < √(φ * mp) := Real.sqrt_pos_of_pos hφmp
  rw [Real.sqrt_div hk, Real.sqrt_mul hφmp.le, mul_div_assoc', div_eq_iff hsqrt_pos.ne']
  calc
    mp * √k = φ⁻¹ * ((φ * mp) * √k) := by rw [mul_assoc φ mp, inv_mul_cancel_left₀ hφ.ne']
    _ = φ⁻¹ * ((√(φ * mp) * √(φ * mp)) * √k) := by rw [Real.mul_self_sqrt hφmp.le]
    _ = φ⁻¹ * (√(φ * mp) * √k) * √(φ * mp) := by ring

/-- Completing-the-square identity for the optimality gap of `arbReducedObjective`: for every
$\Delta_\alpha < R_\alpha$ (with $\phi > 0$, $m_p > 0$, $k > 0$), the gap below `arbOptAlpha`
equals $\phi^{-1}(\sqrt{\phi m_p x} - \sqrt{k / x})^2$ with $x = R_\alpha - \Delta_\alpha$. -/
theorem arbReducedObjective_sub_eq_sq (Rα Rβ : ℝ) {mp φ k Δα : ℝ}
    (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k) (hΔα : Δα < Rα) :
    arbReducedObjective mp Rα Rβ φ k (arbOptAlpha Rα φ mp k) -
        arbReducedObjective mp Rα Rβ φ k Δα =
      φ⁻¹ * (√(φ * mp * (Rα - Δα)) - √(k / (Rα - Δα))) ^ 2 := by
  set x := Rα - Δα
  have hx : 0 < x := sub_pos.mpr hΔα
  have h1 : √(φ * mp * x) ^ 2 = φ * mp * x := Real.sq_sqrt (by positivity)
  have h2 : √(k / x) ^ 2 = k / x := Real.sq_sqrt (by positivity)
  have hprod : √(φ * mp * x) * √(k / x) = √(φ * mp * k) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hx.ne']
  have hmp_sqrt : mp * √(k / (φ * mp)) = φ⁻¹ * √(φ * mp * k) :=
    mul_sqrt_div_eq hφ hmp hk.le
  rw [arbReducedObjective_def, arbRequiredInput_arbOptAlpha Rα Rβ hφ hmp hk, arbOptAlpha_def,
    arbOptBeta_def, arbReducedObjective_def, arbRequiredInput_def]
  have hx_def : Rα - Δα = x := rfl
  rw [hx_def]
  calc
    mp * (Rα - √(k / (φ * mp))) - φ⁻¹ * (√(φ * mp * k) - Rβ) -
        (mp * Δα - φ⁻¹ * (k / x - Rβ))
      = mp * x - mp * √(k / (φ * mp)) - φ⁻¹ * √(φ * mp * k) + φ⁻¹ * (k / x) := by
          simp only [x]; ring
    _ = φ⁻¹ * (φ * mp * x + k / x - 2 * √(φ * mp * k)) := by
          rw [hmp_sqrt]
          field_simp [hφ.ne']
          ring
    _ = φ⁻¹ * (√(φ * mp * x) - √(k / x)) ^ 2 := by
          congr 1
          linear_combination -h1 - h2 + 2 * hprod

/-- For $\phi > 0$, $m_p > 0$, $k > 0$, and any $\Delta_\alpha < R_\alpha$, the reduced objective
at $\Delta_\alpha$ is bounded above by its value at `arbOptAlpha`. -/
theorem arbReducedObjective_le_arbOptAlpha (Rα Rβ : ℝ) {mp φ k Δα : ℝ}
    (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k) (hΔα : Δα < Rα) :
    arbReducedObjective mp Rα Rβ φ k Δα ≤
      arbReducedObjective mp Rα Rβ φ k (arbOptAlpha Rα φ mp k) := by
  have hgap := arbReducedObjective_sub_eq_sq Rα Rβ hφ hmp hk hΔα
  have hnonneg : 0 ≤ φ⁻¹ * (√(φ * mp * (Rα - Δα)) - √(k / (Rα - Δα))) ^ 2 := by positivity
  linarith

/-- For $\phi > 0$, $m_p > 0$, $k > 0$, and $\Delta_\alpha < R_\alpha$, the reduced objective
attains its maximum value at $\Delta_\alpha$ if and only if $\Delta_\alpha$ equals
`arbOptAlpha Rα φ mp k`. -/
theorem arbReducedObjective_eq_arbOptAlpha_iff (Rα Rβ : ℝ) {mp φ k Δα : ℝ}
    (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k) (hΔα : Δα < Rα) :
    arbReducedObjective mp Rα Rβ φ k Δα =
        arbReducedObjective mp Rα Rβ φ k (arbOptAlpha Rα φ mp k) ↔
      Δα = arbOptAlpha Rα φ mp k := by
  constructor
  · intro heq
    have hgap := arbReducedObjective_sub_eq_sq Rα Rβ hφ hmp hk hΔα
    have hzero : φ⁻¹ * (√(φ * mp * (Rα - Δα)) - √(k / (Rα - Δα))) ^ 2 = 0 := by linarith
    have hinv_ne : φ⁻¹ ≠ 0 := inv_ne_zero hφ.ne'
    have hsq_zero : (√(φ * mp * (Rα - Δα)) - √(k / (Rα - Δα))) ^ 2 = 0 :=
      (mul_eq_zero.mp hzero).resolve_left hinv_ne
    have hsqrt_eq : √(φ * mp * (Rα - Δα)) = √(k / (Rα - Δα)) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    have hx : 0 < Rα - Δα := sub_pos.mpr hΔα
    have hφmp : 0 < φ * mp := mul_pos hφ hmp
    have harg_eq : φ * mp * (Rα - Δα) = k / (Rα - Δα) := by
      have h1 := congrArg (fun z ↦ z ^ 2) hsqrt_eq
      rwa [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h1
    have hx_sq : (Rα - Δα) ^ 2 = k / (φ * mp) := by
      rw [eq_div_iff hφmp.ne']
      have hmul := (eq_div_iff hx.ne').mp harg_eq
      linarith [show φ * mp * (Rα - Δα) * (Rα - Δα) = (Rα - Δα) ^ 2 * (φ * mp) by ring]
    have hx_eq : Rα - Δα = √(k / (φ * mp)) := by
      rw [← hx_sq, Real.sqrt_sq hx.le]
    rw [arbOptAlpha_def]
    linarith
  · rintro rfl
    rfl

/-- Unique global optimality of `arbOptAlpha` on $[0, R_\alpha)$ for the convex-reduced problem
whenever $m_u \le \phi m_p$: `arbOptAlpha` belongs to $[0, R_\alpha)$ and uniquely maximizes
`arbReducedObjective` over all $\Delta_\alpha \in [0, R_\alpha)$. -/
theorem arbOptAlpha_mem_Ico_and_reduced_optimal {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hmu_le : mu ≤ φ * mp) :
    arbOptAlpha Rα φ mp k ∈ Ico 0 Rα ∧
      ∀ Δα ∈ Ico 0 Rα,
        arbReducedObjective mp Rα Rβ φ k Δα ≤
            arbReducedObjective mp Rα Rβ φ k (arbOptAlpha Rα φ mp k) ∧
          (arbReducedObjective mp Rα Rβ φ k Δα =
              arbReducedObjective mp Rα Rβ φ k (arbOptAlpha Rα φ mp k) ↔
            Δα = arbOptAlpha Rα φ mp k) := by
  have hk_pos : 0 < k := by rw [hk]; positivity
  refine ⟨⟨(arbOptAlpha_nonneg_iff hRα hφ hmp hk hmu).mpr hmu_le,
    arbOptAlpha_lt_reserve Rα hφ hmp hk_pos⟩, ?_⟩
  intro Δα hΔα
  exact ⟨arbReducedObjective_le_arbOptAlpha Rα Rβ hφ hmp hk_pos hΔα.2,
    arbReducedObjective_eq_arbOptAlpha_iff Rα Rβ hφ hmp hk_pos hΔα.2⟩

/-- For $R_\beta > 0$, $\phi > 0$, $m_p > 0$, and $k > 0$, every trade
$(\Delta_\alpha, \Delta_\beta)$ satisfying `IsArbConstraint` has profit bounded above by the profit
at `(arbOptAlpha, arbOptBeta)`. -/
theorem arbObjective_le_arbOpt {Rα Rβ φ mp k Δα Δβ : ℝ}
    (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k)
    (h : IsArbConstraint Rα Rβ φ k Δα Δβ) :
    arbObjective mp Δα Δβ ≤
      arbObjective mp (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) := by
  have hlt : Δα < Rα := h.lt_reserve hRβ hφ.le hk
  rw [h.eq_arbRequiredInput hRβ hφ hk, ← arbReducedObjective_eq_arbObjective,
    ← arbRequiredInput_arbOptAlpha Rα Rβ hφ hmp hk, ← arbReducedObjective_eq_arbObjective]
  exact arbReducedObjective_le_arbOptAlpha Rα Rβ hφ hmp hk hlt

/-- For $R_\beta > 0$, $\phi > 0$, $m_p > 0$, and $k > 0$, a feasible trade
$(\Delta_\alpha, \Delta_\beta)$ attains the profit of `(arbOptAlpha, arbOptBeta)` if and only if
$(\Delta_\alpha, \Delta_\beta) = (\mathrm{arbOptAlpha}, \mathrm{arbOptBeta})$. -/
theorem arbObjective_eq_arbOpt_iff {Rα Rβ φ mp k Δα Δβ : ℝ}
    (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k)
    (h : IsArbConstraint Rα Rβ φ k Δα Δβ) :
    arbObjective mp Δα Δβ =
        arbObjective mp (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) ↔
      Δα = arbOptAlpha Rα φ mp k ∧ Δβ = arbOptBeta Rβ φ mp k := by
  have hlt : Δα < Rα := h.lt_reserve hRβ hφ.le hk
  have hβ_eq : Δβ = arbRequiredInput Rα Rβ φ k Δα := h.eq_arbRequiredInput hRβ hφ hk
  have hβ_opt : arbRequiredInput Rα Rβ φ k (arbOptAlpha Rα φ mp k) = arbOptBeta Rβ φ mp k :=
    arbRequiredInput_arbOptAlpha Rα Rβ hφ hmp hk
  constructor
  · intro heq
    rw [hβ_eq, ← arbReducedObjective_eq_arbObjective, ← hβ_opt,
      ← arbReducedObjective_eq_arbObjective] at heq
    have hα : Δα = arbOptAlpha Rα φ mp k :=
      (arbReducedObjective_eq_arbOptAlpha_iff Rα Rβ hφ hmp hk hlt).mp heq
    exact ⟨hα, by rw [hβ_eq, hα, hβ_opt]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Unique global optimality of `(arbOptAlpha, arbOptBeta)` for the two-variable constrained
arbitrage problem whenever $m_u \le \phi m_p$: `(arbOptAlpha, arbOptBeta)` satisfies
`IsArbConstraint` and uniquely maximizes `arbObjective` over all feasible pairs. -/
theorem isArbConstraint_arbOpt_and_optimal {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hmu_le : mu ≤ φ * mp) :
    IsArbConstraint Rα Rβ φ k (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) ∧
      ∀ Δα Δβ, IsArbConstraint Rα Rβ φ k Δα Δβ →
        arbObjective mp Δα Δβ ≤
            arbObjective mp (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) ∧
          (arbObjective mp Δα Δβ =
              arbObjective mp (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) ↔
            Δα = arbOptAlpha Rα φ mp k ∧ Δβ = arbOptBeta Rβ φ mp k) := by
  have hk_pos : 0 < k := by rw [hk]; positivity
  refine ⟨isArbConstraint_arbOpt hRα hRβ hφ hmp hk hmu hmu_le, ?_⟩
  intro Δα Δβ h
  exact ⟨arbObjective_le_arbOpt hRβ hφ hmp hk_pos h,
    arbObjective_eq_arbOpt_iff hRβ hφ hmp hk_pos h⟩

/-- Closed-form optimal profit at `(arbOptAlpha, arbOptBeta)`: for $R_\alpha \ge 0$,
$R_\beta \ge 0$, $\phi > 0$, $m_p > 0$, and $k = R_\alpha R_\beta$, the profit equals
$\phi^{-1}(\sqrt{\phi m_p R_\alpha} - \sqrt{R_\beta})^2$. -/
theorem arbObjective_arbOpt {Rα Rβ φ mp k : ℝ}
    (hRα : 0 ≤ Rα) (hRβ : 0 ≤ Rβ) (hφ : 0 < φ) (hmp : 0 < mp) (hk : k = Rα * Rβ) :
    arbObjective mp (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) =
      φ⁻¹ * (√(φ * mp * Rα) - √Rβ) ^ 2 := by
  have hk_nonneg : 0 ≤ k := by rw [hk]; positivity
  have h1 : √(φ * mp * Rα) ^ 2 = φ * mp * Rα := Real.sq_sqrt (by positivity)
  have h2 : √Rβ ^ 2 = Rβ := Real.sq_sqrt hRβ
  have hprod : √(φ * mp * k) = √(φ * mp * Rα) * √Rβ := by
    rw [hk, show φ * mp * (Rα * Rβ) = (φ * mp * Rα) * Rβ by ring,
      Real.sqrt_mul (by positivity)]
  have hmp_sqrt : mp * √(k / (φ * mp)) = φ⁻¹ * √(φ * mp * k) :=
    mul_sqrt_div_eq hφ hmp hk_nonneg
  rw [arbObjective_def, arbOptAlpha_def, arbOptBeta_def]
  calc
    mp * (Rα - √(k / (φ * mp))) - φ⁻¹ * (√(φ * mp * k) - Rβ)
      = mp * Rα - mp * √(k / (φ * mp)) - φ⁻¹ * √(φ * mp * k) + φ⁻¹ * Rβ := by ring
    _ = φ⁻¹ * (φ * mp * Rα + Rβ - 2 * √(φ * mp * k)) := by
          rw [hmp_sqrt]
          field_simp [hφ.ne']
          ring
    _ = φ⁻¹ * (√(φ * mp * Rα) - √Rβ) ^ 2 := by
          rw [hprod]
          congr 1
          linear_combination -h1 - h2

/-- After executing the stationary trade `(arbOptAlpha, arbOptBeta)` (with $\phi > 0$, $m_p > 0$,
and $k > 0$), the fee-adjusted post-trade marginal reserve ratio equals $\phi m_p$. -/
theorem arbPostTradePrice_arbOpt (Rα Rβ : ℝ) {φ mp k : ℝ}
    (hφ : 0 < φ) (hmp : 0 < mp) (hk : 0 < k) :
    (Rβ + φ * arbOptBeta Rβ φ mp k) / (Rα - arbOptAlpha Rα φ mp k) = φ * mp := by
  have hφmp : 0 < φ * mp := mul_pos hφ hmp
  have hnum : Rβ + φ * arbOptBeta Rβ φ mp k = √(φ * mp * k) := by
    rw [arbOptBeta_def, mul_inv_cancel_left₀ hφ.ne']
    ring
  have hden : Rα - arbOptAlpha Rα φ mp k = √(k / (φ * mp)) := by
    rw [arbOptAlpha_def, sub_sub_cancel]
  rw [hnum, hden, Real.sqrt_mul hφmp.le, Real.sqrt_div hk.le]
  have hsqrt_k : 0 < √k := Real.sqrt_pos_of_pos hk
  have hsqrt_φmp : 0 < √(φ * mp) := Real.sqrt_pos_of_pos hφmp
  field_simp [hsqrt_k.ne', hsqrt_φmp.ne']
  exact Real.sq_sqrt hφmp.le

/-- In the no-buy-arbitrage regime $\phi m_p \le m_u$ (with $R_\alpha, R_\beta, \phi, m_p > 0$,
$k = R_\alpha R_\beta$, and $m_u = R_\beta / R_\alpha$), every feasible constant-product trade
$(\Delta_\alpha, \Delta_\beta)$ yields nonpositive profit `arbObjective mp Δα Δβ ≤ 0`. -/
theorem arbObjective_nonpos_of_le_poolPrice {Rα Rβ φ mp k mu Δα Δβ : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hle : φ * mp ≤ mu)
    (h : IsArbConstraint Rα Rβ φ k Δα Δβ) :
    arbObjective mp Δα Δβ ≤ 0 := by
  obtain ⟨hΔα, rfl⟩ := (isArbConstraint_iff_eq_arbRequiredInput hRα hRβ hφ hk).mp h
  have hsub : 0 < Rα - Δα := sub_pos.mpr hΔα.2
  have hRβ_ge : φ * mp * Rα ≤ Rβ := by
    rw [hmu, le_div_iff₀ hRα] at hle
    exact hle
  have hprod :
      φ * (Rα - Δα) * arbObjective mp Δα (arbRequiredInput Rα Rβ φ k Δα) =
        Δα * (φ * mp * Rα - Rβ) - φ * mp * Δα ^ 2 := by
    rw [arbObjective_def, arbRequiredInput_def, hk]
    field_simp [hφ.ne', hsub.ne']
    ring
  have hterm1 : Δα * (φ * mp * Rα - Rβ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hΔα.1 (sub_nonpos.mpr hRβ_ge)
  have hterm2 : 0 ≤ φ * mp * Δα ^ 2 := by positivity
  have hprod_nonpos :
      φ * (Rα - Δα) * arbObjective mp Δα (arbRequiredInput Rα Rβ φ k Δα) ≤ 0 := by
    linarith
  have hpos_coeff : 0 < φ * (Rα - Δα) := mul_pos hφ hsub
  exact nonpos_of_mul_nonpos_right hprod_nonpos hpos_coeff

/-- In the regime $\phi m_p \le m_u$ (with $R_\alpha, R_\beta, \phi, m_p > 0$,
$k = R_\alpha R_\beta$, and $m_u = R_\beta / R_\alpha$), a feasible trade
$(\Delta_\alpha, \Delta_\beta)$ achieves the maximum profit $0$ if and only if
$(\Delta_\alpha, \Delta_\beta) = (0, 0)$. -/
theorem arbObjective_eq_zero_iff_of_le_poolPrice {Rα Rβ φ mp k mu Δα Δβ : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hle : φ * mp ≤ mu)
    (h : IsArbConstraint Rα Rβ φ k Δα Δβ) :
    arbObjective mp Δα Δβ = 0 ↔ Δα = 0 ∧ Δβ = 0 := by
  constructor
  · intro hzero
    obtain ⟨hΔα, hβ_eq⟩ := (isArbConstraint_iff_eq_arbRequiredInput hRα hRβ hφ hk).mp h
    have hsub : 0 < Rα - Δα := sub_pos.mpr hΔα.2
    have hRβ_ge : φ * mp * Rα ≤ Rβ := by
      rw [hmu, le_div_iff₀ hRα] at hle
      exact hle
    have hprod :
        φ * (Rα - Δα) * arbObjective mp Δα Δβ =
          Δα * (φ * mp * Rα - Rβ) - φ * mp * Δα ^ 2 := by
      rw [hβ_eq, arbObjective_def, arbRequiredInput_def, hk]
      field_simp [hφ.ne', hsub.ne']
      ring
    rw [hzero, mul_zero] at hprod
    have hterm1 : Δα * (φ * mp * Rα - Rβ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hΔα.1 (sub_nonpos.mpr hRβ_ge)
    have hsq_nonpos : φ * mp * Δα ^ 2 ≤ 0 := by linarith
    have hsq_nonneg : 0 ≤ φ * mp * Δα ^ 2 := by positivity
    have hsq_zero : φ * mp * Δα ^ 2 = 0 := le_antisymm hsq_nonpos hsq_nonneg
    have hφmp_ne : φ * mp ≠ 0 := (mul_pos hφ hmp).ne'
    have hα_zero : Δα = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq_zero).resolve_left hφmp_ne)
    refine ⟨hα_zero, ?_⟩
    rw [hβ_eq, hα_zero, hk, arbRequiredInput_zero_of_ne_zero hRα.ne']
  · rintro ⟨rfl, rfl⟩
    exact arbObjective_zero_zero mp

/-- Whenever $\phi m_p < m_u$ (with $R_\alpha > 0$, $\phi > 0$, $m_p > 0$, $k = R_\alpha R_\beta$,
and $m_u = R_\beta / R_\alpha$), `arbOptAlpha` is strictly negative. -/
theorem arbOptAlpha_lt_zero_of_lt_poolPrice {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hlt : φ * mp < mu) :
    arbOptAlpha Rα φ mp k < 0 := by
  contrapose! hlt
  exact (arbOptAlpha_nonneg_iff hRα hφ hmp hk hmu).mp hlt

/-- Whenever $\phi m_p < m_u$ (with $R_\alpha > 0$, $R_\beta > 0$, $\phi > 0$,
$k = R_\alpha R_\beta$, and $m_u = R_\beta / R_\alpha$), `arbOptBeta` is strictly negative. -/
theorem arbOptBeta_lt_zero_of_lt_poolPrice {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hlt : φ * mp < mu) :
    arbOptBeta Rβ φ mp k < 0 := by
  contrapose! hlt
  exact (arbOptBeta_nonneg_iff hRα hRβ hφ hk hmu).mp hlt

/-- Whenever $\phi m_p < m_u$ (with $R_\alpha, R_\beta, \phi, m_p > 0$, $k = R_\alpha R_\beta$,
and $m_u = R_\beta / R_\alpha$), both components of `(arbOptAlpha, arbOptBeta)` are strictly
negative and `(arbOptAlpha, arbOptBeta)` violates `IsArbConstraint`. -/
theorem arbOpt_lt_zero_and_not_constraint_of_lt_poolPrice {Rα Rβ φ mp k mu : ℝ}
    (hRα : 0 < Rα) (hRβ : 0 < Rβ) (hφ : 0 < φ) (hmp : 0 < mp)
    (hk : k = Rα * Rβ) (hmu : mu = Rβ / Rα) (hlt : φ * mp < mu) :
    arbOptAlpha Rα φ mp k < 0 ∧
      arbOptBeta Rβ φ mp k < 0 ∧
      ¬IsArbConstraint Rα Rβ φ k (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) := by
  have hα := arbOptAlpha_lt_zero_of_lt_poolPrice hRα hφ hmp hk hmu hlt
  have hβ := arbOptBeta_lt_zero_of_lt_poolPrice hRα hRβ hφ hk hmu hlt
  exact ⟨hα, hβ, fun hc ↦ hα.not_ge hc.1⟩

/-- Concrete genuine-domain witness illustrating the reversed inequality in the prose condition
$\phi m_p \le m_u$: there exist strictly positive reserves $R_\alpha, R_\beta > 0$, fee
$\tau \in (0, 1)$ with $\phi = 1 - \tau > 0$, external price $m_p > 0$, $k = R_\alpha R_\beta$, and
$m_u = R_\beta / R_\alpha$ satisfying $\phi m_p \le m_u$ for which `arbOptAlpha < 0`,
`arbOptBeta < 0`, and `IsArbConstraint` fails. -/
theorem exists_infeasible_arbOpt_of_le_poolPrice :
    ∃ Rα Rβ τ φ mp k mu : ℝ,
      0 < Rα ∧ 0 < Rβ ∧ τ ∈ Ioo 0 1 ∧ φ = 1 - τ ∧ 0 < mp ∧
        k = Rα * Rβ ∧ mu = Rβ / Rα ∧ φ * mp ≤ mu ∧
        arbOptAlpha Rα φ mp k < 0 ∧ arbOptBeta Rβ φ mp k < 0 ∧
        ¬IsArbConstraint Rα Rβ φ k (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) := by
  refine ⟨1, 4, 1 / 2, 1 / 2, 2, 4, 4,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  exact arbOpt_lt_zero_and_not_constraint_of_lt_poolPrice (mu := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete genuine-domain non-vacuity witness in the profitable arbitrage regime $m_u < \phi m_p$:
there exist strictly positive reserves $R_\alpha, R_\beta > 0$, fee $\tau \in (0, 1)$ with
$\phi = 1 - \tau$, external price $m_p > 0$, $k = R_\alpha R_\beta$, and $m_u = R_\beta / R_\alpha$
satisfying $m_u < \phi m_p$ such that `(arbOptAlpha, arbOptBeta)` is feasible with strictly positive
trade amounts and strictly positive arbitrage profit. -/
theorem exists_strict_interior_arbOpt :
    ∃ Rα Rβ τ φ mp k mu : ℝ,
      0 < Rα ∧ 0 < Rβ ∧ τ ∈ Ioo 0 1 ∧ φ = 1 - τ ∧ 0 < mp ∧
        k = Rα * Rβ ∧ mu = Rβ / Rα ∧ mu < φ * mp ∧
        IsArbConstraint Rα Rβ φ k (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) ∧
        0 < arbOptAlpha Rα φ mp k ∧ 0 < arbOptBeta Rβ φ mp k ∧
        0 < arbObjective mp (arbOptAlpha Rα φ mp k) (arbOptBeta Rβ φ mp k) := by
  refine ⟨1, 1, 1 / 2, 1 / 2, 8, 1, 1,
    by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact isArbConstraint_arbOpt (mu := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · rw [arbOptAlpha_def, show (1 : ℝ) / (1 / 2 * 8) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [arbOptBeta_def, show (1 / 2 : ℝ) * 8 * 1 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · rw [arbObjective_arbOpt (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) * 8 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num

end OptimalSolution

end Papers.arxiv_2603_17539
