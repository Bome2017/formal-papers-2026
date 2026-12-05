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

public import Papers.arxiv_2603_09669.Defs
public import PaperLib.Analysis.Matrix.TridiagonalExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Dynamic Fee Competition Between Decentralized Exchanges: Multi-Player HJB Equations

Formalization of the finite-horizon $M$-player dynamic fee game between competing CFMMs, the
coupled and decoupled HJB equations, the explicit Cole--Hopf matrix-exponential value function
and feedback controls (Theorem A.1), and the calibrated symmetric three-player CPMM benchmark
(Appendix A and Appendix B of Baggiani, Herdegen, and Sanchez-Betancourt, `arXiv:2603.09669v1`).

## Main declarations

- `Papers.«arxiv-2603.09669».multiplayerState`: competitor-profile state embedding.
- `Papers.«arxiv-2603.09669».multiplayerBuyIntensity`,
  `Papers.«arxiv-2603.09669».multiplayerSellIntensity`,
  `Papers.«arxiv-2603.09669».multiplayerOptBuyFee`,
  `Papers.«arxiv-2603.09669».multiplayerOptSellFee`: $M$-player controlled intensities,
  `Real.expTiltObj` equivalence, and optimal feedback fees.
- `Papers.«arxiv-2603.09669».multiplayerCoupledHJBResidual`,
  `Papers.«arxiv-2603.09669».multiplayerApproxHJBResidual`: coupled and decoupled HJB residuals.
- `Papers.«arxiv-2603.09669».multiplayerGenUp`, `Papers.«arxiv-2603.09669».multiplayerGenDn`,
  `Papers.«arxiv-2603.09669».multiplayerApproxWeight`,
  `Papers.«arxiv-2603.09669».multiplayerApproxValue`,
  `Papers.«arxiv-2603.09669».multiplayer_nash_equilibrium_theorem`: tridiagonal generator,
  Cole--Hopf value function, and Theorem A.1.
- `Papers.«arxiv-2603.09669».sectionBThreePlayerPool`,
  `Papers.«arxiv-2603.09669».sectionBThreePlayerMarket`,
  `Papers.«arxiv-2603.09669».isMultiplayerMarket_sectionBThreePlayerMarket`,
  `Papers.«arxiv-2603.09669».sectionB_threePlayer_nash_equilibrium`: calibrated three-player CPMM
  market from Appendix B (`main_New.tex:1124--1191`).

## Source correspondence

- `main_New.tex` (`arXiv:2603.09669v1`), Appendix A (lines 825--1122, Theorem A.1) and
  Appendix B (lines 1124--1191).
-/

public section

noncomputable section

open Filter ProbabilityTheory Set
open scoped BigOperators Topology Matrix

namespace Papers.arxiv_2603_09669

attribute [local instance] IsCompetitivePool.cfmm IsCompetitivePool.grid
  IsMultiplayerMarket.pools_ok

section StateEmbedding

/-- Embeds player `h`'s inventory node `i` and competitor profile `comp` into a full state
vector. -/
@[expose] def multiplayerState {NPlayers : ℕ} {G : MultiplayerMarket NPlayers} (h : Fin NPlayers)
    (i : (G.pools h).NodeIdx) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    ∀ m : Fin NPlayers, (G.pools m).NodeIdx :=
  fun m ↦ if hm : m = h then hm ▸ i else comp m hm

/-- Definitional unfolding of `multiplayerState`. -/
theorem multiplayerState_def {NPlayers : ℕ} {G : MultiplayerMarket NPlayers} (h : Fin NPlayers)
    (i : (G.pools h).NodeIdx) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    multiplayerState h i comp = fun m ↦ if hm : m = h then hm ▸ i else comp m hm := rfl

/-- Evaluation formula for `multiplayerState`. -/
@[simp, grind =] theorem multiplayerState_apply {NPlayers : ℕ} {G : MultiplayerMarket NPlayers}
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) (m : Fin NPlayers) :
    multiplayerState h i comp m = if hm : m = h then hm ▸ i else comp m hm := rfl

/-- Evaluation of `multiplayerState` at the distinguished player `h`. -/
@[grind =] theorem multiplayerState_self {NPlayers : ℕ} {G : MultiplayerMarket NPlayers}
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    multiplayerState h i comp h = i := by rw [multiplayerState_apply, dite_eq_left rfl]

/-- Evaluation of `multiplayerState` at any competitor `m ≠ h`. -/
@[grind =] theorem multiplayerState_of_ne {NPlayers : ℕ} {G : MultiplayerMarket NPlayers}
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) {m : Fin NPlayers} (hm : m ≠ h) :
    multiplayerState h i comp m = comp m hm := by rw [multiplayerState_apply, dite_eq_right hm]

/-- Updating `multiplayerState` at player `h` via `Function.update` replaces `i` with `i'`. -/
@[simp, grind =] theorem update_multiplayerState_self {NPlayers : ℕ}
    {G : MultiplayerMarket NPlayers} (h : Fin NPlayers) (i i' : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    Function.update (multiplayerState h i comp) h i' = multiplayerState h i' comp := by
  ext m; by_cases hm : m = h
  · subst hm; simp
  · simp [hm]

end StateEmbedding

/-! ### 2. Multi-Player Controlled Intensities and Hamiltonian Optimization -/

section IntensitiesAndHamiltonian

/-- Controlled buy arrival intensity to player `h` in a multi-player market `G`. -/
@[expose] def multiplayerBuyIntensity {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s ζ mFee : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) : ℝ :=
  if 0 < (y h).val then (G.pools h).lamBuy * Real.exp
    (((G.pools h).kappaOracle * ((s - ζ) - (G.pools h).feeBuyRateAt (y h) mFee) +
      ∑ m ∈ Finset.univ.erase h,
        G.kappaPair h m * ((G.pools m).buyRateAt (y m) - (G.pools h).feeBuyRateAt (y h) mFee)) *
      (G.pools h).buyDeltaAt (y h)) else 0

/-- Definitional unfolding of `multiplayerBuyIntensity`. -/
theorem multiplayerBuyIntensity_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s ζ mFee : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerBuyIntensity G h s ζ mFee y = if 0 < (y h).val then (G.pools h).lamBuy * Real.exp
      (((G.pools h).kappaOracle * ((s - ζ) - (G.pools h).feeBuyRateAt (y h) mFee) +
        ∑ m ∈ Finset.univ.erase h, G.kappaPair h m *
          ((G.pools m).buyRateAt (y m) - (G.pools h).feeBuyRateAt (y h) mFee)) *
        (G.pools h).buyDeltaAt (y h)) else 0 := rfl

/-- Evaluation formula for `multiplayerBuyIntensity`. -/
@[simp, grind =] theorem multiplayerBuyIntensity_apply {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) (h : Fin NPlayers) (s ζ mFee : ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerBuyIntensity G h s ζ mFee y = if 0 < (y h).val then (G.pools h).lamBuy * Real.exp
      (((G.pools h).kappaOracle * ((s - ζ) - (G.pools h).feeBuyRateAt (y h) mFee) +
        ∑ m ∈ Finset.univ.erase h, G.kappaPair h m *
          ((G.pools m).buyRateAt (y m) - (G.pools h).feeBuyRateAt (y h) mFee)) *
        (G.pools h).buyDeltaAt (y h)) else 0 := rfl

/-- Controlled sell arrival intensity to player `h` in a multi-player market `G`. -/
@[expose] def multiplayerSellIntensity {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s ζ pFee : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) : ℝ :=
  if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then (G.pools h).lamSell * Real.exp
    (((G.pools h).kappaOracle * ((G.pools h).feeSellRateAt (y h) pFee - (s + ζ)) +
      ∑ m ∈ Finset.univ.erase h,
        G.kappaPair h m * ((G.pools h).feeSellRateAt (y h) pFee - (G.pools m).sellRateAt (y m))) *
      (G.pools h).sellDeltaAt (y h)) else 0

/-- Definitional unfolding of `multiplayerSellIntensity`. -/
theorem multiplayerSellIntensity_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s ζ pFee : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerSellIntensity G h s ζ pFee y =
      if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then (G.pools h).lamSell * Real.exp
        (((G.pools h).kappaOracle * ((G.pools h).feeSellRateAt (y h) pFee - (s + ζ)) +
          ∑ m ∈ Finset.univ.erase h, G.kappaPair h m *
            ((G.pools h).feeSellRateAt (y h) pFee - (G.pools m).sellRateAt (y m))) *
          (G.pools h).sellDeltaAt (y h)) else 0 := rfl

/-- Evaluation formula for `multiplayerSellIntensity`. -/
@[simp, grind =] theorem multiplayerSellIntensity_apply {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) (h : Fin NPlayers) (s ζ pFee : ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerSellIntensity G h s ζ pFee y =
      if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then (G.pools h).lamSell * Real.exp
        (((G.pools h).kappaOracle * ((G.pools h).feeSellRateAt (y h) pFee - (s + ζ)) +
          ∑ m ∈ Finset.univ.erase h, G.kappaPair h m *
            ((G.pools h).feeSellRateAt (y h) pFee - (G.pools m).sellRateAt (y m))) *
          (G.pools h).sellDeltaAt (y h)) else 0 := rfl

/-- Nonnegativity of `multiplayerBuyIntensity` in a valid multi-player market. -/
theorem multiplayerBuyIntensity_nonneg {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s ζ mFee : ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    0 ≤ multiplayerBuyIntensity G h s ζ mFee y := by
  have := IsMultiplayerMarket.pools_ok (G := G) h; rw [multiplayerBuyIntensity_apply]
  split_ifs <;> [exact mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le; exact le_rfl]

/-- Nonnegativity of `multiplayerSellIntensity` in a valid multi-player market. -/
theorem multiplayerSellIntensity_nonneg {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s ζ pFee : ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    0 ≤ multiplayerSellIntensity G h s ζ pFee y := by
  have := IsMultiplayerMarket.pools_ok (G := G) h; rw [multiplayerSellIntensity_apply]
  split_ifs <;>
    [exact mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le; exact le_rfl]

/-- Strict positivity of `multiplayerBuyIntensity` when `0 < (y h).val`. -/
theorem multiplayerBuyIntensity_pos {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s ζ mFee : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx} (hy : 0 < (y h).val) :
    0 < multiplayerBuyIntensity G h s ζ mFee y := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  rw [multiplayerBuyIntensity_apply, ite_eq_left hy]
  exact mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _)

/-- Strict positivity of `multiplayerSellIntensity` when `(y h).val < 2 * halfLen`. -/
theorem multiplayerSellIntensity_pos {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s ζ pFee : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : (y h).val < 2 * (G.pools h).reserveGrid.halfLen) :
    0 < multiplayerSellIntensity G h s ζ pFee y := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  rw [multiplayerSellIntensity_apply, ite_eq_left hy]
  exact mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _)

/-- Boundary vanishing of `multiplayerBuyIntensity` when `y h = 0`. -/
theorem multiplayerBuyIntensity_zero {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s ζ mFee : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx} (hy : y h = 0) :
    multiplayerBuyIntensity G h s ζ mFee y = 0 := by rw [multiplayerBuyIntensity_apply, hy]; simp

/-- Boundary vanishing of `multiplayerSellIntensity` at the upper reserve boundary. -/
theorem multiplayerSellIntensity_last {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s ζ pFee : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : y h = ⟨2 * (G.pools h).reserveGrid.halfLen, Nat.lt_succ_self _⟩) :
    multiplayerSellIntensity G h s ζ pFee y = 0 := by rw [multiplayerSellIntensity_apply, hy]; simp

/-- Optimal feedback buy fee for player `h` in a multi-player market `G`. -/
@[expose] def multiplayerOptBuyFee {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx) (dv : ℝ) : ℝ :=
  (1 - G.aggKappa h * dv) / (G.aggKappa h * (G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i)

/-- Definitional unfolding of `multiplayerOptBuyFee`. -/
theorem multiplayerOptBuyFee_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx) (dv : ℝ) :
    multiplayerOptBuyFee G h i dv = (1 - G.aggKappa h * dv) /
      (G.aggKappa h * (G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i) := rfl

/-- Evaluation formula for `multiplayerOptBuyFee`. -/
@[simp, grind =] theorem multiplayerOptBuyFee_apply {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx) (dv : ℝ) :
    multiplayerOptBuyFee G h i dv = (1 - G.aggKappa h * dv) /
      (G.aggKappa h * (G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i) := rfl

/-- Optimal feedback sell fee for player `h` in a multi-player market `G`. -/
@[expose] def multiplayerOptSellFee {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx) (dv : ℝ) : ℝ :=
  (1 - G.aggKappa h * dv) / (G.aggKappa h * (G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i)

/-- Definitional unfolding of `multiplayerOptSellFee`. -/
theorem multiplayerOptSellFee_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx) (dv : ℝ) :
    multiplayerOptSellFee G h i dv = (1 - G.aggKappa h * dv) /
      (G.aggKappa h * (G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i) := rfl

/-- Evaluation formula for `multiplayerOptSellFee`. -/
@[simp, grind =] theorem multiplayerOptSellFee_apply {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (i : (G.pools h).NodeIdx) (dv : ℝ) :
    multiplayerOptSellFee G h i dv = (1 - G.aggKappa h * dv) /
      (G.aggKappa h * (G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i) := rfl

private lemma erase_sum_sub {ι : Type*} (s : Finset ι) (a : ℝ) (f w : ι → ℝ) :
    ∑ m ∈ s, w m * (f m - a) = (∑ m ∈ s, w m * f m) - (∑ m ∈ s, w m) * a := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

private lemma erase_sum_sub' {ι : Type*} (s : Finset ι) (a : ℝ) (f w : ι → ℝ) :
    ∑ m ∈ s, w m * (a - f m) = (∑ m ∈ s, w m) * a - ∑ m ∈ s, w m * f m := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Exact equivalence between player `h`'s buy Hamiltonian objective and `Real.expTiltObj`. -/
theorem multiplayerBuyObj_eq_expTiltObj {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s : ℝ) {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : 0 < (y h).val) (dv mFee : ℝ) :
    multiplayerBuyIntensity G h s 0 mFee y *
        (dv + mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) =
      Real.expTiltObj ((G.pools h).lamBuy * Real.exp (((G.pools h).kappaOracle * s +
        (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
        G.aggKappa h * (G.pools h).buyRateAt (y h)) * (G.pools h).buyDeltaAt (y h)))
        (G.aggKappa h) ((G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) dv mFee := by
  rw [multiplayerBuyIntensity_apply, ite_eq_left hy, Real.expTiltObj_apply,
    DexPool.feeBuyRateAt_apply, MultiplayerMarket.aggKappa_apply, erase_sum_sub]
  rw [show ((G.pools h).kappaOracle * ((s - 0) - (1 + mFee) * (G.pools h).buyRateAt (y h)) +
      ((∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
        (∑ m ∈ Finset.univ.erase h, G.kappaPair h m) *
          ((1 + mFee) * (G.pools h).buyRateAt (y h)))) *
      (G.pools h).buyDeltaAt (y h) =
    ((G.pools h).kappaOracle * s +
      (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
      ((G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m) *
        (G.pools h).buyRateAt (y h)) * (G.pools h).buyDeltaAt (y h) +
    (-((G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m) *
      ((G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) * mFee) by ring,
    Real.exp_add]; ring

/-- Exact equivalence between player `h`'s sell Hamiltonian objective and `Real.expTiltObj`. -/
theorem multiplayerSellObj_eq_expTiltObj {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s : ℝ) {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : (y h).val < 2 * (G.pools h).reserveGrid.halfLen) (dv pFee : ℝ) :
    multiplayerSellIntensity G h s 0 pFee y *
        (dv + pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) =
      Real.expTiltObj ((G.pools h).lamSell * Real.exp ((G.aggKappa h *
        (G.pools h).sellRateAt (y h) - (G.pools h).kappaOracle * s -
        ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m)) *
        (G.pools h).sellDeltaAt (y h)))
        (G.aggKappa h) ((G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) dv pFee := by
  rw [multiplayerSellIntensity_apply, ite_eq_left hy, Real.expTiltObj_apply,
    DexPool.feeSellRateAt_apply, MultiplayerMarket.aggKappa_apply, erase_sum_sub']
  rw [show ((G.pools h).kappaOracle * ((1 - pFee) * (G.pools h).sellRateAt (y h) - (s + 0)) +
      ((∑ m ∈ Finset.univ.erase h, G.kappaPair h m) *
          ((1 - pFee) * (G.pools h).sellRateAt (y h)) -
        ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m))) *
      (G.pools h).sellDeltaAt (y h) =
    (((G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m) *
        (G.pools h).sellRateAt (y h) - (G.pools h).kappaOracle * s -
      ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m)) *
      (G.pools h).sellDeltaAt (y h) +
    (-((G.pools h).kappaOracle + ∑ m ∈ Finset.univ.erase h, G.kappaPair h m) *
      ((G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) * pFee) by ring,
    Real.exp_add]; ring

/-- Exact evaluation of player `h`'s buy Hamiltonian supremum over `mFee : ℝ`. -/
theorem multiplayer_buySup_eq {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx} (hy : 0 < (y h).val) (dv : ℝ) :
    (⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
        (dv + mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h))) =
      ((G.pools h).lamBuy / G.aggKappa h) * Real.exp (((G.pools h).kappaOracle * s +
        (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
        G.aggKappa h * (G.pools h).buyRateAt (y h)) * (G.pools h).buyDeltaAt (y h) +
        G.aggKappa h * dv - 1) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  simp_rw [multiplayerBuyObj_eq_expTiltObj G h s hy dv]
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h) (mul_pos ((G.pools h).buyRateAt_pos hy) ((G.pools h).buyDeltaAt_pos hy)).ne'
    dv, mul_div_right_comm, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Exact evaluation of player `h`'s sell Hamiltonian supremum over `pFee : ℝ`. -/
theorem multiplayer_sellSup_eq {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : (y h).val < 2 * (G.pools h).reserveGrid.halfLen) (dv : ℝ) :
    (⨆ pFee : ℝ, multiplayerSellIntensity G h s 0 pFee y *
        (dv + pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h))) =
      ((G.pools h).lamSell / G.aggKappa h) *
        Real.exp ((G.aggKappa h * (G.pools h).sellRateAt (y h) - (G.pools h).kappaOracle * s -
          ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m)) *
          (G.pools h).sellDeltaAt (y h) + G.aggKappa h * dv - 1) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  simp_rw [multiplayerSellObj_eq_expTiltObj G h s hy dv]
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h)
    (mul_pos ((G.pools h).sellRateAt_pos hy) ((G.pools h).sellDeltaAt_pos hy)).ne' dv,
    mul_div_right_comm, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- Global upper bound for player `h`'s buy Hamiltonian objective over all `mFee : ℝ`. -/
theorem multiplayer_buyObj_le {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx} (hy : 0 < (y h).val) (dv mFee : ℝ) :
    multiplayerBuyIntensity G h s 0 mFee y *
        (dv + mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) ≤
      ⨆ mFee' : ℝ, multiplayerBuyIntensity G h s 0 mFee' y *
        (dv + mFee' * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  simp_rw [multiplayerBuyObj_eq_expTiltObj G h s hy dv]
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h)
    (mul_pos ((G.pools h).buyRateAt_pos hy) ((G.pools h).buyDeltaAt_pos hy)).ne' dv]
  exact Real.expTiltObj_le (mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h) _ dv mFee

/-- Global upper bound for player `h`'s sell Hamiltonian objective over all `pFee : ℝ`. -/
theorem multiplayer_sellObj_le {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : (y h).val < 2 * (G.pools h).reserveGrid.halfLen) (dv pFee : ℝ) :
    multiplayerSellIntensity G h s 0 pFee y *
        (dv + pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) ≤
      ⨆ pFee' : ℝ, multiplayerSellIntensity G h s 0 pFee' y *
        (dv + pFee' * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  simp_rw [multiplayerSellObj_eq_expTiltObj G h s hy dv]
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h)
    (mul_pos ((G.pools h).sellRateAt_pos hy) ((G.pools h).sellDeltaAt_pos hy)).ne' dv]
  exact Real.expTiltObj_le (mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h) _ dv pFee

/-- Unique maximizer characterization for player `h`'s buy Hamiltonian. -/
theorem multiplayer_buyOpt_iff {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx} (hy : 0 < (y h).val) (dv mFee : ℝ) :
    multiplayerBuyIntensity G h s 0 mFee y *
        (dv + mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) =
      (⨆ mFee' : ℝ, multiplayerBuyIntensity G h s 0 mFee' y *
        (dv + mFee' * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h))) ↔
      mFee = multiplayerOptBuyFee G h (y h) dv := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  simp_rw [multiplayerBuyObj_eq_expTiltObj G h s hy dv]
  have hscale := (mul_pos ((G.pools h).buyRateAt_pos hy) ((G.pools h).buyDeltaAt_pos hy)).ne'
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamBuy_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h) hscale dv,
    Real.expTiltObj_eq_iff (mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _))
      (G.aggKappa_pos h) hscale dv mFee,
    Real.expTiltOpt_apply, multiplayerOptBuyFee_apply, mul_assoc]

/-- Unique maximizer characterization for player `h`'s sell Hamiltonian. -/
theorem multiplayer_sellOpt_iff {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    {y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx}
    (hy : (y h).val < 2 * (G.pools h).reserveGrid.halfLen) (dv pFee : ℝ) :
    multiplayerSellIntensity G h s 0 pFee y *
        (dv + pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) =
      (⨆ pFee' : ℝ, multiplayerSellIntensity G h s 0 pFee' y *
        (dv + pFee' * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h))) ↔
      pFee = multiplayerOptSellFee G h (y h) dv := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  simp_rw [multiplayerSellObj_eq_expTiltObj G h s hy dv]
  have hscale := (mul_pos ((G.pools h).sellRateAt_pos hy) ((G.pools h).sellDeltaAt_pos hy)).ne'
  rw [Real.iSup_expTiltObj (mul_nonneg IsCompetitivePool.lamSell_pos.le (Real.exp_pos _).le)
    (G.aggKappa_pos h) hscale dv,
    Real.expTiltObj_eq_iff (mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _))
      (G.aggKappa_pos h) hscale dv pFee,
    Real.expTiltOpt_apply, multiplayerOptSellFee_apply, mul_assoc]

end IntensitiesAndHamiltonian

/-! ### 3. Coupled and Decoupled Multi-Player HJB Residuals -/

section HJBResiduals

/-- Coupled multi-player HJB residual for player `h`. -/
@[expose] def multiplayerCoupledHJBResidual {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (dv_dt d2v_ds2 : ℝ)
    (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ)
    (s : ℝ) (mFees pFees : Fin NPlayers → ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) : ℝ :=
  dv_dt + (G.oracleVol ^ 2 / 2) * d2v_ds2 +
  (if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
    (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y +
      mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0) +
  (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
    multiplayerSellIntensity G h s 0 pFee y *
      (v (Function.update y h ((G.pools h).sellNextIdx (y h))) - v y +
        pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) else 0) +
  (∑ m ∈ Finset.univ.erase h, if 0 < (y m).val then multiplayerBuyIntensity G m s 0 (mFees m) y *
    (v (Function.update y m ((G.pools m).buyNextIdx (y m))) - v y) else 0) +
  (∑ m ∈ Finset.univ.erase h, if (y m).val < 2 * (G.pools m).reserveGrid.halfLen then
    multiplayerSellIntensity G m s 0 (pFees m) y *
      (v (Function.update y m ((G.pools m).sellNextIdx (y m))) - v y) else 0)

/-- Definitional unfolding of `multiplayerCoupledHJBResidual`. -/
theorem multiplayerCoupledHJBResidual_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (dv_dt d2v_ds2 : ℝ) (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ)
    (s : ℝ) (mFees pFees : Fin NPlayers → ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerCoupledHJBResidual G h dv_dt d2v_ds2 v s mFees pFees y =
      dv_dt + (G.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
        (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y +
          mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0) +
      (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
        multiplayerSellIntensity G h s 0 pFee y * (v (Function.update y h
          ((G.pools h).sellNextIdx (y h))) - v y + pFee * (G.pools h).sellRateAt (y h) *
          (G.pools h).sellDeltaAt (y h)) else 0) +
      (∑ m ∈ Finset.univ.erase h, if 0 < (y m).val then
        multiplayerBuyIntensity G m s 0 (mFees m) y *
          (v (Function.update y m ((G.pools m).buyNextIdx (y m))) - v y) else 0) +
      (∑ m ∈ Finset.univ.erase h, if (y m).val < 2 * (G.pools m).reserveGrid.halfLen then
        multiplayerSellIntensity G m s 0 (pFees m) y *
          (v (Function.update y m ((G.pools m).sellNextIdx (y m))) - v y) else 0) := rfl

/-- Evaluation formula for `multiplayerCoupledHJBResidual`. -/
@[simp, grind =] theorem multiplayerCoupledHJBResidual_apply {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) (h : Fin NPlayers) (dv_dt d2v_ds2 : ℝ)
    (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ) (s : ℝ) (mFees pFees : Fin NPlayers → ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerCoupledHJBResidual G h dv_dt d2v_ds2 v s mFees pFees y =
      dv_dt + (G.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
        (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y +
          mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0) +
      (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
        multiplayerSellIntensity G h s 0 pFee y * (v (Function.update y h
          ((G.pools h).sellNextIdx (y h))) - v y + pFee * (G.pools h).sellRateAt (y h) *
          (G.pools h).sellDeltaAt (y h)) else 0) +
      (∑ m ∈ Finset.univ.erase h, if 0 < (y m).val then
        multiplayerBuyIntensity G m s 0 (mFees m) y *
          (v (Function.update y m ((G.pools m).buyNextIdx (y m))) - v y) else 0) +
      (∑ m ∈ Finset.univ.erase h, if (y m).val < 2 * (G.pools m).reserveGrid.halfLen then
        multiplayerSellIntensity G m s 0 (pFees m) y *
          (v (Function.update y m ((G.pools m).sellNextIdx (y m))) - v y) else 0) := rfl

/-- Approximated decoupled multi-player HJB residual for player `h`. -/
@[expose] def multiplayerApproxHJBResidual {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (dv_dt : ℝ) (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ)
    (s : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) : ℝ :=
  dv_dt + (if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
    (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y +
      mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0) +
  (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
    multiplayerSellIntensity G h s 0 pFee y * (v (Function.update y h
      ((G.pools h).sellNextIdx (y h))) - v y +
      pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) else 0)

/-- Definitional unfolding of `multiplayerApproxHJBResidual`. -/
theorem multiplayerApproxHJBResidual_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (dv_dt : ℝ) (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ)
    (s : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerApproxHJBResidual G h dv_dt v s y =
      dv_dt + (if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
        (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y +
          mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0) +
      (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
        multiplayerSellIntensity G h s 0 pFee y * (v (Function.update y h
          ((G.pools h).sellNextIdx (y h))) - v y +
          pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) else 0) := rfl

/-- Evaluation formula for `multiplayerApproxHJBResidual`. -/
@[simp, grind =] theorem multiplayerApproxHJBResidual_apply {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) (h : Fin NPlayers) (dv_dt : ℝ)
    (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ) (s : ℝ)
    (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerApproxHJBResidual G h dv_dt v s y =
      dv_dt + (if 0 < (y h).val then ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
        (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y +
          mFee * (G.pools h).buyRateAt (y h) * (G.pools h).buyDeltaAt (y h)) else 0) +
      (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then ⨆ pFee : ℝ,
        multiplayerSellIntensity G h s 0 pFee y * (v (Function.update y h
          ((G.pools h).sellNextIdx (y h))) - v y +
          pFee * (G.pools h).sellRateAt (y h) * (G.pools h).sellDeltaAt (y h)) else 0) := rfl

private lemma multiplayerBuyIntensity_opt_eq {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (m : Fin NPlayers) (s : ℝ)
    {y : ∀ r : Fin NPlayers, (G.pools r).NodeIdx} (hy : 0 < (y m).val) (dv : ℝ) :
    multiplayerBuyIntensity G m s 0 (multiplayerOptBuyFee G m (y m) dv) y =
      (G.pools m).lamBuy * Real.exp (((G.pools m).kappaOracle * s +
        ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).buyRateAt (y r)) *
        (G.pools m).buyDeltaAt (y m) - 1) *
        Real.exp (-G.aggKappa m * (G.pools m).buyRateAt (y m) * (G.pools m).buyDeltaAt (y m)) *
        Real.exp (G.aggKappa m * dv) := by
  have := IsMultiplayerMarket.pools_ok (G := G) m
  rw [multiplayerBuyIntensity_apply, ite_eq_left hy, DexPool.feeBuyRateAt_apply,
    multiplayerOptBuyFee_apply, erase_sum_sub]
  have hk := (G.aggKappa_pos m).ne'; have hr := ((G.pools m).buyRateAt_pos hy).ne'
  have hd := ((G.pools m).buyDeltaAt_pos hy).ne'
  have hk_sum : ∑ x ∈ Finset.univ.erase m, G.kappaPair m x =
      G.aggKappa m - (G.pools m).kappaOracle := by
    rw [MultiplayerMarket.aggKappa_apply]; ring
  rw [hk_sum, show ((G.pools m).kappaOracle * ((s - 0) - (1 + (1 - G.aggKappa m * dv) /
      (G.aggKappa m * (G.pools m).buyRateAt (y m) * (G.pools m).buyDeltaAt (y m))) *
      (G.pools m).buyRateAt (y m)) +
      ((∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).buyRateAt (y r)) -
        (G.aggKappa m - (G.pools m).kappaOracle) * ((1 + (1 - G.aggKappa m * dv) /
          (G.aggKappa m * (G.pools m).buyRateAt (y m) * (G.pools m).buyDeltaAt (y m))) *
          (G.pools m).buyRateAt (y m)))) * (G.pools m).buyDeltaAt (y m) =
    (((G.pools m).kappaOracle * s +
      ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).buyRateAt (y r)) *
      (G.pools m).buyDeltaAt (y m) - 1) +
    (-G.aggKappa m * (G.pools m).buyRateAt (y m) * (G.pools m).buyDeltaAt (y m)) +
    (G.aggKappa m * dv) by field_simp; ring, Real.exp_add, Real.exp_add]; ring

private lemma multiplayerSellIntensity_opt_eq {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (m : Fin NPlayers) (s : ℝ)
    {y : ∀ r : Fin NPlayers, (G.pools r).NodeIdx}
    (hy : (y m).val < 2 * (G.pools m).reserveGrid.halfLen) (dv : ℝ) :
    multiplayerSellIntensity G m s 0 (multiplayerOptSellFee G m (y m) dv) y =
      (G.pools m).lamSell * Real.exp (-((G.pools m).kappaOracle * s +
        ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).sellRateAt (y r)) *
        (G.pools m).sellDeltaAt (y m) - 1) *
        Real.exp (G.aggKappa m * (G.pools m).sellRateAt (y m) * (G.pools m).sellDeltaAt (y m)) *
        Real.exp (G.aggKappa m * dv) := by
  have := IsMultiplayerMarket.pools_ok (G := G) m
  rw [multiplayerSellIntensity_apply, ite_eq_left hy, DexPool.feeSellRateAt_apply,
    multiplayerOptSellFee_apply, erase_sum_sub']
  have hk := (G.aggKappa_pos m).ne'; have hr := ((G.pools m).sellRateAt_pos hy).ne'
  have hd := ((G.pools m).sellDeltaAt_pos hy).ne'
  have hk_sum : ∑ x ∈ Finset.univ.erase m, G.kappaPair m x =
      G.aggKappa m - (G.pools m).kappaOracle := by
    rw [MultiplayerMarket.aggKappa_apply]; ring
  rw [hk_sum, show ((G.pools m).kappaOracle * ((1 - (1 - G.aggKappa m * dv) /
      (G.aggKappa m * (G.pools m).sellRateAt (y m) * (G.pools m).sellDeltaAt (y m))) *
      (G.pools m).sellRateAt (y m) - (s + 0)) +
      ((G.aggKappa m - (G.pools m).kappaOracle) * ((1 - (1 - G.aggKappa m * dv) /
        (G.aggKappa m * (G.pools m).sellRateAt (y m) * (G.pools m).sellDeltaAt (y m))) *
        (G.pools m).sellRateAt (y m)) -
        ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).sellRateAt (y r))) *
      (G.pools m).sellDeltaAt (y m) =
    (-((G.pools m).kappaOracle * s +
      ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).sellRateAt (y r)) *
      (G.pools m).sellDeltaAt (y m) - 1) +
    (G.aggKappa m * (G.pools m).sellRateAt (y m) * (G.pools m).sellDeltaAt (y m)) +
    (G.aggKappa m * dv) by field_simp; ring, Real.exp_add, Real.exp_add]; ring

/-- Reduction of `multiplayerCoupledHJBResidual` to the explicit exponential PDE. -/
theorem multiplayer_coupledHJB_reduced_eq {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (dv_dt d2v_ds2 : ℝ)
    (v : Fin NPlayers → (∀ r : Fin NPlayers, (G.pools r).NodeIdx) → ℝ)
    (s : ℝ) (y : ∀ r : Fin NPlayers, (G.pools r).NodeIdx) :
    let mFees : Fin NPlayers → ℝ := fun m ↦ multiplayerOptBuyFee G m (y m)
      (v m (Function.update y m ((G.pools m).buyNextIdx (y m))) - v m y)
    let pFees : Fin NPlayers → ℝ := fun m ↦ multiplayerOptSellFee G m (y m)
      (v m (Function.update y m ((G.pools m).sellNextIdx (y m))) - v m y)
    multiplayerCoupledHJBResidual G h dv_dt d2v_ds2 (v h) s mFees pFees y =
      dv_dt + (G.oracleVol ^ 2 / 2) * d2v_ds2 +
      (if 0 < (y h).val then ((G.pools h).lamBuy / G.aggKappa h) *
        Real.exp (((G.pools h).kappaOracle * s +
          (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
          G.aggKappa h * (G.pools h).buyRateAt (y h)) * (G.pools h).buyDeltaAt (y h) +
          G.aggKappa h * (v h (Function.update y h ((G.pools h).buyNextIdx (y h))) - v h y) - 1)
      else 0) +
      (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then
        ((G.pools h).lamSell / G.aggKappa h) *
        Real.exp ((G.aggKappa h * (G.pools h).sellRateAt (y h) - (G.pools h).kappaOracle * s -
          ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m)) *
          (G.pools h).sellDeltaAt (y h) +
          G.aggKappa h * (v h (Function.update y h ((G.pools h).sellNextIdx (y h))) - v h y) - 1)
      else 0) +
      (∑ m ∈ Finset.univ.erase h, if 0 < (y m).val then (G.pools m).lamBuy *
        Real.exp (((G.pools m).kappaOracle * s +
          ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).buyRateAt (y r)) *
          (G.pools m).buyDeltaAt (y m) - 1) *
        Real.exp (-G.aggKappa m * (G.pools m).buyRateAt (y m) * (G.pools m).buyDeltaAt (y m)) *
        Real.exp (G.aggKappa m *
          (v m (Function.update y m ((G.pools m).buyNextIdx (y m))) - v m y)) *
        (v h (Function.update y m ((G.pools m).buyNextIdx (y m))) - v h y) else 0) +
      (∑ m ∈ Finset.univ.erase h, if (y m).val < 2 * (G.pools m).reserveGrid.halfLen then
        (G.pools m).lamSell * Real.exp (-((G.pools m).kappaOracle * s +
          ∑ r ∈ Finset.univ.erase m, G.kappaPair m r * (G.pools r).sellRateAt (y r)) *
          (G.pools m).sellDeltaAt (y m) - 1) *
        Real.exp (G.aggKappa m * (G.pools m).sellRateAt (y m) * (G.pools m).sellDeltaAt (y m)) *
        Real.exp (G.aggKappa m *
          (v m (Function.update y m ((G.pools m).sellNextIdx (y m))) - v m y)) *
        (v h (Function.update y m ((G.pools m).sellNextIdx (y m))) - v h y) else 0) := by
  intro mFees pFees; rw [multiplayerCoupledHJBResidual_apply]; congr 1
  · congr 1
    · congr 1
      · congr 1; split_ifs with hy <;> [exact multiplayer_buySup_eq G h s hy _; rfl]
      · split_ifs with hy <;> [exact multiplayer_sellSup_eq G h s hy _; rfl]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hym <;> [rw [multiplayerBuyIntensity_opt_eq G m s hym]; rfl]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hym <;> [rw [multiplayerSellIntensity_opt_eq G m s hym]; rfl]

/-- Reduction of `multiplayerApproxHJBResidual` to the explicit exponential PDE. -/
theorem multiplayer_approxHJB_reduced_eq {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (dv_dt : ℝ)
    (v : (∀ m : Fin NPlayers, (G.pools m).NodeIdx) → ℝ)
    (s : ℝ) (y : ∀ m : Fin NPlayers, (G.pools m).NodeIdx) :
    multiplayerApproxHJBResidual G h dv_dt v s y =
      dv_dt + (if 0 < (y h).val then ((G.pools h).lamBuy / G.aggKappa h) *
        Real.exp (((G.pools h).kappaOracle * s +
          (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).buyRateAt (y m)) -
          G.aggKappa h * (G.pools h).buyRateAt (y h)) * (G.pools h).buyDeltaAt (y h) +
          G.aggKappa h * (v (Function.update y h ((G.pools h).buyNextIdx (y h))) - v y) - 1)
      else 0) +
      (if (y h).val < 2 * (G.pools h).reserveGrid.halfLen then
        ((G.pools h).lamSell / G.aggKappa h) *
        Real.exp ((G.aggKappa h * (G.pools h).sellRateAt (y h) - (G.pools h).kappaOracle * s -
          ∑ m ∈ Finset.univ.erase h, G.kappaPair h m * (G.pools m).sellRateAt (y m)) *
          (G.pools h).sellDeltaAt (y h) +
          G.aggKappa h * (v (Function.update y h ((G.pools h).sellNextIdx (y h))) - v y) - 1)
      else 0) := by
  rw [multiplayerApproxHJBResidual_apply]; congr 1
  · congr 1; split_ifs with hy <;> [exact multiplayer_buySup_eq G h s hy _; rfl]
  · split_ifs with hy <;> [exact multiplayer_sellSup_eq G h s hy _; rfl]

end HJBResiduals

/-! ### 4. Cole--Hopf Solution and Multi-Player Nash Equilibrium Theorem -/

section ColeHopfSolution

/-- Superdiagonal rate vector for the decoupled Cole--Hopf generator of player `h` in `G`. -/
@[expose] def multiplayerGenUp {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    Fin (2 * (G.pools h).reserveGrid.halfLen) → ℝ := fun r ↦
  (G.pools h).lamSell * Real.exp ((G.aggKappa h * (G.pools h).sellRateAt r.castSucc -
    (G.pools h).kappaOracle * s - ∑ m ∈ Finset.univ.erase h,
      if hm : m ≠ h then G.kappaPair h m * (G.pools m).sellRateAt (comp m hm) else 0) *
    (G.pools h).sellDeltaAt r.castSucc - 1)

/-- Definitional unfolding of `multiplayerGenUp`. -/
theorem multiplayerGenUp_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers) (h : Fin NPlayers)
    (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    multiplayerGenUp G h s comp = fun r ↦ (G.pools h).lamSell * Real.exp ((G.aggKappa h *
      (G.pools h).sellRateAt r.castSucc - (G.pools h).kappaOracle * s - ∑ m ∈ Finset.univ.erase h,
        if hm : m ≠ h then G.kappaPair h m * (G.pools m).sellRateAt (comp m hm) else 0) *
      (G.pools h).sellDeltaAt r.castSucc - 1) := rfl

/-- Evaluation formula for `multiplayerGenUp`. -/
@[simp, grind =] theorem multiplayerGenUp_apply {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    (r : Fin (2 * (G.pools h).reserveGrid.halfLen)) :
    multiplayerGenUp G h s comp r = (G.pools h).lamSell * Real.exp ((G.aggKappa h *
      (G.pools h).sellRateAt r.castSucc - (G.pools h).kappaOracle * s - ∑ m ∈ Finset.univ.erase h,
        if hm : m ≠ h then G.kappaPair h m * (G.pools m).sellRateAt (comp m hm) else 0) *
      (G.pools h).sellDeltaAt r.castSucc - 1) := rfl

/-- Subdiagonal rate vector for the decoupled Cole--Hopf generator of player `h` in `G`. -/
@[expose] def multiplayerGenDn {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    Fin (2 * (G.pools h).reserveGrid.halfLen) → ℝ := fun r ↦
  (G.pools h).lamBuy * Real.exp (((G.pools h).kappaOracle * s + (∑ m ∈ Finset.univ.erase h,
    if hm : m ≠ h then G.kappaPair h m * (G.pools m).buyRateAt (comp m hm) else 0) -
    G.aggKappa h * (G.pools h).buyRateAt r.succ) * (G.pools h).buyDeltaAt r.succ - 1)

/-- Definitional unfolding of `multiplayerGenDn`. -/
theorem multiplayerGenDn_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers) (h : Fin NPlayers)
    (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    multiplayerGenDn G h s comp = fun r ↦ (G.pools h).lamBuy * Real.exp
      (((G.pools h).kappaOracle * s + (∑ m ∈ Finset.univ.erase h, if hm : m ≠ h then
        G.kappaPair h m * (G.pools m).buyRateAt (comp m hm) else 0) -
        G.aggKappa h * (G.pools h).buyRateAt r.succ) * (G.pools h).buyDeltaAt r.succ - 1) := rfl

/-- Evaluation formula for `multiplayerGenDn`. -/
@[simp, grind =] theorem multiplayerGenDn_apply {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s : ℝ) (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    (r : Fin (2 * (G.pools h).reserveGrid.halfLen)) :
    multiplayerGenDn G h s comp r = (G.pools h).lamBuy * Real.exp
      (((G.pools h).kappaOracle * s + (∑ m ∈ Finset.univ.erase h, if hm : m ≠ h then
        G.kappaPair h m * (G.pools m).buyRateAt (comp m hm) else 0) -
        G.aggKappa h * (G.pools h).buyRateAt r.succ) * (G.pools h).buyDeltaAt r.succ - 1) := rfl

private lemma multiplayerGenUp_pos {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    (r : Fin (2 * (G.pools h).reserveGrid.halfLen)) : 0 < multiplayerGenUp G h s comp r :=
  have := IsMultiplayerMarket.pools_ok (G := G) h
  mul_pos IsCompetitivePool.lamSell_pos (Real.exp_pos _)

private lemma multiplayerGenDn_pos {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    (r : Fin (2 * (G.pools h).reserveGrid.halfLen)) : 0 < multiplayerGenDn G h s comp r :=
  have := IsMultiplayerMarket.pools_ok (G := G) h
  mul_pos IsCompetitivePool.lamBuy_pos (Real.exp_pos _)

/-- Cole--Hopf matrix-exponential weight `w^h(t, y^{h,i}, y^{-h})` for player `h`. -/
@[expose] def multiplayerApproxWeight {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s t : ℝ) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) : ℝ :=
  (NormedSpace.exp ((G.horizon - t) • Matrix.tridiagGenerator
    (multiplayerGenUp G h s comp) (multiplayerGenDn G h s comp)) *ᵥ (fun _ ↦ 1)) i

/-- Definitional unfolding of `multiplayerApproxWeight`. -/
theorem multiplayerApproxWeight_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s t : ℝ) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    multiplayerApproxWeight G h s t i comp = (NormedSpace.exp ((G.horizon - t) •
      Matrix.tridiagGenerator (multiplayerGenUp G h s comp) (multiplayerGenDn G h s comp)) *ᵥ
      (fun _ ↦ 1)) i := rfl

/-- Evaluation formula for `multiplayerApproxWeight`. -/
@[simp, grind =] theorem multiplayerApproxWeight_apply {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) (h : Fin NPlayers) (s t : ℝ) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    multiplayerApproxWeight G h s t i comp = (NormedSpace.exp ((G.horizon - t) •
      Matrix.tridiagGenerator (multiplayerGenUp G h s comp) (multiplayerGenDn G h s comp)) *ᵥ
      (fun _ ↦ 1)) i := rfl

/-- Explicit Cole--Hopf logarithmic value function `v^h(t, y^{h,i}, y^{-h}, cash)` for `h`. -/
@[expose] def multiplayerApproxValue {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s t : ℝ) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) (cash : ℝ) : ℝ :=
  Real.coleHopfLogValue (G.aggKappa h) (multiplayerApproxWeight G h s t i comp) cash

/-- Definitional unfolding of `multiplayerApproxValue`. -/
theorem multiplayerApproxValue_def {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    (h : Fin NPlayers) (s t : ℝ) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) (cash : ℝ) :
    multiplayerApproxValue G h s t i comp cash =
      cash + (1 / G.aggKappa h) * Real.log (multiplayerApproxWeight G h s t i comp) := rfl

/-- Evaluation formula for `multiplayerApproxValue`. -/
@[simp, grind =] theorem multiplayerApproxValue_apply {NPlayers : ℕ}
    (G : MultiplayerMarket NPlayers) (h : Fin NPlayers) (s t : ℝ) (i : (G.pools h).NodeIdx)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) (cash : ℝ) :
    multiplayerApproxValue G h s t i comp cash =
      cash + (1 / G.aggKappa h) * Real.log (multiplayerApproxWeight G h s t i comp) := rfl

private lemma multiplayerApproxValue_zero_pos {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx)
    {t : ℝ} (htT : t < G.horizon) (i : (G.pools h).NodeIdx) :
    0 < multiplayerApproxValue G h s t i comp 0 := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  set τ : ℝ := G.horizon - t; have hτ : 0 < τ := sub_pos.mpr htT
  let M_gen := Matrix.tridiagGenerator (multiplayerGenUp G h s comp) (multiplayerGenDn G h s comp)
  have hM_nn : ∀ r s', 0 ≤ M_gen r s' := Matrix.tridiagGenerator_nonneg
    (fun r ↦ (multiplayerGenUp_pos G h s comp r).le)
    (fun r ↦ (multiplayerGenDn_pos G h s comp r).le)
  have hsum_pos : 0 < ∑ k : (G.pools h).NodeIdx, M_gen i k := by
    have hN : 0 < (G.pools h).reserveGrid.halfLen := IsCompetitivePool.halfLen_pos
    rcases eq_or_lt_of_le (Nat.zero_le i.val) with _ | hipos
    · let r : Fin (2 * (G.pools h).reserveGrid.halfLen) := ⟨i.val, by omega⟩
      have he : M_gen i r.succ = multiplayerGenUp G h s comp r :=
        (congrArg (M_gen · r.succ) (Fin.ext (Fin.val_castSucc r))).symm.trans
          (Matrix.tridiagGenerator_castSucc_succ _ _ r)
      exact lt_of_lt_of_le (multiplayerGenUp_pos G h s comp r)
        (he ▸ Finset.single_le_sum (fun k _ ↦ hM_nn i k) (Finset.mem_univ r.succ))
    · let r : Fin (2 * (G.pools h).reserveGrid.halfLen) := ⟨i.val - 1, by omega⟩
      have he : M_gen i r.castSucc = multiplayerGenDn G h s comp r :=
        (congrArg (M_gen · r.castSucc) (Fin.ext (Nat.sub_add_cancel hipos))).symm.trans
          (Matrix.tridiagGenerator_succ_castSucc _ _ r)
      exact lt_of_lt_of_le (multiplayerGenDn_pos G h s comp r)
        (he ▸ Finset.single_le_sum (fun k _ ↦ hM_nn i k) (Finset.mem_univ r.castSucc))
  have hcol_gt (k : (G.pools h).NodeIdx) :
      (if i = k then (1 : ℝ) else 0) + τ * M_gen i k ≤ (NormedSpace.exp (τ • M_gen)) i k := by
    have hsum_k := Matrix.exp_series_hasSum_exp_apply (τ • M_gen) i k
    have hsub_le : (∑ n ∈ Finset.range 2, (Nat.factorial n : ℚ)⁻¹ • ((τ • M_gen) ^ n) i k) ≤
        (NormedSpace.exp (τ • M_gen)) i k := by
      rw [← hsum_k.tsum_eq]
      exact hsum_k.summable.sum_le_tsum (Finset.range 2) fun n _ ↦ smul_nonneg
        (inv_nonneg.mpr (Nat.cast_nonneg n.factorial)) (Matrix.pow_nonneg_of_nonneg
          (A := τ • M_gen) (fun r s' ↦ mul_nonneg hτ.le (hM_nn r s')) n i k)
    have hfin2 : (∑ n ∈ Finset.range 2, (Nat.factorial n : ℚ)⁻¹ • ((τ • M_gen) ^ n) i k) =
        (if i = k then (1 : ℝ) else 0) + τ * M_gen i k := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, Matrix.one_apply,
        Nat.factorial_one, pow_one, Matrix.smul_apply, smul_eq_mul, one_smul]
    rwa [hfin2] at hsub_le
  have hw_gt_one : 1 < multiplayerApproxWeight G h s t i comp := by
    rw [multiplayerApproxWeight_apply]; change 1 < ∑ k : (G.pools h).NodeIdx,
      (NormedSpace.exp (τ • M_gen)) i k * 1; simp only [mul_one]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (G.pools h).NodeIdx)) fun k _ ↦
      hcol_gt k
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i),
      ← Finset.mul_sum] at hs; linarith [mul_pos hτ hsum_pos]
  rw [multiplayerApproxValue_apply, zero_add]
  exact mul_pos (one_div_pos.mpr (G.aggKappa_pos h)) (Real.log_pos hw_gt_one)

/-- **Multi-player approximate Nash equilibrium theorem**: for any competitive multi-player market
`G`, player `h`, oracle parameter `s`, and competitor inventory profile `comp`,
`multiplayerApproxValue` satisfies the terminal condition, the approximated HJB PDE for all
`t ≤ G.horizon` and `cash : ℝ`, strict positivity at zero cash for `t < G.horizon`, and
cash-invariant feedback fee optimality at `multiplayerOptBuyFee` and `multiplayerOptSellFee`. -/
theorem multiplayer_nash_equilibrium_theorem {NPlayers : ℕ} (G : MultiplayerMarket NPlayers)
    [IsMultiplayerMarket G] (h : Fin NPlayers) (s : ℝ)
    (comp : ∀ m : Fin NPlayers, m ≠ h → (G.pools m).NodeIdx) :
    (∀ (i : (G.pools h).NodeIdx) (cash : ℝ),
      multiplayerApproxValue G h s G.horizon i comp cash = cash) ∧
    (∀ t ≤ G.horizon, ∀ (i : (G.pools h).NodeIdx) (cash : ℝ),
      ∃ dV_dt : ℝ,
        HasDerivAt (fun u ↦ multiplayerApproxValue G h s u i comp cash) dV_dt t ∧
        multiplayerApproxHJBResidual G h dV_dt
          (fun y' ↦ multiplayerApproxValue G h s t (y' h) (fun m _ ↦ y' m) cash)
          s (multiplayerState h i comp) = 0) ∧
    (∀ t < G.horizon, ∀ i : (G.pools h).NodeIdx,
      0 < multiplayerApproxValue G h s t i comp 0) ∧
    (∀ t ≤ G.horizon, ∀ (i : (G.pools h).NodeIdx) (cash : ℝ),
      let y := multiplayerState h i comp
      let dvBuy := multiplayerApproxValue G h s t ((G.pools h).buyNextIdx i) comp cash -
        multiplayerApproxValue G h s t i comp cash
      let dvSell := multiplayerApproxValue G h s t ((G.pools h).sellNextIdx i) comp cash -
        multiplayerApproxValue G h s t i comp cash
      (0 < i.val →
        multiplayerBuyIntensity G h s 0 (multiplayerOptBuyFee G h i dvBuy) y *
          (dvBuy + multiplayerOptBuyFee G h i dvBuy *
            (G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i) =
        ⨆ mFee : ℝ, multiplayerBuyIntensity G h s 0 mFee y *
          (dvBuy + mFee * (G.pools h).buyRateAt i * (G.pools h).buyDeltaAt i)) ∧
      (i.val < 2 * (G.pools h).reserveGrid.halfLen →
        multiplayerSellIntensity G h s 0 (multiplayerOptSellFee G h i dvSell) y *
          (dvSell + multiplayerOptSellFee G h i dvSell *
            (G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i) =
        ⨆ pFee : ℝ, multiplayerSellIntensity G h s 0 pFee y *
          (dvSell + pFee * (G.pools h).sellRateAt i * (G.pools h).sellDeltaAt i)) ∧
      (∀ cash' : ℝ,
        multiplayerOptBuyFee G h i dvBuy = multiplayerOptBuyFee G h i
          (multiplayerApproxValue G h s t ((G.pools h).buyNextIdx i) comp cash' -
            multiplayerApproxValue G h s t i comp cash') ∧
        multiplayerOptSellFee G h i dvSell = multiplayerOptSellFee G h i
          (multiplayerApproxValue G h s t ((G.pools h).sellNextIdx i) comp cash' -
            multiplayerApproxValue G h s t i comp cash'))) := by
  have := IsMultiplayerMarket.pools_ok (G := G) h
  have hα_nn := fun r ↦ (multiplayerGenUp_pos G h s comp r).le
  have hβ_nn := fun r ↦ (multiplayerGenDn_pos G h s comp r).le
  refine ⟨fun i cash ↦ ?_, fun t htT i cash ↦ ?_,
    fun t htT i ↦ multiplayerApproxValue_zero_pos G h s comp htT i, fun t _ i cash ↦ ?_⟩
  · simp [multiplayerApproxValue_apply, multiplayerApproxWeight_apply]
  · have hode := Matrix.hasDerivAt_coleHopfLogValue_exp_sub_smul (multiplayerGenUp G h s comp)
      (multiplayerGenDn G h s comp) hα_nn hβ_nn (G.aggKappa_pos h).ne' G.horizon t htT cash i
    refine ⟨_, hode, ?_⟩
    rw [multiplayer_approxHJB_reduced_eq]
    set y := multiplayerState h i comp
    have hyh : y h = i := multiplayerState_self h i comp
    have hhv : ∀ i' : (G.pools h).NodeIdx,
        multiplayerApproxValue G h s t ((Function.update y h i') h)
          (fun m _ ↦ Function.update y h i' m) cash =
        multiplayerApproxValue G h s t i' comp cash := fun i' ↦ by
      rw [show (Function.update y h i') h = i' from Function.update_self h i' y,
        show (fun m (_ : m ≠ h) ↦ Function.update y h i' m) = comp from funext fun m ↦
          funext fun hm ↦
            (Function.update_of_ne hm i' y).trans (multiplayerState_of_ne h i comp hm)]
    have hvy : multiplayerApproxValue G h s t (y h) (fun m _ ↦ y m) cash =
        multiplayerApproxValue G h s t i comp cash := by
      rw [hyh, show (fun m (_ : m ≠ h) ↦ y m) = comp from funext fun m ↦
        funext fun hm ↦ multiplayerState_of_ne h i comp hm]
    have hsum_eq (rate : ∀ m, (G.pools m).NodeIdx → ℝ) :
        (∑ m ∈ Finset.univ.erase h, G.kappaPair h m * rate m (y m)) =
        ∑ m ∈ Finset.univ.erase h,
          if hm : m ≠ h then G.kappaPair h m * rate m (comp m hm) else 0 :=
      Finset.sum_congr rfl fun m hm ↦ by
        have hne := (Finset.mem_erase.mp hm).1
        rw [dite_eq_left hne]
        exact congrArg (G.kappaPair h m * rate m ·) (multiplayerState_of_ne h i comp hne)
    have hrew_goal : ∀ a b c d : ℝ, b = d → c = a → -(a + d) + b + c = 0 := by
      intro a b c d h1 h2; subst h1 h2; ring
    refine hrew_goal _ _ _ _ ?_ ?_
    · by_cases hdn : 0 < i.val
      · rw [ite_eq_left (hyh ▸ hdn), dite_eq_left hdn, hhv, hvy, hyh]
        have hr_succ : (⟨i.val - 1, by omega⟩ :
            Fin (2 * (G.pools h).reserveGrid.halfLen)).succ = i := Fin.ext (Nat.sub_add_cancel hdn)
        rw [show (G.pools h).buyNextIdx i = ⟨i.val - 1, by omega⟩ from rfl,
          multiplayerGenDn_apply, hr_succ, hsum_eq (fun m ↦ (G.pools m).buyRateAt),
          div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
        simp only [Real.coleHopfLogValue_apply, multiplayerApproxValue_apply,
          multiplayerApproxWeight_apply]; congr 3; ring
      · rw [ite_eq_right (hyh ▸ hdn), dite_eq_right hdn]
    · by_cases hup : i.val < 2 * (G.pools h).reserveGrid.halfLen
      · rw [ite_eq_left (hyh ▸ hup), dite_eq_left hup, hhv, hvy, hyh]
        have hsn : (G.pools h).sellNextIdx i = ⟨i.val + 1, by omega⟩ := by
          rw [DexPool.sellNextIdx_apply, dite_eq_left hup]
        have hr_cs : (⟨i.val, hup⟩ : Fin (2 * (G.pools h).reserveGrid.halfLen)).castSucc = i :=
          Fin.ext (Fin.val_castSucc _)
        rw [hsn, multiplayerGenUp_apply, hr_cs, hsum_eq (fun m ↦ (G.pools m).sellRateAt),
          div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add]
        simp only [Real.coleHopfLogValue_apply, multiplayerApproxValue_apply,
          multiplayerApproxWeight_apply]; congr 3; ring
      · rw [ite_eq_right (hyh ▸ hup), dite_eq_right hup]
  · intro y dvBuy dvSell; have hyh : y h = i := multiplayerState_self h i comp
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_, fun cash' ↦ ?_⟩
    · have hopt := (multiplayer_buyOpt_iff G h s (hyh ▸ hi) dvBuy
        (multiplayerOptBuyFee G h i dvBuy)).mpr (by rw [hyh])
      simpa only [hyh] using hopt
    · have hopt := (multiplayer_sellOpt_iff G h s (hyh ▸ hi) dvSell
        (multiplayerOptSellFee G h i dvSell)).mpr (by rw [hyh])
      simpa only [hyh] using hopt
    · simp only [dvBuy, dvSell, multiplayerOptBuyFee_apply, multiplayerOptSellFee_apply,
        multiplayerApproxValue_apply]
      constructor <;> congr 2 <;> ring

end ColeHopfSolution

/-! ### 5. Calibrated Three-Player CPMM Market (Appendix B) -/

section ThreePlayerCalibration

/-- Single symmetric CPMM pool in the three-player split-depth benchmark (`p = 5000 / 3`,
`z₀ = 100`, `δ = 1 / 10`, `N = 20`, `λ = 100`, `k = 2`). -/
def sectionBThreePlayerPool : DexPool :=
  cpmmPool (5000 / 3) 100 (1 / 10) 20 100 100 2 2

/-- Definitional unfolding of `sectionBThreePlayerPool`. -/
theorem sectionBThreePlayerPool_def :
    sectionBThreePlayerPool = cpmmPool (5000 / 3) 100 (1 / 10) 20 100 100 2 2 := by rfl

/-- Evaluation formula for `sectionBThreePlayerPool`. -/
@[simp, grind =] theorem sectionBThreePlayerPool_apply :
    sectionBThreePlayerPool = cpmmPool (5000 / 3) 100 (1 / 10) 20 100 100 2 2 := by rfl

/-- Symmetric three-player (`NPlayers = 3`) CPMM market (`T = 1`, `S₀ = 100`, `σ = 2`,
`k^{h,m} = 2` for `m ≠ h`). -/
def sectionBThreePlayerMarket : MultiplayerMarket 3 where
  horizon := 1
  pools := fun _ ↦ sectionBThreePlayerPool
  kappaPair := fun h m ↦ if h = m then 0 else 2
  oracleInit := 100
  oracleVol := 2

/-- Definitional unfolding of `sectionBThreePlayerMarket`. -/
theorem sectionBThreePlayerMarket_def :
    sectionBThreePlayerMarket =
      ⟨1, fun _ ↦ sectionBThreePlayerPool, fun h m ↦ if h = m then 0 else 2, 100, 2⟩ := by rfl

/-- Evaluation formula for `sectionBThreePlayerMarket`. -/
@[simp, grind =] theorem sectionBThreePlayerMarket_apply :
    sectionBThreePlayerMarket =
      ⟨1, fun _ ↦ sectionBThreePlayerPool, fun h m ↦ if h = m then 0 else 2, 100, 2⟩ := by rfl

/-- `sectionBThreePlayerMarket` satisfies all hypotheses of `IsMultiplayerMarket`. -/
instance isMultiplayerMarket_sectionBThreePlayerMarket :
    IsMultiplayerMarket sectionBThreePlayerMarket where
  horizon_pos := by rw [sectionBThreePlayerMarket_apply]; norm_num
  pools_ok _ := by
    rw [sectionBThreePlayerMarket_apply]
    dsimp only
    rw [sectionBThreePlayerPool_apply]
    exact isCompetitivePool_cpmmPool (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  kappaPair_pos h m hm := by
    rw [sectionBThreePlayerMarket_apply]
    dsimp only
    rw [ite_eq_right hm.symm]
    norm_num

/-- Concrete instantiation of `multiplayer_nash_equilibrium_theorem` on the symmetric three-player
CPMM market `sectionBThreePlayerMarket`: for every player `h : Fin 3`, `multiplayerApproxValue`
solves the approximated HJB equation on `[0, 1]` and is strictly positive at zero initial cash for
`t < 1`. -/
theorem sectionB_threePlayer_nash_equilibrium (h : Fin 3) (s : ℝ)
    (comp : ∀ m : Fin 3, m ≠ h → (sectionBThreePlayerMarket.pools m).NodeIdx) :
    (∀ (i : (sectionBThreePlayerMarket.pools h).NodeIdx) (cash : ℝ),
      multiplayerApproxValue sectionBThreePlayerMarket h s
        sectionBThreePlayerMarket.horizon i comp cash = cash) ∧
    (∀ t ≤ sectionBThreePlayerMarket.horizon,
      ∀ (i : (sectionBThreePlayerMarket.pools h).NodeIdx) (cash : ℝ),
        ∃ dV_dt : ℝ,
          HasDerivAt
            (fun u ↦ multiplayerApproxValue sectionBThreePlayerMarket h s u i comp cash) dV_dt t ∧
          multiplayerApproxHJBResidual sectionBThreePlayerMarket h dV_dt
            (fun y' ↦ multiplayerApproxValue sectionBThreePlayerMarket h s t
              (y' h) (fun m _ ↦ y' m) cash)
            s (multiplayerState h i comp) = 0) ∧
    (∀ t < sectionBThreePlayerMarket.horizon,
      ∀ i : (sectionBThreePlayerMarket.pools h).NodeIdx,
        0 < multiplayerApproxValue sectionBThreePlayerMarket h s t i comp 0) := by
  have hthm := multiplayer_nash_equilibrium_theorem sectionBThreePlayerMarket h s comp
  exact ⟨hthm.1, hthm.2.1, hthm.2.2.1⟩

end ThreePlayerCalibration

end Papers.arxiv_2603_09669

end
