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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# KKT System and Lagrangian Sufficiency for the Exact LP

This module formalizes the Karush--Kuhn--Tucker (KKT) optimality system and Lagrangian sufficiency
for the exact linear programming reformulation `\eqref{eq:lp}` of `arXiv:2606.14050`.

## Main declarations

- `Papers.arxiv_2606_14050.IsExactLPKKT`: complete KKT primal-dual system (primal
  feasibility, dual nonnegativity, Lagrangian stationarity, and complementary slackness) for the
  exact LP reformulation using the sign-consistent opportunity-cost multiplier convention.
- `Papers.arxiv_2606_14050.isExactLPOptimal_of_isExactLPKKT`: KKT sufficiency proving that every
  primal-dual tuple satisfying `IsExactLPKKT` is primal optimal for `\eqref{eq:lp}`.

## Source correspondence

Compiled source in `Introduction.tex` and
`Appendix.tex` (`arXiv:2606.14050`):
- `\label{eq:lp}` (`Introduction.tex:291-338`): primal constraints and dual variable pairing.
- Proof of `\label{thm:kkt_bangbang}` (`Appendix.tex:118-153`): Lagrangian `ℒ` and KKT
  stationarity / complementary slackness system.

## Formalization Notes

See `README.md#formalization-notes`: the SoC equality term in the Appendix B Lagrangian
(`Appendix.tex:137-143`) carries a reversed sign relative to the sell/buy stationarity equations
(`Appendix.tex:245-340`). Here the SoC equality residual enters with `-\lambda_t^{\mathrm{opp}}`,
making `-\lambda_t^{\mathrm{opp}} + \lambda_{t+1}^{\mathrm{opp}} - \overline{\mu}_t +
\underline{\mu}_t = 0` consistent with sell/buy stationarity and yielding
`\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^T (\underline{\mu}_\tau^\star -
\overline{\mu}_\tau^\star)`.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### KKT optimality predicate for the exact LP reformulation -/

section ExactLPKKTSystem

/-- Complete Karush--Kuhn--Tucker (KKT) primal-dual optimality system for the exact LP
reformulation `\eqref{eq:lp}`, recording primal feasibility, dual sign constraints,
stationarity of the sign-consistent Lagrangian `ℒ`, and complementary slackness. -/
@[expose] def IsExactLPKKT {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η s₀ sMin sMax xMax α θ : ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ)
    (κ γ δ : Ω → ℝ)
    (lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin T → ℝ)
    (nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ) : Prop :=
  IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z ∧
  (∀ ω : Ω, 0 ≤ γ ω ∧ 0 ≤ δ ω) ∧
  (∀ t : Fin T,
    0 ≤ muMin t ∧ 0 ≤ muMax t ∧ 0 ≤ nuSellMax t ∧ 0 ≤ nuBuyMax t ∧
    (∀ n : Fin (nSell t), 0 ≤ nuSellMin t n) ∧
    (∀ n : Fin (nBuy t), 0 ≤ nuBuyMin t n)) ∧
  (∀ ω : Ω, -((1 - θ) / (1 - α)) * π ω + γ ω + δ ω = 0) ∧
  (-(1 - θ) + ∑ ω : Ω, γ ω = 0) ∧
  (∀ ω : Ω, θ * π ω - κ ω + γ ω = 0) ∧
  (∀ (t : Fin T) (hlt : t.1 + 1 < T),
    -lambdaOpp t + lambdaOpp ⟨t.1 + 1, hlt⟩ - muMax t + muMin t = 0) ∧
  (∀ (t : Fin T), t.1 + 1 = T →
    -lambdaOpp t - muMax t + muMin t = 0) ∧
  (∀ (t : Fin T) (n : Fin (nSell t)),
    (∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) -
      (1 / η) * lambdaOpp t * (∑ ω : Ω, π ω * bSell t ω n) +
      nuSellMin t n - nuSellMax t = 0) ∧
  (∀ (t : Fin T) (n : Fin (nBuy t)),
    -(∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) +
      η * lambdaOpp t * (∑ ω : Ω, π ω * bBuy t ω n) +
      nuBuyMin t n - nuBuyMax t = 0) ∧
  (∀ ω : Ω, γ ω * (z ω + lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω + τ) = 0) ∧
  (∀ ω : Ω, δ ω * z ω = 0) ∧
  (∀ t : Fin T, muMax t * (sMax - s t.succ) = 0) ∧
  (∀ t : Fin T, muMin t * (s t.succ - sMin) = 0) ∧
  (∀ t : Fin T, nuSellMax t * (xMax - ∑ n : Fin (nSell t), xSell t n) = 0) ∧
  (∀ t : Fin T, nuBuyMax t * (xMax - ∑ n : Fin (nBuy t), xBuy t n) = 0) ∧
  (∀ (t : Fin T) (n : Fin (nSell t)), nuSellMin t n * xSell t n = 0) ∧
  (∀ (t : Fin T) (n : Fin (nBuy t)), nuBuyMin t n * xBuy t n = 0)

end ExactLPKKTSystem

/-! ### Private Lagrangian identities -/

section PrivateHelpers

private noncomputable def exactLPLagrangian {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (η sMin sMax xMax α θ : ℝ)
    (κ γ δ : Ω → ℝ)
    (lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin T → ℝ)
    (nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (xSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (s : Fin (T + 1) → ℝ) (τ : ℝ) (z : Ω → ℝ) : ℝ :=
  let r := lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy
  meanCVaRObjective α θ π r τ z +
  (∑ ω : Ω, κ ω * (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω - r ω)) +
  (∑ ω : Ω, γ ω * (z ω + r ω + τ)) +
  (∑ ω : Ω, δ ω * z ω) -
  (∑ t : Fin T, lambdaOpp t *
    (s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
      (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
        (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n)))) +
  (∑ t : Fin T, muMax t * (sMax - s t.succ)) +
  (∑ t : Fin T, muMin t * (s t.succ - sMin)) +
  (∑ t : Fin T, nuSellMax t * (xMax - ∑ n : Fin (nSell t), xSell t n)) +
  (∑ t : Fin T, nuBuyMax t * (xMax - ∑ n : Fin (nBuy t), xBuy t n)) +
  (∑ t : Fin T, ∑ n : Fin (nSell t), nuSellMin t n * xSell t n) +
  (∑ t : Fin T, ∑ n : Fin (nBuy t), nuBuyMin t n * xBuy t n)

private lemma soc_telescoping_sum {T : ℕ} (lambdaOpp : Fin T → ℝ) (s : Fin (T + 1) → ℝ) :
    -(∑ t : Fin T, lambdaOpp t * (s t.succ - s t.castSucc)) =
      (if hT : 0 < T then lambdaOpp ⟨0, hT⟩ else 0) * s 0 +
        ∑ t : Fin T,
          (if h : t.1 + 1 < T then -lambdaOpp t + lambdaOpp ⟨t.1 + 1, h⟩ else -lambdaOpp t) *
            s t.succ := by
  cases T with
  | zero => simp
  | succ n =>
    have hsplit :
        -(∑ t : Fin (n + 1), lambdaOpp t * (s t.succ - s t.castSucc)) =
        (∑ t : Fin (n + 1), lambdaOpp t * s t.castSucc) -
          (∑ t : Fin (n + 1), lambdaOpp t * s t.succ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsplit, Fin.sum_univ_succ]
    have hcast0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hsucc_cast : ∀ i : Fin n, i.succ.castSucc = i.castSucc.succ := fun i ↦ by
      ext; simp
    have hzero : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    simp only [Nat.zero_lt_succ, ↓reduceDIte]
    rw [hcast0, hzero, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast_rhs :
        (if h : (Fin.last n).1 + 1 < n + 1 then
          -lambdaOpp (Fin.last n) + lambdaOpp ⟨(Fin.last n).1 + 1, h⟩
         else -lambdaOpp (Fin.last n)) * s (Fin.last n).succ =
        -lambdaOpp (Fin.last n) * s (Fin.last n).succ := by
      simp
    rw [hlast_rhs]
    have hfront :
        (∑ x : Fin n,
          (if h : x.castSucc.1 + 1 < n + 1 then
            -lambdaOpp x.castSucc + lambdaOpp ⟨x.castSucc.1 + 1, h⟩
           else -lambdaOpp x.castSucc) * s x.castSucc.succ) =
        (∑ x : Fin n, lambdaOpp x.succ * s x.castSucc.succ) -
          (∑ x : Fin n, lambdaOpp x.castSucc * s x.castSucc.succ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hlt : x.castSucc.1 + 1 < n + 1 := Nat.succ_lt_succ x.2
      have hidx : (⟨x.castSucc.1 + 1, hlt⟩ : Fin (n + 1)) = x.succ := by
        ext; simp
      rw [dite_eq_left hlt, hidx]
      ring
    rw [hfront]
    have hsum_succ :
        (∑ i : Fin n, lambdaOpp i.succ * s i.succ.castSucc) =
          ∑ i : Fin n, lambdaOpp i.succ * s i.castSucc.succ :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsucc_cast i]
    rw [hsum_succ]
    ring

private lemma exactLPLagrangian_eq_of_stationarity {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ}
    {bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ}
    {η s₀ sMin sMax xMax α θ : ℝ}
    {κ γ δ : Ω → ℝ}
    {lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin T → ℝ}
    {nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    (hzStat : ∀ ω : Ω, -((1 - θ) / (1 - α)) * π ω + γ ω + δ ω = 0)
    (htauStat : -(1 - θ) + ∑ ω : Ω, γ ω = 0)
    (hrStat : ∀ ω : Ω, θ * π ω - κ ω + γ ω = 0)
    (hsStat1 : ∀ (t : Fin T) (hlt : t.1 + 1 < T),
      -lambdaOpp t + lambdaOpp ⟨t.1 + 1, hlt⟩ - muMax t + muMin t = 0)
    (hsStat2 : ∀ (t : Fin T), t.1 + 1 = T →
      -lambdaOpp t - muMax t + muMin t = 0)
    (hxSellStat : ∀ (t : Fin T) (n : Fin (nSell t)),
      (∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) -
        (1 / η) * lambdaOpp t * (∑ ω : Ω, π ω * bSell t ω n) +
        nuSellMin t n - nuSellMax t = 0)
    (hxBuyStat : ∀ (t : Fin T) (n : Fin (nBuy t)),
      -(∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) +
        η * lambdaOpp t * (∑ ω : Ω, π ω * bBuy t ω n) +
        nuBuyMin t n - nuBuyMax t = 0)
    {xSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} (hs0 : s 0 = s₀) (τ : ℝ) (z : Ω → ℝ) :
    exactLPLagrangian π lambdaDA bSell bBuy η sMin sMax xMax α θ
        κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin
        xSell xBuy s τ z =
      (if hT : 0 < T then lambdaOpp ⟨0, hT⟩ else 0) * s₀ +
        (∑ t : Fin T, muMax t * sMax) -
        (∑ t : Fin T, muMin t * sMin) +
        (∑ t : Fin T, nuSellMax t * xMax) +
        (∑ t : Fin T, nuBuyMax t * xMax) := by
  dsimp only [exactLPLagrangian]
  rw [meanCVaRObjective_def, cvarLoss_def]
  have hrTerms :
      θ * (∑ ω : Ω, π ω * lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω) +
        (∑ ω : Ω, γ ω * lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω) =
      ∑ ω : Ω, κ ω * lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    linear_combination lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω * hrStat ω
  have hzTerms :
      -(1 - θ) * ((1 / (1 - α)) * ∑ ω : Ω, π ω * z ω) +
        (∑ ω : Ω, γ ω * z ω) + (∑ ω : Ω, δ ω * z ω) = 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    linear_combination z ω * hzStat ω
  have htauTerms : -(1 - θ) * τ + ∑ ω : Ω, γ ω * τ = 0 := by
    rw [← Finset.sum_mul]
    linear_combination τ * htauStat
  have hsTerms :
      -(∑ t : Fin T, lambdaOpp t * (s t.succ - s t.castSucc)) +
        (∑ t : Fin T, muMax t * (sMax - s t.succ)) +
        (∑ t : Fin T, muMin t * (s t.succ - sMin)) =
      (if hT : 0 < T then lambdaOpp ⟨0, hT⟩ else 0) * s₀ +
        (∑ t : Fin T, muMax t * sMax) - (∑ t : Fin T, muMin t * sMin) := by
    rw [soc_telescoping_sum, hs0]
    have hsum0 :
        (∑ t : Fin T,
          ((if h : t.1 + 1 < T then -lambdaOpp t + lambdaOpp ⟨t.1 + 1, h⟩ else -lambdaOpp t) -
            muMax t + muMin t) * s t.succ) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      split_ifs with hlt
      · rw [hsStat1 t hlt, zero_mul]
      · have heq : t.1 + 1 = T := Nat.le_antisymm t.2 (Nat.not_lt.mp hlt)
        rw [hsStat2 t heq, zero_mul]
    have hsplit :
        (∑ t : Fin T,
          (if h : t.1 + 1 < T then -lambdaOpp t + lambdaOpp ⟨t.1 + 1, h⟩ else -lambdaOpp t) *
            s t.succ) +
        (∑ t : Fin T, muMax t * (sMax - s t.succ)) +
        (∑ t : Fin T, muMin t * (s t.succ - sMin)) =
        (∑ t : Fin T,
          ((if h : t.1 + 1 < T then -lambdaOpp t + lambdaOpp ⟨t.1 + 1, h⟩ else -lambdaOpp t) -
            muMax t + muMin t) * s t.succ) +
        (∑ t : Fin T, muMax t * sMax) - (∑ t : Fin T, muMin t * sMin) := by
      simp only [sub_mul, add_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    linarith
  have hrevExpand :
      (∑ ω : Ω, κ ω * lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω) =
      (∑ t : Fin T, ∑ n : Fin (nSell t),
        (∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) * xSell t n) -
      (∑ t : Fin T, ∑ n : Fin (nBuy t),
        (∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) * xBuy t n) := by
    simp only [lpScenarioRevenue_def, Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
  have hxSellTerms :
      (∑ t : Fin T, ∑ n : Fin (nSell t),
        (∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) * xSell t n) -
      (∑ t : Fin T, lambdaOpp t *
        (∑ ω : Ω, π ω * ((1 / η) * ∑ n : Fin (nSell t), bSell t ω n * xSell t n))) +
      (∑ t : Fin T, nuSellMax t * (xMax - ∑ n : Fin (nSell t), xSell t n)) +
      (∑ t : Fin T, ∑ n : Fin (nSell t), nuSellMin t n * xSell t n) =
      ∑ t : Fin T, nuSellMax t * xMax := by
    have h0 :
        (∑ t : Fin T, ∑ n : Fin (nSell t),
          ((∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) -
            (1 / η) * lambdaOpp t * (∑ ω : Ω, π ω * bSell t ω n) +
            nuSellMin t n - nuSellMax t) * xSell t n) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [hxSellStat t n, zero_mul]
    have hrearr :
        (∑ t : Fin T, ∑ n : Fin (nSell t),
          (∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) * xSell t n) -
        (∑ t : Fin T, lambdaOpp t *
          (∑ ω : Ω, π ω * ((1 / η) * ∑ n : Fin (nSell t), bSell t ω n * xSell t n))) +
        (∑ t : Fin T, nuSellMax t * (xMax - ∑ n : Fin (nSell t), xSell t n)) +
        (∑ t : Fin T, ∑ n : Fin (nSell t), nuSellMin t n * xSell t n) =
        (∑ t : Fin T, ∑ n : Fin (nSell t),
          ((∑ ω : Ω, κ ω * bSell t ω n * lambdaDA t ω) -
            (1 / η) * lambdaOpp t * (∑ ω : Ω, π ω * bSell t ω n) +
            nuSellMin t n - nuSellMax t) * xSell t n) +
        ∑ t : Fin T, nuSellMax t * xMax := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [sub_mul, add_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum, Finset.sum_mul]
      have hswap :
          (∑ x : Ω, ∑ x_1 : Fin (nSell t),
            lambdaOpp t * (π x * ((1 / η) * (bSell t x x_1 * xSell t x_1)))) =
          ∑ x : Fin (nSell t), ∑ x_1 : Ω,
            (1 / η) * lambdaOpp t * (π x_1 * bSell t x_1 x) * xSell t x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hswap]
      ring
    linarith
  have hxBuyTerms :
      -(∑ t : Fin T, ∑ n : Fin (nBuy t),
        (∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) * xBuy t n) +
      (∑ t : Fin T, lambdaOpp t *
        (∑ ω : Ω, π ω * (η * ∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n))) +
      (∑ t : Fin T, nuBuyMax t * (xMax - ∑ n : Fin (nBuy t), xBuy t n)) +
      (∑ t : Fin T, ∑ n : Fin (nBuy t), nuBuyMin t n * xBuy t n) =
      ∑ t : Fin T, nuBuyMax t * xMax := by
    have h0 :
        (∑ t : Fin T, ∑ n : Fin (nBuy t),
          (-(∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) +
            η * lambdaOpp t * (∑ ω : Ω, π ω * bBuy t ω n) +
            nuBuyMin t n - nuBuyMax t) * xBuy t n) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
      rw [hxBuyStat t n, zero_mul]
    have hrearr :
        -(∑ t : Fin T, ∑ n : Fin (nBuy t),
          (∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) * xBuy t n) +
        (∑ t : Fin T, lambdaOpp t *
          (∑ ω : Ω, π ω * (η * ∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n))) +
        (∑ t : Fin T, nuBuyMax t * (xMax - ∑ n : Fin (nBuy t), xBuy t n)) +
        (∑ t : Fin T, ∑ n : Fin (nBuy t), nuBuyMin t n * xBuy t n) =
        (∑ t : Fin T, ∑ n : Fin (nBuy t),
          (-(∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) +
            η * lambdaOpp t * (∑ ω : Ω, π ω * bBuy t ω n) +
            nuBuyMin t n - nuBuyMax t) * xBuy t n) +
        ∑ t : Fin T, nuBuyMax t * xMax := by
      have hneg :
          -(∑ t : Fin T, ∑ n : Fin (nBuy t),
            (∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) * xBuy t n) =
          ∑ t : Fin T, -(∑ n : Fin (nBuy t),
            (∑ ω : Ω, κ ω * bBuy t ω n * lambdaDA t ω) * xBuy t n) := by
        rw [Finset.sum_neg_distrib]
      rw [hneg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [sub_mul, add_mul, mul_sub, neg_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
      have hswap :
          (∑ x : Ω, ∑ x_1 : Fin (nBuy t),
            lambdaOpp t * (π x * (η * (bBuy t x x_1 * xBuy t x_1)))) =
          ∑ x : Fin (nBuy t), ∑ x_1 : Ω,
            η * lambdaOpp t * (π x_1 * bBuy t x_1 x) * xBuy t x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hswap]
      ring
    linarith
  have h0_rev :
      (∑ ω : Ω, κ ω * (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω -
        lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω)) = 0 := by simp
  have hsoc_split :
      -(∑ t : Fin T, lambdaOpp t *
        (s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
          (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
            (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n)))) =
      -(∑ t : Fin T, lambdaOpp t * (s t.succ - s t.castSucc)) +
      (∑ t : Fin T, lambdaOpp t *
        (∑ ω : Ω, π ω * (η * ∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n))) -
      (∑ t : Fin T, lambdaOpp t *
        (∑ ω : Ω, π ω * ((1 / η) * ∑ n : Fin (nSell t), bSell t ω n * xSell t n))) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hgamma_split :
      (∑ ω : Ω, γ ω * (z ω + lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω + τ)) =
      (∑ ω : Ω, γ ω * z ω) +
        (∑ ω : Ω, γ ω * lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω) +
        (∑ ω : Ω, γ ω * τ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [h0_rev, add_zero, hgamma_split]
  linarith [hrTerms, hzTerms, htauTerms, hsTerms, hxSellTerms, hxBuyTerms, hrevExpand, hsoc_split]

end PrivateHelpers

/-! ### KKT sufficiency theorem -/

section ExactLPKKTSufficiency

/-- **KKT sufficiency for the exact LP reformulation**: any primal-dual tuple satisfying the
complete KKT conditions `IsExactLPKKT` is primal optimal for `\eqref{eq:lp}`. -/
theorem isExactLPOptimal_of_isExactLPKKT {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ}
    {bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ}
    {η s₀ sMin sMax xMax α θ : ℝ}
    {xSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    {κ γ δ : Ω → ℝ}
    {lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin T → ℝ}
    {nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    (hkkt : IsExactLPKKT π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin) :
    IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z := by
  obtain ⟨hfeas, hdualSign1, hdualSign2, hzStat, htauStat, hrStat, hsStat1, hsStat2,
    hxSellStat, hxBuyStat, hcsGamma, hcsDelta, hcsMuMax, hcsMuMin,
    hcsNuSellMax, hcsNuBuyMax, hcsNuSellMin, hcsNuBuyMin⟩ := hkkt
  refine ⟨hfeas, fun xSell' xBuy' s' τ' z' hfeas' ↦ ?_⟩
  have hL_eq :
      exactLPLagrangian π lambdaDA bSell bBuy η sMin sMax xMax α θ
          κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin
          xSell xBuy s τ z =
        exactLPLagrangian π lambdaDA bSell bBuy η sMin sMax xMax α θ
          κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin
          xSell' xBuy' s' τ' z' := by
    rw [exactLPLagrangian_eq_of_stationarity hzStat htauStat hrStat hsStat1 hsStat2
        hxSellStat hxBuyStat hfeas.1,
      exactLPLagrangian_eq_of_stationarity hzStat htauStat hrStat hsStat1 hsStat2
        hxSellStat hxBuyStat hfeas'.1]
  have hL_primal :
      exactLPLagrangian π lambdaDA bSell bBuy η sMin sMax xMax α θ
          κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin
          xSell xBuy s τ z =
        meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy) τ z := by
    dsimp only [exactLPLagrangian]
    have h0_1 : (∑ ω : Ω, κ ω * (lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω -
        lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω)) = 0 := by simp
    have h0_2 :
        (∑ ω : Ω, γ ω * (z ω + lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω + τ)) = 0 :=
      Finset.sum_eq_zero fun ω _ ↦ hcsGamma ω
    have h0_3 : (∑ ω : Ω, δ ω * z ω) = 0 := Finset.sum_eq_zero fun ω _ ↦ hcsDelta ω
    have h0_4 : (∑ t : Fin T, lambdaOpp t *
        (s t.succ - s t.castSucc - ∑ ω : Ω, π ω *
          (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy t n) -
            (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell t n)))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hfeas.2.1 t, add_sub_cancel_left, sub_self, mul_zero]
    have h0_5 : (∑ t : Fin T, muMax t * (sMax - s t.succ)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hcsMuMax t
    have h0_6 : (∑ t : Fin T, muMin t * (s t.succ - sMin)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hcsMuMin t
    have h0_7 : (∑ t : Fin T, nuSellMax t * (xMax - ∑ n : Fin (nSell t), xSell t n)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hcsNuSellMax t
    have h0_8 : (∑ t : Fin T, nuBuyMax t * (xMax - ∑ n : Fin (nBuy t), xBuy t n)) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ hcsNuBuyMax t
    have h0_9 : (∑ t : Fin T, ∑ n : Fin (nSell t), nuSellMin t n * xSell t n) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦ hcsNuSellMin t n
    have h0_10 : (∑ t : Fin T, ∑ n : Fin (nBuy t), nuBuyMin t n * xBuy t n) = 0 :=
      Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun n _ ↦ hcsNuBuyMin t n
    rw [h0_1, h0_2, h0_3, h0_4, h0_5, h0_6, h0_7, h0_8, h0_9, h0_10]
    ring
  have hL_cand :
      meanCVaRObjective α θ π (lpScenarioRevenue lambdaDA bSell bBuy xSell' xBuy') τ' z' ≤
        exactLPLagrangian π lambdaDA bSell bBuy η sMin sMax xMax α θ
          κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin
          xSell' xBuy' s' τ' z' := by
    obtain ⟨_, hsoc', hsbnd', hxSellSum', hxBuySum', hxSell0', hxBuy0', hcvar'⟩ := hfeas'
    dsimp only [exactLPLagrangian]
    have h0_1 : (∑ ω : Ω, κ ω * (lpScenarioRevenue lambdaDA bSell bBuy xSell' xBuy' ω -
        lpScenarioRevenue lambdaDA bSell bBuy xSell' xBuy' ω)) = 0 := by simp
    have h0_4 : (∑ t : Fin T, lambdaOpp t *
        (s' t.succ - s' t.castSucc - ∑ ω : Ω, π ω *
          (η * (∑ n : Fin (nBuy t), bBuy t ω n * xBuy' t n) -
            (1 / η) * (∑ n : Fin (nSell t), bSell t ω n * xSell' t n)))) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [hsoc' t, add_sub_cancel_left, sub_self, mul_zero]
    rw [h0_1, h0_4, add_zero, sub_zero]
    have hnn_2 : 0 ≤ ∑ ω : Ω,
        γ ω * (z' ω + lpScenarioRevenue lambdaDA bSell bBuy xSell' xBuy' ω + τ') :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hdualSign1 ω).1 (by linarith [(hcvar' ω).1])
    have hnn_3 : 0 ≤ ∑ ω : Ω, δ ω * z' ω :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hdualSign1 ω).2 (hcvar' ω).2
    have hnn_5 : 0 ≤ ∑ t : Fin T, muMax t * (sMax - s' t.succ) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hdualSign2 t).2.1 (sub_nonneg.mpr (hsbnd' t).2)
    have hnn_6 : 0 ≤ ∑ t : Fin T, muMin t * (s' t.succ - sMin) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hdualSign2 t).1 (sub_nonneg.mpr (hsbnd' t).1)
    have hnn_7 : 0 ≤ ∑ t : Fin T, nuSellMax t * (xMax - ∑ n : Fin (nSell t), xSell' t n) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hdualSign2 t).2.2.1 (sub_nonneg.mpr (hxSellSum' t))
    have hnn_8 : 0 ≤ ∑ t : Fin T, nuBuyMax t * (xMax - ∑ n : Fin (nBuy t), xBuy' t n) :=
      Finset.sum_nonneg fun t _ ↦ mul_nonneg (hdualSign2 t).2.2.2.1 (sub_nonneg.mpr (hxBuySum' t))
    have hnn_9 : 0 ≤ ∑ t : Fin T, ∑ n : Fin (nSell t), nuSellMin t n * xSell' t n :=
      Finset.sum_nonneg fun t _ ↦
        Finset.sum_nonneg fun n _ ↦ mul_nonneg ((hdualSign2 t).2.2.2.2.1 n) (hxSell0' t n)
    have hnn_10 : 0 ≤ ∑ t : Fin T, ∑ n : Fin (nBuy t), nuBuyMin t n * xBuy' t n :=
      Finset.sum_nonneg fun t _ ↦
        Finset.sum_nonneg fun n _ ↦ mul_nonneg ((hdualSign2 t).2.2.2.2.2 n) (hxBuy0' t n)
    linarith
  linarith

end ExactLPKKTSufficiency

end Papers.arxiv_2606_14050

end
