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
public import Papers.arxiv_2606_14050.KKTDuality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Economic Thresholds and Bang-Bang Bidding Characterization

This module formalizes Section 3 and the KKT proof in Appendix B of
`arXiv:2606.14050`: the risk-adjusted conditional expected marginal value to sell (`CEMV-sell`),
expected marginal opportunity cost of discharging (`EMOC-discharge`), conditional expected
marginal cost to buy (`CEMC-buy`), expected marginal opportunity value of charging
(`EMOV-charge`), sign-repaired backward opportunity-cost summation, full-capacity bang-bang
bidding thresholds, and CVaR tail dual multiplier structure.

## Main declarations

- `Papers.arxiv_2606_14050.sellClearScenarios`, `Papers.arxiv_2606_14050.buyClearScenarios`:
  scenario subsets `Ω^{sell}_{t,n}` and `Ω^{buy}_{t,n}` on which bid step `n` clears.
- `Papers.arxiv_2606_14050.cemvSell`, `Papers.arxiv_2606_14050.emocDischarge`,
  `Papers.arxiv_2606_14050.cemcBuy`, `Papers.arxiv_2606_14050.emovCharge`: risk-adjusted
  conditional expected marginal bid values/costs and intertemporal opportunity values/costs.
- `Papers.arxiv_2606_14050.sum_pi_mul_sellClearingMatrix_pos`,
  `Papers.arxiv_2606_14050.sum_pi_mul_buyClearingMatrix_pos`: strict positivity of clearing
  probabilities for grid-supported bid prices under strictly positive scenario weights.
- `Papers.arxiv_2606_14050.kkt_lambdaOpp_eq_sum_tail`,
  `Papers.arxiv_2606_14050.kkt_bangbang_sell`,
  `Papers.arxiv_2606_14050.kkt_bangbang_sell_of_lt_sup`,
  `Papers.arxiv_2606_14050.kkt_bangbang_buy`,
  `Papers.arxiv_2606_14050.kkt_bangbang_buy_of_inf_lt`,
  `Papers.arxiv_2606_14050.kkt_gamma_bounds`,
  `Papers.arxiv_2606_14050.kkt_sum_gamma_eq`,
  `Papers.arxiv_2606_14050.kkt_gamma_tail_eq`: Theorem 3.1.
- `Papers.arxiv_2606_14050.exists_bangbang_multipliers_of_isExactLPOptimal`: existence of
  optimal dual multipliers satisfying all repaired conclusions of Theorem 3.1 for any primal
  optimal solution of `\eqref{eq:lp}`.

## Source correspondence

Compiled source in `Introduction.tex` and
`Appendix.tex` (`arXiv:2606.14050`):
- `\label{thm:kkt_bangbang}` (`Introduction.tex:463-509`): KKT bang-bang bidding theorem.
- `\label{eq:cemv_sell}` (`Introduction.tex:513-543`): `CEMV-sell` and risk-neutral reduction.
- `\label{eq:emoc_discharge}` (`Introduction.tex:545-557`): `EMOC-discharge`.
- `\label{eq:cemc_buy}` (`Introduction.tex:560-569`): `CEMC-buy`.
- `\label{eq:emov_charge}` (`Introduction.tex:571-576`): `EMOV-charge`.
- Proof of `\label{thm:kkt_bangbang}` (`Appendix.tex:155-341`): CVaR tail multipliers,
  opportunity-cost recursion, and sell/buy stationarity contrapositives.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2606_14050/Witnesses.lean`: in
`Introduction.tex:466-471` and `Appendix.tex:207-242`, the backward opportunity-cost sum is
printed as `\sum_{\tau=t}^T (\overline{\mu}_\tau^\star - \underline{\mu}_\tau^\star)` due to a
sign flip in the SoC Lagrangian term (`Appendix.tex:137-143`). The repaired identity proved here
is `\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^T (\underline{\mu}_\tau^\star -
\overline{\mu}_\tau^\star)`, which matches the sell/buy bang-bang threshold inequalities.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### Economic definitions: clearing scenario sets, CEMV-sell, CEMC-buy, EMOC, and EMOV -/

section EconomicThresholds

/-- Scenario subset `Ω^{sell}_{t,n} = {ω ∈ Ω : λ^{DA}_{t,ω} ≥ p̂^{sell}_{t,(n)}}` on which sell
step `n` at hour `t` clears. -/
@[expose] noncomputable def sellClearScenarios {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (n : Fin (nSell t)) : Finset Ω :=
  Finset.univ.filter (fun ω : Ω ↦ pHatSell t n ≤ lambdaDA t ω)

/-- Scenario subset `Ω^{buy}_{t,n} = {ω ∈ Ω : λ^{DA}_{t,ω} ≤ p̂^{buy}_{t,(n)}}` on which buy
step `n` at hour `t` clears. -/
@[expose] noncomputable def buyClearScenarios {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (n : Fin (nBuy t)) : Finset Ω :=
  Finset.univ.filter (fun ω : Ω ↦ lambdaDA t ω ≤ pHatBuy t n)

lemma sellClearScenarios_def {T : ℕ} {Ω : Type*} [Fintype Ω] {nSell : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (n : Fin (nSell t)) :
    sellClearScenarios lambdaDA pHatSell t n =
      Finset.univ.filter (fun ω : Ω ↦ pHatSell t n ≤ lambdaDA t ω) := rfl

lemma buyClearScenarios_def {T : ℕ} {Ω : Type*} [Fintype Ω] {nBuy : Fin T → ℕ}
    (lambdaDA : Fin T → Ω → ℝ) (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (n : Fin (nBuy t)) :
    buyClearScenarios lambdaDA pHatBuy t n =
      Finset.univ.filter (fun ω : Ω ↦ lambdaDA t ω ≤ pHatBuy t n) := rfl

/-- Conditional expected marginal value to sell (`CEMV-sell`, `\eqref{eq:cemv_sell}`) for sell
step `n` at hour `t` under risk-adjusted scenario weights `θ π_ω + γ_ω`. -/
@[expose] noncomputable def cemvSell {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (θ : ℝ) (γ : Ω → ℝ) (t : Fin T) (n : Fin (nSell t)) : ℝ :=
  (∑ ω : Ω, (θ * π ω + γ ω) * bSell t ω n * lambdaDA t ω) /
    (∑ ω : Ω, π ω * bSell t ω n)

/-- Expected marginal opportunity cost of discharging (`EMOC-discharge`,
`\eqref{eq:emoc_discharge}`) at hour `t`. -/
@[expose] noncomputable def emocDischarge {T : ℕ} (η : ℝ) (lambdaOpp : Fin T → ℝ) (t : Fin T) : ℝ :=
  (1 / η) * lambdaOpp t

/-- Conditional expected marginal cost to buy (`CEMC-buy`, `\eqref{eq:cemc_buy}`) for buy step `n`
at hour `t` under risk-adjusted scenario weights `θ π_ω + γ_ω`. -/
@[expose] noncomputable def cemcBuy {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (θ : ℝ) (γ : Ω → ℝ) (t : Fin T) (n : Fin (nBuy t)) : ℝ :=
  (∑ ω : Ω, (θ * π ω + γ ω) * bBuy t ω n * lambdaDA t ω) /
    (∑ ω : Ω, π ω * bBuy t ω n)

/-- Expected marginal opportunity value of charging (`EMOV-charge`, `\eqref{eq:emov_charge}`) at
hour `t`. -/
@[expose] def emovCharge {T : ℕ} (η : ℝ) (lambdaOpp : Fin T → ℝ) (t : Fin T) : ℝ :=
  η * lambdaOpp t

lemma cemvSell_def {T : ℕ} {Ω : Type*} [Fintype Ω] {nSell : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ)
    (θ : ℝ) (γ : Ω → ℝ) (t : Fin T) (n : Fin (nSell t)) :
    cemvSell π lambdaDA bSell θ γ t n =
      (∑ ω : Ω, (θ * π ω + γ ω) * bSell t ω n * lambdaDA t ω) /
        (∑ ω : Ω, π ω * bSell t ω n) := rfl

lemma emocDischarge_def {T : ℕ} (η : ℝ) (lambdaOpp : Fin T → ℝ) (t : Fin T) :
    emocDischarge η lambdaOpp t = (1 / η) * lambdaOpp t := rfl

lemma cemcBuy_def {T : ℕ} {Ω : Type*} [Fintype Ω] {nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ)
    (θ : ℝ) (γ : Ω → ℝ) (t : Fin T) (n : Fin (nBuy t)) :
    cemcBuy π lambdaDA bBuy θ γ t n =
      (∑ ω : Ω, (θ * π ω + γ ω) * bBuy t ω n * lambdaDA t ω) /
        (∑ ω : Ω, π ω * bBuy t ω n) := rfl

lemma emovCharge_def {T : ℕ} (η : ℝ) (lambdaOpp : Fin T → ℝ) (t : Fin T) :
    emovCharge η lambdaOpp t = η * lambdaOpp t := rfl

/-- Any candidate sell bid price in the sampled price support `Λ_t` clears with strictly positive
probability under strictly positive scenario weights (`Appendix.tex:254`). -/
lemma sum_pi_mul_sellClearingMatrix_pos {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell : Fin T → ℕ}
    {π : Ω → ℝ} (hπ : ∀ ω : Ω, 0 < π ω)
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (n : Fin (nSell t))
    (hmem : pHatSell t n ∈ sampledPrices lambdaDA t) :
    0 < ∑ ω : Ω, π ω * sellClearingMatrix lambdaDA pHatSell t ω n := by
  obtain ⟨ω₀, hω₀⟩ := (mem_sampledPrices_iff lambdaDA t (pHatSell t n)).mp hmem
  have hsingle : 0 < π ω₀ * sellClearingMatrix lambdaDA pHatSell t ω₀ n := by
    rw [sellClearingMatrix_def, sellClear_of_le (le_of_eq hω₀.symm), mul_one]
    exact hπ ω₀
  refine lt_of_lt_of_le hsingle ?_
  refine Finset.single_le_sum (f := fun ω : Ω ↦ π ω * sellClearingMatrix lambdaDA pHatSell t ω n)
    (fun ω _ ↦ mul_nonneg (le_of_lt (hπ ω)) (sellClear_nonneg _ _)) (Finset.mem_univ ω₀)

/-- Any candidate buy bid price in the sampled price support `Λ_t` clears with strictly positive
probability under strictly positive scenario weights (`Appendix.tex:305`). -/
lemma sum_pi_mul_buyClearingMatrix_pos {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nBuy : Fin T → ℕ}
    {π : Ω → ℝ} (hπ : ∀ ω : Ω, 0 < π ω)
    (lambdaDA : Fin T → Ω → ℝ)
    (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (t : Fin T) (n : Fin (nBuy t))
    (hmem : pHatBuy t n ∈ sampledPrices lambdaDA t) :
    0 < ∑ ω : Ω, π ω * buyClearingMatrix lambdaDA pHatBuy t ω n := by
  obtain ⟨ω₀, hω₀⟩ := (mem_sampledPrices_iff lambdaDA t (pHatBuy t n)).mp hmem
  have hsingle : 0 < π ω₀ * buyClearingMatrix lambdaDA pHatBuy t ω₀ n := by
    rw [buyClearingMatrix_def, buyClear_of_le (le_of_eq hω₀), mul_one]
    exact hπ ω₀
  refine lt_of_lt_of_le hsingle ?_
  refine Finset.single_le_sum (f := fun ω : Ω ↦ π ω * buyClearingMatrix lambdaDA pHatBuy t ω n)
    (fun ω _ ↦ mul_nonneg (le_of_lt (hπ ω)) (buyClear_nonneg _ _)) (Finset.mem_univ ω₀)

/-- When `bSell` is the binary clearing matrix for `pHatSell`, `CEMV-sell` restricts to the
clearing scenario subset `Ω^{sell}_{t,n}` (`\eqref{eq:cemv_sell}`). -/
theorem cemvSell_eq_sum_sellClearScenarios {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (θ : ℝ) (γ : Ω → ℝ) (t : Fin T) (n : Fin (nSell t)) :
    cemvSell π lambdaDA (sellClearingMatrix lambdaDA pHatSell) θ γ t n =
      (∑ ω ∈ sellClearScenarios lambdaDA pHatSell t n, (θ * π ω + γ ω) * lambdaDA t ω) /
        (∑ ω ∈ sellClearScenarios lambdaDA pHatSell t n, π ω) := by
  simp only [cemvSell_def, sellClearScenarios_def, sellClearingMatrix_def, sellClear_def]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring

/-- In the risk-neutral benchmark (`θ = 1`, `γ = 0`), `CEMV-sell` reduces to the conditional
expectation of the DAM price given that sell step `n` clears (`Introduction.tex:532-543`). -/
theorem cemvSell_riskNeutral_eq {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (pHatSell : ∀ t : Fin T, Fin (nSell t) → ℝ)
    (t : Fin T) (n : Fin (nSell t)) :
    cemvSell π lambdaDA (sellClearingMatrix lambdaDA pHatSell) 1 (fun _ ↦ 0) t n =
      (∑ ω ∈ sellClearScenarios lambdaDA pHatSell t n, π ω * lambdaDA t ω) /
        (∑ ω ∈ sellClearScenarios lambdaDA pHatSell t n, π ω) := by
  rw [cemvSell_eq_sum_sellClearScenarios]
  simp

/-- When `bBuy` is the binary clearing matrix for `pHatBuy`, `CEMC-buy` restricts to the
clearing scenario subset `Ω^{buy}_{t,n}` (`\eqref{eq:cemc_buy}`). -/
theorem cemcBuy_eq_sum_buyClearScenarios {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nBuy : Fin T → ℕ}
    (π : Ω → ℝ) (lambdaDA : Fin T → Ω → ℝ)
    (pHatBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ)
    (θ : ℝ) (γ : Ω → ℝ) (t : Fin T) (n : Fin (nBuy t)) :
    cemcBuy π lambdaDA (buyClearingMatrix lambdaDA pHatBuy) θ γ t n =
      (∑ ω ∈ buyClearScenarios lambdaDA pHatBuy t n, (θ * π ω + γ ω) * lambdaDA t ω) /
        (∑ ω ∈ buyClearScenarios lambdaDA pHatBuy t n, π ω) := by
  simp only [cemcBuy_def, buyClearScenarios_def, buyClearingMatrix_def, buyClear_def]
  congr 1
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    split_ifs <;> ring

end EconomicThresholds

/-! ### Theorem 3.1: Repaired KKT bang-bang characterization and CVaR multiplier structure -/

section KKTBangBang

/-- Sign-repaired backward opportunity-cost summation (`\label{thm:kkt_bangbang}`, first claim;
see `README.md#formalization-notes`): for every hour `t ∈ [T]`,
`λ^{opp}⋆_t = ∑_{τ = t}^{T - 1} (μ̲⋆_τ - μ̄⋆_τ)`. -/
theorem kkt_lambdaOpp_eq_sum_tail {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (t : Fin T) :
    lambdaOpp t =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ), (muMin τ - muMax τ) := by
  obtain ⟨_, _, _, _, _, _, hsStat1, hsStat2, _⟩ := hkkt
  suffices h : ∀ d : ℕ, ∀ t : Fin T, T - 1 - t.1 = d →
      lambdaOpp t = ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ), (muMin τ - muMax τ) from
    h (T - 1 - t.1) t rfl
  intro d
  induction d with
  | zero =>
    intro t hd
    have heq : t.1 + 1 = T := by omega
    have hfilt : Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ) = {t} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.le_def,
        Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
    linarith [hsStat2 t heq]
  | succ d ih =>
    intro t hd
    have hlt : t.1 + 1 < T := by omega
    let tNext : Fin T := ⟨t.1 + 1, hlt⟩
    have hdNext : T - 1 - tNext.1 = d := by dsimp [tNext]; omega
    have hfilt :
        Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ) =
          insert t (Finset.univ.filter (fun τ : Fin T ↦ tNext ≤ τ)) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
        Fin.ext_iff, tNext]
      omega
    have hnotMem : t ∉ Finset.univ.filter (fun τ : Fin T ↦ tNext ≤ τ) := by
      simp [Fin.le_def, tNext]
    rw [hfilt, Finset.sum_insert hnotMem, ← ih tNext hdNext]
    linarith [hsStat1 t hlt]

/-- Bang-bang discharging (`\label{thm:kkt_bangbang}`, sell condition): if there exists a sell step
`n` with positive clearing probability whose `CEMV-sell` strictly exceeds `EMOC-discharge`, then
the battery bids its full hourly discharging capability `∑ n, x^{sell}⋆_{t,n} = xMax`. -/
theorem kkt_bangbang_sell {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (t : Fin T)
    (hex : ∃ n : Fin (nSell t),
      0 < (∑ ω : Ω, π ω * bSell t ω n) ∧
      emocDischarge η lambdaOpp t < cemvSell π lambdaDA bSell θ γ t n) :
    ∑ n : Fin (nSell t), xSell t n = xMax := by
  obtain ⟨hfeas, _, hdualSign2, _, _, hrStat, _, _, hxSellStat, _, _, _, _, _,
    hcsNuSellMax, _⟩ := hkkt
  obtain ⟨n₀, hprob, hlt⟩ := hex
  by_contra hne
  have hstrict : ∑ n : Fin (nSell t), xSell t n < xMax :=
    lt_of_le_of_ne (hfeas.2.2.2.1 t) hne
  have hnuMax0 : nuSellMax t = 0 := by
    rcases mul_eq_zero.mp (hcsNuSellMax t) with h0 | hdiff
    · exact h0
    · linarith
  have hstat := hxSellStat t n₀
  rw [hnuMax0, sub_zero] at hstat
  have hnumEq :
      (∑ ω : Ω, κ ω * bSell t ω n₀ * lambdaDA t ω) =
        ∑ ω : Ω, (θ * π ω + γ ω) * bSell t ω n₀ * lambdaDA t ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hk : κ ω = θ * π ω + γ ω := by linarith [hrStat ω]
    rw [hk]
  have hnuMin0 : 0 ≤ nuSellMin t n₀ := (hdualSign2 t).2.2.2.2.1 n₀
  have hprod :
      (∑ ω : Ω, (θ * π ω + γ ω) * bSell t ω n₀ * lambdaDA t ω) ≤
        emocDischarge η lambdaOpp t * (∑ ω : Ω, π ω * bSell t ω n₀) := by
    rw [← hnumEq, emocDischarge_def]
    linarith
  have hdiv : cemvSell π lambdaDA bSell θ γ t n₀ ≤ emocDischarge η lambdaOpp t := by
    rw [cemvSell_def]
    exact (div_le_iff₀ hprob).mpr hprod
  linarith

/-- Maximum-over-steps form of bang-bang discharging. -/
theorem kkt_bangbang_sell_of_lt_sup {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (t : Fin T)
    (hne : (Finset.univ : Finset (Fin (nSell t))).Nonempty)
    (hprob : ∀ n : Fin (nSell t), 0 < ∑ ω : Ω, π ω * bSell t ω n)
    (hlt : emocDischarge η lambdaOpp t <
      Finset.univ.sup' hne (fun n : Fin (nSell t) ↦ cemvSell π lambdaDA bSell θ γ t n)) :
    ∑ n : Fin (nSell t), xSell t n = xMax := by
  have hex : ∃ n₀ : Fin (nSell t),
      emocDischarge η lambdaOpp t < cemvSell π lambdaDA bSell θ γ t n₀ := by
    by_contra hall
    push Not at hall
    have hle : Finset.univ.sup' hne (fun n : Fin (nSell t) ↦ cemvSell π lambdaDA bSell θ γ t n) ≤
        emocDischarge η lambdaOpp t :=
      Finset.sup'_le hne _ fun n _ ↦ hall n
    exact not_le_of_gt hlt hle
  obtain ⟨n₀, hn₀⟩ := hex
  exact kkt_bangbang_sell hkkt t ⟨n₀, hprob n₀, hn₀⟩

/-- Bang-bang charging (`\label{thm:kkt_bangbang}`, buy condition): if there exists a buy step `n`
with positive clearing probability whose `CEMC-buy` is strictly below `EMOV-charge`, then the
battery bids its full hourly charging capability `∑ n, x^{buy}⋆_{t,n} = xMax`. -/
theorem kkt_bangbang_buy {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (t : Fin T)
    (hex : ∃ n : Fin (nBuy t),
      0 < (∑ ω : Ω, π ω * bBuy t ω n) ∧
      cemcBuy π lambdaDA bBuy θ γ t n < emovCharge η lambdaOpp t) :
    ∑ n : Fin (nBuy t), xBuy t n = xMax := by
  obtain ⟨hfeas, _, hdualSign2, _, _, hrStat, _, _, _, hxBuyStat, _, _, _, _, _,
    hcsNuBuyMax, _⟩ := hkkt
  obtain ⟨n₀, hprob, hlt⟩ := hex
  by_contra hne
  have hstrict : ∑ n : Fin (nBuy t), xBuy t n < xMax :=
    lt_of_le_of_ne (hfeas.2.2.2.2.1 t) hne
  have hnuMax0 : nuBuyMax t = 0 := by
    rcases mul_eq_zero.mp (hcsNuBuyMax t) with h0 | hdiff
    · exact h0
    · linarith
  have hstat := hxBuyStat t n₀
  rw [hnuMax0, sub_zero] at hstat
  have hnumEq :
      (∑ ω : Ω, κ ω * bBuy t ω n₀ * lambdaDA t ω) =
        ∑ ω : Ω, (θ * π ω + γ ω) * bBuy t ω n₀ * lambdaDA t ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hk : κ ω = θ * π ω + γ ω := by linarith [hrStat ω]
    rw [hk]
  have hnuMin0 : 0 ≤ nuBuyMin t n₀ := (hdualSign2 t).2.2.2.2.2 n₀
  have hprod :
      emovCharge η lambdaOpp t * (∑ ω : Ω, π ω * bBuy t ω n₀) ≤
        ∑ ω : Ω, (θ * π ω + γ ω) * bBuy t ω n₀ * lambdaDA t ω := by
    rw [← hnumEq, emovCharge_def]
    linarith
  have hdiv : emovCharge η lambdaOpp t ≤ cemcBuy π lambdaDA bBuy θ γ t n₀ := by
    rw [cemcBuy_def]
    exact (le_div_iff₀ hprob).mpr hprod
  linarith

/-- Minimum-over-steps form of bang-bang charging. -/
theorem kkt_bangbang_buy_of_inf_lt {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (t : Fin T)
    (hne : (Finset.univ : Finset (Fin (nBuy t))).Nonempty)
    (hprob : ∀ n : Fin (nBuy t), 0 < ∑ ω : Ω, π ω * bBuy t ω n)
    (hlt : Finset.univ.inf' hne (fun n : Fin (nBuy t) ↦ cemcBuy π lambdaDA bBuy θ γ t n) <
      emovCharge η lambdaOpp t) :
    ∑ n : Fin (nBuy t), xBuy t n = xMax := by
  have hex : ∃ n₀ : Fin (nBuy t),
      cemcBuy π lambdaDA bBuy θ γ t n₀ < emovCharge η lambdaOpp t := by
    by_contra hall
    push Not at hall
    have hle : emovCharge η lambdaOpp t ≤
        Finset.univ.inf' hne (fun n : Fin (nBuy t) ↦ cemcBuy π lambdaDA bBuy θ γ t n) :=
      Finset.le_inf' hne _ fun n _ ↦ hall n
    exact not_le_of_gt hlt hle
  obtain ⟨n₀, hn₀⟩ := hex
  exact kkt_bangbang_buy hkkt t ⟨n₀, hprob n₀, hn₀⟩

/-- CVaR dual multiplier box bounds:
`0 ≤ γ⋆_ω ≤ ((1 - θ) / (1 - α)) π_ω` for every `ω ∈ Ω`. -/
theorem kkt_gamma_bounds {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (ω : Ω) :
    0 ≤ γ ω ∧ γ ω ≤ ((1 - θ) / (1 - α)) * π ω := by
  obtain ⟨_, hdualSign1, _, hzStat, _⟩ := hkkt
  exact ⟨(hdualSign1 ω).1, by linarith [hzStat ω, (hdualSign1 ω).2]⟩

/-- CVaR dual multiplier normalization: `∑_{ω ∈ Ω} γ⋆_ω = 1 - θ`. -/
theorem kkt_sum_gamma_eq {T : ℕ} {Ω : Type*} [Fintype Ω]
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
    ∑ ω : Ω, γ ω = 1 - θ := by
  obtain ⟨_, _, _, _, htauStat, _⟩ := hkkt
  linarith

/-- CVaR tail attainment: for every scenario `ω` strictly in the
`(1 - α)`-tail of revenue (`r⋆_ω < -τ⋆`), `γ⋆_ω = ((1 - θ) / (1 - α)) π_ω`. -/
theorem kkt_gamma_tail_eq {T : ℕ} {Ω : Type*} [Fintype Ω]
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
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    {ω : Ω}
    (htail : lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω < -τ) :
    γ ω = ((1 - θ) / (1 - α)) * π ω := by
  obtain ⟨hfeas, _, _, hzStat, _, _, _, _, _, _, _, hcsDelta, _⟩ := hkkt
  have hzPos : 0 < z ω := by linarith [(hfeas.2.2.2.2.2.2.2 ω).1]
  have hdelta0 : δ ω = 0 := by
    rcases mul_eq_zero.mp (hcsDelta ω) with h0 | hz0
    · exact h0
    · linarith
  linarith [hzStat ω]

/-- Risk-neutral specialization (`θ = 1`, `Introduction.tex:532`): in the risk-neutral benchmark
`θ = 1`, the CVaR distortion weights vanish identically (`γ⋆_ω = 0`). -/
theorem kkt_gamma_eq_zero_of_riskNeutral {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ}
    {bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ}
    {η s₀ sMin sMax xMax α : ℝ}
    {xSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    {κ γ δ : Ω → ℝ}
    {lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin T → ℝ}
    {nuSellMin : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {nuBuyMin : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    (hkkt : IsExactLPKKT π lambdaDA bSell bBuy η s₀ sMin sMax xMax α 1
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin)
    (ω : Ω) :
    γ ω = 0 := by
  have hbnd := kkt_gamma_bounds hkkt ω
  have hzero : ((1 - (1 : ℝ)) / (1 - α)) * π ω = 0 := by ring
  linarith

/-- **Full repaired Theorem 3.1 from primal optimality**: every primal
optimal solution of the exact LP reformulation `\eqref{eq:lp}` admits optimal dual multipliers
`(λ^{opp}⋆, γ⋆, μ̲⋆, μ̄⋆)` satisfying the sign-repaired backward opportunity-cost sum
`λ^{opp}⋆_t = ∑_{τ = t}^{T - 1} (μ̲⋆_τ - μ̄⋆_τ)`, the bang-bang discharging and charging
conditions, and the CVaR tail weight structure. -/
theorem exists_bangbang_multipliers_of_isExactLPOptimal {T : ℕ} {Ω : Type*} [Fintype Ω]
    {nSell nBuy : Fin T → ℕ}
    {π : Ω → ℝ} {lambdaDA : Fin T → Ω → ℝ}
    {bSell : ∀ t : Fin T, Ω → Fin (nSell t) → ℝ}
    {bBuy : ∀ t : Fin T, Ω → Fin (nBuy t) → ℝ}
    {η s₀ sMin sMax xMax α θ : ℝ}
    {xSell : ∀ t : Fin T, Fin (nSell t) → ℝ}
    {xBuy : ∀ t : Fin T, Fin (nBuy t) → ℝ}
    {s : Fin (T + 1) → ℝ} {τ : ℝ} {z : Ω → ℝ}
    (hopt : IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z) :
    ∃ (lambdaOpp muMin muMax : Fin T → ℝ) (γ : Ω → ℝ),
      (∀ t : Fin T, 0 ≤ muMin t ∧ 0 ≤ muMax t) ∧
      (∀ t : Fin T,
        lambdaOpp t =
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin T ↦ t ≤ τ), (muMin τ - muMax τ)) ∧
      (∀ t : Fin T,
        (∃ n : Fin (nSell t),
          0 < (∑ ω : Ω, π ω * bSell t ω n) ∧
          emocDischarge η lambdaOpp t < cemvSell π lambdaDA bSell θ γ t n) →
        ∑ n : Fin (nSell t), xSell t n = xMax) ∧
      (∀ t : Fin T,
        (∃ n : Fin (nBuy t),
          0 < (∑ ω : Ω, π ω * bBuy t ω n) ∧
          cemcBuy π lambdaDA bBuy θ γ t n < emovCharge η lambdaOpp t) →
        ∑ n : Fin (nBuy t), xBuy t n = xMax) ∧
      (∀ ω : Ω, 0 ≤ γ ω ∧ γ ω ≤ ((1 - θ) / (1 - α)) * π ω) ∧
      (∑ ω : Ω, γ ω = 1 - θ) ∧
      (∀ ω : Ω, lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy ω < -τ →
        γ ω = ((1 - θ) / (1 - α)) * π ω) := by
  obtain ⟨κ, γ, δ, lambdaOpp, muMin, muMax, nuSellMax, nuBuyMax, nuSellMin, nuBuyMin, hkkt⟩ :=
    exists_isExactLPKKT_of_isExactLPOptimal hopt
  refine ⟨lambdaOpp, muMin, muMax, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact ⟨(hkkt.2.2.1 t).1, (hkkt.2.2.1 t).2.1⟩
  · exact kkt_lambdaOpp_eq_sum_tail hkkt
  · exact kkt_bangbang_sell hkkt
  · exact kkt_bangbang_buy hkkt
  · exact kkt_gamma_bounds hkkt
  · exact kkt_sum_gamma_eq hkkt
  · intro ω; exact kkt_gamma_tail_eq hkkt

end KKTBangBang

end Papers.arxiv_2606_14050

end
