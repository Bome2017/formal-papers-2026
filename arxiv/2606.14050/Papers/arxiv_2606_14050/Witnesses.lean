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

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2606_14050.BangBang
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexample to the Literal Sign in Theorem 3.1 and Non-Vacuity Witnesses

This module provides two concrete, genuine-carrier battery bidding instances under standard Lean
axioms:
1. A counterexample showing that the literal sign written in Theorem 3.1
   (`\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^T (\overline{\mu}_\tau^\star -
   \underline{\mu}_\tau^\star)` in `Introduction.tex:466-471`) contradicts the bang-bang
   discharging condition (`Introduction.tex:472-483`) whenever the lower SoC constraint binds at a
   strictly partial optimal discharge, while the sign-repaired KKT system (`\underline{\mu}_\tau -
   \overline{\mu}_\tau`) holds sharply with strictly positive opportunity cost.
2. A concrete four-hour battery witness matching the parameter configuration of Section 4
   (`\underline{s}=0, \overline{s}=32, \overline{x}=8, \eta=\sqrt{0.85}, \alpha=0.95, \theta=0.7`)
   with midday charging, evening discharging, binding terminal SoC, and strictly positive
   intertemporal opportunity cost.

## Main declarations

- `Papers.arxiv_2606_14050.counterexample_literal_thm_kkt_bangbang_sign`: counterexample to the
  literal sign `\overline{\mu}_\tau^\star - \underline{\mu}_\tau^\star` in Theorem 3.1 together
  with sharp attainment of the repaired KKT conditions (`λ^{opp}⋆ = 50 > 0`).
- `Papers.arxiv_2606_14050.exists_fourHourBattery_active_kkt_witness`: non-vacuity witness on
  the paper's four-hour battery parameter regime with strictly active charging, discharging, CVaR
  tail weight, and positive opportunity cost.

## Source correspondence

Compiled source in `Introduction.tex` and
`Appendix.tex` (`arXiv:2606.14050`):
- `\label{thm:kkt_bangbang}` (`Introduction.tex:463-509`) and Appendix B proof
  (`Appendix.tex:118-341`).
- Four-hour battery parameter configuration (`Introduction.tex:678`, `719`).

## Formalization Notes

See `README.md#formalization-notes`: `counterexample_literal_thm_kkt_bangbang_sign` formally
disproves the literal sign `\lambda_t^{\mathrm{opp}\star} = \sum_{\tau=t}^T
(\overline{\mu}_\tau^\star - \underline{\mu}_\tau^\star)` paired with the bang-bang sell
condition under all standing assumptions of `arXiv:2606.14050`.
-/

public section

namespace Papers.arxiv_2606_14050

/-! ### Counterexample to the literal opportunity-cost sign in Theorem 3.1 -/

section CounterexampleLiteralSign

/-- **Counterexample to the literal sign in Theorem 3.1 (`Introduction.tex:466-483`) and sharpness
of the repair**: on a one-hour, two-scenario battery instance satisfying all standing assumptions
of `arXiv:2606.14050` (`η = 1/2 ∈ (0, 1]`, `α = 19/20 ∈ (0, 1)`, `θ = 1 ∈ [0, 1]`,
`π = (1/2, 1/2) > 0`, `∑ π = 1`, `0 = sMin < s₀ = 4 < sMax = 32`, `xMax = 8`,
`p̂^{buy} = 80 < 100 = p̂^{sell}` both in `Λ_0`), the primal optimal solution discharges `4 < 8`
MWh with binding lower SoC bound `s₁⋆ = 0`. For every choice of dual variables `(μ̲⋆, μ̄⋆, γ⋆)`
satisfying dual nonnegativity, upper-SoC complementary slackness `μ̄⋆ (sMax - s₁⋆) = 0`, and CVaR
multiplier bounds, the paper's literal formula `λ^{opp,lit} = μ̄⋆ - μ̲⋆ ≤ 0` yields
`EMOC-discharge < CEMV-sell` strictly while `∑ n, x^{sell}⋆_{0,n} = 4 ≠ 8 = xMax`. By contrast,
the sign-repaired KKT system `IsExactLPKKT` holds with `μ̲⋆ = 50`, `μ̄⋆ = 0`, and
`λ^{opp}⋆ = μ̲⋆ - μ̄⋆ = 50`. -/
theorem counterexample_literal_thm_kkt_bangbang_sign :
    let η : ℝ := 1 / 2
    let sMin : ℝ := 0
    let sMax : ℝ := 32
    let xMax : ℝ := 8
    let α : ℝ := 19 / 20
    let θ : ℝ := 1
    let s₀ : ℝ := 4
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let lambdaDA : Fin 1 → Fin 2 → ℝ := fun _ ω ↦ if ω = 0 then 80 else 100
    let pHatSell : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 100
    let pHatBuy : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 80
    let bSell := sellClearingMatrix lambdaDA pHatSell
    let bBuy := buyClearingMatrix lambdaDA pHatBuy
    ∃ (xSell xBuy : ∀ _ : Fin 1, Fin 1 → ℝ) (s : Fin 2 → ℝ) (τ : ℝ) (z : Fin 2 → ℝ),
      (0 < η ∧ η ≤ 1) ∧
      (0 < α ∧ α < 1) ∧
      (0 ≤ θ ∧ θ ≤ 1) ∧
      (∀ ω : Fin 2, 0 < π ω) ∧
      (∑ ω : Fin 2, π ω = 1) ∧
      (sMin < s₀ ∧ s₀ < sMax) ∧
      (0 < xMax) ∧
      (pHatSell 0 0 ∈ sampledPrices lambdaDA 0) ∧
      (pHatBuy 0 0 ∈ sampledPrices lambdaDA 0) ∧
      (pHatBuy 0 0 < pHatSell 0 0) ∧
      (0 < ∑ ω : Fin 2, π ω * bSell 0 ω 0) ∧
      (0 < ∑ ω : Fin 2, π ω * bBuy 0 ω 0) ∧
      IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax
        xSell pHatSell xBuy pHatBuy s τ z ∧
      IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z ∧
      (∀ (muMin muMax : Fin 1 → ℝ) (γ : Fin 2 → ℝ),
        0 ≤ muMin 0 →
        0 ≤ muMax 0 →
        muMax 0 * (sMax - s 1) = 0 →
        (∀ ω : Fin 2, 0 ≤ γ ω ∧ γ ω ≤ ((1 - θ) / (1 - α)) * π ω) →
        emocDischarge η (fun t ↦ muMax t - muMin t) 0 <
          cemvSell π lambdaDA bSell θ γ 0 0 ∧
        ∑ n : Fin 1, xSell 0 n ≠ xMax) ∧
      (∃ (κ γ δ : Fin 2 → ℝ)
        (lambdaOpp muMin muMax nuSellMax nuBuyMax : Fin 1 → ℝ)
        (nuSellMin nuBuyMin : ∀ _ : Fin 1, Fin 1 → ℝ),
        IsExactLPKKT π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ
          xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin ∧
        lambdaOpp 0 = 50) := by
  intro η sMin sMax xMax α θ s₀ π lambdaDA pHatSell pHatBuy bSell bBuy
  let xSell : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 4
  let xBuy : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 0
  let s : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 0
  let τ : ℝ := 0
  let z : Fin 2 → ℝ := fun _ ↦ 0
  let γ : Fin 2 → ℝ := fun _ ↦ 0
  let δ : Fin 2 → ℝ := fun _ ↦ 0
  let κ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let lambdaOpp : Fin 1 → ℝ := fun _ ↦ 50
  let muMin : Fin 1 → ℝ := fun _ ↦ 50
  let muMax : Fin 1 → ℝ := fun _ ↦ 0
  let nuSellMax : Fin 1 → ℝ := fun _ ↦ 0
  let nuBuyMax : Fin 1 → ℝ := fun _ ↦ 0
  let nuSellMin : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 0
  let nuBuyMin : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 55 / 2
  have hbSell0 : bSell 0 0 0 = 0 := by
    simp [bSell, sellClearingMatrix_def, pHatSell, lambdaDA, sellClear_def]
    norm_num
  have hbSell1 : bSell 0 1 0 = 1 := by
    simp [bSell, sellClearingMatrix_def, pHatSell, lambdaDA]
  have hbBuy0 : bBuy 0 0 0 = 1 := by
    simp [bBuy, buyClearingMatrix_def, pHatBuy, lambdaDA]
  have hbBuy1 : bBuy 0 1 0 = 0 := by
    simp [bBuy, buyClearingMatrix_def, pHatBuy, lambdaDA, buyClear_def]
    norm_num
  have hrev0 : lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy 0 = 0 := by
    simp [lpScenarioRevenue_def, hbSell0, xSell, xBuy, lambdaDA]
  have hrev1 : lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy 1 = 400 := by
    simp [lpScenarioRevenue_def, hbSell1, xSell, xBuy, lambdaDA]
    norm_num
  have hfeas : IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z := by
    refine ⟨by simp [s, s₀], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; fin_cases t
      simp [s, π, η, Fin.sum_univ_two, hbSell0, hbSell1, xSell, xBuy]
    · intro t; fin_cases t; simp [s, sMin, sMax]
    · intro t; fin_cases t; simp [xSell, xMax]; norm_num
    · intro t; fin_cases t; simp [xBuy, xMax]
    · intro t n; fin_cases t; fin_cases n; simp [xSell]
    · intro t n; fin_cases t; fin_cases n; simp [xBuy]
    · intro ω; fin_cases ω
      · simp [z, τ, hrev0]
      · simp [z, τ, hrev1]
  have hkkt : IsExactLPKKT π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin := by
    refine ⟨hfeas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω; simp [γ, δ]
    · intro t; fin_cases t; simp [muMin, muMax, nuSellMax, nuBuyMax, nuSellMin, nuBuyMin]
      norm_num
    · intro ω; simp [θ, α, π, γ, δ]
    · simp [θ, γ]
    · intro ω; simp [θ, π, κ, γ]
    · intro t hlt; fin_cases t; omega
    · intro t _; fin_cases t; simp [lambdaOpp, muMax, muMin]
    · intro t n; fin_cases t; fin_cases n
      simp [Fin.sum_univ_two, κ, π, η, lambdaDA, lambdaOpp, hbSell0, hbSell1,
        nuSellMin, nuSellMax]
      norm_num
    · intro t n; fin_cases t; fin_cases n
      simp [Fin.sum_univ_two, κ, π, η, lambdaDA, lambdaOpp, hbBuy0, hbBuy1,
        nuBuyMin, nuBuyMax]
      norm_num
    · intro ω; simp [γ]
    · intro ω; simp [δ]
    · intro t; fin_cases t; simp [muMax]
    · intro t; fin_cases t; simp [muMin, s, sMin]
    · intro t; fin_cases t; simp [nuSellMax]
    · intro t; fin_cases t; simp [nuBuyMax]
    · intro t n; fin_cases t; fin_cases n; simp [nuSellMin]
    · intro t n; fin_cases t; fin_cases n; simp [nuBuyMin, xBuy]
  have hopt : IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z :=
    isExactLPOptimal_of_isExactLPKKT hkkt
  have hmilp : IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax
      xSell pHatSell xBuy pHatBuy s τ z :=
    hfeas.to_isConceptualMILPFeasible (fun t _ _ ↦ by
      fin_cases t; simp [pHatBuy, pHatSell]; norm_num)
  refine ⟨xSell, xBuy, s, τ, z, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hmilp, hopt,
    ?_, ?_⟩
  · constructor <;> norm_num [η]
  · constructor <;> norm_num [α]
  · constructor <;> norm_num [θ]
  · intro ω; norm_num [π]
  · simp [π]
  · constructor <;> norm_num [sMin, s₀, sMax]
  · norm_num [xMax]
  · exact (mem_sampledPrices_iff lambdaDA 0 (pHatSell 0 0)).mpr ⟨1, by simp [lambdaDA, pHatSell]⟩
  · exact (mem_sampledPrices_iff lambdaDA 0 (pHatBuy 0 0)).mpr ⟨0, by simp [lambdaDA, pHatBuy]⟩
  · norm_num [pHatBuy, pHatSell]
  · simp [Fin.sum_univ_two, π, hbSell0, hbSell1]
  · simp [Fin.sum_univ_two, π, hbBuy0, hbBuy1]
  · intro muMin' muMax' γ' hmuMin0 _ hcsMax hγBnd
    have hmuMaxZero : muMax' 0 = 0 := by
      have hne : sMax - s 1 ≠ 0 := by norm_num [sMax, s]
      exact (mul_eq_zero.mp hcsMax).resolve_right hne
    have hγZero : ∀ ω : Fin 2, γ' ω = 0 := by
      intro ω
      have h := hγBnd ω
      have hzero : ((1 - θ) / (1 - α)) * π ω = 0 := by simp [θ]
      linarith
    have hcemv : cemvSell π lambdaDA bSell θ γ' 0 0 = 100 := by
      rw [cemvSell_def]
      simp [Fin.sum_univ_two, θ, π, hγZero, hbSell0, hbSell1, lambdaDA]
      norm_num
    have hemoc : emocDischarge η (fun t ↦ muMax' t - muMin' t) 0 ≤ 0 := by
      rw [emocDischarge_def, hmuMaxZero]
      have hcalc : (1 / η) * (0 - muMin' 0) = -2 * muMin' 0 := by
        dsimp [η]; ring
      linarith
    constructor
    · linarith
    · simp [xSell, xMax]
  · exact ⟨κ, γ, δ, lambdaOpp, muMin, muMax, nuSellMax, nuBuyMax, nuSellMin, nuBuyMin, hkkt, rfl⟩

end CounterexampleLiteralSign

/-! ### Non-vacuity witness on a concrete four-hour battery instance -/

section NonVacuityWitness

/-- **Concrete four-hour battery non-vacuity witness**: under the paper's four-hour battery
specifications (`\underline{s} = 0`, `\overline{s} = 32`, `\overline{x} = 8`,
`\eta = \sqrt{0.85}`, `\alpha = 0.95`, `\theta = 0.7`, `Introduction.tex:678, 719`) over a
two-hour midday-charge / evening-discharge cycle with two equiprobable scenarios, there exists a
strictly active primal-dual optimal schedule that charges at full capacity `8` MWh in hour `0`,
discharges `34/5 = 8 η²` MWh in hour `1` with binding terminal lower SoC `s₂ = 0`, and admits
strictly positive intertemporal opportunity cost `λ^{opp}⋆ = 107 √0.85 > 0` and nonzero CVaR tail
weight `γ⋆_0 = 3/10`. -/
theorem exists_fourHourBattery_active_kkt_witness :
    let η : ℝ := Real.sqrt (17 / 20)
    let sMin : ℝ := 0
    let sMax : ℝ := 32
    let xMax : ℝ := 8
    let α : ℝ := 19 / 20
    let θ : ℝ := 7 / 10
    let s₀ : ℝ := 0
    let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let lambdaDA : Fin 2 → Fin 2 → ℝ := fun t ω ↦
      if t = 0 then (if ω = 0 then 20 else 30) else (if ω = 0 then 100 else 120)
    let pHatSell : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 100
    let pHatBuy : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 30
    ∃ (xSell xBuy : ∀ _ : Fin 2, Fin 1 → ℝ) (s : Fin 3 → ℝ) (τ : ℝ) (z : Fin 2 → ℝ),
      IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax
        xSell pHatSell xBuy pHatBuy s τ z ∧
      IsExactLPOptimal π lambdaDA
        (sellClearingMatrix lambdaDA pHatSell) (buyClearingMatrix lambdaDA pHatBuy)
        η s₀ sMin sMax xMax α θ xSell xBuy s τ z ∧
      xBuy 0 0 = 8 ∧ xSell 1 0 = 34 / 5 := by
  intro η sMin sMax xMax α θ s₀ π lambdaDA pHatSell pHatBuy
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by norm_num)
  have hη_ne : η ≠ 0 := ne_of_gt hη_pos
  have hη_sq : η * η = 17 / 20 := Real.mul_self_sqrt (by norm_num)
  have hη_le_one : η ≤ 1 := by
    calc η = Real.sqrt (17 / 20) := rfl
      _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by norm_num)
      _ = 1 := Real.sqrt_one
  let bSell := sellClearingMatrix lambdaDA pHatSell
  let bBuy := buyClearingMatrix lambdaDA pHatBuy
  let xSell : ∀ _ : Fin 2, Fin 1 → ℝ := fun t _ ↦ if t = 1 then 34 / 5 else 0
  let xBuy : ∀ _ : Fin 2, Fin 1 → ℝ := fun t _ ↦ if t = 0 then 8 else 0
  let s : Fin 3 → ℝ := fun i ↦ if i = 1 then 8 * η else 0
  let τ : ℝ := -520
  let z : Fin 2 → ℝ := fun _ ↦ 0
  let γ : Fin 2 → ℝ := fun ω ↦ if ω = 0 then 3 / 10 else 0
  let δ : Fin 2 → ℝ := fun ω ↦ ((1 - θ) / (1 - α)) * π ω - γ ω
  let κ : Fin 2 → ℝ := fun ω ↦ θ * π ω + γ ω
  let lambdaOpp : Fin 2 → ℝ := fun _ ↦ 107 * η
  let muMin : Fin 2 → ℝ := fun t ↦ if t = 1 then 107 * η else 0
  let muMax : Fin 2 → ℝ := fun _ ↦ 0
  let nuSellMax : Fin 2 → ℝ := fun _ ↦ 0
  let nuBuyMax : Fin 2 → ℝ := fun t ↦ if t = 0 then 1349 / 20 else 0
  let nuSellMin : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 0
  let nuBuyMin : ∀ _ : Fin 2, Fin 1 → ℝ := fun _ _ ↦ 0
  have hbSell0 : ∀ ω : Fin 2, bSell 0 ω 0 = 0 := by
    intro ω; fin_cases ω <;>
      (simp [bSell, sellClearingMatrix_def, pHatSell, lambdaDA, sellClear_def]; norm_num)
  have hbSell1 : ∀ ω : Fin 2, bSell 1 ω 0 = 1 := by
    intro ω; fin_cases ω
    · exact sellClear_of_le (by simp [pHatSell, lambdaDA])
    · exact sellClear_of_le (by simp [pHatSell, lambdaDA]; norm_num)
  have hbBuy0 : ∀ ω : Fin 2, bBuy 0 ω 0 = 1 := by
    intro ω; fin_cases ω
    · exact buyClear_of_le (by simp [pHatBuy, lambdaDA]; norm_num)
    · exact buyClear_of_le (by simp [pHatBuy, lambdaDA])
  have hbBuy1 : ∀ ω : Fin 2, bBuy 1 ω 0 = 0 := by
    intro ω; fin_cases ω <;>
      (simp [bBuy, buyClearingMatrix_def, pHatBuy, lambdaDA, buyClear_def]; norm_num)
  have hrev0 : lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy 0 = 520 := by
    simp [lpScenarioRevenue_def, Fin.sum_univ_two, hbSell1, hbBuy0, xSell, xBuy, lambdaDA]
    norm_num
  have hrev1 : lpScenarioRevenue lambdaDA bSell bBuy xSell xBuy 1 = 576 := by
    simp [lpScenarioRevenue_def, Fin.sum_univ_two, hbSell1, hbBuy0, xSell, xBuy, lambdaDA]
    norm_num
  have hfeas : IsExactLPFeasible π lambdaDA bSell bBuy η s₀ sMin sMax xMax xSell xBuy s τ z := by
    refine ⟨by simp [s, s₀], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t; fin_cases t
      · simp [s, π, hbBuy0, xSell, xBuy]
        ring
      · simp [s, π, hbSell1, xSell, xBuy]
        field_simp [hη_ne]
        linarith [hη_sq]
    · intro t; fin_cases t
      · change (0 : ℝ) ≤ (if (1 : Fin 3) = 1 then 8 * η else 0) ∧
          (if (1 : Fin 3) = 1 then 8 * η else 0) ≤ 32
        simp only [↓reduceIte]
        exact ⟨by linarith, by linarith⟩
      · simp [s, sMin, sMax]
    · intro t; fin_cases t <;> simp [xSell, xMax]; norm_num
    · intro t; fin_cases t <;> simp [xBuy, xMax]
    · intro t n; fin_cases t <;> fin_cases n <;> simp [xSell]; norm_num
    · intro t n; fin_cases t <;> fin_cases n <;> simp [xBuy]
    · intro ω; fin_cases ω
      · simp [z, τ, hrev0]
      · simp [z, τ, hrev1]; norm_num
  have hkkt : IsExactLPKKT π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ
      xSell xBuy s τ z κ γ δ lambdaOpp muMin muMax nuSellMax nuBuyMax nuSellMin nuBuyMin := by
    refine ⟨hfeas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ω; fin_cases ω <;> simp [γ, δ, θ, α, π] <;> norm_num
    · intro t; fin_cases t
      · simp [muMin, muMax, nuSellMax, nuBuyMax, nuSellMin, nuBuyMin]; norm_num
      · simp [muMin, muMax, nuSellMax, nuBuyMax, nuSellMin, nuBuyMin]; linarith
    · intro ω; dsimp [δ]; ring
    · simp [θ, γ]; norm_num
    · intro ω; dsimp [κ]; ring
    · intro t hlt; fin_cases t
      · simp [lambdaOpp, muMax, muMin]
      · simp at hlt
    · intro t heq; fin_cases t
      · simp at heq
      · simp [lambdaOpp, muMax, muMin]
    · intro t n; fin_cases t <;> fin_cases n
      · simp [hbSell0, nuSellMin, nuSellMax]
      · simp [Fin.sum_univ_two, κ, θ, π, γ, hbSell1, lambdaDA, lambdaOpp,
          nuSellMin, nuSellMax]
        field_simp [hη_ne]
        ring
    · intro t n; fin_cases t <;> fin_cases n
      · have hsq : η * (107 * η) = 107 * (17 / 20) := by
          calc η * (107 * η) = 107 * (η * η) := by ring
            _ = 107 * (17 / 20) := by rw [hη_sq]
        simp [Fin.sum_univ_two, κ, θ, π, γ, hbBuy0, lambdaDA, lambdaOpp,
          nuBuyMin, nuBuyMax]
        linarith
      · simp [hbBuy1, nuBuyMin, nuBuyMax]
    · intro ω; fin_cases ω <;> simp [γ, z, τ, hrev0, hrev1]
    · intro ω; fin_cases ω <;> simp [δ, z]
    · intro t; fin_cases t <;> simp [muMax]
    · intro t; fin_cases t <;> simp [muMin, s, sMin]
    · intro t; fin_cases t <;> simp [nuSellMax]
    · intro t; fin_cases t <;> simp [nuBuyMax, xBuy, xMax]
    · intro t n; fin_cases t <;> fin_cases n <;> simp [nuSellMin]
    · intro t n; fin_cases t <;> fin_cases n <;> simp [nuBuyMin]
  have hopt : IsExactLPOptimal π lambdaDA bSell bBuy η s₀ sMin sMax xMax α θ xSell xBuy s τ z :=
    isExactLPOptimal_of_isExactLPKKT hkkt
  have hmilp : IsConceptualMILPFeasible π lambdaDA η s₀ sMin sMax xMax
      xSell pHatSell xBuy pHatBuy s τ z :=
    hfeas.to_isConceptualMILPFeasible (fun t _ _ ↦ by
      fin_cases t <;> simp [pHatBuy, pHatSell] <;> norm_num)
  exact ⟨xSell, xBuy, s, τ, z, hmilp, hopt, rfl, rfl⟩

end NonVacuityWitness

end Papers.arxiv_2606_14050

end
