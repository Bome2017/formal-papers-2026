module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Mayr, Amira Meddah, Irene Tubikanec,
   "Stochastic compliance/evasion dynamics in tax models: a piecewise deterministic Markov
   process approach", arXiv:2605.23919 (v1), https://arxiv.org/abs/2605.23919. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23919.CombinedPDMP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Illustrative $3 \times 2$ Example and PDMP Simulation Algorithms

This module formalizes the illustrative $3 \times 2$ tax-evasion system and the numerical
simulation schemes of Mayr, Meddah, and Tubikanec (`arXiv:2605.23919v1`):

- **Section 2 & Section 4.3**:
  `exampleIncomeLevels` ($r = (10, 20, 30)$), `exampleStatutoryRates` ($\tau = (0.1, 0.2, 0.3)$),
  `exampleEvasionFactors` ($\theta_{\mathrm{ev}} = (1, 0.5)$), `exampleTaxEconomy` ($S = 1$), exact
  effective tax rate matrix $\theta$, exact payment probability matrix $P$, exchange coefficient
  bounds `example_exchangeCoeff_bounds`, the three initial conditions
  $x_0^{(1)}, x_0^{(2)}, x_0^{(3)} \in \mathcal{X}$ (`\eqref{initial_conditions}`,
  `\eqref{initial_x_val}`), `empiricalODEStationarity_exampleInit_common_limit`, and
  `ae_nonExplosion_exampleCombinedPDMP`.
- **Appendix A.1**:
  `standardEulerStep`, `totalPopulation_standardEulerStep`, `conservingEulerStep`
  (`\eqref{eq:mod-euler}`), `conservingEulerIterate`, `totalPopulation_conservingEulerStep`,
  `conservingEulerStep_mem_taxSimplex`, `conservingEulerIterate_mem_taxSimplex`,
  `exists_pos_step_standardEulerStep_nonneg`, and `exists_pos_step_conservingEulerIterate_mem`.
- **Appendix A.2**:
  `thinningRateBound` ($\bar{\Lambda} = \gamma + \eta$), `combinedThinningAcceptProb`,
  `auditThinningAcceptProb`, `imitationThinningAcceptProb`, and uniform acceptance bounds via
  `ProbabilityTheory.volume_restrict_Icc_le_lewisShedlerAcceptProb`.
- **Appendix A.3 (`\label{Final_PDMP_sim}`, Algorithm 1 `\label{alg:PDMP_sim}`)**:
  `PDMPSimIterate`, `exampleInitialSimIterate`, `pdmpSimStep`, `pdmpSimRun`, and simplex
  invariance theorems `pdmpSimStep_mem_taxSimplex`, `exists_pos_step_pdmpSimStep_mem_taxSimplex`,
  and `pdmpSimRun_mem_taxSimplex`.

## Source correspondence

* `main.tex` (`arXiv:2605.23919v1`):
  * Section 2 (`\label{Back_sec}`, lines 317–370): $n=3, m=2$ parameters and
    `\eqref{initial_conditions}`.
  * Section 4.3 (`\label{ex:3x2}`, lines 695–809): `\eqref{initial_x_val}`, `\eqref{audit_rate2}`,
    and `\eqref{eq:lambda-imitation}`.
  * Section 5.2 (`\label{sec:num_exp_combinedPDMP}`, lines 951–980): $3 \times 2$ combined PDMP.
  * Appendix A (`\label{PDMP_simulation}`, lines 1042–1168): `\eqref{eq:mod-euler}` (conserving
    Euler method), Section A.2 (`\label{Thin_meth}`, Lewis–Shedler thinning), and Algorithm 1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_23919

open Finset Filter MeasureTheory Set Topology ProbabilityTheory
open scoped NNReal

/-! ### Section 2 & Section 4.3: Illustrative $3 \times 2$ Tax System -/

/-- Average class incomes $r = (10, 20, 30)$ for the illustrative $3 \times 2$ tax system. -/
def exampleIncomeLevels : Fin 3 → ℝ
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 20
  | ⟨2, _⟩ => 30

/-- Progressive statutory tax rates $\tau = (0.1, 0.2, 0.3)$ for the illustrative $3 \times 2$
tax system. -/
noncomputable def exampleStatutoryRates : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 10
  | ⟨1, _⟩ => 2 / 10
  | ⟨2, _⟩ => 3 / 10

/-- Evasion compliance multipliers $\theta_{\mathrm{ev}} = (1, 0.5)$ for the compliant sector
($\alpha = 1$) and partial-evader sector ($\alpha = 2$). -/
noncomputable def exampleEvasionFactors : Fin 2 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1 / 2

/-- Strict positivity of `exampleIncomeLevels`. -/
theorem exampleIncomeLevels_pos (j : Fin 3) : 0 < exampleIncomeLevels j := by
  fin_cases j <;> simp [exampleIncomeLevels]

/-- Strict monotonicity $10 < 20 < 30$ of `exampleIncomeLevels`. -/
theorem exampleIncomeLevels_strictMono : StrictMono exampleIncomeLevels := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [exampleIncomeLevels] <;> norm_num

/-- Bounds $0 \le \tau_j \le 1$ for `exampleStatutoryRates`. -/
theorem exampleStatutoryRates_bounds (j : Fin 3) :
    0 ≤ exampleStatutoryRates j ∧ exampleStatutoryRates j ≤ 1 := by
  fin_cases j <;> (simp [exampleStatutoryRates]; norm_num)

/-- Bounds $0 \le \theta_{\mathrm{ev}}(\alpha) \le 1$ for `exampleEvasionFactors`. -/
theorem exampleEvasionFactors_bounds (α : Fin 2) :
    0 ≤ exampleEvasionFactors α ∧ exampleEvasionFactors α ≤ 1 := by
  fin_cases α
  · simp [exampleEvasionFactors]
  · simp [exampleEvasionFactors]; norm_num

/-- Complete parameter specification of the illustrative $3 \times 2$ tax economy with
transaction amount $S = 1$ and canonical payment probabilities. -/
noncomputable def exampleTaxEconomy : TaxEconomy 3 2 where
  hn := by omega
  hm := by omega
  r := exampleIncomeLevels
  r_pos := exampleIncomeLevels_pos
  r_strictMono := exampleIncomeLevels_strictMono
  τ := exampleStatutoryRates
  τ_nonneg j := (exampleStatutoryRates_bounds j).1
  τ_le_one j := (exampleStatutoryRates_bounds j).2
  θEv := exampleEvasionFactors
  θEv_nonneg α := (exampleEvasionFactors_bounds α).1
  θEv_le_one α := (exampleEvasionFactors_bounds α).2
  p := canonicalPaymentProb (by omega) exampleIncomeLevels
  p_nonneg h l := canonicalPaymentProb_nonneg (by omega) exampleIncomeLevels_pos h l
  p_le_one h l := canonicalPaymentProb_le_one (by omega) exampleIncomeLevels_pos
    exampleIncomeLevels_strictMono.monotone h l
  p_add_symm_le_one h l := canonicalPaymentProb_add_symm_le_one (by omega)
    exampleIncomeLevels_pos exampleIncomeLevels_strictMono.monotone h l
  p_zero_left l := canonicalPaymentProb_zero_left (by omega) exampleIncomeLevels l
  p_right_last h := canonicalPaymentProb_right_last (by omega) exampleIncomeLevels h
  S := 1
  S_pos := zero_lt_one

/-- Verification of all entries of the $3 \times 2$ effective tax rate matrix
$\theta = \begin{pmatrix} 0.10 & 0.05 \\ 0.20 & 0.10 \\ 0.30 & 0.15 \end{pmatrix}$. -/
theorem example_effectiveTaxRate_entries :
    effectiveTaxRate exampleTaxEconomy 0 0 = 1 / 10 ∧
    effectiveTaxRate exampleTaxEconomy 0 1 = 1 / 20 ∧
    effectiveTaxRate exampleTaxEconomy 1 0 = 2 / 10 ∧
    effectiveTaxRate exampleTaxEconomy 1 1 = 1 / 10 ∧
    effectiveTaxRate exampleTaxEconomy 2 0 = 3 / 10 ∧
    effectiveTaxRate exampleTaxEconomy 2 1 = 3 / 20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effectiveTaxRate_def]
    simp [exampleTaxEconomy, exampleStatutoryRates, exampleEvasionFactors]
  · rw [effectiveTaxRate_def]
    simp [exampleTaxEconomy, exampleStatutoryRates, exampleEvasionFactors]
    norm_num
  · rw [effectiveTaxRate_def]
    simp [exampleTaxEconomy, exampleStatutoryRates, exampleEvasionFactors]
  · rw [effectiveTaxRate_def]
    simp [exampleTaxEconomy, exampleStatutoryRates, exampleEvasionFactors]
    norm_num
  · rw [effectiveTaxRate_def]
    simp [exampleTaxEconomy, exampleStatutoryRates, exampleEvasionFactors]
  · rw [effectiveTaxRate_def]
    simp [exampleTaxEconomy, exampleStatutoryRates, exampleEvasionFactors]
    norm_num

/-- Verification of all entries of the $3 \times 3$ payment probability matrix
$P = \begin{pmatrix} 0 & 0 & 0 \\ 1/6 & 1/3 & 0 \\ 1/6 & 1/3 & 0 \end{pmatrix}$. -/
theorem example_paymentProb_entries :
    exampleTaxEconomy.p 0 0 = 0 ∧ exampleTaxEconomy.p 0 1 = 0 ∧ exampleTaxEconomy.p 0 2 = 0 ∧
    exampleTaxEconomy.p 1 0 = 1 / 6 ∧ exampleTaxEconomy.p 1 1 = 1 / 3 ∧
    exampleTaxEconomy.p 1 2 = 0 ∧
    exampleTaxEconomy.p 2 0 = 1 / 6 ∧ exampleTaxEconomy.p 2 1 = 1 / 3 ∧
    exampleTaxEconomy.p 2 2 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact canonicalPaymentProb_zero_left (by omega) exampleIncomeLevels 0
  · exact canonicalPaymentProb_zero_left (by omega) exampleIncomeLevels 1
  · exact canonicalPaymentProb_zero_left (by omega) exampleIncomeLevels 2
  · rw [show exampleTaxEconomy.p 1 0 =
        canonicalPaymentProb (by omega) exampleIncomeLevels 1 ⟨0, by omega⟩ from rfl,
      canonicalPaymentProb_to_poorest (by omega) exampleIncomeLevels_strictMono.monotone 1
        (by decide)]
    simp [exampleIncomeLevels]; norm_num
  · rw [show exampleTaxEconomy.p 1 1 =
        canonicalPaymentProb (by omega) exampleIncomeLevels 1 1 from rfl,
      canonicalPaymentProb_diag (by omega) exampleIncomeLevels 1 (by decide) (by decide)]
    simp [exampleIncomeLevels]; norm_num
  · exact canonicalPaymentProb_right_last (by omega) exampleIncomeLevels 1
  · rw [show exampleTaxEconomy.p 2 0 =
        canonicalPaymentProb (by omega) exampleIncomeLevels ⟨2, by omega⟩ ⟨0, by omega⟩ from rfl,
      canonicalPaymentProb_to_poorest (by omega) exampleIncomeLevels_strictMono.monotone
        ⟨2, by omega⟩ (by decide)]
    simp [exampleIncomeLevels]; norm_num
  · change canonicalPaymentProb (by omega) exampleIncomeLevels ⟨3 - 1, by omega⟩ 1 = 1 / 3
    rw [canonicalPaymentProb_from_richest (by omega) exampleIncomeLevels_strictMono.monotone 1
        (by decide)]
    simp [exampleIncomeLevels]; norm_num
  · exact canonicalPaymentProb_right_last (by omega) exampleIncomeLevels 2

/-- In the $3 \times 2$ economy (`S = 1 <= 10 = r_{k+1} - r_k`), every direct-exchange transition
coefficient $C^{(j,\alpha)}_{(h,\beta);(l,\vartheta)}$ lies in $[0, 1]$. -/
theorem example_exchangeCoeff_bounds (j h l : Fin 3) (α β ϑ : Fin 2) :
    0 ≤ exchangeCoeff exampleTaxEconomy j α h β l ϑ ∧
      exchangeCoeff exampleTaxEconomy j α h β l ϑ ≤ 1 := by
  have hS : ∀ k : Fin 3, ∀ hk : k.val + 1 < 3,
      exampleTaxEconomy.S ≤ exampleTaxEconomy.r ⟨k.val + 1, hk⟩ - exampleTaxEconomy.r k := by
    intro k hk
    fin_cases k
    · simp [exampleTaxEconomy, exampleIncomeLevels]; norm_num
    · simp [exampleTaxEconomy, exampleIncomeLevels]; norm_num
    · simp at hk
  exact ⟨exchangeCoeff_nonneg exampleTaxEconomy hS j α h β l ϑ,
    exchangeCoeff_le_one exampleTaxEconomy hS j α h β l ϑ⟩

/-- First benchmark initial state $x_0^{(1)}$: uniform distribution $1/6$ across all $3 \times 2$
class–sector cells. -/
noncomputable def exampleInit1 : TaxState 3 2 := fun _ ↦ 1 / 6

/-- Second benchmark initial state $x_0^{(2)}$: all mass concentrated equally ($1/2, 1/2$) in the
middle income class $j = 2$. -/
noncomputable def exampleInit2 : TaxState 3 2 :=
  fun p ↦ if p.1.val = 1 then 1 / 2 else 0

/-- Third benchmark initial state $x_0^{(3)}$: symmetric profile
$(1/8, 1/8;\ 1/4, 1/4;\ 1/8, 1/8)$. -/
noncomputable def exampleInit3 : TaxState 3 2 :=
  fun p ↦ if p.1.val = 1 then 1 / 4 else 1 / 8

/-- Simplex membership $x_0^{(1)} \in \mathcal{X}$. -/
theorem exampleInit1_mem_taxSimplex : exampleInit1 ∈ taxSimplex 3 2 := by
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ by simp [exampleInit1], ?_⟩
  simp [exampleInit1]
  norm_num

/-- Simplex membership $x_0^{(2)} \in \mathcal{X}$. -/
theorem exampleInit2_mem_taxSimplex : exampleInit2 ∈ taxSimplex 3 2 := by
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ ?_, ?_⟩
  · fin_cases j <;> fin_cases α <;> simp [exampleInit2]
  · suffices #{x : Fin 3 | x.val = 1} = 1 by simpa [exampleInit2] using this
    decide

/-- Simplex membership $x_0^{(3)} \in \mathcal{X}$. -/
theorem exampleInit3_mem_taxSimplex : exampleInit3 ∈ taxSimplex 3 2 := by
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ ?_, ?_⟩
  · fin_cases j <;> fin_cases α <;> simp [exampleInit3]
  · simp [Fin.sum_univ_three, exampleInit3]
    norm_num

/-- Global population income $\mu(x_0^{(1)}) = 20$. -/
theorem globalIncome_exampleInit1 : globalIncome exampleIncomeLevels exampleInit1 = 20 := by
  rw [globalIncome_def]
  simp [Fin.sum_univ_three, exampleIncomeLevels, exampleInit1]
  norm_num

/-- Global population income $\mu(x_0^{(2)}) = 20$. -/
theorem globalIncome_exampleInit2 : globalIncome exampleIncomeLevels exampleInit2 = 20 := by
  rw [globalIncome_def]
  simp [Fin.sum_univ_three, exampleIncomeLevels, exampleInit2]

/-- Global population income $\mu(x_0^{(3)}) = 20$. -/
theorem globalIncome_exampleInit3 : globalIncome exampleIncomeLevels exampleInit3 = 20 := by
  rw [globalIncome_def]
  simp [Fin.sum_univ_three, exampleIncomeLevels, exampleInit3]
  norm_num

private lemma sectorPopulation_exampleInit1 (α : Fin 2) :
    sectorPopulation α exampleInit1 = 1 / 2 := by
  rw [sectorPopulation_def]
  simp [exampleInit1]
  norm_num

private lemma sectorPopulation_exampleInit2 (α : Fin 2) :
    sectorPopulation α exampleInit2 = 1 / 2 := by
  rw [sectorPopulation_def]
  simp [Fin.sum_univ_three, exampleInit2]

private lemma sectorPopulation_exampleInit3 (α : Fin 2) :
    sectorPopulation α exampleInit3 = 1 / 2 := by
  rw [sectorPopulation_def]
  simp [Fin.sum_univ_three, exampleInit3]
  norm_num

private lemma ratio_exampleInit1 (j : Fin 3) (α : Fin 2) :
    exampleInit1 (j, α) = sectorPopulation α exampleInit1 * ∑ β : Fin 2, exampleInit1 (j, β) := by
  rw [sectorPopulation_exampleInit1]
  fin_cases j <;> fin_cases α <;> simp [exampleInit1]

private lemma ratio_exampleInit2 (j : Fin 3) (α : Fin 2) :
    exampleInit2 (j, α) = sectorPopulation α exampleInit2 * ∑ β : Fin 2, exampleInit2 (j, β) := by
  rw [sectorPopulation_exampleInit2]
  fin_cases j <;> fin_cases α <;> simp [exampleInit2]

private lemma ratio_exampleInit3 (j : Fin 3) (α : Fin 2) :
    exampleInit3 (j, α) = sectorPopulation α exampleInit3 * ∑ β : Fin 2, exampleInit3 (j, β) := by
  rw [sectorPopulation_exampleInit3]
  fin_cases j <;> fin_cases α <;> simp [exampleInit3]

/-- Verification that $x_0^{(1)}$ and $x_0^{(2)}$ share identical sector ratios across all income
classes and the same initial global income $\mu = 20$. -/
theorem sameSectorRatioAndIncome_exampleInit1_init2 :
    SameSectorRatioAndIncome exampleTaxEconomy.r exampleInit1 exampleInit2 := by
  rw [sameSectorRatioAndIncome_iff]
  refine ⟨exampleInit1_mem_taxSimplex, exampleInit2_mem_taxSimplex,
    fun α ↦ (sectorPopulation_exampleInit1 α).trans (sectorPopulation_exampleInit2 α).symm,
    ratio_exampleInit1, ratio_exampleInit2,
    globalIncome_exampleInit1.trans globalIncome_exampleInit2.symm⟩

/-- Verification that $x_0^{(1)}$ and $x_0^{(3)}$ share identical sector ratios across all income
classes and the same initial global income $\mu = 20$. -/
theorem sameSectorRatioAndIncome_exampleInit1_init3 :
    SameSectorRatioAndIncome exampleTaxEconomy.r exampleInit1 exampleInit3 := by
  rw [sameSectorRatioAndIncome_iff]
  refine ⟨exampleInit1_mem_taxSimplex, exampleInit3_mem_taxSimplex,
    fun α ↦ (sectorPopulation_exampleInit1 α).trans (sectorPopulation_exampleInit3 α).symm,
    ratio_exampleInit1, ratio_exampleInit3,
    globalIncome_exampleInit1.trans globalIncome_exampleInit3.symm⟩

/-- Verification that $x_0^{(2)}$ and $x_0^{(3)}$ share identical sector ratios across all income
classes and the same initial global income $\mu = 20$. -/
theorem sameSectorRatioAndIncome_exampleInit2_init3 :
    SameSectorRatioAndIncome exampleTaxEconomy.r exampleInit2 exampleInit3 := by
  rw [sameSectorRatioAndIncome_iff]
  refine ⟨exampleInit2_mem_taxSimplex, exampleInit3_mem_taxSimplex,
    fun α ↦ (sectorPopulation_exampleInit2 α).trans (sectorPopulation_exampleInit3 α).symm,
    ratio_exampleInit2, ratio_exampleInit3,
    globalIncome_exampleInit2.trans globalIncome_exampleInit3.symm⟩

/-- Under `EmpiricalODEStationarity exampleTaxEconomy`, the three benchmark initial states
$x_0^{(1)}, x_0^{(2)}, x_0^{(3)}$ converge under `taxFlow` to a single common stationary state
$x^* \in \mathcal{X}$ with global income $\mu(x^*) = 20$ and sector shares $1/2$. -/
theorem empiricalODEStationarity_exampleInit_common_limit
    (hstat : EmpiricalODEStationarity exampleTaxEconomy) :
    ∃ x_star ∈ taxSimplex 3 2,
      taxVectorField exampleTaxEconomy x_star = 0 ∧
      globalIncome exampleIncomeLevels x_star = 20 ∧
      (∀ α : Fin 2, sectorPopulation α x_star = 1 / 2) ∧
      Tendsto (fun t ↦ taxFlow exampleTaxEconomy t exampleInit1) atTop (𝓝 x_star) ∧
      Tendsto (fun t ↦ taxFlow exampleTaxEconomy t exampleInit2) atTop (𝓝 x_star) ∧
      Tendsto (fun t ↦ taxFlow exampleTaxEconomy t exampleInit3) atTop (𝓝 x_star) := by
  rw [empiricalODEStationarity_iff] at hstat
  obtain ⟨x₁₂, hx₁₂, hv₁₂, ht₁, ht₂⟩ :=
    hstat.2 exampleInit1 exampleInit2 sameSectorRatioAndIncome_exampleInit1_init2
  obtain ⟨x₁₃, _, _, ht₁', ht₃⟩ :=
    hstat.2 exampleInit1 exampleInit3 sameSectorRatioAndIncome_exampleInit1_init3
  have heq : x₁₃ = x₁₂ := tendsto_nhds_unique ht₁' ht₁
  subst heq
  have hprops := taxFlow_stationary_of_tendsto exampleTaxEconomy exampleInit1_mem_taxSimplex ht₁
  refine ⟨x₁₃, hx₁₂, hv₁₂, ?_, ?_, ht₁, ht₂, ht₃⟩
  · simpa [exampleTaxEconomy, globalIncome_exampleInit1] using hprops.2.2.2.1
  · intro α
    simpa [sectorPopulation_exampleInit1 α] using hprops.2.2.2.2 α

/-- For the $3 \times 2$ illustrative economy, the state-dependent audit intensity reduces to
$\lambda_{\mathrm{audit}}(x) = \gamma \sum_{j=1}^3 x_j^2$. -/
theorem example_auditRate_eq (γ : ℝ) (x : TaxState 3 2) :
    auditRate γ x = γ * ∑ j : Fin 3, x (j, ⟨1, by omega⟩) := by
  rw [auditRate_def]
  simp [Fin.sum_univ_two]

/-- For the $3 \times 2$ illustrative economy, the state-dependent imitation intensity reduces to
$\lambda_{\mathrm{imitation}}(x) = \eta \sum_{j=1}^3 x_j^1$. -/
theorem example_imitationRate_eq (η : ℝ) (x : TaxState 3 2) :
    imitationRate η x = η * ∑ j : Fin 3, x (j, ⟨0, by omega⟩) := by
  rw [imitationRate_def]
  simp

/-- Almost-sure non-explosion, finite jump count on bounded intervals, càdlàg path regularity,
and conservation of global income $\mu = 20$ for the $3 \times 2$ combined audit–imitation PDMP
starting from $x_0^{(1)}$ with benchmark parameters $\gamma = 1, \eta = 2, \delta = \epsilon =
1/10$. -/
theorem ae_nonExplosion_exampleCombinedPDMP :
    let h01 : (1 / 10 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
    let x₀ : TaxSimplexState 3 2 := ⟨exampleInit1, exampleInit1_mem_taxSimplex⟩
    ∀ᵐ ξ ∂pdmpThinningMeasure ((1 : ℝ) + 2),
      StrictMono (pdmpCandidateTime ξ) ∧
      Tendsto (pdmpCandidateTime ξ) atTop atTop ∧
      (∀ t : ℝ, {i : ℕ | pdmpCandidateTime ξ (i + 1) ≤ t}.Finite) ∧
      IsCadlag (fun t : ℝ≥0 ↦
        combinedPDMPProcess exampleTaxEconomy 1 2 (1 / 10) (1 / 10) h01 h01 x₀ (t : ℝ) ξ) ∧
      ∀ t : ℝ, 0 ≤ t →
        globalIncome exampleIncomeLevels
          (combinedPDMPProcess exampleTaxEconomy 1 2 (1 / 10) (1 / 10) h01 h01 x₀ t ξ).1 = 20 := by
  intro h01 x₀
  filter_upwards [ae_nonExplosion_and_conservation_combinedPDMPProcess
    exampleTaxEconomy 1 2 (1 / 10) (1 / 10) h01 h01 x₀] with ξ hξ
  refine ⟨hξ.1, hξ.2.1, hξ.2.2.1, hξ.2.2.2.1, fun t ht ↦ ?_⟩
  have hinc := hξ.2.2.2.2 t ht
  simpa [exampleTaxEconomy, x₀, globalIncome_exampleInit1] using hinc

/-- Concrete non-vacuity check on the $3 \times 2$ illustrative economy with $\gamma = 1$,
$\eta = 2$, $\delta = \epsilon = 1/10$: `combinedKernel` is a proper Markov kernel with no
self-jumps anywhere on $\mathcal{X}$, and the total rate satisfies $1 \le \Lambda(x_0^{(1)})
\le 3$. -/
theorem isProperPDMPKernel_exampleCombinedKernel :
    let h01 : (1 / 10 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
    IsProperPDMPKernel (combinedKernel (n := 3) (m := 2) (by omega) 1 2 h01 h01) ∧
    1 ≤ combinedRate 1 2 exampleInit1 ∧ combinedRate 1 2 exampleInit1 ≤ 3 := by
  intro h01
  refine ⟨isProperPDMPKernel_combinedKernel (by omega) zero_lt_one zero_lt_two h01 h01, ?_, ?_⟩
  · simpa using min_le_combinedRate (by omega : 0 < 2) 1 2 exampleInit1_mem_taxSimplex
  · have hle := combinedRate_le (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 2 by norm_num)
      exampleInit1_mem_taxSimplex
    linarith

/-! ### Appendix A.1: Standard Euler and Conserving Euler Methods -/

/-- One forward step $\tilde{x} = x + h F(x)$ of the standard explicit Euler scheme for the
kinetic tax evasion ODE. -/
noncomputable def standardEulerStep {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    (x : TaxState n m) : TaxState n m :=
  fun p ↦ x p + h * taxVectorField params x p

theorem standardEulerStep_def {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    (x : TaxState n m) (p : Fin n × Fin m) :
    standardEulerStep params h x p = x p + h * taxVectorField params x p := by
  unfold standardEulerStep; rfl

/-- Exact algebraic sum of a standard Euler step: because $\sum_{j,\alpha} F_j^\alpha(x) = 0$,
exact arithmetic preserves $\sum_{j,\alpha} \tilde{x}_j^\alpha = \sum_{j,\alpha} x_j^\alpha$. -/
theorem totalPopulation_standardEulerStep {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    (x : TaxState n m) :
    totalPopulation (standardEulerStep params h x) = totalPopulation x := by
  rw [totalPopulation_def, totalPopulation_def]
  simp_rw [standardEulerStep_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_taxVectorField_eq_zero params x, mul_zero, add_zero]

/-- One step $\hat{x}_j^\alpha = \tilde{x}_j^\alpha / \sum_{i,\beta} \tilde{x}_i^\beta$ of the
conserving Euler method, renormalizing the standard Euler step $\tilde{x}$ by its total mass
(defaulting to $x$ when the total mass vanishes). -/
noncomputable def conservingEulerStep {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    (x : TaxState n m) : TaxState n m :=
  let xTilde := standardEulerStep params h x
  let mass := totalPopulation xTilde
  if mass = 0 then x else fun p ↦ xTilde p / mass

/-- $k$-step iteration of the conserving Euler method. -/
noncomputable def conservingEulerIterate {n m : ℕ} (params : TaxEconomy n m) (h : ℝ) :
    ℕ → TaxState n m → TaxState n m
  | 0, x => x
  | k + 1, x => conservingEulerStep params h (conservingEulerIterate params h k x)

/-- Whenever the total mass $\sum_{i,\beta} \tilde{x}_i^\beta$ is nonzero, the conserving Euler
update enforces $\sum_{j,\alpha} \hat{x}_j^\alpha = 1$. -/
theorem totalPopulation_conservingEulerStep {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    (x : TaxState n m) (hmass : totalPopulation (standardEulerStep params h x) ≠ 0) :
    totalPopulation (conservingEulerStep params h x) = 1 := by
  dsimp only [conservingEulerStep]
  rw [ite_eq_right hmass, totalPopulation_def]
  simp_rw [← Finset.sum_div]
  rw [← totalPopulation_def, div_self hmass]

/-- Whenever the standard Euler predictor $\tilde{x}$ has non-negative entries and strictly
positive total mass, the conserving Euler update lies in $\mathcal{X}$. -/
theorem conservingEulerStep_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    (x : TaxState n m) (hnonneg : ∀ j α, 0 ≤ standardEulerStep params h x (j, α))
    (hmass : 0 < totalPopulation (standardEulerStep params h x)) :
    conservingEulerStep params h x ∈ taxSimplex n m := by
  rw [mem_taxSimplex_iff]
  refine ⟨fun j α ↦ ?_, ?_⟩
  · dsimp only [conservingEulerStep]
    rw [ite_eq_right (ne_of_gt hmass)]
    exact div_nonneg (hnonneg j α) hmass.le
  · rw [← totalPopulation_def]
    exact totalPopulation_conservingEulerStep params h x (ne_of_gt hmass)

/-- $k$-step invariance of `taxSimplex n m` under `conservingEulerIterate` when each intermediate
Euler predictor remains non-negative with positive total mass. -/
theorem conservingEulerIterate_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m) (h : ℝ)
    {x₀ : TaxState n m} (hx₀ : x₀ ∈ taxSimplex n m) (k : ℕ)
    (hstep : ∀ r < k,
      (∀ j α, 0 ≤ standardEulerStep params h (conservingEulerIterate params h r x₀) (j, α)) ∧
      0 < totalPopulation (standardEulerStep params h (conservingEulerIterate params h r x₀))) :
    conservingEulerIterate params h k x₀ ∈ taxSimplex n m := by
  induction k with
  | zero => exact hx₀
  | succ r _ =>
    have hr := hstep r (Nat.lt_succ_self r)
    exact conservingEulerStep_mem_taxSimplex params h _ hr.1 hr.2

private noncomputable def eulerOutflowTermBound {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) : ℝ :=
  let taxRev := params.p h l * params.S * effectiveTaxRate params l ϑ
  let gapPrev := if hj : 0 < j.val then
    1 / (params.r j - params.r ⟨j.val - 1, by omega⟩) else 0
  let gapNext := if hj : j.val + 1 < n then
    1 / (params.r ⟨j.val + 1, hj⟩ - params.r j) else 0
  if (h, β) = (j, α) then
    |exchangeCoeff params j α j α l ϑ| + taxRev * (gapNext + gapPrev)
  else
    taxRev * gapNext

private lemma eulerOutflowTermBound_nonneg {n m : ℕ} (params : TaxEconomy n m)
    (j : Fin n) (α : Fin m) (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m) :
    0 ≤ eulerOutflowTermBound params j α h β l ϑ := by
  unfold eulerOutflowTermBound
  have htax : 0 ≤ params.p h l * params.S * effectiveTaxRate params l ϑ :=
    mul_nonneg (mul_nonneg (params.p_nonneg h l) params.S_pos.le)
      (effectiveTaxRate_nonneg params l ϑ)
  have hgp : 0 ≤ (if hj : 0 < j.val then
      1 / (params.r j - params.r ⟨j.val - 1, by omega⟩) else 0) := by
    split_ifs
    · exact div_nonneg zero_le_one
        (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
    · exact le_rfl
  have hgn : 0 ≤ (if hj : j.val + 1 < n then
      1 / (params.r ⟨j.val + 1, hj⟩ - params.r j) else 0) := by
    split_ifs
    · exact div_nonneg zero_le_one
        (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
    · exact le_rfl
  dsimp only
  by_cases heq : (h, β) = (j, α)
  · simp only [heq, ↓reduceIte]
    exact add_nonneg (abs_nonneg _) (mul_nonneg htax (add_nonneg hgn hgp))
  · simp only [heq, ↓reduceIte]
    exact mul_nonneg htax hgn

private lemma exists_simplex_outflow_bound {n m : ℕ} (params : TaxEconomy n m) :
    ∃ M : ℝ, 0 < M ∧ ∀ ⦃x : TaxState n m⦄, x ∈ taxSimplex n m →
      ∀ (j : Fin n) (α : Fin m), -M * x (j, α) ≤ taxVectorField params x (j, α) := by
  let M : ℝ := 1 + ∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m,
    ∑ l : Fin n, ∑ ϑ : Fin m, eulerOutflowTermBound params j α h β l ϑ
  have hM_sum_nn : 0 ≤ ∑ j : Fin n, ∑ α : Fin m, ∑ h : Fin n, ∑ β : Fin m,
      ∑ l : Fin n, ∑ ϑ : Fin m, eulerOutflowTermBound params j α h β l ϑ :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun α _ ↦
      Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun β _ ↦
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun ϑ _ ↦
          eulerOutflowTermBound_nonneg params j α h β l ϑ
  refine ⟨M, by dsimp [M]; linarith, fun x hx j α ↦ ?_⟩
  have htot : totalPopulation x = 1 := totalPopulation_eq_one_of_mem hx
  have hx_nn : ∀ i ν, 0 ≤ x (i, ν) := nonneg_of_mem_taxSimplex hx
  have hx_le : ∀ i ν, x (i, ν) ≤ 1 := fun i ν ↦ by
    have h1 : x (i, ν) ≤ ∑ ν' : Fin m, x (i, ν') :=
      Finset.single_le_sum (fun ν' _ ↦ hx_nn i ν') (Finset.mem_univ ν)
    have h2 : (∑ ν' : Fin m, x (i, ν')) ≤ ∑ i' : Fin n, ∑ ν' : Fin m, x (i', ν') :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun ν' _ ↦ hx_nn i' ν')
        (Finset.mem_univ i)
    rw [← totalPopulation_def, htot] at h2
    exact h1.trans h2
  have hnr_nn : 0 ≤ ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    split_ifs
    · exact Finset.sum_nonneg fun ν _ ↦ hx_nn i ν
    · exact le_rfl
  have hnr_le : (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) ≤ 1 := by
    calc
      (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0)
        ≤ ∑ i : Fin n, ∑ ν : Fin m, x (i, ν) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun ν _ ↦ hx_nn i ν
      _ = 1 := by rw [← totalPopulation_def, htot]
  have hterm : ∀ (h : Fin n) (β : Fin m) (l : Fin n) (ϑ : Fin m),
      -eulerOutflowTermBound params j α h β l ϑ * x (j, α) ≤
        (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
          x (h, β) * x (l, ϑ) := by
    intro h β l ϑ
    let taxRev := params.p h l * params.S * effectiveTaxRate params l ϑ
    let gapPrev := if hj : 0 < j.val then
      1 / (params.r j - params.r ⟨j.val - 1, by omega⟩) else 0
    let gapNext := if hj : j.val + 1 < n then
      1 / (params.r ⟨j.val + 1, hj⟩ - params.r j) else 0
    have htax : 0 ≤ taxRev :=
      mul_nonneg (mul_nonneg (params.p_nonneg h l) params.S_pos.le)
        (effectiveTaxRate_nonneg params l ϑ)
    have hgp : 0 ≤ gapPrev := by
      dsimp only [gapPrev]; split_ifs
      · exact div_nonneg zero_le_one
          (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
      · exact le_rfl
    have hgn : 0 ≤ gapNext := by
      dsimp only [gapNext]; split_ifs
      · exact div_nonneg zero_le_one
          (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
      · exact le_rfl
    have hu1_nn : 0 ≤ (if hj : 0 < j.val then
        x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩) else 0) := by
      split_ifs
      · exact div_nonneg (hx_nn _ α)
          (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
      · exact le_rfl
    have hu2_eq : (if hj : j.val + 1 < n then
        x (j, α) / (params.r ⟨j.val + 1, hj⟩ - params.r j) else 0) = x (j, α) * gapNext := by
      dsimp only [gapNext]
      by_cases hj : j.val + 1 < n
      · simp [hj, div_eq_mul_inv]
      · simp [hj]
    by_cases heq : (h, β) = (j, α)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hc_eq : eulerOutflowTermBound params h β h β l ϑ =
          |exchangeCoeff params h β h β l ϑ| + taxRev * (gapNext + gapPrev) := by
        simp [eulerOutflowTermBound, taxRev, gapPrev, gapNext]
      rw [hc_eq]
      have hb1_nn : 0 ≤ (if hh : h.val = h.val + 1 ∧ β = β then
          1 / (params.r h - params.r h) else 0) := by
        simp
      have hb2_le : (if hh : h = h ∧ β = β ∧ 0 < h.val then
          1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0) ≤ gapPrev := by
        dsimp only [gapPrev]
        by_cases hj : 0 < h.val <;> simp [hj]
      have hu2_le : x (h, β) * gapNext ≤ gapNext :=
        mul_le_of_le_one_left hgn (hx_le h β)
      have hred_ge : -(taxRev * (gapNext + gapPrev)) ≤
          redistributionTerm params h β h β l ϑ x := by
        rw [redistributionTerm_def]
        dsimp only
        rw [htot, div_one, div_one, hu2_eq]
        have h_unif : -(taxRev * gapNext) ≤ taxRev *
            ((if hj : 0 < h.val then
                x (⟨h.val - 1, by omega⟩, β) / (params.r h - params.r ⟨h.val - 1, by omega⟩)
              else 0) - x (h, β) * gapNext) := by
          have := mul_le_mul_of_nonneg_left (by linarith : -gapNext ≤
            (if hj : 0 < h.val then
              x (⟨h.val - 1, by omega⟩, β) / (params.r h - params.r ⟨h.val - 1, by omega⟩)
            else 0) - x (h, β) * gapNext) htax
          linarith
        have h_bdry : -(taxRev * gapPrev) ≤ taxRev *
            (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
            ((if hh : h.val = h.val + 1 ∧ β = β then 1 / (params.r h - params.r h) else 0) -
             (if hh : h = h ∧ β = β ∧ 0 < h.val then
                1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0)) := by
          set nr := ∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0
          set b2 := if hh : h = h ∧ β = β ∧ 0 < h.val then
            1 / (params.r h - params.r ⟨h.val - 1, by omega⟩) else 0
          have hb2_nn : 0 ≤ b2 := by
            dsimp only [b2]
            split_ifs
            · exact div_nonneg zero_le_one
                (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
            · exact le_rfl
          have hnr_b2 : nr * b2 ≤ gapPrev :=
            (mul_le_of_le_one_left hb2_nn hnr_le).trans hb2_le
          have h1 : 0 ≤ taxRev * nr *
              (if hh : h.val = h.val + 1 ∧ β = β then 1 / (params.r h - params.r h) else 0) :=
            mul_nonneg (mul_nonneg htax hnr_nn) hb1_nn
          have h2 : taxRev * (nr * b2) ≤ taxRev * gapPrev :=
            mul_le_mul_of_nonneg_left hnr_b2 htax
          linarith [show taxRev * nr *
            ((if hh : h.val = h.val + 1 ∧ β = β then 1 / (params.r h - params.r h) else 0) - b2) =
            taxRev * nr *
              (if hh : h.val = h.val + 1 ∧ β = β then 1 / (params.r h - params.r h) else 0) -
            taxRev * (nr * b2) by ring]
        linarith
      have hsum_ge : -(|exchangeCoeff params h β h β l ϑ| + taxRev * (gapNext + gapPrev)) ≤
          exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x := by
        linarith [neg_abs_le (exchangeCoeff params h β h β l ϑ)]
      let c := |exchangeCoeff params h β h β l ϑ| + taxRev * (gapNext + gapPrev)
      have hc_nn : 0 ≤ c := by dsimp [c]; positivity
      have hxl_le : c * x (h, β) * x (l, ϑ) ≤ c * x (h, β) :=
        mul_le_of_le_one_right (mul_nonneg hc_nn (hx_nn h β)) (hx_le l ϑ)
      have hprod := mul_le_mul_of_nonneg_right hsum_ge
        (mul_nonneg (hx_nn h β) (hx_nn l ϑ))
      linarith [show -c * (x (h, β) * x (l, ϑ)) = -(c * x (h, β) * x (l, ϑ)) by ring,
        show (exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
          (x (h, β) * x (l, ϑ)) =
          (exchangeCoeff params h β h β l ϑ + redistributionTerm params h β h β l ϑ x) *
            x (h, β) * x (l, ϑ) by ring]
    · have hc_eq : eulerOutflowTermBound params j α h β l ϑ = taxRev * gapNext := by
        simp [eulerOutflowTermBound, heq, taxRev, gapNext]
      rw [hc_eq]
      have hex_nn : 0 ≤ exchangeCoeff params j α h β l ϑ := by
        rw [exchangeCoeff_def]
        by_cases hαβ : α = β
        · subst hαβ
          have hjh : j ≠ h := fun h' ↦ heq (Prod.ext h'.symm rfl)
          simp only [↓reduceIte, hjh]
          have hd : 0 ≤ if j.val + 1 = h.val then downwardRate params h l ϑ else 0 := by
            split_ifs
            · exact downwardRate_nonneg params h l ϑ
            · exact le_rfl
          have hu : 0 ≤ if j.val = h.val + 1 then upwardRate params h α l else 0 := by
            split_ifs
            · exact upwardRate_nonneg params h α l
            · exact le_rfl
          linarith
        · simp [hαβ]
      have hbdry_nn : 0 ≤ (if hh : h.val = j.val + 1 ∧ α = β then
            1 / (params.r h - params.r j) else 0) -
          (if hh : h = j ∧ α = β ∧ 0 < j.val then
            1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0) := by
        have hfalse : ¬(h = j ∧ α = β ∧ 0 < j.val) :=
          fun hh ↦ heq (Prod.ext hh.1 hh.2.1.symm)
        rw [dite_eq_right hfalse, sub_zero]
        split_ifs with hh
        · exact div_nonneg zero_le_one
            (sub_pos.mpr (params.r_strictMono (Fin.mk_lt_mk.mpr (by omega)))).le
        · exact le_rfl
      have hred_ge : -(taxRev * gapNext * x (j, α)) ≤
          redistributionTerm params j α h β l ϑ x := by
        rw [redistributionTerm_def]
        dsimp only
        rw [htot, div_one, div_one, hu2_eq]
        have h1 : 0 ≤ taxRev *
            (∑ i : Fin n, if i.val + 1 < n then ∑ ν : Fin m, x (i, ν) else 0) *
            ((if hh : h.val = j.val + 1 ∧ α = β then 1 / (params.r h - params.r j) else 0) -
             (if hh : h = j ∧ α = β ∧ 0 < j.val then
                1 / (params.r h - params.r ⟨j.val - 1, by omega⟩) else 0)) :=
          mul_nonneg (mul_nonneg htax hnr_nn) hbdry_nn
        have h2 : -(taxRev * gapNext * x (j, α)) ≤ taxRev *
            ((if hj : 0 < j.val then
                x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
              else 0) - x (j, α) * gapNext) := by
          have := mul_nonneg htax hu1_nn
          linarith [show taxRev *
            ((if hj : 0 < j.val then
                x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
              else 0) - x (j, α) * gapNext) =
            taxRev * (if hj : 0 < j.val then
              x (⟨j.val - 1, by omega⟩, α) / (params.r j - params.r ⟨j.val - 1, by omega⟩)
            else 0) - taxRev * gapNext * x (j, α) by ring]
        linarith
      have hsum_ge : -(taxRev * gapNext * x (j, α)) ≤
          exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x := by
        linarith
      have hxhl_nn : 0 ≤ x (h, β) * x (l, ϑ) := mul_nonneg (hx_nn h β) (hx_nn l ϑ)
      have hxhl_le : x (h, β) * x (l, ϑ) ≤ 1 :=
        (mul_le_of_le_one_right (hx_nn h β) (hx_le l ϑ)).trans (hx_le h β)
      have hprod := mul_le_mul_of_nonneg_right hsum_ge hxhl_nn
      have hscale : taxRev * gapNext * x (j, α) * (x (h, β) * x (l, ϑ)) ≤
          taxRev * gapNext * x (j, α) :=
        mul_le_of_le_one_right (mul_nonneg (mul_nonneg htax hgn) (hx_nn j α)) hxhl_le
      linarith [show -(taxRev * gapNext * x (j, α)) * (x (h, β) * x (l, ϑ)) =
          -(taxRev * gapNext * x (j, α) * (x (h, β) * x (l, ϑ))) by ring,
        show (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
          (x (h, β) * x (l, ϑ)) =
          (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
            x (h, β) * x (l, ϑ) by ring]
  rw [taxVectorField_def, htot, mul_one]
  have hsum_quad :
      -(∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
          eulerOutflowTermBound params j α h β l ϑ) * x (j, α) ≤
      ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        (exchangeCoeff params j α h β l ϑ + redistributionTerm params j α h β l ϑ x) *
          x (h, β) * x (l, ϑ) := by
    have hcalc := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦
      Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) ↦
        Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦
          Finset.sum_le_sum fun ϑ (_ : ϑ ∈ Finset.univ) ↦ hterm h β l ϑ
    simpa [Finset.sum_mul, Finset.sum_neg_distrib, neg_mul] using hcalc
  have hle_M : (∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      eulerOutflowTermBound params j α h β l ϑ) ≤
      ∑ j' : Fin n, ∑ α' : Fin m, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        eulerOutflowTermBound params j' α' h β l ϑ := by
    have h1 := Finset.single_le_sum
      (f := fun α' : Fin m ↦ ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        eulerOutflowTermBound params j α' h β l ϑ)
      (fun α' _ ↦ Finset.sum_nonneg fun h _ ↦ Finset.sum_nonneg fun β _ ↦
        Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun ϑ _ ↦
          eulerOutflowTermBound_nonneg params j α' h β l ϑ)
      (Finset.mem_univ α)
    have h2 := Finset.single_le_sum
      (f := fun j' : Fin n ↦ ∑ α' : Fin m, ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
        eulerOutflowTermBound params j' α' h β l ϑ)
      (fun j' _ ↦ Finset.sum_nonneg fun α' _ ↦ Finset.sum_nonneg fun h _ ↦
        Finset.sum_nonneg fun β _ ↦ Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun ϑ _ ↦
          eulerOutflowTermBound_nonneg params j' α' h β l ϑ)
      (Finset.mem_univ j)
    exact h1.trans h2
  have hMx : (1 + ∑ h : Fin n, ∑ β : Fin m, ∑ l : Fin n, ∑ ϑ : Fin m,
      eulerOutflowTermBound params j α h β l ϑ) * x (j, α) ≤ M * x (j, α) :=
    mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (hx_nn j α)
  linarith

/-- Uniform existence of a strictly positive step-size threshold $h_{\max} > 0$ such that for
every step size $h \in [0, h_{\max}]$ and every simplex state $x \in \mathcal{X}$, the standard
Euler predictor $\tilde{x} = x + h F(x)$ is entrywise non-negative and has positive total mass
$\sum_{j,\alpha} \tilde{x}_j^\alpha = 1$. -/
theorem exists_pos_step_standardEulerStep_nonneg {n m : ℕ} (params : TaxEconomy n m) :
    ∃ h_max : ℝ, 0 < h_max ∧ ∀ ⦃h : ℝ⦄, h ∈ Icc 0 h_max →
      ∀ ⦃x : TaxState n m⦄, x ∈ taxSimplex n m →
        (∀ j α, 0 ≤ standardEulerStep params h x (j, α)) ∧
        0 < totalPopulation (standardEulerStep params h x) := by
  obtain ⟨M, hM_pos, hM_bound⟩ := exists_simplex_outflow_bound params
  refine ⟨1 / M, div_pos zero_lt_one hM_pos, fun h hh x hx ↦ ⟨fun j α ↦ ?_, ?_⟩⟩
  · rw [standardEulerStep_def]
    have hF := hM_bound hx j α
    have hhF : h * (-M * x (j, α)) ≤ h * taxVectorField params x (j, α) :=
      mul_le_mul_of_nonneg_left hF hh.1
    have hhM : h * M ≤ 1 := (le_div_iff₀ hM_pos).mp hh.2
    have h1m : 0 ≤ 1 - h * M := sub_nonneg.mpr hhM
    have hnn : 0 ≤ (1 - h * M) * x (j, α) := mul_nonneg h1m (nonneg_of_mem_taxSimplex hx j α)
    linarith [show x (j, α) + h * (-M * x (j, α)) = (1 - h * M) * x (j, α) by ring]
  · rw [totalPopulation_standardEulerStep, totalPopulation_eq_one_of_mem hx]
    exact zero_lt_one

/-- Uniform positive step-size threshold $h_{\max} > 0$ under which every iterate
`conservingEulerIterate params h k x₀` remains in `taxSimplex n m` for all $h \in [0, h_{\max}]$,
all $x_0 \in \mathcal{X}$, and all $k \in \mathbb{N}$. -/
theorem exists_pos_step_conservingEulerIterate_mem {n m : ℕ} (params : TaxEconomy n m) :
    ∃ h_max : ℝ, 0 < h_max ∧ ∀ ⦃h : ℝ⦄, h ∈ Icc 0 h_max →
      ∀ ⦃x₀ : TaxState n m⦄, x₀ ∈ taxSimplex n m →
        ∀ k : ℕ, conservingEulerIterate params h k x₀ ∈ taxSimplex n m := by
  obtain ⟨h_max, hh_pos, hh_spec⟩ := exists_pos_step_standardEulerStep_nonneg params
  refine ⟨h_max, hh_pos, fun h hh x₀ hx₀ k ↦ ?_⟩
  induction k with
  | zero => exact hx₀
  | succ r ih =>
    obtain ⟨hnn, hmass⟩ := hh_spec hh ih
    exact conservingEulerStep_mem_taxSimplex params h _ hnn hmass

/-! ### Appendix A.2: Lewis–Shedler Thinning Method -/

/-- Uniform dominating jump rate bound $\bar{\Lambda} := \gamma + \eta$ for the combined
audit–imitation PDMP. -/
def thinningRateBound (γ η : ℝ) : ℝ := γ + η

/-- Thinning acceptance probability $a(x) = \Lambda(x) / \bar{\Lambda}$ for a candidate jump of
the combined audit–imitation PDMP. -/
noncomputable def combinedThinningAcceptProb {n m : ℕ} (γ η : ℝ) (x : TaxState n m) : ℝ :=
  lewisShedlerAcceptProb (combinedRate γ η) (thinningRateBound γ η) x

/-- Thinning acceptance probability $\lambda_{\mathrm{audit}}(x) / \gamma$ for the audit-only
PDMP. -/
noncomputable def auditThinningAcceptProb {n m : ℕ} (γ : ℝ) (x : TaxState n m) : ℝ :=
  lewisShedlerAcceptProb (auditRate γ) γ x

/-- Thinning acceptance probability $\lambda_{\mathrm{imitation}}(x) / \eta$ for the
imitation-only PDMP. -/
noncomputable def imitationThinningAcceptProb {n m : ℕ} (η : ℝ) (x : TaxState n m) : ℝ :=
  lewisShedlerAcceptProb (imitationRate η) η x

/-- Membership of `combinedThinningAcceptProb γ η x` in $[0, 1]$ for $x \in \mathcal{X}$ when
$\gamma, \eta \ge 0$ and $\gamma + \eta > 0$. -/
theorem combinedThinningAcceptProb_mem_Icc {n m : ℕ} {γ η : ℝ}
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hpos : 0 < γ + η)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    combinedThinningAcceptProb γ η x ∈ Icc (0 : ℝ) 1 :=
  ⟨lewisShedlerAcceptProb_nonneg (combinedRate_nonneg hγ hη hx) hpos.le,
   lewisShedlerAcceptProb_le_one (combinedRate_le hγ hη hx) hpos⟩

/-- Exact acceptance probability $\mathbb{P}(U \le \Lambda(x) / \bar{\Lambda}) =
\Lambda(x) / \bar{\Lambda}$ for $U \sim \mathcal{U}([0, 1])$ in Lewis–Shedler thinning of the
combined PDMP. -/
theorem volume_restrict_Icc_le_combinedThinningAcceptProb {n m : ℕ} {γ η : ℝ}
    (hγ : 0 ≤ γ) (hη : 0 ≤ η) (hpos : 0 < γ + η)
    {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | u ≤ combinedThinningAcceptProb γ η x} =
      ENNReal.ofReal (combinedThinningAcceptProb γ η x) :=
  volume_restrict_Icc_le_lewisShedlerAcceptProb
    (combinedRate_nonneg hγ hη hx) (combinedRate_le hγ hη hx) hpos

/-- Exact acceptance probability $\mathbb{P}(U \le \lambda_{\mathrm{audit}}(x) / \gamma) =
\lambda_{\mathrm{audit}}(x) / \gamma$ for $U \sim \mathcal{U}([0, 1])$ in Lewis–Shedler thinning
of the audit PDMP. -/
theorem volume_restrict_Icc_le_auditThinningAcceptProb {n m : ℕ} {γ : ℝ}
    (hγ : 0 < γ) {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | u ≤ auditThinningAcceptProb γ x} =
      ENNReal.ofReal (auditThinningAcceptProb γ x) :=
  volume_restrict_Icc_le_lewisShedlerAcceptProb
    (auditRate_nonneg hγ.le hx) (auditRate_le_gamma hγ.le hx) hγ

/-- Exact acceptance probability $\mathbb{P}(U \le \lambda_{\mathrm{imitation}}(x) / \eta) =
\lambda_{\mathrm{imitation}}(x) / \eta$ for $U \sim \mathcal{U}([0, 1])$ in Lewis–Shedler
thinning of the imitation PDMP. -/
theorem volume_restrict_Icc_le_imitationThinningAcceptProb {n m : ℕ} {η : ℝ}
    (hη : 0 < η) {x : TaxState n m} (hx : x ∈ taxSimplex n m) :
    (volume.restrict (Icc (0 : ℝ) 1)) {u : ℝ | u ≤ imitationThinningAcceptProb η x} =
      ENNReal.ofReal (imitationThinningAcceptProb η x) :=
  volume_restrict_Icc_le_lewisShedlerAcceptProb
    (imitationRate_nonneg hη.le hx) (imitationRate_le_eta hη.le hx) hη

/-! ### Appendix A.3: Algorithm 1 — Thinning and Conserving Euler PDMP Simulation -/

/-- Simulation iterate recording current clock $T_{i-1}$, current population state $X(T_{i-1})$,
number of accepted jumps $i - 1$, and chronological list of accepted jump times
$[T_1, \dots, T_{i-1}]$. -/
@[ext]
structure PDMPSimIterate (n m : ℕ) where
  /-- Current simulation time $T_{i-1}$. -/
  time : ℝ
  /-- Current simplex state $X(T_{i-1})$. -/
  state : TaxState n m
  /-- Number of accepted jumps $i - 1$ up to the current clock. -/
  acceptedJumps : ℕ
  /-- Chronological list of accepted jump times $[T_1, \dots, T_{i-1}]$. -/
  jumpTimes : List ℝ

/-- Concrete initial simulation state on the $3 \times 2$ economy starting at $t = 0$ from
$x_0^{(1)}$ with zero accepted jumps. -/
noncomputable def exampleInitialSimIterate : PDMPSimIterate 3 2 where
  time := 0
  state := exampleInit1
  acceptedJumps := 0
  jumpTimes := []

/-- Simplex membership of `exampleInitialSimIterate.state`. -/
theorem exampleInitialSimIterate_mem_taxSimplex :
    exampleInitialSimIterate.state ∈ taxSimplex 3 2 :=
  exampleInit1_mem_taxSimplex

/-- Single candidate-event step of the combined thinning and conserving-Euler PDMP simulation
scheme: given waiting-time draw $\omega$, conserving-Euler substep count $N$ ($h = \omega / N$),
thinning uniform draw $u \in [0, 1]$, and jump-type uniform draw $v \in [0, 1]$:
1. sets $T^* = T_{i-1} + \omega$ and integrates $\hat{x}_N$ via $N$ conserving Euler steps;
2. accepts the jump when $u \le \Lambda(\hat{x}_N) / \bar{\Lambda}$, selecting audit ($\Psi$)
   when $v \le \lambda_{\mathrm{audit}}(\hat{x}_N) / \Lambda(\hat{x}_N)$ and imitation ($\Phi$)
   otherwise, and recording $T_i = T^*$;
3. rejects the candidate otherwise, advancing $T_{i-1} \gets T^*$ and $X(T_{i-1}) \gets \hat{x}_N$
   without incrementing the jump count. -/
noncomputable def pdmpSimStep {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε : ℝ) (ω : ℝ) (N : ℕ) (u v : ℝ)
    (s : PDMPSimIterate n m) : PDMPSimIterate n m :=
  let tStar := s.time + ω
  let h := ω / (N : ℝ)
  let xMinus := conservingEulerIterate params h N s.state
  let lam := combinedRate γ η xMinus
  let lamBar := thinningRateBound γ η
  if u ≤ lewisShedlerAcceptProb (combinedRate γ η) lamBar xMinus then
    let auditProb := if 0 < lam then auditRate γ xMinus / lam else 1 / 2
    let xPost := if v ≤ auditProb then auditMap δ xMinus else imitationMap params.hm ε xMinus
    { time := tStar
      state := xPost
      acceptedJumps := s.acceptedJumps + 1
      jumpTimes := s.jumpTimes ++ [tStar] }
  else
    { time := tStar
      state := xMinus
      acceptedJumps := s.acceptedJumps
      jumpTimes := s.jumpTimes }

/-- Execution of `pdmpSimStep` over a stream of candidate draws $(\omega, N, u, v)$, stopping once
the simulation clock reaches $T_{\mathrm{final}}$. -/
noncomputable def pdmpSimRun {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε T_final : ℝ) (draws : List (ℝ × ℕ × ℝ × ℝ))
    (s : PDMPSimIterate n m) : PDMPSimIterate n m :=
  match draws with
  | [] => s
  | (ω, N, u, v) :: rest =>
    if s.time < T_final then
      pdmpSimRun params γ η δ ε T_final rest (pdmpSimStep params γ η δ ε ω N u v s)
    else
      s

/-- Monotonicity of the simulation clock across a candidate step with $\omega \ge 0$. -/
theorem pdmpSimStep_time_ge {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε ω : ℝ) (hω : 0 ≤ ω) (N : ℕ) (u v : ℝ) (s : PDMPSimIterate n m) :
    s.time ≤ (pdmpSimStep params γ η δ ε ω N u v s).time := by
  dsimp only [pdmpSimStep]
  split_ifs <;> linarith

/-- One step of `pdmpSimStep` preserves simplex membership $X \in \mathcal{X}$ whenever
$\delta, \epsilon \in (0, 1]$ and the $N$ conserving Euler substeps remain non-negative with
positive total mass. -/
theorem pdmpSimStep_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m)
    {γ η δ ε : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) 1)
    {ω : ℝ} {N : ℕ} {u v : ℝ} {s : PDMPSimIterate n m}
    (hs : s.state ∈ taxSimplex n m)
    (heuler : ∀ r < N,
      (∀ j α, 0 ≤ standardEulerStep params (ω / (N : ℝ))
        (conservingEulerIterate params (ω / (N : ℝ)) r s.state) (j, α)) ∧
      0 < totalPopulation (standardEulerStep params (ω / (N : ℝ))
        (conservingEulerIterate params (ω / (N : ℝ)) r s.state))) :
    (pdmpSimStep params γ η δ ε ω N u v s).state ∈ taxSimplex n m := by
  have hxMinus : conservingEulerIterate params (ω / (N : ℝ)) N s.state ∈ taxSimplex n m :=
    conservingEulerIterate_mem_taxSimplex params (ω / (N : ℝ)) hs N heuler
  dsimp only [pdmpSimStep]
  by_cases hacc : u ≤ lewisShedlerAcceptProb (combinedRate γ η) (thinningRateBound γ η)
      (conservingEulerIterate params (ω / (N : ℝ)) N s.state)
  · simp only [hacc, ↓reduceIte]
    by_cases haud : v ≤ (if 0 < combinedRate γ η
        (conservingEulerIterate params (ω / (N : ℝ)) N s.state) then
      auditRate γ (conservingEulerIterate params (ω / (N : ℝ)) N s.state) /
        combinedRate γ η (conservingEulerIterate params (ω / (N : ℝ)) N s.state) else 1 / 2)
    · simp only [haud, ↓reduceIte]
      exact auditMap_mem_taxSimplex hδ hxMinus
    · simp only [haud, ↓reduceIte]
      exact imitationMap_mem_taxSimplex params.hm hε hxMinus
  · simp only [hacc, ↓reduceIte]
    exact hxMinus

/-- Existence of a positive substep threshold $h_{\max} > 0$ such that whenever the substep size
$\omega / N$ lies in $[0, h_{\max}]$ and $\delta, \epsilon \in (0, 1]$, `pdmpSimStep` preserves
`taxSimplex n m` unconditionally on every simulation state $s$ with $s.\mathrm{state} \in
\mathcal{X}$. -/
theorem exists_pos_step_pdmpSimStep_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m) :
    ∃ h_max : ℝ, 0 < h_max ∧ ∀ (γ η : ℝ) {δ ε : ℝ},
      δ ∈ Ioc (0 : ℝ) 1 → ε ∈ Ioc (0 : ℝ) 1 →
      ∀ {ω : ℝ} {N : ℕ} (u v : ℝ) {s : PDMPSimIterate n m},
        ω / (N : ℝ) ∈ Icc 0 h_max → s.state ∈ taxSimplex n m →
        (pdmpSimStep params γ η δ ε ω N u v s).state ∈ taxSimplex n m := by
  obtain ⟨h_max, hh_pos, hh_spec⟩ := exists_pos_step_standardEulerStep_nonneg params
  refine ⟨h_max, hh_pos, fun γ η δ ε hδ hε ω N u v s hh hs ↦ ?_⟩
  have hiter : ∀ k : ℕ,
      conservingEulerIterate params (ω / (N : ℝ)) k s.state ∈ taxSimplex n m := by
    intro k
    induction k with
    | zero => exact hs
    | succ r ih =>
      obtain ⟨hnn, hmass⟩ := hh_spec hh ih
      exact conservingEulerStep_mem_taxSimplex params _ _ hnn hmass
  exact pdmpSimStep_mem_taxSimplex params hδ hε hs fun r _ ↦ hh_spec hh (hiter r)

/-- Execution of `pdmpSimRun` over a finite draw stream preserves simplex membership
$X \in \mathcal{X}$ whenever every candidate step maps $\mathcal{X}$ into $\mathcal{X}$. -/
theorem pdmpSimRun_mem_taxSimplex {n m : ℕ} (params : TaxEconomy n m)
    (γ η δ ε T_final : ℝ)
    (draws : List (ℝ × ℕ × ℝ × ℝ)) {s : PDMPSimIterate n m}
    (hs : s.state ∈ taxSimplex n m)
    (hdraws : ∀ draw ∈ draws, ∀ st : PDMPSimIterate n m, st.state ∈ taxSimplex n m →
      (pdmpSimStep params γ η δ ε draw.1 draw.2.1 draw.2.2.1 draw.2.2.2 st).state ∈
        taxSimplex n m) :
    (pdmpSimRun params γ η δ ε T_final draws s).state ∈ taxSimplex n m := by
  induction draws generalizing s with
  | nil => exact hs
  | cons d rest ih =>
    dsimp only [pdmpSimRun]
    split_ifs
    · exact ih (hdraws d (List.mem_cons.mpr (.inl rfl)) s hs)
        (fun d' hd' ↦ hdraws d' (List.mem_cons.mpr (.inr hd')))
    · exact hs

end Papers.arxiv_2605_23919

end
