module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ligia Liani Barz, José Rafael Santos Furlanetto, and Fernando Deeke Sasse, "Compartmental
Epidemiological Models: Discussing Fundamental Elements via the SIR Model", arXiv:2609.21904,
https://arxiv.org/abs/2609.21904 (Letters in Biomathematics 13(3), 224-242 (2026)).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2609_21904.Compartmental
public import Papers.arxiv_2609_21904.KermackMcKendrick

import Mathlib.Analysis.Calculus.Monotone
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Exponential Discrete SIR Models, Infectivity Kernels, and Geometric Survival

This module formalizes Sections 7.2–7.4, Section 8, and the exponential-vs-basic SIR positivity
comparison of Section 9 (`arXiv:2609.21904`, Barz, Furlanetto, and Sasse, 2026):

1. **Density-dependent Bernoulli escape and exponential discrete SIR**
   (`\label{eq-km8}`–`\label{eq-km17b}`):
   Models independent infection attempts by `m` infectious individuals as a product measure of
   `bernoulliMeasure (1 : ℕ) 0 p` on `Fin m → ℕ`, proves the escape probability equals
   `(1 - (p : ℝ)) ^ m` (`bernoulliEscapeProb_eq`), defines
   `densityBernoulliBeta p = -Real.log (1 - p)`,
   establishes its exponential escape identities, and defines `expDensityDiscreteSIRStep` and
   `expDensityDiscreteSIR` with exact population conservation, incidence reformulation,
   unconditional forward invariance of `SIRState.InSimplex N` for all `0 ≤ βbar` and `0 ≤ γ ≤ 1`,
   and monotonicity of `S` and `R`.
2. **Frequency-dependent Bernoulli escape, exponential discrete SIR, and parameter scaling**
   (`\label{eq-km18}`–`\label{eq-km27}`):
   Defines `freqBernoulliBeta k N = -N * Real.log (1 - k / N)`, connects it to the Bernoulli
   product escape probability with contact probability `k / N`, defines `expFreqDiscreteSIRStep`
   and `expFreqDiscreteSIR`, proves fixed-`N` equivalence with the density-dependent step at
   `β' / N` and unconditional simplex invariance, and proves quantitative bounds
   (`neg_log_one_sub_bounds`) together with the `O(1 / N^2)` and `O(1 / N)` asymptotic scaling
   laws comparing `naiveFreqBeta` (`β_N`) and `freqBernoulliBeta` (`β'`).
3. **Explicit infectivity kernel and geometric infectious survival**
   (`\label{subsec:Ak_exponencial}`, `\label{eq_kmA3}`–`\label{eq_kmA16b}`):
   Proves the backward iteration identity `infectious_backward_iter`, the finite-past and bounded
   infinite renewal sums `infectious_eq_tsum_of_zero_past` and `infectious_hasSum_of_bounded`,
   defines `expDensityKernel` and `expFreqKernel`, evaluates `discreteCumulativeForce` in terms of
   `I t`, connects `expDensityDiscreteSIR` and `expFreqDiscreteSIR` via zero-past extensions, and
   computes geometric survival probabilities (`geometricSurvivalProb_eq`), mean infectious duration
   `1 / γ` (`geometricInfectiousMean_eq`), and independent-step Bernoulli survival
   (`bernoulliSurvival_eq`).
4. **Measles and large-`β'` nonnegativity witnesses** (Section 9):
   Verifies global simplex invariance for `expFreqDiscreteSIR` on the measles parameters
   `β' = 1.5, γ = 0.12, N = 5000` and on the large-transmissibility regime `β' = 20, γ = 0.12,
   N = 500` where `linearDiscreteSIRStep` turns negative at step `1`.

## Main declarations

* `Papers.arxiv_2609_21904.bernoulliEscapeProb_eq`, `Papers.arxiv_2609_21904.densityBernoulliBeta`,
  `Papers.arxiv_2609_21904.densityBernoulliBeta_nonneg`,
  `Papers.arxiv_2609_21904.one_sub_rpow_eq_exp_densityBernoulliBeta`,
  `Papers.arxiv_2609_21904.one_sub_pow_eq_exp_densityBernoulliBeta`,
  `Papers.arxiv_2609_21904.bernoulliEscapeProb_eq_exp`
* `expDensityDiscreteSIRStep`, `expDensityDiscreteSIR`,
  `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep_I_eq_incidence`,
  `Papers.arxiv_2609_21904.totalPop_expDensityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.totalPop_expDensityDiscreteSIR`,
  `Papers.arxiv_2609_21904.inSimplex_expDensityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.inSimplex_expDensityDiscreteSIR`,
  `Papers.arxiv_2609_21904.antitone_expDensityDiscreteSIR_S`,
  `Papers.arxiv_2609_21904.monotone_expDensityDiscreteSIR_R`
* `Papers.arxiv_2609_21904.freqBernoulliBeta`, `Papers.arxiv_2609_21904.freqBernoulliBeta_nonneg`,
  `Papers.arxiv_2609_21904.one_sub_div_rpow_eq_exp_freqBernoulliBeta`,
  `Papers.arxiv_2609_21904.one_sub_div_pow_eq_exp_freqBernoulliBeta`,
  `Papers.arxiv_2609_21904.freqBernoulliEscapeProb_eq`
* `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep`, `Papers.arxiv_2609_21904.expFreqDiscreteSIR`,
  `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.inSimplex_expFreqDiscreteSIRStep`,
  `Papers.arxiv_2609_21904.inSimplex_expFreqDiscreteSIR`
* `Papers.arxiv_2609_21904.naiveFreqBeta`, `Papers.arxiv_2609_21904.neg_log_one_sub_bounds`,
  `naiveFreqBeta_sub_isBigO`, `tendsto_naiveFreqBeta`,
  `freqBernoulliBeta_sub_isBigO`, `tendsto_freqBernoulliBeta`
* `infectious_backward_iter`, `infectious_eq_tsum_of_zero_past`,
  `infectious_hasSum_of_bounded`, `expDensityKernel`,
  `Papers.arxiv_2609_21904.expFreqKernel`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_expDensityKernel_eq_of_zero_past`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_expFreqKernel_eq_of_zero_past`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_expDensityKernel_eq_of_bounded`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_expFreqKernel_eq_of_bounded`,
  `Papers.arxiv_2609_21904.zeroPastS`, `Papers.arxiv_2609_21904.zeroPastI`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_expDensityDiscreteSIR_eq`,
  `Papers.arxiv_2609_21904.discreteCumulativeForce_expFreqDiscreteSIR_eq`
* `geometricSurvivalProb_eq`, `geometricInfectiousMean_eq`,
  `Papers.arxiv_2609_21904.bernoulliSurvival_eq`,
  `Papers.arxiv_2609_21904.geometricSurvivalProb_eq_bernoulliSurvival`
* `Papers.arxiv_2609_21904.measles_expFreqDiscreteSIR_inSimplex`,
  `Papers.arxiv_2609_21904.largeBeta_expFreqDiscreteSIR_inSimplex`,
  `Papers.arxiv_2609_21904.largeBeta_linearDiscreteSIRStep_S_neg`,
  `Papers.arxiv_2609_21904.largeBeta_linearDiscreteSIRStep_not_inSimplex`

## Source correspondence

* `main.tex`:
  * `\label{eq-km8}`, `\label{eq-km9}`: `Papers.arxiv_2609_21904.bernoulliEscapeProb_eq`,
    `densityBernoulliBeta`, `densityBernoulliBeta_nonneg`,
    `Papers.arxiv_2609_21904.one_sub_rpow_eq_exp_densityBernoulliBeta`,
    `Papers.arxiv_2609_21904.one_sub_pow_eq_exp_densityBernoulliBeta`,
    `Papers.arxiv_2609_21904.bernoulliEscapeProb_eq_exp`
  * `\label{eq-km10}`–`\label{eq-km17b}`: `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep`,
    `Papers.arxiv_2609_21904.expDensityDiscreteSIR`,
    `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep_I_eq_incidence`,
    `Papers.arxiv_2609_21904.totalPop_expDensityDiscreteSIRStep`,
    `Papers.arxiv_2609_21904.totalPop_expDensityDiscreteSIR`,
    `Papers.arxiv_2609_21904.inSimplex_expDensityDiscreteSIRStep`,
    `Papers.arxiv_2609_21904.inSimplex_expDensityDiscreteSIR`
  * `\label{eq-km18}`–`\label{eq-km22}`: `Papers.arxiv_2609_21904.freqBernoulliBeta`,
    `Papers.arxiv_2609_21904.freqBernoulliBeta_nonneg`,
    `Papers.arxiv_2609_21904.one_sub_div_rpow_eq_exp_freqBernoulliBeta`,
    `Papers.arxiv_2609_21904.one_sub_div_pow_eq_exp_freqBernoulliBeta`,
    `Papers.arxiv_2609_21904.freqBernoulliEscapeProb_eq`
  * `\label{eq-km23}`–`\label{eq-km25b}`: `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep`,
    `Papers.arxiv_2609_21904.expFreqDiscreteSIR`,
    `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep`,
    `Papers.arxiv_2609_21904.inSimplex_expFreqDiscreteSIRStep`,
    `Papers.arxiv_2609_21904.inSimplex_expFreqDiscreteSIR`
  * `\label{eq-km26}`, `\label{eq-km27}`: `Papers.arxiv_2609_21904.naiveFreqBeta`,
    `neg_log_one_sub_bounds`, `naiveFreqBeta_sub_isBigO`,
    `tendsto_naiveFreqBeta`, `freqBernoulliBeta_sub_isBigO`,
    `Papers.arxiv_2609_21904.tendsto_freqBernoulliBeta`
  * `\label{subsec:Ak_exponencial}`, `\label{eq_kmA3}`–`\label{eq_kmA16}`:
    `Papers.arxiv_2609_21904.infectious_backward_iter`,
    `Papers.arxiv_2609_21904.infectious_eq_tsum_of_zero_past`,
    `infectious_hasSum_of_bounded`, `expDensityKernel`,
    `Papers.arxiv_2609_21904.expFreqKernel`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce_expDensityKernel_eq_of_zero_past`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce_expFreqKernel_eq_of_zero_past`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce_expDensityKernel_eq_of_bounded`,
    `Papers.arxiv_2609_21904.discreteCumulativeForce_expFreqKernel_eq_of_bounded`
  * `\label{eq_kmA16b}`: `Papers.arxiv_2609_21904.geometricSurvivalProb_eq`,
    `geometricInfectiousMean_eq`, `bernoulliSurvival_eq`,
    `Papers.arxiv_2609_21904.geometricSurvivalProb_eq_bernoulliSurvival`
  * Section 9 (`\label{sec_python}`, lines 900–909):
    `Papers.arxiv_2609_21904.measles_expFreqDiscreteSIR_inSimplex`,
    `Papers.arxiv_2609_21904.largeBeta_expFreqDiscreteSIR_inSimplex`,
    `Papers.arxiv_2609_21904.largeBeta_linearDiscreteSIRStep_S_neg`,
    `Papers.arxiv_2609_21904.largeBeta_linearDiscreteSIRStep_not_inSimplex`
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2609_21904

/-! ## 1. Density-Dependent Bernoulli Escape and Exponential Discrete SIR -/

section DensityDependentBernoulli

private lemma measureReal_pi_bernoulli_all_zero (p : unitInterval) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p)).real
      {ω : Fin m → ℕ | ∀ i, ω i = 0} = (1 - (p : ℝ)) ^ m := by
  have hset : {ω : Fin m → ℕ | ∀ i, ω i = 0} = Set.pi Set.univ (fun _ : Fin m ↦ ({0} : Set ℕ)) := by
    ext ω
    simp
  rw [hset, measureReal_def, Measure.pi_pi]
  have h0 : bernoulliMeasure (1 : ℕ) 0 p ({0} : Set ℕ) =
      (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) :=
    bernoulliMeasure_apply_of_notMem_of_mem (x := (1 : ℕ)) (y := (0 : ℕ)) p
      (measurableSet_singleton (0 : ℕ)) (by simp) rfl
  simp_rw [h0, ENNReal.toReal_prod, ENNReal.coe_toReal, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- On the product probability space `Fin m → ℕ` modeling `m` independent infectious individuals
each infecting a fixed susceptible individual with probability `p`, the probability that the
susceptible individual escapes infection from all `m` individuals equals `(1 - p) ^ m`. -/
theorem bernoulliEscapeProb_eq (p : unitInterval) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p)).real
      {ω : Fin m → ℕ | ∀ i, ω i = 0} = (1 - (p : ℝ)) ^ m :=
  measureReal_pi_bernoulli_all_zero p m

/-- Effective density-dependent transmission coefficient `βbar = -log (1 - p)` associated with
per-pair transmission probability `p`. -/
noncomputable def densityBernoulliBeta (p : ℝ) : ℝ :=
  -Real.log (1 - p)

/-- Defining equality for `Epidemiology.SIR.densityBernoulliBeta`. -/
theorem densityBernoulliBeta_def : densityBernoulliBeta = fun p ↦ -Real.log (1 - p) := rfl

/-- Evaluation of `Epidemiology.SIR.densityBernoulliBeta`. -/
@[simp, grind =]
theorem densityBernoulliBeta_apply (p : ℝ) : densityBernoulliBeta p = -Real.log (1 - p) := rfl

/-- Nonnegativity of `densityBernoulliBeta p` for `0 ≤ p < 1`. -/
theorem densityBernoulliBeta_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ densityBernoulliBeta p := by
  rw [densityBernoulliBeta_apply]
  have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

/-- Exact exponential form `(1 - p) ^ I = exp (-densityBernoulliBeta p * I)` of the Bernoulli
escape probability for `p < 1` and real exponent `I`. -/
theorem one_sub_rpow_eq_exp_densityBernoulliBeta {p : ℝ} (hp : p < 1) (I : ℝ) :
    (1 - p) ^ I = Real.exp (-densityBernoulliBeta p * I) := by
  rw [Real.rpow_def_of_pos (sub_pos.mpr hp), densityBernoulliBeta_apply]
  ring_nf

/-- Exact exponential form `(1 - p) ^ m = exp (-densityBernoulliBeta p * m)` for `p < 1` and
natural exponent `m : ℕ`. -/
theorem one_sub_pow_eq_exp_densityBernoulliBeta {p : ℝ} (hp : p < 1) (m : ℕ) :
    (1 - p) ^ m = Real.exp (-densityBernoulliBeta p * m) := by
  simpa only [Real.rpow_natCast] using one_sub_rpow_eq_exp_densityBernoulliBeta hp (m : ℝ)

/-- Exponential evaluation of the Bernoulli product escape probability for `(p : ℝ) < 1`. -/
theorem bernoulliEscapeProb_eq_exp {p : unitInterval} (hp : (p : ℝ) < 1) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p)).real
      {ω : Fin m → ℕ | ∀ i, ω i = 0} = Real.exp (-densityBernoulliBeta (p : ℝ) * m) :=
  (bernoulliEscapeProb_eq p m).trans (one_sub_pow_eq_exp_densityBernoulliBeta hp m)

/-- One unit-time step of the density-dependent exponential discrete SIR model with transmission
parameter `βbar` and per-step recovery probability `γ`. -/
noncomputable def expDensityDiscreteSIRStep (βbar γ : ℝ) (x : SIRState) : SIRState :=
  ⟨Real.exp (-βbar * x.I) * x.S,
    (1 - Real.exp (-βbar * x.I)) * x.S + (1 - γ) * x.I,
    γ * x.I + x.R⟩

/-- Defining equality for `Epidemiology.SIR.expDensityDiscreteSIRStep`. -/
theorem expDensityDiscreteSIRStep_def (βbar γ : ℝ) (x : SIRState) :
    expDensityDiscreteSIRStep βbar γ x =
      ⟨Real.exp (-βbar * x.I) * x.S,
        (1 - Real.exp (-βbar * x.I)) * x.S + (1 - γ) * x.I,
        γ * x.I + x.R⟩ := rfl

/-- Susceptible component after one step of `expDensityDiscreteSIRStep`. -/
@[simp, grind =]
theorem expDensityDiscreteSIRStep_S (βbar γ : ℝ) (x : SIRState) :
    (expDensityDiscreteSIRStep βbar γ x).S = Real.exp (-βbar * x.I) * x.S := rfl

/-- Infectious component after one step of `expDensityDiscreteSIRStep`. -/
@[simp, grind =]
theorem expDensityDiscreteSIRStep_I (βbar γ : ℝ) (x : SIRState) :
    (expDensityDiscreteSIRStep βbar γ x).I =
      (1 - Real.exp (-βbar * x.I)) * x.S + (1 - γ) * x.I := rfl

/-- Recovered component after one step of `expDensityDiscreteSIRStep`. -/
@[simp, grind =]
theorem expDensityDiscreteSIRStep_R (βbar γ : ℝ) (x : SIRState) :
    (expDensityDiscreteSIRStep βbar γ x).R = γ * x.I + x.R := rfl

/-- Incidence-form identity for the infectious update of `expDensityDiscreteSIRStep`. -/
theorem expDensityDiscreteSIRStep_I_eq_incidence (βbar γ : ℝ) (x : SIRState) :
    (expDensityDiscreteSIRStep βbar γ x).I =
      (x.S - (expDensityDiscreteSIRStep βbar γ x).S) + (1 - γ) * x.I := by
  rw [expDensityDiscreteSIRStep_I, expDensityDiscreteSIRStep_S]
  ring

/-- Identification of `expDensityDiscreteSIRStep` as `linearDiscreteSIRStep` with step infection
probability `1 - exp (-βbar * x.I)`. -/
theorem expDensityDiscreteSIRStep_eq_linearDiscreteSIRStep (βbar γ : ℝ) (x : SIRState) :
    expDensityDiscreteSIRStep βbar γ x =
      linearDiscreteSIRStep (1 - Real.exp (-βbar * x.I)) γ x := by
  ext
  · rw [expDensityDiscreteSIRStep_S, linearDiscreteSIRStep_S_eq_one_sub]
    ring
  · rw [expDensityDiscreteSIRStep_I, linearDiscreteSIRStep_I]
    ring
  · rw [expDensityDiscreteSIRStep_R, linearDiscreteSIRStep_R]
    ring

/-- One step of `expDensityDiscreteSIRStep` conserves total population identically. -/
@[simp, grind =]
theorem totalPop_expDensityDiscreteSIRStep (βbar γ : ℝ) (x : SIRState) :
    (expDensityDiscreteSIRStep βbar γ x).totalPop = x.totalPop := by
  rw [expDensityDiscreteSIRStep_eq_linearDiscreteSIRStep, totalPop_linearDiscreteSIRStep]

/-- **Unconditional forward invariance of the population simplex** under
`expDensityDiscreteSIRStep` for all `0 ≤ βbar` and `0 ≤ γ ≤ 1` (without any upper bound on
`βbar` or `N`). -/
theorem inSimplex_expDensityDiscreteSIRStep {N βbar γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hβ : 0 ≤ βbar) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (expDensityDiscreteSIRStep βbar γ x).InSimplex N := by
  rw [expDensityDiscreteSIRStep_eq_linearDiscreteSIRStep]
  have hexp_le : Real.exp (-βbar * x.I) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [hx.I_nonneg]
  have hlam0 : 0 ≤ 1 - Real.exp (-βbar * x.I) := sub_nonneg.mpr hexp_le
  have hlam1 : 1 - Real.exp (-βbar * x.I) ≤ 1 := by linarith [Real.exp_nonneg (-βbar * x.I)]
  exact inSimplex_linearDiscreteSIRStep hx hlam0 hlam1 hγ0 hγ1

/-- Susceptibles are nonincreasing across one step of `expDensityDiscreteSIRStep` when `0 ≤ βbar`,
`0 ≤ x.S`, and `0 ≤ x.I`. -/
theorem expDensityDiscreteSIRStep_S_le {βbar γ : ℝ} {x : SIRState}
    (hβ : 0 ≤ βbar) (hS : 0 ≤ x.S) (hI : 0 ≤ x.I) :
    (expDensityDiscreteSIRStep βbar γ x).S ≤ x.S := by
  rw [expDensityDiscreteSIRStep_S]
  have hexp_le : Real.exp (-βbar * x.I) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hexp_le hS

/-- Recovered individuals are nondecreasing across one step of `expDensityDiscreteSIRStep` when
`0 ≤ γ` and `0 ≤ x.I`. -/
theorem expDensityDiscreteSIRStep_R_ge {βbar γ : ℝ} {x : SIRState}
    (hγ : 0 ≤ γ) (hI : 0 ≤ x.I) :
    x.R ≤ (expDensityDiscreteSIRStep βbar γ x).R := by
  rw [expDensityDiscreteSIRStep_R]
  linarith [mul_nonneg hγ hI]

/-- Trajectory at step `n : ℕ` of the density-dependent exponential discrete SIR model starting
from initial state `x₀`. -/
noncomputable def expDensityDiscreteSIR (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) : SIRState :=
  (expDensityDiscreteSIRStep βbar γ)^[n] x₀

/-- Defining equality for `Epidemiology.SIR.expDensityDiscreteSIR`. -/
theorem expDensityDiscreteSIR_def (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    expDensityDiscreteSIR βbar γ x₀ n = (expDensityDiscreteSIRStep βbar γ)^[n] x₀ := rfl

/-- Initial state at step `0` of `expDensityDiscreteSIR`. -/
@[simp, grind =]
theorem expDensityDiscreteSIR_zero (βbar γ : ℝ) (x₀ : SIRState) :
    expDensityDiscreteSIR βbar γ x₀ 0 = x₀ := rfl

/-- Recurrence step `n + 1` of `expDensityDiscreteSIR`. -/
@[simp, grind =]
theorem expDensityDiscreteSIR_succ (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    expDensityDiscreteSIR βbar γ x₀ (n + 1) =
      expDensityDiscreteSIRStep βbar γ (expDensityDiscreteSIR βbar γ x₀ n) :=
  Function.iterate_succ_apply' (expDensityDiscreteSIRStep βbar γ) n x₀

/-- Exact total-population conservation along `expDensityDiscreteSIR` trajectories. -/
theorem totalPop_expDensityDiscreteSIR (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    (expDensityDiscreteSIR βbar γ x₀ n).totalPop = x₀.totalPop := by
  induction n with
  | zero => rw [expDensityDiscreteSIR_zero]
  | succ n ih => rw [expDensityDiscreteSIR_succ, totalPop_expDensityDiscreteSIRStep, ih]

/-- **Unconditional simplex invariance** along `expDensityDiscreteSIR` trajectories for all
`0 ≤ βbar` and `0 ≤ γ ≤ 1`. -/
theorem inSimplex_expDensityDiscreteSIR {N βbar γ : ℝ} {x₀ : SIRState}
    (hx₀ : x₀.InSimplex N) (hβ : 0 ≤ βbar) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (expDensityDiscreteSIR βbar γ x₀ n).InSimplex N := by
  induction n with
  | zero => simpa only [expDensityDiscreteSIR_zero] using hx₀
  | succ n ih =>
    rw [expDensityDiscreteSIR_succ]
    exact inSimplex_expDensityDiscreteSIRStep ih hβ hγ0 hγ1

/-- Susceptibles are antitone (nonincreasing) along simplex trajectories of
`expDensityDiscreteSIR`. -/
theorem antitone_expDensityDiscreteSIR_S {N βbar γ : ℝ} {x₀ : SIRState}
    (hx₀ : x₀.InSimplex N) (hβ : 0 ≤ βbar) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Antitone (fun n ↦ (expDensityDiscreteSIR βbar γ x₀ n).S) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hmem := inSimplex_expDensityDiscreteSIR hx₀ hβ hγ0 hγ1 n
  rw [expDensityDiscreteSIR_succ]
  exact expDensityDiscreteSIRStep_S_le hβ hmem.S_nonneg hmem.I_nonneg

/-- Recovered individuals are monotone (nondecreasing) along simplex trajectories of
`expDensityDiscreteSIR`. -/
theorem monotone_expDensityDiscreteSIR_R {N βbar γ : ℝ} {x₀ : SIRState}
    (hx₀ : x₀.InSimplex N) (hβ : 0 ≤ βbar) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    Monotone (fun n ↦ (expDensityDiscreteSIR βbar γ x₀ n).R) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hmem := inSimplex_expDensityDiscreteSIR hx₀ hβ hγ0 hγ1 n
  rw [expDensityDiscreteSIR_succ]
  exact expDensityDiscreteSIRStep_R_ge hγ0 hmem.I_nonneg

end DensityDependentBernoulli

/-! ## 2. Frequency-Dependent Bernoulli Escape, Exponential Discrete SIR, and Parameter Scaling -/

section FrequencyDependentBernoulli

/-- Effective frequency-dependent transmission coefficient `β' = -N * log (1 - k / N)` associated
with expected contact parameter `k` and total population `N`. -/
noncomputable def freqBernoulliBeta (k N : ℝ) : ℝ :=
  -N * Real.log (1 - k / N)

/-- Defining equality for `Epidemiology.SIR.freqBernoulliBeta`. -/
theorem freqBernoulliBeta_def : freqBernoulliBeta = fun k N ↦ -N * Real.log (1 - k / N) := rfl

/-- Evaluation of `Epidemiology.SIR.freqBernoulliBeta`. -/
@[simp, grind =]
theorem freqBernoulliBeta_apply (k N : ℝ) :
    freqBernoulliBeta k N = -N * Real.log (1 - k / N) := rfl

/-- Nonnegativity of `freqBernoulliBeta k N` for `0 ≤ k < N` and `0 < N`. -/
theorem freqBernoulliBeta_nonneg {k N : ℝ} (hk0 : 0 ≤ k) (hkN : k < N) (hN : 0 < N) :
    0 ≤ freqBernoulliBeta k N := by
  rw [freqBernoulliBeta_apply]
  have hkN_div_nonneg : 0 ≤ k / N := div_nonneg hk0 hN.le
  have hkN_div_lt : k / N < 1 := (div_lt_one hN).mpr hkN
  have hlog : Real.log (1 - k / N) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hN.le) hlog

/-- Exact exponential identity `(1 - k / N) ^ I = exp (-freqBernoulliBeta k N * I / N)` for
`k < N`, `0 < N`, and real exponent `I`. -/
theorem one_sub_div_rpow_eq_exp_freqBernoulliBeta {k N : ℝ} (hkN : k < N) (hN : 0 < N) (I : ℝ) :
    (1 - k / N) ^ I = Real.exp (-freqBernoulliBeta k N * I / N) := by
  have hpos : 0 < 1 - k / N := sub_pos.mpr ((div_lt_one hN).mpr hkN)
  rw [Real.rpow_def_of_pos hpos, freqBernoulliBeta_apply]
  congr 1
  field_simp [hN.ne']

/-- Exact exponential identity `(1 - k / N) ^ m = exp (-freqBernoulliBeta k N * m / N)` for
`k < N`, `0 < N`, and natural exponent `m : ℕ`. -/
theorem one_sub_div_pow_eq_exp_freqBernoulliBeta {k N : ℝ} (hkN : k < N) (hN : 0 < N) (m : ℕ) :
    (1 - k / N) ^ m = Real.exp (-freqBernoulliBeta k N * m / N) := by
  simpa only [Real.rpow_natCast] using one_sub_div_rpow_eq_exp_freqBernoulliBeta hkN hN (m : ℝ)

/-- Frequency-dependent Bernoulli product escape probability with per-pair transmission
probability `k / N` over `m` independent infectious individuals. -/
theorem freqBernoulliEscapeProb_eq {k N : ℝ} (hk0 : 0 ≤ k) (hkN : k < N) (hN : 0 < N) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦
      bernoulliMeasure (1 : ℕ) 0
        ⟨k / N, ⟨div_nonneg hk0 hN.le, (div_le_one hN).mpr hkN.le⟩⟩)).real
      {ω : Fin m → ℕ | ∀ i, ω i = 0} = Real.exp (-freqBernoulliBeta k N * m / N) := by
  simpa using (bernoulliEscapeProb_eq
    ⟨k / N, ⟨div_nonneg hk0 hN.le, (div_le_one hN).mpr hkN.le⟩⟩ m).trans
    (one_sub_div_pow_eq_exp_freqBernoulliBeta hkN hN m)

/-- One unit-time step of the frequency-dependent exponential discrete SIR model with transmission
parameter `β'`, per-step recovery probability `γ`, and population size `N`. -/
noncomputable def expFreqDiscreteSIRStep (β' γ N : ℝ) (x : SIRState) : SIRState :=
  ⟨Real.exp (-β' * x.I / N) * x.S,
    (1 - Real.exp (-β' * x.I / N)) * x.S + (1 - γ) * x.I,
    γ * x.I + x.R⟩

/-- Defining equality for `Epidemiology.SIR.expFreqDiscreteSIRStep`. -/
theorem expFreqDiscreteSIRStep_def (β' γ N : ℝ) (x : SIRState) :
    expFreqDiscreteSIRStep β' γ N x =
      ⟨Real.exp (-β' * x.I / N) * x.S,
        (1 - Real.exp (-β' * x.I / N)) * x.S + (1 - γ) * x.I,
        γ * x.I + x.R⟩ := rfl

/-- Susceptible component after one step of `expFreqDiscreteSIRStep`. -/
@[simp, grind =]
theorem expFreqDiscreteSIRStep_S (β' γ N : ℝ) (x : SIRState) :
    (expFreqDiscreteSIRStep β' γ N x).S = Real.exp (-β' * x.I / N) * x.S := rfl

/-- Infectious component after one step of `expFreqDiscreteSIRStep`. -/
@[simp, grind =]
theorem expFreqDiscreteSIRStep_I (β' γ N : ℝ) (x : SIRState) :
    (expFreqDiscreteSIRStep β' γ N x).I =
      (1 - Real.exp (-β' * x.I / N)) * x.S + (1 - γ) * x.I := rfl

/-- Recovered component after one step of `expFreqDiscreteSIRStep`. -/
@[simp, grind =]
theorem expFreqDiscreteSIRStep_R (β' γ N : ℝ) (x : SIRState) :
    (expFreqDiscreteSIRStep β' γ N x).R = γ * x.I + x.R := rfl

/-- Incidence-form identity for the infectious update of `expFreqDiscreteSIRStep`. -/
theorem expFreqDiscreteSIRStep_I_eq_incidence (β' γ N : ℝ) (x : SIRState) :
    (expFreqDiscreteSIRStep β' γ N x).I =
      (x.S - (expFreqDiscreteSIRStep β' γ N x).S) + (1 - γ) * x.I := by
  rw [expFreqDiscreteSIRStep_I, expFreqDiscreteSIRStep_S]
  ring

/-- Fixed-`N` equivalence between `expFreqDiscreteSIRStep β' γ N` and
`expDensityDiscreteSIRStep (β' / N) γ`. -/
theorem expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep (β' γ N : ℝ) (x : SIRState) :
    expFreqDiscreteSIRStep β' γ N x = expDensityDiscreteSIRStep (β' / N) γ x := by
  have harg : -(β' * x.I) / N = -(β' / N) * x.I := by ring
  ext
  · simp [expFreqDiscreteSIRStep_S, expDensityDiscreteSIRStep_S, harg]
  · simp [expFreqDiscreteSIRStep_I, expDensityDiscreteSIRStep_I, harg]
  · simp [expFreqDiscreteSIRStep_R, expDensityDiscreteSIRStep_R]

/-- One step of `expFreqDiscreteSIRStep` conserves total population identically. -/
@[simp, grind =]
theorem totalPop_expFreqDiscreteSIRStep (β' γ N : ℝ) (x : SIRState) :
    (expFreqDiscreteSIRStep β' γ N x).totalPop = x.totalPop := by
  rw [expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep, totalPop_expDensityDiscreteSIRStep]

/-- **Unconditional forward invariance of the population simplex** under `expFreqDiscreteSIRStep`
for all `0 ≤ β'`, `0 ≤ γ ≤ 1`, and `0 < N`. -/
theorem inSimplex_expFreqDiscreteSIRStep {N β' γ : ℝ} {x : SIRState} (hx : x.InSimplex N)
    (hβ : 0 ≤ β') (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hN : 0 < N) :
    (expFreqDiscreteSIRStep β' γ N x).InSimplex N := by
  rw [expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep]
  exact inSimplex_expDensityDiscreteSIRStep hx (div_nonneg hβ hN.le) hγ0 hγ1

/-- Trajectory at step `n : ℕ` of the frequency-dependent exponential discrete SIR model starting
from initial state `x₀`. -/
noncomputable def expFreqDiscreteSIR (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) : SIRState :=
  (expFreqDiscreteSIRStep β' γ N)^[n] x₀

/-- Defining equality for `Epidemiology.SIR.expFreqDiscreteSIR`. -/
theorem expFreqDiscreteSIR_def (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    expFreqDiscreteSIR β' γ N x₀ n = (expFreqDiscreteSIRStep β' γ N)^[n] x₀ := rfl

/-- Initial state at step `0` of `expFreqDiscreteSIR`. -/
@[simp, grind =]
theorem expFreqDiscreteSIR_zero (β' γ N : ℝ) (x₀ : SIRState) :
    expFreqDiscreteSIR β' γ N x₀ 0 = x₀ := rfl

/-- Recurrence step `n + 1` of `expFreqDiscreteSIR`. -/
@[simp, grind =]
theorem expFreqDiscreteSIR_succ (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    expFreqDiscreteSIR β' γ N x₀ (n + 1) =
      expFreqDiscreteSIRStep β' γ N (expFreqDiscreteSIR β' γ N x₀ n) :=
  Function.iterate_succ_apply' (expFreqDiscreteSIRStep β' γ N) n x₀

/-- Fixed-`N` equivalence between `expFreqDiscreteSIR` and `expDensityDiscreteSIR (β' / N)`. -/
theorem expFreqDiscreteSIR_eq_expDensityDiscreteSIR (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    expFreqDiscreteSIR β' γ N x₀ n = expDensityDiscreteSIR (β' / N) γ x₀ n := by
  induction n with
  | zero => rw [expFreqDiscreteSIR_zero, expDensityDiscreteSIR_zero]
  | succ n ih =>
    rw [expFreqDiscreteSIR_succ, expDensityDiscreteSIR_succ, ih,
      expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep]

/-- Exact total-population conservation along `expFreqDiscreteSIR` trajectories. -/
theorem totalPop_expFreqDiscreteSIR (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    (expFreqDiscreteSIR β' γ N x₀ n).totalPop = x₀.totalPop := by
  rw [expFreqDiscreteSIR_eq_expDensityDiscreteSIR, totalPop_expDensityDiscreteSIR]

/-- **Unconditional simplex invariance** along `expFreqDiscreteSIR` trajectories for all `0 ≤ β'`,
`0 ≤ γ ≤ 1`, and `0 < N`. -/
theorem inSimplex_expFreqDiscreteSIR {N β' γ : ℝ} {x₀ : SIRState}
    (hx₀ : x₀.InSimplex N) (hβ : 0 ≤ β') (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hN : 0 < N) (n : ℕ) :
    (expFreqDiscreteSIR β' γ N x₀ n).InSimplex N := by
  rw [expFreqDiscreteSIR_eq_expDensityDiscreteSIR]
  exact inSimplex_expDensityDiscreteSIR hx₀ (div_nonneg hβ hN.le) hγ0 hγ1 n

/-- Susceptibles are antitone (nonincreasing) along simplex trajectories of `expFreqDiscreteSIR`. -/
theorem antitone_expFreqDiscreteSIR_S {N β' γ : ℝ} {x₀ : SIRState}
    (hx₀ : x₀.InSimplex N) (hβ : 0 ≤ β') (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hN : 0 < N) :
    Antitone (fun n ↦ (expFreqDiscreteSIR β' γ N x₀ n).S) := by
  simp_rw [expFreqDiscreteSIR_eq_expDensityDiscreteSIR]
  exact antitone_expDensityDiscreteSIR_S hx₀ (div_nonneg hβ hN.le) hγ0 hγ1

/-- Recovered individuals are monotone (nondecreasing) along simplex trajectories of
`expFreqDiscreteSIR`. -/
theorem monotone_expFreqDiscreteSIR_R {N β' γ : ℝ} {x₀ : SIRState}
    (hx₀ : x₀.InSimplex N) (hβ : 0 ≤ β') (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hN : 0 < N) :
    Monotone (fun n ↦ (expFreqDiscreteSIR β' γ N x₀ n).R) := by
  simp_rw [expFreqDiscreteSIR_eq_expDensityDiscreteSIR]
  exact monotone_expDensityDiscreteSIR_R hx₀ (div_nonneg hβ hN.le) hγ0 hγ1

/-- Unscaled population-dependent parameter `β_N = -log (1 - k / N)`. -/
noncomputable def naiveFreqBeta (k N : ℝ) : ℝ :=
  -Real.log (1 - k / N)

/-- Defining equality for `Epidemiology.SIR.naiveFreqBeta`. -/
theorem naiveFreqBeta_def : naiveFreqBeta = fun k N ↦ -Real.log (1 - k / N) := rfl

/-- Evaluation of `Epidemiology.SIR.naiveFreqBeta`. -/
@[simp, grind =]
theorem naiveFreqBeta_apply (k N : ℝ) : naiveFreqBeta k N = -Real.log (1 - k / N) := rfl

/-- Scaling relation `freqBernoulliBeta k N = N * naiveFreqBeta k N`. -/
theorem freqBernoulliBeta_eq_mul_naiveFreqBeta (k N : ℝ) :
    freqBernoulliBeta k N = N * naiveFreqBeta k N := by
  rw [freqBernoulliBeta_apply, naiveFreqBeta_apply]
  ring

/-- Quantitative two-sided remainder bounds for `-log (1 - u) - u` on `[0, 1 / 2]`:
`0 ≤ -log (1 - u) - u ≤ u ^ 2`. -/
theorem neg_log_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    0 ≤ -Real.log (1 - u) - u ∧ -Real.log (1 - u) - u ≤ u ^ 2 := by
  constructor
  · have hpos : 0 < 1 - u := by linarith
    linarith [Real.log_le_sub_one_of_pos hpos]
  · let g : ℝ → ℝ := fun t ↦ t + t ^ 2 + Real.log (1 - t)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        HasDerivAt g (1 + 2 * t + (-1) / (1 - t)) t := by
      intro t ht
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t :=
        hsub.log (by linarith [ht.2])
      have hpoly : HasDerivAt (fun s : ℝ ↦ s + s ^ 2) (1 + 2 * t) t := by
        simpa using (hasDerivAt_id' t).fun_add (hasDerivAt_pow 2 t)
      exact hpoly.fun_add hlog
    have hg_mono : MonotoneOn g (Icc (0 : ℝ) (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
      · intro t ht
        exact (hg_deriv t ht).continuousAt.continuousWithinAt
      · intro t ht
        exact (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htIcc : t ∈ Icc (0 : ℝ) (1 / 2) := interior_subset ht
        rw [(hg_deriv t htIcc).deriv]
        have hpos : 0 < 1 - t := by linarith [htIcc.2]
        have hnum : 0 ≤ t * (1 - 2 * t) := mul_nonneg htIcc.1 (by linarith [htIcc.2])
        have hid : 1 + 2 * t + (-1) / (1 - t) = t * (1 - 2 * t) / (1 - t) := by
          field_simp [hpos.ne']
          ring
        rw [hid]
        exact div_nonneg hnum hpos.le
    have hg0 : g 0 = 0 := by simp [g]
    have hgu : g 0 ≤ g u := hg_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    dsimp only [g] at hgu
    linarith

/-- Quantitative remainder bounds for `naiveFreqBeta k N - k / N` when `0 ≤ k`, `2 * k ≤ N`,
and `0 < N`. -/
theorem naiveFreqBeta_sub_bounds {k N : ℝ} (hk : 0 ≤ k) (hkN : 2 * k ≤ N) (hN : 0 < N) :
    0 ≤ naiveFreqBeta k N - k / N ∧ naiveFreqBeta k N - k / N ≤ k ^ 2 / N ^ 2 := by
  have hu0 : 0 ≤ k / N := div_nonneg hk hN.le
  have hu1 : k / N ≤ 1 / 2 := (div_le_iff₀ hN).mpr (by linarith)
  obtain ⟨hlo, hhi⟩ := neg_log_one_sub_bounds hu0 hu1
  rw [naiveFreqBeta_apply]
  refine ⟨hlo, ?_⟩
  simpa only [div_pow] using hhi

/-- Quantitative remainder bounds for `freqBernoulliBeta k N - k` when `0 ≤ k`, `2 * k ≤ N`,
and `0 < N`. -/
theorem freqBernoulliBeta_sub_bounds {k N : ℝ} (hk : 0 ≤ k) (hkN : 2 * k ≤ N) (hN : 0 < N) :
    0 ≤ freqBernoulliBeta k N - k ∧ freqBernoulliBeta k N - k ≤ k ^ 2 / N := by
  obtain ⟨hlo, hhi⟩ := naiveFreqBeta_sub_bounds hk hkN hN
  have heq : freqBernoulliBeta k N - k = N * (naiveFreqBeta k N - k / N) := by
    rw [freqBernoulliBeta_eq_mul_naiveFreqBeta]
    field_simp [hN.ne']
  rw [heq]
  refine ⟨mul_nonneg hN.le hlo, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hhi hN.le
  have hdiv : N * (k ^ 2 / N ^ 2) = k ^ 2 / N := by field_simp [hN.ne']
  linarith

/-- Asymptotic scaling estimate `naiveFreqBeta k N - k / N = O(1 / N ^ 2)` as `N → ∞` for
`0 ≤ k`. -/
theorem naiveFreqBeta_sub_isBigO {k : ℝ} (hk : 0 ≤ k) :
    (fun N : ℝ ↦ naiveFreqBeta k N - k / N) =O[atTop] (fun N : ℝ ↦ 1 / N ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨k ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 * k) 1)] with N hN
  have h2k : 2 * k ≤ N := (le_max_left _ _).trans hN
  have hpos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hN)
  obtain ⟨hlo, hhi⟩ := naiveFreqBeta_sub_bounds hk h2k hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlo,
    abs_of_nonneg (one_div_nonneg.mpr (sq_nonneg N))]
  simpa only [mul_one_div] using hhi

/-- Vanishing limit `naiveFreqBeta k N → 0` as `N → ∞` for `0 ≤ k`. -/
theorem tendsto_naiveFreqBeta {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun N ↦ naiveFreqBeta k N) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun N : ℝ ↦ naiveFreqBeta k N - k / N) atTop (𝓝 0) :=
    (naiveFreqBeta_sub_isBigO hk).trans_tendsto
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)))
  have hlin : Tendsto (fun N : ℝ ↦ k / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [sub_add_cancel, add_zero] using hdiff.add hlin

/-- Asymptotic scaling estimate `freqBernoulliBeta k N - k = O(1 / N)` as `N → ∞` for `0 ≤ k`. -/
theorem freqBernoulliBeta_sub_isBigO {k : ℝ} (hk : 0 ≤ k) :
    (fun N : ℝ ↦ freqBernoulliBeta k N - k) =O[atTop] (fun N : ℝ ↦ 1 / N) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨k ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 * k) 1)] with N hN
  have h2k : 2 * k ≤ N := (le_max_left _ _).trans hN
  have hpos : 0 < N := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hN)
  obtain ⟨hlo, hhi⟩ := freqBernoulliBeta_sub_bounds hk h2k hpos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlo,
    abs_of_nonneg (one_div_nonneg.mpr hpos.le)]
  simpa only [mul_one_div] using hhi

/-- Population-size invariance limit `freqBernoulliBeta k N → k` as `N → ∞` for `0 ≤ k`. -/
theorem tendsto_freqBernoulliBeta {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun N ↦ freqBernoulliBeta k N) atTop (𝓝 k) := by
  have hdiff : Tendsto (fun N : ℝ ↦ freqBernoulliBeta k N - k) atTop (𝓝 0) :=
    (freqBernoulliBeta_sub_isBigO hk).trans_tendsto
      (tendsto_const_nhds.div_atTop tendsto_id)
  simpa only [sub_add_cancel, zero_add] using hdiff.add (tendsto_const_nhds (x := k))

end FrequencyDependentBernoulli

/-! ## 3. Explicit Infectivity Kernel and Geometric Survival -/

section InfectivityKernel

/-- Backward iteration identity for the discrete infectious-compartment recurrence
`I (s + 1) = C s + (1 - γ) * I s`: for every `t : ℤ` and `n : ℕ`,
`I t = (∑ j ∈ Finset.range n, (1 - γ) ^ j * C (t - (j + 1))) + (1 - γ) ^ n * I (t - n)`. -/
theorem infectious_backward_iter {I C : ℤ → ℝ} {γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = C s + (1 - γ) * I s) (t : ℤ) (n : ℕ) :
    I t = (∑ j ∈ Finset.range n, (1 - γ) ^ j * C (t - (j + 1))) + (1 - γ) ^ n * I (t - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : I (t - n) = C (t - (n + 1)) + (1 - γ) * I (t - (n + 1)) := by
      have harg : (t - ((n : ℤ) + 1)) + 1 = t - (n : ℤ) := by ring
      simpa only [harg, Nat.cast_add, Nat.cast_one] using hrec (t - ((n : ℤ) + 1))
    rw [Finset.sum_range_succ, ih, hstep]
    push_cast
    ring

/-- Infinite renewal representation of `I t` when `I` vanishes before some past time `t₀`:
the geometric-weighted incidence series is summable (with finite support) and sums to `I t`. -/
theorem infectious_eq_tsum_of_zero_past {I C : ℤ → ℝ} {γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = C s + (1 - γ) * I s)
    (hpast : ∃ t₀ : ℤ, ∀ s < t₀, I s = 0) (t : ℤ) :
    Summable (fun j : ℕ ↦ (1 - γ) ^ j * C (t - (j + 1))) ∧
      I t = ∑' j : ℕ, (1 - γ) ^ j * C (t - (j + 1)) := by
  obtain ⟨t₀, ht₀⟩ := hpast
  let n : ℕ := Int.toNat (max (t - t₀ + 1) 0)
  have hn_lt : t - (n : ℤ) < t₀ := by omega
  have hvanish : ∀ j : ℕ, j ∉ Finset.range n → (1 - γ) ^ j * C (t - (j + 1)) = 0 := by
    intro j hj
    have hjn : n ≤ j := by simpa [Finset.mem_range] using hj
    have hs1 : t - ((j : ℤ) + 1) + 1 < t₀ := by omega
    have hs0 : t - ((j : ℤ) + 1) < t₀ := by omega
    have hC0 : C (t - ((j : ℤ) + 1)) = 0 := by
      have h := hrec (t - ((j : ℤ) + 1))
      rw [ht₀ _ hs1, ht₀ _ hs0, mul_zero, add_zero] at h
      exact h.symm
    rw [hC0, mul_zero]
  have hsumm : Summable (fun j : ℕ ↦ (1 - γ) ^ j * C (t - (j + 1))) :=
    summable_of_ne_finset_zero hvanish
  refine ⟨hsumm, ?_⟩
  rw [tsum_eq_sum hvanish]
  have hiter := infectious_backward_iter hrec t n
  rw [ht₀ _ hn_lt, mul_zero, add_zero] at hiter
  exact hiter

/-- Infinite renewal representation of `I t` when `|1 - γ| < 1` and `I` is uniformly bounded. -/
theorem infectious_hasSum_of_bounded {I C : ℤ → ℝ} {γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = C s + (1 - γ) * I s)
    (hγ : |1 - γ| < 1) (hM : ∃ M : ℝ, ∀ s : ℤ, |I s| ≤ M) (t : ℤ) :
    HasSum (fun j : ℕ ↦ (1 - γ) ^ j * C (t - (j + 1))) (I t) := by
  obtain ⟨M, hIM⟩ := hM
  have hM0 : 0 ≤ M := (abs_nonneg (I 0)).trans (hIM 0)
  let B : ℝ := (1 + |1 - γ|) * M
  have hC_bound : ∀ s : ℤ, |C s| ≤ B := fun s ↦ by
    have hCs : C s = I (s + 1) - (1 - γ) * I s := by linarith [hrec s]
    rw [hCs]
    calc |I (s + 1) - (1 - γ) * I s|
      _ ≤ |I (s + 1)| + |(1 - γ) * I s| := abs_sub _ _
      _ = |I (s + 1)| + |1 - γ| * |I s| := by rw [abs_mul]
      _ ≤ M + |1 - γ| * M := add_le_add (hIM (s + 1))
          (mul_le_mul_of_nonneg_left (hIM s) (abs_nonneg _))
      _ = B := by ring
  have hdom : Summable (fun j : ℕ ↦ B * |1 - γ| ^ j) :=
    (summable_geometric_of_lt_one (abs_nonneg _) hγ).mul_left B
  have hsumm : Summable (fun j : ℕ ↦ (1 - γ) ^ j * C (t - (j + 1))) := by
    refine Summable.of_norm_bounded hdom fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |1 - γ| ^ j * |C (t - (j + 1))|
      _ ≤ |1 - γ| ^ j * B := mul_le_mul_of_nonneg_left (hC_bound _) (pow_nonneg (abs_nonneg _) j)
      _ = B * |1 - γ| ^ j := mul_comm _ _
  rw [hsumm.hasSum_iff_tendsto_nat]
  have hrem_tendsto : Tendsto (fun n : ℕ ↦ (1 - γ) ^ n * I (t - n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ M * |1 - γ| ^ n) ?_ ?_
    · intro n
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      calc |1 - γ| ^ n * |I (t - n)|
        _ ≤ |1 - γ| ^ n * M := mul_le_mul_of_nonneg_left (hIM _) (pow_nonneg (abs_nonneg _) n)
        _ = M * |1 - γ| ^ n := mul_comm _ _
    · simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hγ).const_mul M
  have hpartial : (fun n : ℕ ↦ ∑ j ∈ Finset.range n, (1 - γ) ^ j * C (t - (j + 1))) =
      fun n : ℕ ↦ I t - (1 - γ) ^ n * I (t - n) := by
    funext n
    linarith [infectious_backward_iter hrec t n]
  rw [hpartial]
  simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tendsto

/-- Explicit discrete infectivity kernel `A_0 = 0`, `A_{j+1} = βbar * (1 - γ) ^ j` for the
density-dependent exponential SIR model. -/
def expDensityKernel (βbar γ : ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => βbar * (1 - γ) ^ j

/-- Defining equality for `Epidemiology.SIR.expDensityKernel`. -/
theorem expDensityKernel_def (βbar γ : ℝ) :
    expDensityKernel βbar γ = fun k ↦
      match k with
      | 0 => 0
      | j + 1 => βbar * (1 - γ) ^ j := rfl

/-- Value of `expDensityKernel` at index `0`. -/
@[simp, grind =]
theorem expDensityKernel_zero (βbar γ : ℝ) : expDensityKernel βbar γ 0 = 0 := rfl

/-- Value of `expDensityKernel` at successor index `j + 1`. -/
@[simp, grind =]
theorem expDensityKernel_succ (βbar γ : ℝ) (j : ℕ) :
    expDensityKernel βbar γ (j + 1) = βbar * (1 - γ) ^ j := rfl

/-- Value of `expDensityKernel` at any positive index `1 ≤ j`. -/
theorem expDensityKernel_of_pos (βbar γ : ℝ) {j : ℕ} (hj : 0 < j) :
    expDensityKernel βbar γ j = βbar * (1 - γ) ^ (j - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp

/-- Explicit discrete infectivity kernel `A_0 = 0`, `A_{j+1} = (β' / N) * (1 - γ) ^ j` for the
frequency-dependent exponential SIR model. -/
noncomputable def expFreqKernel (β' N γ : ℝ) : ℕ → ℝ :=
  expDensityKernel (β' / N) γ

/-- Defining equality for `Epidemiology.SIR.expFreqKernel`. -/
theorem expFreqKernel_def (β' N γ : ℝ) :
    expFreqKernel β' N γ = expDensityKernel (β' / N) γ := rfl

/-- Value of `expFreqKernel` at index `0`. -/
@[simp, grind =]
theorem expFreqKernel_zero (β' N γ : ℝ) : expFreqKernel β' N γ 0 = 0 := rfl

/-- Value of `expFreqKernel` at successor index `j + 1`. -/
@[simp, grind =]
theorem expFreqKernel_succ (β' N γ : ℝ) (j : ℕ) :
    expFreqKernel β' N γ (j + 1) = (β' / N) * (1 - γ) ^ j := rfl

/-- Value of `expFreqKernel` at any positive index `1 ≤ j`. -/
theorem expFreqKernel_of_pos (β' N γ : ℝ) {j : ℕ} (hj : 0 < j) :
    expFreqKernel β' N γ j = (β' / N) * (1 - γ) ^ (j - 1) := by
  rw [expFreqKernel_def, expDensityKernel_of_pos _ _ hj]

/-- Evaluation of `discreteCumulativeForce (expDensityKernel βbar γ) S t = βbar * I t` under
`I (s + 1) = discreteIncidence S s + (1 - γ) * I s` and vanishing past `I`. -/
theorem discreteCumulativeForce_expDensityKernel_eq_of_zero_past
    {S I : ℤ → ℝ} {βbar γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = discreteIncidence S s + (1 - γ) * I s)
    (hpast : ∃ t₀ : ℤ, ∀ s < t₀, I s = 0) (t : ℤ) :
    discreteCumulativeForce (expDensityKernel βbar γ) S t = βbar * I t := by
  obtain ⟨hsumm, hI⟩ := infectious_eq_tsum_of_zero_past hrec hpast t
  rw [discreteCumulativeForce_def, hI, ← hsumm.tsum_mul_left βbar]
  refine tsum_congr fun j ↦ ?_
  rw [expDensityKernel_succ, mul_assoc]

/-- Evaluation of `discreteCumulativeForce (expFreqKernel β' N γ) S t = (β' / N) * I t` under
`I (s + 1) = discreteIncidence S s + (1 - γ) * I s` and vanishing past `I`. -/
theorem discreteCumulativeForce_expFreqKernel_eq_of_zero_past
    {S I : ℤ → ℝ} {β' N γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = discreteIncidence S s + (1 - γ) * I s)
    (hpast : ∃ t₀ : ℤ, ∀ s < t₀, I s = 0) (t : ℤ) :
    discreteCumulativeForce (expFreqKernel β' N γ) S t = (β' / N) * I t := by
  rw [expFreqKernel_def]
  exact discreteCumulativeForce_expDensityKernel_eq_of_zero_past hrec hpast t

/-- Evaluation of `discreteCumulativeForce (expDensityKernel βbar γ) S t = βbar * I t` when
`|1 - γ| < 1` and `I` is uniformly bounded. -/
theorem discreteCumulativeForce_expDensityKernel_eq_of_bounded
    {S I : ℤ → ℝ} {βbar γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = discreteIncidence S s + (1 - γ) * I s)
    (hγ : |1 - γ| < 1) (hM : ∃ M : ℝ, ∀ s : ℤ, |I s| ≤ M) (t : ℤ) :
    discreteCumulativeForce (expDensityKernel βbar γ) S t = βbar * I t := by
  have hsum := (infectious_hasSum_of_bounded hrec hγ hM t).mul_left βbar
  rw [discreteCumulativeForce_def]
  have hcongr : (fun j : ℕ ↦ expDensityKernel βbar γ (j + 1) * discreteIncidence S (t - (j + 1))) =
      fun j : ℕ ↦ βbar * ((1 - γ) ^ j * discreteIncidence S (t - (j + 1))) := by
    funext j
    rw [expDensityKernel_succ, mul_assoc]
  rw [hcongr]
  exact hsum.tsum_eq

/-- Evaluation of `discreteCumulativeForce (expFreqKernel β' N γ) S t = (β' / N) * I t` when
`|1 - γ| < 1` and `I` is uniformly bounded. -/
theorem discreteCumulativeForce_expFreqKernel_eq_of_bounded
    {S I : ℤ → ℝ} {β' N γ : ℝ}
    (hrec : ∀ s : ℤ, I (s + 1) = discreteIncidence S s + (1 - γ) * I s)
    (hγ : |1 - γ| < 1) (hM : ∃ M : ℝ, ∀ s : ℤ, |I s| ≤ M) (t : ℤ) :
    discreteCumulativeForce (expFreqKernel β' N γ) S t = (β' / N) * I t := by
  rw [expFreqKernel_def]
  exact discreteCumulativeForce_expDensityKernel_eq_of_bounded hrec hγ hM t

/-- Zero-past extension of the susceptible sequence `t ↦ (x t).S` to `ℤ`: equals `(x 0).S + (x 0).I`
for `t < 0` so that initial incidence `C(-1) = (x 0).I` seeds compartment `I` at `t = 0`. -/
def zeroPastS (x : ℕ → SIRState) (t : ℤ) : ℝ :=
  if 0 ≤ t then (x t.toNat).S else (x 0).S + (x 0).I

/-- Defining equality for `Epidemiology.SIR.zeroPastS`. -/
theorem zeroPastS_def (x : ℕ → SIRState) (t : ℤ) :
    zeroPastS x t = if 0 ≤ t then (x t.toNat).S else (x 0).S + (x 0).I := rfl

/-- Evaluation of `zeroPastS` at nonnegative integer time `n : ℕ`. -/
@[simp, grind =]
theorem zeroPastS_ofNat (x : ℕ → SIRState) (n : ℕ) : zeroPastS x (n : ℤ) = (x n).S := by
  simp [zeroPastS_def]

/-- Evaluation of `zeroPastS` strictly before `t = 0`. -/
@[simp, grind =]
theorem zeroPastS_of_neg (x : ℕ → SIRState) {t : ℤ} (ht : t < 0) :
    zeroPastS x t = (x 0).S + (x 0).I := by
  simp [zeroPastS_def, not_le.mpr ht]

/-- Zero-past extension of the infectious sequence `t ↦ (x t).I` to `ℤ`, vanishing for `t < 0`. -/
def zeroPastI (x : ℕ → SIRState) (t : ℤ) : ℝ :=
  if 0 ≤ t then (x t.toNat).I else 0

/-- Defining equality for `Epidemiology.SIR.zeroPastI`. -/
theorem zeroPastI_def (x : ℕ → SIRState) (t : ℤ) :
    zeroPastI x t = if 0 ≤ t then (x t.toNat).I else 0 := rfl

/-- Evaluation of `zeroPastI` at nonnegative integer time `n : ℕ`. -/
@[simp, grind =]
theorem zeroPastI_ofNat (x : ℕ → SIRState) (n : ℕ) : zeroPastI x (n : ℤ) = (x n).I := by
  simp [zeroPastI_def]

/-- Evaluation of `zeroPastI` strictly before `t = 0`. -/
@[simp, grind =]
theorem zeroPastI_of_neg (x : ℕ → SIRState) {t : ℤ} (ht : t < 0) : zeroPastI x t = 0 := by
  simp [zeroPastI_def, not_le.mpr ht]

private lemma zeroPast_rec_of_incidence {γ : ℝ} {x : ℕ → SIRState}
    (hI : ∀ n : ℕ, (x (n + 1)).I = ((x n).S - (x (n + 1)).S) + (1 - γ) * (x n).I) (s : ℤ) :
    zeroPastI x (s + 1) = discreteIncidence (zeroPastS x) s + (1 - γ) * zeroPastI x s := by
  rw [discreteIncidence_def]
  rcases lt_trichotomy s (-1) with hs_lt | rfl | hs_gt
  · have hs0 : s < 0 := by omega
    have hs1 : s + 1 < 0 := by omega
    rw [zeroPastI_of_neg x hs1, zeroPastS_of_neg x hs0, zeroPastS_of_neg x hs1,
      zeroPastI_of_neg x hs0]
    ring
  · have h0 : (-1 : ℤ) + 1 = (0 : ℕ) := by norm_num
    rw [h0, zeroPastI_ofNat, zeroPastS_of_neg x (by omega), zeroPastS_ofNat,
      zeroPastI_of_neg x (by omega)]
    ring
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s by omega)
    have hn1 : s + 1 = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hn1, hn, zeroPastI_ofNat, zeroPastS_ofNat, zeroPastS_ofNat, zeroPastI_ofNat]
    exact hI n

/-- The zero-past extension of `expDensityDiscreteSIR βbar γ x₀` satisfies the exact renewal
recurrence `I (s + 1) = discreteIncidence S s + (1 - γ) * I s` on all of `ℤ`. -/
theorem zeroPast_expDensityDiscreteSIR_rec (βbar γ : ℝ) (x₀ : SIRState) (s : ℤ) :
    zeroPastI (expDensityDiscreteSIR βbar γ x₀) (s + 1) =
      discreteIncidence (zeroPastS (expDensityDiscreteSIR βbar γ x₀)) s +
        (1 - γ) * zeroPastI (expDensityDiscreteSIR βbar γ x₀) s := by
  refine zeroPast_rec_of_incidence (fun n ↦ ?_) s
  rw [expDensityDiscreteSIR_succ, expDensityDiscreteSIRStep_I_eq_incidence]

/-- Non-vacuity bridge for `expDensityDiscreteSIR`: the discrete cumulative force of infection
computed from `expDensityKernel βbar γ` and `zeroPastS (expDensityDiscreteSIR βbar γ x₀)` equals
`βbar * (expDensityDiscreteSIR βbar γ x₀ n).I` at every step `n : ℕ`. -/
theorem discreteCumulativeForce_expDensityDiscreteSIR_eq (βbar γ : ℝ) (x₀ : SIRState) (n : ℕ) :
    discreteCumulativeForce (expDensityKernel βbar γ)
        (zeroPastS (expDensityDiscreteSIR βbar γ x₀)) (n : ℤ) =
      βbar * (expDensityDiscreteSIR βbar γ x₀ n).I := by
  have heq := discreteCumulativeForce_expDensityKernel_eq_of_zero_past (βbar := βbar)
    (zeroPast_expDensityDiscreteSIR_rec βbar γ x₀)
    ⟨0, fun s hs ↦ zeroPastI_of_neg _ hs⟩ (n : ℤ)
  simpa only [zeroPastI_ofNat] using heq

/-- Along any `expDensityDiscreteSIR` trajectory, the susceptible step satisfies the exact
Kermack–McKendrick survival law `S_{n+1} = exp (-Λ(n)) * S_n` for `Λ` generated by
`expDensityKernel βbar γ`. -/
theorem expDensityDiscreteSIR_S_succ_eq_exp_neg_cumulativeForce (βbar γ : ℝ) (x₀ : SIRState)
    (n : ℕ) :
    (expDensityDiscreteSIR βbar γ x₀ (n + 1)).S =
      Real.exp (-discreteCumulativeForce (expDensityKernel βbar γ)
        (zeroPastS (expDensityDiscreteSIR βbar γ x₀)) (n : ℤ)) *
          (expDensityDiscreteSIR βbar γ x₀ n).S := by
  rw [discreteCumulativeForce_expDensityDiscreteSIR_eq, expDensityDiscreteSIR_succ,
    expDensityDiscreteSIRStep_S]
  ring_nf

/-- The zero-past extension of `expFreqDiscreteSIR β' γ N x₀` satisfies the exact renewal
recurrence `I (s + 1) = discreteIncidence S s + (1 - γ) * I s` on all of `ℤ`. -/
theorem zeroPast_expFreqDiscreteSIR_rec (β' γ N : ℝ) (x₀ : SIRState) (s : ℤ) :
    zeroPastI (expFreqDiscreteSIR β' γ N x₀) (s + 1) =
      discreteIncidence (zeroPastS (expFreqDiscreteSIR β' γ N x₀)) s +
        (1 - γ) * zeroPastI (expFreqDiscreteSIR β' γ N x₀) s := by
  refine zeroPast_rec_of_incidence (fun n ↦ ?_) s
  rw [expFreqDiscreteSIR_succ, expFreqDiscreteSIRStep_I_eq_incidence]

/-- Non-vacuity bridge for `expFreqDiscreteSIR`: the discrete cumulative force of infection
computed from `expFreqKernel β' N γ` and `zeroPastS (expFreqDiscreteSIR β' γ N x₀)` equals
`(β' / N) * (expFreqDiscreteSIR β' γ N x₀ n).I` at every step `n : ℕ`. -/
theorem discreteCumulativeForce_expFreqDiscreteSIR_eq (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    discreteCumulativeForce (expFreqKernel β' N γ)
        (zeroPastS (expFreqDiscreteSIR β' γ N x₀)) (n : ℤ) =
      (β' / N) * (expFreqDiscreteSIR β' γ N x₀ n).I := by
  have heq := discreteCumulativeForce_expFreqKernel_eq_of_zero_past (β' := β') (N := N)
    (zeroPast_expFreqDiscreteSIR_rec β' γ N x₀)
    ⟨0, fun s hs ↦ zeroPastI_of_neg _ hs⟩ (n : ℤ)
  simpa only [zeroPastI_ofNat] using heq

/-- Along any `expFreqDiscreteSIR` trajectory, the susceptible step satisfies the exact
Kermack–McKendrick survival law `S_{n+1} = exp (-Λ(n)) * S_n` for `Λ` generated by
`expFreqKernel β' N γ`. -/
theorem expFreqDiscreteSIR_S_succ_eq_exp_neg_cumulativeForce (β' γ N : ℝ) (x₀ : SIRState) (n : ℕ) :
    (expFreqDiscreteSIR β' γ N x₀ (n + 1)).S =
      Real.exp (-discreteCumulativeForce (expFreqKernel β' N γ)
        (zeroPastS (expFreqDiscreteSIR β' γ N x₀)) (n : ℤ)) *
          (expFreqDiscreteSIR β' γ N x₀ n).S := by
  rw [discreteCumulativeForce_expFreqDiscreteSIR_eq, expFreqDiscreteSIR_succ,
    expFreqDiscreteSIRStep_S]
  congr 2
  ring

/-- For removal probability `0 < γ ≤ 1`, the geometric survival probability of remaining infectious
for at least `j - 1` transitions equals `(1 - γ) ^ (j - 1)`. -/
theorem geometricSurvivalProb_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (j : ℕ) :
    (geometricMeasure ⟨γ, hγ0.le, hγ1⟩).real {k : ℕ | j - 1 ≤ k} = (1 - γ) ^ (j - 1) := by
  let p : unitInterval := ⟨γ, hγ0.le, hγ1⟩
  have hp : p ≠ 0 := by
    intro h
    have : γ = 0 := congrArg Subtype.val h
    exact hγ0.ne' this
  simpa [p] using TauCeti.Probability.geometricMeasure_real_Ici hp (j - 1)

/-- For removal probability `0 < γ ≤ 1`, the expected total infectious duration `(k : ℝ) + 1` (in
discrete steps, where `k` counts non-removal steps before recovery) equals `1 / γ`. -/
theorem geometricInfectiousMean_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∫ k : ℕ, ((k : ℝ) + 1) ∂(geometricMeasure ⟨γ, hγ0.le, hγ1⟩) = 1 / γ := by
  let p : unitInterval := ⟨γ, hγ0.le, hγ1⟩
  have hint_cast : Integrable (Nat.cast : ℕ → ℝ) (geometricMeasure p) :=
    TauCeti.Probability.integrable_cast_geometricMeasure
  have hint_one : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (geometricMeasure p) := integrable_const 1
  have hmap : ∫ k : ℕ, (k : ℝ) ∂(geometricMeasure p) =
      ∫ x : ℝ, x ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
    symm
    exact integral_map (Measurable.of_discrete.aemeasurable) aestronglyMeasurable_id
  rw [integral_add hint_cast hint_one, hmap,
    TauCeti.Probability.integral_id_map_cast_geometricMeasure, integral_const,
    smul_eq_mul, mul_one, probReal_univ]
  change (1 - γ) / γ + 1 = 1 / γ
  field_simp [hγ0.ne']
  ring

/-- Independent-step Bernoulli survival probability: on `Fin m → ℕ` with product measure
`Measure.pi (fun _ ↦ bernoulliMeasure (1 : ℕ) 0 p)`, the probability of surviving all `m`
independent removal trials without event `{ω | ∀ i, ω i = 0}` equals `(1 - (p : ℝ)) ^ m`. -/
theorem bernoulliSurvival_eq (p : unitInterval) (m : ℕ) :
    (Measure.pi (fun _ : Fin m ↦ bernoulliMeasure (1 : ℕ) 0 p)).real
      {ω : Fin m → ℕ | ∀ i, ω i = 0} = (1 - (p : ℝ)) ^ m :=
  measureReal_pi_bernoulli_all_zero p m

/-- Identification of the geometric infectious survival tail probability at `j - 1` steps with the
independent-step Bernoulli survival product over `Fin (j - 1)`. -/
theorem geometricSurvivalProb_eq_bernoulliSurvival {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (j : ℕ) :
    (geometricMeasure ⟨γ, hγ0.le, hγ1⟩).real {k : ℕ | j - 1 ≤ k} =
      (Measure.pi (fun _ : Fin (j - 1) ↦
        bernoulliMeasure (1 : ℕ) 0 ⟨γ, hγ0.le, hγ1⟩)).real
        {ω : Fin (j - 1) → ℕ | ∀ i, ω i = 0} := by
  rw [geometricSurvivalProb_eq hγ0 hγ1 j, bernoulliSurvival_eq]

end InfectivityKernel

/-! ## 4. Measles and Large-`β'` Nonnegativity Witnesses -/

section Witnesses

/-- Measles simulation witness (Section 9): with `β' = 1.5`, `γ = 0.12`, `N = 5000`, and initial
state `⟨4999, 1, 0⟩`, the trajectory `expFreqDiscreteSIR 1.5 0.12 5000 ⟨4999, 1, 0⟩ n` stays in
`SIRState.InSimplex 5000` for every `n : ℕ`. -/
theorem measles_expFreqDiscreteSIR_inSimplex (n : ℕ) :
    (expFreqDiscreteSIR 1.5 0.12 5000 ⟨4999, 1, 0⟩ n).InSimplex 5000 := by
  have hx₀ : (⟨4999, 1, 0⟩ : SIRState).InSimplex 5000 := by
    rw [SIRState.inSimplex_iff, SIRState.isNonneg_iff, SIRState.totalPop_mk]
    norm_num
  exact inSimplex_expFreqDiscreteSIR hx₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

/-- Large-transmissibility positivity witness: even for `β' = 20`, `γ = 0.12`, `N = 500`, and
`⟨100, 400, 0⟩`, `expFreqDiscreteSIR 20 0.12 500 ⟨100, 400, 0⟩ n` remains in
`SIRState.InSimplex 500` for every `n : ℕ`. -/
theorem largeBeta_expFreqDiscreteSIR_inSimplex (n : ℕ) :
    (expFreqDiscreteSIR 20 0.12 500 ⟨100, 400, 0⟩ n).InSimplex 500 := by
  have hx₀ : (⟨100, 400, 0⟩ : SIRState).InSimplex 500 := by
    rw [SIRState.inSimplex_iff, SIRState.isNonneg_iff, SIRState.totalPop_mk]
    norm_num
  exact inSimplex_expFreqDiscreteSIR hx₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) n

/-- Contrast with the basic Euler discrete SIR model: for `β' = 20`, `γ = 0.12`, `N = 500`, and
`x₀ = ⟨100, 400, 0⟩`, the linear Euler step yields a strictly negative susceptible count
`S₁ = -1500 < 0` at step `1`. -/
theorem largeBeta_linearDiscreteSIRStep_S_neg :
    (linearDiscreteSIRStep (20 * (⟨100, 400, 0⟩ : SIRState).I / 500) 0.12
      ⟨100, 400, 0⟩).S < 0 := by
  rw [linearDiscreteSIRStep_S]
  norm_num

/-- Consequently, the basic Euler discrete SIR step leaves `SIRState.InSimplex 500` at step `1`
for `β' = 20`, `γ = 0.12`, `N = 500`, and `x₀ = ⟨100, 400, 0⟩`. -/
theorem largeBeta_linearDiscreteSIRStep_not_inSimplex :
    ¬ (linearDiscreteSIRStep (20 * (⟨100, 400, 0⟩ : SIRState).I / 500) 0.12
      ⟨100, 400, 0⟩).InSimplex 500 := by
  intro h
  linarith [h.S_nonneg, largeBeta_linearDiscreteSIRStep_S_neg]

end Witnesses

end Papers.arxiv_2609_21904

