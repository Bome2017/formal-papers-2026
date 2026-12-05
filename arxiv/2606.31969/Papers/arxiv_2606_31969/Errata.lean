module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Joye, Marco Merkli, "The contact
   temperature of arbitrary quantum states", arXiv:2606.31969 (v1),
   https://arxiv.org/abs/2606.31969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31969.ContactExamples
public import Papers.arxiv_2606_31969.EffectiveTemperature
public import Papers.arxiv_2606_31969.TruncatedTransition

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formalization Notes Counterexamples and Sharp Repairs (`arXiv:2606.31969v1`)

This module formalizes concrete counterexamples on genuine canonical carriers satisfying all
standing hypotheses of Joye and Merkli, *The contact temperature of arbitrary quantum states*
(`arXiv:2606.31969v1`), together with the sharp repaired statements for the four confirmed
discrepancies in `ThermoPaper-ArXiv-Version1.tex`:

1. **Theorem 2(i) (`\label{thm2}`, line 371) and proof (line 403)**: asserts existence of a unique
   positive root $\beta(\mathbf{p}) > 0$ of $Q_{\mathrm{A}}(\mathbf{p}, \beta) = 0$ for all
   $\mathbf{p} \in (0, 1)^d$ and real analyticity of $\beta_{\mathrm{c}}$ across all of
   $\mathcal{S}$ inside the positive-temperature case. On $d = 2$, $\varepsilon = (0, 1)$,
   $\rho = \mathrm{diag}(1/4, 3/4)$ ($\mathbf{p} \in \mathcal{S}$), $Q_{\mathrm{A}}^+(0) = -1/4 <
   0$ and $Q_{\mathrm{A}}^+(\beta) < -1/4$ for all $\beta > 0$ (no positive root, while
   $\beta_{\mathrm{c}}(\rho) = -\ln 3 < 0$). The sharp positive-temperature domain is
   `positiveFlowSimplex ε`.
2. **Corollary 1 (`\label{pass/act:corollary}`, line 381)**: asserts $\beta_{\mathrm{c}} > 0$ for
   every passive state other than the ground state $|\psi_1\rangle\langle\psi_1|$. On $d = 2$,
   $\varepsilon = (0, 1)$, the maximally mixed passive state $\rho = \frac{1}{2} I_2 \neq
   |\psi_1\rangle\langle\psi_1|$ has $\beta_{\mathrm{c}}(\rho) = 0$. The sharp conclusion is
   $\beta_{\mathrm{c}} \ge 0$, with $\beta_{\mathrm{c}} > 0 \iff \rho \neq \frac{1}{d} I_d$.
3. **Example (1) (`\label{gibbstemp}`, line 497)**: displays the duplicated denominator
   $e^{-\beta\varepsilon_1} + e^{-\beta\varepsilon_1}$ instead of
   $e^{-\beta\varepsilon_1} + e^{-\beta\varepsilon_2}$, which disagrees with the qubit Gibbs
   populations for all $\beta \neq 0$ under $\varepsilon_1 < \varepsilon_2$.
4. **Appendix A.2 (`\label{beta0}`, line 1213)**: omits $+ 1$ from the plateau count
   $\sum_{\ell_d \le \ell \le K} 1 = K + 1 - (\varepsilon_d - \varepsilon_1) N$, yielding column
   sums $1 - (K + 1)^{-1} \neq 1$. Restoring $+ 1$ (`truncatedTransitionMatrix_zero`) yields
   column-stochastic matrices summing to $1$.

## Main declarations

- **Erratum 1 (Theorem 2(i) domain)**: `qubitErratumEnergies`, `qubitErratumPopulations`,
  `qubitErratumState`, `isDensityMatrix_qubitErratumState`, `qubitErratumState_ne_ground`,
  `qubitErratumState_ne_top`, `population_qubitErratumState_mem_openSimplex`,
  `upperHeatFlow_qubitErratumState_zero`, `upperHeatFlow_qubitErratumState_neg_on_pos`,
  `not_exists_pos_upperHeatFlow_qubitErratumState`, `stateContactTemperature_qubitErratumState`,
  `theorem2i_sharp_positiveFlowSimplex_repair`.
- **Erratum 2 (Corollary 1 maximally mixed state)**: `maximallyMixedQubit`,
  `isDensityMatrix_maximallyMixedQubit`, `isPassiveState_maximallyMixedQubit`,
  `maximallyMixedQubit_ne_ground`, `stateContactTemperature_maximallyMixedQubit`,
  `corollary1_sharp_repair`.
- **Erratum 3 (Example (1) `\label{gibbstemp}` denominator)**: `displayedGibbsPopulation`,
  `displayedGibbsPopulation_ne_population_systemGibbs`, `displayedGibbsPopulation_fin_two_witness`,
  `repaired_gibbstemp_iff`.
- **Erratum 4 (Appendix A.2 `\label{beta0}` plateau count)**: `displayedBetaZeroMatrix`,
  `truncatedTransitionMatrix_zero_sub_displayedBetaZeroMatrix`,
  `sum_col_truncatedTransitionMatrix_zero_eq_one`, `sum_col_displayedBetaZeroMatrix_ne_one`,
  `beta0_erratum_concrete_witness`.

## Source correspondence

Addresses `arXiv:2606.31969v1` (`ThermoPaper-ArXiv-Version1.tex`),
Theorem 2(i) (lines 371 & 403), Corollary 1 (`\label{pass/act:corollary}`, line 381), Example (1)
(`\label{gibbstemp}`, line 497), and Appendix A.2 (`\label{beta0}`, line 1213).

## Formalization Notes

All four items documented and verified in this module are confirmed discrepancies in
`arXiv:2606.31969v1`. Note that Theorem 3(1) (line 444) explicitly assumes $\bar Q_{\mathrm{A}}(0)
\neq 0$ and is valid as stated (its sharpness across $\bar Q_{\mathrm{A}}(0) = 0$ is formalized in
`Papers.arxiv-2606.31969.EffectiveTemperature`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2606_31969

/-! ### 1. Erratum 1: Theorem 2(i) Positive Contact-Temperature Domain (L371, L403) -/

section TheoremTwoDomainErratum

/-- Two-level system energies `(0, 1)` for concrete qubit errata witnesses. -/
def qubitErratumEnergies : Fin 2 → ℝ := ![0, 1]

theorem qubitErratumEnergies_def : qubitErratumEnergies = ![0, 1] := by rfl

/-- Strict monotonicity `(ND)` of `qubitErratumEnergies`. -/
theorem strictMono_qubitErratumEnergies : StrictMono qubitErratumEnergies :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; norm_num [qubitErratumEnergies_def]

/-- Interior population vector `(1/4, 3/4) ∈ openSimplex 2` giving `Q_{\mathrm{A}}^+(0) < 0`. -/
def qubitErratumPopulations : Fin 2 → ℝ := ![1 / 4, 3 / 4]

theorem qubitErratumPopulations_def : qubitErratumPopulations = ![1 / 4, 3 / 4] := by rfl

/-- Diagonal qubit density matrix `diag(1/4, 3/4)` serving as counterexample to Theorem 2(i)
(L371/L403). -/
def qubitErratumState : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun j ↦ (qubitErratumPopulations j : ℂ)

theorem qubitErratumState_def :
    qubitErratumState = Matrix.diagonal fun j ↦ (qubitErratumPopulations j : ℂ) := by rfl

@[simp]
theorem population_qubitErratumState : population qubitErratumState = qubitErratumPopulations := by
  ext j; simp [population_apply, qubitErratumState_def]

/-- `qubitErratumState` is a genuine density matrix on `ℂ²`. -/
theorem isDensityMatrix_qubitErratumState : qubitErratumState.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · rw [qubitErratumState_def]
    apply Matrix.PosSemidef.diagonal
    intro j
    rw [Pi.zero_apply, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by fin_cases j <;> norm_num [qubitErratumPopulations_def], rfl⟩
  · simp [qubitErratumState_def, Matrix.trace, Fin.sum_univ_two, qubitErratumPopulations_def]
    norm_num

/-- `qubitErratumState` is not the ground state `eigenstateDensity 0`. -/
theorem qubitErratumState_ne_ground : qubitErratumState ≠ eigenstateDensity (0 : Fin 2) := by
  intro h
  have hpop := congrArg (fun M ↦ population M 0) h
  rw [population_qubitErratumState, population_eigenstateDensity] at hpop
  simp [qubitErratumPopulations_def] at hpop

/-- `qubitErratumState` is not the top excited state `eigenstateDensity (lastIdx 2)`. -/
theorem qubitErratumState_ne_top : qubitErratumState ≠ eigenstateDensity (lastIdx 2) := by
  intro h
  have hpop := congrArg (fun M ↦ population M (lastIdx 2)) h
  rw [population_qubitErratumState, population_eigenstateDensity] at hpop
  simp [qubitErratumPopulations_def, lastIdx_def] at hpop
  norm_num at hpop

/-- `population qubitErratumState` lies in the open simplex `openSimplex 2 ⊂ (0, 1)²`. -/
theorem population_qubitErratumState_mem_openSimplex :
    population qubitErratumState ∈ openSimplex 2 := by
  rw [population_qubitErratumState, mem_openSimplex_iff]
  refine ⟨fun j ↦ by fin_cases j <;> norm_num [qubitErratumPopulations_def], ?_⟩
  simp [Fin.sum_univ_two, qubitErratumPopulations_def]; norm_num

/-- At `β = 0`, `upperHeatFlow` on `qubitErratumState` equals `-1 / 4 < 0`. -/
theorem upperHeatFlow_qubitErratumState_zero :
    upperHeatFlow qubitErratumEnergies (population qubitErratumState) 0 = -1 / 4 := by
  rw [population_qubitErratumState, upperHeatFlow_fin_two]
  simp [qubitErratumEnergies_def, qubitErratumPopulations_def]; norm_num

/-- For every `β > 0`, `upperHeatFlow` on `qubitErratumState` is strictly less than `-1 / 4`. -/
theorem upperHeatFlow_qubitErratumState_neg_on_pos {β : ℝ} (hβ : 0 < β) :
    upperHeatFlow qubitErratumEnergies (population qubitErratumState) β < -1 / 4 := by
  have hlt := (strictAnti_upperHeatFlow strictMono_qubitErratumEnergies
    (fun j ↦ (mem_openSimplex_iff.mp population_qubitErratumState_mem_openSimplex).1 j |>.le)
    ⟨0, by decide, by rw [population_qubitErratumState]; simp [qubitErratumPopulations_def]⟩) hβ
  linarith [upperHeatFlow_qubitErratumState_zero]

/-- **Counterexample to Theorem 2(i) (L371, L403)**: even though `population qubitErratumState ∈
openSimplex 2 ⊂ (0, 1)²`, there is no `β > 0` solving `Q_{\mathrm{A}}^+(β) = 0`, and its contact
temperature is strictly negative (`-ln 3 < 0`). -/
theorem not_exists_pos_upperHeatFlow_qubitErratumState :
    ¬ ∃ β : ℝ, 0 < β ∧ upperHeatFlow qubitErratumEnergies (population qubitErratumState) β = 0 := by
  rintro ⟨β, hβ, h0⟩
  linarith [upperHeatFlow_qubitErratumState_neg_on_pos hβ]

/-- Exact negative contact temperature `β_c(qubitErratumState) = -Real.log 3 < 0`. -/
theorem stateContactTemperature_qubitErratumState :
    stateContactTemperature qubitErratumEnergies qubitErratumState = -Real.log 3 ∧
      stateContactTemperature qubitErratumEnergies qubitErratumState < 0 := by
  have hp0 : 0 < population qubitErratumState 0 := by
    rw [population_qubitErratumState]; norm_num [qubitErratumPopulations_def]
  have hp1 : 0 < population qubitErratumState 1 := by
    rw [population_qubitErratumState]; norm_num [qubitErratumPopulations_def]
  have hval : stateContactTemperature qubitErratumEnergies qubitErratumState = -Real.log 3 := by
    rw [stateContactTemperature_def, contactTemperature_fin_two strictMono_qubitErratumEnergies
      hp0 hp1, population_qubitErratumState]
    simp only [qubitErratumEnergies_def, qubitErratumPopulations_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero, div_one]
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one, zero_sub]
    ring
  refine ⟨hval, ?_⟩
  rw [hval, neg_lt_zero]
  exact Real.log_pos (by norm_num)

/-- **Sharp repair for Theorem 2(i)**: on the open positive-flow subset `positiveFlowSimplex ε`,
`upperHeatFlow ε p` has a unique positive root equal to `contactTemperature ε p > 0`, and
`contactTemperature ε ∘ simplexChart` is real analytic on the corresponding coordinate region. -/
theorem theorem2i_sharp_positiveFlowSimplex_repair {d : ℕ} (hd : 2 ≤ d) {ε : Fin d → ℝ}
    (hε : StrictMono ε) :
    (∀ p ∈ positiveFlowSimplex ε,
      (∃! β : ℝ, 0 < β ∧ upperHeatFlow ε p β = 0) ∧
        contactTemperature ε p = upperRoot ε p ∧ 0 < contactTemperature ε p) ∧
    AnalyticOnNhd ℝ (contactTemperature ε ∘ simplexChart)
      {q ∈ openSimplexCoords d | 0 < upperHeatFlow ε (simplexChart q) 0} := by
  refine ⟨fun p hp ↦ ?_, analyticOnNhd_contactTemperature_comp_simplexChart_posFlow hd hε⟩
  rw [mem_positiveFlowSimplex_iff, mem_openSimplex_iff] at hp
  exact existsUnique_pos_upperHeatFlow_eq_zero hε (fun j ↦ (hp.1.1 j).le)
    ⟨⟨0, by omega⟩, by dsimp; omega, hp.1.1 _⟩ ⟨⟨1, by omega⟩, Nat.zero_lt_one, hp.1.1 _⟩ hp.2

end TheoremTwoDomainErratum

/-! ### 2. Erratum 2: Corollary 1 Maximally Mixed Passive State (`\label{pass/act:corollary}`, L381)
-/

section CorollaryOneErratum

/-- Maximally mixed qubit state `\frac{1}{2} I_2`. -/
def maximallyMixedQubit : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem maximallyMixedQubit_def :
    maximallyMixedQubit = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- `maximallyMixedQubit` is a density matrix on `ℂ²`. -/
theorem isDensityMatrix_maximallyMixedQubit : maximallyMixedQubit.IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hdiag : maximallyMixedQubit = Matrix.diagonal (fun _ : Fin 2 ↦ ((2 : ℝ)⁻¹ : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [maximallyMixedQubit_def, hij]
    rw [hdiag]
    apply Matrix.PosSemidef.diagonal
    intro _
    simp only [Pi.zero_apply, Complex.nonneg_iff, Complex.inv_re, Complex.inv_im,
      Complex.normSq_apply]
    constructor <;> norm_num
  · simp [maximallyMixedQubit_def, Matrix.trace_smul, Matrix.trace_one]

/-- `maximallyMixedQubit` is passive with respect to `qubitErratumEnergies`. -/
theorem isPassiveState_maximallyMixedQubit :
    IsPassiveState qubitErratumEnergies maximallyMixedQubit := by
  refine (isPassiveState_iff strictMono_qubitErratumEnergies
    isDensityMatrix_maximallyMixedQubit).mpr ⟨fun {i j} hij ↦ ?_, fun i j _ ↦ ?_⟩
  · simp [maximallyMixedQubit_def, Matrix.one_apply_ne hij]
  · simp [maximallyMixedQubit_def, population_apply]

/-- `maximallyMixedQubit` is distinct from the ground state `eigenstateDensity 0`. -/
theorem maximallyMixedQubit_ne_ground : maximallyMixedQubit ≠ eigenstateDensity (0 : Fin 2) := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h
  simp [maximallyMixedQubit_def, eigenstateDensity_apply] at h11

/-- **Counterexample to Corollary 1 (`\label{pass/act:corollary}`, L381)**: `maximallyMixedQubit`
is passive and distinct from the ground state, yet `β_c = 0` (contradicting `β_c > 0`). -/
theorem stateContactTemperature_maximallyMixedQubit :
    stateContactTemperature qubitErratumEnergies maximallyMixedQubit = 0 ∧
      ¬ 0 < stateContactTemperature qubitErratumEnergies maximallyMixedQubit := by
  have hp : population maximallyMixedQubit = fun _ ↦ (1 / 2 : ℝ) := by
    ext j; fin_cases j <;> simp [maximallyMixedQubit_def, population_apply]
  have hval : stateContactTemperature qubitErratumEnergies maximallyMixedQubit = 0 := by
    rw [stateContactTemperature_def, contactTemperature_fin_two strictMono_qubitErratumEnergies
      (by rw [hp]; norm_num) (by rw [hp]; norm_num), hp]
    simp
  exact ⟨hval, by linarith⟩

/-- **Sharp repair for Corollary 1**: every passive state other than
the ground state satisfies `β_c ≥ 0`, with strict inequality iff `ρ ≠ d⁻¹ • 1`. -/
theorem corollary1_sharp_repair {d : ℕ} [NeZero d] (hd : 2 ≤ d) {ε : Fin d → ℝ}
    (hε : StrictMono ε) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsDensityMatrix)
    (hpass : IsPassiveState ε ρ) (hng : ρ ≠ eigenstateDensity 0) :
    0 ≤ stateContactTemperature ε ρ ∧
      (0 < stateContactTemperature ε ρ ↔ ρ ≠ ((d : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) :=
  corollary_passive_stateContactTemperature hd hε hρ hpass hng

end CorollaryOneErratum

/-! ### 3. Erratum 3: Example (1) `\label{gibbstemp}` Duplicated Denominator (L497) -/

section GibbsTempDisplayErratum

/-- Displayed expression on the right-hand side of `\label{gibbstemp}` (L497), where both
denominator terms evaluate at the lowest energy `ε 0` (`\varepsilon_1` in 1-based indexing). -/
def displayedGibbsPopulation (ε : Fin 2 → ℝ) (β : ℝ) (j : Fin 2) : ℝ :=
  Real.exp (-β * ε j) / (Real.exp (-β * ε 0) + Real.exp (-β * ε 0))

theorem displayedGibbsPopulation_def (ε : Fin 2 → ℝ) (β : ℝ) (j : Fin 2) :
    displayedGibbsPopulation ε β j =
      Real.exp (-β * ε j) / (Real.exp (-β * ε 0) + Real.exp (-β * ε 0)) := by rfl

/-- **Counterexample to `\label{gibbstemp}` (L497)**: for any strictly increasing `ε` and `β ≠ 0`,
the displayed formula disagrees with `population (systemGibbs ε β) 0` (and fails to sum to `1`).
-/
theorem displayedGibbsPopulation_ne_population_systemGibbs {ε : Fin 2 → ℝ} (hε : StrictMono ε)
    {β : ℝ} (hβ : β ≠ 0) :
    displayedGibbsPopulation ε β 0 ≠ population (systemGibbs ε β) 0 ∧
      ∑ j : Fin 2, displayedGibbsPopulation ε β j ≠ 1 := by
  have hexp_ne : Real.exp (-β * ε 1) ≠ Real.exp (-β * ε 0) := by
    intro h
    have hmul : -β * ε 1 = -β * ε 0 := Real.exp_injective h
    have hε01 : ε 1 = ε 0 := mul_left_cancel₀ (neg_ne_zero.mpr hβ) hmul
    exact (hε (by decide : (0 : Fin 2) < 1)).ne hε01.symm
  have hpos0 : 0 < Real.exp (-β * ε 0) := Real.exp_pos _
  have hpos1 : 0 < Real.exp (-β * ε 1) := Real.exp_pos _
  constructor
  · rw [displayedGibbsPopulation_def, population_systemGibbs, Fin.sum_univ_two]
    intro heq
    have hd1 : Real.exp (-β * ε 0) + Real.exp (-β * ε 0) ≠ 0 := by positivity
    have hd2 : Real.exp (-β * ε 0) + Real.exp (-β * ε 1) ≠ 0 := by positivity
    have hcross := (div_eq_div_iff hd1 hd2).mp heq
    have hmul : Real.exp (-β * ε 0) * (Real.exp (-β * ε 0) + Real.exp (-β * ε 1)) =
        Real.exp (-β * ε 0) * (Real.exp (-β * ε 0) + Real.exp (-β * ε 0)) := hcross
    have hden := mul_left_cancel₀ hpos0.ne' hmul
    exact hexp_ne (by linarith)
  · simp only [Fin.sum_univ_two, displayedGibbsPopulation_def, ← add_div]
    intro hsum1
    have hd : Real.exp (-β * ε 0) + Real.exp (-β * ε 0) ≠ 0 := by positivity
    have hnum : Real.exp (-β * ε 0) + Real.exp (-β * ε 1) =
        Real.exp (-β * ε 0) + Real.exp (-β * ε 0) := (div_eq_one_iff_eq hd).mp hsum1
    exact hexp_ne (by linarith)

/-- Concrete numerical witness on `ε = ![0, 1]`, `β = 1` showing `1 / 2 ≠ (1 + exp (-1))⁻¹`. -/
theorem displayedGibbsPopulation_fin_two_witness :
    displayedGibbsPopulation qubitErratumEnergies 1 0 = 1 / 2 ∧
      population (systemGibbs qubitErratumEnergies 1) 0 = (1 + Real.exp (-1))⁻¹ ∧
      displayedGibbsPopulation qubitErratumEnergies 1 0 ≠
        population (systemGibbs qubitErratumEnergies 1) 0 := by
  have hdisp : displayedGibbsPopulation qubitErratumEnergies 1 0 = 1 / 2 := by
    simp [displayedGibbsPopulation_def, qubitErratumEnergies_def]; norm_num
  have hgibbs : population (systemGibbs qubitErratumEnergies 1) 0 = (1 + Real.exp (-1))⁻¹ := by
    rw [population_systemGibbs, Fin.sum_univ_two]
    simp [qubitErratumEnergies_def]
  exact ⟨hdisp, hgibbs, (displayedGibbsPopulation_ne_population_systemGibbs
    strictMono_qubitErratumEnergies one_ne_zero).1⟩

/-- **Sharp repair for `\label{gibbstemp}`**: `extendedHeatFlow ε (population ρ) β = 0` iff the
diagonal populations equal `Real.exp (-β * ε j) / (Real.exp (-β * ε 0) + Real.exp (-β * ε 1))`.
-/
theorem repaired_gibbstemp_iff {ε : Fin 2 → ℝ} (hε : StrictMono ε)
    {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.IsDensityMatrix) (β : ℝ) :
    extendedHeatFlow ε (population ρ) β = 0 ↔
      ∀ j : Fin 2, population ρ j =
        Real.exp (-β * ε j) / (Real.exp (-β * ε 0) + Real.exp (-β * ε 1)) := by
  rw [extendedHeatFlow_eq_zero_iff_population_systemGibbs_fin_two hε hρ β]
  refine forall_congr' fun j ↦ ?_
  rw [population_systemGibbs, Fin.sum_univ_two]

end GibbsTempDisplayErratum

/-! ### 4. Erratum 4: Appendix A.2 `\label{beta0}` Plateau Count (L1213) -/

section BetaZeroMatrixErratum

/-- Matrix formula displayed in Appendix A.2 (`\label{beta0}`, line 1213), where the plateau
contribution omits the `+ 1` term and writes `(K - (ε (lastIdx d) - ε 0) * N) / d`. -/
def displayedBetaZeroMatrix {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (N K : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j j' ↦
    ((K + 1 : ℝ)⁻¹) *
      ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
        ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) +
      ((K : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) +
      ∑ s : Fin d, if h : s.1 < (min j j').1 then
        ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
          (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0)

theorem displayedBetaZeroMatrix_def {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (N K : ℕ) :
    displayedBetaZeroMatrix ε N K =
      Matrix.of fun j j' ↦
        ((K + 1 : ℝ)⁻¹) *
          ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
            ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) +
          ((K : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) +
          ∑ s : Fin d, if h : s.1 < (min j j').1 then
            ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
              (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0) := by rfl

@[simp]
theorem displayedBetaZeroMatrix_apply {d : ℕ} [NeZero d] (ε : Fin d → ℝ) (N K : ℕ)
    (j j' : Fin d) :
    displayedBetaZeroMatrix ε N K j j' =
      ((K + 1 : ℝ)⁻¹) *
        ((∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) +
        ((K : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) +
        ∑ s : Fin d, if h : s.1 < (min j j').1 then
          ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
            (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0) := by rfl

/-- Exact entrywise discrepancy `((K + 1) * d)⁻¹` between the repaired `truncatedTransitionMatrix`
at `β = 0` and the displayed `\label{beta0}` matrix. -/
theorem truncatedTransitionMatrix_zero_sub_displayedBetaZeroMatrix {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {K : ℕ} (hK : l (lastIdx d) < K) (j j' : Fin d) :
    truncatedTransitionMatrix ε l N K 0 j j' - displayedBetaZeroMatrix ε N K j j' =
      ((K + 1 : ℝ) * (d : ℝ))⁻¹ := by
  rw [truncatedTransitionMatrix_zero hl hl0 hN hcomm hK j j', displayedBetaZeroMatrix_apply,
    ← mul_sub]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hdiff : ∀ a b c b' : ℝ, (a + b + c) - (a + b' + c) = b - b' := fun a b c b' ↦ by ring
  rw [hdiff, show ((K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) -
      ((K : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ) = (d : ℝ)⁻¹ by
    rw [← sub_div,
      show ((K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) -
        ((K : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) = 1 by ring,
      one_div],
    ← mul_inv, mul_comm]

private lemma card_fin_le_cast (d : ℕ) (s : Fin d) :
    (∑ j : Fin d, if j.1 ≤ s.1 then (1 : ℝ) else 0) = (s.1 + 1 : ℝ) := by
  rw [← Finset.sum_filter]
  have hbij : (∑ _j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 ≤ s.1), (1 : ℝ)) =
      ∑ _n ∈ Finset.range (s.1 + 1), (1 : ℝ) :=
    Finset.sum_bij' (fun j _ ↦ j.1)
      (fun n hn ↦ ⟨n, Nat.lt_of_lt_of_le (Finset.mem_range.mp hn) (Nat.succ_le_of_lt s.isLt)⟩)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun n hn ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; push_cast; rfl

private lemma card_fin_gt_cast (d : ℕ) (s : Fin d) :
    (∑ j : Fin d, if s.1 < j.1 then (1 : ℝ) else 0) = (d - 1 - s.1 : ℝ) := by
  have hsplit : (∑ j : Fin d, ((if j.1 ≤ s.1 then (1 : ℝ) else 0) +
      if s.1 < j.1 then 1 else 0)) = d := by
    have h1 : ∀ j : Fin d, ((if j.1 ≤ s.1 then (1 : ℝ) else 0) +
        if s.1 < j.1 then 1 else 0) = 1 := fun j ↦ by
      by_cases hj : j.1 ≤ s.1
      · simp [hj, show ¬ s.1 < j.1 by omega]
      · simp [hj, show s.1 < j.1 by omega]
    rw [Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [Finset.sum_add_distrib, card_fin_le_cast] at hsplit
  linarith

private lemma sum_adjacent_energy_gaps {d : ℕ} [NeZero d] (ε : Fin d → ℝ) :
    (∑ s : Fin d, if h : s.1 + 1 < d then ε ⟨s.1 + 1, h⟩ - ε s else 0) =
      ε (lastIdx d) - ε 0 := by
  let g : ℕ → ℝ := fun n ↦ if h : n < d then ε ⟨n, h⟩ else 0
  have hd_pos : 0 < d := NeZero.pos d
  have h1 : (∑ s : Fin d, if h : s.1 + 1 < d then ε ⟨s.1 + 1, h⟩ - ε s else 0) =
      ∑ s ∈ Finset.range (d - 1), (g (s + 1) - g s) := by
    have hite : ∀ s : Fin d, (if h : s.1 + 1 < d then ε ⟨s.1 + 1, h⟩ - ε s else 0) =
        if s.1 < d - 1 then g (s.1 + 1) - g s.1 else 0 := fun s ↦ by
      by_cases hs : s.1 + 1 < d
      · rw [dite_eq_left hs, ite_eq_left (by omega)]
        simp [g, s.isLt, hs]
      · rw [dite_eq_right hs, ite_eq_right (by omega)]
    simp_rw [hite, ← Finset.sum_filter]
    exact Finset.sum_bij' (fun s _ ↦ s.1)
      (fun n hn ↦ ⟨n, by have := Finset.mem_range.mp hn; omega⟩)
      (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
      (fun n hn ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩)
      (fun _ _ ↦ Fin.ext rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have htel : ∀ k : ℕ, ∑ s ∈ Finset.range k, (g (s + 1) - g s) = g k - g 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h1, htel (d - 1)]
  simp only [g, dite_eq_left (Nat.sub_lt hd_pos Nat.one_pos), dite_eq_left hd_pos, lastIdx_def]
  rfl

/-- **Sharp repair for `\label{beta0}`**: for every `K > l (lastIdx d)`, every column of the
repaired `truncatedTransitionMatrix ε l N K 0` sums to `1`. -/
theorem sum_col_truncatedTransitionMatrix_zero_eq_one {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {K : ℕ} (hK : l (lastIdx d) < K) (j' : Fin d) :
    ∑ j : Fin d, truncatedTransitionMatrix ε l N K 0 j j' = 1 := by
  simp_rw [truncatedTransitionMatrix_zero hl hl0 hN hcomm hK _ j']
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hK0 : (K + 1 : ℝ) ≠ 0 := by positivity
  have hmid : (∑ _j : Fin d, ((K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) / (d : ℝ)) =
      (K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd0]
  have hup : (∑ j : Fin d, ∑ s : Fin d, if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
      ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) =
      ∑ s : Fin d, if h : j'.1 ≤ s.1 ∧ s.1 + 1 < d then
        (ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : j'.1 ≤ s.1 ∧ s.1 + 1 < d
    · rw [dite_eq_left hs]
      have hterm : ∀ j : Fin d, (if h : (max j j').1 ≤ s.1 ∧ s.1 + 1 < d then
          ((ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ) else 0) =
          (if j.1 ≤ s.1 then (1 : ℝ) else 0) *
            (((ε ⟨s.1 + 1, hs.2⟩ - ε s) * (N : ℝ)) / (s.1 + 1 : ℝ)) := fun j ↦ by
        by_cases hj : j.1 ≤ s.1
        · rw [ite_eq_left hj, one_mul, dite_eq_left ⟨by simp [Fin.val_max, hj, hs.1], hs.2⟩]
        · rw [ite_eq_right hj, zero_mul,
            dite_eq_right (fun h ↦ hj (by simp [Fin.val_max] at h; omega))]
      simp_rw [hterm, ← Finset.sum_mul, card_fin_le_cast d s]
      have hs0 : (s.1 + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hs0]
    · rw [dite_eq_right hs]
      refine Finset.sum_eq_zero fun j _ ↦ dite_eq_right fun h ↦ hs ⟨?_, h.2⟩
      simp only [Fin.val_max] at h; omega
  have hlo : (∑ j : Fin d, ∑ s : Fin d, if h : s.1 < (min j j').1 then
      ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
        (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0) =
      ∑ s : Fin d, if h : s.1 < j'.1 then
        (ε ⟨s.1 + 1, Nat.lt_of_le_of_lt h j'.isLt⟩ - ε s) * (N : ℝ) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs : s.1 < j'.1
    · rw [dite_eq_left hs]
      have hterm : ∀ j : Fin d, (if h : s.1 < (min j j').1 then
          ((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) (min j j').isLt⟩ - ε s) *
            (N : ℝ)) / (d - 1 - s.1 : ℝ) else 0) =
          (if s.1 < j.1 then (1 : ℝ) else 0) *
            (((ε ⟨s.1 + 1, Nat.lt_of_le_of_lt hs j'.isLt⟩ - ε s) * (N : ℝ)) /
              (d - 1 - s.1 : ℝ)) := fun j ↦ by
        by_cases hj : s.1 < j.1
        · rw [ite_eq_left hj, one_mul, dite_eq_left (by simp [Fin.val_min, hj, hs])]
        · rw [ite_eq_right hj, zero_mul, dite_eq_right (by simp [Fin.val_min]; omega)]
      simp_rw [hterm, ← Finset.sum_mul, card_fin_gt_cast d s]
      have hs_pos : (d - 1 - s.1 : ℝ) ≠ 0 := by
        have := s.isLt; have := j'.isLt
        have : (s.1 : ℝ) + 1 < d := by exact_mod_cast (by omega : s.1 + 1 < d)
        linarith
      field_simp [hs_pos]
    · rw [dite_eq_right hs]
      refine Finset.sum_eq_zero fun j _ ↦ dite_eq_right (by simp [Fin.val_min]; omega)
  have hcomb : (∑ s : Fin d, if h : j'.1 ≤ s.1 ∧ s.1 + 1 < d then
      (ε ⟨s.1 + 1, h.2⟩ - ε s) * (N : ℝ) else 0) +
      (∑ s : Fin d, if h : s.1 < j'.1 then
        (ε ⟨s.1 + 1, Nat.lt_of_le_of_lt h j'.isLt⟩ - ε s) * (N : ℝ) else 0) =
      (ε (lastIdx d) - ε 0) * (N : ℝ) := by
    rw [← Finset.sum_add_distrib, ← sum_adjacent_energy_gaps ε, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h1 : s.1 < j'.1
    · have hlt : s.1 + 1 < d := Nat.lt_of_le_of_lt h1 j'.isLt
      have hnot : ¬ (j'.1 ≤ s.1 ∧ s.1 + 1 < d) := fun h ↦ by omega
      rw [dite_eq_right hnot, dite_eq_left h1, dite_eq_left hlt, zero_add]
    · by_cases hlt : s.1 + 1 < d
      · rw [dite_eq_left ⟨Nat.le_of_not_lt h1, hlt⟩, dite_eq_right h1, dite_eq_left hlt, add_zero]
      · have hnot1 : ¬ (j'.1 ≤ s.1 ∧ s.1 + 1 < d) := fun h ↦ hlt h.2
        rw [dite_eq_right hnot1, dite_eq_right h1, dite_eq_right hlt, add_zero, zero_mul]
  rw [hup, hmid, hlo, add_right_comm, hcomb]
  have hsum : (ε (lastIdx d) - ε 0) * (N : ℝ) +
      ((K + 1 : ℝ) - (ε (lastIdx d) - ε 0) * (N : ℝ)) = K + 1 := by ring
  rw [hsum, inv_mul_cancel₀ hK0]

/-- **Counterexample to `\label{beta0}` (L1213)**: omitting `+ 1` makes every column sum of
`displayedBetaZeroMatrix ε N K` equal `1 - (K + 1)⁻¹ ≠ 1`. -/
theorem sum_col_displayedBetaZeroMatrix_ne_one {d : ℕ} [NeZero d]
    {ε : Fin d → ℝ} {l : Fin d → ℕ} (hl : StrictMono l) (hl0 : l 0 = 0)
    {N : ℕ} (hN : 0 < N) (hcomm : ∀ s : Fin d, ε s = ε 0 + (l s : ℝ) / (N : ℝ))
    {K : ℕ} (hK : l (lastIdx d) < K) (j' : Fin d) :
    ∑ j : Fin d, displayedBetaZeroMatrix ε N K j j' = 1 - (K + 1 : ℝ)⁻¹ ∧
      ∑ j : Fin d, displayedBetaZeroMatrix ε N K j j' ≠ 1 := by
  have hsub : ∀ j : Fin d, displayedBetaZeroMatrix ε N K j j' =
      truncatedTransitionMatrix ε l N K 0 j j' - ((K + 1 : ℝ) * (d : ℝ))⁻¹ := fun j ↦ by
    linarith [truncatedTransitionMatrix_zero_sub_displayedBetaZeroMatrix hl hl0 hN hcomm hK j j']
  have hsum_eq : ∑ j : Fin d, displayedBetaZeroMatrix ε N K j j' = 1 - (K + 1 : ℝ)⁻¹ := by
    simp_rw [hsub, Finset.sum_sub_distrib,
      sum_col_truncatedTransitionMatrix_zero_eq_one hl hl0 hN hcomm hK j']
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    have hK0 : (K + 1 : ℝ) ≠ 0 := by positivity
    congr 1
    field_simp [hd0, hK0]
  refine ⟨hsum_eq, ?_⟩
  rw [hsum_eq]
  have hpos : (0 : ℝ) < (K + 1 : ℝ)⁻¹ := by positivity
  linarith

/-- Concrete witness for Erratum 4 (`d = 2, N = 1, l = ![0, 1], ε = ![0, 1], K = 2`): the
displayed `\label{beta0}` column sums equal `2 / 3 ≠ 1`, while `truncatedTransitionMatrix` sums
to `1`. -/
theorem beta0_erratum_concrete_witness :
    let ε : Fin 2 → ℝ := ![0, 1]
    let l : Fin 2 → ℕ := ![0, 1]
    (∀ j' : Fin 2, ∑ j : Fin 2, displayedBetaZeroMatrix ε 1 2 j j' = 2 / 3) ∧
      (∀ j' : Fin 2, ∑ j : Fin 2, displayedBetaZeroMatrix ε 1 2 j j' ≠ 1) ∧
      (∀ j' : Fin 2, ∑ j : Fin 2, truncatedTransitionMatrix ε l 1 2 0 j j' = 1) := by
  intro ε l
  have hl : StrictMono l := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i; simp [l]
  have hcomm : ∀ s : Fin 2, ε s = ε 0 + (l s : ℝ) / ((1 : ℕ) : ℝ) := fun s ↦ by
    fin_cases s <;> simp [ε, l]
  have hK : l (lastIdx 2) < 2 := by simp [l, lastIdx_def]
  refine ⟨fun j' ↦ ?_, fun j' ↦ ?_, fun j' ↦
      sum_col_truncatedTransitionMatrix_zero_eq_one hl rfl one_pos hcomm hK j'⟩
  · rw [(sum_col_displayedBetaZeroMatrix_ne_one hl rfl one_pos hcomm hK j').1]
    norm_num
  · exact (sum_col_displayedBetaZeroMatrix_ne_one hl rfl one_pos hcomm hK j').2

end BetaZeroMatrixErratum

end Papers.arxiv_2606_31969

end
