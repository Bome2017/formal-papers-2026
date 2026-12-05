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

public import Papers.arxiv_2609_21904.ExponentialSIR
public import Papers.arxiv_2609_21904.Transmission

/-!
# Basic Reproduction Number, Outbreak Thresholds, and Scheme Comparison

This module formalizes Section 6 (`\label{sec_R0}`), the small-force-of-infection comparison
between the exponential and Euler discrete SIR schemes discussed in Sections 7.1, 8, and 9
(`\label{sec_mod_cont_disc}`, `\label{sec_python}`), and the Section 9 measles threshold and
subthreshold decay witnesses of Barz, Furlanetto, and Sasse, *Compartmental Epidemiological
Models: Discussing Fundamental Elements via the SIR Model* (`arXiv:2609.21904`, Letters in
Biomathematics 13(3), 224–242, 2026):

1. **Basic reproduction numbers** (`\label{sec_R0}`, `\label{eq-mbe10}`):
   Defines `densityR0` ($\bar{\mathcal{R}}_0 = \bar{\beta} N / \gamma$) and `freqR0`
   ($\mathcal{R}'_0 = \beta' / \gamma$), proves sign/positivity lemmas, expansion in terms of
   `barBeta`, and the fixed-`N` scaling identity `densityR0_div_eq_freqR0`.
2. **Density-dependent outbreak thresholds** (`\label{eq-mbe8}`, `\label{eq-mbe9}`,
   `\label{eq-mbe10}`):
   Establishes the net-flow threshold equivalences `densityNetFlow_pos_iff` and
   `densityNetFlow_pos_iff_one_lt_densityR0`, continuous-time derivative characterizations and
   subthreshold decay/antitonicity (`IsDensityContinuousSIR.hasDerivAt_I`,
   `IsDensityContinuousSIR.deriv_I_pos_iff`, `IsDensityContinuousSIR.deriv_I_neg_iff`,
   `antitoneOn_I_of_densityR0_le_one`, `deriv_I_neg_of_densityR0_lt_one`), Euler discrete-step
   growth thresholds and subthreshold antitonicity (`densityDiscreteSIRStep_I_gt_iff`,
   `densityDiscreteSIRStep_I_le_of_densityR0_le_one`,
   `antitone_densityDiscreteSIR_I_of_densityR0_le_one`), and exponential discrete-step subthreshold
   decrease and unconditional antitonicity (`expDensityDiscreteSIRStep_I_le_of_densityR0_le_one`,
   `antitone_expDensityDiscreteSIR_I_of_densityR0_le_one`).
3. **Frequency-dependent outbreak thresholds** (`\label{sec_R0}` lines 410–413):
   Proves the parallel net-flow, continuous ODE, Euler discrete, and exponential discrete threshold
   theorems (`freqNetFlow_pos_iff`, `freqNetFlow_pos_iff_one_lt_freqR0`,
   `IsFreqContinuousSIR.deriv_I_pos_iff`, `antitoneOn_I_of_freqR0_le_one`,
   `deriv_I_neg_of_freqR0_lt_one`, `freqDiscreteSIRStep_I_gt_iff`,
   `antitone_freqDiscreteSIR_I_of_freqR0_le_one`, `expFreqDiscreteSIRStep_I_le_of_freqR0_le_one`,
   `antitone_expFreqDiscreteSIR_I_of_freqR0_le_one`).
4. **Quantitative one-step Euler-vs-exponential bounds** (Sections 7.1, 8, 9):
   Uses `susceptible_exp_sub_linear_bounds` to prove two-sided quadratic error bounds between
   exponential and Euler discrete SIR updates in both density- and frequency-dependent regimes
   (`expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_bounds`,
   `expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_bounds`), together with the Euclidean state-space
   norm bound `norm_toEuclid_expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_le`.
5. **Measles benchmark and subthreshold decay witnesses** (Section 9):
   Proves `measles_freqR0_eq` ($\mathcal{R}'_0 = 12.5 > 1$), initial discrete and continuous growth
   (`measles_discrete_initial_growth`, `measles_continuous_initial_growth`), and a subthreshold
   decay witness `subthreshold_expFreqDiscreteSIR_witness` ($\mathcal{R}'_0 = 0.5 < 1$).

## Main declarations

- `Papers.arxiv_2609_21904.densityR0`, `Papers.arxiv_2609_21904.densityR0_def`,
  `Papers.arxiv_2609_21904.densityR0_apply`, `Papers.arxiv_2609_21904.densityR0_nonneg`,
  `Papers.arxiv_2609_21904.densityR0_pos`, `Papers.arxiv_2609_21904.densityR0_barBeta`,
  `freqR0`, `freqR0_def`, `freqR0_apply`,
  `Papers.arxiv_2609_21904.freqR0_nonneg`, `Papers.arxiv_2609_21904.freqR0_pos`,
  `Papers.arxiv_2609_21904.densityR0_div_eq_freqR0`
- `Papers.arxiv_2609_21904.densityNetFlow_eq`, `Papers.arxiv_2609_21904.densityNetFlow_pos_iff`,
  `Papers.arxiv_2609_21904.densityNetFlow_neg_iff`,
  `Papers.arxiv_2609_21904.densityNetFlow_pos_iff_one_lt_densityR0`,
  `Papers.arxiv_2609_21904.IsDensityContinuousSIR.hasDerivAt_I`,
  `Papers.arxiv_2609_21904.IsDensityContinuousSIR.deriv_I_pos_iff`,
  `Papers.arxiv_2609_21904.IsDensityContinuousSIR.deriv_I_neg_iff`,
  `Papers.arxiv_2609_21904.antitoneOn_I_of_densityR0_le_one`,
  `Papers.arxiv_2609_21904.deriv_I_neg_of_densityR0_lt_one`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_I_sub`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_I_gt_iff`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_I_le_of_densityR0_le_one`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_I_lt_of_densityR0_lt_one`,
  `Papers.arxiv_2609_21904.antitone_densityDiscreteSIR_I_of_densityR0_le_one`,
  `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep_I_le_of_densityR0_le_one`,
  `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep_I_lt_of_densityR0_lt_one`,
  `Papers.arxiv_2609_21904.antitone_expDensityDiscreteSIR_I_of_densityR0_le_one`
- `Papers.arxiv_2609_21904.freqNetFlow_eq`, `Papers.arxiv_2609_21904.freqNetFlow_pos_iff`,
  `freqNetFlow_neg_iff`, `freqNetFlow_pos_iff_one_lt_freqR0`,
  `Papers.arxiv_2609_21904.IsFreqContinuousSIR.hasDerivAt_I`,
  `Papers.arxiv_2609_21904.IsFreqContinuousSIR.deriv_I_pos_iff`,
  `Papers.arxiv_2609_21904.IsFreqContinuousSIR.deriv_I_neg_iff`,
  `Papers.arxiv_2609_21904.IsFreqContinuousSIR.exists_deriv_I_pos_on_Ioo`,
  `Papers.arxiv_2609_21904.antitoneOn_I_of_freqR0_le_one`,
  `Papers.arxiv_2609_21904.deriv_I_neg_of_freqR0_lt_one`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_I_sub`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_I_gt_iff`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_I_le_of_freqR0_le_one`,
  `Papers.arxiv_2609_21904.freqDiscreteSIRStep_I_lt_of_freqR0_lt_one`,
  `Papers.arxiv_2609_21904.antitone_freqDiscreteSIR_I_of_freqR0_le_one`,
  `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep_I_le_of_freqR0_le_one`,
  `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep_I_lt_of_freqR0_lt_one`,
  `Papers.arxiv_2609_21904.antitone_expFreqDiscreteSIR_I_of_freqR0_le_one`
- `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_bounds`,
  `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_bounds`,
  `Papers.arxiv_2609_21904.norm_toEuclid_expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_le`,
  `Papers.arxiv_2609_21904.norm_toEuclid_expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_le`
- `measles_freqR0_eq`, `measles_discrete_initial_growth`,
  `Papers.arxiv_2609_21904.measles_continuous_initial_growth`,
  `Papers.arxiv_2609_21904.subthreshold_expFreqDiscreteSIR_witness`

## Source correspondence

- Source preprint: `arXiv:2609.21904` (Barz, Furlanetto, Sasse, 2026), Sections 6, 7.1, 8, 9.
- `\label{eq-mbe8}`, `\label{eq-mbe9}`:
  `Papers.arxiv_2609_21904.densityNetFlow_eq`, `Papers.arxiv_2609_21904.densityNetFlow_pos_iff`,
  `Papers.arxiv_2609_21904.IsDensityContinuousSIR.deriv_I_pos_iff`,
  `Papers.arxiv_2609_21904.densityDiscreteSIRStep_I_gt_iff`.
- `\label{eq-mbe10}`:
  `Papers.arxiv_2609_21904.densityR0`, `Papers.arxiv_2609_21904.densityR0_barBeta`,
  `Papers.arxiv_2609_21904.densityNetFlow_pos_iff_one_lt_densityR0`,
  `Papers.arxiv_2609_21904.antitoneOn_I_of_densityR0_le_one`,
  `Papers.arxiv_2609_21904.deriv_I_neg_of_densityR0_lt_one`,
  `Papers.arxiv_2609_21904.antitone_densityDiscreteSIR_I_of_densityR0_le_one`,
  `Papers.arxiv_2609_21904.antitone_expDensityDiscreteSIR_I_of_densityR0_le_one`.
- `\label{sec_R0}` (lines 410–413):
  `Papers.arxiv_2609_21904.freqR0`, `Papers.arxiv_2609_21904.densityR0_div_eq_freqR0`,
  `freqNetFlow_pos_iff`, `freqNetFlow_pos_iff_one_lt_freqR0`,
  `Papers.arxiv_2609_21904.antitoneOn_I_of_freqR0_le_one`,
  `Papers.arxiv_2609_21904.deriv_I_neg_of_freqR0_lt_one`,
  `Papers.arxiv_2609_21904.antitone_freqDiscreteSIR_I_of_freqR0_le_one`,
  `Papers.arxiv_2609_21904.antitone_expFreqDiscreteSIR_I_of_freqR0_le_one`.
- `\label{sec_mod_cont_disc}`, `\label{sec_python}` (lines 662–676, 896–910):
  `Papers.arxiv_2609_21904.expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_bounds`,
  `Papers.arxiv_2609_21904.expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_bounds`,
  `Papers.arxiv_2609_21904.norm_toEuclid_expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_le`,
  `Papers.arxiv_2609_21904.norm_toEuclid_expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_le`.
- `\label{sec_python}` (line 695, measles benchmark & subthreshold witness):
  `measles_freqR0_eq`, `measles_discrete_initial_growth`,
  `Papers.arxiv_2609_21904.measles_continuous_initial_growth`,
  `Papers.arxiv_2609_21904.subthreshold_expFreqDiscreteSIR_witness`.
-/

@[expose] public section

open Set
open scoped Topology

namespace Papers.arxiv_2609_21904

/-! ## 1. Basic Reproduction Numbers -/

section BasicReproductionNumber

/-- Basic reproduction number `\bar{\mathcal{R}}_0 = \bar{\beta} N / \gamma` for
density-dependent SIR transmission with coefficient `βbar`, total population `N`, and recovery
rate `γ`. -/
noncomputable def densityR0 (βbar N γ : ℝ) : ℝ :=
  βbar * N / γ

/-- Defining equality for `Epidemiology.SIR.densityR0`. -/
theorem densityR0_def : densityR0 = fun βbar N γ ↦ βbar * N / γ := rfl

/-- Evaluation of `Epidemiology.SIR.densityR0`. -/
@[simp, grind =]
theorem densityR0_apply (βbar N γ : ℝ) : densityR0 βbar N γ = βbar * N / γ := rfl

/-- Nonnegativity of `densityR0 βbar N γ` when `0 ≤ βbar`, `0 ≤ N`, and `0 < γ`. -/
theorem densityR0_nonneg {βbar N γ : ℝ} (hβ : 0 ≤ βbar) (hN : 0 ≤ N) (hγ : 0 < γ) :
    0 ≤ densityR0 βbar N γ := by
  rw [densityR0_apply]
  exact div_nonneg (mul_nonneg hβ hN) hγ.le

/-- Positivity of `densityR0 βbar N γ` when `0 < βbar`, `0 < N`, and `0 < γ`. -/
theorem densityR0_pos {βbar N γ : ℝ} (hβ : 0 < βbar) (hN : 0 < N) (hγ : 0 < γ) :
    0 < densityR0 βbar N γ := by
  rw [densityR0_apply]
  exact div_pos (mul_pos hβ hN) hγ

/-- Area-normalized form `densityR0 (barBeta β A) N γ = β * N / (A * γ)`. -/
theorem densityR0_barBeta (β A N γ : ℝ) :
    densityR0 (barBeta β A) N γ = β * N / (A * γ) := by
  rw [densityR0_apply, barBeta_apply, div_mul_eq_mul_div, div_div]

/-- Basic reproduction number `\mathcal{R}'_0 = \beta' / \gamma` for frequency-dependent SIR
transmission with coefficient `β'` and recovery rate `γ`. -/
noncomputable def freqR0 (β' γ : ℝ) : ℝ :=
  β' / γ

/-- Defining equality for `Epidemiology.SIR.freqR0`. -/
theorem freqR0_def : freqR0 = fun β' γ ↦ β' / γ := rfl

/-- Evaluation of `Epidemiology.SIR.freqR0`. -/
@[simp, grind =]
theorem freqR0_apply (β' γ : ℝ) : freqR0 β' γ = β' / γ := rfl

/-- Nonnegativity of `freqR0 β' γ` when `0 ≤ β'` and `0 < γ`. -/
theorem freqR0_nonneg {β' γ : ℝ} (hβ : 0 ≤ β') (hγ : 0 < γ) : 0 ≤ freqR0 β' γ := by
  rw [freqR0_apply]
  exact div_nonneg hβ hγ.le

/-- Positivity of `freqR0 β' γ` when `0 < β'` and `0 < γ`. -/
theorem freqR0_pos {β' γ : ℝ} (hβ : 0 < β') (hγ : 0 < γ) : 0 < freqR0 β' γ := by
  rw [freqR0_apply]
  exact div_pos hβ hγ

/-- Fixed-`N` identification `densityR0 (β' / N) N γ = freqR0 β' γ` whenever `N ≠ 0`. -/
theorem densityR0_div_eq_freqR0 (β' γ : ℝ) {N : ℝ} (hN : N ≠ 0) :
    densityR0 (β' / N) N γ = freqR0 β' γ := by
  rw [densityR0_apply, freqR0_apply, div_mul_cancel₀ _ hN]

end BasicReproductionNumber

/-! ## 2. Density-Dependent Outbreak Thresholds -/

section DensityThresholds

/-- Net infectious-compartment flow factorization for density-dependent transmission:
`densityInfectionFlow βbar S I - linearRecoveryFlow γ I = (βbar * S - γ) * I`. -/
theorem densityNetFlow_eq (βbar γ S I : ℝ) :
    densityInfectionFlow βbar S I - linearRecoveryFlow γ I = (βbar * S - γ) * I := by
  rw [densityInfectionFlow_apply, linearRecoveryFlow_apply]
  ring

/-- Positivity threshold for density-dependent net infectious flow: when `0 < I`, the net flow is
positive if and only if `γ < βbar * S`. -/
theorem densityNetFlow_pos_iff {βbar γ S I : ℝ} (hI : 0 < I) :
    0 < densityInfectionFlow βbar S I - linearRecoveryFlow γ I ↔ γ < βbar * S := by
  rw [densityNetFlow_eq, mul_pos_iff_of_pos_right hI, sub_pos]

private lemma mul_neg_iff_right {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 :=
  ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos h hb⟩

/-- Decay threshold for density-dependent net infectious flow: when `0 < I`, the net flow is
strictly negative if and only if `βbar * S < γ`. -/
theorem densityNetFlow_neg_iff {βbar γ S I : ℝ} (hI : 0 < I) :
    densityInfectionFlow βbar S I - linearRecoveryFlow γ I < 0 ↔ βbar * S < γ := by
  rw [densityNetFlow_eq, mul_neg_iff_right hI, sub_lt_zero]

/-- Baseline (`S = N`) outbreak threshold for density-dependent transmission: when `0 < I` and
`0 < γ`, the initial net infectious flow at `S = N` is positive if and only if
`1 < densityR0 βbar N γ`. -/
theorem densityNetFlow_pos_iff_one_lt_densityR0 {βbar γ N I : ℝ} (hI : 0 < I) (hγ : 0 < γ) :
    0 < densityInfectionFlow βbar N I - linearRecoveryFlow γ I ↔ 1 < densityR0 βbar N γ := by
  rw [densityNetFlow_pos_iff hI, densityR0_apply, one_lt_div hγ]

/-- Factored interior derivative `HasDerivAt I ((βbar * S t - γ) * I t) t` for a continuous
density-dependent SIR trajectory. -/
theorem IsDensityContinuousSIR.hasDerivAt_I {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt I ((βbar * S t - γ) * I t) t := by
  have hd := ((isDensityContinuousSIR_iff βbar γ a b S I R).mp h).2.2.2 t ht
  convert hd.2.1 using 1
  ring

/-- Value of `deriv I t` on `Ioo a b` for a continuous density-dependent SIR trajectory. -/
theorem IsDensityContinuousSIR.deriv_I_eq {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv I t = (βbar * S t - γ) * I t :=
  (h.hasDerivAt_I ht).deriv

/-- Instantaneous outbreak growth threshold for continuous density-dependent SIR: at `t ∈ Ioo a b`
with `0 < I t`, `0 < deriv I t ↔ γ < βbar * S t`. -/
theorem IsDensityContinuousSIR.deriv_I_pos_iff {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) (hI : 0 < I t) :
    0 < deriv I t ↔ γ < βbar * S t := by
  rw [h.deriv_I_eq ht, mul_pos_iff_of_pos_right hI, sub_pos]

/-- Instantaneous outbreak decay threshold for continuous density-dependent SIR: at `t ∈ Ioo a b`
with `0 < I t`, `deriv I t < 0 ↔ βbar * S t < γ`. -/
theorem IsDensityContinuousSIR.deriv_I_neg_iff {βbar γ a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) (hI : 0 < I t) :
    deriv I t < 0 ↔ βbar * S t < γ := by
  rw [h.deriv_I_eq ht, mul_neg_iff_right hI, sub_lt_zero]

/-- **Subthreshold continuous suppression (density-dependent)**: if `0 ≤ βbar`, `0 < γ`,
`densityR0 βbar N γ ≤ 1`, and a continuous density-dependent SIR solution stays in
`SIRState.InSimplex N` on `Icc a b`, then `I` is antitone (nonincreasing) on `Icc a b`. -/
theorem antitoneOn_I_of_densityR0_le_one {βbar γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) (hβ : 0 ≤ βbar) (hγ : 0 < γ)
    (hR0 : densityR0 βbar N γ ≤ 1)
    (hsimp : ∀ t ∈ Icc a b, (⟨S t, I t, R t⟩ : SIRState).InSimplex N) :
    AntitoneOn I (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) h.continuousOn_I
    (f' := fun t ↦ (βbar * S t - γ) * I t) ?_ ?_
  · intro t ht
    rw [interior_Icc] at ht
    exact (h.hasDerivAt_I ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have hmem := hsimp t (Ioo_subset_Icc_self ht)
    have hN : βbar * N ≤ γ := (div_le_one hγ).mp (by simpa only [densityR0_apply] using hR0)
    have hle : βbar * S t ≤ γ := (mul_le_mul_of_nonneg_left hmem.S_le hβ).trans hN
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hmem.I_nonneg

/-- **Subthreshold continuous strict decay (density-dependent)**: when `0 ≤ βbar`, `0 < γ`,
`densityR0 βbar N γ < 1`, `S t ≤ N`, and `0 < I t` at `t ∈ Ioo a b`, `deriv I t < 0`. -/
theorem deriv_I_neg_of_densityR0_lt_one {βbar γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsDensityContinuousSIR βbar γ a b S I R) (hβ : 0 ≤ βbar) (hγ : 0 < γ)
    (hR0 : densityR0 βbar N γ < 1) {t : ℝ} (ht : t ∈ Ioo a b) (hS : S t ≤ N)
    (hI : 0 < I t) :
    deriv I t < 0 := by
  rw [h.deriv_I_neg_iff ht hI]
  have hN : βbar * N < γ := (div_lt_one hγ).mp (by simpa only [densityR0_apply] using hR0)
  exact (mul_le_mul_of_nonneg_left hS hβ).trans_lt hN

/-- One-step infectious increment factorization for the basic discrete density-dependent SIR
update: `(densityDiscreteSIRStep βbar γ x).I - x.I = (βbar * x.S - γ) * x.I`. -/
theorem densityDiscreteSIRStep_I_sub (βbar γ : ℝ) (x : SIRState) :
    (densityDiscreteSIRStep βbar γ x).I - x.I = (βbar * x.S - γ) * x.I := by
  rw [densityDiscreteSIRStep_I]
  ring

/-- One-step growth threshold for the basic discrete density-dependent SIR map: when `0 < x.I`,
`x.I < (densityDiscreteSIRStep βbar γ x).I ↔ γ < βbar * x.S`. -/
theorem densityDiscreteSIRStep_I_gt_iff {βbar γ : ℝ} {x : SIRState} (hI : 0 < x.I) :
    x.I < (densityDiscreteSIRStep βbar γ x).I ↔ γ < βbar * x.S := by
  rw [← sub_pos, densityDiscreteSIRStep_I_sub, mul_pos_iff_of_pos_right hI, sub_pos]

/-- One-step decay threshold for the basic discrete density-dependent SIR map: when `0 < x.I`,
`(densityDiscreteSIRStep βbar γ x).I < x.I ↔ βbar * x.S < γ`. -/
theorem densityDiscreteSIRStep_I_lt_iff {βbar γ : ℝ} {x : SIRState} (hI : 0 < x.I) :
    (densityDiscreteSIRStep βbar γ x).I < x.I ↔ βbar * x.S < γ := by
  rw [← sub_lt_zero, densityDiscreteSIRStep_I_sub, mul_neg_iff_right hI, sub_lt_zero]

/-- Subthreshold one-step nonincrease for `densityDiscreteSIRStep` when `0 ≤ βbar`, `0 < γ`,
`densityR0 βbar N γ ≤ 1`, and `x.InSimplex N`. -/
theorem densityDiscreteSIRStep_I_le_of_densityR0_le_one {N βbar γ : ℝ} {x : SIRState}
    (hβ : 0 ≤ βbar) (hγ : 0 < γ) (hR0 : densityR0 βbar N γ ≤ 1) (hx : x.InSimplex N) :
    (densityDiscreteSIRStep βbar γ x).I ≤ x.I := by
  rw [← sub_nonpos, densityDiscreteSIRStep_I_sub]
  have hN : βbar * N ≤ γ := (div_le_one hγ).mp (by simpa only [densityR0_apply] using hR0)
  have hle : βbar * x.S ≤ γ := (mul_le_mul_of_nonneg_left hx.S_le hβ).trans hN
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hx.I_nonneg

/-- Subthreshold one-step strict decrease for `densityDiscreteSIRStep` when `0 ≤ βbar`, `0 < γ`,
`densityR0 βbar N γ < 1`, `x.InSimplex N`, and `0 < x.I`. -/
theorem densityDiscreteSIRStep_I_lt_of_densityR0_lt_one {N βbar γ : ℝ} {x : SIRState}
    (hβ : 0 ≤ βbar) (hγ : 0 < γ) (hR0 : densityR0 βbar N γ < 1) (hx : x.InSimplex N)
    (hI : 0 < x.I) :
    (densityDiscreteSIRStep βbar γ x).I < x.I := by
  rw [densityDiscreteSIRStep_I_lt_iff hI]
  have hN : βbar * N < γ := (div_lt_one hγ).mp (by simpa only [densityR0_apply] using hR0)
  exact (mul_le_mul_of_nonneg_left hx.S_le hβ).trans_lt hN

/-- **Subthreshold discrete Euler trajectory suppression (density-dependent)**: when `0 ≤ βbar`,
`0 < γ ≤ 1`, `densityR0 βbar N γ ≤ 1`, and `x₀.InSimplex N`, the infectious count along
`densityDiscreteSIR βbar γ x₀` is antitone (nonincreasing). -/
theorem antitone_densityDiscreteSIR_I_of_densityR0_le_one {N βbar γ : ℝ} {x₀ : SIRState}
    (hβ : 0 ≤ βbar) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hR0 : densityR0 βbar N γ ≤ 1)
    (hx₀ : x₀.InSimplex N) :
    Antitone (fun n ↦ (densityDiscreteSIR βbar γ x₀ n).I) := by
  have hβN : βbar * N ≤ 1 := by
    have hle : βbar * N ≤ γ := (div_le_one hγ0).mp (by simpa only [densityR0_apply] using hR0)
    exact hle.trans hγ1
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hmem := inSimplex_densityDiscreteSIR hx₀ hβ hβN hγ0.le hγ1 n
  rw [densityDiscreteSIR_succ]
  exact densityDiscreteSIRStep_I_le_of_densityR0_le_one hβ hγ0 hR0 hmem

/-- **Subthreshold one-step decrease for exponential discrete density-dependent SIR**: using
`1 - Λ ≤ exp (-Λ)`, when `0 ≤ βbar`, `0 < γ`, `densityR0 βbar N γ ≤ 1`, and `x.InSimplex N`,
`(expDensityDiscreteSIRStep βbar γ x).I ≤ x.I`. -/
theorem expDensityDiscreteSIRStep_I_le_of_densityR0_le_one {N βbar γ : ℝ} {x : SIRState}
    (hβ : 0 ≤ βbar) (hγ : 0 < γ) (hR0 : densityR0 βbar N γ ≤ 1) (hx : x.InSimplex N) :
    (expDensityDiscreteSIRStep βbar γ x).I ≤ x.I := by
  rw [← sub_nonpos, expDensityDiscreteSIRStep_I]
  have hexp : 1 - Real.exp (-βbar * x.I) ≤ βbar * x.I := by
    have h1 := Real.one_sub_le_exp_neg (βbar * x.I)
    rw [show -(βbar * x.I) = -βbar * x.I by ring] at h1
    linarith
  have hterm : (1 - Real.exp (-βbar * x.I)) * x.S ≤ (βbar * x.I) * x.S :=
    mul_le_mul_of_nonneg_right hexp hx.S_nonneg
  have hN : βbar * N ≤ γ := (div_le_one hγ).mp (by simpa only [densityR0_apply] using hR0)
  have hle : βbar * x.S ≤ γ := (mul_le_mul_of_nonneg_left hx.S_le hβ).trans hN
  have hprod : (βbar * x.S) * x.I ≤ γ * x.I := mul_le_mul_of_nonneg_right hle hx.I_nonneg
  linarith

/-- **Subthreshold strict one-step decrease for exponential discrete density-dependent SIR**:
when `0 ≤ βbar`, `0 < γ`, `densityR0 βbar N γ < 1`, `x.InSimplex N`, and `0 < x.I`,
`(expDensityDiscreteSIRStep βbar γ x).I < x.I`. -/
theorem expDensityDiscreteSIRStep_I_lt_of_densityR0_lt_one {N βbar γ : ℝ} {x : SIRState}
    (hβ : 0 ≤ βbar) (hγ : 0 < γ) (hR0 : densityR0 βbar N γ < 1) (hx : x.InSimplex N)
    (hI : 0 < x.I) :
    (expDensityDiscreteSIRStep βbar γ x).I < x.I := by
  rw [← sub_lt_zero, expDensityDiscreteSIRStep_I]
  have hexp : 1 - Real.exp (-βbar * x.I) ≤ βbar * x.I := by
    have h1 := Real.one_sub_le_exp_neg (βbar * x.I)
    rw [show -(βbar * x.I) = -βbar * x.I by ring] at h1
    linarith
  have hterm : (1 - Real.exp (-βbar * x.I)) * x.S ≤ (βbar * x.I) * x.S :=
    mul_le_mul_of_nonneg_right hexp hx.S_nonneg
  have hN : βbar * N < γ := (div_lt_one hγ).mp (by simpa only [densityR0_apply] using hR0)
  have hlt : βbar * x.S < γ := (mul_le_mul_of_nonneg_left hx.S_le hβ).trans_lt hN
  have hprod : (βbar * x.S) * x.I < γ * x.I := mul_lt_mul_of_pos_right hlt hI
  linarith

/-- **Unconditional subthreshold suppression for exponential discrete density-dependent SIR**:
when `0 ≤ βbar`, `0 < γ ≤ 1`, `densityR0 βbar N γ ≤ 1`, and `x₀.InSimplex N`, the infectious
count along `expDensityDiscreteSIR βbar γ x₀` is antitone (nonincreasing). -/
theorem antitone_expDensityDiscreteSIR_I_of_densityR0_le_one {N βbar γ : ℝ} {x₀ : SIRState}
    (hβ : 0 ≤ βbar) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hR0 : densityR0 βbar N γ ≤ 1)
    (hx₀ : x₀.InSimplex N) :
    Antitone (fun n ↦ (expDensityDiscreteSIR βbar γ x₀ n).I) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hmem := inSimplex_expDensityDiscreteSIR hx₀ hβ hγ0.le hγ1 n
  rw [expDensityDiscreteSIR_succ]
  exact expDensityDiscreteSIRStep_I_le_of_densityR0_le_one hβ hγ0 hR0 hmem

end DensityThresholds

/-! ## 3. Frequency-Dependent Outbreak Thresholds -/

section FrequencyThresholds

/-- Net infectious-compartment flow factorization for frequency-dependent transmission:
`freqInfectionFlow β' N S I - linearRecoveryFlow γ I = (β' * S / N - γ) * I`. -/
theorem freqNetFlow_eq (β' γ N S I : ℝ) :
    freqInfectionFlow β' N S I - linearRecoveryFlow γ I = (β' * S / N - γ) * I := by
  rw [freqInfectionFlow_apply, linearRecoveryFlow_apply]
  ring

/-- Positivity threshold for frequency-dependent net infectious flow: when `0 < I`, the net flow is
positive if and only if `γ < β' * S / N`. -/
theorem freqNetFlow_pos_iff {β' γ N S I : ℝ} (hI : 0 < I) :
    0 < freqInfectionFlow β' N S I - linearRecoveryFlow γ I ↔ γ < β' * S / N := by
  rw [freqNetFlow_eq, mul_pos_iff_of_pos_right hI, sub_pos]

/-- Decay threshold for frequency-dependent net infectious flow: when `0 < I`, the net flow is
strictly negative if and only if `β' * S / N < γ`. -/
theorem freqNetFlow_neg_iff {β' γ N S I : ℝ} (hI : 0 < I) :
    freqInfectionFlow β' N S I - linearRecoveryFlow γ I < 0 ↔ β' * S / N < γ := by
  rw [freqNetFlow_eq, mul_neg_iff_right hI, sub_lt_zero]

/-- Baseline (`S = N`) outbreak threshold for frequency-dependent transmission: when `N ≠ 0`,
`0 < I`, and `0 < γ`, the initial net infectious flow at `S = N` is positive if and only if
`1 < freqR0 β' γ`. -/
theorem freqNetFlow_pos_iff_one_lt_freqR0 {β' γ N I : ℝ} (hN : N ≠ 0) (hI : 0 < I)
    (hγ : 0 < γ) :
    0 < freqInfectionFlow β' N N I - linearRecoveryFlow γ I ↔ 1 < freqR0 β' γ := by
  rw [freqNetFlow_pos_iff hI, mul_div_cancel_right₀ β' hN, freqR0_apply, one_lt_div hγ]

/-- Factored interior derivative `HasDerivAt I ((β' * S t / N - γ) * I t) t` for a continuous
frequency-dependent SIR trajectory. -/
theorem IsFreqContinuousSIR.hasDerivAt_I {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt I ((β' * S t / N - γ) * I t) t := by
  have hd := ((isFreqContinuousSIR_iff β' γ N a b S I R).mp h).2.2.2 t ht
  convert hd.2.1 using 1
  ring

/-- Value of `deriv I t` on `Ioo a b` for a continuous frequency-dependent SIR trajectory. -/
theorem IsFreqContinuousSIR.deriv_I_eq {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) :
    deriv I t = (β' * S t / N - γ) * I t :=
  (h.hasDerivAt_I ht).deriv

/-- Instantaneous outbreak growth threshold for continuous frequency-dependent SIR: at
`t ∈ Ioo a b` with `0 < I t`, `0 < deriv I t ↔ γ < β' * S t / N`. -/
theorem IsFreqContinuousSIR.deriv_I_pos_iff {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) (hI : 0 < I t) :
    0 < deriv I t ↔ γ < β' * S t / N := by
  rw [h.deriv_I_eq ht, mul_pos_iff_of_pos_right hI, sub_pos]

/-- Instantaneous outbreak decay threshold for continuous frequency-dependent SIR: at
`t ∈ Ioo a b` with `0 < I t`, `deriv I t < 0 ↔ β' * S t / N < γ`. -/
theorem IsFreqContinuousSIR.deriv_I_neg_iff {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) {t : ℝ} (ht : t ∈ Ioo a b) (hI : 0 < I t) :
    deriv I t < 0 ↔ β' * S t / N < γ := by
  rw [h.deriv_I_eq ht, mul_neg_iff_right hI, sub_lt_zero]

/-- Initial outbreak growth on a nonempty open prefix `(a, δ)` for any continuous
frequency-dependent SIR trajectory with `a < b`, `0 < I a`, and `γ < β' * S a / N`. -/
theorem IsFreqContinuousSIR.exists_deriv_I_pos_on_Ioo {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) (hab : a < b) (hI : 0 < I a)
    (hcond : γ < β' * S a / N) :
    ∃ δ ∈ Ioc a b, ∀ t ∈ Ioo a δ, 0 < deriv I t := by
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hg_within : ContinuousWithinAt (fun t ↦ β' * S t / N) (Icc a b) a :=
    ((continuousOn_const.mul h.continuousOn_S).div_const N) a ha_mem
  have hI_within : ContinuousWithinAt I (Icc a b) a := h.continuousOn_I a ha_mem
  have hg_ev : ∀ᶠ t in 𝓝[Icc a b] a, γ < β' * S t / N := hg_within (Ioi_mem_nhds hcond)
  have hI_ev : ∀ᶠ t in 𝓝[Icc a b] a, 0 < I t := hI_within (Ioi_mem_nhds hI)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hg_ev.and hI_ev)
  refine ⟨min (a + ε) b, ⟨lt_min (by linarith) hab, min_le_right _ _⟩, fun t ht ↦ ?_⟩
  have ht_Ioo : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have ht_ball : t ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2.trans_le (min_le_left _ _)]
  have hpt := hball ⟨ht_ball, Ioo_subset_Icc_self ht_Ioo⟩
  exact (h.deriv_I_pos_iff ht_Ioo hpt.2).mpr hpt.1

/-- **Subthreshold continuous suppression (frequency-dependent)**: if `0 < N`, `0 ≤ β'`, `0 < γ`,
`freqR0 β' γ ≤ 1`, and a continuous frequency-dependent SIR solution stays in `SIRState.InSimplex N`
on `Icc a b`, then `I` is antitone (nonincreasing) on `Icc a b`. -/
theorem antitoneOn_I_of_freqR0_le_one {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 < γ)
    (hR0 : freqR0 β' γ ≤ 1)
    (hsimp : ∀ t ∈ Icc a b, (⟨S t, I t, R t⟩ : SIRState).InSimplex N) :
    AntitoneOn I (Icc a b) := by
  have hdens := (isFreqContinuousSIR_iff_isDensityContinuousSIR β' γ hN.ne' a b S I R).mp h
  have hR0' : densityR0 (β' / N) N γ ≤ 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact antitoneOn_I_of_densityR0_le_one hdens (div_nonneg hβ hN.le) hγ hR0' hsimp

/-- **Subthreshold continuous strict decay (frequency-dependent)**: when `0 < N`, `0 ≤ β'`, `0 < γ`,
`freqR0 β' γ < 1`, `S t ≤ N`, and `0 < I t` at `t ∈ Ioo a b`, `deriv I t < 0`. -/
theorem deriv_I_neg_of_freqR0_lt_one {β' γ N a b : ℝ} {S I R : ℝ → ℝ}
    (h : IsFreqContinuousSIR β' γ N a b S I R) (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 < γ)
    (hR0 : freqR0 β' γ < 1) {t : ℝ} (ht : t ∈ Ioo a b) (hS : S t ≤ N) (hI : 0 < I t) :
    deriv I t < 0 := by
  have hdens := (isFreqContinuousSIR_iff_isDensityContinuousSIR β' γ hN.ne' a b S I R).mp h
  have hR0' : densityR0 (β' / N) N γ < 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact deriv_I_neg_of_densityR0_lt_one hdens (div_nonneg hβ hN.le) hγ hR0' ht hS hI

/-- One-step infectious increment factorization for the basic discrete frequency-dependent SIR
update: `(freqDiscreteSIRStep β' γ N x).I - x.I = (β' * x.S / N - γ) * x.I`. -/
theorem freqDiscreteSIRStep_I_sub (β' γ N : ℝ) (x : SIRState) :
    (freqDiscreteSIRStep β' γ N x).I - x.I = (β' * x.S / N - γ) * x.I := by
  rw [freqDiscreteSIRStep_I]
  ring

/-- One-step growth threshold for the basic discrete frequency-dependent SIR map: when `0 < x.I`,
`x.I < (freqDiscreteSIRStep β' γ N x).I ↔ γ < β' * x.S / N`. -/
theorem freqDiscreteSIRStep_I_gt_iff {β' γ N : ℝ} {x : SIRState} (hI : 0 < x.I) :
    x.I < (freqDiscreteSIRStep β' γ N x).I ↔ γ < β' * x.S / N := by
  rw [← sub_pos, freqDiscreteSIRStep_I_sub, mul_pos_iff_of_pos_right hI, sub_pos]

/-- One-step decay threshold for the basic discrete frequency-dependent SIR map: when `0 < x.I`,
`(freqDiscreteSIRStep β' γ N x).I < x.I ↔ β' * x.S / N < γ`. -/
theorem freqDiscreteSIRStep_I_lt_iff {β' γ N : ℝ} {x : SIRState} (hI : 0 < x.I) :
    (freqDiscreteSIRStep β' γ N x).I < x.I ↔ β' * x.S / N < γ := by
  rw [← sub_lt_zero, freqDiscreteSIRStep_I_sub, mul_neg_iff_right hI, sub_lt_zero]

/-- Subthreshold one-step nonincrease for `freqDiscreteSIRStep` when `0 < N`, `0 ≤ β'`, `0 < γ`,
`freqR0 β' γ ≤ 1`, and `x.InSimplex N`. -/
theorem freqDiscreteSIRStep_I_le_of_freqR0_le_one {N β' γ : ℝ} {x : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 < γ) (hR0 : freqR0 β' γ ≤ 1) (hx : x.InSimplex N) :
    (freqDiscreteSIRStep β' γ N x).I ≤ x.I := by
  rw [freqDiscreteSIRStep_eq_densityDiscreteSIRStep]
  have hR0' : densityR0 (β' / N) N γ ≤ 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact densityDiscreteSIRStep_I_le_of_densityR0_le_one (div_nonneg hβ hN.le) hγ hR0' hx

/-- Subthreshold one-step strict decrease for `freqDiscreteSIRStep` when `0 < N`, `0 ≤ β'`,
`0 < γ`, `freqR0 β' γ < 1`, `x.InSimplex N`, and `0 < x.I`. -/
theorem freqDiscreteSIRStep_I_lt_of_freqR0_lt_one {N β' γ : ℝ} {x : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 < γ) (hR0 : freqR0 β' γ < 1) (hx : x.InSimplex N)
    (hI : 0 < x.I) :
    (freqDiscreteSIRStep β' γ N x).I < x.I := by
  rw [freqDiscreteSIRStep_eq_densityDiscreteSIRStep]
  have hR0' : densityR0 (β' / N) N γ < 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact densityDiscreteSIRStep_I_lt_of_densityR0_lt_one (div_nonneg hβ hN.le) hγ hR0' hx hI

/-- **Subthreshold discrete Euler trajectory suppression (frequency-dependent)**: when `0 < N`,
`0 ≤ β'`, `0 < γ ≤ 1`, `freqR0 β' γ ≤ 1`, and `x₀.InSimplex N`, the infectious count along
`freqDiscreteSIR β' γ N x₀` is antitone (nonincreasing). -/
theorem antitone_freqDiscreteSIR_I_of_freqR0_le_one {N β' γ : ℝ} {x₀ : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hR0 : freqR0 β' γ ≤ 1)
    (hx₀ : x₀.InSimplex N) :
    Antitone (fun n ↦ (freqDiscreteSIR β' γ N x₀ n).I) := by
  simp_rw [freqDiscreteSIR_eq_densityDiscreteSIR]
  have hR0' : densityR0 (β' / N) N γ ≤ 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact antitone_densityDiscreteSIR_I_of_densityR0_le_one (div_nonneg hβ hN.le) hγ0 hγ1 hR0' hx₀

/-- **Subthreshold one-step decrease for exponential discrete frequency-dependent SIR**: when
`0 < N`, `0 ≤ β'`, `0 < γ`, `freqR0 β' γ ≤ 1`, and `x.InSimplex N`,
`(expFreqDiscreteSIRStep β' γ N x).I ≤ x.I`. -/
theorem expFreqDiscreteSIRStep_I_le_of_freqR0_le_one {N β' γ : ℝ} {x : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 < γ) (hR0 : freqR0 β' γ ≤ 1) (hx : x.InSimplex N) :
    (expFreqDiscreteSIRStep β' γ N x).I ≤ x.I := by
  rw [expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep]
  have hR0' : densityR0 (β' / N) N γ ≤ 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact expDensityDiscreteSIRStep_I_le_of_densityR0_le_one (div_nonneg hβ hN.le) hγ hR0' hx

/-- **Subthreshold strict one-step decrease for exponential discrete frequency-dependent SIR**:
when `0 < N`, `0 ≤ β'`, `0 < γ`, `freqR0 β' γ < 1`, `x.InSimplex N`, and `0 < x.I`,
`(expFreqDiscreteSIRStep β' γ N x).I < x.I`. -/
theorem expFreqDiscreteSIRStep_I_lt_of_freqR0_lt_one {N β' γ : ℝ} {x : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ : 0 < γ) (hR0 : freqR0 β' γ < 1) (hx : x.InSimplex N)
    (hI : 0 < x.I) :
    (expFreqDiscreteSIRStep β' γ N x).I < x.I := by
  rw [expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep]
  have hR0' : densityR0 (β' / N) N γ < 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact expDensityDiscreteSIRStep_I_lt_of_densityR0_lt_one (div_nonneg hβ hN.le) hγ hR0' hx hI

/-- **Unconditional subthreshold suppression for exponential discrete frequency-dependent SIR**:
when `0 < N`, `0 ≤ β'`, `0 < γ ≤ 1`, `freqR0 β' γ ≤ 1`, and `x₀.InSimplex N`, the infectious
count along `expFreqDiscreteSIR β' γ N x₀` is antitone (nonincreasing). -/
theorem antitone_expFreqDiscreteSIR_I_of_freqR0_le_one {N β' γ : ℝ} {x₀ : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hR0 : freqR0 β' γ ≤ 1)
    (hx₀ : x₀.InSimplex N) :
    Antitone (fun n ↦ (expFreqDiscreteSIR β' γ N x₀ n).I) := by
  simp_rw [expFreqDiscreteSIR_eq_expDensityDiscreteSIR]
  have hR0' : densityR0 (β' / N) N γ ≤ 1 := by
    rwa [densityR0_div_eq_freqR0 β' γ hN.ne']
  exact antitone_expDensityDiscreteSIR_I_of_densityR0_le_one (div_nonneg hβ hN.le) hγ0 hγ1 hR0' hx₀

end FrequencyThresholds

/-! ## 4. Quantitative One-Step Comparison Between Exponential and Euler Discrete SIR -/

section StepComparison

/-- Quantitative one-step error bounds comparing `expDensityDiscreteSIRStep βbar γ x` and
`densityDiscreteSIRStep βbar γ x` when `0 ≤ βbar`, `0 ≤ x.S`, and `0 ≤ x.I`:
the susceptible difference `exp.S - euler.S` and infectious difference `euler.I - exp.I` lie in
`[0, (βbar * x.I) ^ 2 * x.S / 2]`, while `exp.R = euler.R`. -/
theorem expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_bounds {βbar γ : ℝ} {x : SIRState}
    (hβ : 0 ≤ βbar) (hS : 0 ≤ x.S) (hI : 0 ≤ x.I) :
    let exp := expDensityDiscreteSIRStep βbar γ x
    let euler := densityDiscreteSIRStep βbar γ x
    0 ≤ exp.S - euler.S ∧ exp.S - euler.S ≤ (βbar * x.I) ^ 2 * x.S / 2 ∧
      0 ≤ euler.I - exp.I ∧ euler.I - exp.I ≤ (βbar * x.I) ^ 2 * x.S / 2 ∧
      exp.R = euler.R := by
  dsimp only
  obtain ⟨hlo, hhi⟩ := susceptible_exp_sub_linear_bounds hS (mul_nonneg hβ hI)
  have hS_eq :
      (expDensityDiscreteSIRStep βbar γ x).S - (densityDiscreteSIRStep βbar γ x).S =
        Real.exp (-(βbar * x.I)) * x.S - (1 - βbar * x.I) * x.S := by
    rw [expDensityDiscreteSIRStep_S, densityDiscreteSIRStep_S]
    ring_nf
  have hI_eq :
      (densityDiscreteSIRStep βbar γ x).I - (expDensityDiscreteSIRStep βbar γ x).I =
        (expDensityDiscreteSIRStep βbar γ x).S - (densityDiscreteSIRStep βbar γ x).S := by
    rw [densityDiscreteSIRStep_I, expDensityDiscreteSIRStep_I,
      expDensityDiscreteSIRStep_S, densityDiscreteSIRStep_S]
    ring
  have hR_eq :
      (expDensityDiscreteSIRStep βbar γ x).R = (densityDiscreteSIRStep βbar γ x).R := by
    rw [expDensityDiscreteSIRStep_R, densityDiscreteSIRStep_R, add_comm]
  rw [hS_eq]
  rw [hI_eq, hS_eq]
  exact ⟨hlo, hhi, hlo, hhi, hR_eq⟩

/-- Quantitative one-step error bounds comparing `expFreqDiscreteSIRStep β' γ N x` and
`freqDiscreteSIRStep β' γ N x` when `0 < N`, `0 ≤ β'`, `0 ≤ x.S`, and `0 ≤ x.I`:
the susceptible difference `exp.S - euler.S` and infectious difference `euler.I - exp.I` lie in
`[0, (β' * x.I / N) ^ 2 * x.S / 2]`, while `exp.R = euler.R`. -/
theorem expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_bounds {β' γ N : ℝ} {x : SIRState}
    (hN : 0 < N) (hβ : 0 ≤ β') (hS : 0 ≤ x.S) (hI : 0 ≤ x.I) :
    let exp := expFreqDiscreteSIRStep β' γ N x
    let euler := freqDiscreteSIRStep β' γ N x
    0 ≤ exp.S - euler.S ∧ exp.S - euler.S ≤ (β' * x.I / N) ^ 2 * x.S / 2 ∧
      0 ≤ euler.I - exp.I ∧ euler.I - exp.I ≤ (β' * x.I / N) ^ 2 * x.S / 2 ∧
      exp.R = euler.R := by
  dsimp only
  rw [expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep,
    freqDiscreteSIRStep_eq_densityDiscreteSIRStep,
    show β' * x.I / N = (β' / N) * x.I by ring]
  exact expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_bounds (div_nonneg hβ hN.le) hS hI

/-- Euclidean state-space norm bound comparing one step of `expDensityDiscreteSIRStep` and
`densityDiscreteSIRStep` when `0 ≤ βbar`, `0 ≤ x.S`, and `0 ≤ x.I`:
`‖toEuclid (expDensityDiscreteSIRStep βbar γ x) - toEuclid (densityDiscreteSIRStep βbar γ x)‖ ≤
(βbar * x.I) ^ 2 * x.S`. -/
theorem norm_toEuclid_expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_le
    {βbar γ : ℝ} {x : SIRState} (hβ : 0 ≤ βbar) (hS : 0 ≤ x.S) (hI : 0 ≤ x.I) :
    ‖toEuclid (expDensityDiscreteSIRStep βbar γ x) -
        toEuclid (densityDiscreteSIRStep βbar γ x)‖ ≤
      (βbar * x.I) ^ 2 * x.S := by
  obtain ⟨hS_lo, hS_hi, -, -, hR_eq⟩ :=
    expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_bounds (γ := γ) hβ hS hI
  have hI_sub :
      (expDensityDiscreteSIRStep βbar γ x).I - (densityDiscreteSIRStep βbar γ x).I =
        -((expDensityDiscreteSIRStep βbar γ x).S - (densityDiscreteSIRStep βbar γ x).S) := by
    rw [expDensityDiscreteSIRStep_I, densityDiscreteSIRStep_I,
      expDensityDiscreteSIRStep_S, densityDiscreteSIRStep_S]
    ring
  set d : ℝ := (expDensityDiscreteSIRStep βbar γ x).S - (densityDiscreteSIRStep βbar γ x).S
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [PiLp.sub_apply, toEuclid_apply_zero, toEuclid_apply_one, toEuclid_apply_two]
  rw [show (expDensityDiscreteSIRStep βbar γ x).S - (densityDiscreteSIRStep βbar γ x).S = d from
    rfl, hI_sub, hR_eq, sub_self]
  nlinarith [sq_nonneg d]

/-- Euclidean state-space norm bound comparing one step of `expFreqDiscreteSIRStep` and
`freqDiscreteSIRStep` when `0 < N`, `0 ≤ β'`, `0 ≤ x.S`, and `0 ≤ x.I`:
`‖toEuclid (expFreqDiscreteSIRStep β' γ N x) - toEuclid (freqDiscreteSIRStep β' γ N x)‖ ≤
(β' * x.I / N) ^ 2 * x.S`. -/
theorem norm_toEuclid_expFreqDiscreteSIRStep_sub_freqDiscreteSIRStep_le
    {β' γ N : ℝ} {x : SIRState} (hN : 0 < N) (hβ : 0 ≤ β') (hS : 0 ≤ x.S) (hI : 0 ≤ x.I) :
    ‖toEuclid (expFreqDiscreteSIRStep β' γ N x) -
        toEuclid (freqDiscreteSIRStep β' γ N x)‖ ≤
      (β' * x.I / N) ^ 2 * x.S := by
  rw [expFreqDiscreteSIRStep_eq_expDensityDiscreteSIRStep,
    freqDiscreteSIRStep_eq_densityDiscreteSIRStep,
    show β' * x.I / N = (β' / N) * x.I by ring]
  exact norm_toEuclid_expDensityDiscreteSIRStep_sub_densityDiscreteSIRStep_le
    (div_nonneg hβ hN.le) hS hI

end StepComparison

/-! ## 5. Measles Benchmark and Subthreshold Decay Witnesses -/

section Witnesses

/-- Section 9 measles basic reproduction number witness: `freqR0 1.5 0.12 = 12.5` and
`1 < freqR0 1.5 0.12`. -/
theorem measles_freqR0_eq : freqR0 1.5 0.12 = 12.5 ∧ 1 < freqR0 1.5 0.12 := by
  rw [freqR0_apply]
  norm_num

/-- Section 9 measles discrete initial growth witness: starting from `measlesInitState`, the
infectious population strictly increases at the first Euler step for `β' = 1.5, γ = 0.12,
N = 5000`. -/
theorem measles_discrete_initial_growth :
    measlesInitState.I < (freqDiscreteSIRStep 1.5 0.12 5000 measlesInitState).I := by
  rw [freqDiscreteSIRStep_I_gt_iff (by simp [measlesInitState_I])]
  rw [measlesInitState_S]
  norm_num

/-- **Section 9 measles continuous initial growth witness**: for the unique continuous measles
solution `(S, I, R)` on `[0, 50]` from `existsUnique_measles_continuousSIR`, there exists
`δ ∈ Ioc 0 50` such that `0 < deriv I t` for every `t ∈ Ioo 0 δ`. -/
theorem measles_continuous_initial_growth :
    ∃ S I R : ℝ → ℝ,
      ContinuousOn S (Icc 0 50) ∧ ContinuousOn I (Icc 0 50) ∧ ContinuousOn R (Icc 0 50) ∧
      S 0 = 4999 ∧ I 0 = 1 ∧ R 0 = 0 ∧
      (∀ t ∈ Icc 0 50, (⟨S t, I t, R t⟩ : SIRState).InSimplex 5000) ∧
      IsFreqContinuousSIR 1.5 0.12 5000 0 50 S I R ∧
      (∀ S' I' R' : ℝ → ℝ,
        S' 0 = 4999 → I' 0 = 1 → R' 0 = 0 →
        (∀ t ∈ Ioo 0 50, (⟨S' t, I' t, R' t⟩ : SIRState).IsNonneg) →
        IsFreqContinuousSIR 1.5 0.12 5000 0 50 S' I' R' →
        EqOn S' S (Icc 0 50) ∧ EqOn I' I (Icc 0 50) ∧ EqOn R' R (Icc 0 50)) ∧
      ∃ δ ∈ Ioc 0 50, ∀ t ∈ Ioo 0 δ, 0 < deriv I t := by
  obtain ⟨S, I, R, hSc, hIc, hRc, hS0, hI0, hR0, hsimp, hsol, huniq⟩ :=
    existsUnique_measles_continuousSIR
  refine ⟨S, I, R, hSc, hIc, hRc, hS0, hI0, hR0, hsimp, hsol, huniq, ?_⟩
  refine hsol.exists_deriv_I_pos_on_Ioo (by norm_num) (by linarith) ?_
  rw [hS0]
  norm_num

/-- Subthreshold decay witness for exponential discrete frequency-dependent SIR: with `β' = 0.06`,
`γ = 0.12`, and `N = 5000`, `freqR0 0.06 0.12 = 0.5 < 1` and the infectious sequence starting at
`measlesInitState` is antitone (nonincreasing). -/
theorem subthreshold_expFreqDiscreteSIR_witness :
    freqR0 0.06 0.12 = 0.5 ∧ freqR0 0.06 0.12 < 1 ∧
      Antitone (fun n ↦ (expFreqDiscreteSIR 0.06 0.12 5000 measlesInitState n).I) := by
  have hR0 : freqR0 0.06 0.12 = 0.5 := by
    rw [freqR0_apply]
    norm_num
  refine ⟨hR0, by linarith, ?_⟩
  exact antitone_expFreqDiscreteSIR_I_of_freqR0_le_one (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) measlesInitState_inSimplex

end Witnesses

end Papers.arxiv_2609_21904
