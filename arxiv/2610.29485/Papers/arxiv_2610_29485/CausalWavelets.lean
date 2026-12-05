module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis N. Páez-Chala, Alfred Peris,
   "Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
   Transitions", arXiv:2610.29485, https://arxiv.org/abs/2610.29485. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.ATrous
public import PaperLib.Analysis.WaveletMRA.DiscreteHaar.MODWT
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Haar MODWT, Causal *À Trous* Operator, and Local Band Energies (Sections 4.1–4.3)

Formalization under standard Lean axioms of Sections 4.1–4.3 of Dennis N. Páez-Chala and Alfred
Peris, *"Frequency Structure of AMM Liquidity Pools: A Multiresolution Analysis of Regime
Transitions"* (`arXiv:2610.29485`):

1. **Periodic Haar MODWT and Energy Conservation (Section 4.1)**: un-decimated scaling and
   detail filters (`modwtScalingFilter`, `modwtDetailFilter`), circularly indexed multi-scale
   coefficients (`modwtApproxCoeff`, `modwtDetailCoeff`), explicit step recurrences, scale-wise and
   total energy conservation (`modwt_energy_conservation`), and exact pointwise reconstruction
   (`modwt_exact_reconstruction`).
2. **Causal Haar *À Trous* Operator and Transient Signal (Section 4.2)**: non-decimated
   backward-looking approximation and detail operators (`atrousApprox`, `atrousDetail`), two-scale
   dyadic recurrences (`atrousApprox_step_of_le`, `atrousDetail_step_of_le`), exact causal
   reconstruction (`atrous_exact_reconstruction`), strict causal support (`atrous_causal_support`),
   interior coincidence with periodic MODWT (`atrous_eq_modwt_interior`), and the damped-cosine
   transient test signal (`transientTestSignal`, `transientSampledSeries`).
3. **Local Scale and Band Energies (Section 4.3)**: causal rolling windows
   (`causalEnergyWindow`), local scale energies (`localScaleEnergy`), local band energies
   (`localBandEnergy`), and sample wavelet variance estimators (`waveletVarianceEstimator`), with
   nonnegativity, disjoint union additivity, band monotonicity, and causal receptive-field
   invariance (`localBandEnergy_causal`).

## Main declarations

- `Papers.arxiv_2610_29485.modwtScalingFilter`, `Papers.arxiv_2610_29485.modwtDetailFilter`,
  `Papers.arxiv_2610_29485.modwtApproxCoeff`, `Papers.arxiv_2610_29485.modwtDetailCoeff`,
  `Papers.arxiv_2610_29485.modwtApproxCoeff_step`,
  `Papers.arxiv_2610_29485.modwtDetailCoeff_step`,
  `Papers.arxiv_2610_29485.modwt_energy_conservation`,
  `Papers.arxiv_2610_29485.modwt_exact_reconstruction`.
- `Papers.arxiv_2610_29485.atrousApprox`, `Papers.arxiv_2610_29485.atrousDetail`,
  `Papers.arxiv_2610_29485.atrousApprox_step_of_le`,
  `Papers.arxiv_2610_29485.atrousDetail_step_of_le`,
  `Papers.arxiv_2610_29485.atrous_exact_reconstruction`,
  `Papers.arxiv_2610_29485.atrous_causal_support`,
  `Papers.arxiv_2610_29485.atrous_eq_modwt_interior`,
  `Papers.arxiv_2610_29485.transientTestSignal`,
  `Papers.arxiv_2610_29485.transientSampledSeries`.
- `Papers.arxiv_2610_29485.causalEnergyWindow`, `Papers.arxiv_2610_29485.localScaleEnergy`,
  `Papers.arxiv_2610_29485.localBandEnergy`,
  `Papers.arxiv_2610_29485.waveletVarianceEstimator`,
  `Papers.arxiv_2610_29485.localScaleEnergy_nonneg`,
  `Papers.arxiv_2610_29485.localBandEnergy_nonneg`,
  `Papers.arxiv_2610_29485.localBandEnergy_union_disjoint`,
  `Papers.arxiv_2610_29485.localBandEnergy_mono`,
  `Papers.arxiv_2610_29485.localBandEnergy_causal`.

## Source correspondence

- `AMM_MRA.tex`:
  - Section 4.1:
    `modwtScalingFilter`, `modwtDetailFilter`, `modwtApproxCoeff`, `modwtDetailCoeff`,
    `modwtApproxCoeff_step`, `modwtDetailCoeff_step`, `modwt_energy_conservation`,
    `modwt_exact_reconstruction`.
  - Section 4.2: `atrousApprox`, `atrousDetail`, `atrousApprox_step_of_le`,
    `atrousDetail_step_of_le`, `atrous_exact_reconstruction`, `atrous_causal_support`,
    `atrous_eq_modwt_interior`, `transientTestSignal`, `transientSampledSeries`.
  - Section 4.3: `causalEnergyWindow`,
    `localScaleEnergy`, `localBandEnergy`, `waveletVarianceEstimator`, `localScaleEnergy_nonneg`,
    `localBandEnergy_nonneg`, `localBandEnergy_union_disjoint`, `localBandEnergy_mono`,
    `localBandEnergy_causal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_29485

/-! ### 1. Periodic Haar MODWT and Energy Conservation (Section 4.1) -/

/-- The 2-tap Haar MODWT scaling filter `h = (1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def modwtScalingFilter : Fin 2 → ℝ := Analysis.modwtScalingFilter

/-- Definitional equation for `modwtScalingFilter`. -/
theorem modwtScalingFilter_def : modwtScalingFilter = Analysis.modwtScalingFilter := by rfl

/-- Explicit 2-tuple form of `modwtScalingFilter`. -/
theorem modwtScalingFilter_eq_vec : modwtScalingFilter = ![1 / 2, 1 / 2] :=
  Analysis.modwtScalingFilter_def

/-- Evaluation of `modwtScalingFilter` at index `0`. -/
@[simp] theorem modwtScalingFilter_zero : modwtScalingFilter 0 = 1 / 2 :=
  Analysis.modwtScalingFilter_zero

/-- Evaluation of `modwtScalingFilter` at index `1`. -/
@[simp] theorem modwtScalingFilter_one : modwtScalingFilter 1 = 1 / 2 :=
  Analysis.modwtScalingFilter_one

/-- The 2-tap Haar MODWT detail filter `g = (1 / 2, -1 / 2)` on `Fin 2`. -/
noncomputable def modwtDetailFilter : Fin 2 → ℝ := Analysis.modwtDetailFilter

/-- Definitional equation for `modwtDetailFilter`. -/
theorem modwtDetailFilter_def : modwtDetailFilter = Analysis.modwtDetailFilter := by rfl

/-- Explicit 2-tuple form of `modwtDetailFilter`. -/
theorem modwtDetailFilter_eq_vec : modwtDetailFilter = ![1 / 2, -1 / 2] :=
  Analysis.modwtDetailFilter_def

/-- Evaluation of `modwtDetailFilter` at index `0`. -/
@[simp] theorem modwtDetailFilter_zero : modwtDetailFilter 0 = 1 / 2 :=
  Analysis.modwtDetailFilter_zero

/-- Evaluation of `modwtDetailFilter` at index `1`. -/
@[simp] theorem modwtDetailFilter_one : modwtDetailFilter 1 = -1 / 2 :=
  Analysis.modwtDetailFilter_one

/-- The coefficients of `modwtScalingFilter` sum to `1`. -/
theorem modwtScalingFilter_sum : ∑ i : Fin 2, modwtScalingFilter i = 1 :=
  Analysis.sum_modwtScalingFilter

/-- The coefficients of `modwtDetailFilter` sum to `0`. -/
theorem modwtDetailFilter_sum : ∑ i : Fin 2, modwtDetailFilter i = 0 :=
  Analysis.sum_modwtDetailFilter

/-- The squared coefficients of `modwtScalingFilter` sum to `1 / 2`. -/
theorem modwtScalingFilter_sum_sq : ∑ i : Fin 2, modwtScalingFilter i ^ 2 = 1 / 2 :=
  Analysis.sum_sq_modwtScalingFilter

/-- The squared coefficients of `modwtDetailFilter` sum to `1 / 2`. -/
theorem modwtDetailFilter_sum_sq : ∑ i : Fin 2, modwtDetailFilter i ^ 2 = 1 / 2 :=
  Analysis.sum_sq_modwtDetailFilter

/-- The Haar MODWT scaling and detail filters are orthogonal on `Fin 2`. -/
theorem modwtScalingFilter_dot_detail :
    ∑ i : Fin 2, modwtScalingFilter i * modwtDetailFilter i = 0 :=
  Analysis.dot_modwtScalingFilter_modwtDetailFilter

/-- Level-`j` periodic Haar MODWT approximation coefficient `A_{j,n}` of `f : Fin N → ℝ`
at time index `n : Fin N`. -/
noncomputable def modwtApproxCoeff {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) : ℝ :=
  Analysis.modwtApprox f j n

/-- Definitional equation for `modwtApproxCoeff`. -/
theorem modwtApproxCoeff_def {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApproxCoeff f j n = Analysis.modwtApprox f j n := by rfl

/-- At level `0`, `modwtApproxCoeff f 0 n` equals `f n`. -/
@[simp] theorem modwtApproxCoeff_zero {N : ℕ} (f : Fin N → ℝ) (n : Fin N) :
    modwtApproxCoeff f 0 n = f n := by rfl

/-- Recursive step relation for `modwtApproxCoeff` at level `j + 1`. -/
@[simp] theorem modwtApproxCoeff_succ {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtApproxCoeff f (j + 1) n =
      (modwtApproxCoeff f j n +
        modwtApproxCoeff f j (Analysis.circShiftNegPerm N (2 ^ j) n)) / 2 := by rfl

/-- Level-`j` periodic Haar MODWT detail coefficient `D_{j,n}` of `f : Fin N → ℝ`
at time index `n : Fin N`. -/
noncomputable def modwtDetailCoeff {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) : ℝ :=
  Analysis.modwtDetail f j n

/-- Definitional equation for `modwtDetailCoeff`. -/
theorem modwtDetailCoeff_def {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtDetailCoeff f j n = Analysis.modwtDetail f j n := by rfl

/-- At level `0`, `modwtDetailCoeff f 0 n` equals `0`. -/
@[simp] theorem modwtDetailCoeff_zero {N : ℕ} (f : Fin N → ℝ) (n : Fin N) :
    modwtDetailCoeff f 0 n = 0 := by rfl

/-- Recursive step relation for `modwtDetailCoeff` at level `j + 1`. -/
@[simp] theorem modwtDetailCoeff_succ {N : ℕ} (f : Fin N → ℝ) (j : ℕ) (n : Fin N) :
    modwtDetailCoeff f (j + 1) n =
      (modwtApproxCoeff f j n -
        modwtApproxCoeff f j (Analysis.circShiftNegPerm N (2 ^ j) n)) / 2 := by rfl

private lemma circShiftNegPerm_eq_sub {N : ℕ} [NeZero N] (h : ℕ) (n : Fin N) :
    Analysis.circShiftNegPerm N h n = n - Fin.ofNat N h := by
  ext
  rw [Analysis.circShiftNegPerm_apply_val, Fin.val_sub, Fin.val_ofNat, add_comm]

/-- Explicit step recurrence for `modwtApproxCoeff` at any scale `j ≥ 1` using circular shift
by `2 ^ (j - 1)` modulo `N`. -/
theorem modwtApproxCoeff_step {N : ℕ} (f : Fin N → ℝ) {j : ℕ} (hj : 1 ≤ j) (n : Fin N) :
    modwtApproxCoeff f j n =
      (modwtApproxCoeff f (j - 1) n +
        modwtApproxCoeff f (j - 1) (Analysis.circShiftNegPerm N (2 ^ (j - 1)) n)) / 2 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, modwtApproxCoeff_succ]

/-- Explicit step recurrence for `modwtApproxCoeff` at any scale `j ≥ 1` written with
modular subtraction `n - Fin.ofNat N (2 ^ (j - 1))`. -/
theorem modwtApproxCoeff_step_sub {N : ℕ} [NeZero N] (f : Fin N → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (n : Fin N) :
    modwtApproxCoeff f j n =
      (modwtApproxCoeff f (j - 1) n +
        modwtApproxCoeff f (j - 1) (n - Fin.ofNat N (2 ^ (j - 1)))) / 2 := by
  rw [modwtApproxCoeff_step f hj n, circShiftNegPerm_eq_sub]

/-- Explicit step recurrence for `modwtDetailCoeff` at any scale `j ≥ 1` using circular shift
by `2 ^ (j - 1)` modulo `N`. -/
theorem modwtDetailCoeff_step {N : ℕ} (f : Fin N → ℝ) {j : ℕ} (hj : 1 ≤ j) (n : Fin N) :
    modwtDetailCoeff f j n =
      (modwtApproxCoeff f (j - 1) n -
        modwtApproxCoeff f (j - 1) (Analysis.circShiftNegPerm N (2 ^ (j - 1)) n)) / 2 := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, modwtDetailCoeff_succ]

/-- Explicit step recurrence for `modwtDetailCoeff` at any scale `j ≥ 1` written with
modular subtraction `n - Fin.ofNat N (2 ^ (j - 1))`. -/
theorem modwtDetailCoeff_step_sub {N : ℕ} [NeZero N] (f : Fin N → ℝ) {j : ℕ} (hj : 1 ≤ j)
    (n : Fin N) :
    modwtDetailCoeff f j n =
      (modwtApproxCoeff f (j - 1) n -
        modwtApproxCoeff f (j - 1) (n - Fin.ofNat N (2 ^ (j - 1)))) / 2 := by
  rw [modwtDetailCoeff_step f hj n, circShiftNegPerm_eq_sub]

/-- One-step periodic Haar MODWT energy conservation between levels `j` and `j + 1`. -/
theorem modwt_step_energy_conservation {N : ℕ} (f : Fin N → ℝ) (j : ℕ) :
    ∑ n : Fin N, modwtApproxCoeff f (j + 1) n ^ 2 +
        ∑ n : Fin N, modwtDetailCoeff f (j + 1) n ^ 2 =
      ∑ n : Fin N, modwtApproxCoeff f j n ^ 2 :=
  Analysis.modwt_step_energy_conservation f j

/-- Periodic Haar MODWT energy conservation: for every `N : ℕ`, `f : Fin N → ℝ`, and `J ≥ 1`,
the total signal energy equals the sum of scale-`j` detail energies for `1 ≤ j ≤ J` plus the
level-`J` approximation energy. -/
theorem modwt_energy_conservation {N : ℕ} (f : Fin N → ℝ) (J : ℕ) (hJ : 1 ≤ J) :
    ∑ n : Fin N, f n ^ 2 =
      ∑ j ∈ Finset.Icc 1 J, (∑ n : Fin N, modwtDetailCoeff f j n ^ 2) +
        ∑ n : Fin N, modwtApproxCoeff f J n ^ 2 := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  exact Analysis.modwt_energy_conservation f (J' + 1)

/-- Exact pointwise reconstruction for the periodic Haar MODWT at every index `n : Fin N`. -/
theorem modwt_exact_reconstruction {N : ℕ} (f : Fin N → ℝ) (J : ℕ) (n : Fin N) :
    f n = modwtApproxCoeff f J n + ∑ j ∈ Finset.Icc 1 J, modwtDetailCoeff f j n :=
  Analysis.modwt_reconstruction f J n

/-! ### 2. Causal Haar *À Trous* Operator and Transient Test Signal (Section 4.2) -/

/-- Causal Haar *à trous* approximation `A_j(t)` of a discrete-time series `x : ℕ → ℝ`,
averaging the `2 ^ j` causal observations `x (t - k)` for `0 ≤ k < 2 ^ j`. -/
noncomputable def atrousApprox (x : ℕ → ℝ) (j t : ℕ) : ℝ :=
  Analysis.atrousApprox x j t

/-- Definitional equation for `atrousApprox`. -/
theorem atrousApprox_def (x : ℕ → ℝ) (j t : ℕ) :
    atrousApprox x j t = Analysis.atrousApprox x j t := by rfl

/-- Explicit moving-average sum formula for `atrousApprox`. -/
theorem atrousApprox_eq_sum (x : ℕ → ℝ) (j t : ℕ) :
    atrousApprox x j t = (∑ k ∈ Finset.range (2 ^ j), x (t - k)) / (2 ^ j : ℝ) :=
  Analysis.atrousApprox_def x j t

/-- At scale `0`, `atrousApprox x 0 t` recovers `x t`. -/
@[simp] theorem atrousApprox_zero (x : ℕ → ℝ) (t : ℕ) : atrousApprox x 0 t = x t :=
  Analysis.atrousApprox_zero x t

/-- On any constant series `fun _ ↦ c`, `atrousApprox` evaluates to `c`. -/
@[simp] theorem atrousApprox_const (c : ℝ) (j t : ℕ) :
    atrousApprox (fun _ ↦ c) j t = c :=
  Analysis.atrousApprox_const c j t

/-- Causal Haar *à trous* detail `D_j(t) = A_{j - 1}(t) - A_j(t)` of a discrete-time series
`x : ℕ → ℝ`. -/
noncomputable def atrousDetail (x : ℕ → ℝ) (j t : ℕ) : ℝ :=
  Analysis.atrousDetail x j t

/-- Definitional equation for `atrousDetail`. -/
theorem atrousDetail_def (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail x j t = Analysis.atrousDetail x j t := by rfl

/-- Inter-scale difference formula for `atrousDetail`. -/
theorem atrousDetail_eq_sub (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail x j t = atrousApprox x (j - 1) t - atrousApprox x j t :=
  Analysis.atrousDetail_def x j t

/-- At scale `0`, `atrousDetail x 0 t` vanishes identically. -/
@[simp] theorem atrousDetail_zero (x : ℕ → ℝ) (t : ℕ) : atrousDetail x 0 t = 0 :=
  Analysis.atrousDetail_zero x t

/-- On any constant series `fun _ ↦ c`, `atrousDetail` vanishes identically. -/
@[simp] theorem atrousDetail_const (c : ℝ) (j t : ℕ) :
    atrousDetail (fun _ ↦ c) j t = 0 :=
  Analysis.atrousDetail_const c j t

/-- Step relation for `atrousDetail` at scale `j + 1`. -/
@[simp] theorem atrousDetail_succ (x : ℕ → ℝ) (j t : ℕ) :
    atrousDetail x (j + 1) t = atrousApprox x j t - atrousApprox x (j + 1) t :=
  Analysis.atrousDetail_succ x j t

/-- Two-scale dyadic average recurrence for `atrousApprox`: when `2 ^ (j + 1) ≤ t`,
`atrousApprox x (j + 1) t` equals the midpoint of `atrousApprox x j t` and
`atrousApprox x j (t - 2 ^ j)`. -/
theorem atrousApprox_step_of_le (x : ℕ → ℝ) (j t : ℕ) (ht : 2 ^ (j + 1) ≤ t) :
    atrousApprox x (j + 1) t =
      (atrousApprox x j t + atrousApprox x j (t - 2 ^ j)) / 2 :=
  Analysis.atrousApprox_succ_eq_avg x j t ht

/-- Two-scale dyadic half-difference recurrence for `atrousDetail`: when `2 ^ (j + 1) ≤ t`,
`atrousDetail x (j + 1) t` equals `(atrousApprox x j t - atrousApprox x j (t - 2 ^ j)) / 2`. -/
theorem atrousDetail_step_of_le (x : ℕ → ℝ) (j t : ℕ) (ht : 2 ^ (j + 1) ≤ t) :
    atrousDetail x (j + 1) t =
      (atrousApprox x j t - atrousApprox x j (t - 2 ^ j)) / 2 :=
  Analysis.atrousDetail_succ_eq_half_diff x j t ht

/-- Explicit interior causal reconstruction for `2 ^ J ≤ t`: `x t` equals the causal window
average `(∑ s ∈ Finset.Icc (t + 1 - 2 ^ J) t, x s) / (2 ^ J : ℝ)` plus the sum of detail
coefficients across scales `1 ≤ j ≤ J`. -/
theorem atrous_exact_reconstruction_of_le (x : ℕ → ℝ) (J t : ℕ) (ht : 2 ^ J ≤ t) :
    x t = (∑ s ∈ Finset.Icc (t + 1 - 2 ^ J) t, x s) / (2 ^ J : ℝ) +
      ∑ j ∈ Finset.Icc 1 J, atrousDetail x j t :=
  Analysis.atrous_exact_reconstruction_of_le x J t ht

/-- Exact pointwise causal reconstruction for the `J`-level Haar *à trous* operator:
for every `x : ℕ → ℝ`, `J ≥ 1`, and `t ≥ 2 ^ J`,
`x t = atrousApprox x J t + ∑ j ∈ Finset.Icc 1 J, atrousDetail x j t`. -/
theorem atrous_exact_reconstruction (x : ℕ → ℝ) (J t : ℕ) (hJ : 1 ≤ J) (ht : 2 ^ J ≤ t) :
    x t = atrousApprox x J t + ∑ j ∈ Finset.Icc 1 J, atrousDetail x j t := by
  obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
  rw [atrous_exact_reconstruction_of_le x (J' + 1) t ht, atrousApprox_def,
    Analysis.atrousApprox_eq_sum_Icc x (J' + 1) t ht]

/-- Strict causality of the Haar *à trous* operator: if `2 ^ J ≤ t` and `x` agrees with `y` on
the causal support `Finset.Icc (t + 1 - 2 ^ J) t`, then `atrousApprox x J t = atrousApprox y J t`
and `atrousDetail x j t = atrousDetail y j t` for every `j ∈ Finset.Icc 1 J`. -/
theorem atrous_causal_support {x y : ℕ → ℝ} {J t : ℕ} (ht : 2 ^ J ≤ t)
    (h : ∀ s ∈ Finset.Icc (t + 1 - 2 ^ J) t, x s = y s) :
    atrousApprox x J t = atrousApprox y J t ∧
      ∀ j ∈ Finset.Icc 1 J, atrousDetail x j t = atrousDetail y j t := by
  refine ⟨Analysis.atrousApprox_congr_window ht h, fun j hj ↦ ?_⟩
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjJ⟩
  have hpow : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hjJ
  refine Analysis.atrousDetail_congr_window hj1 (hpow.trans ht) fun s hs ↦ ?_
  rw [Finset.mem_Icc] at hs
  exact h s (Finset.mem_Icc.mpr (by omega))

/-- Interior coincidence between causal Haar *à trous* coefficients and periodic Haar MODWT
coefficients: for a 1-based signal `f : Fin N → ℝ` (`x (n + 1) = f n`), away from the initial
boundary (`2 ^ J < t` and `t ≤ N`), `atrousApprox x j t` and `atrousDetail x j t` coincide with
`modwtApproxCoeff f j ⟨t - 1, _⟩` and `modwtDetailCoeff f j ⟨t - 1, _⟩` for all `j ≤ J`. -/
theorem atrous_eq_modwt_interior {N : ℕ} (f : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ n : Fin N, x ((n : ℕ) + 1) = f n) {J j t : ℕ}
    (hj : j ≤ J) (htJ : 2 ^ J < t) (htN : t ≤ N) :
    atrousApprox x j t =
        modwtApproxCoeff f j ⟨t - 1, by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega⟩ ∧
      atrousDetail x j t =
        modwtDetailCoeff f j ⟨t - 1, by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega⟩ :=
  ⟨Analysis.atrousApprox_eq_modwtApprox_oneBased f x hx hj htJ.le htN,
   Analysis.atrousDetail_eq_modwtDetail_oneBased f x hx hj htJ.le htN⟩

/-- Transient test signal `f(t) = 20 * t ^ 2 * (1 - t) ^ 4 * cos (12 * π * t)` on `[0, 1]`. -/
noncomputable def transientTestSignal (t : ℝ) : ℝ :=
  20 * t ^ 2 * (1 - t) ^ 4 * Real.cos (12 * Real.pi * t)

/-- Definitional equation for `transientTestSignal`. -/
theorem transientTestSignal_def (t : ℝ) :
    transientTestSignal t = 20 * t ^ 2 * (1 - t) ^ 4 * Real.cos (12 * Real.pi * t) := by rfl

/-- Endpoint evaluation of `transientTestSignal` at `t = 0`. -/
@[simp] theorem transientTestSignal_zero : transientTestSignal 0 = 0 := by
  simp [transientTestSignal_def]

/-- Endpoint evaluation of `transientTestSignal` at `t = 1`. -/
@[simp] theorem transientTestSignal_one : transientTestSignal 1 = 0 := by
  simp [transientTestSignal_def]

/-- Midpoint evaluation `transientTestSignal (1 / 2) = 5 / 16`. -/
theorem transientTestSignal_half : transientTestSignal (1 / 2) = 5 / 16 := by
  rw [transientTestSignal_def]
  have harg : 12 * Real.pi * (1 / 2 : ℝ) = ((3 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [harg, Real.cos_nat_mul_two_pi]
  norm_num

/-- Uniformly sampled discrete series of `transientTestSignal` at grid size `N` and index `t`. -/
noncomputable def transientSampledSeries (N t : ℕ) : ℝ :=
  transientTestSignal ((t : ℝ) / (N : ℝ))

/-- Definitional equation for `transientSampledSeries`. -/
theorem transientSampledSeries_def (N t : ℕ) :
    transientSampledSeries N t = transientTestSignal ((t : ℝ) / (N : ℝ)) := by rfl

/-- Evaluation of `transientSampledSeries` at `t = 0`. -/
@[simp] theorem transientSampledSeries_zero (N : ℕ) : transientSampledSeries N 0 = 0 := by
  simp [transientSampledSeries_def]

/-- Evaluation of `transientSampledSeries` at `t = N` for `0 < N`. -/
@[simp] theorem transientSampledSeries_self {N : ℕ} (hN : 0 < N) :
    transientSampledSeries N N = 0 := by
  rw [transientSampledSeries_def, div_self (Nat.cast_ne_zero.mpr hN.ne'), transientTestSignal_one]

/-! ### 3. Local Scale and Band Energies (Section 4.3) -/

/-- Causal rolling window `I_t = {t - w + 1, ..., t}` of width `w` ending at time `t`. -/
def causalEnergyWindow (w t : ℕ) : Finset ℕ := Analysis.atrousCausalWindow w t

/-- Definitional equation for `causalEnergyWindow`. -/
theorem causalEnergyWindow_def (w t : ℕ) :
    causalEnergyWindow w t = Analysis.atrousCausalWindow w t := by rfl

/-- Closed integer interval representation `Finset.Icc (t + 1 - w) t` of `causalEnergyWindow`. -/
theorem causalEnergyWindow_eq_Icc (w t : ℕ) :
    causalEnergyWindow w t = Finset.Icc (t + 1 - w) t :=
  Analysis.atrousCausalWindow_def w t

/-- Membership characterization for `causalEnergyWindow w t`. -/
@[simp] theorem mem_causalEnergyWindow {w t s : ℕ} :
    s ∈ causalEnergyWindow w t ↔ t + 1 - w ≤ s ∧ s ≤ t :=
  Analysis.mem_atrousCausalWindow

/-- A causal energy window of width `0` is empty. -/
@[simp] theorem causalEnergyWindow_zero (t : ℕ) : causalEnergyWindow 0 t = ∅ :=
  Analysis.atrousCausalWindow_zero t

/-- A causal energy window of width `1` at time `t` is `{t}`. -/
@[simp] theorem causalEnergyWindow_one (t : ℕ) : causalEnergyWindow 1 t = {t} :=
  Analysis.atrousCausalWindow_one t

/-- Cardinality of `causalEnergyWindow w t` when `w ≤ t`. -/
@[simp] theorem card_causalEnergyWindow {w t : ℕ} (hw : w ≤ t) :
    (causalEnergyWindow w t).card = w :=
  Analysis.card_atrousCausalWindow hw

/-- Local energy `E_j(t) = ∑ s ∈ I_t, (D_j x)_s ^ 2` at scale `j`, window width `w`, and
time `t`. -/
noncomputable def localScaleEnergy (x : ℕ → ℝ) (j w t : ℕ) : ℝ :=
  Analysis.atrousScaleEnergy x j w t

/-- Definitional equation for `localScaleEnergy`. -/
theorem localScaleEnergy_def (x : ℕ → ℝ) (j w t : ℕ) :
    localScaleEnergy x j w t = Analysis.atrousScaleEnergy x j w t := by rfl

/-- Window-sum formula for `localScaleEnergy`. -/
theorem localScaleEnergy_eq_sum (x : ℕ → ℝ) (j w t : ℕ) :
    localScaleEnergy x j w t = ∑ s ∈ causalEnergyWindow w t, atrousDetail x j s ^ 2 :=
  Analysis.atrousScaleEnergy_def x j w t

/-- At scale `0`, `localScaleEnergy` vanishes identically. -/
@[simp] theorem localScaleEnergy_zero_scale (x : ℕ → ℝ) (w t : ℕ) :
    localScaleEnergy x 0 w t = 0 :=
  Analysis.atrousScaleEnergy_zero_scale x w t

/-- Over a window of width `0`, `localScaleEnergy` vanishes identically. -/
@[simp] theorem localScaleEnergy_zero_window (x : ℕ → ℝ) (j t : ℕ) :
    localScaleEnergy x j 0 t = 0 :=
  Analysis.atrousScaleEnergy_zero_window x j t

/-- Over a window of width `1`, `localScaleEnergy x j 1 t` reduces to `atrousDetail x j t ^ 2`. -/
@[simp] theorem localScaleEnergy_one_window (x : ℕ → ℝ) (j t : ℕ) :
    localScaleEnergy x j 1 t = atrousDetail x j t ^ 2 :=
  Analysis.atrousScaleEnergy_one_window x j t

/-- On any constant series `fun _ ↦ c`, `localScaleEnergy` vanishes identically. -/
@[simp] theorem localScaleEnergy_const (c : ℝ) (j w t : ℕ) :
    localScaleEnergy (fun _ ↦ c) j w t = 0 :=
  Analysis.atrousScaleEnergy_const c j w t

/-- Local band energy `E_B(t) = ∑ j ∈ B, E_j(t)` over scale band `B`, window width `w`, and
time `t`. -/
noncomputable def localBandEnergy (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) : ℝ :=
  Analysis.atrousBandEnergy x B w t

/-- Definitional equation for `localBandEnergy`. -/
theorem localBandEnergy_def (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    localBandEnergy x B w t = Analysis.atrousBandEnergy x B w t := by rfl

/-- Scale-sum formula for `localBandEnergy`. -/
theorem localBandEnergy_eq_sum (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    localBandEnergy x B w t = ∑ j ∈ B, localScaleEnergy x j w t :=
  Analysis.atrousBandEnergy_def x B w t

/-- Over an empty scale band `∅`, `localBandEnergy` vanishes identically. -/
@[simp] theorem localBandEnergy_empty (x : ℕ → ℝ) (w t : ℕ) :
    localBandEnergy x ∅ w t = 0 :=
  Analysis.atrousBandEnergy_empty x w t

/-- On a singleton scale band `{j}`, `localBandEnergy` reduces to `localScaleEnergy`. -/
@[simp] theorem localBandEnergy_singleton (x : ℕ → ℝ) (j w t : ℕ) :
    localBandEnergy x {j} w t = localScaleEnergy x j w t :=
  Analysis.atrousBandEnergy_singleton x j w t

/-- Over a window of width `0`, `localBandEnergy` vanishes identically. -/
@[simp] theorem localBandEnergy_zero_window (x : ℕ → ℝ) (B : Finset ℕ) (t : ℕ) :
    localBandEnergy x B 0 t = 0 :=
  Analysis.atrousBandEnergy_zero_window x B t

/-- On any constant series `fun _ ↦ c`, `localBandEnergy` vanishes identically. -/
@[simp] theorem localBandEnergy_const (c : ℝ) (B : Finset ℕ) (w t : ℕ) :
    localBandEnergy (fun _ ↦ c) B w t = 0 :=
  Analysis.atrousBandEnergy_const c B w t

/-- Sample wavelet variance estimator `(1 / w) * E_j(t)` at scale `j`, window width `w`, and
time `t`. -/
noncomputable def waveletVarianceEstimator (x : ℕ → ℝ) (j w t : ℕ) : ℝ :=
  Analysis.atrousWaveletVariance x j w t

/-- Definitional equation for `waveletVarianceEstimator`. -/
theorem waveletVarianceEstimator_def (x : ℕ → ℝ) (j w t : ℕ) :
    waveletVarianceEstimator x j w t = Analysis.atrousWaveletVariance x j w t := by rfl

/-- Quotient formula `localScaleEnergy x j w t / w` for `waveletVarianceEstimator`. -/
theorem waveletVarianceEstimator_eq_div (x : ℕ → ℝ) (j w t : ℕ) :
    waveletVarianceEstimator x j w t = localScaleEnergy x j w t / (w : ℝ) :=
  Analysis.atrousWaveletVariance_def x j w t

/-- At scale `0`, `waveletVarianceEstimator` vanishes identically. -/
@[simp] theorem waveletVarianceEstimator_zero_scale (x : ℕ → ℝ) (w t : ℕ) :
    waveletVarianceEstimator x 0 w t = 0 :=
  Analysis.atrousWaveletVariance_zero_scale x w t

/-- Over a window of width `0`, `waveletVarianceEstimator` vanishes identically. -/
@[simp] theorem waveletVarianceEstimator_zero_window (x : ℕ → ℝ) (j t : ℕ) :
    waveletVarianceEstimator x j 0 t = 0 :=
  Analysis.atrousWaveletVariance_zero_window x j t

/-- Over a window of width `1`, `waveletVarianceEstimator x j 1 t` equals
`atrousDetail x j t ^ 2`. -/
@[simp] theorem waveletVarianceEstimator_one_window (x : ℕ → ℝ) (j t : ℕ) :
    waveletVarianceEstimator x j 1 t = atrousDetail x j t ^ 2 :=
  Analysis.atrousWaveletVariance_one_window x j t

/-- On any constant series `fun _ ↦ c`, `waveletVarianceEstimator` vanishes identically. -/
@[simp] theorem waveletVarianceEstimator_const (c : ℝ) (j w t : ℕ) :
    waveletVarianceEstimator (fun _ ↦ c) j w t = 0 :=
  Analysis.atrousWaveletVariance_const c j w t

/-- Nonnegativity of `waveletVarianceEstimator`. -/
theorem waveletVarianceEstimator_nonneg (x : ℕ → ℝ) (j w t : ℕ) :
    0 ≤ waveletVarianceEstimator x j w t :=
  Analysis.atrousWaveletVariance_nonneg x j w t

/-- Nonnegativity of `localScaleEnergy`. -/
theorem localScaleEnergy_nonneg (x : ℕ → ℝ) (j w t : ℕ) :
    0 ≤ localScaleEnergy x j w t :=
  Analysis.atrousScaleEnergy_nonneg x j w t

/-- Nonnegativity of `localBandEnergy`. -/
theorem localBandEnergy_nonneg (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    0 ≤ localBandEnergy x B w t :=
  Analysis.atrousBandEnergy_nonneg x B w t

/-- Finite additivity of `localBandEnergy` over disjoint scale bands `B₁` and `B₂`. -/
theorem localBandEnergy_union_disjoint (x : ℕ → ℝ) {B₁ B₂ : Finset ℕ}
    (h : Disjoint B₁ B₂) (w t : ℕ) :
    localBandEnergy x (B₁ ∪ B₂) w t =
      localBandEnergy x B₁ w t + localBandEnergy x B₂ w t :=
  Analysis.atrousBandEnergy_union_disjoint x h w t

/-- Monotonicity of `localBandEnergy` with respect to scale band inclusion `B₁ ⊆ B₂`. -/
theorem localBandEnergy_mono (x : ℕ → ℝ) {B₁ B₂ : Finset ℕ} (h : B₁ ⊆ B₂) (w t : ℕ) :
    localBandEnergy x B₁ w t ≤ localBandEnergy x B₂ w t :=
  Analysis.atrousBandEnergy_mono x h w t

/-- Exchange of summation order for `localBandEnergy`. -/
theorem localBandEnergy_eq_sum_window (x : ℕ → ℝ) (B : Finset ℕ) (w t : ℕ) :
    localBandEnergy x B w t =
      ∑ s ∈ causalEnergyWindow w t, ∑ j ∈ B, atrousDetail x j s ^ 2 :=
  Analysis.atrousBandEnergy_eq_sum_window x B w t

/-- Strict causality of `localScaleEnergy`: `localScaleEnergy x j w t` depends only on the
observations of `x` in `Finset.Icc (t + 2 - w - 2 ^ j) t`. -/
theorem localScaleEnergy_causal {x y : ℕ → ℝ} {j w t : ℕ}
    (h : ∀ s ∈ Finset.Icc (t + 2 - w - 2 ^ j) t, x s = y s) :
    localScaleEnergy x j w t = localScaleEnergy y j w t :=
  Analysis.atrousScaleEnergy_congr_window h

/-- Strict causality of `localBandEnergy`: if `j ≤ J` for all `j ∈ B`, then
`localBandEnergy x B w t` depends only on the observations of `x` in
`Finset.Icc (t + 2 - w - 2 ^ J) t`. -/
theorem localBandEnergy_causal {x y : ℕ → ℝ} {B : Finset ℕ} {J w t : ℕ}
    (hB : ∀ j ∈ B, j ≤ J)
    (h : ∀ s ∈ Finset.Icc (t + 2 - w - 2 ^ J) t, x s = y s) :
    localBandEnergy x B w t = localBandEnergy y B w t :=
  Analysis.atrousBandEnergy_congr_window hB h

end Papers.arxiv_2610_29485
