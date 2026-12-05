module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Adil, Pranavkumar Pathak, Salman
   A. Alqahtani, "Secrecy Outage Analysis over Correlated Composite Generalized-Gamma Fading
   Channels", arXiv:2608.29414 (v1), https://arxiv.org/abs/2608.29414. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Moments.Determinacy

/-!
# Correlated Bivariate Gamma Distribution and Mixture Weights

This module formalizes the correlated bivariate Gamma shadow pair `(Y_B, Y_E)` with marginal shape
parameters `k_B, k_E > 0`, scale parameters `θ_B, θ_E > 0`, and correlation parameter
`ρ ∈ [0, 1)` used in Section 2 (`eq:shadowing_model`) and Section 4 (`eq:corrected_weights`,
`eq:weights_normalization`) of `arXiv:2608.29414v1`.

## Main declarations

- `Papers.«arxiv-2608.29414».bivariateGammaWeight`,
  `Papers.«arxiv-2608.29414».bivariateGammaWeight_def`,
  `Papers.«arxiv-2608.29414».bivariateGammaWeight_nonneg`,
  `Papers.«arxiv-2608.29414».inv_ascPochhammer_mul_inv_gamma_eq`
- `Papers.«arxiv-2608.29414».hasSum_bivariateGammaWeight`,
  `Papers.«arxiv-2608.29414».summable_bivariateGammaWeight`,
  `Papers.«arxiv-2608.29414».tsum_bivariateGammaWeight`
- `Papers.«arxiv-2608.29414».bivariateGammaComponent`,
  `Papers.«arxiv-2608.29414».bivariateGammaComponent_def`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_def`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_of_le`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_of_gt`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_map_swap`
- `Papers.«arxiv-2608.29414».isProbabilityMeasure_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».ae_pos_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_zero_rho`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_map_fst`,
  `Papers.«arxiv-2608.29414».bivariateGammaMeasure_map_snd`
- `Papers.«arxiv-2608.29414».memLp_fst_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».memLp_snd_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».integral_fst_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».integral_snd_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».variance_fst_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».variance_snd_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».integral_mul_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».covariance_bivariateGammaMeasure`,
  `Papers.«arxiv-2608.29414».correlation_bivariateGammaMeasure`

## Source correspondence

Corresponds to the correlated Gamma pair `(Y_B, Y_E)` in Section 2 (`eq:shadowing_model`) and
the normalized double mixture expansion (`eq:corrected_weights`, `eq:weights_normalization`, and
both index orderings `k_E ≥ k_B` and `k_B > k_E`) in Section 4 (`sec:jointpdf`) of
`SOP_Composite_GG.tex` (`arXiv:2608.29414v1`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Polynomial TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2608_29414

/-! ### Normalized mixture weights `w_{ij}` and Pochhammer identities -/

/-- Normalized correlated-Gamma mixture weight
`w_{ij}(k_B, k_E, ρ) = (1 - ρ)^{k_E} * (k_B)_i * (k_E - k_B)_j * ρ^{i + j} / (i! * j!)`.
Using `Polynomial.ascPochhammer` makes the degenerate case `k_E = k_B` well-defined via `(0)_0 = 1`
and `(0)_j = 0` for `j ≥ 1`. -/
def bivariateGammaWeight (kB kE ρ : ℝ) (i j : ℕ) : ℝ :=
  (1 - ρ) ^ kE * (ascPochhammer ℝ i).eval kB * (ascPochhammer ℝ j).eval (kE - kB) *
    ρ ^ (i + j) / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ))

/-- Unfolding formula for `bivariateGammaWeight`. -/
theorem bivariateGammaWeight_def (kB kE ρ : ℝ) (i j : ℕ) :
    bivariateGammaWeight kB kE ρ i j =
      (1 - ρ) ^ kE * (ascPochhammer ℝ i).eval kB * (ascPochhammer ℝ j).eval (kE - kB) *
        ρ ^ (i + j) / ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) := rfl

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma ascPochhammer_eval_pos_eq_gamma_div {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = Real.Gamma (a + n) / Real.Gamma a := by
  induction n with
  | zero =>
    simp [(Real.Gamma_pos_of_pos ha).ne']
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring

/-- Absorption identity for the eavesdropping-link normalization constant:
`((i + k_E)_j)⁻¹ * (Γ(i + k_E))⁻¹ = (Γ(i + j + k_E))⁻¹` for `k_E > 0`. -/
theorem inv_ascPochhammer_mul_inv_gamma_eq {kE : ℝ} (hkE : 0 < kE) (i j : ℕ) :
    ((ascPochhammer ℝ j).eval ((i : ℝ) + kE))⁻¹ * (Real.Gamma ((i : ℝ) + kE))⁻¹ =
      (Real.Gamma ((i : ℝ) + (j : ℝ) + kE))⁻¹ := by
  have hi : 0 < (i : ℝ) + kE := by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [ascPochhammer_eval_pos_eq_gamma_div hi j, inv_div]
  have hG : Real.Gamma ((i : ℝ) + kE) ≠ 0 := (Real.Gamma_pos_of_pos hi).ne'
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hG, one_mul]
  congr 2
  ring

/-- Nonnegativity of `bivariateGammaWeight kB kE ρ i j` for `0 ≤ kB ≤ kE` and `0 ≤ ρ ≤ 1`. -/
theorem bivariateGammaWeight_nonneg {kB kE ρ : ℝ} (hkB : 0 ≤ kB) (hk : kB ≤ kE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (i j : ℕ) :
    0 ≤ bivariateGammaWeight kB kE ρ i j := by
  rw [bivariateGammaWeight_def]
  have h1 : 0 ≤ (1 - ρ) ^ kE := Real.rpow_nonneg (sub_nonneg.mpr hρ₁) kE
  have h2 : 0 ≤ (ascPochhammer ℝ i).eval kB := ascPochhammer_eval_nonneg hkB i
  have h3 : 0 ≤ (ascPochhammer ℝ j).eval (kE - kB) :=
    ascPochhammer_eval_nonneg (sub_nonneg.mpr hk) j
  have h4 : 0 ≤ ρ ^ (i + j) := pow_nonneg hρ₀ (i + j)
  positivity

/-- Evaluation of `bivariateGammaWeight` at `i = j = 0`. -/
@[simp]
theorem bivariateGammaWeight_zero_zero (kB kE ρ : ℝ) :
    bivariateGammaWeight kB kE ρ 0 0 = (1 - ρ) ^ kE := by
  simp [bivariateGammaWeight_def]

/-- When `ρ = 0` and `(i, j) ≠ (0, 0)`, the mixture weight vanishes. -/
theorem bivariateGammaWeight_zero_rho_of_ne {kB kE : ℝ} {i j : ℕ} (hij : (i, j) ≠ (0, 0)) :
    bivariateGammaWeight kB kE 0 i j = 0 := by
  have hpos : i + j ≠ 0 := by
    intro h
    exact hij (Prod.ext (Nat.eq_zero_of_add_eq_zero_right h) (Nat.eq_zero_of_add_eq_zero_left h))
  rw [bivariateGammaWeight_def, zero_pow hpos, mul_zero, zero_div]

/-- When `kB = kE` and `j ≠ 0`, `bivariateGammaWeight kB kE ρ i j = 0`. -/
theorem bivariateGammaWeight_self_of_ne_zero {k ρ : ℝ} {i j : ℕ} (hj : j ≠ 0) :
    bivariateGammaWeight k k ρ i j = 0 := by
  simp [bivariateGammaWeight_def, sub_self, ascPochhammer_ne_zero_eval_zero ℝ hj]

/-- Gamma-ratio expression for `bivariateGammaWeight` when `0 < kB < kE`. -/
theorem bivariateGammaWeight_eq_gamma_div {kB kE ρ : ℝ} (hkB : 0 < kB) (hk : kB < kE)
    (i j : ℕ) :
    bivariateGammaWeight kB kE ρ i j =
      (1 - ρ) ^ kE * (Real.Gamma (kB + i) / Real.Gamma kB) *
        (Real.Gamma (kE - kB + j) / Real.Gamma (kE - kB)) * ρ ^ (i + j) /
          ((Nat.factorial i : ℝ) * (Nat.factorial j : ℝ)) := by
  rw [bivariateGammaWeight_def, ascPochhammer_eval_pos_eq_gamma_div hkB i,
    ascPochhammer_eval_pos_eq_gamma_div (sub_pos.mpr hk) j]

/-! ### Series identities and weight normalization -/

private lemma multichoose_mul_pow_eq (a ρ : ℝ) (n : ℕ) :
    Ring.multichoose a n * ρ ^ n = (ascPochhammer ℝ n).eval a / (Nat.factorial n : ℝ) * ρ ^ n := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [← h]
  have hn : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

private lemma hasSum_ascPochhammer_div_factorial_mul_pow {a ρ : ℝ} (hρ : |ρ| < 1) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / (Nat.factorial n : ℝ) * ρ ^ n)
      (1 / (1 - ρ) ^ a) := by
  refine (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a) hρ).congr_fun ?_
  intro n
  exact (multichoose_mul_pow_eq a ρ n).symm

private lemma hasSum_ascPochhammer_mul_add_div_factorial_mul_pow {a ρ : ℝ} (hρ : |ρ| < 1) :
    HasSum
      (fun n : ℕ ↦ (a + (n : ℝ)) * ((ascPochhammer ℝ n).eval a / (Nat.factorial n : ℝ) * ρ ^ n))
      (a / (1 - ρ) ^ (a + 1)) := by
  have hbase := (hasSum_ascPochhammer_div_factorial_mul_pow (a := a + 1) hρ).mul_left a
  rw [mul_one_div] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have h1 : (a + (n : ℝ)) * (ascPochhammer ℝ n).eval a = (ascPochhammer ℝ (n + 1)).eval a := by
    rw [ascPochhammer_succ_eval]; ring
  have h2 : (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  calc (a + (n : ℝ)) * ((ascPochhammer ℝ n).eval a / (Nat.factorial n : ℝ) * ρ ^ n)
      = ((a + (n : ℝ)) * (ascPochhammer ℝ n).eval a) / (Nat.factorial n : ℝ) * ρ ^ n := by ring
    _ = a * ((ascPochhammer ℝ n).eval (a + 1) / (Nat.factorial n : ℝ) * ρ ^ n) := by
        rw [h1, h2]; ring

private lemma hasSum_ascPochhammer_mul_add_mul_add_one_div_factorial_mul_pow {a ρ : ℝ}
    (hρ : |ρ| < 1) :
    HasSum (fun n : ℕ ↦
        (a + (n : ℝ)) * (a + (n : ℝ) + 1) *
          ((ascPochhammer ℝ n).eval a / (Nat.factorial n : ℝ) * ρ ^ n))
      (a * (a + 1) / (1 - ρ) ^ (a + 2)) := by
  have hbase := (hasSum_ascPochhammer_div_factorial_mul_pow (a := a + 2) hρ).mul_left
    (a * (a + 1))
  rw [mul_one_div] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hstep1 : (a + (n : ℝ)) * (ascPochhammer ℝ n).eval a = (ascPochhammer ℝ (n + 1)).eval a := by
    rw [ascPochhammer_succ_eval]; ring
  have hstep2 : (a + (n : ℝ) + 1) * (ascPochhammer ℝ (n + 1)).eval a =
      (ascPochhammer ℝ (n + 2)).eval a := by
    rw [show n + 2 = (n + 1) + 1 from rfl, ascPochhammer_succ_eval (n + 1) a,
      Nat.cast_add, Nat.cast_one]
    ring
  have hleft1 : (ascPochhammer ℝ (n + 2)).eval a = a * (ascPochhammer ℝ (n + 1)).eval (a + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  have hleft2 : (ascPochhammer ℝ (n + 1)).eval (a + 1) =
      (a + 1) * (ascPochhammer ℝ n).eval (a + 2) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
      add_assoc, one_add_one_eq_two]
  calc (a + (n : ℝ)) * (a + (n : ℝ) + 1) *
        ((ascPochhammer ℝ n).eval a / (Nat.factorial n : ℝ) * ρ ^ n)
      = ((a + (n : ℝ) + 1) * ((a + (n : ℝ)) * (ascPochhammer ℝ n).eval a)) /
          (Nat.factorial n : ℝ) * ρ ^ n := by ring
    _ = (ascPochhammer ℝ (n + 2)).eval a / (Nat.factorial n : ℝ) * ρ ^ n := by rw [hstep1, hstep2]
    _ = a * (a + 1) * ((ascPochhammer ℝ n).eval (a + 2) / (Nat.factorial n : ℝ) * ρ ^ n) := by
        rw [hleft1, hleft2]; ring

/-- Double-series normalization of the mixture weights (`eq:weights_normalization`):
`∑_{i, j} w_{ij} = 1` whenever `0 ≤ ρ < 1` (and for `0 ≤ k_B ≤ k_E`, weights are nonnegative by
`bivariateGammaWeight_nonneg`). -/
theorem hasSum_bivariateGammaWeight {kB kE ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ bivariateGammaWeight kB kE ρ p.1 p.2) 1 := by
  have habs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ₁⟩
  have hA : HasSum (fun i : ℕ ↦ (ascPochhammer ℝ i).eval kB / (Nat.factorial i : ℝ) * ρ ^ i)
      (1 / (1 - ρ) ^ kB) :=
    hasSum_ascPochhammer_div_factorial_mul_pow habs
  have hB : HasSum
      (fun j : ℕ ↦ (ascPochhammer ℝ j).eval (kE - kB) / (Nat.factorial j : ℝ) * ρ ^ j)
      (1 / (1 - ρ) ^ (kE - kB)) :=
    hasSum_ascPochhammer_div_factorial_mul_pow habs
  have hAB_summable : Summable (fun p : ℕ × ℕ ↦
      ((ascPochhammer ℝ p.1).eval kB / (Nat.factorial p.1 : ℝ) * ρ ^ p.1) *
        ((ascPochhammer ℝ p.2).eval (kE - kB) / (Nat.factorial p.2 : ℝ) * ρ ^ p.2)) :=
    summable_mul_of_summable_norm hA.summable.norm hB.summable.norm
  have hAB := (hA.mul hB hAB_summable).mul_left ((1 - ρ) ^ kE)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hval : (1 - ρ) ^ kE * (1 / (1 - ρ) ^ kB * (1 / (1 - ρ) ^ (kE - kB))) = 1 := by
    rw [one_div, one_div, ← mul_inv, ← Real.rpow_add h1ρ, add_sub_cancel,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos h1ρ kE).ne']
  rw [hval] at hAB
  refine hAB.congr_fun fun p ↦ ?_
  rw [bivariateGammaWeight_def, pow_add]
  ring

/-- Summability of the bivariate Gamma mixture weights over `ℕ × ℕ`. -/
theorem summable_bivariateGammaWeight {kB kE ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun p : ℕ × ℕ ↦ bivariateGammaWeight kB kE ρ p.1 p.2) :=
  (hasSum_bivariateGammaWeight hρ₀ hρ₁).summable

/-- Iterated `tsum` normalization `∑' i, ∑' j, w_{ij} = 1` (`eq:weights_normalization`). -/
theorem tsum_bivariateGammaWeight {kB kE ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∑' i : ℕ, ∑' j : ℕ, bivariateGammaWeight kB kE ρ i j) = 1 := by
  have hs := hasSum_bivariateGammaWeight (kB := kB) (kE := kE) hρ₀ hρ₁
  rw [← hs.tsum_eq]
  exact (hs.summable.tsum_prod).symm

/-! ### Correlated bivariate Gamma mixture measure -/

/-- `(i, j)`-th independent Gamma component measure
`Gamma(i + k_B, ((1 - ρ) * θ_B)⁻¹) × Gamma(i + j + k_E, ((1 - ρ) * θ_E)⁻¹)` for `k_B ≤ k_E`. -/
def bivariateGammaComponent (kB kE θB θE ρ : ℝ) (i j : ℕ) : Measure (ℝ × ℝ) :=
  (gammaMeasure ((i : ℝ) + kB) (((1 - ρ) * θB)⁻¹)).prod
    (gammaMeasure ((i : ℝ) + (j : ℝ) + kE) (((1 - ρ) * θE)⁻¹))

/-- Unfolding formula for `bivariateGammaComponent`. -/
theorem bivariateGammaComponent_def (kB kE θB θE ρ : ℝ) (i j : ℕ) :
    bivariateGammaComponent kB kE θB θE ρ i j =
      (gammaMeasure ((i : ℝ) + kB) (((1 - ρ) * θB)⁻¹)).prod
        (gammaMeasure ((i : ℝ) + (j : ℝ) + kE) (((1 - ρ) * θE)⁻¹)) := rfl

private lemma isProbabilityMeasure_bivariateGammaComponent {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₁ : ρ < 1) (i j : ℕ) :
    IsProbabilityMeasure (bivariateGammaComponent kB kE θB θE ρ i j) := by
  rw [bivariateGammaComponent_def]
  have h1 : 0 < (i : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have h2 : 0 < (i : ℝ) + (j : ℝ) + kE := by
    linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hrB : 0 < ((1 - ρ) * θB)⁻¹ := inv_pos.mpr (mul_pos (sub_pos.mpr hρ₁) hθB)
  have hrE : 0 < ((1 - ρ) * θE)⁻¹ := inv_pos.mpr (mul_pos (sub_pos.mpr hρ₁) hθE)
  let _ := isProbabilityMeasure_gammaMeasure h1 hrB
  let _ := isProbabilityMeasure_gammaMeasure h2 hrE
  infer_instance

/-- Joint correlated bivariate Gamma probability law on `ℝ × ℝ` with marginal shapes `k_B, k_E`,
marginal scales `θ_B, θ_E`, and correlation parameter `ρ ∈ [0, 1)`. Uses the direct double
mixture when `k_B ≤ k_E` and the coordinate-swapped mixture when `k_E < k_B`. -/
def bivariateGammaMeasure (kB kE θB θE ρ : ℝ) : Measure (ℝ × ℝ) :=
  if kB ≤ kE then
    Measure.sum fun p : ℕ × ℕ ↦
      ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
        bivariateGammaComponent kB kE θB θE ρ p.1 p.2
  else
    (Measure.sum fun p : ℕ × ℕ ↦
      ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) •
        bivariateGammaComponent kE kB θE θB ρ p.1 p.2).map Prod.swap

/-- Unfolding formula for `bivariateGammaMeasure`. -/
theorem bivariateGammaMeasure_def (kB kE θB θE ρ : ℝ) :
    bivariateGammaMeasure kB kE θB θE ρ =
      if kB ≤ kE then
        Measure.sum fun p : ℕ × ℕ ↦
          ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
            bivariateGammaComponent kB kE θB θE ρ p.1 p.2
      else
        (Measure.sum fun p : ℕ × ℕ ↦
          ENNReal.ofReal (bivariateGammaWeight kE kB ρ p.1 p.2) •
            bivariateGammaComponent kE kB θE θB ρ p.1 p.2).map Prod.swap := rfl

/-- Mixture form of `bivariateGammaMeasure` under `k_B ≤ k_E`. -/
theorem bivariateGammaMeasure_of_le {kB kE θB θE ρ : ℝ} (h : kB ≤ kE) :
    bivariateGammaMeasure kB kE θB θE ρ =
      Measure.sum fun p : ℕ × ℕ ↦
        ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          bivariateGammaComponent kB kE θB θE ρ p.1 p.2 := by
  simp [bivariateGammaMeasure_def, h]

/-- Swapped mixture form of `bivariateGammaMeasure` under `k_E < k_B`. -/
theorem bivariateGammaMeasure_of_gt {kB kE θB θE ρ : ℝ} (h : kE < kB) :
    bivariateGammaMeasure kB kE θB θE ρ =
      (bivariateGammaMeasure kE kB θE θB ρ).map Prod.swap := by
  simp [bivariateGammaMeasure_def, not_le.mpr h, h.le]

private lemma map_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (μ : ι → Measure α) :
    (Measure.sum μ).map f = Measure.sum (fun i ↦ (μ i).map f) := by
  ext s hs
  rw [Measure.map_apply hf hs, Measure.sum_apply _ (hf hs), Measure.sum_apply _ hs]
  congr 1 with i
  exact (Measure.map_apply hf hs).symm

/-- Coordinate swap symmetry of `bivariateGammaMeasure`. -/
theorem bivariateGammaMeasure_map_swap (kB kE θB θE ρ : ℝ) :
    (bivariateGammaMeasure kB kE θB θE ρ).map Prod.swap =
      bivariateGammaMeasure kE kB θE θB ρ := by
  rcases lt_trichotomy kB kE with hlt | rfl | hgt
  · rw [bivariateGammaMeasure_of_gt hlt]
  · rw [bivariateGammaMeasure_of_le le_rfl, bivariateGammaMeasure_of_le le_rfl,
      map_sum_measure measurable_swap]
    have hcomp_eq : (fun p : ℕ × ℕ ↦ (ENNReal.ofReal (bivariateGammaWeight kB kB ρ p.1 p.2) •
        bivariateGammaComponent kB kB θB θE ρ p.1 p.2).map Prod.swap) =
        fun p : ℕ × ℕ ↦ ENNReal.ofReal (bivariateGammaWeight kB kB ρ p.1 p.2) •
          bivariateGammaComponent kB kB θE θB ρ p.1 p.2 := by
      ext p : 1
      by_cases hp2 : p.2 = 0
      · rw [Measure.map_smul _ measurable_swap.aemeasurable, bivariateGammaComponent_def,
          bivariateGammaComponent_def, hp2]
        simp only [Nat.cast_zero, add_zero]
        rw [Measure.prod_swap]
      · simp [bivariateGammaWeight_self_of_ne_zero hp2]
    rw [hcomp_eq]
  · rw [bivariateGammaMeasure_of_gt hgt, Measure.map_map measurable_swap measurable_swap,
      Prod.swap_swap_eq, Measure.map_id]

private lemma tsum_ofReal_bivariateGammaWeight {kB kE ρ : ℝ} (hkB : 0 ≤ kB) (hk : kB ≤ kE)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (∑' p : ℕ × ℕ, ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2)) = 1 := by
  have hs := hasSum_bivariateGammaWeight (kB := kB) (kE := kE) hρ₀ hρ₁
  have htsum :
      ENNReal.ofReal (∑' p : ℕ × ℕ, bivariateGammaWeight kB kE ρ p.1 p.2) =
        ∑' p : ℕ × ℕ, ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) :=
    ENNReal.ofReal_tsum_of_nonneg
      (fun p ↦ bivariateGammaWeight_nonneg hkB hk hρ₀ hρ₁.le p.1 p.2) hs.summable
  rw [← htsum, hs.tsum_eq, ENNReal.ofReal_one]

/-- `bivariateGammaMeasure` is a probability measure for `k_B, k_E, θ_B, θ_E > 0` and
`0 ≤ ρ < 1`. -/
theorem isProbabilityMeasure_bivariateGammaMeasure {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsProbabilityMeasure (bivariateGammaMeasure kB kE θB θE ρ) := by
  refine ⟨?_⟩
  rcases le_or_gt kB kE with hle | hgt
  · rw [bivariateGammaMeasure_of_le hle, Measure.sum_apply _ MeasurableSet.univ]
    let _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (bivariateGammaComponent kB kE θB θE ρ p.1 p.2) :=
      fun p ↦ isProbabilityMeasure_bivariateGammaComponent hkB hkE hθB hθE hρ₁ p.1 p.2
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact tsum_ofReal_bivariateGammaWeight hkB.le hle hρ₀ hρ₁
  · rw [bivariateGammaMeasure_of_gt hgt, Measure.map_apply measurable_swap MeasurableSet.univ,
      Set.preimage_univ, bivariateGammaMeasure_of_le hgt.le, Measure.sum_apply _ MeasurableSet.univ]
    let _ : ∀ p : ℕ × ℕ, IsProbabilityMeasure (bivariateGammaComponent kE kB θE θB ρ p.1 p.2) :=
      fun p ↦ isProbabilityMeasure_bivariateGammaComponent hkE hkB hθE hθB hρ₁ p.1 p.2
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact tsum_ofReal_bivariateGammaWeight hkE.le hgt.le hρ₀ hρ₁

/-- Almost every point under `bivariateGammaMeasure` has strictly positive coordinates. -/
theorem ae_pos_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} :
    ∀ᵐ x ∂bivariateGammaMeasure kB kE θB θE ρ, 0 < x.1 ∧ 0 < x.2 := by
  have hcomp_ae : ∀ (a b c d : ℝ) (i j : ℕ),
      ∀ᵐ x ∂bivariateGammaComponent a b c d ρ i j, 0 < x.1 ∧ 0 < x.2 := fun a b c d i j ↦ by
    rw [bivariateGammaComponent_def]
    have hpos := ae_mem_prod_Ioi_gammaMeasure (a := (i : ℝ) + a) (r := ((1 - ρ) * c)⁻¹)
      (b := (i : ℝ) + (j : ℝ) + b) (s := ((1 - ρ) * d)⁻¹)
    filter_upwards [hpos] with x hx
    exact ⟨hx.1, hx.2⟩
  rcases le_or_gt kB kE with hle | hgt
  · rw [bivariateGammaMeasure_of_le hle, Measure.ae_sum_iff]
    intro p
    exact Measure.ae_smul_measure (hcomp_ae kB kE θB θE p.1 p.2) _
  · rw [bivariateGammaMeasure_of_gt hgt]
    refine (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_Ioi.prod measurableSet_Ioi)).mpr ?_
    rw [bivariateGammaMeasure_of_le hgt.le, Measure.ae_sum_iff]
    intro p
    refine Measure.ae_smul_measure ?_ _
    filter_upwards [hcomp_ae kE kB θE θB p.1 p.2] with x hx
    exact ⟨hx.2, hx.1⟩

/-- At `ρ = 0`, `bivariateGammaMeasure` reduces to the independent product of the marginal Gamma
laws. -/
theorem bivariateGammaMeasure_zero_rho (kB kE θB θE : ℝ) :
    bivariateGammaMeasure kB kE θB θE 0 =
      (gammaMeasure kB θB⁻¹).prod (gammaMeasure kE θE⁻¹) := by
  have hsum_eq : ∀ (a b c d : ℝ),
      (Measure.sum fun p : ℕ × ℕ ↦
        ENNReal.ofReal (bivariateGammaWeight a b 0 p.1 p.2) •
          bivariateGammaComponent a b c d 0 p.1 p.2) =
        (gammaMeasure a c⁻¹).prod (gammaMeasure b d⁻¹) := by
    intro a b c d
    ext s hs
    rw [Measure.sum_apply _ hs]
    have h0 : ∀ p : ℕ × ℕ, p ≠ (0, 0) →
        (ENNReal.ofReal (bivariateGammaWeight a b 0 p.1 p.2) •
          bivariateGammaComponent a b c d 0 p.1 p.2) s = 0 := fun p hp ↦ by
      simp [bivariateGammaWeight_zero_rho_of_ne hp]
    rw [tsum_eq_single (0, 0) h0]
    simp [bivariateGammaWeight_zero_zero, bivariateGammaComponent_def]
  rcases le_or_gt kB kE with hle | hgt
  · rw [bivariateGammaMeasure_of_le hle, hsum_eq kB kE θB θE]
  · rw [bivariateGammaMeasure_of_gt hgt, bivariateGammaMeasure_of_le hgt.le,
      hsum_eq kE kB θE θB, Measure.prod_swap]

/-! ### Exact Gamma marginals via MGF determinacy -/

private lemma mgf_aux_nhds_bounds {θ ρ t : ℝ} (hθ : 0 < θ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (ht : t ∈ Set.Ioo (-((1 - ρ) / (2 * θ))) ((1 - ρ) / (2 * θ))) :
    t < θ⁻¹ ∧ t < ((1 - ρ) * θ)⁻¹ ∧ 0 < 1 - (1 - ρ) * θ * t ∧
      |ρ / (1 - (1 - ρ) * θ * t)| < 1 := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have ht_lt : t < θ⁻¹ := by
    have h1 : (1 - ρ) / (2 * θ) ≤ θ⁻¹ := by
      rw [div_le_iff₀ (mul_pos two_pos hθ), inv_mul_eq_div]
      field_simp [hθ.ne']
      linarith
    exact ht.2.trans_le h1
  have ht_lt_r : t < ((1 - ρ) * θ)⁻¹ := by
    have h1 : (1 - ρ) / (2 * θ) ≤ ((1 - ρ) * θ)⁻¹ := by
      calc (1 - ρ) / (2 * θ) ≤ 1 / (2 * θ) :=
            div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 1 / θ := by rw [one_div, one_div]; exact inv_anti₀ hθ (by linarith)
        _ ≤ ((1 - ρ) * θ)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ (mul_pos h1ρ hθ) (mul_le_of_le_one_left hθ.le (by linarith))
    exact ht.2.trans_le h1
  have hden_gt : (1 + ρ) / 2 ≤ 1 - (1 - ρ) * θ * t := by
    have hbd1 : (1 - ρ) * θ * |t| ≤ (1 - ρ) ^ 2 / 2 := by
      have habs : |t| ≤ (1 - ρ) / (2 * θ) := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
      calc (1 - ρ) * θ * |t|
          ≤ (1 - ρ) * θ * ((1 - ρ) / (2 * θ)) :=
            mul_le_mul_of_nonneg_left habs (mul_nonneg h1ρ.le hθ.le)
        _ = (1 - ρ) ^ 2 / 2 := by field_simp [hθ.ne']
    have hsq : (1 - ρ) ^ 2 ≤ 1 - ρ := by nlinarith
    have hbd2 : (1 - ρ) * θ * t ≤ (1 - ρ) / 2 :=
      calc (1 - ρ) * θ * t ≤ (1 - ρ) * θ * |t| :=
            mul_le_mul_of_nonneg_left (le_abs_self t) (mul_nonneg h1ρ.le hθ.le)
        _ ≤ (1 - ρ) ^ 2 / 2 := hbd1
        _ ≤ (1 - ρ) / 2 := by linarith
    linarith
  have hden_pos : 0 < 1 - (1 - ρ) * θ * t := lt_of_lt_of_le (by positivity) hden_gt
  have hu_abs : |ρ / (1 - (1 - ρ) * θ * t)| < 1 := by
    rw [abs_of_nonneg (div_nonneg hρ₀ hden_pos.le), div_lt_one hden_pos]
    linarith
  exact ⟨ht_lt, ht_lt_r, hden_pos, hu_abs⟩

private lemma mgf_factor_algebra {kB kE θ ρ t : ℝ} (hρ₁ : ρ < 1)
    (hden_pos : 0 < 1 - (1 - ρ) * θ * t) (hu_abs : |ρ / (1 - (1 - ρ) * θ * t)| < 1) :
    (1 - ρ) ^ kE * (1 - (1 - ρ) * θ * t) ^ (-kB) *
      ((1 / (1 - ρ / (1 - (1 - ρ) * θ * t)) ^ kB) * (1 / (1 - ρ) ^ (kE - kB))) =
      (1 - t / θ⁻¹) ^ (-kB) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have h1u : 0 < 1 - ρ / (1 - (1 - ρ) * θ * t) := by linarith [(abs_lt.mp hu_abs).2]
  have hmul : (1 - (1 - ρ) * θ * t) * (1 - ρ / (1 - (1 - ρ) * θ * t)) =
      (1 - ρ) * (1 - θ * t) := by
    field_simp [hden_pos.ne']; ring
  have h1θt : 0 < 1 - θ * t := by
    have hprod : 0 < (1 - ρ) * (1 - θ * t) := hmul ▸ mul_pos hden_pos h1u
    exact pos_of_mul_pos_right hprod h1ρ.le
  rw [one_div, one_div, ← Real.rpow_neg h1u.le, ← Real.rpow_neg h1ρ.le,
    mul_assoc ((1 - ρ) ^ kE), ← mul_assoc ((1 - (1 - ρ) * θ * t) ^ (-kB)),
    ← Real.mul_rpow hden_pos.le h1u.le, hmul, Real.mul_rpow h1ρ.le h1θt.le]
  have hrhs : (1 - t / θ⁻¹) = 1 - θ * t := by rw [div_inv_eq_mul, mul_comm]
  rw [hrhs]
  calc (1 - ρ) ^ kE * ((1 - ρ) ^ (-kB) * (1 - θ * t) ^ (-kB) * (1 - ρ) ^ (-(kE - kB)))
      = (1 - ρ) ^ kE * ((1 - ρ) ^ (-kB) * (1 - ρ) ^ (-(kE - kB))) * (1 - θ * t) ^ (-kB) := by
        ring
    _ = (1 - ρ) ^ kE * (1 - ρ) ^ (-kE) * (1 - θ * t) ^ (-kB) := by
        rw [← Real.rpow_add h1ρ, show -kB + -(kE - kB) = -kE by ring]
    _ = (1 - θ * t) ^ (-kB) := by
        rw [Real.rpow_neg h1ρ.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos h1ρ kE).ne', one_mul]

private lemma bivariateGammaMeasure_map_fst_of_le {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (bivariateGammaMeasure kB kE θB θE ρ).map Prod.fst = gammaMeasure kB θB⁻¹ := by
  have hkE : 0 < kE := hkB.trans_le hk
  let _ := isProbabilityMeasure_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁
  let _ := isProbabilityMeasure_gammaMeasure hkB (inv_pos.mpr hθB)
  have hcomp_map : ∀ p : ℕ × ℕ, (bivariateGammaComponent kB kE θB θE ρ p.1 p.2).map Prod.fst =
      gammaMeasure ((p.1 : ℝ) + kB) (((1 - ρ) * θB)⁻¹) := fun p ↦ by
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    have hrE : 0 < ((1 - ρ) * θE)⁻¹ := inv_pos.mpr (mul_pos (sub_pos.mpr hρ₁) hθE)
    let _ := isProbabilityMeasure_gammaMeasure h2 hrE
    rw [bivariateGammaComponent_def, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_sum : (bivariateGammaMeasure kB kE θB θE ρ).map Prod.fst =
      Measure.sum fun p : ℕ × ℕ ↦
        ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          gammaMeasure ((p.1 : ℝ) + kB) (((1 - ρ) * θB)⁻¹) := by
    rw [bivariateGammaMeasure_of_le hk, map_sum_measure measurable_fst]
    congr 1 with p
    rw [Measure.map_smul _ measurable_fst.aemeasurable, hcomp_map p]
  let ν := (bivariateGammaMeasure kB kE θB θE ρ).map Prod.fst
  have _ : IsProbabilityMeasure ν := inferInstance
  have hdom : (0 : ℝ) ∈ interior (integrableExpSet id (gammaMeasure kB θB⁻¹)) := by
    rw [integrableExpSet_id_gammaMeasure hkB (inv_pos.mpr hθB), interior_Iio]
    exact Set.mem_Iio.mpr (inv_pos.mpr hθB)
  have hmgf : mgf id (gammaMeasure kB θB⁻¹) =ᶠ[𝓝 0] mgf id ν := by
    have hrB_pos : 0 < ((1 - ρ) * θB)⁻¹ := inv_pos.mpr (mul_pos (sub_pos.mpr hρ₁) hθB)
    have hδ_pos : 0 < (1 - ρ) / (2 * θB) := by positivity
    filter_upwards [Ioo_mem_nhds (x := (0 : ℝ)) (neg_lt_zero.mpr hδ_pos) hδ_pos] with t ht
    obtain ⟨ht_lt, ht_lt_r, hden_pos, hu_abs⟩ := mgf_aux_nhds_bounds hθB hρ₀ hρ₁ ht
    have hmgf_comp : ∀ p : ℕ × ℕ,
        (∫ x, Real.exp (t * x) ∂gammaMeasure ((p.1 : ℝ) + kB) (((1 - ρ) * θB)⁻¹)) =
          (1 - (1 - ρ) * θB * t) ^ (-((p.1 : ℝ) + kB)) := fun p ↦ by
      have hp1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
      simpa only [mgf, id_eq, div_inv_eq_mul, mul_comm t] using
        mgf_id_gammaMeasure hp1 hrB_pos ht_lt_r
    let term : ℕ × ℕ → ℝ := fun p ↦
      bivariateGammaWeight kB kE ρ p.1 p.2 * (1 - (1 - ρ) * θB * t) ^ (-((p.1 : ℝ) + kB))
    have hterm_eq : ∀ p : ℕ × ℕ, term p =
        (1 - ρ) ^ kE * (1 - (1 - ρ) * θB * t) ^ (-kB) *
          (((ascPochhammer ℝ p.1).eval kB / (Nat.factorial p.1 : ℝ) *
              (ρ / (1 - (1 - ρ) * θB * t)) ^ p.1) *
            ((ascPochhammer ℝ p.2).eval (kE - kB) / (Nat.factorial p.2 : ℝ) *
              ρ ^ p.2)) := fun p ↦ by
      dsimp [term]
      have h1 : (Nat.factorial p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
      have h2 : (Nat.factorial p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
      rw [bivariateGammaWeight_def,
        show -((p.1 : ℝ) + kB) = -kB + -((p.1 : ℝ)) by ring,
        Real.rpow_add hden_pos, Real.rpow_neg hden_pos.le kB,
        Real.rpow_neg hden_pos.le (p.1 : ℝ), Real.rpow_natCast, div_pow]
      have hkB_ne : (1 - (1 - ρ) * θB * t) ^ kB ≠ 0 := (Real.rpow_pos_of_pos hden_pos kB).ne'
      have hp1_ne : (1 - (1 - ρ) * θB * t) ^ p.1 ≠ 0 := pow_ne_zero _ hden_pos.ne'
      field_simp [hkB_ne, hp1_ne, hden_pos.ne', h1, h2]
      rw [pow_add]
      ring
    have hA : HasSum (fun i : ℕ ↦ (ascPochhammer ℝ i).eval kB / (Nat.factorial i : ℝ) *
          (ρ / (1 - (1 - ρ) * θB * t)) ^ i)
        (1 / (1 - ρ / (1 - (1 - ρ) * θB * t)) ^ kB) :=
      hasSum_ascPochhammer_div_factorial_mul_pow hu_abs
    have hB : HasSum
        (fun j : ℕ ↦ (ascPochhammer ℝ j).eval (kE - kB) / (Nat.factorial j : ℝ) * ρ ^ j)
        (1 / (1 - ρ) ^ (kE - kB)) :=
      hasSum_ascPochhammer_div_factorial_mul_pow (abs_lt.mpr ⟨by linarith, hρ₁⟩)
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        ((ascPochhammer ℝ p.1).eval kB / (Nat.factorial p.1 : ℝ) *
            (ρ / (1 - (1 - ρ) * θB * t)) ^ p.1) *
          ((ascPochhammer ℝ p.2).eval (kE - kB) / (Nat.factorial p.2 : ℝ) *
            ρ ^ p.2)) :=
      summable_mul_of_summable_norm hA.summable.norm hB.summable.norm
    have hterm_hasSum : HasSum term
        ((1 - ρ) ^ kE * (1 - (1 - ρ) * θB * t) ^ (-kB) *
          ((1 / (1 - ρ / (1 - (1 - ρ) * θB * t)) ^ kB) * (1 / (1 - ρ) ^ (kE - kB)))) := by
      refine ((hA.mul hB hprod_sum).mul_left
        ((1 - ρ) ^ kE * (1 - (1 - ρ) * θB * t) ^ (-kB))).congr_fun fun p ↦ hterm_eq p
    have hint_nu : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
      rw [show ν = Measure.sum fun p : ℕ × ℕ ↦
          ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
            gammaMeasure ((p.1 : ℝ) + kB) (((1 - ρ) * θB)⁻¹) from hmap_sum]
      refine integrable_sum_measure (fun p ↦ ?_) ?_
      · have hp1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
        exact (integrable_exp_mul_id_gammaMeasure hp1 hrB_pos ht_lt_r).smul_measure
          ENNReal.ofReal_ne_top
      · refine hterm_hasSum.summable.congr fun p ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal
            (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2),
          integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (Real.exp_pos _).le)]
        dsimp [term]
        rw [hmgf_comp p]
    have hnu_mgf : mgf id ν t =
        (1 - ρ) ^ kE * (1 - (1 - ρ) * θB * t) ^ (-kB) *
          ((1 / (1 - ρ / (1 - (1 - ρ) * θB * t)) ^ kB) * (1 / (1 - ρ) ^ (kE - kB))) := by
      rw [mgf, show (fun x : ℝ ↦ Real.exp (t * id x)) = fun x ↦ Real.exp (t * x) from rfl,
        show ν = Measure.sum fun p : ℕ × ℕ ↦
          ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
            gammaMeasure ((p.1 : ℝ) + kB) (((1 - ρ) * θB)⁻¹) from hmap_sum,
        integral_sum_measure (hmap_sum ▸ hint_nu)]
      refine HasSum.tsum_eq (hterm_hasSum.congr_fun fun p ↦ ?_)
      rw [integral_smul_measure, ENNReal.toReal_ofReal
          (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2), smul_eq_mul, hmgf_comp p]
    rw [hnu_mgf, mgf_id_gammaMeasure hkB (inv_pos.mpr hθB) ht_lt,
      mgf_factor_algebra hρ₁ hden_pos hu_abs]
  exact (TauCeti.Measure.ext_of_mgf hdom hmgf).symm

private lemma bivariateGammaMeasure_map_snd_of_le {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (bivariateGammaMeasure kB kE θB θE ρ).map Prod.snd = gammaMeasure kE θE⁻¹ := by
  have hkE : 0 < kE := hkB.trans_le hk
  let _ := isProbabilityMeasure_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁
  let _ := isProbabilityMeasure_gammaMeasure hkE (inv_pos.mpr hθE)
  have hcomp_map : ∀ p : ℕ × ℕ, (bivariateGammaComponent kB kE θB θE ρ p.1 p.2).map Prod.snd =
      gammaMeasure ((p.1 : ℝ) + (p.2 : ℝ) + kE) (((1 - ρ) * θE)⁻¹) := fun p ↦ by
    have h1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have hrB : 0 < ((1 - ρ) * θB)⁻¹ := inv_pos.mpr (mul_pos (sub_pos.mpr hρ₁) hθB)
    let _ := isProbabilityMeasure_gammaMeasure h1 hrB
    rw [bivariateGammaComponent_def, Measure.map_snd_prod, measure_univ, one_smul]
  have hmap_sum : (bivariateGammaMeasure kB kE θB θE ρ).map Prod.snd =
      Measure.sum fun p : ℕ × ℕ ↦
        ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
          gammaMeasure ((p.1 : ℝ) + (p.2 : ℝ) + kE) (((1 - ρ) * θE)⁻¹) := by
    rw [bivariateGammaMeasure_of_le hk, map_sum_measure measurable_snd]
    congr 1 with p
    rw [Measure.map_smul _ measurable_snd.aemeasurable, hcomp_map p]
  let ν := (bivariateGammaMeasure kB kE θB θE ρ).map Prod.snd
  have _ : IsProbabilityMeasure ν := inferInstance
  have hdom : (0 : ℝ) ∈ interior (integrableExpSet id (gammaMeasure kE θE⁻¹)) := by
    rw [integrableExpSet_id_gammaMeasure hkE (inv_pos.mpr hθE), interior_Iio]
    exact Set.mem_Iio.mpr (inv_pos.mpr hθE)
  have hmgf : mgf id (gammaMeasure kE θE⁻¹) =ᶠ[𝓝 0] mgf id ν := by
    have hrE_pos : 0 < ((1 - ρ) * θE)⁻¹ := inv_pos.mpr (mul_pos (sub_pos.mpr hρ₁) hθE)
    have hδ_pos : 0 < (1 - ρ) / (2 * θE) := by positivity
    filter_upwards [Ioo_mem_nhds (x := (0 : ℝ)) (neg_lt_zero.mpr hδ_pos) hδ_pos] with t ht
    obtain ⟨ht_lt, ht_lt_r, hden_pos, hu_abs⟩ := mgf_aux_nhds_bounds hθE hρ₀ hρ₁ ht
    have hmgf_comp : ∀ p : ℕ × ℕ,
        (∫ x, Real.exp (t * x) ∂gammaMeasure ((p.1 : ℝ) + (p.2 : ℝ) + kE) (((1 - ρ) * θE)⁻¹)) =
          (1 - (1 - ρ) * θE * t) ^ (-((p.1 : ℝ) + (p.2 : ℝ) + kE)) := fun p ↦ by
      have hp2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
        linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
      simpa only [mgf, id_eq, div_inv_eq_mul, mul_comm t] using
        mgf_id_gammaMeasure hp2 hrE_pos ht_lt_r
    let term : ℕ × ℕ → ℝ := fun p ↦
      bivariateGammaWeight kB kE ρ p.1 p.2 *
        (1 - (1 - ρ) * θE * t) ^ (-((p.1 : ℝ) + (p.2 : ℝ) + kE))
    let u : ℝ := ρ / (1 - (1 - ρ) * θE * t)
    have hterm_eq : ∀ p : ℕ × ℕ, term p =
        (1 - ρ) ^ kE * (1 - (1 - ρ) * θE * t) ^ (-kE) *
          (((ascPochhammer ℝ p.1).eval kB / (Nat.factorial p.1 : ℝ) * u ^ p.1) *
            ((ascPochhammer ℝ p.2).eval (kE - kB) / (Nat.factorial p.2 : ℝ) * u ^ p.2)) :=
        fun p ↦ by
      dsimp [term, u]
      have h1 : (Nat.factorial p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.1)
      have h2 : (Nat.factorial p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p.2)
      rw [bivariateGammaWeight_def,
        show -((p.1 : ℝ) + (p.2 : ℝ) + kE) = -kE + (-((p.1 : ℝ)) + -((p.2 : ℝ))) by ring,
        Real.rpow_add hden_pos, Real.rpow_add hden_pos, Real.rpow_neg hden_pos.le kE,
        Real.rpow_neg hden_pos.le (p.1 : ℝ), Real.rpow_neg hden_pos.le (p.2 : ℝ),
        Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow]
      have hkE_ne : (1 - (1 - ρ) * θE * t) ^ kE ≠ 0 := (Real.rpow_pos_of_pos hden_pos kE).ne'
      have hp1_ne : (1 - (1 - ρ) * θE * t) ^ p.1 ≠ 0 := pow_ne_zero _ hden_pos.ne'
      have hp2_ne : (1 - (1 - ρ) * θE * t) ^ p.2 ≠ 0 := pow_ne_zero _ hden_pos.ne'
      field_simp [hkE_ne, hp1_ne, hp2_ne, hden_pos.ne', h1, h2]
      rw [pow_add]
      ring
    have hA : HasSum (fun i : ℕ ↦ (ascPochhammer ℝ i).eval kB / (Nat.factorial i : ℝ) * u ^ i)
        (1 / (1 - u) ^ kB) :=
      hasSum_ascPochhammer_div_factorial_mul_pow hu_abs
    have hB : HasSum
        (fun j : ℕ ↦ (ascPochhammer ℝ j).eval (kE - kB) / (Nat.factorial j : ℝ) * u ^ j)
        (1 / (1 - u) ^ (kE - kB)) :=
      hasSum_ascPochhammer_div_factorial_mul_pow hu_abs
    have hprod_sum : Summable (fun p : ℕ × ℕ ↦
        ((ascPochhammer ℝ p.1).eval kB / (Nat.factorial p.1 : ℝ) * u ^ p.1) *
          ((ascPochhammer ℝ p.2).eval (kE - kB) / (Nat.factorial p.2 : ℝ) * u ^ p.2)) :=
      summable_mul_of_summable_norm hA.summable.norm hB.summable.norm
    have h1u : 0 < 1 - u := by linarith [(abs_lt.mp hu_abs).2]
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
    have hprod_val : (1 / (1 - u) ^ kB) * (1 / (1 - u) ^ (kE - kB)) = 1 / (1 - u) ^ kE := by
      rw [one_div, one_div, one_div, ← mul_inv, ← Real.rpow_add h1u, add_sub_cancel]
    have hterm_hasSum : HasSum term
        ((1 - ρ) ^ kE * (1 - (1 - ρ) * θE * t) ^ (-kE) * (1 / (1 - u) ^ kE)) := by
      rw [← hprod_val]
      refine ((hA.mul hB hprod_sum).mul_left
        ((1 - ρ) ^ kE * (1 - (1 - ρ) * θE * t) ^ (-kE))).congr_fun fun p ↦ hterm_eq p
    have hint_nu : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
      rw [show ν = Measure.sum fun p : ℕ × ℕ ↦
          ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
            gammaMeasure ((p.1 : ℝ) + (p.2 : ℝ) + kE) (((1 - ρ) * θE)⁻¹) from hmap_sum]
      refine integrable_sum_measure (fun p ↦ ?_) ?_
      · have hp2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
          linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
        exact (integrable_exp_mul_id_gammaMeasure hp2 hrE_pos ht_lt_r).smul_measure
          ENNReal.ofReal_ne_top
      · refine hterm_hasSum.summable.congr fun p ↦ ?_
        rw [integral_smul_measure, ENNReal.toReal_ofReal
            (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2),
          integral_congr_ae (ae_of_all _ fun x ↦ Real.norm_of_nonneg (Real.exp_pos _).le)]
        dsimp [term]
        rw [hmgf_comp p]
    have hnu_mgf : mgf id ν t =
        (1 - ρ) ^ kE * (1 - (1 - ρ) * θE * t) ^ (-kE) * (1 / (1 - u) ^ kE) := by
      rw [mgf,
        show (fun x : ℝ ↦ Real.exp (t * id x)) = fun x ↦ Real.exp (t * x) from rfl,
        show ν = Measure.sum fun p : ℕ × ℕ ↦
          ENNReal.ofReal (bivariateGammaWeight kB kE ρ p.1 p.2) •
            gammaMeasure ((p.1 : ℝ) + (p.2 : ℝ) + kE) (((1 - ρ) * θE)⁻¹) from hmap_sum,
        integral_sum_measure (hmap_sum ▸ hint_nu)]
      refine HasSum.tsum_eq (hterm_hasSum.congr_fun fun p ↦ ?_)
      rw [integral_smul_measure, ENNReal.toReal_ofReal
          (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2), smul_eq_mul, hmgf_comp p]
    rw [hnu_mgf, mgf_id_gammaMeasure hkE (inv_pos.mpr hθE) ht_lt]
    have halg := mgf_factor_algebra (kB := kE) (kE := kE) (θ := θE) (t := t) hρ₁ hden_pos hu_abs
    simp only [sub_self, Real.rpow_zero, div_one, mul_one] at halg
    simpa [u] using halg.symm
  exact (TauCeti.Measure.ext_of_mgf hdom hmgf).symm

/-- First marginal of `bivariateGammaMeasure` is `Gamma(k_B, θ_B⁻¹)` (`Y_B ~ Gamma(k_B, θ_B)`). -/
theorem bivariateGammaMeasure_map_fst {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (bivariateGammaMeasure kB kE θB θE ρ).map Prod.fst = gammaMeasure kB θB⁻¹ := by
  rcases le_or_gt kB kE with hle | hgt
  · exact bivariateGammaMeasure_map_fst_of_le hkB hle hθB hθE hρ₀ hρ₁
  · rw [bivariateGammaMeasure_of_gt hgt, Measure.map_map measurable_fst measurable_swap]
    exact bivariateGammaMeasure_map_snd_of_le hkE hgt.le hθE hθB hρ₀ hρ₁

/-- Second marginal of `bivariateGammaMeasure` is `Gamma(k_E, θ_E⁻¹)` (`Y_E ~ Gamma(k_E, θ_E)`).
-/
theorem bivariateGammaMeasure_map_snd {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    (bivariateGammaMeasure kB kE θB θE ρ).map Prod.snd = gammaMeasure kE θE⁻¹ := by
  rw [← bivariateGammaMeasure_map_swap kE kB θE θB ρ,
    Measure.map_map measurable_snd measurable_swap]
  exact bivariateGammaMeasure_map_fst hkE hkB hθE hθB hρ₀ hρ₁

/-! ### Moments, covariance, and correlation -/

/-- `Prod.fst` is square-integrable under `bivariateGammaMeasure`. -/
theorem memLp_fst_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    MemLp Prod.fst 2 (bivariateGammaMeasure kB kE θB θE ρ) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp ?_
  rw [bivariateGammaMeasure_map_fst hkB hkE hθB hθE hρ₀ hρ₁]
  exact memLp_id_gammaMeasure hkB (inv_pos.mpr hθB)

/-- `Prod.snd` is square-integrable under `bivariateGammaMeasure`. -/
theorem memLp_snd_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    MemLp Prod.snd 2 (bivariateGammaMeasure kB kE θB θE ρ) := by
  refine (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mp ?_
  rw [bivariateGammaMeasure_map_snd hkB hkE hθB hθE hρ₀ hρ₁]
  exact memLp_id_gammaMeasure hkE (inv_pos.mpr hθE)

/-- Marginal mean `E[Y_B] = k_B * θ_B` under `bivariateGammaMeasure`. -/
theorem integral_fst_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∫ x, x.1 ∂bivariateGammaMeasure kB kE θB θE ρ = kB * θB := by
  have h1 : ∫ x, x.1 ∂bivariateGammaMeasure kB kE θB θE ρ =
      ∫ x : ℝ, x ∂(bivariateGammaMeasure kB kE θB θE ρ).map Prod.fst :=
    (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [h1, bivariateGammaMeasure_map_fst hkB hkE hθB hθE hρ₀ hρ₁,
    integral_id_gammaMeasure hkB (inv_pos.mpr hθB), div_inv_eq_mul]

/-- Marginal mean `E[Y_E] = k_E * θ_E` under `bivariateGammaMeasure`. -/
theorem integral_snd_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∫ x, x.2 ∂bivariateGammaMeasure kB kE θB θE ρ = kE * θE := by
  have h1 : ∫ x, x.2 ∂bivariateGammaMeasure kB kE θB θE ρ =
      ∫ x : ℝ, x ∂(bivariateGammaMeasure kB kE θB θE ρ).map Prod.snd :=
    (integral_map measurable_snd.aemeasurable measurable_id.aestronglyMeasurable).symm
  rw [h1, bivariateGammaMeasure_map_snd hkB hkE hθB hθE hρ₀ hρ₁,
    integral_id_gammaMeasure hkE (inv_pos.mpr hθE), div_inv_eq_mul]

/-- Marginal variance `Var(Y_B) = k_B * θ_B ^ 2` under `bivariateGammaMeasure`. -/
theorem variance_fst_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    variance Prod.fst (bivariateGammaMeasure kB kE θB θE ρ) = kB * θB ^ 2 := by
  let _ := isProbabilityMeasure_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁
  let _ := isProbabilityMeasure_gammaMeasure hkB (inv_pos.mpr hθB)
  have hv := variance_map (X := id) (Y := Prod.fst) (μ := bivariateGammaMeasure kB kE θB θE ρ)
    aemeasurable_id measurable_fst.aemeasurable
  rw [show (Prod.fst : ℝ × ℝ → ℝ) = id ∘ Prod.fst from rfl, ← hv,
    bivariateGammaMeasure_map_fst hkB hkE hθB hθE hρ₀ hρ₁,
    variance_id_gammaMeasure hkB (inv_pos.mpr hθB), inv_pow, div_inv_eq_mul]

/-- Marginal variance `Var(Y_E) = k_E * θ_E ^ 2` under `bivariateGammaMeasure`. -/
theorem variance_snd_bivariateGammaMeasure {kB kE θB θE ρ : ℝ} (hkB : 0 < kB) (hkE : 0 < kE)
    (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    variance Prod.snd (bivariateGammaMeasure kB kE θB θE ρ) = kE * θE ^ 2 := by
  let _ := isProbabilityMeasure_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁
  let _ := isProbabilityMeasure_gammaMeasure hkE (inv_pos.mpr hθE)
  have hv := variance_map (X := id) (Y := Prod.snd) (μ := bivariateGammaMeasure kB kE θB θE ρ)
    aemeasurable_id measurable_snd.aemeasurable
  rw [show (Prod.snd : ℝ × ℝ → ℝ) = id ∘ Prod.snd from rfl, ← hv,
    bivariateGammaMeasure_map_snd hkB hkE hθB hθE hρ₀ hρ₁,
    variance_id_gammaMeasure hkE (inv_pos.mpr hθE), inv_pow, div_inv_eq_mul]

private lemma hasSum_weighted_shape_prod {kB kE ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    HasSum (fun p : ℕ × ℕ ↦
        bivariateGammaWeight kB kE ρ p.1 p.2 * (((p.1 : ℝ) + kB) * ((p.1 : ℝ) + (p.2 : ℝ) + kE)))
      ((kB * kE + ρ * kB) / (1 - ρ) ^ 2) := by
  have habs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ₁⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hA₀ := hasSum_ascPochhammer_div_factorial_mul_pow (a := kB) habs
  have hA₁ := hasSum_ascPochhammer_mul_add_div_factorial_mul_pow (a := kB) habs
  have hA₂ := hasSum_ascPochhammer_mul_add_mul_add_one_div_factorial_mul_pow (a := kB) habs
  have hB₀ := hasSum_ascPochhammer_div_factorial_mul_pow (a := kE - kB) habs
  have hB₁ := hasSum_ascPochhammer_mul_add_div_factorial_mul_pow (a := kE - kB) habs
  have hs₁ := (hA₂.mul hB₀ (summable_mul_of_summable_norm hA₂.summable.norm
    hB₀.summable.norm)).mul_left ((1 - ρ) ^ kE)
  have hs₂ := (hA₁.mul hB₀ (summable_mul_of_summable_norm hA₁.summable.norm
    hB₀.summable.norm)).mul_left ((1 - ρ) ^ kE)
  have hs₃ := (hA₁.mul hB₁ (summable_mul_of_summable_norm hA₁.summable.norm
    hB₁.summable.norm)).mul_left ((1 - ρ) ^ kE)
  have hcomb := (hs₁.sub hs₂).add hs₃
  have hsum_val :
      (1 - ρ) ^ kE * (kB * (kB + 1) / (1 - ρ) ^ (kB + 2) * (1 / (1 - ρ) ^ (kE - kB))) -
        (1 - ρ) ^ kE * (kB / (1 - ρ) ^ (kB + 1) * (1 / (1 - ρ) ^ (kE - kB))) +
        (1 - ρ) ^ kE * (kB / (1 - ρ) ^ (kB + 1) * ((kE - kB) / (1 - ρ) ^ (kE - kB + 1))) =
        (kB * kE + ρ * kB) / (1 - ρ) ^ 2 := by
    have hkB2 : (1 - ρ) ^ (kB + 2) = (1 - ρ) ^ kB * (1 - ρ) ^ 2 := by
      rw [Real.rpow_add h1ρ, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hkB1 : (1 - ρ) ^ (kB + 1) = (1 - ρ) ^ kB * (1 - ρ) := by
      rw [Real.rpow_add h1ρ, Real.rpow_one]
    have hkEB1 : (1 - ρ) ^ (kE - kB + 1) = (1 - ρ) ^ (kE - kB) * (1 - ρ) := by
      rw [Real.rpow_add h1ρ, Real.rpow_one]
    have hkE_split : (1 - ρ) ^ kE = (1 - ρ) ^ kB * (1 - ρ) ^ (kE - kB) := by
      rw [← Real.rpow_add h1ρ, add_sub_cancel]
    have h1 : (1 - ρ) ^ kB ≠ 0 := (Real.rpow_pos_of_pos h1ρ kB).ne'
    have h2 : (1 - ρ) ^ (kE - kB) ≠ 0 := (Real.rpow_pos_of_pos h1ρ _).ne'
    have h3 : 1 - ρ ≠ 0 := h1ρ.ne'
    rw [hkB2, hkB1, hkEB1, hkE_split]
    field_simp
    ring
  rw [hsum_val] at hcomb
  refine hcomb.congr_fun fun p ↦ ?_
  rw [bivariateGammaWeight_def, pow_add]
  ring

private lemma integral_mul_bivariateGammaMeasure_of_le {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hk : kB ≤ kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∫ x, x.1 * x.2 ∂bivariateGammaMeasure kB kE θB θE ρ = (kB * kE + ρ * kB) * θB * θE := by
  have hkE : 0 < kE := hkB.trans_le hk
  have hint : Integrable (fun x : ℝ × ℝ ↦ x.1 * x.2) (bivariateGammaMeasure kB kE θB θE ρ) :=
    (memLp_fst_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁).integrable_mul
      (memLp_snd_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁)
  rw [bivariateGammaMeasure_of_le hk] at hint ⊢
  rw [integral_sum_measure hint]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ₁
  have hrB : 0 < ((1 - ρ) * θB)⁻¹ := inv_pos.mpr (mul_pos h1ρ hθB)
  have hrE : 0 < ((1 - ρ) * θE)⁻¹ := inv_pos.mpr (mul_pos h1ρ hθE)
  have hcomp_int : ∀ p : ℕ × ℕ,
      (∫ x : ℝ × ℝ, x.1 * x.2 ∂bivariateGammaComponent kB kE θB θE ρ p.1 p.2) =
        ((p.1 : ℝ) + kB) * ((p.1 : ℝ) + (p.2 : ℝ) + kE) * (1 - ρ) ^ 2 * θB * θE := fun p ↦ by
    have h1 : 0 < (p.1 : ℝ) + kB := by linarith [Nat.cast_nonneg (α := ℝ) p.1]
    have h2 : 0 < (p.1 : ℝ) + (p.2 : ℝ) + kE := by
      linarith [Nat.cast_nonneg (α := ℝ) p.1, Nat.cast_nonneg (α := ℝ) p.2]
    rw [bivariateGammaComponent_def,
      show (fun x : ℝ × ℝ ↦ x.1 * x.2) = (fun x : ℝ × ℝ ↦ id x.1 * id x.2) from rfl,
      integral_prod_mul (id : ℝ → ℝ) (id : ℝ → ℝ)]
    simp only [id_eq]
    rw [integral_id_gammaMeasure h1 hrB, integral_id_gammaMeasure h2 hrE,
      div_inv_eq_mul, div_inv_eq_mul]
    ring
  have hsum := (hasSum_weighted_shape_prod (kB := kB) (kE := kE) hρ₀ hρ₁).mul_right
    ((1 - ρ) ^ 2 * θB * θE)
  have hval : (kB * kE + ρ * kB) / (1 - ρ) ^ 2 * ((1 - ρ) ^ 2 * θB * θE) =
      (kB * kE + ρ * kB) * θB * θE := by
    field_simp [h1ρ.ne']
  rw [hval] at hsum
  refine HasSum.tsum_eq (hsum.congr_fun fun p ↦ ?_)
  rw [integral_smul_measure, ENNReal.toReal_ofReal
      (bivariateGammaWeight_nonneg hkB.le hk hρ₀ hρ₁.le p.1 p.2), smul_eq_mul, hcomp_int p]
  ring

/-- Mixed second moment `E[Y_B * Y_E] = (k_B * k_E + ρ * min k_B k_E) * θ_B * θ_E`. -/
theorem integral_mul_bivariateGammaMeasure {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    ∫ x, x.1 * x.2 ∂bivariateGammaMeasure kB kE θB θE ρ =
      (kB * kE + ρ * min kB kE) * θB * θE := by
  rcases le_or_gt kB kE with hle | hgt
  · rw [min_eq_left hle]
    exact integral_mul_bivariateGammaMeasure_of_le hkB hle hθB hθE hρ₀ hρ₁
  · rw [min_eq_right hgt.le, bivariateGammaMeasure_of_gt hgt,
      integral_map measurable_swap.aemeasurable (by fun_prop)]
    simp only [Prod.snd_swap, Prod.fst_swap]
    have hswap := integral_mul_bivariateGammaMeasure_of_le hkE hgt.le hθE hθB hρ₀ hρ₁
    rw [show (∫ x : ℝ × ℝ, x.2 * x.1 ∂bivariateGammaMeasure kE kB θE θB ρ) =
        ∫ x : ℝ × ℝ, x.1 * x.2 ∂bivariateGammaMeasure kE kB θE θB ρ from
      integral_congr_ae (.of_forall fun x ↦ mul_comm x.2 x.1), hswap]
    ring

/-- Exact covariance `Cov(Y_B, Y_E) = ρ * min k_B k_E * θ_B * θ_E` of the correlated bivariate
Gamma pair. -/
theorem covariance_bivariateGammaMeasure {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    cov[Prod.fst, Prod.snd; bivariateGammaMeasure kB kE θB θE ρ] =
      ρ * min kB kE * θB * θE := by
  let _ := isProbabilityMeasure_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁
  rw [covariance_eq_sub
    (memLp_fst_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁)
    (memLp_snd_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁)]
  change ∫ x, x.1 * x.2 ∂bivariateGammaMeasure kB kE θB θE ρ -
      (∫ x, x.1 ∂bivariateGammaMeasure kB kE θB θE ρ) *
        (∫ x, x.2 ∂bivariateGammaMeasure kB kE θB θE ρ) = _
  rw [integral_mul_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁,
    integral_fst_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁,
    integral_snd_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁]
  ring

/-- Exact Pearson correlation coefficient of `(Y_B, Y_E)`:
`Cov(Y_B, Y_E) / √(Var(Y_B) * Var(Y_E)) = ρ * √(min k_B k_E / max k_B k_E)` (reducing to `ρ`
when `k_B = k_E`). -/
theorem correlation_bivariateGammaMeasure {kB kE θB θE ρ : ℝ}
    (hkB : 0 < kB) (hkE : 0 < kE) (hθB : 0 < θB) (hθE : 0 < θE) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    cov[Prod.fst, Prod.snd; bivariateGammaMeasure kB kE θB θE ρ] /
        Real.sqrt (variance Prod.fst (bivariateGammaMeasure kB kE θB θE ρ) *
          variance Prod.snd (bivariateGammaMeasure kB kE θB θE ρ)) =
      ρ * Real.sqrt (min kB kE / max kB kE) := by
  rw [covariance_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁,
    variance_fst_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁,
    variance_snd_bivariateGammaMeasure hkB hkE hθB hθE hρ₀ hρ₁]
  have hmin_pos : 0 < min kB kE := lt_min hkB hkE
  have hmax_pos : 0 < max kB kE := lt_max_of_lt_left hkB
  have hprod_k : kB * kE = min kB kE * max kB kE := (min_mul_max kB kE).symm
  have hsq : Real.sqrt ((kB * θB ^ 2) * (kE * θE ^ 2)) =
      Real.sqrt (min kB kE * max kB kE) * (θB * θE) := by
    rw [show (kB * θB ^ 2) * (kE * θE ^ 2) = (kB * kE) * (θB * θE) ^ 2 by ring,
      hprod_k, Real.sqrt_mul (mul_nonneg hmin_pos.le hmax_pos.le),
      Real.sqrt_sq (mul_nonneg hθB.le hθE.le)]
  rw [hsq, Real.sqrt_div hmin_pos.le, Real.sqrt_mul hmin_pos.le]
  have h1 : Real.sqrt (min kB kE) ≠ 0 := (Real.sqrt_pos.mpr hmin_pos).ne'
  have h2 : Real.sqrt (max kB kE) ≠ 0 := (Real.sqrt_pos.mpr hmax_pos).ne'
  calc ρ * min kB kE * θB * θE / (Real.sqrt (min kB kE) * Real.sqrt (max kB kE) * (θB * θE))
      = ρ * (Real.sqrt (min kB kE) * Real.sqrt (min kB kE)) * θB * θE /
          (Real.sqrt (min kB kE) * Real.sqrt (max kB kE) * (θB * θE)) := by
          rw [Real.mul_self_sqrt hmin_pos.le]
    _ = ρ * (Real.sqrt (min kB kE) / Real.sqrt (max kB kE)) := by
          field_simp [h1, h2, hθB.ne', hθE.ne']

end Papers.arxiv_2608_29414
