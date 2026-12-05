module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_21899.MosqueraShmerkin
public import Papers.arxiv_2610_21899.SelfSimilarMeasure
public import Papers.arxiv_2610_21899.Setting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The Cantor $1/8$ Measure, Digit Sparsity, and Smooth Pushforward Fourier Decay

This module formalizes the Cantor $1/8$ homogeneous self-similar measure, its coding injectivity,
atomlessness, and dyadic-digit sparsity, together with the strictly convex smooth map
$g(\omega) = \sqrt{\omega^2/4 + 1/4}$ and polynomial Fourier decay of $g_* \mu_8$ for Ralf Stephan,
*"Isaac's Condition (TU) is false"* (`arXiv:2610.21899v1`), unconditionally under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2610_21899.coinPMF`, `Papers.arxiv_2610_21899.cantor8Trans`,
  `Papers.arxiv_2610_21899.cantor8`, `Papers.arxiv_2610_21899.mu8`: the fair-coin PMF on
  `Fin 2`, translations `0, 1`, base-`8` coding map `cantor8`, and Cantor `1 / 8` probability
  measure `mu8`.
* `Papers.arxiv_2610_21899.pow8_cantor8_decomp`,
  `Papers.arxiv_2610_21899.floor_pow8_cantor8`,
  `Papers.arxiv_2610_21899.cantor8_injective`,
  `Papers.arxiv_2610_21899.mu8_singleton`,
  `Papers.arxiv_2610_21899.nullSingletonClass_mu8`,
  `Papers.arxiv_2610_21899.bdig_cantor8_off`,
  `Papers.arxiv_2610_21899.cnt_cantor8_le`,
  `Papers.arxiv_2610_21899.freq_half_cantor8_le`,
  `Papers.arxiv_2610_21899.limsup_freq_half_cantor8_le`: injectivity of the coding map,
  non-atomicity of `mu8`, vanishing of off-multiple-of-`3` binary digits, and upper frequency bounds
  for `cantor8 ι / 2`.
* `Papers.arxiv_2610_21899.gB`, `Papers.arxiv_2610_21899.contDiff_infty_gB`,
  `Papers.arxiv_2610_21899.contDiff_gB`, `Papers.arxiv_2610_21899.deriv_gB`,
  `Papers.arxiv_2610_21899.deriv_deriv_gB`,
  `Papers.arxiv_2610_21899.deriv_deriv_gB_pos`,
  `Papers.arxiv_2610_21899.fourierDecay_gB_mu8`: smoothness, strict convexity, and polynomial
  Fourier decay of `mu8.map gB`.

## Source correspondence

* `paper-Isaac-TU.tex`:
  * Construction of $\mu = \mu^p_{a,t}$ with $a = 1/8$, $t = (0, 1)$, $p = (1/2, 1/2)$ —
    `coinPMF`, `cantor8Trans`, `cantor8`, `mu8`, `ae_mem_range_cantor8_mu8`.
  * `\label{lem:cantor}` — `pow8_cantor8_decomp`, `floor_pow8_cantor8`, `cantor8_injective`,
    `mu8_singleton`, `nullSingletonClass_mu8`, `bdig_cantor8_off`, `cnt_cantor8_le`.
  * Convex diffeomorphism $g(\omega) = \sqrt{\omega^2 / 4 + 1 / 4}$, frequency bound on
    $f_N(\omega / 2)$, and polynomial Fourier decay of $g_* \mu$ in the second proof of
    `\label{thm:main}` — `freq_half_cantor8_le_one_third`, `freq_half_cantor8_le_add`,
    `freq_half_cantor8_le`, `limsup_freq_half_cantor8_le_one_third`, `limsup_freq_half_cantor8_le`,
    `gB`, `contDiff_infty_gB`, `contDiff_gB`, `deriv_gB`, `deriv_deriv_gB`, `deriv_deriv_gB_pos`,
    `fourierDecay_gB_mu8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_21899

open Filter Finset MeasureTheory
open scoped ENNReal Topology

/-! ### Fair-coin PMF, Cantor $1/8$ coding map, and Cantor $1/8$ measure -/

private lemma sum_coin_weights : ∑ _ : Fin 2, (1 / 2 : ℝ≥0∞) = 1 := by
  rw [Fin.sum_univ_two, ENNReal.add_halves]

/-- The fair-coin probability mass function on `Fin 2`, assigning mass `1 / 2` to each digit. -/
noncomputable def coinPMF : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞)) sum_coin_weights

/-- Each digit `i : Fin 2` has probability `1 / 2` under `coinPMF`. -/
@[simp, grind =]
theorem coinPMF_apply (i : Fin 2) : coinPMF i = 1 / 2 := by
  exact PMF.ofFintype_apply sum_coin_weights i

/-- Every digit in `Fin 2` has strictly positive probability under `coinPMF`. -/
theorem coinPMF_ne_zero (i : Fin 2) : coinPMF i ≠ 0 := by
  rw [coinPMF_apply]
  simp

/-- Translation vector `t = (0, 1)` on `Fin 2` for the Cantor `1 / 8` self-similar system. -/
def cantor8Trans (i : Fin 2) : ℝ :=
  ((i : ℕ) : ℝ)

/-- Definitional unfolding of `cantor8Trans`. -/
theorem cantor8Trans_def : cantor8Trans = fun i : Fin 2 ↦ ((i : ℕ) : ℝ) := by
  rfl

/-- Evaluation of `cantor8Trans` on `i : Fin 2`. -/
@[simp, grind =]
theorem cantor8Trans_apply (i : Fin 2) : cantor8Trans i = ((i : ℕ) : ℝ) := by
  rfl

/-- The Cantor `1 / 8` coding map `ι ↦ ∑' k, ι k * 8 ^ (-(k + 1))`. -/
noncomputable def cantor8 (ι : ℕ → Fin 2) : ℝ :=
  ssCoding cantor8Trans (1 / 8) ι

/-- Definitional unfolding of `cantor8`. -/
theorem cantor8_def (ι : ℕ → Fin 2) : cantor8 ι = ssCoding cantor8Trans (1 / 8) ι := by
  rfl

/-- Series representation of `cantor8 ι` using negative integer powers of `8`. -/
theorem cantor8_eq_tsum (ι : ℕ → Fin 2) :
    cantor8 ι = ∑' k : ℕ, ((ι k : ℕ) : ℝ) * (8 : ℝ) ^ (-(k + 1 : ℤ)) := by
  rw [cantor8_def, ssCoding_def]
  refine tsum_congr fun k ↦ ?_
  rw [cantor8Trans_apply, one_div, inv_pow, ← zpow_natCast (8 : ℝ) (k + 1), ← zpow_neg]
  push_cast
  rfl

/-- The Cantor `1 / 8` homogeneous self-similar probability measure on `ℝ`. -/
noncomputable def mu8 : Measure ℝ :=
  ssMeasure coinPMF cantor8Trans (1 / 8)

/-- Definitional unfolding of `mu8`. -/
theorem mu8_def : mu8 = ssMeasure coinPMF cantor8Trans (1 / 8) := by
  rfl

/-- `mu8` is a Borel probability measure on `ℝ`. -/
instance isProbabilityMeasure_mu8 : IsProbabilityMeasure mu8 := by
  rw [mu8_def]
  infer_instance

private lemma abs_one_eighth_lt_one : |(1 / 8 : ℝ)| < 1 := by
  norm_num

/-- Continuity of the Cantor `1 / 8` coding map on the product space `ℕ → Fin 2`. -/
theorem continuous_cantor8 : Continuous cantor8 := by
  have heq : cantor8 = ssCoding cantor8Trans (1 / 8) := rfl
  rw [heq]
  exact continuous_ssCoding cantor8Trans abs_one_eighth_lt_one

/-- Measurability of the Cantor `1 / 8` coding map. -/
theorem measurable_cantor8 : Measurable cantor8 := by
  have heq : cantor8 = ssCoding cantor8Trans (1 / 8) := rfl
  rw [heq]
  exact measurable_ssCoding cantor8Trans abs_one_eighth_lt_one

/-- Every point `cantor8 ι` is nonnegative. -/
theorem cantor8_nonneg (ι : ℕ → Fin 2) : 0 ≤ cantor8 ι := by
  rw [cantor8_def, ssCoding_def]
  refine tsum_nonneg fun k ↦ ?_
  rw [cantor8Trans_apply]
  positivity

/-- Every point `cantor8 ι` is at most `1 / 7`. -/
theorem cantor8_le_one_seventh (ι : ℕ → Fin 2) : cantor8 ι ≤ 1 / 7 := by
  rw [cantor8_def, ssCoding_def]
  have hgeom : HasSum (fun k : ℕ ↦ (1 / 8 : ℝ) ^ (k + 1)) (1 / 7) := by
    have h0 := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (1 / 8 : ℝ)
    have hval : (1 / 8 : ℝ) * (1 - 1 / 8)⁻¹ = 1 / 7 := by norm_num
    rw [hval] at h0
    simpa [pow_succ'] using h0
  calc
    (∑' k : ℕ, cantor8Trans (ι k) * (1 / 8 : ℝ) ^ (k + 1))
      ≤ ∑' k : ℕ, (1 / 8 : ℝ) ^ (k + 1) := by
        refine (summable_ssCoding cantor8Trans abs_one_eighth_lt_one ι).tsum_le_tsum
          (fun k ↦ ?_) hgeom.summable
        rw [cantor8Trans_apply]
        have hle1 : ((ι k : ℕ) : ℝ) ≤ 1 := by
          have hk : (ι k : ℕ) ≤ 1 := Nat.lt_succ_iff.mp (ι k).isLt
          exact_mod_cast hk
        calc
          ((ι k : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1) ≤ 1 * (1 / 8 : ℝ) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right hle1 (by positivity)
          _ = (1 / 8 : ℝ) ^ (k + 1) := one_mul _
    _ = 1 / 7 := hgeom.tsum_eq

/-- `mu8`-almost every real number lies in the Cantor `1 / 8` set `Set.range cantor8`. -/
theorem ae_mem_range_cantor8_mu8 : ∀ᵐ ω ∂mu8, ω ∈ Set.range cantor8 := by
  have hmeas : MeasurableSet (Set.range cantor8) :=
    (isCompact_range continuous_cantor8).isClosed.measurableSet
  have heq : ssCoding cantor8Trans (1 / 8) = cantor8 := rfl
  rw [ae_iff, mu8_def, ssMeasure_def, heq]
  have hcomp : {a : ℝ | a ∉ Set.range cantor8} = (Set.range cantor8)ᶜ := rfl
  rw [hcomp, Measure.map_apply measurable_cantor8 hmeas.compl]
  have hpre : cantor8 ⁻¹' (Set.range cantor8)ᶜ = ∅ := by
    ext ι
    simp
  rw [hpre, measure_empty]

/-! ### Coding injectivity, atomlessness, and dyadic-digit sparsity -/

/-- Exact base-`8` shift decomposition of `8 ^ m * cantor8 ι` into an integer prefix sum plus the
shifted remainder `cantor8 (fun k ↦ ι (m + k))`. -/
theorem pow8_cantor8_decomp (ι : ℕ → Fin 2) (m : ℕ) :
    (8 : ℝ) ^ m * cantor8 ι =
      (∑ k ∈ Finset.range m, ((ι k : ℕ) : ℝ) * (8 : ℝ) ^ (m - 1 - k)) +
        cantor8 (fun k ↦ ι (m + k)) := by
  rw [cantor8_def, ssCoding_eq_ssPrefix_add_shift cantor8Trans (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) m ι, mul_add]
  congr 1
  · rw [ssPrefix_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    rw [cantor8Trans_apply]
    have hpow : (8 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    calc
      (8 : ℝ) ^ m * (((ι k : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1))
        = (8 : ℝ) ^ (m - 1 - k) * (8 : ℝ) ^ (k + 1) *
            (((ι k : ℕ) : ℝ) * (1 / 8 : ℝ) ^ (k + 1)) := by
          rw [← pow_add, show m - 1 - k + (k + 1) = m by omega]
      _ = ((ι k : ℕ) : ℝ) * (8 : ℝ) ^ (m - 1 - k) := by
          rw [one_div_pow]
          field_simp [hpow]
  · rw [← mul_assoc, ← mul_pow]
    norm_num [cantor8_def]

/-- Exact integer floor of `8 ^ m * cantor8 ι` as the base-`8` digit prefix of length `m`. -/
theorem floor_pow8_cantor8 (ι : ℕ → Fin 2) (m : ℕ) :
    ⌊(8 : ℝ) ^ m * cantor8 ι⌋ =
      ∑ k ∈ Finset.range m, ((ι k : ℕ) : ℤ) * (8 : ℤ) ^ (m - 1 - k) := by
  let S : ℤ := ∑ k ∈ Finset.range m, ((ι k : ℕ) : ℤ) * (8 : ℤ) ^ (m - 1 - k)
  let R : ℝ := cantor8 (fun k ↦ ι (m + k))
  have hdecomp : (8 : ℝ) ^ m * cantor8 ι = (S : ℝ) + R := by
    rw [pow8_cantor8_decomp ι m]
    dsimp [S, R]
    push_cast
    rfl
  have hR0 : 0 ≤ R := cantor8_nonneg _
  have hR1 : R < 1 := lt_of_le_of_lt (cantor8_le_one_seventh _) (by norm_num)
  rw [hdecomp, Int.floor_eq_iff]
  exact ⟨by linarith, by linarith⟩

/-- The Cantor `1 / 8` coding map `cantor8 : (ℕ → Fin 2) → ℝ` is injective. -/
theorem cantor8_injective : Function.Injective cantor8 := by
  have hmod : ∀ (ι : ℕ → Fin 2) (k : ℕ),
      ⌊(8 : ℝ) ^ (k + 1) * cantor8 ι⌋ % 8 = ((ι k : ℕ) : ℤ) := by
    intro ι k
    rw [floor_pow8_cantor8 ι (k + 1), Finset.sum_range_succ]
    have hlast : ((ι k : ℕ) : ℤ) * (8 : ℤ) ^ (k + 1 - 1 - k) = ((ι k : ℕ) : ℤ) := by
      rw [show k + 1 - 1 - k = 0 by omega, pow_zero, mul_one]
    have hdiv : (8 : ℤ) ∣ ∑ j ∈ Finset.range k, ((ι j : ℕ) : ℤ) * (8 : ℤ) ^ (k + 1 - 1 - j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left 8 _) _
    obtain ⟨q, hq⟩ := hdiv
    rw [hq, hlast, Int.mul_add_emod_self_left]
    have hlt : (ι k : ℕ) < 2 := (ι k).isLt
    omega
  intro ι₁ ι₂ heq
  funext k
  have h1 := hmod ι₁ k
  have h2 := hmod ι₂ k
  rw [heq] at h1
  have hval : (ι₁ k : ℕ) = (ι₂ k : ℕ) := by omega
  exact Fin.ext hval

/-- Every singleton `{x}` has `mu8`-measure zero (i.e., `mu8` has no atoms). -/
theorem mu8_singleton (x : ℝ) : mu8 {x} = 0 := by
  let ν : Measure (ℕ → Fin 2) := Measure.infinitePi fun _ : ℕ ↦ coinPMF.toMeasure
  have heq : ssCoding cantor8Trans (1 / 8) = cantor8 := rfl
  have hmap : mu8 {x} = ν (cantor8 ⁻¹' {x}) := by
    rw [mu8_def, ssMeasure_def, heq]
    exact Measure.map_apply measurable_cantor8 (measurableSet_singleton x)
  rw [hmap]
  by_cases hne : (cantor8 ⁻¹' {x}).Nonempty
  · obtain ⟨ι₀, hι₀⟩ := hne
    have hpre : cantor8 ⁻¹' {x} = {ι₀} := by
      ext ι
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h ↦ cantor8_injective (h.trans hι₀.symm), fun h ↦ h ▸ hι₀⟩
    rw [hpre]
    have hle : ∀ n : ℕ, ν {ι₀} ≤ (1 / 2 : ℝ≥0∞) ^ n := fun n ↦ by
      have hsub : ({ι₀} : Set (ℕ → Fin 2)) ⊆ Set.pi (Finset.range n) (fun k ↦ {ι₀ k}) := by
        intro ι hι k _
        rw [Set.mem_singleton_iff] at hι ⊢
        rw [hι]
      calc
        ν {ι₀} ≤ ν (Set.pi (Finset.range n) (fun k ↦ {ι₀ k})) := measure_mono hsub
        _ = ∏ k ∈ Finset.range n, coinPMF.toMeasure {ι₀ k} :=
          Measure.infinitePi_pi _ fun k _ ↦ measurableSet_singleton (ι₀ k)
        _ = ∏ _k ∈ Finset.range n, (1 / 2 : ℝ≥0∞) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [coinPMF.toMeasure_apply_singleton _ (measurableSet_singleton _), coinPMF_apply]
        _ = (1 / 2 : ℝ≥0∞) ^ n := by simp
    have htend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_antisymm (ge_of_tendsto' htend hle) bot_le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

/-- `mu8` is a non-atomic Borel measure on `ℝ` (`NullSingletonClass mu8`). -/
instance nullSingletonClass_mu8 : NullSingletonClass mu8 :=
  ⟨mu8_singleton⟩

/-- Every dyadic coordinate `bdig (cantor8 ι) k` with `¬ (3 ∣ k)` equals `0`. -/
theorem bdig_cantor8_off (ι : ℕ → Fin 2) {k : ℕ} (hk : ¬ (3 ∣ k)) :
    bdig (cantor8 ι) k = 0 := by
  let m : ℕ := k / 3
  let r : ℕ := k % 3
  have hr_cases : r = 1 ∨ r = 2 := by omega
  have hk_eq : k = 3 * m + r := by omega
  let S : ℤ := ∑ j ∈ Finset.range m, ((ι j : ℕ) : ℤ) * (8 : ℤ) ^ (m - 1 - j)
  let R : ℝ := cantor8 (fun j ↦ ι (m + j))
  have hdecomp : (8 : ℝ) ^ m * cantor8 ι = (S : ℝ) + R := by
    rw [pow8_cantor8_decomp ι m]
    dsimp [S, R]
    push_cast
    rfl
  have h2pow : (2 : ℝ) ^ k * cantor8 ι = (((2 : ℤ) ^ r * S : ℤ) : ℝ) + (2 : ℝ) ^ r * R := by
    have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (8 : ℝ) ^ m := by
      rw [hk_eq, pow_add, pow_mul]
      norm_num
      ring
    rw [hpow, mul_assoc, hdecomp, mul_add]
    push_cast
    ring
  have hR0 : 0 ≤ R := cantor8_nonneg _
  have hR_le : R ≤ 1 / 7 := cantor8_le_one_seventh _
  have h2r_le : (2 : ℝ) ^ r ≤ 4 := by
    rcases hr_cases with hr | hr <;> rw [hr] <;> norm_num
  have hrem0 : 0 ≤ (2 : ℝ) ^ r * R := mul_nonneg (by positivity) hR0
  have hrem1 : (2 : ℝ) ^ r * R < 1 := by nlinarith
  have hfl : ⌊(2 : ℝ) ^ k * cantor8 ι⌋ = (2 : ℤ) ^ r * S := by
    rw [h2pow, Int.floor_eq_iff]
    exact ⟨by linarith, by linarith⟩
  rw [bdig_def, hfl]
  rcases hr_cases with hr | hr <;> rw [hr] <;> omega

/-- Partial `1`-digit count of `cantor8 ι` satisfies `cnt (cantor8 ι) N ≤ ⌊N / 3⌋` for all `N`. -/
theorem cnt_cantor8_le (ι : ℕ → Fin 2) (N : ℕ) :
    cnt (cantor8 ι) N ≤ ((N / 3 : ℕ) : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [cnt_succ]
    by_cases h3 : 3 ∣ N + 1
    · have hdiv : (N + 1) / 3 = N / 3 + 1 := by omega
      have hb := bdig_le_one (cantor8 ι) (N + 1)
      have hcast : (((N + 1) / 3 : ℕ) : ℤ) = ((N / 3 : ℕ) : ℤ) + 1 := by
        rw [hdiv, Nat.cast_add, Nat.cast_one]
      linarith
    · have hdiv : (N + 1) / 3 = N / 3 := by omega
      rw [bdig_cantor8_off ι h3, add_zero, hdiv]
      exact ih

/-- Dividing `cantor8 ι` by `2` shifts its partial `1`-digit count down by one index:
`cnt (cantor8 ι / 2) (N + 1) = cnt (cantor8 ι) N`. -/
theorem cnt_half_cantor8_succ (ι : ℕ → Fin 2) (N : ℕ) :
    cnt (cantor8 ι / 2) (N + 1) = cnt (cantor8 ι) N := by
  induction N with
  | zero =>
    rw [cnt_succ, cnt_zero, cnt_zero, zero_add, bdig_div_two, bdig_def, pow_zero, one_mul]
    have h0 : 0 ≤ cantor8 ι := cantor8_nonneg ι
    have h1 : cantor8 ι < 1 := lt_of_le_of_lt (cantor8_le_one_seventh ι) (by norm_num)
    have hfl : ⌊cantor8 ι⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simp [h0], by simp [h1]⟩
    rw [hfl]
    omega
  | succ N ih =>
    rw [cnt_succ (cantor8 ι / 2) (N + 1), cnt_succ (cantor8 ι) N, ih, bdig_div_two]

/-- For every `N`, `freq (cantor8 ι / 2) N ≤ 1 / 3`. -/
theorem freq_half_cantor8_le_one_third (ι : ℕ → Fin 2) (N : ℕ) :
    freq (cantor8 ι / 2) N ≤ 1 / 3 := by
  cases N with
  | zero =>
    rw [freq_zero]
    norm_num
  | succ M =>
    rw [freq_def, cnt_half_cantor8_succ]
    have hNpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hNpos]
    have hcnt : cnt (cantor8 ι) M ≤ ((M / 3 : ℕ) : ℤ) := cnt_cantor8_le ι M
    have hcntR : (cnt (cantor8 ι) M : ℝ) ≤ ((M / 3 : ℕ) : ℝ) := by
      have h1 : (cnt (cantor8 ι) M : ℝ) ≤ ((((M / 3 : ℕ) : ℤ)) : ℝ) :=
        Int.cast_le.mpr hcnt
      rwa [Int.cast_natCast] at h1
    have hdiv3 : 3 * (M / 3) ≤ M := Nat.mul_div_le M 3
    have hdiv3R : (3 : ℝ) * ((M / 3 : ℕ) : ℝ) ≤ (M : ℝ) := by
      have h1 : ((3 * (M / 3) : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hdiv3
      rwa [Nat.cast_mul, Nat.cast_ofNat] at h1
    have hM1 : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by rw [Nat.cast_add, Nat.cast_one]
    linarith

/-- For every `1 ≤ N`, `freq (cantor8 ι / 2) N ≤ 1 / 3 + 2 / N`. -/
theorem freq_half_cantor8_le_add (ι : ℕ → Fin 2) {N : ℕ} (hN : 1 ≤ N) :
    freq (cantor8 ι / 2) N ≤ 1 / 3 + 2 / (N : ℝ) := by
  have hshift : |cnt (cantor8 ι / 2) N - cnt (cantor8 ι) N| ≤ ((0 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ) :=
    abs_cnt_sub_le (a := cantor8 ι / 2) (b := cantor8 ι) (s := 1) (K := 0)
      (fun k _ ↦ bdig_div_two (cantor8 ι) k) N
  have hcnt_le : cnt (cantor8 ι / 2) N ≤ ((N / 3 : ℕ) : ℤ) + 2 := by
    have habs := (abs_le.mp hshift).2
    have hcant := cnt_cantor8_le ι N
    omega
  have hcntR : (cnt (cantor8 ι / 2) N : ℝ) ≤ ((N / 3 : ℕ) : ℝ) + 2 := by
    have h1 : (cnt (cantor8 ι / 2) N : ℝ) ≤ ((((N / 3 : ℕ) : ℤ) + 2 : ℤ) : ℝ) :=
      Int.cast_le.mpr hcnt_le
    rwa [Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at h1
  have hdiv3 : 3 * (N / 3) ≤ N := Nat.mul_div_le N 3
  have hdiv3R : (3 : ℝ) * ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have h1 : ((3 * (N / 3) : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hdiv3
    rwa [Nat.cast_mul, Nat.cast_ofNat] at h1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [freq_def, div_le_iff₀ hNpos]
  have hrhs : (1 / 3 + 2 / (N : ℝ)) * (N : ℝ) = (N : ℝ) / 3 + 2 := by
    field_simp [hNpos.ne']
  linarith

/-- For every `30 ≤ N`, `freq (cantor8 ι / 2) N ≤ 2 / 5`. -/
theorem freq_half_cantor8_le (ι : ℕ → Fin 2) {N : ℕ} (hN : 30 ≤ N) :
    freq (cantor8 ι / 2) N ≤ 2 / 5 := by
  have h1 := freq_half_cantor8_le_add ι (by omega : 1 ≤ N)
  have hNge : (30 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hdiv : 2 / (N : ℝ) ≤ 2 / 30 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The upper relative frequency of `1`s in `cantor8 ι / 2` is at most `1 / 3`. -/
theorem limsup_freq_half_cantor8_le_one_third (ι : ℕ → Fin 2) :
    Filter.limsup (freq (cantor8 ι / 2)) Filter.atTop ≤ 1 / 3 :=
  Filter.limsup_le_of_le (isCoboundedUnder_freq (cantor8 ι / 2) id)
    (Filter.Eventually.of_forall fun N ↦ freq_half_cantor8_le_one_third ι N)

/-- The upper relative frequency of `1`s in `cantor8 ι / 2` is at most `2 / 5`. -/
theorem limsup_freq_half_cantor8_le (ι : ℕ → Fin 2) :
    Filter.limsup (freq (cantor8 ι / 2)) Filter.atTop ≤ 2 / 5 :=
  (limsup_freq_half_cantor8_le_one_third ι).trans (by norm_num)

/-! ### Convex diffeomorphism $g(\omega) = \sqrt{\omega^2 / 4 + 1 / 4}$ and Fourier decay -/

/-- The smooth strictly convex map `gB ω = √(ω ^ 2 / 4 + 1 / 4)`. -/
noncomputable def gB (ω : ℝ) : ℝ :=
  Real.sqrt (ω ^ 2 / 4 + 1 / 4)

/-- Definitional unfolding of `gB`. -/
theorem gB_def (ω : ℝ) : gB ω = Real.sqrt (ω ^ 2 / 4 + 1 / 4) := by
  rfl

private lemma gB_radicand_pos (ω : ℝ) : 0 < ω ^ 2 / 4 + 1 / 4 := by
  nlinarith [sq_nonneg ω]

/-- `gB ω` is strictly positive for all `ω : ℝ`. -/
theorem gB_pos (ω : ℝ) : 0 < gB ω := by
  rw [gB_def]
  exact Real.sqrt_pos.mpr (gB_radicand_pos ω)

/-- Squaring `gB ω` recovers `ω ^ 2 / 4 + 1 / 4`. -/
theorem gB_sq (ω : ℝ) : gB ω ^ 2 = ω ^ 2 / 4 + 1 / 4 := by
  rw [gB_def]
  exact Real.sq_sqrt (gB_radicand_pos ω).le

/-- The map `gB` is infinitely differentiable (`C^∞`) on `ℝ`. -/
theorem contDiff_infty_gB : ContDiff ℝ (⊤ : ℕ∞) gB := by
  have heq : gB = fun ω : ℝ ↦ Real.sqrt (ω ^ 2 / 4 + 1 / 4) := rfl
  rw [heq]
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun ω : ℝ ↦ ω ^ 2 / 4 + 1 / 4) :=
    ((contDiff_id.pow 2).div_const 4).add contDiff_const
  exact hpoly.sqrt fun ω ↦ (gB_radicand_pos ω).ne'

/-- The map `gB` is `C²` on `ℝ`. -/
theorem contDiff_gB : ContDiff ℝ 2 gB :=
  contDiff_infty_gB.of_le (by simp)

/-- Continuity of `gB`. -/
theorem continuous_gB : Continuous gB :=
  contDiff_gB.continuous

/-- Measurability of `gB`. -/
theorem measurable_gB : Measurable gB :=
  continuous_gB.measurable

private lemma hasDerivAt_gB (ω : ℝ) : HasDerivAt gB (ω / (4 * gB ω)) ω := by
  have hinner : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 + 1 / 4) (ω / 2) ω := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ω) ω := by
      simpa using (hasDerivAt_pow 2 ω)
    have hdiv : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4) ((2 * ω) / 4) ω := hsq.div_const 4
    have hadd : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 4 + 1 / 4) ((2 * ω) / 4 + 0) ω :=
      hdiv.add (hasDerivAt_const ω (1 / 4 : ℝ))
    have hval : (2 * ω) / 4 + 0 = ω / 2 := by ring
    rwa [hval] at hadd
  have hsqrt : HasDerivAt ((fun y : ℝ ↦ Real.sqrt y) ∘ fun x : ℝ ↦ x ^ 2 / 4 + 1 / 4)
      (1 / (2 * Real.sqrt (ω ^ 2 / 4 + 1 / 4)) * (ω / 2)) ω :=
    (Real.hasDerivAt_sqrt (gB_radicand_pos ω).ne').comp ω hinner
  have hfun : ((fun y : ℝ ↦ Real.sqrt y) ∘ fun x : ℝ ↦ x ^ 2 / 4 + 1 / 4) = gB := rfl
  have hpos : gB ω ≠ 0 := (gB_pos ω).ne'
  have hval : 1 / (2 * Real.sqrt (ω ^ 2 / 4 + 1 / 4)) * (ω / 2) = ω / (4 * gB ω) := by
    rw [← gB_def ω]
    field_simp [hpos]
    ring
  rwa [hfun, hval] at hsqrt

/-- First derivative formula `deriv gB ω = ω / (4 * gB ω)`. -/
theorem deriv_gB (ω : ℝ) : deriv gB ω = ω / (4 * gB ω) :=
  (hasDerivAt_gB ω).deriv

/-- Second derivative formula `deriv (deriv gB) ω = 1 / (16 * gB ω ^ 3)`. -/
theorem deriv_deriv_gB (ω : ℝ) : deriv (deriv gB) ω = 1 / (16 * gB ω ^ 3) := by
  have hfun : deriv gB = fun x : ℝ ↦ x / (4 * gB x) := funext deriv_gB
  rw [hfun]
  have hgpos : gB ω ≠ 0 := (gB_pos ω).ne'
  have hdenom : HasDerivAt (fun x : ℝ ↦ 4 * gB x) (4 * (ω / (4 * gB ω))) ω :=
    (hasDerivAt_gB ω).const_mul 4
  have hquot :
      HasDerivAt (fun x : ℝ ↦ x / (4 * gB x))
        ((1 * (4 * gB ω) - ω * (4 * (ω / (4 * gB ω)))) / (4 * gB ω) ^ 2) ω :=
    (hasDerivAt_id ω).div hdenom (mul_ne_zero (by norm_num) hgpos)
  rw [hquot.deriv]
  have hsq : gB ω ^ 2 = ω ^ 2 / 4 + 1 / 4 := gB_sq ω
  field_simp [hgpos]
  nlinarith [hsq]

/-- Strict convexity of `gB`: `0 < deriv (deriv gB) ω` for all `ω : ℝ`. -/
theorem deriv_deriv_gB_pos (ω : ℝ) : 0 < deriv (deriv gB) ω := by
  rw [deriv_deriv_gB]
  have hpos : 0 < gB ω := gB_pos ω
  positivity

/-- Polynomial Fourier decay of the pushforward `mu8.map gB` of the Cantor `1 / 8` measure under
`gB`. -/
theorem fourierDecay_gB_mu8 :
    ∃ σ > (0 : ℝ), ∃ C > (0 : ℝ), ∀ u : ℝ, 1 ≤ |u| →
      ‖fourierStieltjes (mu8.map gB) u‖ ≤ C * |u| ^ (-σ) := by
  have hno : NullSingletonClass (ssMeasure coinPMF cantor8Trans (1 / 8)) := by
    rw [← mu8_def]
    exact nullSingletonClass_mu8
  have h := fourierDecay_smoothImage (p := coinPMF) (t := cantor8Trans) (a := (1 / 8 : ℝ))
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1)
    coinPMF_ne_zero hno contDiff_gB deriv_deriv_gB_pos
  simpa [mu8_def] using h

end Papers.arxiv_2610_21899
