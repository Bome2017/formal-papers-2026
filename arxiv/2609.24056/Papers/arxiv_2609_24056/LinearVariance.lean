module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy Sudijono, "A Linear Variance Bound
   for Ballistic Deposition", arXiv:2609.24056, https://arxiv.org/abs/2609.24056. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2609_24056.HittingConcentration
public import Papers.arxiv_2609_24056.InfiniteVolumeDuality
public import Papers.arxiv_2609_24056.MeanSpacings

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Concentration of `H_t`, Infinite-Volume Limit, and Linear Variance Bound

This module completes the proof of Theorem 1 (`thm:linear_variance_bound`) by inverting the hitting
time concentration bounds (`prop:exponential_concentration_hitting_times`) via the mean spacing
lower bounds (`lemma:mean_spacings`), transferring to `𝔼 H_t` on finite boxes
(`eq:concentration_on_H_t`), passing to the infinite-volume limit on `ℤ^d` via the finite-box
coupling estimate (`eq:infinite_volume_coupling`), transferring to ballistic deposition from a flat
initial configuration via infinite-volume Penrose duality (`eq:duality_reexpressed`), and
integrating the resulting Bernstein-type tail bound to obtain `Var(f(t, 0)) ≤ C_d t` for `t ≥ 1`.

## Main declarations

* `Papers.«arxiv-2609.24056».integrable_naUnifHeight_seed`: `L¹` integrability of finite-box
  `naUnifHeight` started from a seed.
* `Papers.«arxiv-2609.24056».unifHeight_concentration`: box-uniform Bernstein concentration
  (`eq:concentration_on_H_t`) for `naUnifHeight` around `𝔼[H_t]`.
* `Papers.«arxiv-2609.24056».naInfHeight_concentration`: infinite-volume Bernstein concentration
  (`eq:concentration_on_H_t` on `ℤ^d`) for `naInfHeight`.
* `Papers.«arxiv-2609.24056».memLp_two_naInfHeight_seed`,
  `Papers.«arxiv-2609.24056».integrable_bdInfHeightAt_flat_zero`,
  `Papers.«arxiv-2609.24056».memLp_two_bdInfHeightAt_flat_zero`: `L¹` and `L²` integrability on
  `ℤ^d`.
* `Papers.«arxiv-2609.24056».linear_variance_bound`: Theorem 1 (`thm:linear_variance_bound`),
  establishing `eq:bernstein_type_bound_on_height` and `eq:bd_linear_variance`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.24056`):
- Theorem 1 (`thm:linear_variance_bound`, L45–57)
- `eq:bernstein_type_bound_on_height` (L49–51), `eq:bd_linear_variance` (L54–56)
- `eq:concentration_on_H_t` and proof of Theorem 1 (L425–487).
-/

public section

open SimpleGraph Combinatorics.Grid Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_24056

/-! ### Moment bounds from Bernstein tails -/

section BernsteinMoments

private theorem sum_range_two_mul_add_one (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

private theorem bernstein_tail_enn_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_nn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {ω | r ≤ Z ω} ≤ C * Real.exp (-(c * (r ^ 2 / (t + r))))) :
    let G := fun ω ↦ max (hZ_meas.aemeasurable.mk Z ω) 0
    ∀ k : ℕ, μ {ω | (k : ℝ) * Real.sqrt t ≤ G ω} ≤
      ENNReal.ofReal (max 1 C * (Real.exp (-(c / 2))) ^ k) := by
  intro G k
  have hZG : Z =ᵐ[μ] G := by
    filter_upwards [hZ_meas.aemeasurable.ae_eq_mk, hZ_nn] with ω h1 h2
    dsimp only [G]; rw [← h1, max_eq_left h2]
  have hnull : μ {ω | Z ω ≠ G ω} = 0 := ae_iff.mp hZG
  have hsub : {ω | (k : ℝ) * Real.sqrt t ≤ G ω} ⊆
      {ω | (k : ℝ) * Real.sqrt t ≤ Z ω} ∪ {ω | Z ω ≠ G ω} := fun ω hω ↦
    if heq : Z ω = G ω then Or.inl (by simpa [heq] using hω) else Or.inr heq
  have hμ_le : μ {ω | (k : ℝ) * Real.sqrt t ≤ G ω} ≤
      ENNReal.ofReal (μ.real {ω | (k : ℝ) * Real.sqrt t ≤ Z ω}) := by
    calc μ {ω | (k : ℝ) * Real.sqrt t ≤ G ω}
        ≤ μ ({ω | (k : ℝ) * Real.sqrt t ≤ Z ω} ∪ {ω | Z ω ≠ G ω}) := measure_mono hsub
      _ ≤ μ {ω | (k : ℝ) * Real.sqrt t ≤ Z ω} + μ {ω | Z ω ≠ G ω} := measure_union_le _ _
      _ = ENNReal.ofReal (μ.real {ω | (k : ℝ) * Real.sqrt t ≤ Z ω}) := by
          rw [hnull, add_zero, ofReal_measureReal (measure_ne_top _ _)]
  refine hμ_le.trans (ENNReal.ofReal_le_ofReal ?_)
  cases k with
  | zero =>
    simpa only [pow_zero, mul_one] using (measureReal_le_one (μ := μ)).trans (le_max_left 1 C)
  | succ n =>
    let s := Real.sqrt t
    let r : ℝ := ((n + 1 : ℕ) : ℝ) * s
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs_sq : s ^ 2 = t := Real.sq_sqrt (by linarith)
    have hs_one : 1 ≤ s := Real.one_le_sqrt.mpr ht
    have hs_le : s ≤ t := by nlinarith
    have hfrac : ((n + 1 : ℕ) : ℝ) / 2 ≤ r ^ 2 / (t + r) := by
      have hr_pos : 0 < t + r := by positivity
      rw [le_div_iff₀ hr_pos, div_mul_eq_mul_div, div_le_iff₀ zero_lt_two]
      have hu : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hsq_ge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have h1 : ((n + 1 : ℕ) : ℝ) * t ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * t :=
        mul_le_mul_of_nonneg_right hsq_ge (by linarith)
      have h2 : ((n + 1 : ℕ) : ℝ) ^ 2 * s ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * t :=
        mul_le_mul_of_nonneg_left hs_le (sq_nonneg _)
      have hr2 : r ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 * t := by dsimp only [r]; rw [mul_pow, hs_sq]
      nlinarith
    have hexp : Real.exp (-(c * (r ^ 2 / (t + r)))) ≤ (Real.exp (-(c / 2))) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hr_nn : 0 ≤ r := by positivity
    exact (htail r hr_nn).trans
      (mul_le_mul (le_max_right 1 C) hexp (Real.exp_pos _).le (by positivity))

private theorem bernstein_weighted_lintegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_nn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {ω | r ≤ Z ω} ≤ C * Real.exp (-(c * (r ^ 2 / (t + r)))))
    {w : ℕ → ℝ} (hw : ∀ k : ℕ, 0 ≤ w k)
    (hws : Summable fun k : ℕ ↦ w k * (max 1 C * (Real.exp (-(c / 2))) ^ k))
    {F : Ω → ℝ} (hF : ∀ ω, ENNReal.ofReal (F ω) ≤ ∑' k : ℕ,
      {ω' | (k : ℝ) * Real.sqrt t ≤ max (hZ_meas.aemeasurable.mk Z ω') 0}.indicator
        (fun _ ↦ ENNReal.ofReal (w k)) ω) :
    ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ ≤
      ENNReal.ofReal (∑' k : ℕ, w k * (max 1 C * (Real.exp (-(c / 2))) ^ k)) := by
  let G : Ω → ℝ := fun ω ↦ max (hZ_meas.aemeasurable.mk Z ω) 0
  have hG_meas : Measurable G := hZ_meas.aemeasurable.measurable_mk.max measurable_const
  let T (k : ℕ) (ω : Ω) : ℝ≥0∞ :=
    {ω' | (k : ℝ) * Real.sqrt t ≤ G ω'}.indicator (fun _ ↦ ENNReal.ofReal (w k)) ω
  have hT_meas : ∀ k : ℕ, AEMeasurable (T k) μ := fun k ↦
    (measurable_const.indicator (hG_meas measurableSet_Ici)).aemeasurable
  have hstep : ∀ k : ℕ, ∫⁻ ω, T k ω ∂μ ≤
      ENNReal.ofReal (w k * (max 1 C * (Real.exp (-(c / 2))) ^ k)) := fun k ↦ by
    dsimp only [T]
    rw [show ({ω' | (k : ℝ) * Real.sqrt t ≤ G ω'} : Set Ω) =
        G ⁻¹' Set.Ici ((k : ℝ) * Real.sqrt t) from rfl,
      lintegral_indicator (hG_meas measurableSet_Ici), setLIntegral_const,
      ENNReal.ofReal_mul (hw k)]
    exact mul_le_mul_of_nonneg_left (bernstein_tail_enn_le μ hZ_meas hZ_nn ht hc htail k) bot_le
  calc ∫⁻ ω, ENNReal.ofReal (F ω) ∂μ
      ≤ ∫⁻ ω, ∑' k : ℕ, T k ω ∂μ := lintegral_mono hF
    _ = ∑' k : ℕ, ∫⁻ ω, T k ω ∂μ := lintegral_tsum hT_meas
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (w k * (max 1 C * (Real.exp (-(c / 2))) ^ k)) :=
        tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' k : ℕ, w k * (max 1 C * (Real.exp (-(c / 2))) ^ k)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg (hw k) (by positivity)) hws).symm

private theorem bernstein_first_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_nn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {ω | r ≤ Z ω} ≤ C * Real.exp (-(c * (r ^ 2 / (t + r))))) :
    let K := max 1 C * ∑' k : ℕ, (Real.exp (-(c / 2))) ^ k
    Integrable Z μ ∧ ∫ ω, Z ω ∂μ ≤ K * Real.sqrt t := by
  intro K
  let G : Ω → ℝ := fun ω ↦ max (hZ_meas.aemeasurable.mk Z ω) 0
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦ le_max_right _ _
  have hZG : Z =ᵐ[μ] G := by
    filter_upwards [hZ_meas.aemeasurable.ae_eq_mk, hZ_nn] with ω h1 h2
    dsimp only [G]; rw [← h1, max_eq_left h2]
  let q := Real.exp (-(c / 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsum0 : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_pos.le hq_lt
  let s := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hws : Summable fun k : ℕ ↦ s * (max 1 C * q ^ k) := (hsum0.mul_left _).mul_left s
  have hF : ∀ ω, ENNReal.ofReal (G ω) ≤
      ∑' k : ℕ, {ω' | (k : ℝ) * s ≤ G ω'}.indicator (fun _ ↦ ENNReal.ofReal s) ω := fun ω ↦ by
    let m : ℕ := Nat.floor (G ω / s)
    have hiff : ∀ k : ℕ, (k : ℝ) * s ≤ G ω ↔ k ≤ m := fun k ↦ by
      rw [← le_div_iff₀ hs_pos, Nat.le_floor_iff (div_nonneg (hG_nn ω) hs_pos.le)]
    have hlt : G ω < ((m + 1 : ℕ) : ℝ) * s := by
      have hfl := Nat.lt_floor_add_one (G ω / s)
      push_cast at hfl ⊢
      exact (div_lt_iff₀ hs_pos).mp hfl
    have htsum : ∑' k : ℕ, ({ω' | (k : ℝ) * s ≤ G ω'} : Set Ω).indicator
        (fun _ ↦ ENNReal.ofReal s) ω = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * s) := by
      rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦ by
          rw [Finset.mem_range, not_lt] at hk
          exact Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hiff]; omega) _,
        Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem
          (by
            simp only [Set.mem_ofPred_eq, hiff]
            exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hs_pos.le, mul_comm s]
    rw [htsum]; exact ENNReal.ofReal_le_ofReal hlt.le
  have hlint := bernstein_weighted_lintegral μ hZ_meas hZ_nn ht hc htail (fun _ ↦ hs_pos.le) hws hF
  have hsum_eq : ∑' k : ℕ, s * (max 1 C * q ^ k) = K * s := by
    rw [tsum_mul_left]; simp_rw [tsum_mul_left]; dsimp only [K, q]; ring
  rw [hsum_eq] at hlint
  have hnorm_eq : ∫⁻ ω, ‖Z ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ := lintegral_congr_ae (by
    filter_upwards [hZG, hZ_nn] with ω h1 h2
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg h2, h1])
  have hfin : HasFiniteIntegral Z μ := by
    rw [HasFiniteIntegral, hnorm_eq]; exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hInt : Integrable Z μ := ⟨hZ_meas, hfin⟩
  have hint_le : ∫ ω, Z ω ∂μ ≤ K * s := by
    rw [integral_eq_lintegral_of_nonneg_ae hZ_nn hZ_meas]
    have hZ_lint : ∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ = ∫⁻ ω, ENNReal.ofReal (G ω) ∂μ :=
      lintegral_congr_ae (hZG.mono fun _ h ↦ congrArg ENNReal.ofReal h)
    rw [hZ_lint]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by positivity)) hs_pos.le)]
  exact ⟨hInt, hint_le⟩

private theorem bernstein_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ_meas : AEStronglyMeasurable Z μ)
    (hZ_nn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) {t c C : ℝ} (ht : 1 ≤ t) (hc : 0 < c)
    (htail : ∀ r : ℝ, 0 ≤ r → μ.real {ω | r ≤ Z ω} ≤ C * Real.exp (-(c * (r ^ 2 / (t + r))))) :
    let K := max 1 C * ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * (Real.exp (-(c / 2))) ^ k
    Integrable (fun ω ↦ (Z ω) ^ 2) μ ∧ MemLp Z 2 μ ∧ ∫ ω, (Z ω) ^ 2 ∂μ ≤ K * t := by
  intro K
  let G : Ω → ℝ := fun ω ↦ max (hZ_meas.aemeasurable.mk Z ω) 0
  have hG_nn : ∀ ω, 0 ≤ G ω := fun ω ↦ le_max_right _ _
  have hZG : Z =ᵐ[μ] G := by
    filter_upwards [hZ_meas.aemeasurable.ae_eq_mk, hZ_nn] with ω h1 h2
    dsimp only [G]; rw [← h1, max_eq_left h2]
  let q := Real.exp (-(c / 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ < 1 := (Real.norm_of_nonneg hq_pos.le).symm ▸ hq_lt
  have hsum0 : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_pos.le hq_lt
  have hsum1 : Summable fun k : ℕ ↦ (k : ℝ) * q ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  have hsum2 : Summable fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * q ^ k := by
    have hfun : (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * q ^ k) =
        fun k : ℕ ↦ 2 * ((k : ℝ) * q ^ k) + q ^ k := funext fun k ↦ by push_cast; ring
    rw [hfun]; exact (hsum1.mul_left 2).add hsum0
  let s := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = t := Real.sq_sqrt (by linarith)
  let w (k : ℕ) : ℝ := ((2 * k + 1 : ℕ) : ℝ) * t
  have hw : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
  have hws : Summable fun k : ℕ ↦ w k * (max 1 C * q ^ k) := by
    have hfun : (fun k : ℕ ↦ w k * (max 1 C * q ^ k)) =
        fun k ↦ (t * max 1 C) * (((2 * k + 1 : ℕ) : ℝ) * q ^ k) := funext fun k ↦ by
      dsimp only [w]; ring
    rw [hfun]; exact hsum2.mul_left _
  have hF : ∀ ω, ENNReal.ofReal ((G ω) ^ 2) ≤
      ∑' k : ℕ, {ω' | (k : ℝ) * s ≤ G ω'}.indicator (fun _ ↦ ENNReal.ofReal (w k)) ω :=
    fun ω ↦ by
      let m : ℕ := Nat.floor (G ω / s)
      have hiff : ∀ k : ℕ, (k : ℝ) * s ≤ G ω ↔ k ≤ m := fun k ↦ by
        rw [← le_div_iff₀ hs_pos, Nat.le_floor_iff (div_nonneg (hG_nn ω) hs_pos.le)]
      have hlt : G ω < ((m + 1 : ℕ) : ℝ) * s := by
        have hfl := Nat.lt_floor_add_one (G ω / s)
        push_cast at hfl ⊢
        exact (div_lt_iff₀ hs_pos).mp hfl
      have hsq_le : (G ω) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * t := by
        calc (G ω) ^ 2 ≤ (((m + 1 : ℕ) : ℝ) * s) ^ 2 :=
              pow_le_pow_left₀ (hG_nn ω) hlt.le 2
          _ = ((m + 1 : ℕ) : ℝ) ^ 2 * t := by rw [mul_pow, hs_sq]
      have htsum : ∑' k : ℕ, ({ω' | (k : ℝ) * s ≤ G ω'} : Set Ω).indicator
          (fun _ ↦ ENNReal.ofReal (w k)) ω = ENNReal.ofReal (((m + 1 : ℕ) : ℝ) ^ 2 * t) := by
        rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦ by
            rw [Finset.mem_range, not_lt] at hk
            exact Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, hiff]; omega) _,
          Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem
            (by simp only [Set.mem_ofPred_eq, hiff]
                exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) _,
          ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw k]
        congr 1
        dsimp only [w]
        rw [← Finset.sum_mul, ← Nat.cast_sum, sum_range_two_mul_add_one, Nat.cast_pow]
      rw [htsum]; exact ENNReal.ofReal_le_ofReal hsq_le
  have hlint := bernstein_weighted_lintegral μ hZ_meas hZ_nn ht hc htail hw hws hF
  have hsum_eq : ∑' k : ℕ, w k * (max 1 C * q ^ k) = K * t := by
    have hfun : (fun k : ℕ ↦ w k * (max 1 C * q ^ k)) =
        fun k ↦ (t * max 1 C) * (((2 * k + 1 : ℕ) : ℝ) * q ^ k) := funext fun k ↦ by
      dsimp only [w]; ring
    rw [hfun, tsum_mul_left]; dsimp only [K, q]; ring
  rw [hsum_eq] at hlint
  have hsq_meas : AEStronglyMeasurable (fun ω ↦ (Z ω) ^ 2) μ :=
    (hZ_meas.aemeasurable.pow_const 2).aestronglyMeasurable
  have hnorm_eq : ∫⁻ ω, ‖(Z ω) ^ 2‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal ((G ω) ^ 2) ∂μ :=
    lintegral_congr_ae (hZG.mono fun ω h ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _), h])
  have hfin : HasFiniteIntegral (fun ω ↦ (Z ω) ^ 2) μ := by
    rw [HasFiniteIntegral, hnorm_eq]; exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  have hInt : Integrable (fun ω ↦ (Z ω) ^ 2) μ := ⟨hsq_meas, hfin⟩
  have hMem : MemLp Z 2 μ := (memLp_two_iff_integrable_sq hZ_meas).mpr hInt
  have hint_le : ∫ ω, (Z ω) ^ 2 ∂μ ≤ K * t := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_meas]
    have hZ_lint : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 2) ∂μ = ∫⁻ ω, ENNReal.ofReal ((G ω) ^ 2) ∂μ :=
      lintegral_congr_ae (hZG.mono fun ω h ↦ by simp [h])
    rw [hZ_lint]
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans ?_
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity)
      (tsum_nonneg fun _ ↦ by positivity)) (by linarith))]
  exact ⟨hInt, hMem, hint_le⟩

end BernsteinMoments

/-! ### Finite-box concentration around `𝔼[H_t]` (`eq:concentration_on_H_t`) -/

section FiniteBoxConcentration

/-- Finite-box `naUnifHeight Λ (seedProfile x₀) t` is integrable under `unifClockMeasure ↥Λ`. -/
theorem integrable_naUnifHeight_seed {d : ℕ} (Λ : Finset (Fin d → ℤ)) [Nonempty ↥Λ]
    (x₀ : ↥Λ) (t : ℝ≥0) :
    Integrable (fun u ↦ (naUnifHeight Λ (seedProfile x₀) t u : ℝ)) (unifClockMeasure ↥Λ) := by
  let μ := unifClockMeasure ↥Λ
  let X := naUnifHeight Λ (seedProfile x₀) t
  have hX_meas : Measurable X := measurable_naUnifHeight Λ (seedProfile x₀) t
  have hstr : AEStronglyMeasurable (fun u ↦ (X u : ℝ)) μ :=
    (measurable_from_top.comp hX_meas).stronglyMeasurable.aestronglyMeasurable
  have hsum_nat (n : ℕ) : (n : ℝ≥0∞) = ∑' k : ℕ, if k + 1 ≤ n then (1 : ℝ≥0∞) else 0 := by
    rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦
      ite_eq_right (by rw [Finset.mem_range, not_lt] at hk; omega)]
    exact Eq.trans (by rw [Finset.sum_const, Finset.card_range, nsmul_one])
      (Finset.sum_congr rfl fun k hk ↦
        (ite_eq_left (by rw [Finset.mem_range] at hk; omega)).symm)
  let F (k : ℕ) (u : UnifSample ↥Λ) : ℝ≥0∞ :=
    ({u' | k + 1 ≤ X u'} : Set (UnifSample ↥Λ)).indicator (fun _ ↦ 1) u
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) μ := fun k ↦
    (measurable_const.indicator (hX_meas measurableSet_Ici)).aemeasurable
  let c₀ : ℝ := Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - 1
  have hgeo : Summable fun k : ℕ ↦ Real.exp (c₀ - (k : ℝ)) := by
    have hg : Summable fun k : ℕ ↦ (Real.exp (-1 : ℝ)) ^ k :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [show (fun k : ℕ ↦ Real.exp (c₀ - (k : ℝ))) =
        fun k ↦ Real.exp c₀ * (Real.exp (-1 : ℝ)) ^ k by
      ext k; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring]
    exact hg.mul_left _
  have hhle : ∀ k : ℕ, ∫⁻ u, F k u ∂μ ≤ ENNReal.ofReal (Real.exp (c₀ - (k : ℝ))) := fun k ↦ by
    dsimp only [F]
    rw [show ({u' | k + 1 ≤ X u'} : Set (UnifSample ↥Λ)) = X ⁻¹' Set.Ici (k + 1) from rfl,
      lintegral_indicator (hX_meas measurableSet_Ici), setLIntegral_const, one_mul,
      ← ofReal_measureReal (measure_ne_top _ _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show c₀ - (k : ℝ) = Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - ((k + 1 : ℕ) : ℝ) by
      push_cast; dsimp only [c₀]; ring]
    exact measureReal_naUnifHeight_seed_ge_le Λ x₀ t (by omega)
  have hfin : HasFiniteIntegral (fun u ↦ (X u : ℝ)) μ := by
    rw [HasFiniteIntegral]
    have hnorm : (fun u ↦ ‖(X u : ℝ)‖ₑ) = fun u ↦ ∑' k : ℕ, F k u := funext fun u ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        hsum_nat (X u)]
      refine tsum_congr fun k ↦ ?_
      dsimp only [F]; split_ifs with hk
      · rw [Set.indicator_of_mem (show u ∈ {u' | k + 1 ≤ X u'} from hk)]
      · rw [Set.indicator_of_notMem (show u ∉ {u' | k + 1 ≤ X u'} from hk)]
    rw [hnorm, lintegral_tsum hF_meas]
    calc ∑' k : ℕ, ∫⁻ u, F k u ∂μ
        ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (c₀ - (k : ℝ))) := tsum_le_tsum hhle
      _ = ENNReal.ofReal (∑' k : ℕ, Real.exp (c₀ - (k : ℝ))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hgeo).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact ⟨hstr, hfin⟩

private theorem one_lt_log_add_two {t : ℝ} (ht : 1 ≤ t) : 1 < Real.log (t + 2) := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le (by linarith))

private theorem sq_log_add_two_le {t : ℝ} (ht : 1 ≤ t) : (Real.log (t + 2)) ^ 2 ≤ 12 * t := by
  have hlog_nn : 0 ≤ Real.log (t + 2) := Real.log_nonneg (by linarith)
  have hsqrt_pos : 0 < Real.sqrt (t + 2) := Real.sqrt_pos.mpr (by linarith)
  have hlog_le : Real.log (t + 2) ≤ 2 * Real.sqrt (t + 2) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (t + 2) = 2 * Real.log (Real.sqrt (t + 2)) := by
      have hsq : Real.sqrt (t + 2) ^ 2 = t + 2 := Real.sq_sqrt (by linarith)
      conv_lhs => rw [← hsq, Real.log_pow]; norm_num
    linarith
  calc (Real.log (t + 2)) ^ 2 ≤ (2 * Real.sqrt (t + 2)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_le 2
    _ = 4 * (t + 2) := by rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    _ ≤ 12 * t := by linarith

private theorem unifHeight_concentration_around_meanIndex (d : ℕ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 1 ≤ C₀ ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ Λ),
        let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩
        ∀ (t : ℝ≥0), (1 : ℝ≥0) ≤ t → ∃ m : ℕ, 1 ≤ m ∧
          (t : ℝ) ≤ meanHittingTime Λ m (seedProfile ⟨0, h0⟩) ∧
          meanHittingTime Λ m (seedProfile ⟨0, h0⟩) < (t : ℝ) + 1 ∧
          ∀ r : ℝ, 0 ≤ r →
            (unifClockMeasure ↥Λ).real
                {u | r ≤ |(naUnifHeight Λ (seedProfile ⟨0, h0⟩) t u : ℝ) - (m : ℝ)|} ≤
              C₀ * Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) := by
  obtain ⟨C_sp, c_sp, hC_sp, hc_sp, hsp⟩ := mean_spacings d
  let A₁ : ℝ := 2 / c_sp + Real.log (2 * C_sp)
  have hlog2C : 0 < Real.log (2 * C_sp) := Real.log_pos (by linarith)
  have hA₁_pos : 0 < A₁ := by positivity
  let A₂ : ℝ := Real.log (2 * C_sp) + (d : ℝ) * max 0 (Real.log (A₁ + 1)) + (d : ℝ)
  have hA₂_pos : 0 < A₂ := by positivity
  let A₃ : ℝ := 4 * (1 / c_sp + 1 + A₂) + 3
  have hA₃_gt : 3 < A₃ := by dsimp only [A₃]; linarith [show 0 < 1 / c_sp by positivity]
  let c₀ : ℝ := min (c_sp ^ 2 / (64 * max A₁ 2)) (c_sp ^ 2 / (16 * max 4 (c_sp / 2)))
  have hc₀_pos : 0 < c₀ := by positivity
  let C₀ : ℝ := max 2 (Real.exp (c₀ * (A₃ ^ 2 * 12)))
  refine ⟨c₀, C₀, hc₀_pos, (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left (2 : ℝ) _),
    fun Λ h0 t ht ↦ ?_⟩
  let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩
  let μ := unifClockMeasure ↥Λ
  let x₀ : ↥Λ := ⟨0, h0⟩
  let f : ↥Λ → WithBot ℕ := seedProfile x₀
  have hf : NonemptySupport f := nonemptySupport_seedProfile x₀
  let μn (n : ℕ) : ℝ := meanHittingTime Λ n f
  obtain ⟨hsp_diff, hsp_step⟩ := hsp Λ h0
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
  have hμ0 : μn 0 = 0 := meanHittingTime_zero_of_nonemptySupport Λ hf
  have hex : ∃ n : ℕ, 1 ≤ n ∧ (t : ℝ) ≤ μn n := by
    let k : ℕ := max 1 (Nat.ceil ((t : ℝ) / c_sp + Real.log (2 * C_sp)))
    have hk1 : 1 ≤ k := le_max_left _ _
    have hk_ge : (t : ℝ) / c_sp + Real.log (2 * C_sp) ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    have hd_k := hsp_diff 0 k hk1
    simp only [Nat.zero_add, Nat.cast_one, Real.log_one, mul_zero, add_zero] at hd_k
    have hd_k' : c_sp * ((k : ℝ) - Real.log (2 * C_sp)) ≤ μn k - μn 0 := hd_k
    rw [hμ0, sub_zero] at hd_k'
    refine ⟨k, hk1, ?_⟩
    calc (t : ℝ) = c_sp * ((t : ℝ) / c_sp) := by field_simp
      _ ≤ c_sp * ((k : ℝ) - Real.log (2 * C_sp)) := mul_le_mul_of_nonneg_left (by linarith) hc_sp.le
      _ ≤ μn k := hd_k'
  let m : ℕ := @Nat.find (fun n ↦ 1 ≤ n ∧ (t : ℝ) ≤ μn n) (Classical.decPred _) hex
  have hm_spec : 1 ≤ m ∧ (t : ℝ) ≤ μn m :=
    @Nat.find_spec (fun n ↦ 1 ≤ n ∧ (t : ℝ) ≤ μn n) (Classical.decPred _) hex
  have hm1 : 1 ≤ m := hm_spec.1
  have htm : (t : ℝ) ≤ μn m := hm_spec.2
  have hmt1 : μn m < (t : ℝ) + 1 := by
    by_cases hm_eq : m = 1
    · have hle1 : μn 1 ≤ 1 := by
        simpa only [Nat.cast_one] using meanHittingTime_le Λ 1 hf
      rw [hm_eq]; linarith
    · have hmin : ¬ (1 ≤ m - 1 ∧ (t : ℝ) ≤ μn (m - 1)) :=
        @Nat.find_min (fun n ↦ 1 ≤ n ∧ (t : ℝ) ≤ μn n) (Classical.decPred _) hex (m - 1) (by omega)
      have hlt : μn (m - 1) < (t : ℝ) := not_le.mp fun hle ↦ hmin ⟨by omega, hle⟩
      have hstep := (hsp_step (m - 1)).2
      change μn (m - 1 + 1) - μn (m - 1) ≤ 1 at hstep
      rw [show m - 1 + 1 = m by omega] at hstep
      linarith
  have hm_le : (m : ℝ) ≤ A₁ * (t : ℝ) := by
    have hd_m := hsp_diff 0 m hm1
    simp only [Nat.zero_add, Nat.cast_one, Real.log_one, mul_zero, add_zero] at hd_m
    have hd_m' : c_sp * ((m : ℝ) - Real.log (2 * C_sp)) ≤ μn m - μn 0 := hd_m
    rw [hμ0, sub_zero] at hd_m'
    have hm_bound : (m : ℝ) ≤ (μn m) / c_sp + Real.log (2 * C_sp) := by
      have : (m : ℝ) - Real.log (2 * C_sp) ≤ (μn m) / c_sp := (le_div_iff₀' hc_sp).mpr hd_m'
      linarith
    have hlog_t : Real.log (2 * C_sp) ≤ Real.log (2 * C_sp) * (t : ℝ) :=
      (mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left ht_real hlog2C.le)
    have hμ_t : μn m ≤ 2 * (t : ℝ) := by linarith
    calc (m : ℝ) ≤ (2 * (t : ℝ)) / c_sp + Real.log (2 * C_sp) := by
          linarith [div_le_div_of_nonneg_right hμ_t hc_sp.le]
      _ ≤ (2 / c_sp) * (t : ℝ) + Real.log (2 * C_sp) * (t : ℝ) := by
          rw [mul_div_right_comm]; linarith
      _ = A₁ * (t : ℝ) := by dsimp only [A₁]; ring
  let L_fun (n : ℕ) : ℝ := Real.log (2 * C_sp) + (d : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)
  have hlog_gt1 : 1 < Real.log ((t : ℝ) + 2) := one_lt_log_add_two ht_real
  have hLm_le : L_fun m ≤ A₂ * Real.log ((t : ℝ) + 2) := by
    have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ (A₁ + 1) * ((t : ℝ) + 2) := by
      push_cast; nlinarith
    have hlog_m : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (A₁ + 1) + Real.log ((t : ℝ) + 2) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by positivity) hm1_le
    calc L_fun m
        ≤ Real.log (2 * C_sp) + (d : ℝ) * (Real.log (A₁ + 1) + Real.log ((t : ℝ) + 2)) := by
          dsimp only [L_fun]; gcongr
      _ ≤ Real.log (2 * C_sp) * Real.log ((t : ℝ) + 2) +
            (d : ℝ) * (max 0 (Real.log (A₁ + 1)) * Real.log ((t : ℝ) + 2) +
              Real.log ((t : ℝ) + 2)) := by
          have h1 : Real.log (2 * C_sp) ≤ Real.log (2 * C_sp) * Real.log ((t : ℝ) + 2) :=
            le_mul_of_one_le_right hlog2C.le hlog_gt1.le
          have h2 : Real.log (A₁ + 1) ≤ max 0 (Real.log (A₁ + 1)) * Real.log ((t : ℝ) + 2) :=
            (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left _ _) hlog_gt1.le)
          gcongr
      _ = A₂ * Real.log ((t : ℝ) + 2) := by dsimp only [A₂]; ring
  refine ⟨m, hm1, htm, hmt1, fun r hr ↦ ?_⟩
  by_cases hr_large : A₃ * Real.log ((t : ℝ) + 2) ≤ r
  · have hr_gt3 : 3 < r := by nlinarith
    let k : ℕ := Nat.ceil r
    have hk_ge : r ≤ (k : ℝ) := Nat.le_ceil r
    have hk_lt : (k : ℝ) < r + 1 := Nat.ceil_lt_add_one hr
    have hk_le2 : (k : ℝ) ≤ 2 * r := by linarith
    have hk4 : 4 ≤ k := by exact_mod_cast (by linarith : (3 : ℝ) < (k : ℝ))
    have hLm_q : L_fun m ≤ r / 4 := by
      have : A₂ ≤ A₃ / 4 := by dsimp only [A₃]; linarith [show 0 < 1 / c_sp by positivity]
      calc L_fun m ≤ A₂ * Real.log ((t : ℝ) + 2) := hLm_le
        _ ≤ (A₃ / 4) * Real.log ((t : ℝ) + 2) := mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ r / 4 := by linarith
    have hinv_q : 1 / c_sp + 1 ≤ r / 4 := by
      have : 1 / c_sp + 1 ≤ A₃ / 4 := by dsimp only [A₃]; linarith
      calc 1 / c_sp + 1 ≤ (A₃ / 4) * Real.log ((t : ℝ) + 2) :=
            this.trans (le_mul_of_one_le_right (by positivity) hlog_gt1.le)
        _ ≤ r / 4 := by linarith
    let δ : ℝ := (c_sp / 4) * r
    have hδ_pos : 0 < δ := by positivity
    have hup_event :
        μ.real {u | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)} ≤
          Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) := by
      have hdiff_δ : δ ≤ μn (m + k) - (t : ℝ) := by
        have hd_mk := hsp_diff m k (by omega)
        change c_sp * ((k : ℝ) - L_fun m) ≤ μn (m + k) - μn m at hd_mk
        have h1 : δ ≤ c_sp * ((k : ℝ) - L_fun m) := by
          calc δ = c_sp * (r / 4) := by dsimp only [δ]; ring
            _ ≤ c_sp * ((k : ℝ) - L_fun m) :=
              mul_le_mul_of_nonneg_left (by linarith) hc_sp.le
        linarith
      have hδ_le_mean : δ ≤ μn (m + k) := by linarith [NNReal.coe_nonneg t]
      have hsub : {u : UnifSample ↥Λ | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)} ⊆
          {u | hittingTimeENN Λ (m + k) f u = ⊤} ∪
            {u | hittingTime Λ (m + k) f u ≤ μn (m + k) - δ} := by
        intro u hu
        rw [Set.mem_ofPred_eq] at hu
        by_cases htop : hittingTimeENN Λ (m + k) f u = ⊤
        · exact Or.inl htop
        · right; rw [Set.mem_ofPred_eq]
          have hm_le_H : m ≤ naUnifHeight Λ f t u := by
            have : (m : ℝ) ≤ (naUnifHeight Λ f t u : ℝ) := by linarith
            exact_mod_cast this
          have hk_le_sub : k ≤ naUnifHeight Λ f t u - m := Nat.ceil_le.mpr (by
            rw [Nat.cast_sub hm_le_H]; linarith)
          have hmk_le : m + k ≤ naUnifHeight Λ f t u := by omega
          have hhit_enn : hittingTimeENN Λ (m + k) f u ≤ (t : ℝ≥0∞) := by
            rw [hittingTimeENN_le_iff, ← le_boxHeightSup_iff (by omega : 1 ≤ m + k),
              ← naUnifHeight_def]
            exact hmk_le
          have hhit_le_t : hittingTime Λ (m + k) f u ≤ (t : ℝ) := by
            rw [hittingTime_def, ← ENNReal.coe_toReal (r := t)]
            exact ENNReal.toReal_mono ENNReal.coe_ne_top hhit_enn
          exact hhit_le_t.trans (by linarith)
      have hnull : μ.real {u | hittingTimeENN Λ (m + k) f u = ⊤} = 0 := by
        rw [Measure.real_def, measure_mono_null (fun u hu ↦ show ¬ hittingTimeENN Λ (m + k) f u < ⊤
          from fun hlt ↦ by rw [Set.mem_ofPred_eq] at hu; exact lt_irrefl ⊤ (hu ▸ hlt))
          (ae_iff.mp (ae_hittingTimeENN_lt_top Λ (m + k) hf)), ENNReal.toReal_zero]
      have hconc : μ.real {u | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)} ≤
          Real.exp (-(δ ^ 2 / (4 * μn (m + k)))) := by
        calc μ.real {u | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)}
            ≤ μ.real ({u | hittingTimeENN Λ (m + k) f u = ⊤} ∪
                {u | hittingTime Λ (m + k) f u ≤ μn (m + k) - δ}) :=
              measureReal_mono hsub (measure_ne_top _ _)
          _ ≤ μ.real {u | hittingTimeENN Λ (m + k) f u = ⊤} +
                μ.real {u | hittingTime Λ (m + k) f u ≤ μn (m + k) - δ} :=
              measureReal_union_le _ _
          _ ≤ Real.exp (-(δ ^ 2 / (4 * μn (m + k)))) := by
              rw [hnull, zero_add]
              exact measureReal_hittingTime_le_mean_sub_le Λ (m + k) hf hδ_pos.le hδ_le_mean
      refine hconc.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
      have hμ_ub : μn (m + k) ≤ max A₁ 2 * ((t : ℝ) + r) := by
        have hle := meanHittingTime_le Λ (m + k) hf
        have h1 : (m + k : ℝ) ≤ A₁ * (t : ℝ) + 2 * r := by linarith
        have h2 : A₁ * (t : ℝ) + 2 * r ≤ max A₁ 2 * ((t : ℝ) + r) := by
          have : A₁ ≤ max A₁ 2 := le_max_left _ _
          have : 2 ≤ max A₁ 2 := le_max_right _ _
          nlinarith [NNReal.coe_nonneg t]
        have hcast : ((m + k : ℕ) : ℝ) = (m : ℝ) + (k : ℝ) := by push_cast; ring
        linarith
      have hμ_pos : 0 < μn (m + k) := by linarith [NNReal.coe_nonneg t]
      have h1 : c₀ * (r ^ 2 / ((t : ℝ) + r)) ≤
          (c_sp ^ 2 / (64 * max A₁ 2)) * (r ^ 2 / ((t : ℝ) + r)) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      have h2 : (c_sp ^ 2 / (64 * max A₁ 2)) * (r ^ 2 / ((t : ℝ) + r)) ≤
          δ ^ 2 / (4 * μn (m + k)) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        have hδ2 : δ ^ 2 = c_sp ^ 2 / 16 * r ^ 2 := by dsimp only [δ]; ring
        rw [hδ2]
        have : 4 * μn (m + k) ≤ 4 * (max A₁ 2 * ((t : ℝ) + r)) := by linarith
        calc c_sp ^ 2 * r ^ 2 * (4 * μn (m + k))
            ≤ c_sp ^ 2 * r ^ 2 * (4 * (max A₁ 2 * ((t : ℝ) + r))) := by gcongr
          _ = (c_sp ^ 2 / 16 * r ^ 2) * (64 * max A₁ 2 * ((t : ℝ) + r)) := by ring
      linarith
    have hlow_event :
        μ.real {u | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)} ≤
          Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) := by
      by_cases hrm : (m : ℝ) < r
      · have hemp : {u : UnifSample ↥Λ | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)} = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
            rw [Set.mem_ofPred_eq] at hu
            linarith [show (0 : ℝ) ≤ (naUnifHeight Λ f t u : ℝ) from Nat.cast_nonneg _]
        rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
      · have hrm' : r ≤ (m : ℝ) := not_lt.mp hrm
        have hkm : k ≤ m := Nat.ceil_le.mpr hrm'
        let n' : ℕ := m - k + 1
        have hn'1 : 1 ≤ n' := by omega
        have hn'_le_m : n' ≤ m := by omega
        have hn'_add : n' + (k - 1) = m := by omega
        have hdiff_δ : δ ≤ (t : ℝ) - μn n' := by
          have hd_n' := hsp_diff n' (k - 1) (by omega)
          rw [hn'_add] at hd_n'
          have hL_le : L_fun n' ≤ L_fun m := by
            dsimp only [L_fun]
            have hlog_le : Real.log ((n' + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
              Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n' + 1 ≤ m + 1))
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg d))
          have hk1_real : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          have h1 : c_sp * ((k : ℝ) - 1 - L_fun m) - 1 ≤ μn m - μn n' - 1 := by
            change c_sp * (((k - 1 : ℕ) : ℝ) - L_fun n') ≤ μn m - μn n' at hd_n'
            rw [hk1_real] at hd_n'
            have := mul_le_mul_of_nonneg_left (sub_le_sub_left hL_le ((k : ℝ) - 1)) hc_sp.le
            linarith
          have h2 : δ ≤ c_sp * ((k : ℝ) - 1 - L_fun m) - 1 := by
            have hinv' : 1 ≤ c_sp * (1 / c_sp) := by
              rw [mul_one_div_cancel hc_sp.ne']
            have h3 : (k : ℝ) - 1 - L_fun m - 1 / c_sp ≥ r / 4 := by linarith
            calc δ = c_sp * (r / 4) := by dsimp only [δ]; ring
              _ ≤ c_sp * ((k : ℝ) - 1 - L_fun m - 1 / c_sp) :=
                  mul_le_mul_of_nonneg_left h3 hc_sp.le
              _ = c_sp * ((k : ℝ) - 1 - L_fun m) - c_sp * (1 / c_sp) := by ring
              _ ≤ c_sp * ((k : ℝ) - 1 - L_fun m) - 1 := by linarith
          linarith
        have hsub : {u : UnifSample ↥Λ | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)} ⊆
            {u | hittingTimeENN Λ n' f u = ⊤} ∪
              {u | μn n' + δ ≤ hittingTime Λ n' f u} := by
          intro u hu
          rw [Set.mem_ofPred_eq] at hu
          by_cases htop : hittingTimeENN Λ n' f u = ⊤
          · exact Or.inl htop
          · right; rw [Set.mem_ofPred_eq]
            have hH_le_m : naUnifHeight Λ f t u ≤ m := by
              have : (naUnifHeight Λ f t u : ℝ) ≤ (m : ℝ) := by linarith
              exact_mod_cast this
            have hk_le_sub : k ≤ m - naUnifHeight Λ f t u := Nat.ceil_le.mpr (by
              rw [Nat.cast_sub hH_le_m]; linarith)
            have hH_lt_n' : naUnifHeight Λ f t u < n' := by omega
            have hgt_enn : (t : ℝ≥0∞) < hittingTimeENN Λ n' f u := by
              by_contra hle; push Not at hle
              rw [hittingTimeENN_le_iff, ← le_boxHeightSup_iff hn'1, ← naUnifHeight_def] at hle
              exact (not_le_of_gt hH_lt_n') hle
            have hgt_t : (t : ℝ) < hittingTime Λ n' f u := by
              rw [hittingTime_def, ← ENNReal.coe_toReal (r := t)]
              exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top htop).mpr hgt_enn
            linarith
        have hnull : μ.real {u | hittingTimeENN Λ n' f u = ⊤} = 0 := by
          rw [Measure.real_def, measure_mono_null (fun u hu ↦ show ¬ hittingTimeENN Λ n' f u < ⊤
            from fun hlt ↦ by rw [Set.mem_ofPred_eq] at hu; exact lt_irrefl ⊤ (hu ▸ hlt))
            (ae_iff.mp (ae_hittingTimeENN_lt_top Λ n' hf)), ENNReal.toReal_zero]
        have hconc : μ.real {u | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)} ≤
            Real.exp (-(δ ^ 2 / (2 * (μn n' + δ)))) := by
          calc μ.real {u | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)}
              ≤ μ.real ({u | hittingTimeENN Λ n' f u = ⊤} ∪
                  {u | μn n' + δ ≤ hittingTime Λ n' f u}) :=
                measureReal_mono hsub (measure_ne_top _ _)
            _ ≤ μ.real {u | hittingTimeENN Λ n' f u = ⊤} +
                  μ.real {u | μn n' + δ ≤ hittingTime Λ n' f u} :=
                measureReal_union_le _ _
            _ ≤ Real.exp (-(δ ^ 2 / (2 * (μn n' + δ)))) := by
                rw [hnull, zero_add]
                exact measureReal_hittingTime_ge_mean_add_le Λ n' hf hδ_pos.le
        refine hconc.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
        have hμ_ub : μn n' ≤ 2 * (t : ℝ) :=
          (meanHittingTime_mono_level Λ hf hn'_le_m).trans (by linarith)
        have hμ_nn : 0 ≤ μn n' := meanHittingTime_nonneg Λ n' f
        have h1 : c₀ * (r ^ 2 / ((t : ℝ) + r)) ≤
            (c_sp ^ 2 / (16 * max 4 (c_sp / 2))) * (r ^ 2 / ((t : ℝ) + r)) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        have h2 : (c_sp ^ 2 / (16 * max 4 (c_sp / 2))) * (r ^ 2 / ((t : ℝ) + r)) ≤
            δ ^ 2 / (2 * (μn n' + δ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          have hδ2 : δ ^ 2 = c_sp ^ 2 / 16 * r ^ 2 := by dsimp only [δ]; ring
          rw [hδ2]
          have hden : 2 * (μn n' + δ) ≤ max 4 (c_sp / 2) * ((t : ℝ) + r) := by
            have h4 : 4 ≤ max 4 (c_sp / 2) := le_max_left _ _
            have hc2 : c_sp / 2 ≤ max 4 (c_sp / 2) := le_max_right _ _
            have : 2 * (μn n' + δ) ≤ 4 * (t : ℝ) + (c_sp / 2) * r := by
              dsimp only [δ]; linarith
            nlinarith [NNReal.coe_nonneg t]
          calc c_sp ^ 2 * r ^ 2 * (2 * (μn n' + δ))
              ≤ c_sp ^ 2 * r ^ 2 * (max 4 (c_sp / 2) * ((t : ℝ) + r)) := by gcongr
            _ = (c_sp ^ 2 / 16 * r ^ 2) * (16 * max 4 (c_sp / 2) * ((t : ℝ) + r)) := by ring
        linarith
    have habs_sub : {u : UnifSample ↥Λ | r ≤ |(naUnifHeight Λ f t u : ℝ) - (m : ℝ)|} ⊆
        {u | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)} ∪
          {u | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)} := fun u hu ↦ by
      rw [Set.mem_ofPred_eq] at hu
      rcases le_abs'.mp hu with h1 | h2
      · exact Or.inr (by rw [Set.mem_ofPred_eq]; linarith)
      · exact Or.inl h2
    calc μ.real {u | r ≤ |(naUnifHeight Λ f t u : ℝ) - (m : ℝ)|}
        ≤ μ.real ({u | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)} ∪
            {u | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)}) := measureReal_mono habs_sub
      _ ≤ μ.real {u | r ≤ (naUnifHeight Λ f t u : ℝ) - (m : ℝ)} +
            μ.real {u | r ≤ (m : ℝ) - (naUnifHeight Λ f t u : ℝ)} := measureReal_union_le _ _
      _ ≤ 2 * Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) := by linarith
      _ ≤ C₀ * Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) :=
          mul_le_mul_of_nonneg_right (le_max_left 2 _) (Real.exp_pos _).le
  · have hr_lt : r < A₃ * Real.log ((t : ℝ) + 2) := not_le.mp hr_large
    have hlog_sq := sq_log_add_two_le ht_real
    have hfrac_le : r ^ 2 / ((t : ℝ) + r) ≤ A₃ ^ 2 * 12 := by
      calc r ^ 2 / ((t : ℝ) + r) ≤ r ^ 2 / (t : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)
        _ ≤ (A₃ * Real.log ((t : ℝ) + 2)) ^ 2 / (t : ℝ) := by
            gcongr
        _ = A₃ ^ 2 * ((Real.log ((t : ℝ) + 2)) ^ 2 / (t : ℝ)) := by ring
        _ ≤ A₃ ^ 2 * 12 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg A₃)
            exact (div_le_iff₀ (by positivity)).mpr hlog_sq
    have h1_le : 1 ≤ C₀ * Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) := by
      have hexp_ge : Real.exp (-(c₀ * (A₃ ^ 2 * 12))) ≤
          Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hfrac_le hc₀_pos.le))
      have hC_ge : Real.exp (c₀ * (A₃ ^ 2 * 12)) ≤ C₀ := le_max_right _ _
      calc (1 : ℝ) = Real.exp (c₀ * (A₃ ^ 2 * 12)) * Real.exp (-(c₀ * (A₃ ^ 2 * 12))) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C₀ * Real.exp (-(c₀ * (r ^ 2 / ((t : ℝ) + r)))) :=
            mul_le_mul hC_ge hexp_ge (Real.exp_pos _).le (le_trans (Real.exp_pos _).le hC_ge)
    exact (measureReal_le_one (μ := μ)).trans h1_le

/-- **Finite-box concentration (`eq:concentration_on_H_t`)**: there exist `c_d > 0` and `C_d > 0`
depending only on `d` such that for every finite box `Λ` containing `0`, all `t ≥ 1`, and all
`r ≥ 0`, `P(|H_t^Λ - 𝔼[H_t^Λ]| ≥ r) ≤ C_d exp (-c_d r^2 / (t + r))`. -/
theorem unifHeight_concentration (d : ℕ) :
    ∃ c_d C_d : ℝ, 0 < c_d ∧ 0 < C_d ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h0 : (0 : Fin d → ℤ) ∈ Λ),
        let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩
        ∀ (t : ℝ≥0), (1 : ℝ≥0) ≤ t → ∀ r : ℝ, 0 ≤ r →
          (unifClockMeasure ↥Λ).real
              {u | r ≤ |(naUnifHeight Λ (seedProfile ⟨0, h0⟩) t u : ℝ) -
                ∫ u', (naUnifHeight Λ (seedProfile ⟨0, h0⟩) t u' : ℝ)
                  ∂(unifClockMeasure ↥Λ)|} ≤
            C_d * Real.exp (-(c_d * (r ^ 2 / ((t : ℝ) + r)))) := by
  obtain ⟨c₀, C₀, hc₀_pos, hC₀_ge, hmain⟩ := unifHeight_concentration_around_meanIndex d
  let K₁ : ℝ := max 1 C₀ * ∑' k : ℕ, (Real.exp (-(c₀ / 2))) ^ k
  have hK₁_pos : 0 < K₁ := by
    have hq_pos : 0 < Real.exp (-(c₀ / 2)) := Real.exp_pos _
    have hq_lt : Real.exp (-(c₀ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsum_pos : 0 < ∑' k : ℕ, (Real.exp (-(c₀ / 2))) ^ k :=
      lt_of_lt_of_le (by simp) ((summable_geometric_of_lt_one hq_pos.le hq_lt).le_tsum 0
        fun k _ ↦ pow_nonneg hq_pos.le k)
    exact mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)) hsum_pos
  let c₁ : ℝ := c₀ / 4
  let C₁ : ℝ := max C₀ (Real.exp (c₁ * (4 * K₁ ^ 2)))
  refine ⟨c₁, C₁, by positivity, lt_of_lt_of_le zero_lt_one (hC₀_ge.trans (le_max_left _ _)),
    fun Λ h0 t ht r hr ↦ ?_⟩
  let _ : Nonempty ↥Λ := ⟨⟨0, h0⟩⟩
  let μ := unifClockMeasure ↥Λ
  let x₀ : ↥Λ := ⟨0, h0⟩
  let f : ↥Λ → WithBot ℕ := seedProfile x₀
  obtain ⟨m, _, _, _, htail_m⟩ := hmain Λ h0 t ht
  let Z : UnifSample ↥Λ → ℝ := fun u ↦ |(naUnifHeight Λ f t u : ℝ) - (m : ℝ)|
  have hX_meas : Measurable (fun u ↦ (naUnifHeight Λ f t u : ℝ)) :=
    measurable_from_top.comp (measurable_naUnifHeight Λ f t)
  have hZ_meas : AEStronglyMeasurable Z μ :=
    continuous_abs.comp_aestronglyMeasurable
      (hX_meas.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr ht
  obtain ⟨_, hZ_int_le⟩ := bernstein_first_moment μ hZ_meas
    (Eventually.of_forall fun _ ↦ abs_nonneg _) ht_real hc₀_pos htail_m
  have hX_int : Integrable (fun u ↦ (naUnifHeight Λ f t u : ℝ)) μ :=
    integrable_naUnifHeight_seed Λ ⟨0, h0⟩ t
  have hdiff_mean : |∫ u, (naUnifHeight Λ f t u : ℝ) ∂μ - (m : ℝ)| ≤ K₁ * Real.sqrt (t : ℝ) := by
    have heq : ∫ u, ((naUnifHeight Λ f t u : ℝ) - (m : ℝ)) ∂μ =
        ∫ u, (naUnifHeight Λ f t u : ℝ) ∂μ - (m : ℝ) := by
      rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul]
    calc |∫ u, (naUnifHeight Λ f t u : ℝ) ∂μ - (m : ℝ)|
        = ‖∫ u, ((naUnifHeight Λ f t u : ℝ) - (m : ℝ)) ∂μ‖ := by rw [heq, Real.norm_eq_abs]
      _ ≤ ∫ u, ‖(naUnifHeight Λ f t u : ℝ) - (m : ℝ)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ u, Z u ∂μ := by simp_rw [Real.norm_eq_abs, Z]
      _ ≤ K₁ * Real.sqrt (t : ℝ) := hZ_int_le
  by_cases hr_small : r ≤ 2 * K₁ * Real.sqrt (t : ℝ)
  · have hfrac_le : r ^ 2 / ((t : ℝ) + r) ≤ 4 * K₁ ^ 2 := by
      have hsq : r ^ 2 ≤ 4 * K₁ ^ 2 * (t : ℝ) := by
        calc r ^ 2 ≤ (2 * K₁ * Real.sqrt (t : ℝ)) ^ 2 := pow_le_pow_left₀ hr hr_small 2
          _ = 4 * K₁ ^ 2 * (Real.sqrt (t : ℝ)) ^ 2 := by ring
          _ = 4 * K₁ ^ 2 * (t : ℝ) := by rw [Real.sq_sqrt (by linarith)]
      calc r ^ 2 / ((t : ℝ) + r) ≤ r ^ 2 / (t : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) (by linarith)
        _ ≤ (4 * K₁ ^ 2 * (t : ℝ)) / (t : ℝ) := div_le_div_of_nonneg_right hsq (by linarith)
        _ = 4 * K₁ ^ 2 := mul_div_cancel_right₀ _ (by linarith : (t : ℝ) ≠ 0)
    have h1_le : 1 ≤ C₁ * Real.exp (-(c₁ * (r ^ 2 / ((t : ℝ) + r)))) := by
      have hexp_ge : Real.exp (-(c₁ * (4 * K₁ ^ 2))) ≤
          Real.exp (-(c₁ * (r ^ 2 / ((t : ℝ) + r)))) :=
        Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hfrac_le (by positivity)))
      have hC_ge : Real.exp (c₁ * (4 * K₁ ^ 2)) ≤ C₁ := le_max_right _ _
      calc (1 : ℝ) = Real.exp (c₁ * (4 * K₁ ^ 2)) * Real.exp (-(c₁ * (4 * K₁ ^ 2))) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ C₁ * Real.exp (-(c₁ * (r ^ 2 / ((t : ℝ) + r)))) :=
            mul_le_mul hC_ge hexp_ge (Real.exp_pos _).le
              (le_trans (Real.exp_pos _).le hC_ge)
    exact (measureReal_le_one (μ := μ)).trans h1_le
  · have hr_gt : 2 * K₁ * Real.sqrt (t : ℝ) < r := not_le.mp hr_small
    have hsub : {u | r ≤ |(naUnifHeight Λ f t u : ℝ) - ∫ u', (naUnifHeight Λ f t u' : ℝ) ∂μ|} ⊆
        {u | r / 2 ≤ Z u} := fun u hu ↦ by
      rw [Set.mem_ofPred_eq] at hu ⊢
      dsimp only [Z]
      have htri := abs_sub_le ((naUnifHeight Λ f t u : ℝ)) (m : ℝ)
        (∫ u', (naUnifHeight Λ f t u' : ℝ) ∂μ)
      rw [abs_sub_comm (m : ℝ)] at htri
      linarith
    have htail_r2 : μ.real {u | r ≤ |(naUnifHeight Λ f t u : ℝ) -
        ∫ u', (naUnifHeight Λ f t u' : ℝ) ∂μ|} ≤
        C₀ * Real.exp (-(c₀ * ((r / 2) ^ 2 / ((t : ℝ) + r / 2)))) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (htail_m (r / 2) (by linarith))
    have hfrac_ge : (1 / 4 : ℝ) * (r ^ 2 / ((t : ℝ) + r)) ≤ (r / 2) ^ 2 / ((t : ℝ) + r / 2) := by
      have h1 : (r / 2) ^ 2 / ((t : ℝ) + r) ≤ (r / 2) ^ 2 / ((t : ℝ) + r / 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
      linarith [show (r / 2) ^ 2 / ((t : ℝ) + r) = (1 / 4 : ℝ) * (r ^ 2 / ((t : ℝ) + r)) by ring]
    have hexp_le : Real.exp (-(c₀ * ((r / 2) ^ 2 / ((t : ℝ) + r / 2)))) ≤
        Real.exp (-(c₁ * (r ^ 2 / ((t : ℝ) + r)))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have h1 : c₁ * (r ^ 2 / ((t : ℝ) + r)) = c₀ * ((1 / 4 : ℝ) * (r ^ 2 / ((t : ℝ) + r))) := by
        dsimp only [c₁]; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left hfrac_ge hc₀_pos.le
    exact htail_r2.trans (mul_le_mul (le_max_left _ _) hexp_le (Real.exp_pos _).le
      (zero_le_one.trans (hC₀_ge.trans (le_max_left _ _))))

end FiniteBoxConcentration

/-! ### Passage to `ℤ^d`, duality transfer, and Theorem 1 (`thm:linear_variance_bound`) -/

section LinearVarianceProof

private theorem identDistrib_naTruncHeight_naUnifHeight (d L : ℕ) (t : ℝ≥0) :
    let _ : Nonempty ↥(latticeBox d L) := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
    IdentDistrib (naTruncHeight d (seedInfProfile d) L t)
      (naUnifHeight (latticeBox d L) (seedProfile ⟨0, zero_mem_latticeBox d L⟩) t)
      (latticeClockMeasure d) (unifClockMeasure ↥(latticeBox d L)) := by
  let Λ := latticeBox d L
  let x₀ : ↥Λ := ⟨0, zero_mem_latticeBox d L⟩
  let _ : Nonempty ↥Λ := ⟨x₀⟩
  have hres : (fun x : ↥Λ ↦ seedInfProfile d x.1) = seedProfile x₀ := by
    ext x; by_cases hx : x.1 = 0
    · obtain rfl : x = x₀ := Subtype.ext hx; simp [x₀]
    · simp [hx, show x ≠ x₀ from fun h ↦ hx (congrArg Subtype.val h)]
  have hcomp : naTruncHeight d (seedInfProfile d) L t =
      (naBoxHeight Λ (seedProfile x₀) t) ∘ restrictSiteClock Λ := funext fun ω ↦ by
    rw [Function.comp_apply, naTruncHeight_def, hres]
  have hmp : MeasurePreserving (restrictSiteClock Λ)
      (latticeClockMeasure d) (siteClockMeasure ↥Λ) := by
    rw [latticeClockMeasure_def]; exact measurePreserving_restrictSiteClock Λ
  have hbox_meas : AEMeasurable (naBoxHeight Λ (seedProfile x₀) t) (siteClockMeasure ↥Λ) :=
    aemeasurable_naBoxHeight Λ (seedProfile x₀) t
  have hbox_meas' : AEMeasurable (naBoxHeight Λ (seedProfile x₀) t)
      ((latticeClockMeasure d).map (restrictSiteClock Λ)) := hmp.map_eq.symm ▸ hbox_meas
  have h1 : IdentDistrib (naTruncHeight d (seedInfProfile d) L t)
      (naBoxHeight Λ (seedProfile x₀) t) (latticeClockMeasure d) (siteClockMeasure ↥Λ) := by
    rw [hcomp]
    exact ⟨hbox_meas'.comp_aemeasurable hmp.aemeasurable, hbox_meas, by
      rw [← AEMeasurable.map_map_of_aemeasurable hbox_meas' hmp.aemeasurable, hmp.map_eq]⟩
  exact h1.trans (identDistrib_naBoxHeight_naUnifHeight Λ (seedProfile x₀) t)

private theorem measureReal_naTruncHeight_ne_naInfHeight_le {d L : ℕ} (hL : 1 ≤ L) (t : ℝ≥0) :
    (latticeClockMeasure d).real
        {ω | naTruncHeight d (seedInfProfile d) L t ω ≠
          naInfHeight d (seedInfProfile d) t ω} ≤
      Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - L) := by
  let μ := latticeClockMeasure d
  have hsub : {ω | naTruncHeight d (seedInfProfile d) L t ω ≠
        naInfHeight d (seedInfProfile d) t ω} ⊆
      {ω | L ≤ naTruncRadius d (seedInfProfile d) L t ω} ∪
        {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} := by
    intro ω hne
    by_contra hnot
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_le, not_not] at hnot
    exact hne (naInfHeight_eq_of_stabilizes fun M hM ↦
      naTruncHeight_seed_stabilizes hL hM le_rfl hnot.2 hnot.1).symm
  have hnull : μ.real {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} = 0 := by
    have hae : ∀ᵐ ω ∂μ, GoodSiteClocks (Fin d → ℤ) ω := by
      dsimp only [μ]; rw [latticeClockMeasure_def]; exact ae_goodSiteClocks
    simp [Measure.real_def, ae_iff.mp hae]
  calc μ.real {ω | naTruncHeight d (seedInfProfile d) L t ω ≠
          naInfHeight d (seedInfProfile d) t ω}
      ≤ μ.real ({ω | L ≤ naTruncRadius d (seedInfProfile d) L t ω} ∪
          {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | L ≤ naTruncRadius d (seedInfProfile d) L t ω} +
          μ.real {ω | ¬ GoodSiteClocks (Fin d → ℤ) ω} := measureReal_union_le _ _
    _ ≤ Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - L) := by
        rw [hnull, add_zero]; exact measureReal_naTruncRadius_seed_ge_le d L t hL

/-- **Infinite-volume concentration (`eq:concentration_on_H_t` on `ℤ^d`)**: there exist `c_d > 0`
and `C_d > 0` depending only on `d` such that for all `t ≥ 1` and `r ≥ 0`,
`P(|H_t^{ℤ^d} - 𝔼[H_t^{ℤ^d}]| ≥ r) ≤ C_d exp (-c_d r^2 / (t + r))`. -/
theorem naInfHeight_concentration (d : ℕ) :
    ∃ c_d C_d : ℝ, 0 < c_d ∧ 0 < C_d ∧
      ∀ (t : ℝ≥0), (1 : ℝ≥0) ≤ t → ∀ r : ℝ, 0 ≤ r →
        (latticeClockMeasure d).real
            {ω | r ≤ |(naInfHeight d (seedInfProfile d) t ω : ℝ) -
              ∫ ω', (naInfHeight d (seedInfProfile d) t ω' : ℝ) ∂(latticeClockMeasure d)|} ≤
          C_d * Real.exp (-(c_d * (r ^ 2 / ((t : ℝ) + r)))) := by
  obtain ⟨c_d, C_d, hc_pos, hC_pos, hunif⟩ := unifHeight_concentration d
  refine ⟨c_d, max 1 C_d, hc_pos, by positivity, fun t ht r hr ↦ ?_⟩
  let μ := latticeClockMeasure d
  let H_inf (ω : LatticeSample d) : ℝ := (naInfHeight d (seedInfProfile d) t ω : ℝ)
  let H_tr (L : ℕ) (ω : LatticeSample d) : ℝ := (naTruncHeight d (seedInfProfile d) L t ω : ℝ)
  let C₁ := max 1 C_d
  by_cases hr0 : r = 0
  · subst hr0; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
    exact (measureReal_le_one (μ := μ)).trans (le_max_left 1 C_d)
  · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
    let E_inf : ℝ := ∫ ω', H_inf ω' ∂μ
    let E_L (L : ℕ) : ℝ := ∫ ω', H_tr L ω' ∂μ
    have hE_tend : Tendsto E_L atTop (𝓝 E_inf) := tendsto_integral_naTruncHeight d t
    have hexp_tend : Tendsto
        (fun L : ℕ ↦ Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - (L : ℝ))) atTop (𝓝 0) := by
      simp_rw [sub_eq_neg_add]
      exact Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ _
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
    have hbound_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) r,
        μ.real {ω | r ≤ |H_inf ω - E_inf|} ≤
          ε + C₁ * Real.exp (-(c_d * ((r - ε) ^ 2 / ((t : ℝ) + (r - ε))))) := by
      intro ε ⟨hε_pos, hε_lt⟩
      have h1 : ∀ᶠ L in atTop, |E_L L - E_inf| ≤ ε :=
        (hE_tend.eventually (Metric.closedBall_mem_nhds E_inf hε_pos)).mono fun L hL ↦ by
          simpa only [Metric.mem_closedBall, Real.dist_eq] using hL
      have h2 : ∀ᶠ L : ℕ in atTop,
          Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - (L : ℝ)) ≤ ε :=
        hexp_tend.eventually (Iic_mem_nhds hε_pos)
      obtain ⟨L, hL1, hLE, hLexp⟩ :=
        ((eventually_ge_atTop 1).and (h1.and h2)).exists
      let Λ := latticeBox d L
      let _ : Nonempty ↥Λ := ⟨⟨0, zero_mem_latticeBox d L⟩⟩
      let H_u (u : UnifSample ↥Λ) : ℝ :=
        (naUnifHeight Λ (seedProfile ⟨0, zero_mem_latticeBox d L⟩) t u : ℝ)
      have hId : IdentDistrib (H_tr L) H_u μ (unifClockMeasure ↥Λ) :=
        (identDistrib_naTruncHeight_naUnifHeight d L t).comp measurable_from_top
      have hE_eq : E_L L = ∫ u', H_u u' ∂(unifClockMeasure ↥Λ) := hId.integral_eq
      have hm_set : MeasurableSet {x : ℝ | r - ε ≤ |x - E_L L|} :=
        measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
      have hprob_eq : μ.real {ω | r - ε ≤ |H_tr L ω - E_L L|} =
          (unifClockMeasure ↥Λ).real
            {u | r - ε ≤ |H_u u - ∫ u', H_u u' ∂(unifClockMeasure ↥Λ)|} := by
        rw [Measure.real_def, Measure.real_def, ← hE_eq]
        exact congrArg ENNReal.toReal (hId.measure_mem_eq hm_set)
      have hsub : {ω | r ≤ |H_inf ω - E_inf|} ⊆
          {ω | naTruncHeight d (seedInfProfile d) L t ω ≠
            naInfHeight d (seedInfProfile d) t ω} ∪
          {ω | r - ε ≤ |H_tr L ω - E_L L|} := by
        intro ω hω
        by_cases heq : naTruncHeight d (seedInfProfile d) L t ω =
            naInfHeight d (seedInfProfile d) t ω
        · right; rw [Set.mem_ofPred_eq] at hω ⊢
          have hHeq : H_tr L ω = H_inf ω := by dsimp only [H_tr, H_inf]; rw [heq]
          have habs : |E_L L - E_inf| ≤ ε := hLE
          have htri : |H_inf ω - E_inf| ≤ |H_tr L ω - E_L L| + |E_L L - E_inf| := by
            rw [hHeq]; exact abs_sub_le _ _ _
          linarith
        · exact Or.inl heq
      have hconc_L := hunif Λ (zero_mem_latticeBox d L) t ht (r - ε) (by linarith)
      calc μ.real {ω | r ≤ |H_inf ω - E_inf|}
          ≤ μ.real ({ω | naTruncHeight d (seedInfProfile d) L t ω ≠
              naInfHeight d (seedInfProfile d) t ω} ∪
              {ω | r - ε ≤ |H_tr L ω - E_L L|}) := measureReal_mono hsub
        _ ≤ μ.real {ω | naTruncHeight d (seedInfProfile d) L t ω ≠
              naInfHeight d (seedInfProfile d) t ω} +
              μ.real {ω | r - ε ≤ |H_tr L ω - E_L L|} := measureReal_union_le _ _
        _ ≤ Real.exp (Real.exp 1 * (2 * d + 1 : ℝ) * (t : ℝ) - L) +
              C_d * Real.exp (-(c_d * ((r - ε) ^ 2 / ((t : ℝ) + (r - ε))))) := by
            gcongr
            · exact measureReal_naTruncHeight_ne_naInfHeight_le hL1 t
            · rw [hprob_eq]; exact hconc_L
        _ ≤ ε + C₁ * Real.exp (-(c_d * ((r - ε) ^ 2 / ((t : ℝ) + (r - ε))))) :=
            add_le_add hLexp (mul_le_mul_of_nonneg_right (le_max_right 1 C_d) (Real.exp_pos _).le)
    let g (ε : ℝ) : ℝ := ε + C₁ * Real.exp (-(c_d * ((r - ε) ^ 2 / ((t : ℝ) + (r - ε)))))
    have hg_cont : ContinuousAt g 0 := by
      have hden : (t : ℝ) + (r - 0) ≠ 0 := by linarith [NNReal.coe_nonneg t]
      refine continuousAt_id.add (continuousAt_const.mul (Real.continuous_exp.continuousAt.comp
        ((continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).pow 2).div
          (continuousAt_const.add (continuousAt_const.sub continuousAt_id)) hden)).neg)))
    have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (0 + C₁ * Real.exp (-(c_d * (r ^ 2 / ((t : ℝ) + r)))))) :=
      by simpa only [g, sub_zero] using hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), μ.real {ω | r ≤ |H_inf ω - E_inf|} ≤ g ε := by
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
      exact hbound_eps ε hε
    simpa only [zero_add] using ge_of_tendsto hg_tend hev

/-- `naInfHeight d (seedInfProfile d) t` belongs to `L²` under `latticeClockMeasure d` for
all `t : ℝ≥0`. -/
theorem memLp_two_naInfHeight_seed (d : ℕ) (t : ℝ≥0) :
    MemLp (fun ω ↦ (naInfHeight d (seedInfProfile d) t ω : ℝ)) 2 (latticeClockMeasure d) := by
  let μ := latticeClockMeasure d
  let t' : ℝ≥0 := max t 1
  have ht' : (1 : ℝ≥0) ≤ t' := le_max_right t 1
  have htt' : t ≤ t' := le_max_left t 1
  obtain ⟨c_d, C_d, hc_pos, _, hconc⟩ := naInfHeight_concentration d
  let H' : LatticeSample d → ℝ := fun ω ↦ (naInfHeight d (seedInfProfile d) t' ω : ℝ)
  let E' : ℝ := ∫ ω, H' ω ∂μ
  have hH'_meas : AEStronglyMeasurable H' μ :=
    (measurable_from_top.aemeasurable.comp_aemeasurable
      (aemeasurable_naInfHeight d (seedInfProfile d) t')).aestronglyMeasurable
  let Z : LatticeSample d → ℝ := fun ω ↦ |H' ω - E'|
  have hZ_meas : AEStronglyMeasurable Z μ :=
    continuous_abs.comp_aestronglyMeasurable (hH'_meas.sub aestronglyMeasurable_const)
  have hZ_tail : ∀ r : ℝ, 0 ≤ r →
      μ.real {ω | r ≤ Z ω} ≤ C_d * Real.exp (-(c_d * (r ^ 2 / ((t' : ℝ) + r)))) :=
    hconc t' ht'
  obtain ⟨_, hZ_mem, _⟩ := bernstein_second_moment μ hZ_meas
    (Eventually.of_forall fun _ ↦ abs_nonneg _) (NNReal.coe_le_coe.mpr ht') hc_pos hZ_tail
  have hsub_sq : Integrable (fun ω ↦ (H' ω - E') ^ 2) μ := by
    simpa only [Z, sq_abs] using hZ_mem.integrable_sq
  have hsub_mem : MemLp (fun ω ↦ H' ω - E') 2 μ :=
    (memLp_two_iff_integrable_sq (hH'_meas.sub aestronglyMeasurable_const)).mpr hsub_sq
  have hH'_mem : MemLp H' 2 μ := by
    have heq : H' = (fun ω ↦ H' ω - E') + fun _ ↦ E' := funext fun _ ↦ by
      simp only [Pi.add_apply]; ring
    rw [heq]; exact hsub_mem.add (memLp_const E')
  have hH_meas : AEStronglyMeasurable (fun ω ↦ (naInfHeight d (seedInfProfile d) t ω : ℝ)) μ :=
    (measurable_from_top.aemeasurable.comp_aemeasurable
      (aemeasurable_naInfHeight d (seedInfProfile d) t)).aestronglyMeasurable
  have hae_le : ∀ᵐ ω ∂μ, ‖(naInfHeight d (seedInfProfile d) t ω : ℝ)‖ ≤ H' ω := by
    filter_upwards [ae_stabilizes_naTrunc_seed d] with ω ⟨hω, hstab⟩
    obtain ⟨L₁, _, hL₁⟩ := hstab t
    obtain ⟨L₂, _, hL₂⟩ := hstab t'
    let L := max L₁ L₂
    have h_eq1 : naInfHeight d (seedInfProfile d) t ω =
        naTruncHeight d (seedInfProfile d) L t ω :=
      naInfHeight_eq_of_stabilizes fun M hM ↦
        (hL₁ M ((le_max_left L₁ L₂).trans hM) t le_rfl).2.1.trans
          (hL₁ L (le_max_left L₁ L₂) t le_rfl).2.1.symm
    have h_eq2 : naInfHeight d (seedInfProfile d) t' ω =
        naTruncHeight d (seedInfProfile d) L t' ω :=
      naInfHeight_eq_of_stabilizes fun M hM ↦
        (hL₂ M ((le_max_right L₁ L₂).trans hM) t' le_rfl).2.1.trans
          (hL₂ L (le_max_right L₁ L₂) t' le_rfl).2.1.symm
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_le, h_eq1, h_eq2]
    exact naTruncHeight_mono_time (seedInfProfile d) L htt' hω
  exact hH'_mem.mono' hH_meas hae_le

/-- `bdInfHeightAt d (flatInfProfile d) t · 0` is integrable under `latticeClockMeasure d` for
all `t : ℝ≥0`. -/
theorem integrable_bdInfHeightAt_flat_zero (d : ℕ) (t : ℝ≥0) :
    Integrable (fun ω ↦ (bdInfHeightAt d (flatInfProfile d) t ω 0 : ℝ))
      (latticeClockMeasure d) :=
  ((identDistrib_bdInfHeightAt_naInfHeight d t).comp measurable_from_top).symm.integrable_snd
    (integrable_naInfHeight_seed d t)

/-- `bdInfHeightAt d (flatInfProfile d) t · 0` belongs to `L²` under `latticeClockMeasure d` for
all `t : ℝ≥0`. -/
theorem memLp_two_bdInfHeightAt_flat_zero (d : ℕ) (t : ℝ≥0) :
    MemLp (fun ω ↦ (bdInfHeightAt d (flatInfProfile d) t ω 0 : ℝ)) 2 (latticeClockMeasure d) :=
  ((identDistrib_bdInfHeightAt_naInfHeight d t).comp measurable_from_top).symm.memLp_snd
    (memLp_two_naInfHeight_seed d t)

/-- **Linear Variance Bound (`thm:linear_variance_bound`)**: for each dimension `d : ℕ`, there exist
constants `c_d, C_d ∈ (0, ∞)` such that for all `t ≥ 1` and `r ≥ 0`, the ballistic deposition
height at the origin started from the flat initial configuration satisfies the Bernstein tail bound
`P(|f(t, 0) - 𝔼[f(t, 0)]| ≥ r) ≤ C_d exp (-c_d r^2 / (t + r))` (`eq:bernstein_type_bound_on_height`)
and the linear variance bound `Var(f(t, 0)) ≤ C_d t` (`eq:bd_linear_variance`). -/
theorem linear_variance_bound (d : ℕ) :
    ∃ c_d C_d : ℝ, 0 < c_d ∧ 0 < C_d ∧
      (∀ (t : ℝ≥0), (1 : ℝ≥0) ≤ t → ∀ r : ℝ, 0 ≤ r →
        (latticeClockMeasure d).real
            {ω | r ≤ |(bdInfHeightAt d (flatInfProfile d) t ω 0 : ℝ) -
              ∫ ω', (bdInfHeightAt d (flatInfProfile d) t ω' 0 : ℝ) ∂(latticeClockMeasure d)|} ≤
          C_d * Real.exp (-(c_d * (r ^ 2 / ((t : ℝ) + r))))) ∧
      (∀ (t : ℝ≥0), (1 : ℝ≥0) ≤ t →
        variance (fun ω ↦ (bdInfHeightAt d (flatInfProfile d) t ω 0 : ℝ))
          (latticeClockMeasure d) ≤ C_d * (t : ℝ)) := by
  obtain ⟨c_d, C₁, hc_pos, hC₁_pos, hconc⟩ := naInfHeight_concentration d
  let q := Real.exp (-(c_d / 2))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq_norm : ‖q‖ < 1 := (Real.norm_of_nonneg hq_pos.le).symm ▸ hq_lt
  have hsum0 : Summable fun k : ℕ ↦ q ^ k := summable_geometric_of_lt_one hq_pos.le hq_lt
  have hsum1 : Summable fun k : ℕ ↦ (k : ℝ) * q ^ k := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
  have hsum2 : Summable fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * q ^ k := by
    have hfun : (fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) * q ^ k) =
        fun k : ℕ ↦ 2 * ((k : ℝ) * q ^ k) + q ^ k := funext fun k ↦ by push_cast; ring
    rw [hfun]; exact (hsum1.mul_left 2).add hsum0
  let K₂ : ℝ := max 1 C₁ * ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * q ^ k
  have hK₂_pos : 0 < K₂ := by
    have hpos_sum : 0 < ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ) * q ^ k :=
      lt_of_lt_of_le (by simp) (hsum2.le_tsum 0 fun k _ ↦ by positivity)
    exact mul_pos (by positivity) hpos_sum
  let C_d := max C₁ K₂
  have hC_pos : 0 < C_d := lt_of_lt_of_le hC₁_pos (le_max_left C₁ K₂)
  refine ⟨c_d, C_d, hc_pos, hC_pos, fun t ht r hr ↦ ?_, fun t ht ↦ ?_⟩
  · let μ := latticeClockMeasure d
    let X (ω : LatticeSample d) : ℝ := (bdInfHeightAt d (flatInfProfile d) t ω 0 : ℝ)
    let Y (ω : LatticeSample d) : ℝ := (naInfHeight d (seedInfProfile d) t ω : ℝ)
    have hId : IdentDistrib X Y μ μ :=
      (identDistrib_bdInfHeightAt_naInfHeight d t).comp measurable_from_top
    have hE_eq : ∫ ω', X ω' ∂μ = ∫ ω', Y ω' ∂μ := hId.integral_eq
    have hm_set : MeasurableSet {x : ℝ | r ≤ |x - ∫ ω', X ω' ∂μ|} :=
      measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
    have hprob_eq : μ.real {ω | r ≤ |X ω - ∫ ω', X ω' ∂μ|} =
        μ.real {ω | r ≤ |Y ω - ∫ ω', Y ω' ∂μ|} := by
      change μ.real (X ⁻¹' {x : ℝ | r ≤ |x - ∫ ω', X ω' ∂μ|}) =
        μ.real {ω | r ≤ |Y ω - ∫ ω', Y ω' ∂μ|}
      rw [Measure.real_def, Measure.real_def, hId.measure_mem_eq hm_set, hE_eq]; rfl
    rw [hprob_eq]
    exact (hconc t ht r hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ K₂) (Real.exp_pos _).le)
  · let μ := latticeClockMeasure d
    let X (ω : LatticeSample d) : ℝ := (bdInfHeightAt d (flatInfProfile d) t ω 0 : ℝ)
    let Y (ω : LatticeSample d) : ℝ := (naInfHeight d (seedInfProfile d) t ω : ℝ)
    have hId : IdentDistrib X Y μ μ :=
      (identDistrib_bdInfHeightAt_naInfHeight d t).comp measurable_from_top
    have hE_eq : ∫ ω', X ω' ∂μ = ∫ ω', Y ω' ∂μ := hId.integral_eq
    have hm_set (r : ℝ) : MeasurableSet {x : ℝ | r ≤ |x - ∫ ω', X ω' ∂μ|} :=
      measurableSet_le measurable_const (continuous_id.sub continuous_const).abs.measurable
    have htail_X : ∀ r : ℝ, 0 ≤ r →
        μ.real {ω | r ≤ |X ω - ∫ ω', X ω' ∂μ|} ≤
          C₁ * Real.exp (-(c_d * (r ^ 2 / ((t : ℝ) + r)))) := fun r hr ↦ by
      have hprob_eq : μ.real {ω | r ≤ |X ω - ∫ ω', X ω' ∂μ|} =
          μ.real {ω | r ≤ |Y ω - ∫ ω', Y ω' ∂μ|} := by
        change μ.real (X ⁻¹' {x : ℝ | r ≤ |x - ∫ ω', X ω' ∂μ|}) =
          μ.real {ω | r ≤ |Y ω - ∫ ω', Y ω' ∂μ|}
        rw [Measure.real_def, Measure.real_def, hId.measure_mem_eq (hm_set r), hE_eq]; rfl
      rw [hprob_eq]; exact hconc t ht r hr
    have hX_ae : AEMeasurable X μ :=
      measurable_from_top.comp_aemeasurable (aemeasurable_bdInfHeightAt d (flatInfProfile d) t 0)
    have hZ_meas : AEStronglyMeasurable (fun ω ↦ |X ω - ∫ ω', X ω' ∂μ|) μ :=
      continuous_abs.comp_aestronglyMeasurable
        (hX_ae.aestronglyMeasurable.sub aestronglyMeasurable_const)
    obtain ⟨_, _, hsq_le⟩ := bernstein_second_moment μ hZ_meas
      (Eventually.of_forall fun _ ↦ abs_nonneg _) (NNReal.coe_le_coe.mpr ht) hc_pos htail_X
    rw [variance_eq_integral hX_ae]
    simp_rw [← sq_abs (X _ - ∫ ω', X ω' ∂μ)]
    exact hsq_le.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ K₂) (NNReal.coe_nonneg t))

end LinearVarianceProof

end Papers.arxiv_2609_24056
