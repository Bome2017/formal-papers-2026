module

public import Papers.arxiv_2610_15610.KernelBounds

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

/-!
# Error Decomposition and Upper Bounds for `S^\theta` Summation Methods

This module formalizes Section 4.2 of Solodky and Volynets (`arXiv:2610.15610v1`), proving the
three-term error decomposition, uniform convergence and tail error of Fourier--Hermite expansions
on weighted Wiener spaces `W_s^\mu`, the `S^\theta` multiplier smoothing error, the `ℓ^p` noise
propagation bound via the power kernel `K_{N, p'}`, the balanced accuracy theorem at truncation
levels `N ≍ δ^{-1/ρ}` (in particular `N_* = ⌈δ^{-1/ρ}⌉`), and the exponent comparison against the
standard maximum-norm estimation scheme.

## Main declarations

* **Error decomposition (Eq. (4.8))**:
  `Papers.arxiv_2610_15610.summation_error_decomp`.
* **Fourier--Hermite series convergence and tail bound (Lemma 4.4)**:
  `Papers.arxiv_2610_15610.hermiteSeriesFun`,
  `Papers.arxiv_2610_15610.hermiteSeriesFun_def`,
  `Papers.arxiv_2610_15610.hermiteSeries_uniform_continuous_ae`,
  `Papers.arxiv_2610_15610.fourier_tail_error_bound`.
* **`S^\theta` smoothing error bound (Lemma 4.5)**:
  `Papers.arxiv_2610_15610.smoothing_error_bound`.
* **Noise propagation error bound (Lemma 4.6)**:
  `Papers.arxiv_2610_15610.noise_error_bound_via_powerKernel`,
  `Papers.arxiv_2610_15610.noise_error_bound`.
* **Combined and balanced accuracy bounds (Theorem 4.7)**:
  `Papers.arxiv_2610_15610.accuracy_error_bound`,
  `Papers.arxiv_2610_15610.optTruncation_accuracy_bound`.
* **Standard-scheme exponent comparison (Remark 4.8)**:
  `Papers.arxiv_2610_15610.stdBetaExp`, `Papers.arxiv_2610_15610.stdAPlusExp`,
  `Papers.arxiv_2610_15610.stdTrExp`,
  `Papers.arxiv_2610_15610.std_scheme_exponent_comparison`.

## Source correspondence

* `HerMin_20261011_en.tex` (`arXiv:2610.15610v1`):
  - Section 4.2, Eq. (4.8): `Papers.arxiv_2610_15610.summation_error_decomp`.
  - Section 4.2, Lemma 4.4:
    `Papers.arxiv_2610_15610.hermiteSeriesFun`,
    `Papers.arxiv_2610_15610.hermiteSeries_uniform_continuous_ae`,
    `Papers.arxiv_2610_15610.fourier_tail_error_bound`.
  - Section 4.2, Lemma 4.5:
    `Papers.arxiv_2610_15610.smoothing_error_bound`.
  - Section 4.2, Lemma 4.6:
    `Papers.arxiv_2610_15610.noise_error_bound_via_powerKernel`,
    `Papers.arxiv_2610_15610.noise_error_bound`.
  - Section 4.2, Theorem 4.7:
    `Papers.arxiv_2610_15610.accuracy_error_bound`,
    `Papers.arxiv_2610_15610.optTruncation_accuracy_bound`.
  - Section 4.2, Remark 4.8:
    `Papers.arxiv_2610_15610.stdBetaExp`, `Papers.arxiv_2610_15610.stdAPlusExp`,
    `Papers.arxiv_2610_15610.stdTrExp`,
    `Papers.arxiv_2610_15610.std_scheme_exponent_comparison`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace Papers.arxiv_2610_15610

/-! ### 1. Three-term error decomposition (`\eqref{eq:fullError}`) -/

/-- Three-term decomposition of the recovery error of a summation method `S_N^\nu` into
Fourier tail, multiplier smoothing, and noise propagation terms. -/
theorem summation_error_decomp (g : ℝ → ℝ) (f : Lp ℝ 2 (volume : Measure ℝ))
    (ν : ℕ → ℕ → ℝ) (N : ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    g x - summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x =
      (g x - summationMethod N (fourierMultiplier N) (hermiteCoeff f) x) +
        (summationMethod N (fourierMultiplier N) (hermiteCoeff f) x -
          summationMethod N (ν N) (hermiteCoeff f) x) +
        (summationMethod N (ν N) (hermiteCoeff f) x -
          summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) := by
  ring

/-! ### 2. Logarithmic growth and dyadic geometric-polynomial series helpers -/

private lemma logFactor_two_pow_mul_le (s : ℝ≥0∞) (i : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    logFactor s (2 ^ i * M) ≤ ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * logFactor s M := by
  by_cases hs : s = (4 / 3 : ℝ≥0∞)
  · subst hs
    simp only [logFactor_four_thirds]
    have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hlogM_pos : 0 < Real.log (2 + (M : ℝ)) := Real.log_pos (by linarith)
    have hpow_nat : 2 + 2 ^ i * M ≤ (2 + M) ^ (i + 1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h2le : 2 ≤ 2 + M := by omega
        calc
          2 + 2 ^ (i + 1) * M
            ≤ 2 * (2 + 2 ^ i * M) := by
              rw [pow_succ', mul_assoc]
              omega
          _ ≤ (2 + M) * (2 + M) ^ (i + 1) := Nat.mul_le_mul h2le ih
          _ = (2 + M) ^ (i + 1 + 1) := (pow_succ' (2 + M) (i + 1)).symm
    have hpow_real : 2 + ((2 ^ i * M : ℕ) : ℝ) ≤ (2 + (M : ℝ)) ^ (i + 1) := by
      exact_mod_cast hpow_nat
    have hlog_le : Real.log (2 + ((2 ^ i * M : ℕ) : ℝ)) ≤
        ((i : ℝ) + 1) * Real.log (2 + (M : ℝ)) := by
      calc
        Real.log (2 + ((2 ^ i * M : ℕ) : ℝ))
          ≤ Real.log ((2 + (M : ℝ)) ^ (i + 1)) := Real.log_le_log (by positivity) hpow_real
        _ = ((i + 1 : ℕ) : ℝ) * Real.log (2 + (M : ℝ)) := Real.log_pow _ _
        _ = ((i : ℝ) + 1) * Real.log (2 + (M : ℝ)) := by push_cast; ring
    have hlog1_nn : 0 ≤ Real.log (2 + ((2 ^ i * M : ℕ) : ℝ)) :=
      (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (2 ^ i * M)])).le
    have hrpow := Real.rpow_le_rpow hlog1_nn hlog_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [Real.mul_rpow (by positivity) hlogM_pos.le] at hrpow
  · simp only [logFactor_of_ne hs, mul_one]
    exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by norm_num)

private lemma summable_rpow_add_one_mul_two_pow_neg {β : ℝ} (hβ : 0 < β) :
    Summable fun i : ℕ ↦ ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β) := by
  have hrew : (fun i : ℕ ↦ ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)) =
      fun i : ℕ ↦ ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-β)) ^ i := by
    ext i
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-β)) i, ← Real.rpow_mul zero_le_two]
    congr 2
    ring
  rw [hrew]
  have h2neg_pos : 0 < (2 : ℝ) ^ (-β) := Real.rpow_pos_of_pos zero_lt_two _
  have h2neg_lt1 : (2 : ℝ) ^ (-β) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_iff_pos.mpr hβ)
  refine summable_of_ratio_norm_eventually_le (r := ((2 : ℝ) ^ (-β) + 1) / 2)
    (by linarith) ?_
  have hlim : Tendsto (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) /
      ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-β)) atTop (𝓝 ((2 : ℝ) ^ (-β))) := by
    have hbase : Tendsto (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)) =
          fun i : ℕ ↦ 1 + 1 / ((i : ℝ) + 1) := by
        ext i
        have hi : (i : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hi]
      rw [h1]
      have hzero : Tendsto (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add hzero
    have hrpow : Tendsto (fun i : ℕ ↦ ((((i + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)) ^ (1 / 4 : ℝ))
        atTop (𝓝 ((1 : ℝ) ^ (1 / 4 : ℝ))) :=
      hbase.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at hrpow
    have hrew2 : (fun i : ℕ ↦ (((i + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) /
        ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-β)) =
        fun i : ℕ ↦ ((((i + 1 : ℕ) : ℝ) + 1) / ((i : ℝ) + 1)) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-β) := by
      ext i
      rw [Real.div_rpow (by positivity) (by positivity)]
    rw [hrew2]
    simpa using hrpow.mul_const ((2 : ℝ) ^ (-β))
  have hev := (tendsto_order.mp hlim).2 (((2 : ℝ) ^ (-β) + 1) / 2) (by linarith)
  refine hev.mono fun i hi ↦ ?_
  have hpos1 : 0 < ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-β)) ^ i := by positivity
  have hpos2 : 0 < (((i + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-β)) ^ (i + 1) := by
    positivity
  rw [Real.norm_of_nonneg hpos1.le, Real.norm_of_nonneg hpos2.le, pow_succ]
  calc
    (((i + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) * (((2 : ℝ) ^ (-β)) ^ i * (2 : ℝ) ^ (-β))
      = ((((i + 1 : ℕ) : ℝ) + 1) ^ (1 / 4 : ℝ) / ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-β)) *
          (((i : ℝ) + 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-β)) ^ i) := by
        have hden : ((i : ℝ) + 1) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
        field_simp [hden]
    _ ≤ (((2 : ℝ) ^ (-β) + 1) / 2) *
          (((i : ℝ) + 1) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ (-β)) ^ i) :=
        mul_le_mul_of_nonneg_right hi.le hpos1.le

private lemma finset_Ico_dyadic_union (M J : ℕ) :
    Finset.Ico M (2 ^ J * M) =
      (Finset.range J).biUnion fun i ↦ Finset.Ico (2 ^ i * M) (2 ^ (i + 1) * M) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : Finset.Ico M (2 ^ (J + 1) * M) =
        Finset.Ico M (2 ^ J * M) ∪ Finset.Ico (2 ^ J * M) (2 ^ (J + 1) * M) := by
      refine (Finset.Ico_union_Ico_eq_Ico ?_ ?_).symm
      · exact Nat.le_mul_of_pos_left M (Nat.two_pow_pos J)
      · exact Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))
    rw [hsplit, ih, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

private lemma finset_Ico_dyadic_disjoint (M : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun i ↦ Finset.Ico (2 ^ i * M) (2 ^ (i + 1) * M)) := by
  intro i _ j _ hij
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro k hki hkj
  rw [Finset.mem_Ico] at hki hkj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hpow : 2 ^ (i + 1) * M ≤ 2 ^ j * M :=
      Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) hlt)
    omega
  · have hpow : 2 ^ (j + 1) * M ≤ 2 ^ i * M :=
      Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) hgt)
    omega

/-! ### 3. Pointwise Fourier--Hermite series and Lemma 4.4 (`\label{lem:tail}`) -/

/-- The pointwise Fourier--Hermite expansion `∑' k : ℕ, a_k(f) h_k(x)` of `f ∈ L²(ℝ)`. -/
def hermiteSeriesFun (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) : ℝ :=
  ∑' k : ℕ, hermiteCoeff f k * TauCeti.hermiteFunction k x

/-- Definitional formula for `hermiteSeriesFun`. -/
theorem hermiteSeriesFun_def (f : Lp ℝ 2 (volume : Measure ℝ)) (x : ℝ) :
    hermiteSeriesFun f x = ∑' k : ℕ, hermiteCoeff f k * TauCeti.hermiteFunction k x := rfl

private lemma dyadic_tail_sum_le {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ} (hμ_pos : 0 < μ)
    (hβ_pos : 0 < betaExp s μ) {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hblk : ∀ {M : ℕ}, 1 ≤ M → ∀ x : ℝ,
      blockHermiteNorm s (Finset.Ico M (2 * M)) x ≤ C₀ * (M : ℝ) ^ barAExp s * logFactor s M)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f)
    {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    Summable (fun k : ℕ ↦ |hermiteCoeff f k * TauCeti.hermiteFunction k x|) ∧
      ∑' k : {k : ℕ // M ≤ k}, |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| ≤
        (C₀ * ∑' i : ℕ, ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * betaExp s μ)) *
          weightedWienerNorm s μ f * (M : ℝ) ^ (-betaExp s μ) * logFactor s M := by
  let β : ℝ := betaExp s μ
  let S_geo : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)
  have hsum_geo : Summable fun i : ℕ ↦ ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β) :=
    summable_rpow_add_one_mul_two_pow_neg hβ_pos
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hnorm_nn : 0 ≤ weightedWienerNorm s μ f := weightedWienerNorm_nonneg s μ f
  have hblock_bound : ∀ i : ℕ,
      ∑ k ∈ Finset.Ico (2 ^ i * M) (2 ^ (i + 1) * M),
        |hermiteCoeff f k * TauCeti.hermiteFunction k x| ≤
      (C₀ * weightedWienerNorm s μ f * (M : ℝ) ^ (-β) * logFactor s M) *
        (((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)) := fun i ↦ by
    let Mi : ℕ := 2 ^ i * M
    have hMi1 : 1 ≤ Mi := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hMi_pos : (0 : ℝ) < Mi := by exact_mod_cast hMi1
    have h2Mi : 2 ^ (i + 1) * M = 2 * Mi := by
      dsimp [Mi]; rw [pow_succ']; ring
    have hsub : ∀ k ∈ Finset.Ico Mi (2 * Mi), Mi ≤ k := fun k hk ↦ (Finset.mem_Ico.mp hk).1
    have hcoeff := finsetSeqLpNorm_le_weightedWienerNorm hs hμ_pos.le hMi1 hsub hf
    have hherm := hblk hMi1 x
    have hhold := finset_sum_abs_mul_hermiteFunction_le hs (Finset.Ico Mi (2 * Mi))
      (hermiteCoeff f) x
    have hlog := logFactor_two_pow_mul_le s i hM
    have hMi_eq : (Mi : ℝ) = (2 : ℝ) ^ i * (M : ℝ) := by dsimp [Mi]; push_cast; ring
    have hpow_comb : (Mi : ℝ) ^ (-μ) * ((Mi : ℝ) ^ barAExp s) =
        (M : ℝ) ^ (-β) * (2 : ℝ) ^ (-(i : ℝ) * β) := by
      rw [← Real.rpow_add hMi_pos, hMi_eq, Real.mul_rpow (by positivity) hM_pos.le,
        ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul zero_le_two]
      have he1 : -μ + barAExp s = -β := by dsimp [β]; rw [betaExp_def]; ring
      rw [he1, mul_comm ((2 : ℝ) ^ ((i : ℝ) * -β))]
      congr 2
      ring
    rw [h2Mi]
    calc
      ∑ k ∈ Finset.Ico Mi (2 * Mi), |hermiteCoeff f k * TauCeti.hermiteFunction k x|
        ≤ finsetSeqLpNorm s (Finset.Ico Mi (2 * Mi)) (hermiteCoeff f) *
            blockHermiteNorm s (Finset.Ico Mi (2 * Mi)) x := hhold
      _ ≤ ((Mi : ℝ) ^ (-μ) * weightedWienerNorm s μ f) *
            (C₀ * (Mi : ℝ) ^ barAExp s * logFactor s Mi) :=
          mul_le_mul hcoeff hherm (blockHermiteNorm_nonneg _ _ _) (by positivity)
      _ = C₀ * weightedWienerNorm s μ f * ((Mi : ℝ) ^ (-μ) * (Mi : ℝ) ^ barAExp s) *
            logFactor s (2 ^ i * M) := by ring
      _ ≤ C₀ * weightedWienerNorm s μ f * ((M : ℝ) ^ (-β) * (2 : ℝ) ^ (-(i : ℝ) * β)) *
            (((i : ℝ) + 1) ^ (1 / 4 : ℝ) * logFactor s M) := by
          rw [hpow_comb]
          refine mul_le_mul_of_nonneg_left hlog ?_
          positivity
      _ = (C₀ * weightedWienerNorm s μ f * (M : ℝ) ^ (-β) * logFactor s M) *
            (((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)) := by ring
  let B : ℝ := (C₀ * weightedWienerNorm s μ f * (M : ℝ) ^ (-β) * logFactor s M) * S_geo
  have hfin_bound : ∀ F : Finset {k : ℕ // M ≤ k},
      ∑ k ∈ F, |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| ≤ B := fun F ↦ by
    let N_max : ℕ := F.sup Subtype.val + 1
    have hsub_Ico : F.map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.Ico M (2 ^ N_max * M) := by
      intro k hk
      rcases Finset.mem_map.mp hk with ⟨⟨k', hk'M⟩, hk'F, rfl⟩
      rw [Finset.mem_Ico]
      refine ⟨hk'M, ?_⟩
      have hk'_lt : k' < N_max := Nat.lt_succ_of_le (Finset.le_sup (f := Subtype.val) hk'F)
      exact lt_of_lt_of_le (hk'_lt.trans Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ hM)
    calc
      ∑ k ∈ F, |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x|
        = ∑ k ∈ F.map ⟨Subtype.val, Subtype.val_injective⟩,
            |hermiteCoeff f k * TauCeti.hermiteFunction k x| :=
          (Finset.sum_map F ⟨Subtype.val, Subtype.val_injective⟩
            (fun k : ℕ ↦ |hermiteCoeff f k * TauCeti.hermiteFunction k x|)).symm
      _ ≤ ∑ k ∈ Finset.Ico M (2 ^ N_max * M),
            |hermiteCoeff f k * TauCeti.hermiteFunction k x| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ico fun _ _ _ ↦ abs_nonneg _
      _ = ∑ i ∈ Finset.range N_max,
            ∑ k ∈ Finset.Ico (2 ^ i * M) (2 ^ (i + 1) * M),
              |hermiteCoeff f k * TauCeti.hermiteFunction k x| := by
          rw [finset_Ico_dyadic_union M N_max, Finset.sum_biUnion]
          exact (finset_Ico_dyadic_disjoint M).subset (Set.subset_univ _)
      _ ≤ ∑ i ∈ Finset.range N_max,
            (C₀ * weightedWienerNorm s μ f * (M : ℝ) ^ (-β) * logFactor s M) *
              (((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)) :=
          Finset.sum_le_sum fun i _ ↦ hblock_bound i
      _ = (C₀ * weightedWienerNorm s μ f * (M : ℝ) ^ (-β) * logFactor s M) *
            ∑ i ∈ Finset.range N_max,
              ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β) := by
          rw [Finset.mul_sum]
      _ ≤ B := by
          refine mul_le_mul_of_nonneg_left
            (hsum_geo.sum_le_tsum (Finset.range N_max) fun i _ ↦ by positivity) ?_
          have := (logFactor_pos s M).le
          positivity
  have htail_summable : Summable fun k : {k : ℕ // M ≤ k} ↦
      |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| :=
    summable_of_sum_le (fun _ ↦ abs_nonneg _) hfin_bound
  have hsummable_nat : Summable fun k : ℕ ↦ |hermiteCoeff f k * TauCeti.hermiteFunction k x| := by
    rw [← summable_subtype_and_compl (s := {k : ℕ | M ≤ k})]
    refine ⟨htail_summable, ?_⟩
    have : Finite {k : ℕ // ¬M ≤ k} :=
      Finite.of_injective
        (fun k : {k : ℕ // ¬M ≤ k} ↦ (⟨k.1, Finset.mem_range.mpr (by omega)⟩ : Finset.range M))
        fun a b h ↦ Subtype.ext (congrArg (Subtype.val : Finset.range M → ℕ) h)
    exact Summable.of_finite
  refine ⟨hsummable_nat, ?_⟩
  have hBeq : B = (C₀ * S_geo) * weightedWienerNorm s μ f * (M : ℝ) ^ (-β) * logFactor s M := by
    dsimp [B]; ring
  exact hBeq ▸ Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) hfin_bound

private lemma tendsto_rpow_neg_mul_logFactor_zero {s : ℝ≥0∞} {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ (-β) * logFactor s (N + 1)) atTop (𝓝 0) := by
  by_cases hs : s = (4 / 3 : ℝ≥0∞)
  · subst hs
    simp only [logFactor_four_thirds]
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x ^ (1 / 4 : ℝ) / x ^ β) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (1 / 4 : ℝ) hβ).tendsto_div_nhds_zero
    have hcomp : Tendsto (fun N : ℕ ↦ 2 + ((N + 1 : ℕ) : ℝ)) atTop atTop := by
      have hnat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact tendsto_atTop_add_const_left atTop 2 hnat
    have hlim2 : Tendsto (fun N : ℕ ↦
        (3 : ℝ) ^ β * (Real.log (2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) /
          (2 + ((N + 1 : ℕ) : ℝ)) ^ β)) atTop (𝓝 0) := by
      simpa using (h1.comp hcomp).const_mul ((3 : ℝ) ^ β)
    refine squeeze_zero (fun N ↦ ?_) (fun N ↦ ?_) hlim2
    · have hlog_nn : 0 ≤ Real.log (2 + ((N + 1 : ℕ) : ℝ)) :=
        (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (N + 1)])).le
      positivity
    · have h2N_pos : (0 : ℝ) < 2 + ((N + 1 : ℕ) : ℝ) := by positivity
      have hle_base : 2 + ((N + 1 : ℕ) : ℝ) ≤ 3 * ((N : ℝ) + 1) := by push_cast; linarith
      have hrpow_le : (3 * ((N : ℝ) + 1)) ^ (-β) ≤ (2 + ((N + 1 : ℕ) : ℝ)) ^ (-β) :=
        Real.rpow_le_rpow_of_nonpos h2N_pos hle_base (neg_nonpos.mpr hβ.le)
      have h3pow : ((N : ℝ) + 1) ^ (-β) ≤ (3 : ℝ) ^ β * (2 + ((N + 1 : ℕ) : ℝ)) ^ (-β) := by
        have hmul : (3 * ((N : ℝ) + 1)) ^ (-β) = (3 : ℝ) ^ (-β) * ((N : ℝ) + 1) ^ (-β) :=
          Real.mul_rpow zero_le_three (by positivity)
        have hinv : (3 : ℝ) ^ β * (3 : ℝ) ^ (-β) = 1 := by
          rw [← Real.rpow_add zero_lt_three, add_neg_cancel, Real.rpow_zero]
        calc
          ((N : ℝ) + 1) ^ (-β)
            = (3 : ℝ) ^ β * ((3 : ℝ) ^ (-β) * ((N : ℝ) + 1) ^ (-β)) := by
              rw [← mul_assoc, hinv, one_mul]
          _ = (3 : ℝ) ^ β * (3 * ((N : ℝ) + 1)) ^ (-β) := by rw [hmul]
          _ ≤ (3 : ℝ) ^ β * (2 + ((N + 1 : ℕ) : ℝ)) ^ (-β) :=
              mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      have hneg : (2 + ((N + 1 : ℕ) : ℝ)) ^ (-β) = ((2 + ((N + 1 : ℕ) : ℝ)) ^ β)⁻¹ :=
        Real.rpow_neg h2N_pos.le β
      have hlog_nn : 0 ≤ Real.log (2 + ((N + 1 : ℕ) : ℝ)) :=
        (Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (N + 1)])).le
      calc
        ((N : ℝ) + 1) ^ (-β) * Real.log (2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ)
          ≤ ((3 : ℝ) ^ β * (2 + ((N + 1 : ℕ) : ℝ)) ^ (-β)) *
              Real.log (2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right h3pow (Real.rpow_nonneg hlog_nn _)
        _ = (3 : ℝ) ^ β * (Real.log (2 + ((N + 1 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) /
              (2 + ((N + 1 : ℕ) : ℝ)) ^ β) := by
            rw [hneg, div_eq_mul_inv]
            ring
  · simp only [logFactor_of_ne hs, mul_one]
    have hcomp : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop := by
      have hnat : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa [Nat.cast_add, Nat.cast_one] using hnat
    exact (tendsto_rpow_neg_atTop hβ).comp hcomp

/-- **Absolute and uniform convergence, continuity, and a.e. equality of the Fourier--Hermite
series (Lemma 4.4, part 1)**: for `1 ≤ s`, `μ > max(0, \bar a(s))`, and `f ∈ W_s^\mu`, the series
`∑' k, a_k(f) h_k(x)` converges absolutely and uniformly on `ℝ`, its sum `hermiteSeriesFun f` is
continuous, and `(f : ℝ → ℝ) =ᵐ[volume] hermiteSeriesFun f`. -/
theorem hermiteSeries_uniform_continuous_ae {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ}
    (hμ_pos : 0 < μ) (hβ_pos : 0 < betaExp s μ)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : memWeightedWienerSpace s μ f) :
    (∀ x : ℝ, Summable fun k : ℕ ↦ |hermiteCoeff f k * TauCeti.hermiteFunction k x|) ∧
      TendstoUniformly (fun N : ℕ ↦ fun x : ℝ ↦
          ∑ k ∈ Finset.range (N + 1), hermiteCoeff f k * TauCeti.hermiteFunction k x)
        (hermiteSeriesFun f) atTop ∧
      Continuous (hermiteSeriesFun f) ∧
      (f : ℝ → ℝ) =ᵐ[volume] hermiteSeriesFun f := by
  obtain ⟨C_blk, hC_blk, hblk⟩ := block_hermite_estimate hs
  let β : ℝ := betaExp s μ
  let S_geo : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)
  let C_tail : ℝ := C_blk * S_geo
  have hS_geo_nn : 0 ≤ S_geo := tsum_nonneg fun i ↦ by positivity
  have hC_tail_nn : 0 ≤ C_tail := mul_nonneg hC_blk.le hS_geo_nn
  have habs_summable :
      ∀ x : ℝ, Summable fun k : ℕ ↦ |hermiteCoeff f k * TauCeti.hermiteFunction k x| :=
    fun x ↦ (dyadic_tail_sum_le hs hμ_pos hβ_pos hC_blk hblk hf le_rfl x).1
  have htail_bound : ∀ N : ℕ, ∀ x : ℝ,
      |hermiteSeriesFun f x -
          ∑ k ∈ Finset.range (N + 1), hermiteCoeff f k * TauCeti.hermiteFunction k x| ≤
        C_tail * weightedWienerNorm s μ f * ((N : ℝ) + 1) ^ (-β) * logFactor s (N + 1) := by
    intro N x
    have hsum_nat := (habs_summable x).of_abs
    have hsplit := hsum_nat.sum_add_tsum_compl (s := Finset.range (N + 1))
    have hdiff : hermiteSeriesFun f x -
        ∑ k ∈ Finset.range (N + 1), hermiteCoeff f k * TauCeti.hermiteFunction k x =
        ∑' k : ↑(↑(Finset.range (N + 1)) : Set ℕ)ᶜ,
          hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x := by
      rw [hermiteSeriesFun_def, ← hsplit]
      ring
    let e : {k : ℕ // N + 1 ≤ k} ≃ ↑(↑(Finset.range (N + 1)) : Set ℕ)ᶜ :=
      Equiv.subtypeEquivRight fun k ↦ by simp
    have htsum_eq : ∑' k : ↑(↑(Finset.range (N + 1)) : Set ℕ)ᶜ,
          hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x =
        ∑' k : {k : ℕ // N + 1 ≤ k},
          hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x :=
      (e.tsum_eq fun k ↦ hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x).symm
    have hsub_summable : Summable fun k : {k : ℕ // N + 1 ≤ k} ↦
        |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| :=
      (habs_summable x).subtype _
    have hsub_norm : Summable fun k : {k : ℕ // N + 1 ≤ k} ↦
        ‖hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x‖ := by
      simpa only [Real.norm_eq_abs] using hsub_summable
    have hdt := (dyadic_tail_sum_le hs hμ_pos hβ_pos hC_blk hblk hf (Nat.succ_pos N) x).2
    rw [hdiff, htsum_eq]
    calc
      |∑' k : {k : ℕ // N + 1 ≤ k}, hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x|
        ≤ ∑' k : {k : ℕ // N + 1 ≤ k}, |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| := by
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_norm
      _ ≤ C_tail * weightedWienerNorm s μ f * (((N + 1 : ℕ) : ℝ)) ^ (-β) * logFactor s (N + 1) :=
          hdt
      _ = C_tail * weightedWienerNorm s μ f * ((N : ℝ) + 1) ^ (-β) * logFactor s (N + 1) := by
          push_cast; rfl
  have hunif : TendstoUniformly (fun N : ℕ ↦ fun x : ℝ ↦
        ∑ k ∈ Finset.range (N + 1), hermiteCoeff f k * TauCeti.hermiteFunction k x)
      (hermiteSeriesFun f) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    let K : ℝ := C_tail * weightedWienerNorm s μ f
    have hK_nn : 0 ≤ K := mul_nonneg hC_tail_nn (weightedWienerNorm_nonneg s μ f)
    have hlim :
        Tendsto (fun N : ℕ ↦ K * (((N : ℝ) + 1) ^ (-β) * logFactor s (N + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_mul_logFactor_zero (s := s) hβ_pos).const_mul K
    have hev := (tendsto_order.mp hlim).2 ε hε
    refine hev.mono fun N hN x ↦ ?_
    rw [Real.dist_eq]
    calc
      |hermiteSeriesFun f x -
          ∑ k ∈ Finset.range (N + 1), hermiteCoeff f k * TauCeti.hermiteFunction k x|
        ≤ K * (((N : ℝ) + 1) ^ (-β) * logFactor s (N + 1)) := by
          dsimp [K]; linarith [htail_bound N x]
      _ < ε := hN
  have hcont : Continuous (hermiteSeriesFun f) :=
    hunif.continuous (Eventually.of_forall fun N ↦
      continuous_finsetSum (Finset.range (N + 1)) fun k _ ↦
        (continuous_const.mul (TauCeti.continuous_hermiteFunction k) :
          Continuous fun x : ℝ ↦ hermiteCoeff f k * TauCeti.hermiteFunction k x)).frequently
  have hae : (f : ℝ → ℝ) =ᵐ[volume] hermiteSeriesFun f := by
    have hLp : Tendsto (fun N : ℕ ↦
        ∑ k ∈ Finset.range N, hermiteCoeff f k • TauCeti.hermiteFunctionLp ℝ k)
        atTop (𝓝 f) :=
      (hasSum_hermiteCoeff_hermiteFunctionLp f).tendsto_sum_nat
    obtain ⟨ns, hns, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae
    have hae_fin : ∀ᵐ x ∂volume, ∀ n : ℕ,
        ((∑ k ∈ Finset.range (ns n),
            hermiteCoeff f k • TauCeti.hermiteFunctionLp ℝ k : Lp ℝ 2 volume) : ℝ → ℝ) x =
          ∑ k ∈ Finset.range (ns n), hermiteCoeff f k * TauCeti.hermiteFunction k x := by
      rw [ae_all_iff]
      intro n
      exact coeFn_lpFromFiniteSupport (Finset.range (ns n)) (hermiteCoeff f)
    filter_upwards [hae_sub, hae_fin] with x hx_sub hx_fin
    have hpt_lim : Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.range (ns n), hermiteCoeff f k * TauCeti.hermiteFunction k x)
        atTop (𝓝 (hermiteSeriesFun f x)) :=
      ((habs_summable x).of_abs.hasSum.tendsto_sum_nat).comp hns.tendsto_atTop
    have hpt_sub : Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.range (ns n), hermiteCoeff f k * TauCeti.hermiteFunction k x)
        atTop (𝓝 ((f : ℝ → ℝ) x)) := by
      simpa only [hx_fin] using hx_sub
    exact tendsto_nhds_unique hpt_sub hpt_lim
  exact ⟨habs_summable, hunif, hcont, hae⟩

/-- **Fourier truncation tail bound (Lemma 4.4, part 2)**: for `1 ≤ s` and `μ > max(0, \bar a(s))`,
there exists `c > 0` depending only on `s` and `μ` such that for every `f ∈ W_s^\mu` and every
`N ≥ 1`, `‖f - S_N f‖_\infty ≤ c * ‖f‖_{s,μ} * N^{-(\mu - \bar a(s))} * L_s(N)`. -/
theorem fourier_tail_error_bound {s : ℝ≥0∞} (hs : 1 ≤ s) {μ : ℝ}
    (hμ_pos : 0 < μ) (hβ_pos : 0 < betaExp s μ) :
    ∃ c > 0, ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, memWeightedWienerSpace s μ f →
      ∀ {N : ℕ}, 1 ≤ N →
        eLpNorm (fun x : ℝ ↦
          (f : ℝ → ℝ) x - summationMethod N (fourierMultiplier N) (hermiteCoeff f) x)
          ⊤ volume ≤
          ENNReal.ofReal
            (c * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) := by
  obtain ⟨C_blk, hC_blk, hblk⟩ := block_hermite_estimate hs
  let β : ℝ := betaExp s μ
  let S_geo : ℝ := ∑' i : ℕ, ((i : ℝ) + 1) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(i : ℝ) * β)
  let c : ℝ := 2 * C_blk * S_geo + 1
  have hS_geo_nn : 0 ≤ S_geo := tsum_nonneg fun i ↦ by positivity
  refine ⟨c, by positivity, fun {f} hf {N} hN ↦ ?_⟩
  obtain ⟨habs, _, hcont, hae⟩ := hermiteSeries_uniform_continuous_ae hs hμ_pos hβ_pos hf
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum_cont : Continuous (fun x : ℝ ↦
      summationMethod N (fourierMultiplier N) (hermiteCoeff f) x) :=
    (summationMethod N (fourierMultiplier N) (hermiteCoeff f)).continuous
  refine eLpNorm_sub_le_of_ae_eq hcont hsum_cont hae fun x ↦ ?_
  have hsum_nat := (habs x).of_abs
  have hsplit := hsum_nat.sum_add_tsum_compl (s := Finset.range (N + 1))
  have hdiff : hermiteSeriesFun f x -
      summationMethod N (fourierMultiplier N) (hermiteCoeff f) x =
      ∑' k : {k : ℕ // N + 1 ≤ k},
        hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x := by
    let e : {k : ℕ // N + 1 ≤ k} ≃ ↑(↑(Finset.range (N + 1)) : Set ℕ)ᶜ :=
      Equiv.subtypeEquivRight fun k ↦ by simp
    rw [hermiteSeriesFun_def, summationMethod_apply, ← hsplit]
    simp only [fourierMultiplier_apply, one_mul, add_sub_cancel_left]
    exact (e.tsum_eq fun k ↦ hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x).symm
  have hdt := (dyadic_tail_sum_le hs hμ_pos hβ_pos hC_blk hblk hf (Nat.succ_pos N) x).2
  have hsub_summable : Summable fun k : {k : ℕ // N + 1 ≤ k} ↦
      |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| :=
    (habs x).subtype _
  have hsub_norm : Summable fun k : {k : ℕ // N + 1 ≤ k} ↦
      ‖hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x‖ := by
    simpa only [Real.norm_eq_abs] using hsub_summable
  have hpow_le : (((N + 1 : ℕ) : ℝ)) ^ (-β) ≤ (N : ℝ) ^ (-β) :=
    Real.rpow_le_rpow_of_nonpos hN_pos (by push_cast; linarith) (neg_nonpos.mpr hβ_pos.le)
  have hlog_le : logFactor s (N + 1) ≤ 2 * logFactor s N := logFactor_add_one_le s N
  have hnorm_nn : 0 ≤ weightedWienerNorm s μ f := weightedWienerNorm_nonneg s μ f
  have hlogN_pos : 0 < logFactor s N := logFactor_pos s N
  rw [hdiff]
  calc
    |∑' k : {k : ℕ // N + 1 ≤ k}, hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x|
      ≤ ∑' k : {k : ℕ // N + 1 ≤ k}, |hermiteCoeff f k.1 * TauCeti.hermiteFunction k.1 x| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsub_norm
    _ ≤ (C_blk * S_geo) * weightedWienerNorm s μ f *
          (((N + 1 : ℕ) : ℝ)) ^ (-β) * logFactor s (N + 1) := hdt
    _ ≤ (C_blk * S_geo) * weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * (2 * logFactor s N) := by
        have h1 : (((N + 1 : ℕ) : ℝ)) ^ (-β) * logFactor s (N + 1) ≤
            (N : ℝ) ^ (-β) * (2 * logFactor s N) :=
          mul_le_mul hpow_le hlog_le (logFactor_pos s (N + 1)).le (Real.rpow_nonneg hN_pos.le _)
        calc
          (C_blk * S_geo) * weightedWienerNorm s μ f *
              (((N + 1 : ℕ) : ℝ)) ^ (-β) * logFactor s (N + 1)
            = ((C_blk * S_geo) * weightedWienerNorm s μ f) *
                ((((N + 1 : ℕ) : ℝ)) ^ (-β) * logFactor s (N + 1)) := by ring
          _ ≤ ((C_blk * S_geo) * weightedWienerNorm s μ f) *
                ((N : ℝ) ^ (-β) * (2 * logFactor s N)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (C_blk * S_geo) * weightedWienerNorm s μ f *
                (N : ℝ) ^ (-β) * (2 * logFactor s N) := by
              ring
    _ ≤ c * weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * logFactor s N := by
        have hcoeff_le : 2 * C_blk * S_geo ≤ c := by dsimp [c]; linarith
        have hrest_nn : 0 ≤ weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * logFactor s N := by
          positivity
        calc
          (C_blk * S_geo) * weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * (2 * logFactor s N)
            = (2 * C_blk * S_geo) *
                (weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * logFactor s N) := by ring
          _ ≤ c * (weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * logFactor s N) :=
              mul_le_mul_of_nonneg_right hcoeff_le hrest_nn
          _ = c * weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * logFactor s N := by ring

/-! ### 4. Multiplier smoothing bound (Lemma 4.5, `\label{lem:smooth}`) -/

/-- **Multiplier smoothing error bound (Lemma 4.5)**: for `1 ≤ s`, `μ > 0`, and any method of
class `S^\theta` with `θ > μ - \bar a(s)`, there exists `c > 0` depending only on `s`, `μ`, and `θ`
such that for every `f ∈ W_s^\mu` and `N ≥ 1`,
`‖S_N f - S_N^\nu f‖_\infty ≤ c * C(\nu) * ‖f‖_{s,μ} * N^{-(\mu - \bar a(s))} * L_s(N)`. -/
theorem smoothing_error_bound {s : ℝ≥0∞} (hs : 1 ≤ s) {μ θ : ℝ} (hμ_pos : 0 < μ)
    (hθ : betaExp s μ < θ) :
    ∃ c > 0, ∀ {ν : ℕ → ℕ → ℝ} {Cν : ℝ}, IsThetaMethod θ Cν ν →
      ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, memWeightedWienerSpace s μ f →
        ∀ {N : ℕ}, 1 ≤ N →
          eLpNorm (fun x : ℝ ↦
            summationMethod N (fourierMultiplier N) (hermiteCoeff f) x -
              summationMethod N (ν N) (hermiteCoeff f) x) ⊤ volume ≤
            ENNReal.ofReal
              (c * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) := by
  obtain ⟨C_blk, hC_blk, hsub_blk⟩ := subblock_hermite_estimate hs
  let β : ℝ := betaExp s μ
  let t : ℝ := θ - β
  have ht_pos : 0 < t := sub_pos.mpr hθ
  have h2t_gt1 : 1 < (2 : ℝ) ^ t := Real.one_lt_rpow one_lt_two ht_pos
  let c : ℝ := C_blk * (2 : ℝ) ^ θ * ((2 : ℝ) ^ t / ((2 : ℝ) ^ t - 1)) + 1
  refine ⟨c, by positivity, fun {ν} {Cν} hν {f} hf {N} hN ↦ ?_⟩
  obtain ⟨hθ_pos, hCν, _⟩ := (isThetaMethod_iff θ Cν ν).mp hν
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont : Continuous (fun x : ℝ ↦
      summationMethod N (fourierMultiplier N) (hermiteCoeff f) x -
        summationMethod N (ν N) (hermiteCoeff f) x) :=
    (summationMethod N (fourierMultiplier N) (hermiteCoeff f)).continuous.sub
      (summationMethod N (ν N) (hermiteCoeff f)).continuous
  refine eLpNorm_continuous_le_of_forall_abs_le hcont fun x ↦ ?_
  have hdiff_eq : summationMethod N (fourierMultiplier N) (hermiteCoeff f) x -
      summationMethod N (ν N) (hermiteCoeff f) x =
      ∑ k ∈ Finset.Icc 1 N, (1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x := by
    rw [summationMethod_apply, summationMethod_apply, ← Finset.sum_sub_distrib]
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have h0_notMem : 0 ∉ Finset.Icc 1 N := by simp
    rw [hsplit, Finset.sum_insert h0_notMem, fourierMultiplier_apply,
      zero_eq_one_of_isThetaMethod hν hN]
    simp only [one_mul, sub_self, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierMultiplier_apply]
    ring
  let I : ℕ := Nat.log 2 N
  let B : ℕ → Finset ℕ := fun i ↦ Finset.Icc 1 N ∩ Finset.Ico (2 ^ i) (2 ^ (i + 1))
  have hcover : Finset.Icc 1 N = (Finset.range (I + 1)).biUnion B := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_inter,
      Finset.mem_Ico, B]
    constructor
    · rintro ⟨hk1, hkN⟩
      refine ⟨Nat.log 2 k, Nat.lt_succ_of_le (Nat.log_mono_right hkN), ⟨hk1, hkN⟩,
        Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) k⟩
    · rintro ⟨_, _, hkIcc, _⟩
      exact hkIcc
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (I + 1))) B := by
    intro i _ j _ hij
    change Disjoint (B i) (B j)
    rw [Finset.disjoint_left]
    intro k hki hkj
    have h1 := (Finset.mem_Ico.mp (Finset.mem_inter.mp hki).2)
    have h2 := (Finset.mem_Ico.mp (Finset.mem_inter.mp hkj).2)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hgt
      omega
  have hblock : ∀ i ∈ Finset.range (I + 1),
      ∑ k ∈ B i, |(1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x| ≤
        (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) * logFactor s N) *
          ((2 : ℝ) ^ t) ^ i := by
    intro i _
    let Mi : ℕ := 2 ^ i
    have hMi1 : 1 ≤ Mi := Nat.one_le_two_pow
    have hMi_pos : (0 : ℝ) < Mi := by exact_mod_cast hMi1
    have hnorm_nn : 0 ≤ weightedWienerNorm s μ f := weightedWienerNorm_nonneg s μ f
    have hlogN_pos : 0 < logFactor s N := logFactor_pos s N
    have hrhs_nn : 0 ≤
        (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) * logFactor s N) *
          ((2 : ℝ) ^ t) ^ i := by
      positivity
    rcases (B i).eq_empty_or_nonempty with hemp | ⟨k₀, hk₀⟩
    · simp [hemp, hrhs_nn]
    · have hk₀_N : k₀ ≤ N := (Finset.mem_Icc.mp (Finset.mem_inter.mp hk₀).1).2
      have hk₀_Mi : Mi ≤ k₀ := (Finset.mem_Ico.mp (Finset.mem_inter.mp hk₀).2).1
      have hlog_le : logFactor s Mi ≤ logFactor s N := logFactor_mono s (hk₀_Mi.trans hk₀_N)
      have hBi_sub_Ico : B i ⊆ Finset.Ico Mi (2 * Mi) := by
        intro k hk
        have h := Finset.mem_Ico.mp (Finset.mem_inter.mp hk).2
        rw [Finset.mem_Ico]
        refine ⟨h.1, ?_⟩
        have h2Mi : 2 ^ (i + 1) = 2 * Mi := by dsimp [Mi]; rw [pow_succ']
        omega
      have hBi_ge : ∀ k ∈ B i, Mi ≤ k := fun k hk ↦ (Finset.mem_Ico.mp (hBi_sub_Ico hk)).1
      have hmul_bd : ∀ k ∈ B i, |1 - ν N k| ≤ Cν * (2 : ℝ) ^ θ * (Mi : ℝ) ^ θ * (N : ℝ) ^ (-θ) := by
        intro k hk
        have hkN : k ≤ N := (Finset.mem_Icc.mp (Finset.mem_inter.mp hk).1).2
        have hk_lt : (k : ℝ) ≤ 2 * (Mi : ℝ) := by
          have h := (Finset.mem_Ico.mp (Finset.mem_inter.mp hk).2).2
          have hnat : k ≤ 2 * Mi := by
            have : 2 ^ (i + 1) = 2 * Mi := by dsimp [Mi]; rw [pow_succ']
            omega
          exact_mod_cast hnat
        have hrpow1 : ((k : ℝ) / (N : ℝ)) ^ θ ≤ (2 * (Mi : ℝ) / (N : ℝ)) ^ θ :=
          Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hk_lt hN_pos.le) hθ_pos.le
        have hdiv_eq : (2 * (Mi : ℝ) / (N : ℝ)) ^ θ =
            (2 : ℝ) ^ θ * (Mi : ℝ) ^ θ * (N : ℝ) ^ (-θ) := by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow zero_le_two hMi_pos.le, Real.inv_rpow hN_pos.le,
            ← Real.rpow_neg hN_pos.le]
        calc
          |1 - ν N k| ≤ Cν * ((k : ℝ) / (N : ℝ)) ^ θ := abs_one_sub_le_of_isThetaMethod hν hN hkN
          _ ≤ Cν * (2 * (Mi : ℝ) / (N : ℝ)) ^ θ := mul_le_mul_of_nonneg_left hrpow1 hCν.le
          _ = Cν * (2 : ℝ) ^ θ * (Mi : ℝ) ^ θ * (N : ℝ) ^ (-θ) := by rw [hdiv_eq]; ring
      have hterm : ∑ k ∈ B i, |(1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x| ≤
          (Cν * (2 : ℝ) ^ θ * (Mi : ℝ) ^ θ * (N : ℝ) ^ (-θ)) *
            ∑ k ∈ B i, |hermiteCoeff f k * TauCeti.hermiteFunction k x| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [mul_assoc, abs_mul]
        exact mul_le_mul_of_nonneg_right (hmul_bd k hk) (abs_nonneg _)
      have hhold := finset_sum_abs_mul_hermiteFunction_le hs (B i) (hermiteCoeff f) x
      have hcoeff := finsetSeqLpNorm_le_weightedWienerNorm hs hμ_pos.le hMi1 hBi_ge hf
      have hherm := hsub_blk hMi1 hBi_sub_Ico x
      have hMi_pow : (Mi : ℝ) ^ θ * ((Mi : ℝ) ^ (-μ) * ((Mi : ℝ) ^ barAExp s)) =
          ((2 : ℝ) ^ t) ^ i := by
        rw [← Real.rpow_add hMi_pos, ← Real.rpow_add hMi_pos]
        have hMi_eq : (Mi : ℝ) = (2 : ℝ) ^ i := by dsimp [Mi]; push_cast; rfl
        rw [hMi_eq, ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ t) i, ← Real.rpow_mul zero_le_two]
        congr 1
        rw [show t = θ - (μ - barAExp s) from rfl]
        ring
      calc
        ∑ k ∈ B i, |(1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x|
          ≤ (Cν * (2 : ℝ) ^ θ * (Mi : ℝ) ^ θ * (N : ℝ) ^ (-θ)) *
              ∑ k ∈ B i, |hermiteCoeff f k * TauCeti.hermiteFunction k x| := hterm
        _ ≤ (Cν * (2 : ℝ) ^ θ * (Mi : ℝ) ^ θ * (N : ℝ) ^ (-θ)) *
              (((Mi : ℝ) ^ (-μ) * weightedWienerNorm s μ f) *
                (C_blk * (Mi : ℝ) ^ barAExp s * logFactor s Mi)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hhold.trans
              (mul_le_mul hcoeff hherm (blockHermiteNorm_nonneg _ _ _) (by positivity))
        _ = (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) *
              logFactor s Mi) *
              ((Mi : ℝ) ^ θ * ((Mi : ℝ) ^ (-μ) * ((Mi : ℝ) ^ barAExp s))) := by ring
        _ ≤ (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) *
              logFactor s N) *
              ((2 : ℝ) ^ t) ^ i := by
            rw [hMi_pow]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hgeom_sum : ∑ i ∈ Finset.range (I + 1), ((2 : ℝ) ^ t) ^ i ≤
      ((2 : ℝ) ^ t / ((2 : ℝ) ^ t - 1)) * (N : ℝ) ^ t := by
    have hne1 : (2 : ℝ) ^ t ≠ 1 := ne_of_gt h2t_gt1
    have hsub_pos : 0 < (2 : ℝ) ^ t - 1 := sub_pos.mpr h2t_gt1
    rw [geom_sum_eq hne1]
    have h2I_le : ((2 : ℝ) ^ I) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hpow_le : ((2 : ℝ) ^ t) ^ (I + 1) ≤ (2 : ℝ) ^ t * (N : ℝ) ^ t := by
      rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ t) I, ← Real.rpow_mul zero_le_two,
        mul_comm t (I : ℝ), Real.rpow_mul zero_le_two, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h2I_le ht_pos.le)
        (by positivity)
    calc
      (((2 : ℝ) ^ t) ^ (I + 1) - 1) / ((2 : ℝ) ^ t - 1)
        ≤ ((2 : ℝ) ^ t) ^ (I + 1) / ((2 : ℝ) ^ t - 1) :=
          div_le_div_of_nonneg_right (by linarith) hsub_pos.le
      _ ≤ ((2 : ℝ) ^ t * (N : ℝ) ^ t) / ((2 : ℝ) ^ t - 1) :=
          div_le_div_of_nonneg_right hpow_le hsub_pos.le
      _ = ((2 : ℝ) ^ t / ((2 : ℝ) ^ t - 1)) * (N : ℝ) ^ t := by ring
  have hnorm_nn : 0 ≤ weightedWienerNorm s μ f := weightedWienerNorm_nonneg s μ f
  have hlogN_pos : 0 < logFactor s N := logFactor_pos s N
  have hN_pow_comb : (N : ℝ) ^ (-θ) * (N : ℝ) ^ t = (N : ℝ) ^ (-β) := by
    rw [← Real.rpow_add hN_pos]
    congr 1
    dsimp [t]; ring
  rw [hdiff_eq, hcover, Finset.sum_biUnion hdisj]
  calc
    |∑ i ∈ Finset.range (I + 1),
        ∑ k ∈ B i, (1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x|
      ≤ ∑ i ∈ Finset.range (I + 1),
          |∑ k ∈ B i, (1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (I + 1),
          ∑ k ∈ B i, |(1 - ν N k) * hermiteCoeff f k * TauCeti.hermiteFunction k x| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (I + 1),
          (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) * logFactor s N) *
            ((2 : ℝ) ^ t) ^ i :=
        Finset.sum_le_sum hblock
    _ = (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) * logFactor s N) *
          ∑ i ∈ Finset.range (I + 1), ((2 : ℝ) ^ t) ^ i := by
        rw [Finset.mul_sum]
    _ ≤ (C_blk * Cν * (2 : ℝ) ^ θ * weightedWienerNorm s μ f * (N : ℝ) ^ (-θ) * logFactor s N) *
          (((2 : ℝ) ^ t / ((2 : ℝ) ^ t - 1)) * (N : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
    _ = (C_blk * (2 : ℝ) ^ θ * ((2 : ℝ) ^ t / ((2 : ℝ) ^ t - 1))) *
          Cν * weightedWienerNorm s μ f * ((N : ℝ) ^ (-θ) * (N : ℝ) ^ t) * logFactor s N := by
        ring
    _ ≤ c * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-β) * logFactor s N := by
        rw [hN_pow_comb]
        have hcle : C_blk * (2 : ℝ) ^ θ * ((2 : ℝ) ^ t / ((2 : ℝ) ^ t - 1)) ≤ c := by
          dsimp [c]; linarith
        refine mul_le_mul_of_nonneg_right ?_ hlogN_pos.le
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
        refine mul_le_mul_of_nonneg_right ?_ hnorm_nn
        exact mul_le_mul_of_nonneg_right hcle hCν.le

/-! ### 5. Noise propagation bound (Lemma 4.6, `\label{lem:noise}`) -/

private lemma finsetSeqLpNorm_le_lp_norm {p : ℝ≥0∞} (hp : 1 ≤ p) (S : Finset ℕ)
    (ξ : lp (fun _ : ℕ ↦ ℝ) p) : finsetSeqLpNorm p S (fun k ↦ ξ k) ≤ ‖ξ‖ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [finsetSeqLpNorm_top, ← Real.coe_toNNReal ‖ξ‖ (norm_nonneg ξ), NNReal.coe_le_coe,
      Finset.sup_le_iff]
    intro k _
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal ‖ξ‖ (norm_nonneg ξ)]
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero ξ k
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [finsetSeqLpNorm_ne_top hp_top]
    have hsum : ∑ k ∈ S, |ξ k| ^ p.toReal ≤ ‖ξ‖ ^ p.toReal := by
      have htsum := lp.norm_rpow_eq_tsum hp0 ξ
      simp_rw [Real.norm_eq_abs] at htsum
      rw [htsum]
      exact ((lp.memℓp ξ).summable hp0).sum_le_tsum S fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum
      (one_div_nonneg.mpr hp0.le)
    rwa [← Real.rpow_mul (norm_nonneg ξ), mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow

private lemma noise_diff_eq_neg_sum (f : Lp ℝ 2 (volume : Measure ℝ))
    (ν : ℕ → ℕ → ℝ) (N : ℕ) (ξ : ℕ → ℝ) (x : ℝ) :
    summationMethod N (ν N) (hermiteCoeff f) x -
      summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x =
      -(∑ k ∈ Finset.range (N + 1), ν N k * ξ k * TauCeti.hermiteFunction k x) := by
  rw [summationMethod_apply, summationMethod_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma abs_noise_diff_le_holder {p : ℝ≥0∞} (hp : 1 ≤ p) {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsThetaMethod θ Cν ν) {N : ℕ} (hN : 1 ≤ N) (f : Lp ℝ 2 (volume : Measure ℝ))
    (ξ : lp (fun _ : ℕ ↦ ℝ) p) (x : ℝ) :
    |summationMethod N (ν N) (hermiteCoeff f) x -
        summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x| ≤
      (1 + Cν) * ‖ξ‖ * blockHermiteNorm p (Finset.range (N + 1)) x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [noise_diff_eq_neg_sum, abs_neg]
  have h1 : |∑ k ∈ Finset.range (N + 1), ν N k * ξ k * TauCeti.hermiteFunction k x| ≤
      (1 + Cν) * ∑ k ∈ Finset.range (N + 1), |ξ k * TauCeti.hermiteFunction k x| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le_one_add_of_isThetaMethod hν hN hkN) (abs_nonneg _)
  have hhold := finset_sum_abs_mul_hermiteFunction_le hp (Finset.range (N + 1)) (fun k ↦ ξ k) x
  have hξ := finsetSeqLpNorm_le_lp_norm hp (Finset.range (N + 1)) ξ
  obtain ⟨_, hCν, _⟩ := (isThetaMethod_iff θ Cν ν).mp hν
  calc
    |∑ k ∈ Finset.range (N + 1), ν N k * ξ k * TauCeti.hermiteFunction k x|
      ≤ (1 + Cν) * ∑ k ∈ Finset.range (N + 1), |ξ k * TauCeti.hermiteFunction k x| := h1
    _ ≤ (1 + Cν) * (finsetSeqLpNorm p (Finset.range (N + 1)) (fun k ↦ ξ k) *
          blockHermiteNorm p (Finset.range (N + 1)) x) :=
        mul_le_mul_of_nonneg_left hhold (by positivity)
    _ ≤ (1 + Cν) * (‖ξ‖ * blockHermiteNorm p (Finset.range (N + 1)) x) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hξ (blockHermiteNorm_nonneg _ _ _)
    _ = (1 + Cν) * ‖ξ‖ * blockHermiteNorm p (Finset.range (N + 1)) x := by ring

/-- **Noise propagation bound via the power kernel (Lemma 4.6, part 1)**: for `1 < p ≤ ∞`,
`‖S_N^\nu f - S_N^\nu(f + ξ)‖_\infty ≤ (1 + C(\nu)) * δ * K_{N, p'}^{1/p'}`. -/
theorem noise_error_bound_via_powerKernel {p : ℝ≥0∞} (hp : 1 < p) {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsThetaMethod θ Cν ν) {N : ℕ} (hN : 1 ≤ N) (f : Lp ℝ 2 (volume : Measure ℝ))
    {δ : ℝ} {ξ : lp (fun _ : ℕ ↦ ℝ) p} (hξ : ‖ξ‖ ≤ δ) :
    eLpNorm (fun x : ℝ ↦
      summationMethod N (ν N) (hermiteCoeff f) x -
        summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) ⊤ volume ≤
      ENNReal.ofReal
        ((1 + Cν) * δ *
          (powerKernel N (ENNReal.conjExponent p).toReal) ^
            (1 / (ENNReal.conjExponent p).toReal)) := by
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  obtain ⟨_, hCν, _⟩ := (isThetaMethod_iff θ Cν ν).mp hν
  have hδ : 0 ≤ δ := (norm_nonneg ξ).trans hξ
  set q : ℝ := (ENNReal.conjExponent p).toReal
  have hconj := ENNReal.HolderConjugate.conjExponent hp.le
  have hq_ne_top : ENNReal.conjExponent p ≠ ⊤ := by
    rw [ENNReal.conjExponent]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp).ne'⟩
  have hq_pos : 0 < q := ENNReal.toReal_pos hconj.symm.ne_zero hq_ne_top
  have hcont : Continuous (fun x : ℝ ↦
      summationMethod N (ν N) (hermiteCoeff f) x -
        summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) :=
    (summationMethod N (ν N) (hermiteCoeff f)).continuous.sub
      (summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k)).continuous
  refine eLpNorm_continuous_le_of_forall_abs_le hcont fun x ↦ ?_
  have hblk : blockHermiteNorm p (Finset.range (N + 1)) x ≤ (powerKernel N q) ^ (1 / q) := by
    rw [blockHermiteNorm_of_one_lt hp]
    exact Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (sum_rpow_hermiteFunction_le_powerKernel N hq_pos.le x) (one_div_nonneg.mpr hq_pos.le)
  calc
    |summationMethod N (ν N) (hermiteCoeff f) x -
        summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x|
      ≤ (1 + Cν) * ‖ξ‖ * blockHermiteNorm p (Finset.range (N + 1)) x :=
        abs_noise_diff_le_holder hp.le hν hN f ξ x
    _ ≤ (1 + Cν) * δ * (powerKernel N q) ^ (1 / q) := by
        refine mul_le_mul ?_ hblk (blockHermiteNorm_nonneg _ _ _) (by positivity)
        exact mul_le_mul_of_nonneg_left hξ (by positivity)

/-- **Asymptotic noise propagation bound (Lemma 4.6, part 2)**: for `1 ≤ p ≤ ∞` and any method of
class `S^\theta`, there exists `c > 0` depending only on `p` and `C(\nu)` such that
`‖S_N^\nu f - S_N^\nu(f + ξ)‖_\infty ≤ c * δ * N^{a_+(p)} * L_p(N)` for all `N ≥ 1`. -/
theorem noise_error_bound {p : ℝ≥0∞} (hp : 1 ≤ p) {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsThetaMethod θ Cν ν) :
    ∃ c > 0, ∀ (f : Lp ℝ 2 (volume : Measure ℝ)) {δ : ℝ} {ξ : lp (fun _ : ℕ ↦ ℝ) p},
      ‖ξ‖ ≤ δ → ∀ {N : ℕ}, 1 ≤ N →
        eLpNorm (fun x : ℝ ↦
          summationMethod N (ν N) (hermiteCoeff f) x -
            summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) ⊤ volume ≤
          ENNReal.ofReal (c * δ * (N : ℝ) ^ aPlusExp p * logFactor p N) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨_, hCν, _⟩ := (isThetaMethod_iff θ Cν ν).mp hν
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · obtain ⟨_, C₀, _, _, hpt, _⟩ := pointwise_hermite_estimates
    have hC₀ : 0 < C₀ := by
      have h0 := (hpt 0 0).2
      have hpos : 0 < |TauCeti.hermiteFunction 0 0| := by
        rw [TauCeti.hermiteFunction_zero, abs_pos]
        positivity
      have hmul : 0 < C₀ * ((0 : ℕ) + 1 : ℝ) ^ (-(1 / 12 : ℝ)) := lt_of_lt_of_le hpos h0
      simpa using hmul
    refine ⟨(1 + Cν) * C₀, by positivity, fun f {δ} {ξ} hξ {N} hN ↦ ?_⟩
    have hδ : 0 ≤ δ := (norm_nonneg ξ).trans hξ
    have hcont : Continuous (fun x : ℝ ↦
        summationMethod N (ν N) (hermiteCoeff f) x -
          summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) :=
      (summationMethod N (ν N) (hermiteCoeff f)).continuous.sub
        (summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k)).continuous
    refine eLpNorm_continuous_le_of_forall_abs_le hcont fun x ↦ ?_
    have hblk : blockHermiteNorm 1 (Finset.range (N + 1)) x ≤ C₀ := by
      rw [blockHermiteNorm_one, ← Real.coe_toNNReal C₀ hC₀.le, NNReal.coe_le_coe, Finset.sup_le_iff]
      intro k _
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal C₀ hC₀.le]
      change |TauCeti.hermiteFunction k x| ≤ C₀
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow : ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hk1 (by norm_num)
      calc
        |TauCeti.hermiteFunction k x| ≤ C₀ * ((k : ℝ) + 1) ^ (-(1 / 12 : ℝ)) := (hpt x k).2
        _ ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hrpow hC₀.le
        _ = C₀ := mul_one C₀
    have h1_le_43 : (1 : ℝ≥0∞) ≤ 4 / 3 := by
      rw [← ENNReal.ofReal_one, show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h1_ne_43 : (1 : ℝ≥0∞) ≠ 4 / 3 := by
      intro h; have := congrArg ENNReal.toReal h; norm_num at this
    have ha1 : aPlusExp 1 = 0 := aPlusExp_eq_zero zero_lt_one h1_le_43
    have hL1 : logFactor 1 N = 1 := logFactor_of_ne h1_ne_43 N
    rw [ha1, Real.rpow_zero, mul_one, hL1, mul_one]
    calc
      |summationMethod N (ν N) (hermiteCoeff f) x -
          summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x|
        ≤ (1 + Cν) * ‖ξ‖ * blockHermiteNorm 1 (Finset.range (N + 1)) x :=
          abs_noise_diff_le_holder le_rfl hν hN f ξ x
      _ ≤ ((1 + Cν) * C₀) * δ := by
          have h1 : (1 + Cν) * ‖ξ‖ * blockHermiteNorm 1 (Finset.range (N + 1)) x ≤
              (1 + Cν) * δ * C₀ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hξ (by positivity)) hblk
              (blockHermiteNorm_nonneg _ _ _) (by positivity)
          linarith
  · set q : ℝ := (ENNReal.conjExponent p).toReal
    have hconj := ENNReal.HolderConjugate.conjExponent hp_gt.le
    have hq_ne_top : ENNReal.conjExponent p ≠ ⊤ := by
      rw [ENNReal.conjExponent]
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp_gt).ne'⟩
    have hq_pos : 0 < q := ENNReal.toReal_pos hconj.symm.ne_zero hq_ne_top
    have hsum_inv : q⁻¹ + (p⁻¹).toReal = 1 := by
      rw [← ENNReal.toReal_inv, ← ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hconj.symm.ne_zero)
        (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne'), hconj.symm.inv_add_inv_eq_one,
        ENNReal.toReal_one]
    have hq_ge1 : 1 ≤ q := by
      have hp_inv_nn : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
      have hq_inv_le1 : q⁻¹ ≤ 1 := by linarith
      exact (inv_le_one_iff₀.mp hq_inv_le1).resolve_left (not_le_of_gt hq_pos)
    obtain ⟨_, C_ker, hc_ker, hcC_ker, hker⟩ := powerKernel_asymp_cases hq_ge1
    have hC_ker : 0 < C_ker := hc_ker.trans_le hcC_ker
    have hinv_q : 1 / q = 1 - (p⁻¹).toReal := by
      rw [one_div, ← ENNReal.toReal_inv]
      exact inv_toReal_conjExponent hp_gt.le
    have h43_inv : (((4 / 3 : ℝ≥0∞)⁻¹)).toReal = 3 / 4 := by
      have h : (4 / 3 : ℝ≥0∞)⁻¹ = 3 / 4 :=
        ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
      rw [h, ENNReal.toReal_div]; norm_num
    have hq_lt_iff : q < 4 ↔ (4 / 3 : ℝ≥0∞) < p := by
      have h1 : q < 4 ↔ 1 / 4 < q⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) hq_pos]
      have h2 : (4 / 3 : ℝ≥0∞) < p ↔ (p⁻¹).toReal < 3 / 4 := by
        rw [← h43_inv]
        exact ⟨fun h ↦ ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr (by norm_num))
            (ENNReal.inv_lt_inv.mpr h),
          fun h ↦ ENNReal.inv_lt_inv.mp
            ((ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne')
              (ENNReal.inv_ne_top.mpr (by norm_num))).mp h)⟩
      rw [h1, h2]; constructor <;> intro h <;> linarith
    have hq_eq_iff : q = 4 ↔ p = (4 / 3 : ℝ≥0∞) := by
      have h1 : q = 4 ↔ q⁻¹ = 1 / 4 := by
        constructor
        · intro h; rw [h]; norm_num
        · intro h; have : (q⁻¹)⁻¹ = (1 / 4 : ℝ)⁻¹ := congrArg Inv.inv h; simpa using this
      have h2 : p = (4 / 3 : ℝ≥0∞) ↔ (p⁻¹).toReal = 3 / 4 := by
        rw [← h43_inv]
        exact ⟨fun h ↦ by rw [h], fun h ↦ inv_injective
          ((ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne')
            (ENNReal.inv_ne_top.mpr (by norm_num))).mp h)⟩
      rw [h1, h2]; constructor <;> intro h <;> linarith
    have hq_gt_iff : 4 < q ↔ p < (4 / 3 : ℝ≥0∞) := by
      have h1 : 4 < q ↔ q⁻¹ < 1 / 4 := by
        rw [one_div, inv_lt_inv₀ hq_pos (by norm_num)]
      have h2 : p < (4 / 3 : ℝ≥0∞) ↔ 3 / 4 < (p⁻¹).toReal := by
        rw [← h43_inv]
        exact ⟨fun h ↦ ENNReal.toReal_strict_mono
            (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne') (ENNReal.inv_lt_inv.mpr h),
          fun h ↦ ENNReal.inv_lt_inv.mp
            ((ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr (by norm_num))
              (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hp_gt).ne')).mp h)⟩
      rw [h1, h2]; constructor <;> intro h <;> linarith
    let c : ℝ := (1 + Cν) * (C_ker ^ (1 / q) * (2 : ℝ) ^ aPlusExp p)
    refine ⟨c, by positivity, fun f {δ} {ξ} hξ {N} hN ↦ ?_⟩
    have hδ : 0 ≤ δ := (norm_nonneg ξ).trans hξ
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    refine (noise_error_bound_via_powerKernel hp_gt hν hN f hξ).trans (ENNReal.ofReal_le_ofReal ?_)
    have hbound_ker : (powerKernel N q) ^ (1 / q) ≤
        (C_ker ^ (1 / q) * (2 : ℝ) ^ aPlusExp p) * (N : ℝ) ^ aPlusExp p * logFactor p N := by
      rcases lt_trichotomy q 4 with hq4 | hq4 | hq4
      · have hp43 : (4 / 3 : ℝ≥0∞) < p := hq_lt_iff.mp hq4
        have ha : aPlusExp p = aExp p := aPlusExp_eq_aExp hp43.le
        have hL : logFactor p N = 1 := logFactor_of_ne hp43.ne' N
        have hexp_eq : (1 - q / 4) * (1 / q) = aExp p := by
          have hq_ne : q ≠ 0 := by linarith
          calc
            (1 - q / 4) * (1 / q) = 1 / q - 1 / 4 := by field_simp [hq_ne]
            _ = 1 - (p⁻¹).toReal - 1 / 4 := by rw [hinv_q]
            _ = aExp p := by rw [aExp_def]; ring
        have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
        have ha_nn : 0 ≤ aPlusExp p := aPlusExp_nonneg p
        rw [hL, mul_one]
        calc
          (powerKernel N q) ^ (1 / q)
            ≤ (C_ker * ((N : ℝ) + 1) ^ (1 - q / 4)) ^ (1 / q) :=
              Real.rpow_le_rpow (powerKernel_nonneg N q) ((hker N).2.2 hq4).2
                (one_div_nonneg.mpr (by linarith))
          _ = C_ker ^ (1 / q) * ((N : ℝ) + 1) ^ aExp p := by
              rw [Real.mul_rpow hC_ker.le (Real.rpow_nonneg (by positivity) _),
                ← Real.rpow_mul (by positivity), hexp_eq]
          _ ≤ C_ker ^ (1 / q) * (2 * (N : ℝ)) ^ aPlusExp p := by
              rw [← ha]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hN1_le ha_nn) (by positivity)
          _ = (C_ker ^ (1 / q) * (2 : ℝ) ^ aPlusExp p) * (N : ℝ) ^ aPlusExp p := by
              rw [Real.mul_rpow zero_le_two hN_pos.le]; ring
      · have hp43 : p = (4 / 3 : ℝ≥0∞) := hq_eq_iff.mp hq4
        have ha : aPlusExp p = 0 := by
          rw [hp43]; exact aPlusExp_eq_zero (by norm_num) le_rfl
        have hL : logFactor p N = (Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) := by
          rw [hp43]; exact logFactor_four_thirds N
        rw [ha, Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, hL]
        have hlog_nn : 0 ≤ Real.log (2 + (N : ℝ)) :=
          (Real.log_pos (by linarith)).le
        calc
          (powerKernel N q) ^ (1 / q)
            ≤ (C_ker * Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) := by
              have hle := ((hker N).2.1 hq4).2
              rw [hq4] at hle ⊢
              exact Real.rpow_le_rpow (powerKernel_nonneg N 4) hle (by norm_num)
          _ = C_ker ^ (1 / 4 : ℝ) * (Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) :=
              Real.mul_rpow hC_ker.le hlog_nn
          _ = C_ker ^ (1 / q) * (Real.log (2 + (N : ℝ))) ^ (1 / 4 : ℝ) := by rw [hq4]
      · have hp43 : p < (4 / 3 : ℝ≥0∞) := hq_gt_iff.mp hq4
        have ha : aPlusExp p = 0 := aPlusExp_eq_zero (zero_lt_one.trans hp_gt) hp43.le
        have hL : logFactor p N = 1 := logFactor_of_ne hp43.ne N
        rw [ha, Real.rpow_zero, mul_one, Real.rpow_zero, mul_one, hL, mul_one]
        exact Real.rpow_le_rpow (powerKernel_nonneg N q) ((hker N).1 hq4).2
          (one_div_nonneg.mpr (by linarith))
    calc
      (1 + Cν) * δ * (powerKernel N q) ^ (1 / q)
        ≤ (1 + Cν) * δ *
            ((C_ker ^ (1 / q) * (2 : ℝ) ^ aPlusExp p) * (N : ℝ) ^ aPlusExp p * logFactor p N) :=
          mul_le_mul_of_nonneg_left hbound_ker (by positivity)
      _ = c * δ * (N : ℝ) ^ aPlusExp p * logFactor p N := by dsimp [c]; ring

/-! ### 6. Accuracy of `S^\theta` methods (Theorem 4.7, `\label{thm:accuracy}`) -/

/-- **Accuracy of `S^\theta` summation methods (Theorem 4.7)**: for `1 ≤ s, p ≤ ∞`,
`μ > max(0, \bar a(s))`, `0 < δ < 1`, and a fixed method in `S^\theta` with `θ > μ - \bar a(s)`:
1. For every `f ∈ W_s^\mu`, `‖ξ\|_{\ell_p} ≤ δ`, and `N ≥ 1`,
   `‖f - S_N^\nu(f + ξ)‖_\infty ≤ c₁ * (N^{-(\mu - \bar a(s))} L_s(N) + δ N^{a_+(p)} L_p(N))`.
2. Whenever `γ₁ δ^{-1/ρ} ≤ N ≤ γ₂ δ^{-1/ρ}` (`0 < γ₁ ≤ γ₂`, `1 ≤ N`), the error is
   `O(δ^{e_{\mathrm{tr}}})` for `s ≠ 4/3, p ≠ 4/3` and `O(δ^{e_{\mathrm{tr}}} (log(e / δ))^{1/4})`
   for `s = 4/3` or `p = 4/3`. -/
theorem accuracy_error_bound {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ) {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsThetaMethod θ Cν ν) (hθ : betaExp s μ < θ) :
    (∃ c₁ > 0, ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, f ∈ weightedWienerBall s μ →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {ξ : lp (fun _ : ℕ ↦ ℝ) p}, ‖ξ‖ ≤ δ →
        ∀ {N : ℕ}, 1 ≤ N →
          eLpNorm (fun x : ℝ ↦
            (f : ℝ → ℝ) x - summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x)
            ⊤ volume ≤
            ENNReal.ofReal
              (c₁ * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N +
                δ * (N : ℝ) ^ aPlusExp p * logFactor p N))) ∧
    (∀ {γ₁ γ₂ : ℝ}, 0 < γ₁ → γ₁ ≤ γ₂ →
      ∃ c₂ > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {N : ℕ}, 1 ≤ N →
        γ₁ * δ ^ (-(1 / rhoExp s p μ)) ≤ (N : ℝ) →
        (N : ℝ) ≤ γ₂ * δ ^ (-(1 / rhoExp s p μ)) →
        ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, f ∈ weightedWienerBall s μ →
        ∀ {ξ : lp (fun _ : ℕ ↦ ℝ) p}, ‖ξ‖ ≤ δ →
          (s ≠ (4 / 3 : ℝ≥0∞) ∧ p ≠ (4 / 3 : ℝ≥0∞) →
            eLpNorm (fun x : ℝ ↦
              (f : ℝ → ℝ) x - summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x)
              ⊤ volume ≤
              ENNReal.ofReal (c₂ * δ ^ trExp s p μ)) ∧
          (s = (4 / 3 : ℝ≥0∞) ∨ p = (4 / 3 : ℝ≥0∞) →
            eLpNorm (fun x : ℝ ↦
              (f : ℝ → ℝ) x - summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x)
              ⊤ volume ≤
              ENNReal.ofReal
                (c₂ * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ)))) := by
  have hμ_pos : 0 < μ := (le_max_left 0 (barAExp s)).trans_lt hμ
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  have hβ_pos : 0 < betaExp s μ := betaExp_pos hbarA_lt
  have hρ_pos : 0 < rhoExp s p μ := rhoExp_pos hbarA_lt
  obtain ⟨_, hCν, _⟩ := (isThetaMethod_iff θ Cν ν).mp hν
  obtain ⟨c_tail, hc_tail, htail⟩ := fourier_tail_error_bound hs hμ_pos hβ_pos
  obtain ⟨c_sm, hc_sm, hsm⟩ := smoothing_error_bound hs hμ_pos hθ
  obtain ⟨c_ns, hc_ns, hns⟩ := noise_error_bound hp hν
  let c₁ : ℝ := c_tail + c_sm * Cν + c_ns
  have hc₁ : 0 < c₁ := by positivity
  have hpart1 : ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, f ∈ weightedWienerBall s μ →
      ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ {ξ : lp (fun _ : ℕ ↦ ℝ) p}, ‖ξ‖ ≤ δ →
        ∀ {N : ℕ}, 1 ≤ N →
          eLpNorm (fun x : ℝ ↦
            (f : ℝ → ℝ) x - summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x)
            ⊤ volume ≤
            ENNReal.ofReal
              (c₁ * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N +
                δ * (N : ℝ) ^ aPlusExp p * logFactor p N)) := by
    intro f hf δ hδ0 _ ξ hξ N hN
    obtain ⟨hf_mem, hf_norm⟩ := mem_weightedWienerBall_iff.mp hf
    have hdecomp : (fun x : ℝ ↦
        (f : ℝ → ℝ) x - summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) =
        ((fun x : ℝ ↦ (f : ℝ → ℝ) x - summationMethod N (fourierMultiplier N) (hermiteCoeff f) x) +
          (fun x : ℝ ↦ summationMethod N (fourierMultiplier N) (hermiteCoeff f) x -
            summationMethod N (ν N) (hermiteCoeff f) x)) +
        (fun x : ℝ ↦ summationMethod N (ν N) (hermiteCoeff f) x -
          summationMethod N (ν N) (fun k ↦ hermiteCoeff f k + ξ k) x) := by
      ext x; exact summation_error_decomp (f : ℝ → ℝ) f ν N (fun k ↦ ξ k) x
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    have hT1 := htail hf_mem hN
    have hT2 := hsm hν hf_mem hN
    have hT3 := hns f hξ hN
    have hsum_le :
        (c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
        (c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
        (c_ns * δ * (N : ℝ) ^ aPlusExp p * logFactor p N) ≤
          c₁ * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N +
            δ * (N : ℝ) ^ aPlusExp p * logFactor p N) := by
      have h1 : weightedWienerNorm s μ f * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) ≤
          1 * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) :=
        mul_le_mul_of_nonneg_right hf_norm
          (mul_nonneg (Real.rpow_nonneg hN_pos.le _) (logFactor_pos s N).le)
      have h2 : c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N ≤
          c_tail * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) := by
        calc
          c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N
            = c_tail * (weightedWienerNorm s μ f * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N)) := by
                ring
          _ ≤ c_tail * (1 * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N)) :=
              mul_le_mul_of_nonneg_left h1 hc_tail.le
          _ = c_tail * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) := by ring
      have h3 : c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N ≤
          (c_sm * Cν) * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) := by
        calc
          c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N
            = (c_sm * Cν) *
                (weightedWienerNorm s μ f * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N)) := by
                ring
          _ ≤ (c_sm * Cν) * (1 * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (c_sm * Cν) * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) := by ring
      have h4 : c_ns * δ * (N : ℝ) ^ aPlusExp p * logFactor p N =
          c_ns * (δ * (N : ℝ) ^ aPlusExp p * logFactor p N) := by ring
      calc
        (c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
        (c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
        (c_ns * δ * (N : ℝ) ^ aPlusExp p * logFactor p N)
          ≤ c_tail * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
            (c_sm * Cν) * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
            c_ns * (δ * (N : ℝ) ^ aPlusExp p * logFactor p N) :=
              add_le_add (add_le_add h2 h3) (le_of_eq h4)
        _ ≤ c₁ * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N +
              δ * (N : ℝ) ^ aPlusExp p * logFactor p N) := by
              have hA_nn : 0 ≤ (N : ℝ) ^ (-betaExp s μ) * logFactor s N :=
                mul_nonneg (Real.rpow_nonneg hN_pos.le _) (logFactor_pos s N).le
              have hB_nn : 0 ≤ δ * (N : ℝ) ^ aPlusExp p * logFactor p N :=
                mul_nonneg (mul_nonneg hδ0.le (Real.rpow_nonneg hN_pos.le _)) (logFactor_pos p N).le
              have h1_nn : 0 ≤ c_tail * (δ * (N : ℝ) ^ aPlusExp p * logFactor p N) :=
                mul_nonneg hc_tail.le hB_nn
              have h2_nn : 0 ≤ (c_sm * Cν) * (δ * (N : ℝ) ^ aPlusExp p * logFactor p N) :=
                mul_nonneg (by positivity) hB_nn
              have h3_nn : 0 ≤ c_ns * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N) :=
                mul_nonneg hc_ns.le hA_nn
              rw [show c₁ = c_tail + c_sm * Cν + c_ns from rfl]
              linarith
    have hnn1 :
        0 ≤ c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N := by
      have := weightedWienerNorm_nonneg s μ f
      have := (logFactor_pos s N).le
      positivity
    have hnn2 : 0 ≤
        c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N := by
      have := weightedWienerNorm_nonneg s μ f
      have := (logFactor_pos s N).le
      positivity
    have hnn3 : 0 ≤ c_ns * δ * (N : ℝ) ^ aPlusExp p * logFactor p N := by
      have := (logFactor_pos p N).le
      positivity
    rw [hdecomp]
    calc
      eLpNorm _ ⊤ volume
        ≤ eLpNorm _ ⊤ volume + eLpNorm _ ⊤ volume := eLpNorm_add_le le_top
      _ ≤ (eLpNorm _ ⊤ volume + eLpNorm _ ⊤ volume) + eLpNorm _ ⊤ volume :=
          add_le_add_left (eLpNorm_add_le le_top) _
      _ ≤ (ENNReal.ofReal
            (c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
          ENNReal.ofReal
            (c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N)) +
          ENNReal.ofReal (c_ns * δ * (N : ℝ) ^ aPlusExp p * logFactor p N) :=
          add_le_add (add_le_add hT1 hT2) hT3
      _ = ENNReal.ofReal
            ((c_tail * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
            (c_sm * Cν * weightedWienerNorm s μ f * (N : ℝ) ^ (-betaExp s μ) * logFactor s N) +
            (c_ns * δ * (N : ℝ) ^ aPlusExp p * logFactor p N)) := by
          rw [← ENNReal.ofReal_add hnn1 hnn2, ← ENNReal.ofReal_add (add_nonneg hnn1 hnn2) hnn3]
      _ ≤ ENNReal.ofReal
            (c₁ * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N +
              δ * (N : ℝ) ^ aPlusExp p * logFactor p N)) :=
          ENNReal.ofReal_le_ofReal hsum_le
  refine ⟨⟨c₁, hc₁, hpart1⟩, fun {γ₁ γ₂} hγ₁ hγ₁₂ ↦ ?_⟩
  have hγ₂ : 0 < γ₂ := hγ₁.trans_le hγ₁₂
  let C' : ℝ := max 1 (max (Real.log (2 + γ₂)) (1 / rhoExp s p μ))
  have hC'_ge1 : 1 ≤ C' := le_max_left _ _
  let c₂ : ℝ := c₁ * (γ₁ ^ (-betaExp s μ) + γ₂ ^ aPlusExp p) * C' ^ (1 / 4 : ℝ)
  refine ⟨c₂, by positivity, fun {δ} hδ0 hδ1 {N} hN hN_low hN_high {f} hf {ξ} hξ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have ht_ge1 : 1 ≤ δ ^ (-(1 / rhoExp s p μ)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1.le
      (neg_nonpos.mpr (one_div_nonneg.mpr hρ_pos.le))
  have ht_pos : 0 < δ ^ (-(1 / rhoExp s p μ)) := zero_lt_one.trans_le ht_ge1
  have hN_pow1 : (N : ℝ) ^ (-betaExp s μ) ≤ γ₁ ^ (-betaExp s μ) * δ ^ trExp s p μ := by
    have h1 : (N : ℝ) ^ (-betaExp s μ) ≤
        (γ₁ * δ ^ (-(1 / rhoExp s p μ))) ^ (-betaExp s μ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hN_low (neg_nonpos.mpr hβ_pos.le)
    rw [Real.mul_rpow hγ₁.le ht_pos.le, ← Real.rpow_mul hδ0.le,
      show -(1 / rhoExp s p μ) * -betaExp s μ = trExp s p μ by rw [trExp_def]; ring] at h1
    exact h1
  have hN_pow2 : δ * (N : ℝ) ^ aPlusExp p ≤ γ₂ ^ aPlusExp p * δ ^ trExp s p μ := by
    have ha_nn : 0 ≤ aPlusExp p := aPlusExp_nonneg p
    have h1 : (N : ℝ) ^ aPlusExp p ≤ (γ₂ * δ ^ (-(1 / rhoExp s p μ))) ^ aPlusExp p :=
      Real.rpow_le_rpow hN_pos.le hN_high ha_nn
    rw [Real.mul_rpow hγ₂.le ht_pos.le, ← Real.rpow_mul hδ0.le] at h1
    calc
      δ * (N : ℝ) ^ aPlusExp p
        ≤ δ * (γ₂ ^ aPlusExp p * δ ^ (-(1 / rhoExp s p μ) * aPlusExp p)) :=
          mul_le_mul_of_nonneg_left h1 hδ0.le
      _ = γ₂ ^ aPlusExp p * (δ ^ (1 : ℝ) * δ ^ (-(1 / rhoExp s p μ) * aPlusExp p)) := by
          rw [Real.rpow_one]; ring
      _ = γ₂ ^ aPlusExp p * δ ^ trExp s p μ := by
          rw [← Real.rpow_add hδ0]
          congr 2
          have hbal := one_sub_aPlusExp_div_rhoExp (p := p) hbarA_lt
          linarith [show (1 : ℝ) + -(1 / rhoExp s p μ) * aPlusExp p =
            1 - aPlusExp p / rhoExp s p μ by ring]
  have hbase := hpart1 hf hδ0 hδ1 hξ hN
  refine ⟨?_, ?_⟩
  · rintro ⟨hs_ne, hp_ne⟩
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [logFactor_of_ne hs_ne, logFactor_of_ne hp_ne, mul_one, mul_one]
    have hC'4 : 1 ≤ C' ^ (1 / 4 : ℝ) := Real.one_le_rpow hC'_ge1 (by norm_num)
    calc
      c₁ * ((N : ℝ) ^ (-betaExp s μ) + δ * (N : ℝ) ^ aPlusExp p)
        ≤ c₁ * (γ₁ ^ (-betaExp s μ) * δ ^ trExp s p μ + γ₂ ^ aPlusExp p * δ ^ trExp s p μ) :=
          mul_le_mul_of_nonneg_left (add_le_add hN_pow1 hN_pow2) hc₁.le
      _ = (c₁ * (γ₁ ^ (-betaExp s μ) + γ₂ ^ aPlusExp p) * δ ^ trExp s p μ) * 1 := by ring
      _ ≤ (c₁ * (γ₁ ^ (-betaExp s μ) + γ₂ ^ aPlusExp p) * δ ^ trExp s p μ) * C' ^ (1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hC'4 (by positivity)
      _ = c₂ * δ ^ trExp s p μ := by dsimp [c₂]; ring
  · intro _
    refine hbase.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog_ed_ge1 : 1 ≤ Real.log (Real.exp 1 / δ) := by
      have hed : Real.exp 1 ≤ Real.exp 1 / δ := by
        rw [le_div_iff₀ hδ0]
        nlinarith [Real.exp_pos 1]
      have hlog1 : Real.log (Real.exp 1) ≤ Real.log (Real.exp 1 / δ) :=
        Real.log_le_log (Real.exp_pos 1) hed
      rwa [Real.log_exp] at hlog1
    have hlog_ed_eq : Real.log (Real.exp 1 / δ) = 1 + Real.log (1 / δ) := by
      rw [div_eq_mul_inv, Real.log_mul (Real.exp_ne_zero 1) (inv_ne_zero hδ0.ne'),
        Real.log_exp, ← one_div]
    have hlog2N_le : Real.log (2 + (N : ℝ)) ≤ C' * Real.log (Real.exp 1 / δ) := by
      have h2N : 2 + (N : ℝ) ≤ (2 + γ₂) * δ ^ (-(1 / rhoExp s p μ)) := by linarith
      have hlog1 : Real.log (2 + (N : ℝ)) ≤
          Real.log (2 + γ₂) + (1 / rhoExp s p μ) * Real.log (1 / δ) := by
        calc
          Real.log (2 + (N : ℝ))
            ≤ Real.log ((2 + γ₂) * δ ^ (-(1 / rhoExp s p μ))) :=
              Real.log_le_log (by positivity) h2N
          _ = Real.log (2 + γ₂) + Real.log (δ ^ (-(1 / rhoExp s p μ))) :=
              Real.log_mul (by positivity) ht_pos.ne'
          _ = Real.log (2 + γ₂) + (-(1 / rhoExp s p μ)) * Real.log δ := by
              rw [Real.log_rpow hδ0]
          _ = Real.log (2 + γ₂) + (1 / rhoExp s p μ) * Real.log (1 / δ) := by
              rw [one_div, one_div, Real.log_inv]; ring
      have h1_nn : 0 ≤ Real.log (1 / δ) :=
        Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
      have hC1 : Real.log (2 + γ₂) ≤ C' :=
        (le_max_left _ _).trans (le_max_right _ _)
      have hC2 : 1 / rhoExp s p μ ≤ C' :=
        (le_max_right _ _).trans (le_max_right _ _)
      calc
        Real.log (2 + (N : ℝ))
          ≤ Real.log (2 + γ₂) + (1 / rhoExp s p μ) * Real.log (1 / δ) := hlog1
        _ ≤ C' * 1 + C' * Real.log (1 / δ) := by
            nlinarith
        _ = C' * Real.log (Real.exp 1 / δ) := by rw [hlog_ed_eq]; ring
    have hlogFactor_le : ∀ r : ℝ≥0∞,
        logFactor r N ≤ C' ^ (1 / 4 : ℝ) * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ) := by
      intro r
      by_cases hr : r = (4 / 3 : ℝ≥0∞)
      · subst hr; rw [logFactor_four_thirds]
        have hrpow := Real.rpow_le_rpow
          (Real.log_nonneg (by linarith)) hlog2N_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [Real.mul_rpow (by positivity) (by positivity)] at hrpow
      · rw [logFactor_of_ne hr]
        have h1 : 1 ≤ C' ^ (1 / 4 : ℝ) := Real.one_le_rpow hC'_ge1 (by norm_num)
        have h2 : 1 ≤ (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ) :=
          Real.one_le_rpow hlog_ed_ge1 (by norm_num)
        nlinarith
    set L_bound : ℝ := C' ^ (1 / 4 : ℝ) * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ)
    have hL_nn : 0 ≤ L_bound := by positivity
    calc
      c₁ * ((N : ℝ) ^ (-betaExp s μ) * logFactor s N +
          δ * (N : ℝ) ^ aPlusExp p * logFactor p N)
        ≤ c₁ * ((γ₁ ^ (-betaExp s μ) * δ ^ trExp s p μ) * L_bound +
            (γ₂ ^ aPlusExp p * δ ^ trExp s p μ) * L_bound) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hc₁.le
          · exact mul_le_mul hN_pow1 (hlogFactor_le s) (logFactor_pos s N).le (by positivity)
          · exact mul_le_mul hN_pow2 (hlogFactor_le p) (logFactor_pos p N).le (by positivity)
      _ = c₂ * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ) := by
          dsimp [c₂, L_bound]; ring

/-- **Accuracy at the canonical truncation level `N_* = ⌈δ^{-1/ρ}⌉` (Theorem 4.7, corollary)**:
for `1 ≤ s, p ≤ ∞`, `μ > max(0, \bar a(s))`, and a fixed method in `S^\theta` with `θ > β`, the
level `N_* = optTruncation s p μ δ` uses `N_* + 1 ≤ 3 δ^{-1/ρ}` coefficients and achieves error
`O(δ^{e_{\mathrm{tr}}})` for `s ≠ 4/3, p ≠ 4/3` and `O(δ^{e_{\mathrm{tr}}} (log(e / δ))^{1/4})`
when `s = 4/3` or `p = 4/3`. -/
theorem optTruncation_accuracy_bound {s p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) {μ : ℝ}
    (hμ : max 0 (barAExp s) < μ) {θ Cν : ℝ} {ν : ℕ → ℕ → ℝ}
    (hν : IsThetaMethod θ Cν ν) (hθ : betaExp s μ < θ) :
    ∃ c > 0, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      (optTruncation s p μ δ : ℝ) + 1 ≤ 3 * δ ^ (-(1 / rhoExp s p μ)) ∧
      ∀ {f : Lp ℝ 2 (volume : Measure ℝ)}, f ∈ weightedWienerBall s μ →
      ∀ {ξ : lp (fun _ : ℕ ↦ ℝ) p}, ‖ξ‖ ≤ δ →
        (s ≠ (4 / 3 : ℝ≥0∞) ∧ p ≠ (4 / 3 : ℝ≥0∞) →
          eLpNorm (fun x : ℝ ↦
            (f : ℝ → ℝ) x -
              summationMethod (optTruncation s p μ δ) (ν (optTruncation s p μ δ))
                (fun k ↦ hermiteCoeff f k + ξ k) x) ⊤ volume ≤
            ENNReal.ofReal (c * δ ^ trExp s p μ)) ∧
        (s = (4 / 3 : ℝ≥0∞) ∨ p = (4 / 3 : ℝ≥0∞) →
          eLpNorm (fun x : ℝ ↦
            (f : ℝ → ℝ) x -
              summationMethod (optTruncation s p μ δ) (ν (optTruncation s p μ δ))
                (fun k ↦ hermiteCoeff f k + ξ k) x) ⊤ volume ≤
            ENNReal.ofReal
              (c * δ ^ trExp s p μ * (Real.log (Real.exp 1 / δ)) ^ (1 / 4 : ℝ))) := by
  have hbarA_lt : barAExp s < μ := (le_max_right 0 (barAExp s)).trans_lt hμ
  obtain ⟨c, hc, hacc⟩ := (accuracy_error_bound hs hp hμ hν hθ).2
    (γ₁ := 1) (γ₂ := 2) zero_lt_one one_le_two
  refine ⟨c, hc, fun {δ} hδ0 hδ1 ↦ ⟨optTruncation_add_one_le hbarA_lt hδ0 hδ1.le, ?_⟩⟩
  have hN1 : 1 ≤ optTruncation s p μ δ := one_le_optTruncation hbarA_lt hδ0 hδ1.le
  have hlow : 1 * δ ^ (-(1 / rhoExp s p μ)) ≤ (optTruncation s p μ δ : ℝ) := by
    rw [one_mul]; exact inv_rpow_le_optTruncation s p μ δ
  have hhigh : (optTruncation s p μ δ : ℝ) ≤ 2 * δ ^ (-(1 / rhoExp s p μ)) :=
    optTruncation_le_two_mul hbarA_lt hδ0 hδ1.le
  exact fun {f} hf {ξ} hξ ↦ hacc hδ0 hδ1 hN1 hlow hhigh hf hξ

/-! ### 7. Standard maximum-norm estimation scheme comparison (Remark 4.8) -/

/-- Smoothness exponent `\tilde β = μ - (11/12 - 1/s)` produced by the standard maximum-norm
estimation scheme. -/
def stdBetaExp (s : ℝ≥0∞) (μ : ℝ) : ℝ := μ - (11 / 12 - (s⁻¹).toReal)

theorem stdBetaExp_def (s : ℝ≥0∞) (μ : ℝ) :
    stdBetaExp s μ = μ - (11 / 12 - (s⁻¹).toReal) := rfl

/-- Noise exponent `\tilde a(p) = max(11/12 - 1/p, 0)` produced by the standard maximum-norm
estimation scheme. -/
def stdAPlusExp (p : ℝ≥0∞) : ℝ := max (11 / 12 - (p⁻¹).toReal) 0

theorem stdAPlusExp_def (p : ℝ≥0∞) : stdAPlusExp p = max (11 / 12 - (p⁻¹).toReal) 0 := rfl

/-- Error exponent `\tilde e = \tilde β / (\tilde β + \tilde a(p))` produced by the standard
maximum-norm estimation scheme. -/
def stdTrExp (s p : ℝ≥0∞) (μ : ℝ) : ℝ := stdBetaExp s μ / (stdBetaExp s μ + stdAPlusExp p)

theorem stdTrExp_def (s p : ℝ≥0∞) (μ : ℝ) :
    stdTrExp s p μ = stdBetaExp s μ / (stdBetaExp s μ + stdAPlusExp p) := rfl

/-- **Comparison with the standard maximum-norm estimation scheme (Remark 4.8)**: for
`1 ≤ s, p ≤ ∞`, `\tilde β ≤ β` (strict for `s > 1`), `a_+(p) ≤ \tilde a(p)` (strict for
`p > 12/11`), and `\tilde e ≤ e_{\mathrm{tr}}` (strict for `p > 12/11` when
`μ > max(0, 11/12 - 1/s)`). -/
theorem std_scheme_exponent_comparison {s p : ℝ≥0∞} (hs : 1 ≤ s) (_hp : 1 ≤ p) (μ : ℝ) :
    ((11 / 12 - (s⁻¹).toReal) - barAExp s =
      if (4 / 3 : ℝ≥0∞) ≤ s then 1 / 6 else (2 / 3) * (1 - (s⁻¹).toReal)) ∧
    stdBetaExp s μ ≤ betaExp s μ ∧
    aPlusExp p ≤ stdAPlusExp p ∧
    (max 0 (11 / 12 - (s⁻¹).toReal) < μ →
      max 0 (barAExp s) < μ ∧
      stdTrExp s p μ ≤ trExp s p μ ∧
      ((12 / 11 : ℝ≥0∞) < p → stdTrExp s p μ < trExp s p μ)) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hdiff_s : (11 / 12 - (s⁻¹).toReal) - barAExp s =
      if (4 / 3 : ℝ≥0∞) ≤ s then 1 / 6 else (2 / 3) * (1 - (s⁻¹).toReal) := by
    split_ifs with hs43
    · rw [barAExp_eq_aExp hs43, aExp_def]; ring
    · rw [barAExp_eq_bExp hs0 (le_of_not_ge hs43), bExp_def]; ring
  have hs_le1 : (s⁻¹).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hs)
  have hdiff_s_nn : 0 ≤ (11 / 12 - (s⁻¹).toReal) - barAExp s := by
    rw [hdiff_s]; split_ifs <;> linarith
  have hβ_le : stdBetaExp s μ ≤ betaExp s μ := by
    rw [stdBetaExp_def, betaExp_def]; linarith
  have ha_le : aPlusExp p ≤ stdAPlusExp p := by
    rw [aPlusExp_def, stdAPlusExp_def, aExp_def]
    exact max_le_max_right 0 (by linarith)
  refine ⟨hdiff_s, hβ_le, ha_le, fun hμ ↦ ?_⟩
  have hμ_pos : 0 < μ := (le_max_left _ _).trans_lt hμ
  have hs_lt_μ : 11 / 12 - (s⁻¹).toReal < μ := (le_max_right _ _).trans_lt hμ
  have hμ' : max 0 (barAExp s) < μ := max_lt hμ_pos (by linarith)
  have hβ_tilde_pos : 0 < stdBetaExp s μ := by rw [stdBetaExp_def]; linarith
  have hβ_pos : 0 < betaExp s μ := betaExp_pos ((le_max_right 0 (barAExp s)).trans_lt hμ')
  have ha_tilde_nn : 0 ≤ stdAPlusExp p := le_max_right _ _
  have ha_nn : 0 ≤ aPlusExp p := aPlusExp_nonneg p
  have hden_tilde : 0 < stdBetaExp s μ + stdAPlusExp p := by linarith
  have hden : 0 < rhoExp s p μ := rhoExp_pos ((le_max_right 0 (barAExp s)).trans_lt hμ')
  have hρ_eq : rhoExp s p μ = betaExp s μ + aPlusExp p := rhoExp_def s p μ
  have he_le : stdTrExp s p μ ≤ trExp s p μ := by
    rw [stdTrExp_def, trExp_def]
    exact (div_le_div_iff₀ hden_tilde hden).mpr (by nlinarith)
  refine ⟨hμ', he_le, fun hp12 ↦ ?_⟩
  have h12_inv : (((12 / 11 : ℝ≥0∞)⁻¹)).toReal = 11 / 12 := by
    have h : (12 / 11 : ℝ≥0∞)⁻¹ = 11 / 12 :=
      ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))
    rw [h, ENNReal.toReal_div]; norm_num
  have hp_inv_lt : (p⁻¹).toReal < 11 / 12 := by
    simpa only [h12_inv] using
      ENNReal.toReal_strict_mono (ENNReal.inv_ne_top.mpr (by norm_num))
        (ENNReal.inv_lt_inv.mpr hp12)
  have ha_strict : aPlusExp p < stdAPlusExp p := by
    rw [aPlusExp_def, stdAPlusExp_def, aExp_def]
    refine lt_max_of_lt_left (max_lt ?_ (sub_pos.mpr hp_inv_lt))
    linarith
  rw [stdTrExp_def, trExp_def]
  exact (div_lt_div_iff₀ hden_tilde hden).mpr (by nlinarith)

end Papers.arxiv_2610_15610

end
