module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim and Dae San Kim,
"Probabilistic heterogeneous Stirling numbers and Bell polynomials", arXiv:2601.09964 (v1),
https://arxiv.org/abs/2601.09964. Original paper copyright (c) 2026 Taekyun Kim and Dae San Kim,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.HeterogeneousStirling
public import PaperLib.Combinatorics.Enumerative.LahBell
public import Mathlib.Probability.Moments.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Probabilistic Heterogeneous Stirling Numbers and Bell Polynomials: Core Definitions & Identities

Expectations, moment-generating series, formal exponential generating functions, probabilistic
heterogeneous Stirling numbers $H_\lambda^Y(n, k)$, probabilistic heterogeneous Bell polynomials
$H_{n, \lambda}^Y(x)$ and numbers $H_{n, \lambda}^Y$, and Stirling/Lah conversion theorems from
Sections 1--2 of *Probabilistic heterogeneous Stirling numbers and Bell polynomials* by Taekyun Kim
and Dae San Kim (`arXiv:2601.09964v1`, `TK_Kim_143.tex`).

## Main declarations

- **Moments & MGF**: `iidPartialSum`, `degAscMoment`, `integrable_degenerateAscFactorial`,
  `forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow`,
  `degAscMoment_eq_sum_stirlingFirst_moment`,
  `integrable_exp_mul_of_tendsto_abs_moment_div_factorial`, `hasSum_moment_div_factorial_eq_mgf`,
  `mgf_eq_tsum_moment_div_factorial`.
- **Formal EGFs**: `probDegAscEGF`, `probDegAscReducedEGF`, `probMomentReducedEGF`,
  `probAscReducedEGF`, `probDegAscReducedEGF_eq_sub_one`.
- **Probabilistic Stirling & Lah numbers**: `probHetStirlingSecond`, `probStirlingSecond`,
  `probLahNumber`, `inv_factorial_smul_probDegAscEGF_sub_one_pow`,
  `probHetStirlingSecond_eq_partialBellPoly`, `probHetStirlingSecond_zero_lam`,
  `probHetStirlingSecond_one_lam`, `probHetStirlingSecond_const_one`.
- **Probabilistic Bell polynomials**: `probHetBell`, `probHetBellNumber`, `probHetBellPoly`,
  `probBell`, `probLahBell`, `exp_subst_C_mul_probDegAscEGF_sub_one`,
  `probHetBell_eq_sum_probHetStirlingSecond`, `eval_probHetBellPoly`, `probHetBell_const_one`.
- **Alternating sums, limits & transitions**: `degAscMoment_iidPartialSum_eq_coeff_pow`,
  `probHetStirlingSecond_eq_alternating_sum`, `alternating_sum_iidPartialSum_eq_zero_of_lt`,
  `probStirlingSecond_eq_alternating_sum`, `probLahNumber_eq_alternating_sum`,
  `tendsto_probHetStirlingSecond_one`, `tendsto_probHetStirlingSecond_zero`,
  `probHetStirlingSecond_eq_sum_probStirlingSecond_stirlingFirst`,
  `probLahNumber_eq_sum_probStirlingSecond_stirlingFirst`,
  `probLahNumber_eq_sum_probHetStirlingSecond_degUnsignedStirlingFirst`.

## Source correspondence

Source file: `TK_Kim_143.tex`:
- Section 1, Eq. `\label{1}` & $S_k$ (lines 92--100): `iidPartialSum`,
  `forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow`,
  `integrable_exp_mul_of_tendsto_abs_moment_div_factorial`, `hasSum_moment_div_factorial_eq_mgf`,
  `mgf_eq_tsum_moment_div_factorial`.
- Section 1, Eqs. `\label{5}`, `\label{12}` (lines 123--155):
  `probStirlingSecond`, `probLahNumber`, `probStirlingSecond_eq_alternating_sum`,
  `probLahNumber_eq_alternating_sum`, `probBell`, `probLahBell`.
- Section 2, Eqs. `\label{20}`--`\label{23}` & Theorem 2.1 (lines 214--245):
  `probHetStirlingSecond`, `inv_factorial_smul_probDegAscEGF_sub_one_pow`,
  `degAscMoment_iidPartialSum_eq_coeff_pow`, `probHetStirlingSecond_eq_alternating_sum`,
  `alternating_sum_iidPartialSum_eq_zero_of_lt`, `tendsto_probHetStirlingSecond_one`,
  `tendsto_probHetStirlingSecond_zero`.
- Section 2, Eqs. `\label{24}`--`\label{26}` & Theorems 2.2--2.4 (lines 246--302):
  `probHetStirlingSecond_eq_sum_probStirlingSecond_stirlingFirst`,
  `probLahNumber_eq_sum_probStirlingSecond_stirlingFirst`,
  `probLahNumber_eq_sum_probHetStirlingSecond_degUnsignedStirlingFirst`.
- Section 2, Eqs. `\label{27}`, `\label{28}` & Theorem 2.5 (lines 303--319): `probHetBell`,
  `probHetBellNumber`, `probHetBellPoly`, `exp_subst_C_mul_probDegAscEGF_sub_one`,
  `probHetBell_eq_sum_probHetStirlingSecond`, `eval_probHetBellPoly`.
- Section 2, Eq. `\label{47}` & Theorem 2.15 (lines 520--531):
  `probHetStirlingSecond_eq_partialBellPoly`.

## Formalization Notes

None in the definitions and theorems formalized in this module.
-/

@[expose] public section

open Combinatorics Finset MeasureTheory Polynomial ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2601_09964

/-! ### Partial sums of random-variable sequences -/

section PartialSums

/-- Partial sum $S_k(\omega) = \sum_{j=0}^{k-1} Y_j(\omega)$ of a `0`-indexed sequence `Yseq` of
real-valued random variables, matching $S_0 = 0$ and $S_k = Y_1 + \dots + Y_k$ under `0`-indexing.
-/
noncomputable def iidPartialSum {Ω : Type*} (Yseq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, Yseq j ω
/-- Unfolding formula for `ProbabilityTheory.iidPartialSum`. -/
theorem iidPartialSum_def {Ω : Type*} (Yseq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iidPartialSum Yseq k ω = ∑ j ∈ Finset.range k, Yseq j ω := rfl
/-- Function-level representation of `iidPartialSum Yseq k` as a `Finset.sum` in `Ω → ℝ`. -/
theorem iidPartialSum_eq_sum_fn {Ω : Type*} (Yseq : ℕ → Ω → ℝ) (k : ℕ) :
    iidPartialSum Yseq k = ∑ j ∈ Finset.range k, Yseq j := by ext ω; simp [iidPartialSum_def]
@[simp, grind =] theorem iidPartialSum_zero {Ω : Type*} (Yseq : ℕ → Ω → ℝ) (ω : Ω) :
    iidPartialSum Yseq 0 ω = 0 := by simp [iidPartialSum_def]
/-- Step recurrence $S_{k + 1}(\omega) = S_k(\omega) + Y_k(\omega)$ for `iidPartialSum`. -/
theorem iidPartialSum_succ {Ω : Type*} (Yseq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    iidPartialSum Yseq (k + 1) ω = iidPartialSum Yseq k ω + Yseq k ω := by
  simp [iidPartialSum_def, Finset.sum_range_succ]
@[simp, grind =] theorem iidPartialSum_one {Ω : Type*} (Yseq : ℕ → Ω → ℝ) (ω : Ω) :
    iidPartialSum Yseq 1 ω = Yseq 0 ω := by simp [iidPartialSum_def]

/-- Independence of `iidPartialSum Yseq k` and `Yseq m` whenever `k ≤ m` for an independent
sequence `Yseq` of `AEMeasurable` random variables. -/
theorem indepFun_iidPartialSum_of_le {Ω : Type*} [MeasurableSpace Ω] {Yseq : ℕ → Ω → ℝ}
    {μ : Measure Ω} (hiid : iIndepFun Yseq μ) (hmeas : ∀ j, AEMeasurable (Yseq j) μ)
    {k m : ℕ} (hkm : k ≤ m) : IndepFun (iidPartialSum Yseq k) (Yseq m) μ := by
  rw [iidPartialSum_eq_sum_fn]; exact hiid.indepFun_finsetSum_of_notMem₀ hmeas (by simp [hkm])

end PartialSums

/-! ### Degenerate rising-factorial moments and MGF moment series -/

section DegAscMoment

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

private lemma measurable_degenerateAscFactorial (lam : ℝ) (n : ℕ) :
    Measurable fun x : ℝ ↦ degenerateAscFactorial lam x n := by
  simp_rw [degenerateAscFactorial_def]; fun_prop

/-- The $n$-th degenerate rising-factorial moment $\mathbb{E}[\langle Y \rangle_{n, \lambda}] =
\int_\Omega \langle Y(\omega) \rangle_{n, \lambda}\, \mathrm{d}\mu(\omega)$ of `Y` under `μ`. -/
noncomputable def degAscMoment (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, degenerateAscFactorial lam (Y ω) n ∂μ
/-- Unfolding formula for `ProbabilityTheory.degAscMoment`. -/
theorem degAscMoment_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    degAscMoment Y μ lam n = ∫ ω, degenerateAscFactorial lam (Y ω) n ∂μ := rfl
@[simp, grind =] theorem degAscMoment_zero_measure (Y : Ω → ℝ) (lam : ℝ) (n : ℕ) :
    degAscMoment Y (0 : Measure Ω) lam n = 0 := by simp [degAscMoment_def]
@[simp, grind =] theorem degAscMoment_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    degAscMoment Y μ lam 0 = μ.real Set.univ := by simp [degAscMoment_def]
/-- On a probability space, the zeroth degenerate rising-factorial moment equals `1`. -/
@[grind =] theorem degAscMoment_zero_prob (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) : degAscMoment Y μ lam 0 = 1 := by simp
@[simp, grind =] theorem degAscMoment_one (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    degAscMoment Y μ lam 1 = ∫ ω, Y ω ∂μ := by simp [degAscMoment_def]
@[simp, grind =] theorem degAscMoment_zero_lam (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    degAscMoment Y μ 0 n = moment Y n μ := by simp [degAscMoment_def, moment_def]
/-- At $\lambda = 1$, `degAscMoment Y μ 1 n` equals $\int_\Omega Y(\omega)^{\overline{n}}\,
\mathrm{d}\mu(\omega)$. -/
theorem degAscMoment_one_lam (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    degAscMoment Y μ 1 n = ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂μ := by simp [degAscMoment_def]
/-- Identically distributed real random variables have equal degenerate rising-factorial moments. -/
theorem degAscMoment_identDistrib {Y : Ω → ℝ} {Y' : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (h : IdentDistrib Y Y' μ ν) (lam : ℝ) (n : ℕ) :
    degAscMoment Y μ lam n = degAscMoment Y' ν lam n :=
  (h.comp (measurable_degenerateAscFactorial lam n)).integral_eq
@[simp] theorem degAscMoment_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c lam : ℝ) (n : ℕ) :
    degAscMoment (fun _ ↦ c) μ lam n = degenerateAscFactorial lam c n := by simp [degAscMoment_def]

/-- Integrability of all raw powers `ω ↦ Y ω ^ r` (`r : ℕ`) is equivalent to `AEMeasurable Y μ`
together with integrability of all absolute moments `ω ↦ |Y ω| ^ r`. -/
theorem forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow {Y : Ω → ℝ} {μ : Measure Ω} :
    (∀ r : ℕ, Integrable (fun ω ↦ Y ω ^ r) μ) ↔
      AEMeasurable Y μ ∧ ∀ r : ℕ, Integrable (fun ω ↦ |Y ω| ^ r) μ := by
  refine ⟨fun h ↦ ⟨?_, fun r ↦ ?_⟩, fun ⟨hmeas, habs⟩ r ↦ ?_⟩
  · exact (show Integrable Y μ by simpa only [pow_one] using h 1).aemeasurable
  · simpa only [Real.norm_eq_abs, abs_pow] using (h r).norm
  · rw [← integrable_norm_iff (hmeas.pow_const r).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs, abs_pow] using habs r

/-- If `Y ^ r` is integrable under `μ` for every `0 ≤ r ≤ n`, then
`ω ↦ degenerateAscFactorial lam (Y ω) n` is integrable under `μ`. -/
theorem integrable_degenerateAscFactorial {Y : Ω → ℝ} {μ : Measure Ω} (lam : ℝ) {n : ℕ}
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Integrable (fun ω ↦ degenerateAscFactorial lam (Y ω) n) μ := by
  simp_rw [degenerateAscFactorial_eq_sum_stirlingFirst lam _ n]
  exact integrable_finsetSum (Finset.range (n + 1)) fun l hl ↦
    (hY l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_mul _

/-- On a finite measure space, integrability of `Y ^ r` for `1 ≤ r ≤ n` suffices for integrability
of `ω ↦ degenerateAscFactorial lam (Y ω) n`. -/
theorem integrable_degenerateAscFactorial_of_isFiniteMeasure {Y : Ω → ℝ} {μ : Measure Ω}
    [IsFiniteMeasure μ] (lam : ℝ) {n : ℕ}
    (hY : ∀ r, 1 ≤ r → r ≤ n → Integrable (fun ω ↦ Y ω ^ r) μ) :
    Integrable (fun ω ↦ degenerateAscFactorial lam (Y ω) n) μ :=
  integrable_degenerateAscFactorial lam fun r hr ↦ by
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa only [pow_zero] using integrable_const (1 : ℝ)
    · exact hY r (Nat.one_le_iff_ne_zero.mpr hr0) hr

/-- Unsigned Stirling expansion of `degAscMoment` in terms of raw moments `moment Y l μ` whenever
`Y ^ r` is integrable for all `r ≤ n`. -/
theorem degAscMoment_eq_sum_stirlingFirst_moment {Y : Ω → ℝ} {μ : Measure Ω} (lam : ℝ) {n : ℕ}
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    degAscMoment Y μ lam n =
      ∑ l ∈ Finset.range (n + 1), (Nat.stirlingFirst n l : ℝ) * lam ^ (n - l) * moment Y l μ := by
  rw [degAscMoment_def]; simp_rw [degenerateAscFactorial_eq_sum_stirlingFirst lam _ n]
  rw [integral_finsetSum (Finset.range (n + 1)) fun l hl ↦
    (hY l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))).const_mul _]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, moment_def]; rfl

private lemma integrable_and_summable_mgf_terms {Y : Ω → ℝ} {μ : Measure Ω}
    (hmeas : AEMeasurable Y μ) (hY : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) μ) {r t : ℝ}
    (hlim : ∀ s : ℝ, |s| < r → Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0))
    (ht : |t| < r) :
    (∀ n : ℕ, Integrable (fun ω ↦ (t * Y ω) ^ n / (n.factorial : ℝ)) μ) ∧
      Summable fun n : ℕ ↦ ∫ ω, ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ ∂μ := by
  have hpow := forall_integrable_pow_iff_aemeasurable_and_integrable_abs_pow.mpr ⟨hmeas, hY⟩
  have hF_int : ∀ n : ℕ, Integrable (fun ω ↦ (t * Y ω) ^ n / (n.factorial : ℝ)) μ := fun n ↦ by
    have hpt : (fun ω ↦ (t * Y ω) ^ n / (n.factorial : ℝ)) =
        fun ω ↦ (t ^ n / (n.factorial : ℝ)) * Y ω ^ n := by ext ω; rw [mul_pow]; ring
    rw [hpt]; exact (hpow n).const_mul _
  refine ⟨hF_int, ?_⟩
  let s : ℝ := (|t| + r) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith [abs_nonneg t]
  have hts : |t| < s := by dsimp [s]; linarith
  have hsr : |s| < r := by rw [abs_of_pos hs_pos]; dsimp [s]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hlim s hsr).eventually (Iio_mem_nhds zero_lt_one))
  let q : ℝ := |t| / s
  have hq_nonneg : 0 ≤ q := div_nonneg (abs_nonneg t) hs_pos.le
  have hq_sum : Summable fun k : ℕ ↦ q ^ (k + N) := (summable_nat_add_iff N).mpr
    (summable_geometric_of_lt_one hq_nonneg ((div_lt_one hs_pos).mpr hts))
  have hint_eq (n : ℕ) : ∫ ω, ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ ∂μ =
      |t| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ) := by
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hpt : (fun ω ↦ ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖) =
        fun ω ↦ (|t| ^ n / (n.factorial : ℝ)) * |Y ω| ^ n := by
      ext ω; rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_of_pos hfac, mul_pow]; ring
    rw [hpt, integral_const_mul]; ring
  refine (summable_nat_add_iff N).mp (Summable.of_nonneg_of_le
    (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hq_sum)
  rw [hint_eq (k + N)]
  have hqt : |t| = q * |s| := by rw [abs_of_pos hs_pos]; exact (div_mul_cancel₀ |t| hs_pos.ne').symm
  have hle1 := (hN (k + N) (Nat.le_add_left N k)).le
  calc |t| ^ (k + N) * (∫ ω, |Y ω| ^ (k + N) ∂μ) / ((k + N).factorial : ℝ)
      = q ^ (k + N) * (|s| ^ (k + N) * (∫ ω, |Y ω| ^ (k + N) ∂μ) / ((k + N).factorial : ℝ)) := by
        rw [hqt, mul_pow]; ring
    _ ≤ q ^ (k + N) * 1 := mul_le_mul_of_nonneg_left hle1 (pow_nonneg hq_nonneg _)
    _ = q ^ (k + N) := mul_one _

/-- If `Y` is `AEMeasurable`, has finite absolute moments of all orders, and satisfies
$\lim_{n \to \infty} |s|^n \mathbb{E}[|Y|^n] / n! = 0$ for every $|s| < r$, then $\exp(t Y)$ is
integrable for every $|t| < r$. -/
theorem integrable_exp_mul_of_tendsto_abs_moment_div_factorial {Y : Ω → ℝ} {μ : Measure Ω}
    (hmeas : AEMeasurable Y μ) (hY : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) μ) {r t : ℝ}
    (hlim : ∀ s : ℝ, |s| < r → Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0))
    (ht : |t| < r) : Integrable (fun ω ↦ Real.exp (t * Y ω)) μ := by
  obtain ⟨hF_int, hF_sum⟩ := integrable_and_summable_mgf_terms hmeas hY hlim ht
  let F : ℕ → Ω → ℝ := fun n ω ↦ (t * Y ω) ^ n / (n.factorial : ℝ)
  refine ⟨(hmeas.const_mul t).exp.aestronglyMeasurable, ?_⟩
  have hpoint (ω : Ω) : ‖Real.exp (t * Y ω)‖ₑ ≤ ∑' n : ℕ, ENNReal.ofReal ‖F n ω‖ := by
    have hexp_abs : HasSum (fun n : ℕ ↦ ‖F n ω‖) (Real.exp |t * Y ω|) := by
      have h0 : HasSum (fun n : ℕ ↦ |t * Y ω| ^ n / (n.factorial : ℝ)) (Real.exp |t * Y ω|) := by
        rw [_root_.Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp |t * Y ω|
      refine h0.congr_fun fun n ↦ ?_
      have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      change ‖(t * Y ω) ^ n / (n.factorial : ℝ)‖ = |t * Y ω| ^ n / (n.factorial : ℝ)
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hfac]
    rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le,
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hexp_abs.summable, hexp_abs.tsum_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_abs_self _))
  calc ∫⁻ ω, ‖Real.exp (t * Y ω)‖ₑ ∂μ
      ≤ ∫⁻ ω, (∑' n : ℕ, ENNReal.ofReal ‖F n ω‖) ∂μ := lintegral_mono hpoint
    _ = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal ‖F n ω‖ ∂μ :=
        lintegral_tsum fun n ↦ (hF_int n).norm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ = ∑' n : ℕ, ENNReal.ofReal (∫ ω, ‖F n ω‖ ∂μ) := by
        congr 1 with n
        exact (ofReal_integral_eq_lintegral_ofReal (hF_int n).norm
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
    _ = ENNReal.ofReal (∑' n : ℕ, ∫ ω, ‖F n ω‖ ∂μ) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_sum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- Under finite absolute moments of all orders and
$\lim_{n \to \infty} |s|^n \mathbb{E}[|Y|^n] / n! = 0$ for all $|s| < r$, the moment-generating
series $\sum_{n=0}^{\infty} \frac{t^n}{n!} \mathbb{E}[Y^n]$ converges to `mgf Y μ t` for $|t| < r$.
-/
theorem hasSum_moment_div_factorial_eq_mgf {Y : Ω → ℝ} {μ : Measure Ω}
    (hmeas : AEMeasurable Y μ) (hY : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) μ) {r t : ℝ}
    (hlim : ∀ s : ℝ, |s| < r → Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0))
    (ht : |t| < r) : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ) * moment Y n μ) (mgf Y μ t) := by
  obtain ⟨hF_int, hF_sum⟩ := integrable_and_summable_mgf_terms hmeas hY hlim ht
  have hdom := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq :
      (fun ω ↦ ∑' n : ℕ, (t * Y ω) ^ n / (n.factorial : ℝ)) = fun ω ↦ Real.exp (t * Y ω) := by
    ext ω; rw [_root_.Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (t * Y ω)).tsum_eq
  rw [htsum_eq, ← mgf] at hdom
  refine hdom.congr_fun fun n ↦ ?_
  have hpt : (fun ω ↦ (t * Y ω) ^ n / (n.factorial : ℝ)) =
      fun ω ↦ (t ^ n / (n.factorial : ℝ)) * Y ω ^ n := by ext ω; rw [mul_pow]; ring
  rw [hpt, integral_const_mul, moment_def]; rfl

/-- Power-series identity $\mathbb{E}[e^{t Y}] = \sum_{n=0}^{\infty} \frac{t^n}{n!} \mathbb{E}[Y^n]$
for `mgf Y μ t` whenever $|t| < r$ under the exponential moment tail condition. -/
theorem mgf_eq_tsum_moment_div_factorial {Y : Ω → ℝ} {μ : Measure Ω}
    (hmeas : AEMeasurable Y μ) (hY : ∀ n : ℕ, Integrable (fun ω ↦ |Y ω| ^ n) μ) {r t : ℝ}
    (hlim : ∀ s : ℝ, |s| < r → Filter.Tendsto
      (fun n : ℕ ↦ |s| ^ n * (∫ ω, |Y ω| ^ n ∂μ) / (n.factorial : ℝ)) Filter.atTop (𝓝 0))
    (ht : |t| < r) : mgf Y μ t = ∑' n : ℕ, t ^ n / (n.factorial : ℝ) * moment Y n μ :=
  (hasSum_moment_div_factorial_eq_mgf hmeas hY hlim ht).tsum_eq.symm

end DegAscMoment

/-! ### Formal exponential generating series of degenerate, raw, and rising moments -/

section FormalEGF

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Formal exponential generating series $\sum_{n=0}^{\infty} \frac{1}{n!} \mathbb{E}[\langle Y
\rangle_{n, \lambda}] X^n \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def probDegAscEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degAscMoment Y μ lam n
/-- Unfolding formula for `ProbabilityTheory.probDegAscEGF`. -/
theorem probDegAscEGF_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : probDegAscEGF Y μ lam =
    PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ * degAscMoment Y μ lam n := rfl
@[simp, grind =] theorem coeff_probDegAscEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    PowerSeries.coeff n (probDegAscEGF Y μ lam) = (n.factorial : ℝ)⁻¹ * degAscMoment Y μ lam n :=
  PowerSeries.coeff_mk n _
@[simp] theorem constantCoeff_probDegAscEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    PowerSeries.constantCoeff (probDegAscEGF Y μ lam) = μ.real Set.univ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_probDegAscEGF]; simp
/-- On a probability space, `probDegAscEGF` of constant `c` agrees with `e_λ^{-c}(-X)`. -/
theorem probDegAscEGF_const (μ : Measure Ω) [IsProbabilityMeasure μ] (c lam : ℝ) :
    probDegAscEGF (fun _ ↦ c) μ lam = PowerSeries.rescale (-1) (PowerSeries.degExp lam (-c)) := by
  ext n; rw [coeff_probDegAscEGF, degAscMoment_const, PowerSeries.coeff_rescale_neg_one_degExp_neg]
  simp

/-- Reduced formal EGF $\sum_{n=1}^{\infty} \frac{1}{n!} \mathbb{E}[\langle Y \rangle_{n, \lambda}]
X^n \in \mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def probDegAscReducedEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * degAscMoment Y μ lam n
/-- Unfolding formula for `ProbabilityTheory.probDegAscReducedEGF`. -/
theorem probDegAscReducedEGF_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    probDegAscReducedEGF Y μ lam =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * degAscMoment Y μ lam n :=
  rfl
@[simp, grind =] theorem coeff_probDegAscReducedEGF_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    PowerSeries.coeff 0 (probDegAscReducedEGF Y μ lam) = 0 := by simp [probDegAscReducedEGF_def]
@[simp, grind =] theorem coeff_probDegAscReducedEGF_succ (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) : PowerSeries.coeff (n + 1) (probDegAscReducedEGF Y μ lam) =
      ((n + 1).factorial : ℝ)⁻¹ * degAscMoment Y μ lam (n + 1) := by simp [probDegAscReducedEGF_def]
@[simp] theorem constantCoeff_probDegAscReducedEGF (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    PowerSeries.constantCoeff (probDegAscReducedEGF Y μ lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_probDegAscReducedEGF_zero]
/-- On a probability space, `probDegAscReducedEGF Y μ lam = probDegAscEGF Y μ lam - 1`. -/
theorem probDegAscReducedEGF_eq_sub_one (Y : Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (lam : ℝ) : probDegAscReducedEGF Y μ lam = probDegAscEGF Y μ lam - 1 := by ext (_ | n) <;> simp

/-- Reduced formal EGF $\sum_{n=1}^{\infty} \frac{1}{n!} \mathbb{E}[Y^n] X^n$ of raw moments. -/
noncomputable def probMomentReducedEGF (Y : Ω → ℝ) (μ : Measure Ω) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * moment Y n μ
/-- Unfolding formula for `ProbabilityTheory.probMomentReducedEGF`. -/
theorem probMomentReducedEGF_def (Y : Ω → ℝ) (μ : Measure Ω) : probMomentReducedEGF Y μ =
    PowerSeries.mk fun n ↦ if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * moment Y n μ := rfl
@[simp, grind =] theorem coeff_probMomentReducedEGF_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    PowerSeries.coeff 0 (probMomentReducedEGF Y μ) = 0 := by simp [probMomentReducedEGF_def]
@[simp, grind =] theorem coeff_probMomentReducedEGF_succ (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    PowerSeries.coeff (n + 1) (probMomentReducedEGF Y μ) =
      ((n + 1).factorial : ℝ)⁻¹ * moment Y (n + 1) μ := by simp [probMomentReducedEGF_def]
@[simp] theorem constantCoeff_probMomentReducedEGF (Y : Ω → ℝ) (μ : Measure Ω) :
    PowerSeries.constantCoeff (probMomentReducedEGF Y μ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_probMomentReducedEGF_zero]
@[simp] theorem probDegAscReducedEGF_zero_lam (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegAscReducedEGF Y μ 0 = probMomentReducedEGF Y μ := by ext (_ | n) <;> simp

/-- Reduced formal EGF $\sum_{n=1}^{\infty} \frac{1}{n!} \mathbb{E}[Y^{\overline{n}}] X^n$ of
rising-factorial moments. -/
noncomputable def probAscReducedEGF (Y : Ω → ℝ) (μ : Measure Ω) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂μ
/-- Unfolding formula for `ProbabilityTheory.probAscReducedEGF`. -/
theorem probAscReducedEGF_def (Y : Ω → ℝ) (μ : Measure Ω) : probAscReducedEGF Y μ =
    PowerSeries.mk fun n ↦
      if n = 0 then 0 else (n.factorial : ℝ)⁻¹ * ∫ ω, (ascPochhammer ℝ n).eval (Y ω) ∂μ := rfl
@[simp, grind =] theorem coeff_probAscReducedEGF_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    PowerSeries.coeff 0 (probAscReducedEGF Y μ) = 0 := by simp [probAscReducedEGF_def]
@[simp, grind =] theorem coeff_probAscReducedEGF_succ (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    PowerSeries.coeff (n + 1) (probAscReducedEGF Y μ) =
      ((n + 1).factorial : ℝ)⁻¹ * ∫ ω, (ascPochhammer ℝ (n + 1)).eval (Y ω) ∂μ := by
  simp [probAscReducedEGF_def]
@[simp] theorem constantCoeff_probAscReducedEGF (Y : Ω → ℝ) (μ : Measure Ω) :
    PowerSeries.constantCoeff (probAscReducedEGF Y μ) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_probAscReducedEGF_zero]
/-- At $\lambda = 1$, `probDegAscReducedEGF Y μ 1` coincides with `probAscReducedEGF Y μ`. -/
theorem probDegAscReducedEGF_one_lam (Y : Ω → ℝ) (μ : Measure Ω) :
    probDegAscReducedEGF Y μ 1 = probAscReducedEGF Y μ := by
  ext (_ | n) <;> simp [degAscMoment_one_lam]
end FormalEGF

/-! ### Probabilistic heterogeneous Stirling, classical probabilistic Stirling, and Lah numbers -/

section ProbStirlingNumbers
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

private lemma expPartialBellPoly_eq_incompleteBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (x : ℕ → R) : expPartialBellPoly n k x = incompleteBellPoly n k x := by
  rw [expPartialBellPoly_eq_ordBellPoly, incompleteBellPoly_def]
  simp only [one_div]

private lemma coeff_reduced_pow_eq_incompleteBellPoly (a : ℕ → ℝ) (n k : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ •
      (PowerSeries.mk fun m ↦ if m = 0 then 0 else (m.factorial : ℝ)⁻¹ * a m) ^ k) =
      incompleteBellPoly n k a := by
  let f : PowerSeries ℝ := PowerSeries.mk fun m ↦ if m = 0 then 0 else (m.factorial : ℝ)⁻¹ * a m
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [f]
  have hrat : ((k.factorial : ℝ)⁻¹) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hrat, PowerSeries.coeff_pow_eq_expPartialBellPoly hf0 n k,
    expPartialBellPoly_eq_incompleteBellPoly]
  simp only [one_div, map_inv₀, map_natCast, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  refine incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  have hm0 : m ≠ 0 := Nat.pos_iff_ne_zero.mp hm1
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp only [f, PowerSeries.coeff_mk, hm0, ↓reduceIte]; field_simp [hm_ne]

/-- The probabilistic heterogeneous Stirling number $H_\lambda^Y(n, k)$ associated with `Y`. -/
noncomputable def probHetStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (probDegAscReducedEGF Y μ lam) ^ k)
/-- Unfolding formula for `ProbabilityTheory.probHetStirlingSecond`. -/
theorem probHetStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    probHetStirlingSecond Y μ lam n k = (n.factorial : ℝ) *
      PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (probDegAscReducedEGF Y μ lam) ^ k) := rfl
/-- Partial exponential Bell polynomial representation $H_\lambda^Y(n, k) =
B_{n, k}\!\bigl(\mathbb{E}[\langle Y \rangle_{1, \lambda}], \dots\bigr)$. -/
theorem probHetStirlingSecond_eq_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    probHetStirlingSecond Y μ lam n k = incompleteBellPoly n k (fun m ↦ degAscMoment Y μ lam m) :=
  coeff_reduced_pow_eq_incompleteBellPoly _ n k
/-- Formal EGF identity $\frac{1}{k!} (\mathbb{E}[e_\lambda^{-Y}(-X)] - 1)^k =
\sum_{n=0}^{\infty} H_\lambda^Y(n, k) \frac{X^n}{n!}$ on a probability space. -/
theorem inv_factorial_smul_probDegAscEGF_sub_one_pow (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam : ℝ) (k : ℕ) :
    (k.factorial : ℝ)⁻¹ • (probDegAscEGF Y μ lam - 1) ^ k =
      PowerSeries.mk fun n ↦ probHetStirlingSecond Y μ lam n k / (n.factorial : ℝ) := by
  rw [← probDegAscReducedEGF_eq_sub_one]; ext n
  rw [PowerSeries.coeff_mk, probHetStirlingSecond_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
@[simp, grind =] theorem probHetStirlingSecond_zero_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    probHetStirlingSecond Y μ lam 0 0 = 1 := by simp [probHetStirlingSecond_eq_partialBellPoly]
@[simp, grind =] theorem probHetStirlingSecond_succ_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) : probHetStirlingSecond Y μ lam (n + 1) 0 = 0 := by
  simp [probHetStirlingSecond_eq_partialBellPoly]
@[simp, grind =] theorem probHetStirlingSecond_zero_succ (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (k : ℕ) : probHetStirlingSecond Y μ lam 0 (k + 1) = 0 := by
  simp [probHetStirlingSecond_eq_partialBellPoly]
/-- Vanishing above the diagonal: $H_\lambda^Y(n, k) = 0$ whenever $n < k$. -/
theorem probHetStirlingSecond_eq_zero_of_lt (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) {n k : ℕ}
    (h : n < k) : probHetStirlingSecond Y μ lam n k = 0 := by
  rw [probHetStirlingSecond_eq_partialBellPoly, incompleteBellPoly_eq_zero_of_lt h]
@[simp low] theorem probHetStirlingSecond_self (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probHetStirlingSecond Y μ lam n n = degAscMoment Y μ lam 1 ^ n := by
  rw [probHetStirlingSecond_eq_partialBellPoly, incompleteBellPoly_self]
/-- First-column evaluation $H_\lambda^Y(n, 1) = \mathbb{E}[\langle Y \rangle_{n, \lambda}]$. -/
theorem probHetStirlingSecond_one_right (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    probHetStirlingSecond Y μ lam n 1 = degAscMoment Y μ lam n := by
  rw [probHetStirlingSecond_eq_partialBellPoly, incompleteBellPoly_one hn]
/-- Law invariance of `probHetStirlingSecond`. -/
theorem probHetStirlingSecond_identDistrib {Y : Ω → ℝ} {Y' : Ω' → ℝ} {μ : Measure Ω}
    {ν : Measure Ω'} (h : IdentDistrib Y Y' μ ν) (lam : ℝ) (n k : ℕ) :
    probHetStirlingSecond Y μ lam n k = probHetStirlingSecond Y' ν lam n k := by
  simp_rw [probHetStirlingSecond_eq_partialBellPoly, degAscMoment_identDistrib h]
/-- For the deterministic constant random variable $Y = 1$ on a probability space,
$H_\lambda^1(n, k) = H_\lambda(n, k)$. -/
theorem probHetStirlingSecond_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (lam : ℝ)
    (n k : ℕ) : probHetStirlingSecond (fun _ ↦ 1) μ lam n k = hetStirlingSecond lam n k := by
  have hrat : ((k.factorial : ℝ)⁻¹) = algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ := by simp
  rw [probHetStirlingSecond_def, probDegAscReducedEGF_eq_sub_one, probDegAscEGF_const, hrat]
  exact PowerSeries.factorial_mul_coeff_degExp_sub_one_pow lam n k

/-- The probabilistic Stirling number $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$ defined from
`probMomentReducedEGF`. -/
noncomputable def probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (probMomentReducedEGF Y μ) ^ k)
/-- Unfolding formula for `ProbabilityTheory.probStirlingSecond`. -/
theorem probStirlingSecond_def (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probStirlingSecond Y μ n k = (n.factorial : ℝ) *
      PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (probMomentReducedEGF Y μ) ^ k) := rfl
/-- Partial exponential Bell polynomial representation of `probStirlingSecond`. -/
theorem probStirlingSecond_eq_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probStirlingSecond Y μ n k = incompleteBellPoly n k (fun m ↦ moment Y m μ) :=
  coeff_reduced_pow_eq_incompleteBellPoly _ n k
@[simp, grind =] theorem probStirlingSecond_zero_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    probStirlingSecond Y μ 0 0 = 1 := by simp [probStirlingSecond_eq_partialBellPoly]
@[simp, grind =] theorem probStirlingSecond_succ_zero (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probStirlingSecond Y μ (n + 1) 0 = 0 := by simp [probStirlingSecond_eq_partialBellPoly]
@[simp, grind =] theorem probStirlingSecond_zero_succ (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    probStirlingSecond Y μ 0 (k + 1) = 0 := by simp [probStirlingSecond_eq_partialBellPoly]
/-- Vanishing above the diagonal: $\genfrac{\{}{\}}{0pt}{}{n}{k}_Y = 0$ whenever $n < k$. -/
theorem probStirlingSecond_eq_zero_of_lt (Y : Ω → ℝ) (μ : Measure Ω) {n k : ℕ} (h : n < k) :
    probStirlingSecond Y μ n k = 0 := by
  rw [probStirlingSecond_eq_partialBellPoly, incompleteBellPoly_eq_zero_of_lt h]
@[simp] theorem probHetStirlingSecond_zero_lam (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probHetStirlingSecond Y μ 0 n k = probStirlingSecond Y μ n k := by
  rw [probHetStirlingSecond_def, probDegAscReducedEGF_zero_lam, probStirlingSecond_def]
/-- Deterministic $Y = 1$ specialization on a probability space. -/
theorem probStirlingSecond_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (n k : ℕ) :
    probStirlingSecond (fun _ ↦ 1) μ n k = (Nat.stirlingSecond n k : ℝ) := by
  rw [← probHetStirlingSecond_zero_lam, probHetStirlingSecond_const_one,
    hetStirlingSecond_zero_left]

/-- The probabilistic Lah number $L^Y(n, k)$ defined from `probAscReducedEGF`. -/
noncomputable def probLahNumber (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (probAscReducedEGF Y μ) ^ k)
/-- Unfolding formula for `ProbabilityTheory.probLahNumber`. -/
theorem probLahNumber_def (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probLahNumber Y μ n k = (n.factorial : ℝ) *
      PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (probAscReducedEGF Y μ) ^ k) := rfl
/-- Partial exponential Bell polynomial representation of `probLahNumber`. -/
theorem probLahNumber_eq_partialBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probLahNumber Y μ n k =
      incompleteBellPoly n k (fun m ↦ ∫ ω, (ascPochhammer ℝ m).eval (Y ω) ∂μ) :=
  coeff_reduced_pow_eq_incompleteBellPoly _ n k
@[simp, grind =] theorem probLahNumber_zero_zero (Y : Ω → ℝ) (μ : Measure Ω) :
    probLahNumber Y μ 0 0 = 1 := by simp [probLahNumber_eq_partialBellPoly]
@[simp, grind =] theorem probLahNumber_succ_zero (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) :
    probLahNumber Y μ (n + 1) 0 = 0 := by simp [probLahNumber_eq_partialBellPoly]
@[simp, grind =] theorem probLahNumber_zero_succ (Y : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    probLahNumber Y μ 0 (k + 1) = 0 := by simp [probLahNumber_eq_partialBellPoly]
/-- Vanishing above the diagonal: $L^Y(n, k) = 0$ whenever $n < k$. -/
theorem probLahNumber_eq_zero_of_lt (Y : Ω → ℝ) (μ : Measure Ω) {n k : ℕ} (h : n < k) :
    probLahNumber Y μ n k = 0 := by
  rw [probLahNumber_eq_partialBellPoly, incompleteBellPoly_eq_zero_of_lt h]
/-- At $\lambda = 1$, $H_1^Y(n, k)$ coincides with the probabilistic Lah number $L^Y(n, k)$. -/
theorem probHetStirlingSecond_one_lam (Y : Ω → ℝ) (μ : Measure Ω) (n k : ℕ) :
    probHetStirlingSecond Y μ 1 n k = probLahNumber Y μ n k := by
  rw [probHetStirlingSecond_def, probDegAscReducedEGF_one_lam, probLahNumber_def]
/-- Deterministic $Y = 1$ specialization $L^1(n, k) = L(n, k)$ on a probability space. -/
theorem probLahNumber_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (n k : ℕ) :
    probLahNumber (fun _ ↦ 1) μ n k = (Nat.lahNumber n k : ℝ) := by
  rw [← probHetStirlingSecond_one_lam, probHetStirlingSecond_const_one, hetStirlingSecond_one_left]

end ProbStirlingNumbers

/-! ### Probabilistic heterogeneous Bell polynomials and numbers -/

section ProbBellPolynomials

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The probabilistic heterogeneous Bell polynomial value $H_{n, \lambda}^Y(x)$ associated with `Y`
under `μ`, defined via $n!\, [X^n] \exp(x \cdot \mathrm{probDegAscReducedEGF}\; Y\; \mu\; \lambda)$.
-/
noncomputable def probHetBell (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.C x * probDegAscReducedEGF Y μ lam))
/-- Unfolding formula for `ProbabilityTheory.probHetBell`. -/
theorem probHetBell_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x = (n.factorial : ℝ) *
      PowerSeries.coeff n
        ((PowerSeries.exp ℝ).subst (PowerSeries.C x * probDegAscReducedEGF Y μ lam)) := rfl
/-- The $n$-th probabilistic heterogeneous Bell number $H_{n, \lambda}^Y = H_{n, \lambda}^Y(1)$. -/
noncomputable def probHetBellNumber (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) : ℝ :=
  probHetBell Y μ lam n 1
/-- Unfolding formula for `ProbabilityTheory.probHetBellNumber`. -/
theorem probHetBellNumber_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probHetBellNumber Y μ lam n = probHetBell Y μ lam n 1 := rfl
/-- The $n$-th probabilistic heterogeneous Bell polynomial
$H_{n, \lambda}^Y(X) = \sum_{k=0}^{n} H_\lambda^Y(n, k) X^k \in \mathbb{R}[X]$. -/
noncomputable def probHetBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (probHetStirlingSecond Y μ lam n k) * Polynomial.X ^ k
/-- Unfolding formula for `ProbabilityTheory.probHetBellPoly`. -/
theorem probHetBellPoly_def (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probHetBellPoly Y μ lam n = ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (probHetStirlingSecond Y μ lam n k) * Polynomial.X ^ k := rfl

/-- Explicit polynomial expansion $H_{n, \lambda}^Y(x) = \sum_{k=0}^{n} H_\lambda^Y(n, k) x^k$. -/
theorem probHetBell_eq_sum_probHetStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x =
      ∑ k ∈ Finset.range (n + 1), probHetStirlingSecond Y μ lam n k * x ^ k := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.C x * probDegAscReducedEGF Y μ lam) = 0 := by
    simp
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [probHetBell_def, PowerSeries.coeff_subst_exp_eq_expCompleteBellPoly h0 n,
    expCompleteBellPoly_def]
  simp only [one_div, map_inv₀, map_natCast, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [expPartialBellPoly_eq_incompleteBellPoly, probHetStirlingSecond_eq_partialBellPoly,
    mul_comm (incompleteBellPoly _ _ _) (x ^ k), ← incompleteBellPoly_smul]
  refine incompleteBellPoly_congr fun m hm1 _ ↦ ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  have hr_ne : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r + 1))
  rw [PowerSeries.coeff_C_mul, coeff_probDegAscReducedEGF_succ]; field_simp [hr_ne]

/-- Row-sum identity $H_{n, \lambda}^Y = \sum_{k=0}^{n} H_\lambda^Y(n, k)$. -/
theorem probHetBellNumber_eq_sum_probHetStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ)
    (n : ℕ) : probHetBellNumber Y μ lam n =
      ∑ k ∈ Finset.range (n + 1), probHetStirlingSecond Y μ lam n k := by
  simp [probHetBellNumber_def, probHetBell_eq_sum_probHetStirlingSecond]

@[simp, grind =] theorem eval_probHetBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ)
    (x : ℝ) : (probHetBellPoly Y μ lam n).eval x = probHetBell Y μ lam n x := by
  simp [probHetBellPoly_def, probHetBell_eq_sum_probHetStirlingSecond, Polynomial.eval_finsetSum]
@[simp, grind =] theorem coeff_probHetBellPoly (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n k : ℕ) :
    (probHetBellPoly Y μ lam n).coeff k = probHetStirlingSecond Y μ lam n k := by
  rw [probHetBellPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (probHetStirlingSecond_eq_zero_of_lt Y μ lam (by omega : n < k)).symm
@[simp] theorem probHetBell_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam x : ℝ) :
    probHetBell Y μ lam 0 x = 1 := by simp [probHetBell_eq_sum_probHetStirlingSecond]
@[simp] theorem probHetBellNumber_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) :
    probHetBellNumber Y μ lam 0 = 1 := by simp [probHetBellNumber_def]
@[simp] theorem probHetBell_arg_zero (Y : Ω → ℝ) (μ : Measure Ω) (lam : ℝ) (n : ℕ) :
    probHetBell Y μ lam (n + 1) 0 = 0 := by
  rw [probHetBell_eq_sum_probHetStirlingSecond, Finset.sum_range_succ']; simp

/-- Formal exponential generating series identity
$\exp\bigl(x (\mathbb{E}[e_\lambda^{-Y}(-X)] - 1)\bigr) =
\sum_{n=0}^{\infty} H_{n, \lambda}^Y(x) \frac{X^n}{n!}$ on a probability space. -/
theorem exp_subst_C_mul_probDegAscEGF_sub_one (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (lam x : ℝ) :
    (PowerSeries.exp ℝ).subst (PowerSeries.C x * (probDegAscEGF Y μ lam - 1)) =
      PowerSeries.mk fun n ↦ probHetBell Y μ lam n x / (n.factorial : ℝ) := by
  rw [← probDegAscReducedEGF_eq_sub_one]; ext n
  rw [PowerSeries.coeff_mk, probHetBell_def,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Law invariance of `probHetBell`. -/
theorem probHetBell_identDistrib {Y : Ω → ℝ} {Y' : Ω' → ℝ} {μ : Measure Ω} {ν : Measure Ω'}
    (h : IdentDistrib Y Y' μ ν) (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell Y μ lam n x = probHetBell Y' ν lam n x := by
  simp_rw [probHetBell_eq_sum_probHetStirlingSecond, probHetStirlingSecond_identDistrib h]

/-- For the deterministic constant random variable $Y = 1$ on a probability space,
$H_{n, \lambda}^1(x) = H_{n, \lambda}(x)$. -/
theorem probHetBell_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (lam : ℝ) (n : ℕ) (x : ℝ) :
    probHetBell (fun _ ↦ 1) μ lam n x = (hetBellPoly lam n).eval x := by
  simp_rw [probHetBell_eq_sum_probHetStirlingSecond, probHetStirlingSecond_const_one,
    eval_hetBellPoly]

/-- The probabilistic Bell polynomial value $\phi_n^Y(x)$ defined from `probMomentReducedEGF`. -/
noncomputable def probBell (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.C x * probMomentReducedEGF Y μ))
/-- Unfolding formula for `ProbabilityTheory.probBell`. -/
theorem probBell_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : probBell Y μ n x =
    (n.factorial : ℝ) *
      PowerSeries.coeff n
        ((PowerSeries.exp ℝ).subst (PowerSeries.C x * probMomentReducedEGF Y μ)) := rfl
@[simp] theorem probHetBell_zero_lam (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probHetBell Y μ 0 n x = probBell Y μ n x := by
  rw [probHetBell_def, probDegAscReducedEGF_zero_lam, probBell_def]
/-- Explicit expansion $\phi_n^Y(x) = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_Y x^k$. -/
theorem probBell_eq_sum_probStirlingSecond (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probBell Y μ n x = ∑ k ∈ Finset.range (n + 1), probStirlingSecond Y μ n k * x ^ k := by
  simp_rw [← probHetBell_zero_lam, probHetBell_eq_sum_probHetStirlingSecond,
    probHetStirlingSecond_zero_lam]
@[simp] theorem probBell_zero (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) : probBell Y μ 0 x = 1 := by
  rw [← probHetBell_zero_lam, probHetBell_zero]
/-- Deterministic $Y = 1$ specialization $\phi_n^1(x) = \phi_n(x)$ on a probability space. -/
theorem probBell_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probBell (fun _ ↦ 1) μ n x = (bellPoly ℝ n).eval x := by
  simp_rw [probBell_eq_sum_probStirlingSecond, probStirlingSecond_const_one, eval_bellPoly]

/-- The probabilistic Lah--Bell polynomial value $\mathrm{LB}_n^Y(x)$ defined from
`probAscReducedEGF`. -/
noncomputable def probLahBell (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.C x * probAscReducedEGF Y μ))
/-- Unfolding formula for `ProbabilityTheory.probLahBell`. -/
theorem probLahBell_def (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) : probLahBell Y μ n x =
    (n.factorial : ℝ) *
      PowerSeries.coeff n ((PowerSeries.exp ℝ).subst (PowerSeries.C x * probAscReducedEGF Y μ)) :=
  rfl
/-- At $\lambda = 1$, $H_{n, 1}^Y(x)$ coincides with $\mathrm{LB}_n^Y(x)$. -/
theorem probHetBell_one_lam (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probHetBell Y μ 1 n x = probLahBell Y μ n x := by
  rw [probHetBell_def, probDegAscReducedEGF_one_lam, probLahBell_def]
/-- Explicit expansion $\mathrm{LB}_n^Y(x) = \sum_{k=0}^{n} L^Y(n, k) x^k$. -/
theorem probLahBell_eq_sum_probLahNumber (Y : Ω → ℝ) (μ : Measure Ω) (n : ℕ) (x : ℝ) :
    probLahBell Y μ n x = ∑ k ∈ Finset.range (n + 1), probLahNumber Y μ n k * x ^ k := by
  simp_rw [← probHetBell_one_lam, probHetBell_eq_sum_probHetStirlingSecond,
    probHetStirlingSecond_one_lam]
@[simp] theorem probLahBell_zero (Y : Ω → ℝ) (μ : Measure Ω) (x : ℝ) :
    probLahBell Y μ 0 x = 1 := by rw [← probHetBell_one_lam, probHetBell_zero]
/-- Deterministic $Y = 1$ specialization $\mathrm{LB}_n^1(x) = \mathrm{LB}_n(x)$ on a probability
space. -/
theorem probLahBell_const_one (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (x : ℝ) :
    probLahBell (fun _ ↦ 1) μ n x = (lahBellPoly ℝ n).eval x := by
  simp_rw [probLahBell_eq_sum_probLahNumber, probLahNumber_const_one, eval_lahBellPoly]

end ProbBellPolynomials

/-! ### Partial-sum EGF powers, alternating expectations, limits, and transition theorems -/

section MainIdentities

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_and_degAscMoment_iidPartialSum_aux
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (j : ℕ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Integrable (fun ω ↦ degenerateAscFactorial lam (iidPartialSum Yseq j ω) n) μ ∧
      ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω) n ∂μ =
        (n.factorial : ℝ) * PowerSeries.coeff n ((probDegAscEGF Y μ lam) ^ j) := by
  induction j generalizing n with
  | zero =>
    simp only [iidPartialSum_zero, pow_zero]
    cases n <;> exact ⟨integrable_const _, by simp⟩
  | succ j ih =>
    have hind := indepFun_iidPartialSum_of_le hiid (fun i ↦ (hident i).aemeasurable_fst) (le_refl j)
    have hind_deg (r s : ℕ) :
        IndepFun (fun ω ↦ degenerateAscFactorial lam (iidPartialSum Yseq j ω) r)
          (fun ω ↦ degenerateAscFactorial lam (Yseq j ω) s) μ :=
      hind.comp (measurable_degenerateAscFactorial lam r) (measurable_degenerateAscFactorial lam s)
    have hint_Yj (s : ℕ) (hs : s ≤ n) :
        Integrable (fun ω ↦ degenerateAscFactorial lam (Yseq j ω) s) μ :=
      integrable_degenerateAscFactorial lam fun r hr ↦
        ((hident j).comp (measurable_id.pow_const r)).symm.integrable_snd (hY r (hr.trans hs))
    have hterm_int (r : ℕ) (hr : r ≤ n) : Integrable (fun ω ↦ (n.choose r : ℝ) *
        degenerateAscFactorial lam (iidPartialSum Yseq j ω) r *
        degenerateAscFactorial lam (Yseq j ω) (n - r)) μ := by
      have hmul := (hind_deg r (n - r)).integrable_mul
        (ih (fun m hm ↦ hY m (hm.trans hr))).1 (hint_Yj (n - r) (Nat.sub_le n r))
      simpa only [Pi.mul_apply, mul_assoc] using hmul.const_mul (n.choose r : ℝ)
    have hexp_pt (ω : Ω) : degenerateAscFactorial lam (iidPartialSum Yseq (j + 1) ω) n =
        ∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) *
          degenerateAscFactorial lam (iidPartialSum Yseq j ω) r *
          degenerateAscFactorial lam (Yseq j ω) (n - r) := by
      rw [iidPartialSum_succ, degenerateAscFactorial_add]
    refine ⟨by simp_rw [hexp_pt]; exact integrable_finsetSum _ fun r hr ↦
        hterm_int r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), ?_⟩
    simp_rw [hexp_pt]
    rw [integral_finsetSum _ fun r hr ↦ hterm_int r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)),
      pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    simp_rw [mul_assoc]
    rw [integral_const_mul,
      (hind_deg r (n - r)).integral_fun_mul_eq_mul_integral
        (ih (fun m hm ↦ hY m (hm.trans hrn))).1.aestronglyMeasurable
        (hint_Yj (n - r) (Nat.sub_le n r)).aestronglyMeasurable,
      ← degAscMoment_def (Yseq j), degAscMoment_identDistrib (hident j),
      (ih (fun m hm ↦ hY m (hm.trans hrn))).2, coeff_probDegAscEGF]
    have hnat : ((n.choose r : ℝ) * (r.factorial : ℝ)) * ((n - r).factorial : ℝ) = n.factorial :=
      by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrn
    have hne : ((n - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - r))
    have hchoose : (n.choose r : ℝ) * r.factorial = n.factorial * ((n - r).factorial : ℝ)⁻¹ := by
      field_simp [hne]; linarith
    linear_combination PowerSeries.coeff r (probDegAscEGF Y μ lam ^ j) *
      degAscMoment Y μ lam (n - r) * hchoose

/-- Integrability of `ω ↦ degenerateAscFactorial lam (iidPartialSum Yseq j ω) n` for i.i.d. `Yseq`.
-/
theorem integrable_degenerateAscFactorial_iidPartialSum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (j : ℕ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Integrable (fun ω ↦ degenerateAscFactorial lam (iidPartialSum Yseq j ω) n) μ :=
  (integrable_and_degAscMoment_iidPartialSum_aux hiid hident lam j hY).1

/-- Exponential generating power identity $\mathbb{E}[\langle S_j \rangle_{n, \lambda}] =
n!\, [X^n]\bigl(\mathbb{E}[e_\lambda^{-Y}(-X)]^j\bigr)$ for the $j$-fold i.i.d. partial sum $S_j$.
-/
theorem degAscMoment_iidPartialSum_eq_coeff_pow
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) (j : ℕ)
    {n : ℕ} (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω) n ∂μ =
      (n.factorial : ℝ) * PowerSeries.coeff n ((probDegAscEGF Y μ lam) ^ j) :=
  (integrable_and_degAscMoment_iidPartialSum_aux hiid hident lam j hY).2

/-- Alternating binomial expectation formula $H_\lambda^Y(n, k) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \mathbb{E}[\langle S_j \rangle_{n, \lambda}]$.
-/
theorem probHetStirlingSecond_eq_alternating_sum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) {n : ℕ}
    (k : ℕ) (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probHetStirlingSecond Y μ lam n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
        ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω) n ∂μ := by
  have hpow : (probDegAscEGF Y μ lam - 1) ^ k = ∑ j ∈ Finset.range (k + 1),
      PowerSeries.C ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * (probDegAscEGF Y μ lam) ^ j := by
    rw [sub_eq_add_neg, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_one_pow_eq_pow_mod_two]
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, ← neg_one_pow_eq_pow_mod_two]; ring
  rw [probHetStirlingSecond_def, probDegAscReducedEGF_eq_sub_one, PowerSeries.coeff_smul,
    smul_eq_mul, hpow, map_sum]
  simp_rw [PowerSeries.coeff_C_mul]; rw [mul_left_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degAscMoment_iidPartialSum_eq_coeff_pow hiid hident lam j hY]; ring

/-- Vanishing of the alternating binomial partial-sum expectation when $n < k$. -/
theorem alternating_sum_iidPartialSum_eq_zero_of_lt
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) (lam : ℝ) {n k : ℕ}
    (hnk : n < k) (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    (k.factorial : ℝ)⁻¹ * (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
      ∫ ω, degenerateAscFactorial lam (iidPartialSum Yseq j ω) n ∂μ) = 0 := by
  rw [← probHetStirlingSecond_eq_alternating_sum hiid hident lam k hY,
    probHetStirlingSecond_eq_zero_of_lt Y μ lam hnk]

/-- Classical probabilistic Stirling alternating expectation formula
$\genfrac{\{}{\}}{0pt}{}{n}{k}_Y =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \mathbb{E}[S_j^n]$. -/
theorem probStirlingSecond_eq_alternating_sum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probStirlingSecond Y μ n k = (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) * ∫ ω, iidPartialSum Yseq j ω ^ n ∂μ := by
  simpa only [probHetStirlingSecond_zero_lam, degenerateAscFactorial_zero_left] using
    probHetStirlingSecond_eq_alternating_sum hiid hident 0 k hY

/-- Classical probabilistic Lah alternating expectation formula $L^Y(n, k) =
\frac{1}{k!} \sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} \mathbb{E}[\langle S_j \rangle_n]$. -/
theorem probLahNumber_eq_alternating_sum
    {Yseq : ℕ → Ω → ℝ} {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hiid : iIndepFun Yseq μ) (hident : ∀ j, IdentDistrib (Yseq j) Y μ μ) {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probLahNumber Y μ n k =
      (k.factorial : ℝ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * (-1 : ℝ) ^ (k - j) *
        ∫ ω, (ascPochhammer ℝ n).eval (iidPartialSum Yseq j ω) ∂μ := by
  simpa only [probHetStirlingSecond_one_lam, degenerateAscFactorial_one_left] using
    probHetStirlingSecond_eq_alternating_sum hiid hident 1 k hY

private lemma continuous_probHetStirlingSecond {Y : Ω → ℝ} {μ : Measure Ω} {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Continuous fun lam : ℝ ↦ probHetStirlingSecond Y μ lam n k := by
  simp_rw [probHetStirlingSecond_eq_partialBellPoly]
  induction k generalizing n with
  | zero =>
    cases n <;>
      simp only [incompleteBellPoly_zero_zero, incompleteBellPoly_succ_zero, continuous_const]
  | succ k ih =>
    cases n with
    | zero => simp only [incompleteBellPoly_zero_succ, continuous_const]
    | succ n =>
      simp_rw [incompleteBellPoly_succ_succ]
      refine continuous_finsetSum _ fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hdeg : Continuous fun lam : ℝ ↦ degAscMoment Y μ lam (j + 1) := by
        simp_rw [degAscMoment_eq_sum_stirlingFirst_moment _
          (fun r hr ↦ hY r (hr.trans (Nat.succ_le_succ hjn)))]
        fun_prop
      exact (continuous_const.mul hdeg).mul (ih fun r hr ↦ hY r (hr.trans (by omega)))

/-- Classical Lah limit $\lim_{\lambda \to 1} H_\lambda^Y(n, k) = L^Y(n, k)$. -/
theorem tendsto_probHetStirlingSecond_one {Y : Ω → ℝ} {μ : Measure Ω} {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Filter.Tendsto (fun lam : ℝ ↦ probHetStirlingSecond Y μ lam n k) (𝓝 1)
      (𝓝 (probLahNumber Y μ n k)) := by
  simpa only [probHetStirlingSecond_one_lam] using (continuous_probHetStirlingSecond k hY).tendsto 1

/-- Classical Stirling limit $\lim_{\lambda \to 0} H_\lambda^Y(n, k) =
\genfrac{\{}{\}}{0pt}{}{n}{k}_Y$. -/
theorem tendsto_probHetStirlingSecond_zero {Y : Ω → ℝ} {μ : Measure Ω} {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    Filter.Tendsto (fun lam : ℝ ↦ probHetStirlingSecond Y μ lam n k) (𝓝 0)
      (𝓝 (probStirlingSecond Y μ n k)) := by
  simpa only [probHetStirlingSecond_zero_lam] using
    (continuous_probHetStirlingSecond k hY).tendsto 0

private lemma incompleteBellPoly_pow_sub_one_mul (lam : ℝ) (n l : ℕ) (x : ℕ → ℝ) :
    incompleteBellPoly n l (fun j ↦ lam ^ (j - 1) * x j) =
      lam ^ (n - l) * incompleteBellPoly n l x := by
  induction l generalizing n with
  | zero => cases n <;> simp
  | succ l ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [incompleteBellPoly_succ_succ, incompleteBellPoly_succ_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, ih (n - j)]
      by_cases hlt : n - j < l
      · rw [incompleteBellPoly_eq_zero_of_lt hlt x]; simp
      · have hexp : lam ^ j * lam ^ (n - j - l) = lam ^ (n + 1 - (l + 1)) := by
          rw [← pow_add, show j + (n - j - l) = n + 1 - (l + 1) by omega]
        linear_combination (n.choose j : ℝ) * x (j + 1) * incompleteBellPoly (n - j) l x * hexp

/-- Coefficient of $X^n$ in $\frac{1}{k!} f(X)^k$ for $f \in \mathbb{R}\llbracket X \rrbracket$ with
zero constant term, expressed via `Combinatorics.incompleteBellPoly`. -/
theorem factorial_mul_coeff_pow_eq_incompleteBellPoly {f : PowerSeries ℝ}
    (hf : PowerSeries.constantCoeff f = 0) (n k : ℕ) :
    (n.factorial : ℝ) *
        PowerSeries.coeff n (algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ • f ^ k) =
      incompleteBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m f) := by
  have hrat : algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by
    simp
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hrat, PowerSeries.coeff_pow_eq_expPartialBellPoly hf n k,
    expPartialBellPoly_eq_incompleteBellPoly]
  simp only [one_div, map_inv₀, map_natCast, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

/-- Faà di Bruno power-series composition formula
$n!\, [X^n](g \circ u) = \sum_{k=0}^{n} k!\, [X^k]g \cdot B_{n, k}(1!\,[X^1]u, \dots)$
for $g, u \in \mathbb{R}\llbracket X \rrbracket$ with $[X^0]u = 0$. -/
theorem factorial_mul_coeff_subst_eq_sum_incompleteBellPoly (g : PowerSeries ℝ)
    {u : PowerSeries ℝ} (hu : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (g.subst u) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : ℝ) * PowerSeries.coeff k g) *
          incompleteBellPoly n k (fun m ↦ (m.factorial : ℝ) * PowerSeries.coeff m u) := by
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  rw [PowerSeries.coeff_subst' hsub g n]
  have hsupp : Function.support
      (fun k : ℕ ↦ PowerSeries.coeff k g • PowerSeries.coeff n (u ^ k)) ⊆
      ↑(Finset.range (n + 1)) := fun k hk ↦ by
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hnk
    apply Function.mem_support.mp hk
    have hcoeff0 : PowerSeries.coeff n (u ^ k) = 0 := by
      have h0 := factorial_mul_coeff_pow_eq_incompleteBellPoly hu n k
      rw [incompleteBellPoly_eq_zero_of_lt (by omega : n < k), PowerSeries.coeff_smul,
        smul_eq_mul] at h0
      have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hk_ne : algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ ≠ 0 := by
        simp [Nat.factorial_ne_zero k]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hn_ne)).resolve_left hk_ne
    rw [hcoeff0, smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← factorial_mul_coeff_pow_eq_incompleteBellPoly hu n k, PowerSeries.coeff_smul, smul_eq_mul,
    map_inv₀, map_natCast]
  calc (n.factorial : ℝ) * (PowerSeries.coeff k g * PowerSeries.coeff n (u ^ k))
      = ((k.factorial : ℝ) * PowerSeries.coeff k g) *
          ((n.factorial : ℝ) * ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff n (u ^ k))) := by
        field_simp [hk_ne]

private lemma incompleteBellPoly_negDegLogSub (lam : ℝ) (n l : ℕ) :
    incompleteBellPoly n l
        (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j (PowerSeries.negDegLogSub lam)) =
      degUnsignedStirlingFirst lam n l := by
  rw [← factorial_mul_coeff_pow_eq_incompleteBellPoly
      (PowerSeries.constantCoeff_negDegLogSub lam) n l,
    PowerSeries.factorial_mul_coeff_negDegLogSub_pow]

private lemma factorial_mul_coeff_pow_of_trunc_subst_eq {f g u : PowerSeries ℝ}
    (hf : PowerSeries.constantCoeff f = 0) (hg : PowerSeries.constantCoeff g = 0)
    (hu : PowerSeries.constantCoeff u = 0) {n : ℕ}
    (htrunc : ∀ m, 1 ≤ m → m ≤ n → PowerSeries.coeff m f = PowerSeries.coeff m (g.subst u))
    (k : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • f ^ k) =
      ∑ l ∈ Finset.Icc k n,
        ((l.factorial : ℝ) * PowerSeries.coeff l ((k.factorial : ℝ)⁻¹ • g ^ k)) *
          incompleteBellPoly n l (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j u) := by
  have hrat : ((k.factorial : ℝ)⁻¹) = algebraMap ℚ ℝ (k.factorial : ℚ)⁻¹ := by simp
  have hsub : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have hgu0 : PowerSeries.constantCoeff (g.subst u) = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_eq_zero hu g hg]
  have heq_pow : (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • f ^ k) =
      (n.factorial : ℝ) * PowerSeries.coeff n ((k.factorial : ℝ)⁻¹ • (g.subst u) ^ k) := by
    rw [hrat, factorial_mul_coeff_pow_eq_incompleteBellPoly hf n k,
      factorial_mul_coeff_pow_eq_incompleteBellPoly hgu0 n k]
    by_cases hkn : k ≤ n
    · rcases eq_or_ne k 0 with rfl | hk0
      · cases n <;> simp
      · exact incompleteBellPoly_congr_sub (Nat.one_le_iff_ne_zero.mpr hk0) hkn fun m hm1 hmn ↦ by
          rw [htrunc m hm1 (by omega)]
    · rw [incompleteBellPoly_eq_zero_of_lt (by omega : n < k),
        incompleteBellPoly_eq_zero_of_lt (by omega : n < k)]
  have hsubst_pow :
      (k.factorial : ℝ)⁻¹ • (g.subst u) ^ k = ((k.factorial : ℝ)⁻¹ • g ^ k).subst u := by
    simp only [← PowerSeries.coe_substAlgHom hsub, map_smul, map_pow]
  rw [heq_pow, hsubst_pow, factorial_mul_coeff_subst_eq_sum_incompleteBellPoly _ hu n]
  by_cases hkn : k ≤ n
  · symm
    refine Finset.sum_subset (fun l hl ↦ Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hl).2; omega)) fun l hl hnot ↦ ?_
    have hlk : l < k := by simp only [Finset.mem_range, Finset.mem_Icc, not_and] at hl hnot; omega
    rw [hrat, factorial_mul_coeff_pow_eq_incompleteBellPoly hg l k,
      incompleteBellPoly_eq_zero_of_lt hlk, zero_mul]
  · rw [Finset.Icc_eq_empty hkn, Finset.sum_empty]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlk : l < k := by have := Finset.mem_range.mp hl; omega
    rw [hrat, factorial_mul_coeff_pow_eq_incompleteBellPoly hg l k,
      incompleteBellPoly_eq_zero_of_lt hlk, zero_mul]

/-- Unsigned Stirling expansion $H_\lambda^Y(n, k) =
\sum_{l=k}^{n} \genfrac{\{}{\}}{0pt}{}{l}{k}_Y \genfrac{[}{]}{0pt}{}{n}{l} \lambda^{n - l}$. -/
theorem probHetStirlingSecond_eq_sum_probStirlingSecond_stirlingFirst
    {Y : Ω → ℝ} {μ : Measure Ω} (lam : ℝ) {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probHetStirlingSecond Y μ lam n k = ∑ l ∈ Finset.Icc k n,
      probStirlingSecond Y μ l k * (Nat.stirlingFirst n l : ℝ) * lam ^ (n - l) := by
  let u : PowerSeries ℝ := PowerSeries.mk fun j ↦
    if j = 0 then 0 else lam ^ (j - 1) * PowerSeries.coeff j (PowerSeries.negDegLogSub (0 : ℝ))
  have hu0 : PowerSeries.constantCoeff u = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [u]
  have hbell_u (m l : ℕ) :
      incompleteBellPoly m l (fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j u) =
        lam ^ (m - l) * (Nat.stirlingFirst m l : ℝ) := by
    have hcongr := incompleteBellPoly_congr (R := ℝ) (n := m) (k := l)
      (x := fun j ↦ (j.factorial : ℝ) * PowerSeries.coeff j u)
      (y := fun j ↦ lam ^ (j - 1) *
        ((j.factorial : ℝ) * PowerSeries.coeff j (PowerSeries.negDegLogSub (0 : ℝ))))
      fun j hj1 _ ↦ by
        simp only [u, PowerSeries.coeff_mk, Nat.pos_iff_ne_zero.mp hj1, ↓reduceIte]; ring
    rw [hcongr, incompleteBellPoly_pow_sub_one_mul, incompleteBellPoly_negDegLogSub,
      degUnsignedStirlingFirst_zero_left]
  have htrunc : ∀ m, 1 ≤ m → m ≤ n → PowerSeries.coeff m (probDegAscReducedEGF Y μ lam) =
      PowerSeries.coeff m ((probMomentReducedEGF Y μ).subst u) := fun m hm1 hmn ↦ by
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    apply mul_left_cancel₀ hm_ne; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [coeff_probDegAscReducedEGF_succ, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul,
      factorial_mul_coeff_subst_eq_sum_incompleteBellPoly _ hu0 (r + 1),
      degAscMoment_eq_sum_stirlingFirst_moment lam (fun s hs ↦ hY s (hs.trans hmn))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [hbell_u]
    rcases l with _ | l
    · simp
    · have hl_ne : ((l + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 1))
      rw [coeff_probMomentReducedEGF_succ]; field_simp [hl_ne]
  rw [probHetStirlingSecond_def,
    factorial_mul_coeff_pow_of_trunc_subst_eq (constantCoeff_probDegAscReducedEGF Y μ lam)
      (constantCoeff_probMomentReducedEGF Y μ) hu0 htrunc k]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← probStirlingSecond_def, hbell_u]; ring

/-- Unsigned Stirling expansion $L^Y(n, k) =
\sum_{l=k}^{n} \genfrac{\{}{\}}{0pt}{}{l}{k}_Y \genfrac{[}{]}{0pt}{}{n}{l}$. -/
theorem probLahNumber_eq_sum_probStirlingSecond_stirlingFirst
    {Y : Ω → ℝ} {μ : Measure Ω} {n : ℕ} (k : ℕ) (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probLahNumber Y μ n k =
      ∑ l ∈ Finset.Icc k n, probStirlingSecond Y μ l k * (Nat.stirlingFirst n l : ℝ) := by
  simpa only [probHetStirlingSecond_one_lam, one_pow, mul_one] using
    probHetStirlingSecond_eq_sum_probStirlingSecond_stirlingFirst 1 k hY

/-- Degenerate unsigned Stirling transition $L^Y(n, k) =
\sum_{l=k}^{n} H_\lambda^Y(l, k) \genfrac{[}{]}{0pt}{}{n}{l}_\lambda$. -/
theorem probLahNumber_eq_sum_probHetStirlingSecond_degUnsignedStirlingFirst
    {Y : Ω → ℝ} {μ : Measure Ω} (lam : ℝ) {n : ℕ} (k : ℕ)
    (hY : ∀ r ≤ n, Integrable (fun ω ↦ Y ω ^ r) μ) :
    probLahNumber Y μ n k = ∑ l ∈ Finset.Icc k n,
      probHetStirlingSecond Y μ lam l k * degUnsignedStirlingFirst lam n l := by
  let u : PowerSeries ℝ := PowerSeries.negDegLogSub lam
  have hu0 : PowerSeries.constantCoeff u = 0 := PowerSeries.constantCoeff_negDegLogSub lam
  have htrunc : ∀ m, 1 ≤ m → m ≤ n → PowerSeries.coeff m (probAscReducedEGF Y μ) =
      PowerSeries.coeff m ((probDegAscReducedEGF Y μ lam).subst u) := fun m hm1 hmn ↦ by
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    apply mul_left_cancel₀ hm_ne; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm1
    rw [coeff_probAscReducedEGF_succ, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul,
      factorial_mul_coeff_subst_eq_sum_incompleteBellPoly _ hu0 (r + 1)]
    simp_rw [ascPochhammer_eval_eq_sum_degUnsignedStirlingFirst lam _ (r + 1)]
    rw [integral_finsetSum (Finset.range (r + 2)) fun l hl ↦
      (integrable_degenerateAscFactorial lam fun s hs ↦
        hY s (hs.trans ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)).trans hmn))).const_mul _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_const_mul, ← degAscMoment_def, incompleteBellPoly_negDegLogSub]
    rcases l with _ | l
    · simp
    · have hl_ne : ((l + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l + 1))
      rw [coeff_probDegAscReducedEGF_succ]; field_simp [hl_ne]
  rw [probLahNumber_def,
    factorial_mul_coeff_pow_of_trunc_subst_eq (constantCoeff_probAscReducedEGF Y μ)
      (constantCoeff_probDegAscReducedEGF Y μ lam) hu0 htrunc k]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← probHetStirlingSecond_def, incompleteBellPoly_negDegLogSub]

end MainIdentities

end Papers.arxiv_2601_09964
