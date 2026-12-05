module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Better Privacy Guarantees
   for Larger Groups", arXiv:2607.14406 (v1), https://arxiv.org/abs/2607.14406. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2607_14406.Mechanism
public import Papers.arxiv_2607_14406.Problem
public import Papers.arxiv_2607_14406.Quantization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2607_14406.ManyCountLower
import Papers.arxiv_2607_14406.TwoCountLower
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Quantile

/-!
# Truncated Gaussian Prior Lower Bounds, Constant Sandwich, and Optimal Rate Summary

Formalization of the truncated-Gaussian many-count lower bound ($\pi / (4 e^2)$), Gaussian
entropy--variance optimality among continuous limiting priors, small-$r$ upper-bound limit
($1 / \pi$) and constant sandwich $\pi / (4 e^2) \le C_\star \le 1 / \pi$, and the main
optimal group-size rate theorem (`thm:summary`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2607.14406».quantizeLaw_asymptotics`: combined fine integer quantization
  asymptotics for Shannon entropy, mean, and second moment.
- `Papers.«arxiv-2607.14406».stdTruncatedNormal_variance_pos`,
  `Papers.«arxiv-2607.14406».truncatedGaussian_lower_bound_liminf`,
  `Papers.«arxiv-2607.14406».truncatedGaussian_small_r_lower_bound`,
  `Papers.«arxiv-2607.14406».small_r_lower_bound_constant`: truncated Gaussian many-count lower
  bounds and $L \to \infty$ convergence to $\pi / (4 e^2)$.
- `Papers.«arxiv-2607.14406».continuousPriorFactor_le_pi_div_four_exp_sq`,
  `Papers.«arxiv-2607.14406».continuousPriorFactor_gaussianReal_zero_one`: Gaussian optimality
  of the continuous limiting-prior ratio $e^{2 h(Z)} / (8 e^3 \mathrm{Var}(Z)) \le
  \pi / (4 e^2)$.
- `Papers.«arxiv-2607.14406».tendsto_calibratedSigma_div_self_nhdsGT`,
  `Papers.«arxiv-2607.14406».tendsto_shiftedLogGaussian_diagonal_small_r`,
  `Papers.«arxiv-2607.14406».constant_sandwich_ratio_lt_three`: small-$r$ upper-bound constant
  $1 / \pi$ via the diagonal parameterization $(r_0(r), c(r)) = (r(1 - r), r)$ and sandwich ratio
  $4 e^2 / \pi^2 < 3$.
- `Papers.«arxiv-2607.14406».optimal_group_size_rate_summary`: main theorem establishing the
  $\Theta_r(n^{-2})$ upper bound, $\Omega_r(n^{-2})$ converse for $0 < r < 1$, and zero-loss
  endpoint at $r = 1$.

## Source correspondence

From `main.tex` (`arXiv:2607.14406v1`):
- Section 1 (`\label[theorem]{thm:summary}`, lines 89--105): `optimal_group_size_rate_summary`.
- Section 5.1 (`\eqref{eq:smallrconstant}`, lines 494--508) and Section 6.4
  (`\eqref{eq:constant-sandwich}`, lines 934--954): `tendsto_calibratedSigma_div_self_nhdsGT`,
  `tendsto_shiftedLogGaussian_diagonal_small_r`, `constant_sandwich_ratio_lt_three`.
- Section 6.4 (`\label[lemma]{lem:quantization}`, `\label[corollary]{cor:smallr-lower}`,
  `\eqref{eq:gaussian-constant}`, `\eqref{eq:truncated-lower}`, `\eqref{eq:truncated-constant}`,
  and lines 928--933): `quantizeLaw_asymptotics`, `truncatedGaussian_lower_bound_liminf`,
  `truncatedGaussian_small_r_lower_bound`, `small_r_lower_bound_constant`,
  `continuousPriorFactor_le_pi_div_four_exp_sq`, `continuousPriorFactor_gaussianReal_zero_one`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter Asymptotics TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_14406

/-! ### Combined fine integer quantization asymptotics -/

section QuantizationSummary

/-- **Fine integer quantization**: for any bounded, compactly supported, almost-everywhere
continuous probability density $f$ on $\mathbb{R}$ and any measurable rounding map with error at
most $1/2$, the quantized law $Q_S$ of $S Z$ satisfies $H(Q_S) - \log S \to h(Z)$,
$\mathbb{E}[Q_S] - S\mathbb{E}[Z] = O(1)$, and $\mathbb{E}[Q_S^2] - S^2\mathbb{E}[Z^2] = O(S)$ as
$S \to \infty$. -/
theorem quantizeLaw_asymptotics {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hf_int : ∫ x : ℝ, f x = 1)
    (hf_bdd : ∃ M : ℝ, ∀ x : ℝ, f x ≤ M)
    (hf_supp : ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, B < |x| → f x = 0)
    (hf_ae_cont : ∀ᵐ x ∂volume, ContinuousAt f x)
    {roundFn : ℝ → ℤ} (hround_meas : Measurable roundFn)
    (hround_err : ∀ x : ℝ, |(roundFn x : ℝ) - x| ≤ 1 / 2) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
    Tendsto (fun S : ℝ ↦ (shannonEntropy (quantizeLaw μ roundFn S)).toReal - Real.log S)
      atTop (𝓝 (diffEntropy μ).toReal) ∧
    (fun S : ℝ ↦
      (∫ k : ℤ, (k : ℝ) ∂(quantizeLaw μ roundFn S)) - S * (∫ z : ℝ, z ∂μ)) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) ∧
    (fun S : ℝ ↦
      (∫ k : ℤ, ((k : ℝ) ^ 2) ∂(quantizeLaw μ roundFn S)) - S ^ 2 * (∫ z : ℝ, z ^ 2 ∂μ))
      =O[atTop] (fun S : ℝ ↦ S) :=
  ⟨tendsto_quantizeLaw_shannonEntropy_sub_log hf_meas hf_nonneg hf_int hf_bdd hf_supp hf_ae_cont
      hround_meas hround_err,
    quantizeLaw_mean_sub_isBigO hf_meas hf_nonneg hf_int hf_supp hround_meas hround_err,
    quantizeLaw_second_moment_sub_isBigO hf_meas hf_nonneg hf_int hf_supp hround_meas hround_err⟩

end QuantizationSummary

/-! ### Truncated standard Gaussian prior lower bounds -/

section TruncatedGaussianPrior

private lemma stdTruncatedNormal_ae_mem_Icc {L : ℝ} (hL : 0 < L) :
    ∀ᵐ z ∂(stdTruncatedNormal L), z ∈ Set.Icc (-L) L := by
  obtain ⟨_, _, _, _, _, _, hwd⟩ := stdTruncatedNormal_density_hypotheses hL
  rw [hwd, ae_iff]
  change (volume.withDensity fun x ↦ ENNReal.ofReal (truncatedNormalPDFReal 0 1 (Set.Icc (-L) L) x))
    (Set.Icc (-L) L)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  refine setLIntegral_eq_zero (f := fun x ↦
    ENNReal.ofReal (truncatedNormalPDFReal 0 1 (Set.Icc (-L) L) x)) measurableSet_Icc.compl
    fun x hx ↦ ?_
  dsimp only
  rw [truncatedNormalPDFReal_of_notMem hx, ENNReal.ofReal_zero]
  rfl

/-- The symmetric truncated standard Gaussian `stdTruncatedNormal L` on $[-L, L]$ has strictly
positive variance for every $L > 0$. -/
theorem stdTruncatedNormal_variance_pos {L : ℝ} (hL : 0 < L) :
    0 < variance id (stdTruncatedNormal L) := by
  have _ := isProbabilityMeasure_stdTruncatedNormal hL
  have hmem2 : MemLp id 2 (stdTruncatedNormal L) :=
    MemLp.of_bound aestronglyMeasurable_id L
      ((stdTruncatedNormal_ae_mem_Icc hL).mono fun z hz ↦ by
        rw [Real.norm_eq_abs]; exact abs_le.mpr hz)
  have hvar_eq : variance id (stdTruncatedNormal L) = ∫ z : ℝ, z ^ 2 ∂(stdTruncatedNormal L) := by
    have hv := variance_eq_sub hmem2
    simpa [integral_id_stdTruncatedNormal hL] using hv
  rw [hvar_eq]
  have hint_sq : Integrable (fun z : ℝ ↦ z ^ 2) (stdTruncatedNormal L) := by
    simpa using hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  let s : Set ℝ := Set.Icc (L / 2) L
  have hs_sub : s ⊆ Set.Icc (-L) L := fun z hz ↦ ⟨by linarith [hz.1], hz.2⟩
  have hs_pos : 0 < (stdTruncatedNormal L).real s := by
    rw [stdTruncatedNormal_def, TauCeti.Probability.truncatedNormalMeasure_def, Measure.real,
      cond_apply measurableSet_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv,
      Set.inter_eq_right.mpr hs_sub]
    refine mul_pos (inv_pos.mpr ?_) ?_
    · exact measureReal_gaussianReal_pos 0 one_ne_zero
        (EReal.coe_lt_coe_iff.mpr (by linarith : -L < L))
        (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
    · exact measureReal_gaussianReal_pos 0 one_ne_zero
        (EReal.coe_lt_coe_iff.mpr (by linarith : L / 2 < L))
        (by rw [EReal.preimage_coe_Ioo]; exact Ioo_subset_Icc_self)
  have hle : (L / 2) ^ 2 * (stdTruncatedNormal L).real s ≤
      ∫ z : ℝ, z ^ 2 ∂(stdTruncatedNormal L) := by
    calc (L / 2) ^ 2 * (stdTruncatedNormal L).real s
        = ∫ _ in s, (L / 2) ^ 2 ∂(stdTruncatedNormal L) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in s, z ^ 2 ∂(stdTruncatedNormal L) := by
            refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hint_sq.integrableOn measurableSet_Icc fun z hz ↦ ?_
            exact sq_le_sq' (by linarith [hz.1]) hz.1
      _ ≤ ∫ z : ℝ, z ^ 2 ∂(stdTruncatedNormal L) :=
            setIntegral_le_integral hint_sq (ae_of_all _ fun _ ↦ sq_nonneg _)
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_pos (half_pos hL)) hs_pos) hle

private lemma quantizeLaw_stdTruncatedNormal_ae_mem {L : ℝ} (hL : 0 < L) {S : ℝ} (hS : 0 < S)
    {B : ℕ} (hB : L * S + 1 ≤ (B : ℝ)) :
    ∀ᵐ k : ℤ ∂(quantizeLaw (stdTruncatedNormal L) round S),
      -(B : ℤ) ≤ k ∧ k ≤ (B : ℤ) := by
  have _ := isProbabilityMeasure_stdTruncatedNormal hL
  have hm : Measurable (fun z : ℝ ↦ round (S * z)) :=
    measurable_round.comp (measurable_const_mul S)
  rw [quantizeLaw_def, ae_map_iff hm.aemeasurable measurableSet_Icc]
  filter_upwards [stdTruncatedNormal_ae_mem_Icc hL] with z hz
  have hSz1 : -L * S ≤ S * z := by nlinarith [hz.1]
  have hSz2 : S * z ≤ L * S := by nlinarith [hz.2]
  have herr := abs_le.mp (abs_round_sub_le (S * z))
  have hlow : (-(B : ℤ) : ℝ) ≤ (round (S * z) : ℝ) := by push_cast; linarith
  have hhigh : (round (S * z) : ℝ) ≤ ((B : ℤ) : ℝ) := by push_cast; linarith
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hhigh⟩

private lemma shannonEntropy_map_shift_eq {L : ℝ} (hL : 0 < L) {S : ℝ} (hS : 0 < S)
    {B : ℕ} (hB : L * S + 1 ≤ (B : ℝ)) :
    shannonEntropy ((quantizeLaw (stdTruncatedNormal L) round S).map
      (fun k : ℤ ↦ min (Int.toNat ((B : ℤ) + k)) (2 * B))) =
    shannonEntropy (quantizeLaw (stdTruncatedNormal L) round S) := by
  let P := quantizeLaw (stdTruncatedNormal L) round S
  let φ : ℤ → ℕ := fun k ↦ min (Int.toNat ((B : ℤ) + k)) (2 * B)
  have hsupp := quantizeLaw_stdTruncatedNormal_ae_mem hL hS hB
  let I_Z : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hP_zero : ∀ k : ℤ, k ∉ I_Z → P {k} = 0 := fun k hk ↦ by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hsupp)
    rw [Set.mem_singleton_iff] at hx
    subst hx
    intro hmem
    rcases hk with h1 | h2 <;> linarith [hmem.1, hmem.2]
  have hφ_eq : ∀ k ∈ I_Z, φ k = Int.toNat ((B : ℤ) + k) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    dsimp only [φ]
    apply min_eq_left
    omega
  have hφ_mem : ∀ k ∈ I_Z, φ k ∈ Finset.range (2 * B + 1) := fun k hk ↦ by
    rw [hφ_eq k hk, Finset.mem_range]
    rw [Finset.mem_Icc] at hk
    omega
  have hφ_inj : Set.InjOn φ (I_Z : Set ℤ) := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    rw [Finset.mem_coe] at hk₁ hk₂
    rw [hφ_eq k₁ hk₁, hφ_eq k₂ hk₂] at heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  have hmap_apply : ∀ j : ℕ, (P.map φ) {j} = ∑ k ∈ I_Z, if φ k = j then P {k} else 0 := fun j ↦ by
    rw [Measure.map_apply measurable_from_top (measurableSet_singleton j)]
    have hpre : φ ⁻¹' {j} = (⋃ k ∈ I_Z, if φ k = j then ({k} : Set ℤ) else ∅) ∪
        ((φ ⁻¹' {j}) \ (I_Z : Set ℤ)) := by
      ext k
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        Finset.mem_coe, Set.mem_sdiff]
      by_cases hk : k ∈ I_Z
      · by_cases hφj : φ k = j
        · simp [hk, hφj]
        · simp [hk, hφj]
      · simp [hk]
    have hnull : P ((φ ⁻¹' {j}) \ (I_Z : Set ℤ)) = 0 := by
      refine measure_mono_null (fun k hk ↦ ?_) (ae_iff.mp hsupp)
      have hk_not : k ∉ I_Z := by simpa using hk.2
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk_not
      intro hmem
      rcases hk_not with h1 | h2 <;> linarith [hmem.1, hmem.2]
    have hu : P ((⋃ k ∈ I_Z, if φ k = j then ({k} : Set ℤ) else ∅) ∪
        ((φ ⁻¹' {j}) \ (I_Z : Set ℤ))) =
        P (⋃ k ∈ I_Z, if φ k = j then ({k} : Set ℤ) else ∅) :=
      le_antisymm ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hpre, hu,
      measure_biUnion_finset (fun a _ b _ hab ↦ by
        dsimp only [Function.onFun]
        split_ifs <;> simp [hab])
        (fun k _ ↦ by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have hmap_zero : ∀ j : ℕ, j ∉ Finset.range (2 * B + 1) → (P.map φ) {j} = 0 := fun j hj ↦ by
    rw [hmap_apply j]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    split_ifs with heq
    · exact False.elim (hj (heq ▸ hφ_mem k hk))
    · rfl
  rw [shannonEntropy_def, shannonEntropy_def,
    tsum_eq_sum (s := Finset.range (2 * B + 1)) (fun j hj ↦ by
      change ENNReal.ofReal (Real.negMulLog ((P.map φ).real {j})) = 0
      rw [Measure.real, hmap_zero j hj, ENNReal.toReal_zero, Real.negMulLog_zero,
        ENNReal.ofReal_zero]),
    tsum_eq_sum (s := I_Z) (fun k hk ↦ by
      change ENNReal.ofReal (Real.negMulLog (P.real {k})) = 0
      rw [Measure.real, hP_zero k hk, ENNReal.toReal_zero, Real.negMulLog_zero,
        ENNReal.ofReal_zero])]
  symm
  refine Finset.sum_nbij' φ (fun j : ℕ ↦ (j : ℤ) - (B : ℤ))
    (fun k hk ↦ hφ_mem k hk) (fun j hj ↦ ?_) (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  · rw [hφ_eq k hk]
    rw [Finset.mem_Icc] at hk
    omega
  · rw [Finset.mem_range] at hj
    dsimp only [φ]
    omega
  · congr 2
    rw [Measure.real, Measure.real, hmap_apply (φ k)]
    congr 1
    rw [Finset.sum_eq_single k (fun k' hk' hne ↦ by
        split_ifs with heq
        · exact False.elim (hne (hφ_inj hk' hk heq))
        · rfl)
      (fun h ↦ absurd hk h)]
    simp; rfl

/-- **Truncated-Gaussian lower bound at fixed $L > 0$ and scale $x > 0$**: for any $0 < r < 1$
and any mechanism satisfying `SatisfiesPositiveUtility` at level $r$ and count-dependent
$v$-group-wise zCDP,
$\liminf_{n \to \infty} r^2 n^2 v(n) \ge
\frac{[\log x + h_L - \log(2e) - \log(1 + L x r)]_+}{x^2 \tau_L^2}$. -/
theorem truncatedGaussian_lower_bound_liminf {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : Multiset U → Measure (Fin k → ℝ))
    [∀ D, IsProbabilityMeasure (M D)] {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (hutil : SatisfiesPositiveUtility groupOf M r) {v : ℕ → ℝ}
    (hpriv : IsGroupZCDP groupOf M v) {L x : ℝ} (hL : 0 < L) (hx : 0 < x) :
    ((max (Real.log x + (diffEntropy (stdTruncatedNormal L)).toReal -
        Real.log (2 * Real.exp 1) - Real.log (1 + L * x * r)) 0 /
      (x ^ 2 * variance id (stdTruncatedNormal L)) : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ ((r ^ 2 * (n : ℝ) ^ 2 * v n : ℝ) : EReal)) Filter.atTop := by
  let Z_L := stdTruncatedNormal L
  have _ : IsProbabilityMeasure Z_L := isProbabilityMeasure_stdTruncatedNormal hL
  obtain ⟨hf_meas, hf_nn, hf_int, hf_bdd, hf_supp, hf_ae_cont, hwd⟩ :=
    stdTruncatedNormal_density_hypotheses hL
  obtain ⟨hH_tend, hmean_O, hsq_O⟩ :=
    quantizeLaw_asymptotics hf_meas hf_nn hf_int hf_bdd hf_supp hf_ae_cont
      measurable_round abs_round_sub_le
  rw [← hwd] at hH_tend hmean_O hsq_O
  have hmean0 : ∫ z : ℝ, z ∂Z_L = 0 := integral_id_stdTruncatedNormal hL
  rw [hmean0] at hmean_O
  simp only [mul_zero, sub_zero] at hmean_O
  let h_L : ℝ := (diffEntropy Z_L).toReal
  let τ_sq : ℝ := variance id Z_L
  have hτ_pos : 0 < τ_sq := stdTruncatedNormal_variance_pos hL
  have hτ_eq : τ_sq = ∫ z : ℝ, z ^ 2 ∂Z_L := by
    have hmem2 : MemLp id 2 Z_L :=
      MemLp.of_bound aestronglyMeasurable_id L
        ((stdTruncatedNormal_ae_mem_Icc hL).mono fun z hz ↦ by
          rw [Real.norm_eq_abs]; exact abs_le.mpr hz)
    have hv := variance_eq_sub hmem2
    simpa [Z_L, τ_sq, hmean0] using hv
  rw [← hτ_eq] at hsq_O
  let S : ℕ → ℝ := fun n ↦ x * r * (n : ℝ)
  have hS_lim : Tendsto S atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (mul_pos hx hr₀)
  let B : ℕ → ℕ := fun n ↦ Nat.ceil (L * S n) + 1
  let J : ℕ → ℝ → ℕ := fun n z ↦ min (Int.toNat ((B n : ℤ) + round (S n * z))) (2 * B n)
  have hJ_ae : ∀ {n : ℕ}, 1 ≤ n →
      ∀ᵐ z ∂Z_L, (J n z : ℝ) = (B n : ℝ) + (round (S n * z) : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
    have hBn : L * S n + 1 ≤ (B n : ℝ) := by
      dsimp only [B]; push_cast; linarith [Nat.le_ceil (L * S n)]
    filter_upwards [stdTruncatedNormal_ae_mem_Icc hL] with z hz
    have hSz1 : -L * S n ≤ S n * z := by nlinarith [hz.1]
    have hSz2 : S n * z ≤ L * S n := by nlinarith [hz.2]
    have herr := abs_le.mp (abs_round_sub_le (S n * z))
    have hlow : (0 : ℤ) ≤ (B n : ℤ) + round (S n * z) := by
      rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
    have hhigh : (B n : ℤ) + round (S n * z) ≤ (2 * B n : ℕ) := by
      rw [← Int.cast_le (R := ℝ)]; push_cast; linarith
    have hmin : J n z = Int.toNat ((B n : ℤ) + round (S n * z)) := by
      dsimp only [J]
      omega
    have htoNat : ((Int.toNat ((B n : ℤ) + round (S n * z)) : ℤ)) =
        (B n : ℤ) + round (S n * z) := Int.toNat_of_nonneg hlow
    rw [hmin, ← Int.cast_natCast, htoNat, Int.cast_add, Int.cast_natCast]
  have hJ_mean : ∀ {n : ℕ}, 1 ≤ n →
      ∫ z : ℝ, (J n z : ℝ) ∂Z_L =
        (B n : ℝ) + ∫ k : ℤ, (k : ℝ) ∂(quantizeLaw Z_L round (S n)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
    have hmap : ∫ k : ℤ, (k : ℝ) ∂(quantizeLaw Z_L round (S n)) =
        ∫ z : ℝ, (round (S n * z) : ℝ) ∂Z_L :=
      quantizeLaw_def Z_L round (S n) ▸ integral_map
        (measurable_round.comp (measurable_const_mul (S n))).aemeasurable
        measurable_from_top.aestronglyMeasurable
    have hround_int : Integrable (fun z : ℝ ↦ (round (S n * z) : ℝ)) Z_L := by
      refine Integrable.mono' (integrable_const ((L * S n + 1 : ℝ)))
        (measurable_from_top.comp
          (measurable_round.comp (measurable_const_mul (S n)))).aestronglyMeasurable
        ?_
      filter_upwards [stdTruncatedNormal_ae_mem_Icc hL] with z hz
      have hSz1 : -L * S n ≤ S n * z := by nlinarith [hz.1]
      have hSz2 : S n * z ≤ L * S n := by nlinarith [hz.2]
      have herr := abs_le.mp (abs_round_sub_le (S n * z))
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    rw [integral_congr_ae (hJ_ae hn),
      integral_add (integrable_const (B n : ℝ)) hround_int,
      integral_const, probReal_univ, smul_eq_mul, one_mul, hmap]
  have hJ_var : ∀ {n : ℕ}, 1 ≤ n →
      ∫ z : ℝ, ((J n z : ℝ) - (B n : ℝ)) ^ 2 ∂Z_L =
        ∫ k : ℤ, ((k : ℝ) ^ 2) ∂(quantizeLaw Z_L round (S n)) := by
    intro n hn
    have hmap : ∫ k : ℤ, ((k : ℝ) ^ 2) ∂(quantizeLaw Z_L round (S n)) =
        ∫ z : ℝ, (round (S n * z) : ℝ) ^ 2 ∂Z_L :=
      quantizeLaw_def Z_L round (S n) ▸ integral_map
        (measurable_round.comp (measurable_const_mul (S n))).aemeasurable
        (measurable_from_top.pow_const 2).aestronglyMeasurable
    rw [hmap]
    refine integral_congr_ae ((hJ_ae hn).mono fun z hz ↦ ?_)
    dsimp only; rw [hz]; ring
  have hH_J : ∀ {n : ℕ}, 1 ≤ n →
      shannonEntropy (Z_L.map (J n)) = shannonEntropy (quantizeLaw Z_L round (S n)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
    have hBn : L * S n + 1 ≤ (B n : ℝ) := by
      dsimp only [B]; push_cast; linarith [Nat.le_ceil (L * S n)]
    have hcomp : Z_L.map (J n) = (quantizeLaw Z_L round (S n)).map
        (fun k : ℤ ↦ min (Int.toNat ((B n : ℤ) + k)) (2 * B n)) := by
      rw [quantizeLaw_def]
      exact (Measure.map_map (μ := Z_L)
        (g := fun k : ℤ ↦ min (Int.toNat ((B n : ℤ) + k)) (2 * B n))
        measurable_from_top (measurable_round.comp (measurable_const_mul (S n)))).symm
    rw [hcomp, shannonEntropy_map_shift_eq hL hSn_pos hBn]
  have hH_lim : Tendsto (fun n : ℕ ↦ (shannonEntropy (Z_L.map (J n))).toReal - Real.log (S n))
      atTop (𝓝 h_L) :=
    (hH_tend.comp hS_lim).congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [Function.comp_apply, hH_J hn])
  have hmean_rat : Tendsto (fun n : ℕ ↦ (r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4) /
      (r * (n : ℝ))) atTop (𝓝 (1 + L * x * r)) := by
    obtain ⟨C₁, hC₁⟩ := hmean_O.bound
    have hinv_n : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv_rn : Tendsto (fun n : ℕ ↦ 1 / (r * (n : ℝ))) atTop (𝓝 0) := by
      convert (tendsto_const_nhds (x := 1 / r)).mul hinv_n using 1
      · ext n; ring
      · norm_num
    have hBn_rat : Tendsto (fun n : ℕ ↦ (B n : ℝ) / (n : ℝ)) atTop (𝓝 (L * x * r)) := by
      have hlow : Tendsto (fun n : ℕ ↦ L * x * r + 1 / (n : ℝ)) atTop (𝓝 (L * x * r)) := by
        simpa using (tendsto_const_nhds (x := L * x * r)).add hinv_n
      have hup : Tendsto (fun n : ℕ ↦ L * x * r + 2 / (n : ℝ)) atTop (𝓝 (L * x * r)) := by
        convert (tendsto_const_nhds (x := L * x * r)).add (hinv_n.const_mul 2) using 1
        · ext n; ring
        · norm_num
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hceil := Nat.le_ceil (L * S n)
        have hB_ge : L * x * r * (n : ℝ) + 1 ≤ (B n : ℝ) := by
          dsimp only [B, S] at *; push_cast; linarith
        refine (le_div_iff₀ hn_pos).mpr ?_
        have h1 : (L * x * r + 1 / (n : ℝ)) * (n : ℝ) = L * x * r * (n : ℝ) + 1 := by
          field_simp [hn_pos.ne']
        linarith
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ L * S n)
        have hB_le : (B n : ℝ) ≤ L * x * r * (n : ℝ) + 2 := by
          dsimp only [B, S] at *; push_cast; linarith
        refine (div_le_iff₀ hn_pos).mpr ?_
        have h2 : (L * x * r + 2 / (n : ℝ)) * (n : ℝ) = L * x * r * (n : ℝ) + 2 := by
          field_simp [hn_pos.ne']
        linarith
    have hm_rat : Tendsto (fun n : ℕ ↦ (∫ k : ℤ, (k : ℝ) ∂(quantizeLaw Z_L round (S n))) / (n : ℝ))
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa using hinv_n.const_mul C₁)
      filter_upwards [hS_lim.eventually hC₁, eventually_ge_atTop 1] with n hn_bd hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      simp only [sub_zero, norm_div, Real.norm_eq_abs, abs_of_pos hn_pos, norm_one] at hn_bd ⊢
      simpa [div_eq_mul_inv] using div_le_div_of_nonneg_right hn_bd hn_pos.le
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add (hBn_rat.add hm_rat)).add
      (hinv_rn.div_const 4)
    simp only [add_zero, zero_div] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [hJ_mean hn]
    field_simp [hr₀.ne', hn_pos.ne']
  have hvar_rat : Tendsto (fun n : ℕ ↦
      (∫ z : ℝ, ((J n z : ℝ) - (B n : ℝ)) ^ 2 ∂Z_L) / (S n) ^ 2) atTop (𝓝 τ_sq) := by
    obtain ⟨C₂, hC₂⟩ := hsq_O.bound
    have hinv_S : Tendsto (fun n : ℕ ↦ 1 / S n) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hS_lim |>.congr fun _ ↦ inv_eq_one_div _
    have hrem : Tendsto (fun n : ℕ ↦
        ((∫ k : ℤ, ((k : ℝ) ^ 2) ∂(quantizeLaw Z_L round (S n))) - (S n) ^ 2 * τ_sq) / (S n) ^ 2)
        atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' ?_ (by simpa using hinv_S.const_mul C₂)
      filter_upwards [hS_lim.eventually hC₂, eventually_ge_atTop 1] with n hn_bd hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
      simp only [sub_zero, norm_div, norm_pow, Real.norm_eq_abs, abs_abs,
        abs_of_pos hSn_pos] at hn_bd ⊢
      refine (div_le_div_of_nonneg_right hn_bd (sq_nonneg (S n))).trans_eq ?_
      field_simp [hSn_pos.ne']
    have hsum := hrem.add (tendsto_const_nhds (x := τ_sq))
    rw [zero_add] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
    rw [hJ_var hn]
    field_simp [hSn_pos.ne']
    ring
  let f_seq : ℕ → ℝ := fun n ↦
    max ((shannonEntropy (Z_L.map (J n))).toReal - Real.log (S n) + Real.log x -
      Real.log (2 * Real.exp 1) -
      Real.log ((r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4) / (r * (n : ℝ)))) 0 /
    (x ^ 2 * ((∫ z : ℝ, ((J n z : ℝ) - (B n : ℝ)) ^ 2 ∂Z_L) / (S n) ^ 2))
  have hf_lim : Tendsto f_seq atTop
      (𝓝 (max (Real.log x + h_L - Real.log (2 * Real.exp 1) - Real.log (1 + L * x * r)) 0 /
        (x ^ 2 * τ_sq))) := by
    have hnum_in : Tendsto (fun n : ℕ ↦
        (shannonEntropy (Z_L.map (J n))).toReal - Real.log (S n) + Real.log x -
          Real.log (2 * Real.exp 1) -
          Real.log ((r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4) / (r * (n : ℝ))))
        atTop (𝓝 (Real.log x + h_L - Real.log (2 * Real.exp 1) - Real.log (1 + L * x * r))) := by
      have h1 := (((hH_lim.add_const (Real.log x)).sub_const (Real.log (2 * Real.exp 1))).sub
        ((Real.continuousAt_log (by positivity)).tendsto.comp hmean_rat))
      have hlim_eq : h_L + Real.log x - Real.log (2 * Real.exp 1) - Real.log (1 + L * x * r) =
          Real.log x + h_L - Real.log (2 * Real.exp 1) - Real.log (1 + L * x * r) := by ring
      rw [hlim_eq] at h1
      exact h1
    exact (hnum_in.max tendsto_const_nhds).div
      (tendsto_const_nhds.mul hvar_rat) (by positivity)
  have hereal_lim : Tendsto (fun n : ℕ ↦ ((f_seq n : ℝ) : EReal)) atTop
      (𝓝 ((max (Real.log x + h_L - Real.log (2 * Real.exp 1) - Real.log (1 + L * x * r)) 0 /
        (x ^ 2 * τ_sq) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hf_lim
  rw [← hereal_lim.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  have hev_var : ∀ᶠ n : ℕ in atTop,
      0 < ∫ z : ℝ, ((J n z : ℝ) - (B n : ℝ)) ^ 2 ∂Z_L := by
    filter_upwards [hvar_rat.eventually (eventually_gt_nhds (show τ_sq / 2 < τ_sq by linarith)),
      eventually_ge_atTop 1] with n hn_v hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
    exact (div_pos_iff_of_pos_right (sq_pos_of_pos hSn_pos)).mp (lt_trans (half_pos hτ_pos) hn_v)
  filter_upwards [eventually_ge_atTop 1, hev_var] with n hn hvar_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrn_pos : 0 < r * (n : ℝ) := mul_pos hr₀ hn_pos
  have hSn_pos : 0 < S n := mul_pos (mul_pos hx hr₀) hn_pos
  have hJ_meas : Measurable (J n) :=
    (measurable_from_top (f := fun k : ℤ ↦ min (Int.toNat ((B n : ℤ) + k)) (2 * B n))).comp
      (measurable_round.comp (measurable_const_mul (S n)))
  have hmc := many_count_lower_bound groupOf M hr₀ hutil hpriv hn Z_L (J n) hJ_meas
    ⟨Finset.range (2 * B n + 1),
      fun z ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))⟩
    (B n) hvar_n
  have hden_pos : 0 < r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4 := by
    have hJ_nn : 0 ≤ ∫ z : ℝ, (J n z : ℝ) ∂Z_L := integral_nonneg fun _ ↦ Nat.cast_nonneg _
    nlinarith
  have hlog_split :
      Real.log (2 * Real.exp 1 * (r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4)) =
      Real.log (2 * Real.exp 1) + Real.log (r * (n : ℝ)) +
        Real.log ((r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4) / (r * (n : ℝ))) := by
    rw [Real.log_div hden_pos.ne' hrn_pos.ne',
      Real.log_mul (by positivity) hden_pos.ne']
    ring
  have hlog_Sn : Real.log (S n) = Real.log x + Real.log (r * (n : ℝ)) := by
    dsimp only [S]; rw [mul_assoc, Real.log_mul hx.ne' hrn_pos.ne']
  have hf_eq : f_seq n = r ^ 2 * (n : ℝ) ^ 2 *
      (max ((shannonEntropy (Z_L.map (J n))).toReal -
        Real.log (2 * Real.exp 1 * (r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4))) 0 /
      (∫ z : ℝ, ((J n z : ℝ) - (B n : ℝ)) ^ 2 ∂Z_L)) := by
    dsimp only [f_seq]
    rw [hlog_split, hlog_Sn]
    have hnum_eq : (shannonEntropy (Z_L.map (J n))).toReal - (Real.log x + Real.log (r * (n : ℝ))) +
        Real.log x - Real.log (2 * Real.exp 1) -
        Real.log ((r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4) / (r * (n : ℝ))) =
        (shannonEntropy (Z_L.map (J n))).toReal -
          (Real.log (2 * Real.exp 1) + Real.log (r * (n : ℝ)) +
            Real.log ((r * ((n : ℝ) + ∫ z : ℝ, (J n z : ℝ) ∂Z_L) + 1 / 4) / (r * (n : ℝ)))) := by
      ring
    rw [hnum_eq]
    have hSn_sq : (S n) ^ 2 = x ^ 2 * (r ^ 2 * (n : ℝ) ^ 2) := by dsimp only [S]; ring
    rw [hSn_sq]
    field_simp [hx.ne', hr₀.ne', hn_pos.ne', hvar_n.ne']
  exact EReal.coe_le_coe_iff.mpr (hf_eq ▸ mul_le_mul_of_nonneg_left hmc (by positivity))

/-- **Small-$r$ truncated-Gaussian lower bound at fixed $L > 0$**: optimizing $x = 2 e^{3/2 - h_L}$
and letting $r \downarrow 0$ yields
$\liminf_{r \downarrow 0} \liminf_{n \to \infty} r^2 n^2 v_r(n) \ge
\frac{e^{2 h_L}}{8 e^3 \tau_L^2}$. -/
theorem truncatedGaussian_small_r_lower_bound {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : ℝ → Multiset U → Measure (Fin k → ℝ))
    [∀ r D, IsProbabilityMeasure (M r D)] {v : ℝ → ℕ → ℝ}
    (hadm : ∀ r : ℝ, 0 < r → r < 1 →
      SatisfiesPositiveUtility groupOf (M r) r ∧ IsGroupZCDP groupOf (M r) (v r))
    {L : ℝ} (hL : 0 < L) :
    ((Real.exp (2 * (diffEntropy (stdTruncatedNormal L)).toReal) /
      (8 * Real.exp 3 * variance id (stdTruncatedNormal L)) : ℝ) : EReal) ≤
      Filter.liminf (fun r : ℝ ↦
        Filter.liminf (fun n : ℕ ↦ ((r ^ 2 * (n : ℝ) ^ 2 * v r n : ℝ) : EReal)) Filter.atTop)
        (nhdsWithin 0 (Set.Ioi 0)) := by
  let Z_L := stdTruncatedNormal L
  let h_L : ℝ := (diffEntropy Z_L).toReal
  let τ_sq : ℝ := variance id Z_L
  have hτ_pos : 0 < τ_sq := stdTruncatedNormal_variance_pos hL
  let x_L : ℝ := 2 * Real.exp (3 / 2 - h_L)
  have hx_pos : 0 < x_L := by positivity
  let g : ℝ → ℝ := fun r ↦
    max (Real.log x_L + h_L - Real.log (2 * Real.exp 1) - Real.log (1 + L * x_L * r)) 0 /
      (x_L ^ 2 * τ_sq)
  have hg_cont : ContinuousAt g 0 := by
    have hlog_in : ContinuousAt (fun r : ℝ ↦ Real.log (1 + L * x_L * r)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    exact ((continuousAt_const.sub hlog_in).max continuousAt_const).div_const _
  have hg0 : g 0 = Real.exp (2 * h_L) / (8 * Real.exp 3 * τ_sq) := by
    dsimp only [g, x_L]
    rw [mul_zero, add_zero, Real.log_one, sub_zero,
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul two_ne_zero (Real.exp_pos 1).ne', Real.log_exp]
    have hnum : Real.log 2 + (3 / 2 - h_L) + h_L - (Real.log 2 + 1) = 1 / 2 := by ring
    rw [hnum, max_eq_left (by norm_num)]
    have hexp_sq : Real.exp (3 / 2 - h_L) ^ 2 = Real.exp 3 / Real.exp (2 * h_L) := by
      rw [sq, ← Real.exp_add, show 3 / 2 - h_L + (3 / 2 - h_L) = 3 - 2 * h_L by ring,
        Real.exp_sub]
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hexp_sq]
    field_simp [(Real.exp_pos (2 * h_L)).ne', hτ_pos.ne']
    ring
  have hereal_lim : Tendsto (fun r : ℝ ↦ ((g r : ℝ) : EReal)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((Real.exp (2 * h_L) / (8 * Real.exp 3 * τ_sq) : ℝ) : EReal)) := by
    rw [← hg0]
    exact (continuous_coe_real_ereal.tendsto _).comp (hg_cont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [← hereal_lim.liminf_eq]
  refine Filter.liminf_le_liminf ?_
  have hev : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with r hr0 hr1
    exact ⟨hr0, hr1⟩
  filter_upwards [hev] with r ⟨hr₀, hr₁⟩
  obtain ⟨hutil_r, hpriv_r⟩ := hadm r hr₀ hr₁
  exact truncatedGaussian_lower_bound_liminf groupOf (M r) hr₀ hr₁ hutil_r hpriv_r hL hx_pos

/-- **Small-$r$ lower-bound constant $\pi / (4 e^2)$**: for every admissible family of mechanisms
satisfying `SatisfiesPositiveUtility` at level $r \in (0, 1)$ and count-dependent group-wise zCDP
with budget $v_r$,
$\liminf_{r \downarrow 0} \liminf_{n \to \infty} r^2 n^2 v_r(n) \ge \frac{\pi}{4 e^2}$. -/
theorem small_r_lower_bound_constant {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) (M : ℝ → Multiset U → Measure (Fin k → ℝ))
    [∀ r D, IsProbabilityMeasure (M r D)] {v : ℝ → ℕ → ℝ}
    (hadm : ∀ r : ℝ, 0 < r → r < 1 →
      SatisfiesPositiveUtility groupOf (M r) r ∧ IsGroupZCDP groupOf (M r) (v r)) :
    ((Real.pi / (4 * Real.exp 2) : ℝ) : EReal) ≤
      Filter.liminf (fun r : ℝ ↦
        Filter.liminf (fun n : ℕ ↦ ((r ^ 2 * (n : ℝ) ^ 2 * v r n : ℝ) : EReal)) Filter.atTop)
        (nhdsWithin 0 (Set.Ioi 0)) := by
  let coeff : ℝ → ℝ := fun L ↦
    Real.exp (2 * (diffEntropy (stdTruncatedNormal L)).toReal) /
      (8 * Real.exp 3 * variance id (stdTruncatedNormal L))
  have hcoeff_lim : Tendsto coeff atTop (𝓝 (Real.pi / (4 * Real.exp 2))) := by
    have hnum : Tendsto (fun L : ℝ ↦ Real.exp (2 * (diffEntropy (stdTruncatedNormal L)).toReal))
        atTop (𝓝 (2 * Real.pi * Real.exp 1)) := by
      have h2 := tendsto_toReal_diffEntropy_stdTruncatedNormal.const_mul 2
      rw [show 2 * (Real.log (2 * Real.pi * Real.exp 1) / 2) =
          Real.log (2 * Real.pi * Real.exp 1) by ring] at h2
      simpa only [Function.comp_def, Real.exp_log (by positivity : 0 < 2 * Real.pi * Real.exp 1)]
        using Real.continuous_exp.continuousAt.tendsto.comp h2
    have hden : Tendsto (fun L : ℝ ↦ 8 * Real.exp 3 * variance id (stdTruncatedNormal L))
        atTop (𝓝 (8 * Real.exp 3 * 1)) :=
      tendsto_const_nhds.mul tendsto_variance_id_stdTruncatedNormal
    have hdiv := hnum.div hden (by positivity)
    have hlim_eq : 2 * Real.pi * Real.exp 1 / (8 * Real.exp 3 * 1) =
        Real.pi / (4 * Real.exp 2) := by
      have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [hexp3]
      field_simp [(Real.exp_pos 1).ne', (Real.exp_pos 2).ne']
      ring
    rw [hlim_eq] at hdiv
    exact hdiv
  have hereal_lim : Tendsto (fun L : ℝ ↦ ((coeff L : ℝ) : EReal)) atTop
      (𝓝 ((Real.pi / (4 * Real.exp 2) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hcoeff_lim
  refine le_of_tendsto_of_tendsto hereal_lim tendsto_const_nhds ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact truncatedGaussian_small_r_lower_bound groupOf M hadm hL

end TruncatedGaussianPrior

/-! ### Gaussian entropy--variance optimality for continuous limiting priors -/

section ContinuousPriorOptimality

/-- **Gaussian optimality of the continuous-prior factor**: for every square-integrable
probability measure $P$ on $\mathbb{R}$ with positive variance and finite real differential
entropy $h(P) = h$,
$\frac{e^{2 h(P)}}{8 e^3 \mathrm{Var}(P)} \le \frac{\pi}{4 e^2}$. -/
theorem continuousPriorFactor_le_pi_div_four_exp_sq {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) (hvar : 0 < variance id P) {h : ℝ} (hh : diffEntropy P = (h : EReal)) :
    Real.exp (2 * h) / (8 * Real.exp 3 * variance id P) ≤ Real.pi / (4 * Real.exp 2) := by
  have hmax := diffEntropy_le_of_variance_le h2 hvar le_rfl
  rw [hh, EReal.coe_le_coe_iff] at hmax
  have h2h : 2 * h ≤ Real.log (2 * Real.pi * Real.exp 1 * variance id P) := by linarith
  have hexp : Real.exp (2 * h) ≤ 2 * Real.pi * Real.exp 1 * variance id P := by
    calc Real.exp (2 * h) ≤ Real.exp (Real.log (2 * Real.pi * Real.exp 1 * variance id P)) :=
          Real.exp_le_exp.mpr h2h
      _ = 2 * Real.pi * Real.exp 1 * variance id P := Real.exp_log (by positivity)
  have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc Real.exp (2 * h) * (4 * Real.exp 2)
      ≤ (2 * Real.pi * Real.exp 1 * variance id P) * (4 * Real.exp 2) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = Real.pi * (8 * (Real.exp 1 * Real.exp 2) * variance id P) := by ring
    _ = Real.pi * (8 * Real.exp 3 * variance id P) := by rw [← hexp3]

/-- **Attainment by the standard Gaussian**: $\mathcal{N}(0, 1)$ attains the continuous-prior
constant $\pi / (4 e^2)$. -/
theorem continuousPriorFactor_gaussianReal_zero_one :
    Real.exp (2 * (diffEntropy (gaussianReal 0 1)).toReal) /
      (8 * Real.exp 3 * variance id (gaussianReal 0 1)) = Real.pi / (4 * Real.exp 2) := by
  rw [diffEntropy_gaussianReal 0 one_ne_zero, EReal.toReal_coe, variance_id_gaussianReal]
  simp only [NNReal.coe_one, mul_one]
  rw [show 2 * (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1)) =
      Real.log (2 * Real.pi * Real.exp 1) by ring,
    Real.exp_log (by positivity)]
  have hexp3 : Real.exp 3 = Real.exp 1 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  rw [hexp3]
  field_simp [(Real.exp_pos 1).ne', (Real.exp_pos 2).ne']
  ring

end ContinuousPriorOptimality

/-! ### Small-$r$ upper-bound limit $1 / \pi$ and constant sandwich -/

section SmallRUpperConstant

/-- **Small-argument asymptotic of the standard normal quantile**: as $u \downarrow 0$,
$\frac{\Phi^{-1}(1/2 + u)}{u} \to \sqrt{2\pi}$. -/
theorem tendsto_calibratedSigma_div_self_nhdsGT :
    Tendsto (fun u : ℝ ↦ (gaussianReal 0 1).quantile (1 / 2 + u) / u)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (Real.sqrt (2 * Real.pi))) := by
  let Φ : ℝ → ℝ := cdf (gaussianReal 0 1)
  let σ : ℝ → ℝ := fun u ↦ (gaussianReal 0 1).quantile (1 / 2 + u)
  have hderiv0 : HasDerivAt Φ (gaussianPDFReal 0 1 0) 0 :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero 0
  have hΦ0 : Φ 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hsl : Tendsto (fun x : ℝ ↦ (Φ x - Φ 0) / (x - 0)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (gaussianPDFReal 0 1 0)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hderiv0).congr fun x ↦ by
      simp [slope_def_field]).mono_left
      (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ne_of_gt hx)
  have hσ_pos : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < σ u := by
    have hev : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu0 hu1
      exact ⟨hu0, hu1⟩
    filter_upwards [hev] with u ⟨hu0, hu1⟩
    dsimp only [σ]
    rw [Measure.lt_quantile_iff _ (by linarith) (by linarith),
      TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    linarith
  have hσ_lim : Tendsto σ (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hσ_pos⟩
    have hcont : ContinuousWithinAt (gaussianReal 0 1).quantile (Set.Ioo 0 1) (1 / 2) :=
      (Measure.continuousOn_quantile _
        ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _))
        (1 / 2) ⟨by norm_num, by norm_num⟩
    have harg : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) + u) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin (1 / 2) (Set.Ioo 0 1)) := by
      rw [tendsto_nhdsWithin_iff]
      have hid_lim : Tendsto (fun u : ℝ ↦ u) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have harg0 : Tendsto (fun u : ℝ ↦ (1 / 2 : ℝ) + u) (nhdsWithin 0 (Set.Ioi 0))
          (𝓝 (1 / 2 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hid_lim
      refine ⟨harg0, ?_⟩
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu0 hu1
      rw [Set.mem_Ioi] at hu0
      rw [Set.mem_Iio] at hu1
      exact ⟨by linarith, by linarith⟩
    have hq0 : (gaussianReal 0 1).quantile (1 / 2) = 0 :=
      Measure.quantile_eq_of_cdf_eq _
        ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
        hΦ0 ⟨by norm_num, by norm_num⟩
    have hcomp_q := hcont.tendsto.comp harg
    rw [hq0] at hcomp_q
    exact hcomp_q
  have hquot_lim : Tendsto (fun u : ℝ ↦ u / σ u) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ((Real.sqrt (2 * Real.pi))⁻¹)) := by
    have hcomp := hsl.comp hσ_lim
    have hpdf0 : gaussianPDFReal 0 1 0 = (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [gaussianPDFReal_zero_one]; simp
    rw [hpdf0] at hcomp
    refine hcomp.congr' ?_
    have hev : ∀ᶠ u : ℝ in nhdsWithin 0 (Set.Ioi 0), u ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u hu0 hu1
      exact ⟨hu0, hu1⟩
    filter_upwards [hev] with u ⟨hu0, hu1⟩
    dsimp only [Function.comp_apply, σ]
    have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
      continuous_iff_continuousAt.mpr fun x ↦
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
    have hcdf_eq : Φ ((gaussianReal 0 1).quantile (1 / 2 + u)) = 1 / 2 + u :=
      Measure.cdf_quantile _ hcdf_cont (by linarith) (by linarith)
    rw [hcdf_eq, hΦ0]
    ring
  have hinv := hquot_lim.inv₀ (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [inv_inv] at hinv
  refine hinv.congr fun u ↦ ?_
  rw [inv_div]

/-- **Small-$r$ upper-bound limit $1 / \pi$**: under the diagonal parameterization
$r_0(r) = r(1 - r)$ and $c(r) = r$ for $0 < r < 1$, the shifted-log Gaussian mechanism
satisfies $\lim_{r \downarrow 0} \lim_{n \to \infty} r^2 n^2 v_r(n) = \frac{1}{\pi}$. -/
theorem tendsto_shiftedLogGaussian_diagonal_small_r :
    Tendsto (fun r : ℝ ↦ r ^ 2 * (1 / (2 * (calibratedSigma (r * (1 - r)) r) ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (1 / Real.pi)) := by
  let u : ℝ → ℝ := fun r ↦ r * (1 - r) / (2 * (1 + r))
  have hev_ioo : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), r ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with r hr0 hr1
    exact ⟨hr0, hr1⟩
  have hu_pos : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < u r := by
    filter_upwards [hev_ioo] with r ⟨hr0, hr1⟩
    dsimp only [u]
    have : 0 < 1 - r := sub_pos.mpr hr1
    positivity
  have hu_lim : Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hu_pos⟩
    have hcont : ContinuousAt u 0 := by
      dsimp only [u]; fun_prop (disch := norm_num)
    simpa [u] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hratio_u : Tendsto (fun r : ℝ ↦ r / u r) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 2) := by
    have hcont : ContinuousAt (fun r : ℝ ↦ 2 * (1 + r) / (1 - r)) 0 := by
      fun_prop (disch := norm_num)
    have h0 : (2 * (1 + (0 : ℝ)) / (1 - 0)) = 2 := by norm_num
    rw [← h0]
    refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev_ioo] with r ⟨hr0, hr1⟩
    dsimp only [u]
    have h1r : 1 - r ≠ 0 := (sub_pos.mpr hr1).ne'
    field_simp [hr0.ne', h1r]
  have hsig_u := tendsto_calibratedSigma_div_self_nhdsGT.comp hu_lim
  have hcomb :=
    ((hratio_u.div hsig_u (Real.sqrt_pos.mpr (by positivity)).ne').pow 2).div_const 2
  have hlim_val : (2 / Real.sqrt (2 * Real.pi)) ^ 2 / 2 = 1 / Real.pi := by
    rw [div_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 = 4 by norm_num]
    field_simp [Real.pi_ne_zero]; ring
  rw [hlim_val] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hev_ioo, hu_pos] with r ⟨hr0, hr1⟩ hur
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hσ_eq : (gaussianReal 0 1).quantile (1 / 2 + u r) = calibratedSigma (r * (1 - r)) r := rfl
  rw [hσ_eq]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hσ_pos : 0 < calibratedSigma (r * (1 - r)) r :=
    calibratedSigma_pos (mul_pos hr0 h1r) hr0 (by nlinarith [sq_pos_of_pos h1r])
  field_simp [hur.ne', hσ_pos.ne']

/-- **Constant-sandwich ratio bound**: the ratio $\frac{1 / \pi}{\pi / (4 e^2)} =
\frac{4 e^2}{\pi^2}$ between the upper and lower small-$r$ leading coefficients is strictly less
than $3$. -/
theorem constant_sandwich_ratio_lt_three :
    (1 / Real.pi) / (Real.pi / (4 * Real.exp 2)) < 3 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  have hident : (1 / Real.pi) / (Real.pi / (4 * Real.exp 2)) = (4 * Real.exp 2) / Real.pi ^ 2 := by
    field_simp [Real.pi_ne_zero]
  rw [hident, div_lt_iff₀ (sq_pos_of_pos Real.pi_pos), hexp2]
  nlinarith [Real.exp_pos 1]

end SmallRUpperConstant

/-! ### Main optimal group-size rate theorem (`thm:summary`) -/

section MainSummary

/-- **Theorem 1.1 (Optimal group-size rate)**:
1. For every fixed $0 < r < 1$, the repaired formulation (`SatisfiesRepairedUtility` and
   `IsGroupZCDP`) admits a mechanism with a finite nonincreasing budget $v(n) = \Theta_r(n^{-2})$.
2. Conversely, for every fixed $0 < r < 1$, every mechanism satisfying `SatisfiesPositiveUtility`
   at level $r$ and `IsGroupZCDP` with budget $v$ obeys
   $\liminf_{n \to \infty} n^2 v(n) \ge \frac{(1 - r)^6}{128 r^2 (1 + r)^2} > 0$.
3. At $r = 1$, the repaired formulation admits a data-independent release (`constHalfMechanism`)
   with $v \equiv 0$. -/
theorem optimal_group_size_rate_summary {U : Type*} [Nonempty U] {k : ℕ}
    (groupOf : U → Fin k) :
    (∀ {r : ℝ}, 0 < r → r < 1 →
      ∃ (M : Multiset U → Measure (Fin k → ℝ)) (_ : ∀ D, IsProbabilityMeasure (M D))
        (v : ℕ → ℝ),
        SatisfiesRepairedUtility groupOf M r ∧
        IsGroupZCDP groupOf M v ∧
        v =Θ[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) ∧
        ∃ c₀ : ℝ, 0 < c₀ ∧ Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * v n)
          Filter.atTop (nhds c₀)) ∧
    (∀ {r : ℝ}, 0 < r → r < 1 →
      ∀ (M : Multiset U → Measure (Fin k → ℝ)) [∀ D, IsProbabilityMeasure (M D)],
        SatisfiesPositiveUtility groupOf M r →
        ∀ {v : ℕ → ℝ}, IsGroupZCDP groupOf M v →
          0 < (1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2) ∧
          (((1 - r) ^ 6 / (128 * r ^ 2 * (1 + r) ^ 2) : ℝ) : EReal) ≤
            Filter.liminf (fun n : ℕ ↦ (((n : ℝ) ^ 2 * v n : ℝ) : EReal)) Filter.atTop) ∧
    (SatisfiesRepairedUtility groupOf (constHalfMechanism U k) 1 ∧
      IsGroupZCDP groupOf (constHalfMechanism U k) (fun _ ↦ 0)) := by
  refine ⟨fun {r} hr₀ hr₁ ↦ ?_, fun {r} hr₀ hr₁ M _ hutil {v} hpriv ↦ ?_,
    constHalfMechanism_satisfiesRepairedUtility groupOf, constHalfMechanism_isGroupZCDP groupOf⟩
  · let r₀ : ℝ := r / 2
    have hr₀_pos : 0 < r₀ := half_pos hr₀
    have hr₀r : r₀ < r := half_lt_self hr₀
    let σ : ℝ := calibratedSigma r₀ 1
    have hσ_pos : 0 < σ := calibratedSigma_pos hr₀_pos zero_lt_one (by linarith)
    let M := shiftedLogGaussianMechanism U k groupOf σ 1
    let v := shiftedLogGaussianBudget σ 1
    obtain ⟨hutil, hpriv, htend, hbigO⟩ :=
      shiftedLogGaussianMechanism_main groupOf hr₀_pos hr₀r hr₁.le zero_lt_one
    dsimp only [σ, v] at *
    have htheta : v =Θ[Filter.atTop] (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨C, hC⟩ := (htend.isBigO_one (F := ℝ)).bound
        refine Asymptotics.IsBigO.of_bound C ?_
        filter_upwards [hC, Filter.eventually_ge_atTop 1] with n hn_bd hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hv_nn : 0 ≤ shiftedLogGaussianBudget σ 1 n :=
          shiftedLogGaussianBudget_nonneg σ 1 n
        simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, abs_inv] at hn_bd ⊢
        rw [abs_of_nonneg hv_nn] at hn_bd ⊢
        calc shiftedLogGaussianBudget σ 1 n
            = ((n : ℝ) ^ 2 * shiftedLogGaussianBudget σ 1 n) / (n : ℝ) ^ 2 := by
                field_simp [hn_pos.ne']
          _ ≤ (C * |1|) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right hn_bd (sq_nonneg _)
          _ = C * ((n : ℝ) ^ 2)⁻¹ := by simp [div_eq_mul_inv]
      · refine Asymptotics.IsBigO.of_bound (4 * σ ^ 2) ?_
        have hlt_lim : 1 / (4 * σ ^ 2) < 1 / (2 * σ ^ 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_pos_of_pos hσ_pos]
        filter_upwards [htend.eventually (eventually_gt_nhds hlt_lim),
          Filter.eventually_ge_atTop 1] with n hn_gt hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hv_nn : 0 ≤ shiftedLogGaussianBudget σ 1 n :=
          shiftedLogGaussianBudget_nonneg σ 1 n
        simp only [Real.norm_eq_abs, abs_inv, abs_pow, Nat.abs_cast]
        rw [abs_of_nonneg hv_nn]
        have h1 : 1 / (4 * σ ^ 2) ≤ (n : ℝ) ^ 2 * shiftedLogGaussianBudget σ 1 n := by linarith
        have hv_pos : 0 < shiftedLogGaussianBudget σ 1 n := by
          by_contra hv0
          have hv_eq : shiftedLogGaussianBudget σ 1 n = 0 := le_antisymm (not_lt.mp hv0) hv_nn
          rw [hv_eq, mul_zero] at h1
          linarith [show (0 : ℝ) < 1 / (4 * σ ^ 2) by positivity]
        rw [inv_le_comm₀ (sq_pos_of_pos hn_pos) (by positivity)]
        calc (4 * σ ^ 2 * shiftedLogGaussianBudget σ 1 n)⁻¹
            = (1 / (4 * σ ^ 2)) / shiftedLogGaussianBudget σ 1 n := by field_simp
          _ ≤ ((n : ℝ) ^ 2 * shiftedLogGaussianBudget σ 1 n) /
              shiftedLogGaussianBudget σ 1 n := div_le_div_of_nonneg_right h1 hv_nn
          _ = (n : ℝ) ^ 2 := by field_simp [hv_pos.ne']
    exact ⟨M, inferInstance, v, hutil, hpriv, htheta, 1 / (2 * σ ^ 2), by positivity, htend⟩
  · have h1r : 0 < 1 - r := sub_pos.mpr hr₁
    exact ⟨by positivity, two_count_lower_bound_liminf groupOf M hr₀ hr₁ hutil hpriv⟩

end MainSummary

end Papers.arxiv_2607_14406
