module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamer Oraby, András Telcs, "Random walk in
   a non-homogeneous random environment on some random trees and the non-negative integers",
   arXiv:2609.30648, https://arxiv.org/abs/2609.30648. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Topology.Instances.EReal.Lemmas

import PaperLib.Analysis.SpecificLimits.StolzCesaro
import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import Papers.arxiv_2609_30648.AppendixLimits

/-!
# Kolmogorov's Strong Law and Non-Homogeneous Random Weight Environments

This module formalizes Kolmogorov's strong law of large numbers for mutually independent,
non-identically distributed square-integrable random variables together with the standing
non-homogeneous random weight environment carriers and Conditions A, A$'$, B, and B$'$ of Oraby
and Telcs (`arXiv:2609.30648v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2609.30648».ae_tendsto_sum_sub_integral_div_zero_of_iIndepFun`,
  `Papers.«arxiv-2609.30648».ae_tendsto_sum_range_succ_sub_integral_div_zero_of_iIndepFun`,
  `Papers.«arxiv-2609.30648».ae_tendsto_sum_Icc_sub_integral_div_zero_of_iIndepFun`,
  `Papers.«arxiv-2609.30648».ae_tendsto_sum_range_sub_integral_div_natCast_zero_of_iIndepFun`,
  `Papers.«arxiv-2609.30648».ae_tendsto_sum_Icc_sub_integral_div_natCast_zero_of_iIndepFun`,
  `Papers.«arxiv-2609.30648».ae_tendsto_sum_Icc_sub_integral_div_log_zero_of_iIndepFun`:
  Kolmogorov's strong law of large numbers for independent `L²` random variables.
* `Papers.«arxiv-2609.30648».tendsto_sum_div_log_zero_of_summable_div_log`: Kronecker
  $V_n = o(\log n)$ cumulative variance-proxy law.
* `Papers.«arxiv-2609.30648».envWeight`, `Papers.«arxiv-2609.30648».logIncrement`,
  `Papers.«arxiv-2609.30648».meanLogWeight`, `Papers.«arxiv-2609.30648».IsRandomWeightEnv`,
  `Papers.«arxiv-2609.30648».HasLogDrift`, `Papers.«arxiv-2609.30648».HasMeanInvRatio`,
  `Papers.«arxiv-2609.30648».HasMeanInvOutDegree`, `Papers.«arxiv-2609.30648».HasCondA`,
  `Papers.«arxiv-2609.30648».HasCondAPrime`, `Papers.«arxiv-2609.30648».HasCondB`,
  `Papers.«arxiv-2609.30648».HasCondBPrime`: standing environment carriers and Conditions A–B$'$.

## Source correspondence

Corresponds to `main__1_.tex` (`arXiv:2609.30648v1`):
* Section 1 (Introduction, lines 97–115): environment model, Conditions A and A$'$, and Kronecker
  variance-proxy limit $V_n = o(\log n)$.
* Section 2 (lines 165–206, 405): `HasMeanInvRatio`, `HasMeanInvOutDegree`, Conditions B and B$'$.
-/

public section

namespace Papers.arxiv_2609_30648

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Kolmogorov's strong law of large numbers for independent `L²` sequences -/

section KolmogorovSLLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma tendsto_sum_range_div_zero_of_tendsto_sum_div {x b : ℕ → ℝ} {S : ℝ}
    (hb_pos : ∀ k, 0 < b k) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hx : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range n, x k) / b n) atTop (𝓝 0) := by
  refine (Filter.tendsto_inv_smul_sum_kronecker hb_pos hb_mono hb_top hx).congr fun n ↦ ?_
  simp only [smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(hb_pos k).ne']

private lemma tendsto_sum_range_succ_div_zero_of_tendsto_sum_div {x b : ℕ → ℝ} {S : ℝ}
    (hb_pos : ∀ k, 0 < b k) (hb_mono : Monotone b) (hb_top : Tendsto b atTop atTop)
    (hx : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, x k / b k) atTop (𝓝 S)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range (n + 1), x k) / b n) atTop (𝓝 0) := by
  have h0 := tendsto_sum_range_div_zero_of_tendsto_sum_div hb_pos hb_mono hb_top hx
  have hterm : Tendsto (fun n ↦ x n / b n) atTop (𝓝 0) := by
    have hsub := ((tendsto_add_atTop_iff_nat 1).mpr hx).sub hx
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦ by simp [Finset.sum_range_succ]
  have hadd := h0.add hterm
  rw [zero_add] at hadd
  exact hadd.congr fun n ↦ by rw [Finset.sum_range_succ, add_div]

private lemma ae_exists_tendsto_sum_range_sub_integral_div_of_iIndepFun
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hLp : ∀ k, MemLp (X k) 2 P) (hind : iIndepFun X P)
    (hsum : Summable (fun k : ℕ ↦ variance (X k) P / (b k) ^ 2)) :
    ∀ᵐ ω ∂P, ∃ S : ℝ,
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (X k ω - ∫ ω', X k ω' ∂P) / b k)
        atTop (𝓝 S) := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun k ω ↦ ((X k ω - ∫ ω', X k ω' ∂P) / b k) • e
  have hY_ind : iIndepFun Y P :=
    hind.comp (fun k x ↦ ((x - ∫ ω', X k ω' ∂P) / b k) • e) fun _ ↦ by fun_prop
  have hY_Lp : ∀ k, MemLp (Y k) 2 P := fun k ↦ by
    have hsub : MemLp (fun ω ↦ X k ω - ∫ ω', X k ω' ∂P) 2 P :=
      MeasureTheory.MemLp.sub (hLp k) (memLp_const _)
    have hdiv : MemLp (fun ω ↦ (X k ω - ∫ ω', X k ω' ∂P) / b k) 2 P :=
      (hsub.const_mul (b k)⁻¹).ae_eq (Filter.Eventually.of_forall fun _ ↦ (div_eq_inv_mul _ _).symm)
    exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) e).comp_memLp' hdiv
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    have hint : Integrable (X k) P := (hLp k).integrable one_le_two
    simp [Y, integral_smul_const, integral_div, integral_sub hint (integrable_const _)]
  have hY_sq : ∀ k, (∫ ω, ‖Y k ω‖ ^ 2 ∂P) = variance (X k) P / (b k) ^ 2 := fun k ↦ by
    have hpt : (fun ω ↦ ‖Y k ω‖ ^ 2) = fun ω ↦ (X k ω - ∫ ω', X k ω' ∂P) ^ 2 / (b k) ^ 2 := by
      ext ω; rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, sq_abs, div_pow]
    rw [hpt, integral_div, variance_eq_integral (hLp k).aemeasurable]
  have hY_sum : Summable (fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂P) := by simpa only [hY_sq] using hsum
  let π : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hπe : π e = 1 := by simp [π, e]
  filter_upwards [ae_exists_tendsto_sum_range_of_summable_norm_sq hY_ind hY_Lp hY_mean hY_sum]
    with ω ⟨S, hS⟩
  exact ⟨π S, ((π.continuous.tendsto S).comp hS).congr fun N ↦ by simp [Y, map_sum, map_smul, hπe]⟩

/-- **Kolmogorov's strong law of large numbers** (exclusive `Finset.range n` form) for mutually
independent, non-identically distributed `L²` random variables with normalizing sequence `b_n`. -/
theorem ae_tendsto_sum_sub_integral_div_zero_of_iIndepFun
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hLp : ∀ k, MemLp (X k) 2 P) (hind : iIndepFun X P)
    (hb_mono : Monotone b) (hb_pos : ∀ n, 0 < b n) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ variance (X k) P / (b k) ^ 2)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) / b n)
        atTop (𝓝 0) := by
  filter_upwards [ae_exists_tendsto_sum_range_sub_integral_div_of_iIndepFun hLp hind hsum]
    with ω ⟨S, hS⟩
  exact tendsto_sum_range_div_zero_of_tendsto_sum_div hb_pos hb_mono hb_top hS

/-- **Kolmogorov's strong law of large numbers** (inclusive `Finset.range (n + 1)` form) for
mutually independent, non-identically distributed `L²` random variables. -/
theorem ae_tendsto_sum_range_succ_sub_integral_div_zero_of_iIndepFun
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hLp : ∀ k, MemLp (X k) 2 P) (hind : iIndepFun X P)
    (hb_mono : Monotone b) (hb_pos : ∀ n, 0 < b n) (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ variance (X k) P / (b k) ^ 2)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), (X k ω - ∫ ω', X k ω' ∂P)) / b n)
        atTop (𝓝 0) := by
  filter_upwards [ae_exists_tendsto_sum_range_sub_integral_div_of_iIndepFun hLp hind hsum]
    with ω ⟨S, hS⟩
  exact tendsto_sum_range_succ_div_zero_of_tendsto_sum_div hb_pos hb_mono hb_top hS

private lemma sum_range_succ_shift_one {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), f (k + 1) = ∑ k ∈ Finset.Icc 1 (m + 1), f k := by
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
      by simp only [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_one_add_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 2), f k = f 1 + ∑ k ∈ Finset.range (m + 1), f (k + 2) := by
  have hsplit : Finset.Icc 1 (m + 2) = insert 1 (Finset.Icc 2 (m + 2)) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  congr 1; symm
  refine Finset.sum_bij (fun k _ ↦ k + 2)
    (fun k hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 2, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
      by simp only [Finset.mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

/-- **Kolmogorov's strong law of large numbers** (1-indexed `Finset.Icc 1 n` form). -/
theorem ae_tendsto_sum_Icc_sub_integral_div_zero_of_iIndepFun
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ} (hLp : ∀ k ≥ 1, MemLp (X k) 2 P)
    (hind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1) P)
    (hb_mono : Monotone (fun n ↦ b (n + 1))) (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hb_top : Tendsto b atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ variance (X (k + 1)) P / (b (k + 1)) ^ 2)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (X k ω - ∫ ω', X k ω' ∂P)) / b n)
        atTop (𝓝 0) := by
  let g : ℕ → {k : ℕ // 1 ≤ k} := fun k ↦ ⟨k + 1, by omega⟩
  have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using Subtype.ext_iff.mp h
  have hae := ae_tendsto_sum_range_succ_sub_integral_div_zero_of_iIndepFun
    (fun k ↦ hLp (k + 1) (by omega)) (hind.precomp hg) hb_mono
    (fun k ↦ hb_pos (k + 1) (by omega)) ((tendsto_add_atTop_iff_nat 1).mpr hb_top) hsum
  filter_upwards [hae] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).mp <| hω.congr fun m ↦ by
    rw [sum_range_succ_shift_one (fun k ↦ X k ω - ∫ ω', X k ω' ∂P) m]

/-- **Kolmogorov's strong law** (`b_n = n`, 0-indexed `Finset.range n` specialization). -/
theorem ae_tendsto_sum_range_sub_integral_div_natCast_zero_of_iIndepFun
    {X : ℕ → Ω → ℝ} (hLp : ∀ k, MemLp (X k) 2 P) (hind : iIndepFun X P)
    (hsum : Summable (fun k : ℕ ↦ variance (X k) P / ((k : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, (X k ω - ∫ ω', X k ω' ∂P)) / (n : ℝ))
        atTop (𝓝 0) := by
  have hb_mono : Monotone (fun k : ℕ ↦ (k : ℝ) + 1) := fun i j hij ↦ by
    dsimp only; exact_mod_cast Nat.add_le_add_right hij 1
  have hb_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  filter_upwards [ae_tendsto_sum_range_succ_sub_integral_div_zero_of_iIndepFun hLp hind
    hb_mono (fun _ ↦ by positivity) hb_top hsum] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).mp <| hω.congr fun _ ↦ by push_cast; rfl

/-- **Kolmogorov's strong law** (`b_n = n`, 1-indexed `Finset.Icc 1 n` specialization). -/
theorem ae_tendsto_sum_Icc_sub_integral_div_natCast_zero_of_iIndepFun
    {X : ℕ → Ω → ℝ} (hLp : ∀ k ≥ 1, MemLp (X k) 2 P)
    (hind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1) P)
    (hsum : Summable (fun k : ℕ ↦ variance (X (k + 1)) P / ((k : ℝ) + 1) ^ 2)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (X k ω - ∫ ω', X k ω' ∂P)) / (n : ℝ))
        atTop (𝓝 0) :=
  ae_tendsto_sum_Icc_sub_integral_div_zero_of_iIndepFun hLp hind
    (fun i j hij ↦ by dsimp only; exact_mod_cast Nat.add_le_add_right hij 1)
    (fun _ hn ↦ by exact_mod_cast hn) tendsto_natCast_atTop_atTop
    (hsum.congr fun _ ↦ by push_cast; rfl)

/-- **Kolmogorov's logarithmic strong law** (`b_n = log n`, 1-indexed `Finset.Icc 1 n`
specialization). -/
theorem ae_tendsto_sum_Icc_sub_integral_div_log_zero_of_iIndepFun
    {X : ℕ → Ω → ℝ} (hLp : ∀ k ≥ 1, MemLp (X k) 2 P)
    (hind : iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ X i.1) P)
    (hsum : Summable (fun k : ℕ ↦ variance (X (k + 2)) P / (Real.log (k + 2)) ^ 2)) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, (X k ω - ∫ ω', X k ω' ∂P)) / Real.log n)
        atTop (𝓝 0) := by
  let g : ℕ → {k : ℕ // 1 ≤ k} := fun k ↦ ⟨k + 2, by omega⟩
  have hg : Function.Injective g := fun _ _ h ↦ by simpa [g] using Subtype.ext_iff.mp h
  have hb_mono : Monotone (fun k : ℕ ↦ Real.log ((k + 2 : ℕ) : ℝ)) := fun i j hij ↦
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hb_pos : ∀ k : ℕ, 0 < Real.log ((k + 2 : ℕ) : ℝ) := fun k ↦
    Real.log_pos (by exact_mod_cast (show 1 < k + 2 by omega))
  have hb_top : Tendsto (fun k : ℕ ↦ Real.log ((k + 2 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_add_atTop_iff_nat 2).mpr tendsto_natCast_atTop_atTop)
  have hsum' : Summable (fun k : ℕ ↦
      variance (X (k + 2)) P / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) :=
    hsum.congr fun _ ↦ by push_cast; rfl
  filter_upwards [ae_tendsto_sum_range_succ_sub_integral_div_zero_of_iIndepFun
    (fun k ↦ hLp (k + 2) (by omega)) (hind.precomp hg) hb_mono hb_pos hb_top hsum'] with ω hω
  refine (tendsto_add_atTop_iff_nat 2).mp ?_
  have h1 : Tendsto (fun m : ℕ ↦ (X 1 ω - ∫ ω', X 1 ω' ∂P) / Real.log ((m + 2 : ℕ) : ℝ))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hb_top.inv_tendsto_atTop.const_mul (X 1 ω - ∫ ω', X 1 ω' ∂P)
  have hadd := h1.add hω
  rw [add_zero] at hadd
  exact hadd.congr fun m ↦ by
    rw [← add_div, ← sum_Icc_one_add_two (fun k ↦ X k ω - ∫ ω', X k ω' ∂P) m]

end KolmogorovSLLN

/-! ### 2. Canonical non-homogeneous random weight environment and Conditions A, A$'$, B, B$'$ -/

section EnvironmentDefs

variable {Ω_d Ω_w : Type*} [MeasurableSpace Ω_d] [MeasurableSpace Ω_w]

/-- Cumulative environment weight `w_n(ω) = ∏_{i=1}^n r_i(ω)` at level `n : ℕ` (`w_0 = 1`). -/
def envWeight {Ω_w : Type*} (r : ℕ → Ω_w → ℝ) (n : ℕ) (ω : Ω_w) : ℝ :=
  ∏ i ∈ Finset.Icc 1 n, r i ω

/-- Definitional formula for `envWeight`. -/
theorem envWeight_def {Ω_w : Type*} (r : ℕ → Ω_w → ℝ) (n : ℕ) (ω : Ω_w) :
    envWeight r n ω = ∏ i ∈ Finset.Icc 1 n, r i ω := by rfl

/-- Pointwise evaluation of `envWeight` as a finite product. -/
theorem envWeight_apply {Ω_w : Type*} (r : ℕ → Ω_w → ℝ) (n : ℕ) (ω : Ω_w) :
    envWeight r n ω = ∏ i ∈ Finset.Icc 1 n, r i ω := by rfl

/-- At the root level `n = 0`, the cumulative environment weight is identically `1`. -/
@[simp, grind =]
theorem envWeight_zero {Ω_w : Type*} (r : ℕ → Ω_w → ℝ) (ω : Ω_w) :
    envWeight r 0 ω = 1 := by simp [envWeight]

/-- Multiplicative step recurrence `w_{n+1} = w_n * r_{n+1}` for `envWeight`. -/
@[simp, grind =]
theorem envWeight_succ {Ω_w : Type*} (r : ℕ → Ω_w → ℝ) (n : ℕ) (ω : Ω_w) :
    envWeight r (n + 1) ω = envWeight r n ω * r (n + 1) ω := by
  rw [envWeight_def, envWeight_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp), mul_comm]

/-- At level `1`, `envWeight r 1 ω = r 1 ω`. -/
theorem envWeight_one {Ω_w : Type*} (r : ℕ → Ω_w → ℝ) (ω : Ω_w) :
    envWeight r 1 ω = r 1 ω := by simp

/-- In the homogeneous unit environment `r ≡ 1`, `envWeight` is identically `1`. -/
@[simp, grind =]
theorem envWeight_const_one {Ω_w : Type*} (n : ℕ) (ω : Ω_w) :
    envWeight (fun _ _ ↦ (1 : ℝ)) n ω = 1 := by simp [envWeight]

/-- Pointwise positivity of `envWeight r n ω` when `r i ω > 0` for `1 ≤ i ≤ n`. -/
theorem envWeight_pos {Ω_w : Type*} {r : ℕ → Ω_w → ℝ} {n : ℕ} {ω : Ω_w}
    (hr : ∀ i ∈ Finset.Icc 1 n, 0 < r i ω) : 0 < envWeight r n ω :=
  Finset.prod_pos hr

/-- Pointwise nonnegativity of `envWeight r n ω` when `r i ω ≥ 0` for `1 ≤ i ≤ n`. -/
theorem envWeight_nonneg {Ω_w : Type*} {r : ℕ → Ω_w → ℝ} {n : ℕ} {ω : Ω_w}
    (hr : ∀ i ∈ Finset.Icc 1 n, 0 ≤ r i ω) : 0 ≤ envWeight r n ω :=
  Finset.prod_nonneg hr

/-- Measurability of `envWeight r n` from measurability of the ratios `r 1, …, r n`. -/
theorem measurable_envWeight {r : ℕ → Ω_w → ℝ} {n : ℕ}
    (hr : ∀ i ∈ Finset.Icc 1 n, Measurable (r i)) : Measurable (envWeight r n) := by
  change Measurable (fun ω ↦ ∏ i ∈ Finset.Icc 1 n, r i ω)
  exact Finset.measurable_prod (Finset.Icc 1 n) hr

/-- Ratio identity `w_n / w_m = ∏_{i = m + 1}^n r_i` when `m ≤ n` and `w_m ≠ 0`. -/
theorem envWeight_div_envWeight_of_le {Ω_w : Type*} {r : ℕ → Ω_w → ℝ} {m n : ℕ} {ω : Ω_w}
    (hmn : m ≤ n) (hr : ∀ i ∈ Finset.Icc 1 m, r i ω ≠ 0) :
    envWeight r n ω / envWeight r m ω = ∏ i ∈ Finset.Icc (m + 1) n, r i ω := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Icc (m + 1) n := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) n) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; simp only [Finset.mem_Icc] at hi1 hi2; omega
  have hne : (∏ i ∈ Finset.Icc 1 m, r i ω) ≠ 0 := Finset.prod_ne_zero_iff.mpr hr
  rw [envWeight_def, envWeight_def, hunion, Finset.prod_union hdisj, mul_div_cancel_left₀ _ hne]

/-- Inverse-ratio identity `w_m / w_n = ∏_{i = m + 1}^n (r_i)⁻¹` when `m ≤ n` and `r_i ≠ 0`. -/
theorem envWeight_div_envWeight_eq_prod_inv {Ω_w : Type*} {r : ℕ → Ω_w → ℝ} {m n : ℕ} {ω : Ω_w}
    (hmn : m ≤ n) (hr : ∀ i ∈ Finset.Icc 1 n, r i ω ≠ 0) :
    envWeight r m ω / envWeight r n ω = ∏ i ∈ Finset.Icc (m + 1) n, (r i ω)⁻¹ := by
  have hr_m : ∀ i ∈ Finset.Icc 1 m, r i ω ≠ 0 := fun i hi ↦
    hr i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hmn⟩)
  rw [← inv_div, envWeight_div_envWeight_of_le hmn hr_m, Finset.prod_inv_distrib]

/-- Pointwise logarithm identity `log(w_n) = ∑_{i=1}^n log(r_i)` when `r_i > 0` for `1 ≤ i ≤ n`. -/
theorem log_envWeight {Ω_w : Type*} {r : ℕ → Ω_w → ℝ} {n : ℕ} {ω : Ω_w}
    (hr : ∀ i ∈ Finset.Icc 1 n, 0 < r i ω) :
    Real.log (envWeight r n ω) = ∑ i ∈ Finset.Icc 1 n, Real.log (r i ω) := by
  rw [envWeight_def, Real.log_prod fun i hi ↦ (hr i hi).ne']

/-- Centered logarithmic weight increment `ξ_n(ω) = log(r_n(ω)) - E_Q[log(r_n)]`. -/
noncomputable def logIncrement (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) (ω : Ω_w) : ℝ :=
  Real.log (r n ω) - ∫ ω', Real.log (r n ω') ∂Q

/-- Definitional formula for `logIncrement`. -/
theorem logIncrement_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) :
    logIncrement Q r n = fun ω ↦ Real.log (r n ω) - ∫ ω', Real.log (r n ω') ∂Q := by rfl

/-- Pointwise evaluation of `logIncrement`. -/
@[simp, grind =]
theorem logIncrement_apply (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) (ω : Ω_w) :
    logIncrement Q r n ω = Real.log (r n ω) - ∫ ω', Real.log (r n ω') ∂Q := by rfl

/-- Under a probability measure `Q`, every integrable log-ratio has mean-zero `logIncrement`. -/
theorem integral_logIncrement_eq_zero {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {n : ℕ} (hint : Integrable (fun ω ↦ Real.log (r n ω)) Q) :
    ∫ ω, logIncrement Q r n ω ∂Q = 0 := by
  simp [integral_sub hint (integrable_const _)]

/-- Variance invariance under centering: `Var(logIncrement Q r n) = Var(log(r n))`. -/
theorem variance_logIncrement {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {n : ℕ} (hm : AEMeasurable (r n) Q) :
    variance (logIncrement Q r n) Q = variance (fun ω ↦ Real.log (r n ω)) Q := by
  have hlog : AEStronglyMeasurable (fun ω ↦ Real.log (r n ω)) Q :=
    (Real.measurable_log.comp_aemeasurable hm).aestronglyMeasurable
  simpa [logIncrement_def, sub_eq_add_neg] using
    variance_add_const hlog (-∫ ω', Real.log (r n ω') ∂Q)

/-- Cumulative mean log-weight `m_n = ∑_{i=1}^n E_Q[log(r_i)]` (`m_0 = 0`). -/
noncomputable def meanLogWeight (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∫ ω, Real.log (r i ω) ∂Q

/-- Definitional formula for `meanLogWeight`. -/
theorem meanLogWeight_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) :
    meanLogWeight Q r n = ∑ i ∈ Finset.Icc 1 n, ∫ ω, Real.log (r i ω) ∂Q := by rfl

/-- Sum representation of `meanLogWeight`. -/
theorem meanLogWeight_apply (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) :
    meanLogWeight Q r n = ∑ i ∈ Finset.Icc 1 n, ∫ ω, Real.log (r i ω) ∂Q := by rfl

/-- At `n = 0`, `meanLogWeight` vanishes. -/
@[simp, grind =]
theorem meanLogWeight_zero (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) : meanLogWeight Q r 0 = 0 := by
  simp [meanLogWeight]

/-- One-step recurrence `m_{n+1} = m_n + E_Q[log(r_{n+1})]` for `meanLogWeight`. -/
@[simp, grind =]
theorem meanLogWeight_succ (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (n : ℕ) :
    meanLogWeight Q r (n + 1) = meanLogWeight Q r n + ∫ ω, Real.log (r (n + 1) ω) ∂Q := by
  rw [meanLogWeight_def, meanLogWeight_def]
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Standing environment predicate for a non-homogeneous random weight environment `(Q, r)`:
each ratio `r_n` (`n ≥ 1`) is measurable, `{r_n : n ≥ 1}` is mutually independent under `Q`, and
`r_n > 0` `Q`-almost surely for every `n ≥ 1`. -/
def IsRandomWeightEnv (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) : Prop :=
  (∀ n ≥ 1, Measurable (r n)) ∧
    iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ r i.1) Q ∧
    (∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 < r n ω)

/-- Definitional unfolding of `IsRandomWeightEnv`. -/
theorem isRandomWeightEnv_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) :
    IsRandomWeightEnv Q r = ((∀ n ≥ 1, Measurable (r n)) ∧
      iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ r i.1) Q ∧ (∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 < r n ω)) := by rfl

/-- Characterization of `IsRandomWeightEnv`. -/
@[simp, grind =]
theorem isRandomWeightEnv_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} :
    IsRandomWeightEnv Q r ↔ (∀ n ≥ 1, Measurable (r n)) ∧
      iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ r i.1) Q ∧ (∀ n ≥ 1, ∀ᵐ ω ∂Q, 0 < r n ω) := Iff.rfl

namespace IsRandomWeightEnv

variable {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}

/-- Measurability of `r n` for `n ≥ 1`. -/
theorem measurable (h : IsRandomWeightEnv Q r) {n : ℕ} (hn : 1 ≤ n) : Measurable (r n) := h.1 n hn

/-- Mutual independence of `(r n)_{n ≥ 1}` under `Q`. -/
theorem iIndepFun (h : IsRandomWeightEnv Q r) :
    ProbabilityTheory.iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ r i.1) Q := h.2.1

/-- Almost-sure positivity of `r n` for `n ≥ 1`. -/
theorem ae_pos (h : IsRandomWeightEnv Q r) {n : ℕ} (hn : 1 ≤ n) : ∀ᵐ ω ∂Q, 0 < r n ω := h.2.2 n hn

/-- Simultaneous almost-sure positivity of `r n ω` across all `n ≥ 1`. -/
theorem ae_forall_pos (h : IsRandomWeightEnv Q r) : ∀ᵐ ω ∂Q, ∀ n ≥ 1, 0 < r n ω := by
  rw [ae_all_iff]; intro n
  by_cases hn : 1 ≤ n
  · exact (h.ae_pos hn).mono fun _ hpos _ ↦ hpos
  · exact Filter.Eventually.of_forall fun _ hge ↦ absurd hge hn

/-- Simultaneous almost-sure positivity of `envWeight r n ω` across all `n : ℕ`. -/
theorem ae_envWeight_pos (h : IsRandomWeightEnv Q r) : ∀ᵐ ω ∂Q, ∀ n, 0 < envWeight r n ω := by
  filter_upwards [h.ae_forall_pos] with ω hω n
  exact envWeight_pos fun i hi ↦ hω i (Finset.mem_Icc.mp hi).1

/-- Measurability of `envWeight r n` for every `n : ℕ`. -/
theorem measurable_envWeight (h : IsRandomWeightEnv Q r) (n : ℕ) :
    Measurable (Papers.arxiv_2609_30648.envWeight r n) :=
  Papers.arxiv_2609_30648.measurable_envWeight fun _ hi ↦
    h.measurable (Finset.mem_Icc.mp hi).1

/-- Measurability of `logIncrement Q r n` for `n ≥ 1`. -/
theorem measurable_logIncrement (h : IsRandomWeightEnv Q r) {n : ℕ} (hn : 1 ≤ n) :
    Measurable (logIncrement Q r n) :=
  (Real.measurable_log.comp (h.measurable hn)).sub_const _

/-- Mutual independence of `(log (r n))_{n ≥ 1}` under `Q`. -/
theorem iIndepFun_log (h : IsRandomWeightEnv Q r) :
    ProbabilityTheory.iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ fun ω ↦ Real.log (r i.1 ω)) Q :=
  h.iIndepFun.comp (fun _ ↦ Real.log) fun _ ↦ Real.measurable_log

/-- Mutual independence of `(logIncrement Q r n)_{n ≥ 1}` under `Q`. -/
theorem iIndepFun_logIncrement (h : IsRandomWeightEnv Q r) :
    ProbabilityTheory.iIndepFun (fun i : {k : ℕ // 1 ≤ k} ↦ logIncrement Q r i.1) Q :=
  h.iIndepFun.comp (fun i x ↦ Real.log x - ∫ ω', Real.log (r i.1 ω') ∂Q) fun _ ↦
    Real.measurable_log.sub_const _

/-- Almost-sure additive decomposition `log(w_n) = ∑_{i=1}^n log(r_i)` for all `n : ℕ`. -/
theorem ae_log_envWeight_eq_sum (h : IsRandomWeightEnv Q r) :
    ∀ᵐ ω ∂Q, ∀ n, Real.log (envWeight r n ω) = ∑ i ∈ Finset.Icc 1 n, Real.log (r i ω) := by
  filter_upwards [h.ae_forall_pos] with ω hω n
  exact log_envWeight fun i hi ↦ hω i (Finset.mem_Icc.mp hi).1

/-- Almost-sure centered decomposition `log(w_n) - m_n = ∑_{i=1}^n ξ_i` for all `n : ℕ`. -/
theorem ae_log_envWeight_sub_meanLogWeight (h : IsRandomWeightEnv Q r) :
    ∀ᵐ ω ∂Q, ∀ n,
      Real.log (envWeight r n ω) - meanLogWeight Q r n =
        ∑ i ∈ Finset.Icc 1 n, logIncrement Q r i ω := by
  filter_upwards [h.ae_log_envWeight_eq_sum] with ω hω n
  rw [hω n, meanLogWeight_def, ← Finset.sum_sub_distrib]; rfl

/-- Under `IsRandomWeightEnv Q r`, if `log(r_i)` is `Q`-integrable for `1 ≤ i ≤ n`, then
`E_Q[log(w_n)] = m_n`. -/
theorem integral_log_envWeight (h : IsRandomWeightEnv Q r) {n : ℕ}
    (hint : ∀ i ∈ Finset.Icc 1 n, Integrable (fun ω ↦ Real.log (r i ω)) Q) :
    ∫ ω, Real.log (envWeight r n ω) ∂Q = meanLogWeight Q r n := by
  have hae : (fun ω ↦ Real.log (envWeight r n ω)) =ᵐ[Q]
      fun ω ↦ ∑ i ∈ Finset.Icc 1 n, Real.log (r i ω) := by
    filter_upwards [h.ae_log_envWeight_eq_sum] with ω hω using hω n
  rw [integral_congr_ae hae, integral_finsetSum _ hint, meanLogWeight_def]

end IsRandomWeightEnv

/-- Product-space constructor for `IsRandomWeightEnv`: coordinate maps on `Measure.infinitePi μ`
for positive marginal probability measures `μ n`. -/
theorem isRandomWeightEnv_infinitePi (μ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (μ n)]
    (hpos : ∀ n ≥ 1, ∀ᵐ x ∂(μ n), 0 < x) :
    IsRandomWeightEnv (Measure.infinitePi μ) (fun n ω ↦ ω n) := by
  refine ⟨fun n _ ↦ measurable_pi_apply n, ?_, fun n hn ↦ ?_⟩
  · exact (iIndepFun_infinitePi (P := μ) (X := fun _ x ↦ x)
      fun _ ↦ measurable_id).precomp Subtype.val_injective
  · have hmp := measurePreserving_eval_infinitePi μ n
    exact ae_of_ae_map (measurable_pi_apply n).aemeasurable
      (by simpa [hmp.map_eq] using hpos n hn)

/-- Logarithmic drift condition `α = lim_{n → ∞} n E_Q[log(r_n)] ∈ EReal`. -/
def HasLogDrift (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (α : EReal) : Prop :=
  (∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
    Tendsto (fun n : ℕ ↦ (((n : ℝ) * ∫ ω, Real.log (r n ω) ∂Q : ℝ) : EReal)) atTop (𝓝 α)

/-- Definitional unfolding of `HasLogDrift`. -/
theorem hasLogDrift_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (α : EReal) :
    HasLogDrift Q r α = ((∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
      Tendsto (fun n : ℕ ↦ (((n : ℝ) * ∫ ω, Real.log (r n ω) ∂Q : ℝ) : EReal))
        atTop (𝓝 α)) := by rfl

/-- Characterization of `HasLogDrift`. -/
@[simp, grind =]
theorem hasLogDrift_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {α : EReal} :
    HasLogDrift Q r α ↔ (∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
      Tendsto (fun n : ℕ ↦ (((n : ℝ) * ∫ ω, Real.log (r n ω) ∂Q : ℝ) : EReal))
        atTop (𝓝 α) := Iff.rfl

/-- Logarithmic Cesàro transfer: under `HasLogDrift Q r α`, `m_n / log n → α` in `EReal`. -/
theorem HasLogDrift.tendsto_meanLogWeight_div_log {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {α : EReal}
    (h : HasLogDrift Q r α) :
    Tendsto (fun n : ℕ ↦ ((meanLogWeight Q r n / Real.log n : ℝ) : EReal)) atTop (𝓝 α) := by
  simpa only [meanLogWeight_def] using tendsto_sum_Icc_div_log_ereal h.2

/-- Limiting mean inverse weight ratio `s_w = lim_{n → ∞} E_Q[(r_n)⁻¹]`. -/
def HasMeanInvRatio (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (s_w : ℝ) : Prop :=
  (∀ n ≥ 1, Integrable (fun ω ↦ (r n ω)⁻¹) Q) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, (r n ω)⁻¹ ∂Q) atTop (𝓝 s_w)

/-- Definitional unfolding of `HasMeanInvRatio`. -/
theorem hasMeanInvRatio_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) (s_w : ℝ) :
    HasMeanInvRatio Q r s_w = ((∀ n ≥ 1, Integrable (fun ω ↦ (r n ω)⁻¹) Q) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, (r n ω)⁻¹ ∂Q) atTop (𝓝 s_w)) := by rfl

/-- Characterization of `HasMeanInvRatio`. -/
@[simp, grind =]
theorem hasMeanInvRatio_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {s_w : ℝ} :
    HasMeanInvRatio Q r s_w ↔ (∀ n ≥ 1, Integrable (fun ω ↦ (r n ω)⁻¹) Q) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, (r n ω)⁻¹ ∂Q) atTop (𝓝 s_w) := Iff.rfl

/-- Under `IsRandomWeightEnv Q r`, any limiting mean inverse ratio `s_w` is nonnegative. -/
theorem HasMeanInvRatio.nonneg {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} {s_w : ℝ}
    (henv : IsRandomWeightEnv Q r) (hs : HasMeanInvRatio Q r s_w) : 0 ≤ s_w := by
  refine ge_of_tendsto hs.2 ((eventually_ge_atTop 1).mono fun _ hn ↦ integral_nonneg_of_ae ?_)
  exact (henv.ae_pos hn).mono fun _ hpos ↦ inv_nonneg.mpr hpos.le

/-- Limiting mean inverse out-degree `s_T = lim_{n → ∞} E_P[(d_n^+)⁻¹]`. -/
def HasMeanInvOutDegree (P : Measure Ω_d) (dPlus : ℕ → Ω_d → ℕ) (s_T : ℝ) : Prop :=
  (∀ n ≥ 1, Integrable (fun ω ↦ ((dPlus n ω : ℝ))⁻¹) P) ∧
    Tendsto (fun n : ℕ ↦ ∫ ω, ((dPlus n ω : ℝ))⁻¹ ∂P) atTop (𝓝 s_T)

/-- Definitional unfolding of `HasMeanInvOutDegree`. -/
theorem hasMeanInvOutDegree_def (P : Measure Ω_d) (dPlus : ℕ → Ω_d → ℕ) (s_T : ℝ) :
    HasMeanInvOutDegree P dPlus s_T =
      ((∀ n ≥ 1, Integrable (fun ω ↦ ((dPlus n ω : ℝ))⁻¹) P) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω, ((dPlus n ω : ℝ))⁻¹ ∂P) atTop (𝓝 s_T)) := by rfl

/-- Characterization of `HasMeanInvOutDegree`. -/
@[simp, grind =]
theorem hasMeanInvOutDegree_iff {P : Measure Ω_d} {dPlus : ℕ → Ω_d → ℕ} {s_T : ℝ} :
    HasMeanInvOutDegree P dPlus s_T ↔
      (∀ n ≥ 1, Integrable (fun ω ↦ ((dPlus n ω : ℝ))⁻¹) P) ∧
        Tendsto (fun n : ℕ ↦ ∫ ω, ((dPlus n ω : ℝ))⁻¹ ∂P) atTop (𝓝 s_T) := Iff.rfl

/-- Any limiting mean inverse out-degree `s_T` is nonnegative. -/
theorem HasMeanInvOutDegree.nonneg {P : Measure Ω_d} {dPlus : ℕ → Ω_d → ℕ} {s_T : ℝ}
    (hs : HasMeanInvOutDegree P dPlus s_T) : 0 ≤ s_T :=
  ge_of_tendsto hs.2 ((eventually_ge_atTop 1).mono fun _ _ ↦ integral_nonneg fun _ ↦ by positivity)

/-- Joint product factorization `s_{Tw} = s_T * s_w` for effective inverse ratios on `P.prod Q`. -/
theorem tendsto_integral_inv_outDegree_mul_ratio {P : Measure Ω_d} [SFinite P]
    {Q : Measure Ω_w} [SFinite Q] {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {s_T s_w : ℝ}
    (hT : HasMeanInvOutDegree P dPlus s_T) (hw : HasMeanInvRatio Q r s_w) :
    (∀ k ≥ 1, Integrable (fun ω : Ω_d × Ω_w ↦ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹)
      (P.prod Q)) ∧
    Tendsto (fun k : ℕ ↦ ∫ ω, ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹ ∂(P.prod Q))
      atTop (𝓝 (s_T * s_w)) := by
  have hrew : ∀ k (ω : Ω_d × Ω_w),
      ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹ = ((dPlus k ω.1 : ℝ))⁻¹ * (r (k + 1) ω.2)⁻¹ :=
    fun _ _ ↦ mul_inv _ _
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · simpa only [hrew] using (hT.1 k hk).mul_prod (hw.1 (k + 1) (by omega))
  · refine (hT.2.mul ((tendsto_add_atTop_iff_nat 1).mpr hw.2)).congr'
      ((eventually_ge_atTop 1).mono fun k _ ↦ ?_)
    simp_rw [hrew]
    exact (integral_prod_mul (fun ω₁ ↦ ((dPlus k ω₁ : ℝ))⁻¹) (fun ω₂ ↦ (r (k + 1) ω₂)⁻¹)).symm

/-- **Condition A**: `log(r_n) ∈ L²(Q)` for `n ≥ 1` and
`∑_{n=2}^∞ Var_Q(log(r_n)) / (log n)² < ∞`. -/
def HasCondA (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) : Prop :=
  (∀ n ≥ 1, MemLp (fun ω ↦ Real.log (r n ω)) 2 Q) ∧
    Summable (fun k : ℕ ↦
      variance (fun ω ↦ Real.log (r (k + 2) ω)) Q / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)

/-- Definitional unfolding of `HasCondA`. -/
theorem hasCondA_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) :
    HasCondA Q r = ((∀ n ≥ 1, MemLp (fun ω ↦ Real.log (r n ω)) 2 Q) ∧
      Summable (fun k : ℕ ↦ variance (fun ω ↦ Real.log (r (k + 2) ω)) Q /
        (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2)) := by rfl

/-- Characterization of `HasCondA`. -/
@[simp, grind =]
theorem hasCondA_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} :
    HasCondA Q r ↔ (∀ n ≥ 1, MemLp (fun ω ↦ Real.log (r n ω)) 2 Q) ∧
      Summable (fun k : ℕ ↦
        variance (fun ω ↦ Real.log (r (k + 2) ω)) Q / (Real.log ((k + 2 : ℕ) : ℝ)) ^ 2) := Iff.rfl

/-- **Condition A$'$**: integrable `log(r_n)` and sub-Gaussian centered log-increments with
variance proxy `τ_n² ≥ 0` satisfying `∑_{n=2}^∞ τ_n² / log n < ∞`. -/
def HasCondAPrime (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) : Prop :=
  (∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
    ∃ τSq : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ τSq n) ∧
      Summable (fun k : ℕ ↦ τSq (k + 2) / Real.log ((k + 2 : ℕ) : ℝ)) ∧
      ∀ n ≥ 1, ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * logIncrement Q r n ω)) Q ∧
          (∫ ω, Real.exp (t * logIncrement Q r n ω) ∂Q) ≤ Real.exp (t ^ 2 * τSq n / 2)

/-- Definitional unfolding of `HasCondAPrime`. -/
theorem hasCondAPrime_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) :
    HasCondAPrime Q r = ((∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
      ∃ τSq : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ τSq n) ∧
        Summable (fun k : ℕ ↦ τSq (k + 2) / Real.log ((k + 2 : ℕ) : ℝ)) ∧
        ∀ n ≥ 1, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * logIncrement Q r n ω)) Q ∧
          (∫ ω, Real.exp (t * logIncrement Q r n ω) ∂Q) ≤ Real.exp (t ^ 2 * τSq n / 2)) := by rfl

/-- Characterization of `HasCondAPrime`. -/
@[simp, grind =]
theorem hasCondAPrime_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} :
    HasCondAPrime Q r ↔ (∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
      ∃ τSq : ℕ → ℝ, (∀ n ≥ 1, 0 ≤ τSq n) ∧
        Summable (fun k : ℕ ↦ τSq (k + 2) / Real.log ((k + 2 : ℕ) : ℝ)) ∧
        ∀ n ≥ 1, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * logIncrement Q r n ω)) Q ∧
          (∫ ω, Real.exp (t * logIncrement Q r n ω) ∂Q) ≤ Real.exp (t ^ 2 * τSq n / 2) := Iff.rfl

/-- Equivalence of `HasCondAPrime` with `ProbabilityTheory.HasSubgaussianMGF`. -/
theorem hasCondAPrime_iff_hasSubgaussianMGF {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} :
    HasCondAPrime Q r ↔
      (∀ n ≥ 1, Integrable (fun ω ↦ Real.log (r n ω)) Q) ∧
        ∃ c : ℕ → ℝ≥0,
          Summable (fun k : ℕ ↦ (c (k + 2) : ℝ) / Real.log ((k + 2 : ℕ) : ℝ)) ∧
          ∀ n ≥ 1, HasSubgaussianMGF (logIncrement Q r n) (c n) Q := by
  constructor
  · rintro ⟨hint, τSq, hτ0, hsum, hmgf⟩
    refine ⟨hint, fun n ↦ Real.toNNReal (τSq n),
      hsum.congr (fun k ↦ by rw [Real.coe_toNNReal _ (hτ0 (k + 2) (by omega))]),
      fun n hn ↦ ⟨fun t ↦ (hmgf n hn t).1, fun t ↦ ?_⟩⟩
    rw [Real.coe_toNNReal _ (hτ0 n hn), mul_comm (τSq n) (t ^ 2)]
    exact (hmgf n hn t).2
  · rintro ⟨hint, c, hsum, hc⟩
    refine ⟨hint, fun n ↦ (c n : ℝ), fun n _ ↦ (c n).coe_nonneg, hsum,
      fun n hn t ↦ ⟨(hc n hn).integrable_exp_mul t, ?_⟩⟩
    simpa only [mgf, mul_comm (t ^ 2)] using (hc n hn).mgf_le t

/-- Reciprocal MGF integrability: under `IsRandomWeightEnv Q r` and `HasCondAPrime Q r`, each
`(r_n)⁻¹` (`n ≥ 1`) is `Q`-integrable. -/
theorem HasCondAPrime.integrable_inv {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r) (hA' : HasCondAPrime Q r) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ (r n ω)⁻¹) Q := by
  obtain ⟨_, _, _, _, hmgf⟩ := hA'
  refine ((hmgf n hn (-1)).1.const_mul (Real.exp (-∫ ω', Real.log (r n ω') ∂Q))).congr ?_
  filter_upwards [henv.ae_pos hn] with ω hpos
  simp only [logIncrement_apply, ← Real.exp_add]
  have hexp : -∫ ω', Real.log (r n ω') ∂Q + -1 * (Real.log (r n ω) - ∫ ω', Real.log (r n ω') ∂Q) =
      -Real.log (r n ω) := by ring
  rw [hexp, Real.exp_neg, Real.exp_log hpos]

/-- **Condition B**: there exist `c : ℕ → ℝ` (`c_n > 0` for `n ≥ 1`) and `cLim > 1` with
`c_n → cLim` and `c_n ≤ r_n` `Q`-almost surely for all `n ≥ 1`. -/
def HasCondB (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) : Prop :=
  ∃ (c : ℕ → ℝ) (cLim : ℝ),
    1 < cLim ∧ (∀ n ≥ 1, 0 < c n) ∧ Tendsto c atTop (𝓝 cLim) ∧
    ∀ n ≥ 1, ∀ᵐ ω ∂Q, c n ≤ r n ω

/-- Definitional unfolding of `HasCondB`. -/
theorem hasCondB_def (Q : Measure Ω_w) (r : ℕ → Ω_w → ℝ) :
    HasCondB Q r = (∃ (c : ℕ → ℝ) (cLim : ℝ), 1 < cLim ∧ (∀ n ≥ 1, 0 < c n) ∧
      Tendsto c atTop (𝓝 cLim) ∧ ∀ n ≥ 1, ∀ᵐ ω ∂Q, c n ≤ r n ω) := by rfl

/-- Characterization of `HasCondB`. -/
@[simp, grind =]
theorem hasCondB_iff {Q : Measure Ω_w} {r : ℕ → Ω_w → ℝ} :
    HasCondB Q r ↔ ∃ (c : ℕ → ℝ) (cLim : ℝ), 1 < cLim ∧ (∀ n ≥ 1, 0 < c n) ∧
      Tendsto c atTop (𝓝 cLim) ∧ ∀ n ≥ 1, ∀ᵐ ω ∂Q, c n ≤ r n ω := Iff.rfl

/-- Under `IsRandomWeightEnv Q r` and `HasCondB Q r`, `(r_n)⁻¹` is `Q`-integrable for `n ≥ 1`. -/
theorem HasCondB.integrable_inv {Q : Measure Ω_w} [IsProbabilityMeasure Q] {r : ℕ → Ω_w → ℝ}
    (henv : IsRandomWeightEnv Q r) (hB : HasCondB Q r) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun ω ↦ (r n ω)⁻¹) Q := by
  obtain ⟨c, _, _, hc_pos, _, hle⟩ := hB
  refine Integrable.of_mem_Icc 0 (c n)⁻¹ (henv.measurable hn).inv.aemeasurable ?_
  filter_upwards [hle n hn] with _ hω
  exact ⟨inv_nonneg.mpr ((hc_pos n hn).le.trans hω), inv_anti₀ (hc_pos n hn) hω⟩

/-- Under `HasCondB Q r`, if `E_Q[(r_n)⁻¹] → s_w`, then `s_w < 1`. -/
theorem HasCondB.lt_one_of_tendsto {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {s_w : ℝ} (hB : HasCondB Q r)
    (hs : Tendsto (fun n : ℕ ↦ ∫ ω, (r n ω)⁻¹ ∂Q) atTop (𝓝 s_w)) : s_w < 1 := by
  obtain ⟨c, cLim, hcLim, hc_pos, hc_tend, hle⟩ := hB
  have hinv_tend : Tendsto (fun n : ℕ ↦ (c n)⁻¹) atTop (𝓝 cLim⁻¹) :=
    hc_tend.inv₀ (zero_lt_one.trans hcLim).ne'
  have hle_lim : s_w ≤ cLim⁻¹ := by
    refine le_of_tendsto_of_tendsto hs hinv_tend ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    dsimp only
    by_cases hint : Integrable (fun ω ↦ (r n ω)⁻¹) Q
    · calc ∫ ω, (r n ω)⁻¹ ∂Q
          ≤ ∫ _, (c n)⁻¹ ∂Q := integral_mono_ae hint (integrable_const _)
            ((hle n hn).mono fun _ hω ↦ inv_anti₀ (hc_pos n hn) hω)
        _ = (c n)⁻¹ := by simp
    · rw [integral_undef hint]; exact inv_nonneg.mpr (hc_pos n hn).le
  exact hle_lim.trans_lt (inv_lt_one_of_one_lt₀ hcLim)

/-- Under `HasCondB Q r` and `HasMeanInvRatio Q r s_w`, `s_w < 1` holds automatically. -/
theorem HasCondB.lt_one_of_hasMeanInvRatio {Q : Measure Ω_w} [IsProbabilityMeasure Q]
    {r : ℕ → Ω_w → ℝ} {s_w : ℝ} (hB : HasCondB Q r) (hs : HasMeanInvRatio Q r s_w) : s_w < 1 :=
  hB.lt_one_of_tendsto hs.2

/-- **Condition B$'$** (joint): `cTilde_k ≤ d_k^+ * r_{k+1}` `(P.prod Q)`-a.s. for `k ≥ 1` with
`cTilde_k > 0` and `cTilde_k → cLim > 1`. -/
def HasCondBPrime (P : Measure Ω_d) (Q : Measure Ω_w)
    (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) : Prop :=
  ∃ (cTilde : ℕ → ℝ) (cLim : ℝ),
    1 < cLim ∧ (∀ k ≥ 1, 0 < cTilde k) ∧ Tendsto cTilde atTop (𝓝 cLim) ∧
    ∀ k ≥ 1, ∀ᵐ ω ∂(P.prod Q), cTilde k ≤ (dPlus k ω.1 : ℝ) * r (k + 1) ω.2

/-- Definitional unfolding of `HasCondBPrime`. -/
theorem hasCondBPrime_def (P : Measure Ω_d) (Q : Measure Ω_w)
    (dPlus : ℕ → Ω_d → ℕ) (r : ℕ → Ω_w → ℝ) :
    HasCondBPrime P Q dPlus r = (∃ (cTilde : ℕ → ℝ) (cLim : ℝ), 1 < cLim ∧
      (∀ k ≥ 1, 0 < cTilde k) ∧ Tendsto cTilde atTop (𝓝 cLim) ∧
      ∀ k ≥ 1, ∀ᵐ ω ∂(P.prod Q), cTilde k ≤ (dPlus k ω.1 : ℝ) * r (k + 1) ω.2) := by rfl

/-- Characterization of `HasCondBPrime`. -/
@[simp, grind =]
theorem hasCondBPrime_iff {P : Measure Ω_d} {Q : Measure Ω_w}
    {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} :
    HasCondBPrime P Q dPlus r ↔ ∃ (cTilde : ℕ → ℝ) (cLim : ℝ), 1 < cLim ∧
      (∀ k ≥ 1, 0 < cTilde k) ∧ Tendsto cTilde atTop (𝓝 cLim) ∧
      ∀ k ≥ 1, ∀ᵐ ω ∂(P.prod Q), cTilde k ≤ (dPlus k ω.1 : ℝ) * r (k + 1) ω.2 := Iff.rfl

/-- `HasCondB Q r` together with `1 ≤ d_k^+` `P`-almost surely implies `HasCondBPrime`. -/
theorem HasCondB.hasCondBPrime {P : Measure Ω_d} {Q : Measure Ω_w}
    {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ}
    (hd : ∀ k ≥ 1, ∀ᵐ ω₁ ∂P, 1 ≤ dPlus k ω₁) (hB : HasCondB Q r) :
    HasCondBPrime P Q dPlus r := by
  obtain ⟨c, cLim, hcLim, hc_pos, hc_tend, hle⟩ := hB
  refine ⟨fun k ↦ c (k + 1), cLim, hcLim, fun k _ ↦ hc_pos (k + 1) (by omega),
    (tendsto_add_atTop_iff_nat 1).mpr hc_tend, fun k hk ↦ ?_⟩
  have hd_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), 1 ≤ dPlus k ω.1 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (hd k hk)
  have hr_prod : ∀ᵐ ω : Ω_d × Ω_w ∂(P.prod Q), c (k + 1) ≤ r (k + 1) ω.2 :=
    MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (hle (k + 1) (by omega))
  filter_upwards [hd_prod, hr_prod] with ω hω₁ hω₂
  have h1 : (1 : ℝ) ≤ (dPlus k ω.1 : ℝ) := by exact_mod_cast hω₁
  have hpos : 0 ≤ r (k + 1) ω.2 := (hc_pos (k + 1) (by omega)).le.trans hω₂
  nlinarith

/-- Under `HasCondBPrime P Q dPlus r`, any limiting mean effective inverse ratio `s_Tw` satisfies
`s_Tw < 1`. -/
theorem HasCondBPrime.lt_one_of_tendsto {P : Measure Ω_d} [IsProbabilityMeasure P]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ} {s_Tw : ℝ}
    (hB' : HasCondBPrime P Q dPlus r)
    (hs : Tendsto (fun k : ℕ ↦ ∫ ω, ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹ ∂(P.prod Q))
      atTop (𝓝 s_Tw)) : s_Tw < 1 := by
  obtain ⟨cTilde, cLim, hcLim, hc_pos, hc_tend, hle⟩ := hB'
  have hinv_tend : Tendsto (fun k : ℕ ↦ (cTilde k)⁻¹) atTop (𝓝 cLim⁻¹) :=
    hc_tend.inv₀ (zero_lt_one.trans hcLim).ne'
  have hle_lim : s_Tw ≤ cLim⁻¹ := by
    refine le_of_tendsto_of_tendsto hs hinv_tend ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    dsimp only
    by_cases hint : Integrable
        (fun ω : Ω_d × Ω_w ↦ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹) (P.prod Q)
    · calc ∫ ω, ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹ ∂(P.prod Q)
          ≤ ∫ _, (cTilde k)⁻¹ ∂(P.prod Q) := integral_mono_ae hint (integrable_const _)
            ((hle k hk).mono fun _ hω ↦ inv_anti₀ (hc_pos k hk) hω)
        _ = (cTilde k)⁻¹ := by simp
    · rw [integral_undef hint]; exact inv_nonneg.mpr (hc_pos k hk).le
  exact hle_lim.trans_lt (inv_lt_one_of_one_lt₀ hcLim)

/-- Under `HasCondBPrime` with measurable out-degrees and `IsRandomWeightEnv Q r`, the effective
inverse ratios `((d_k^+) * r_{k+1})⁻¹` (`k ≥ 1`) are `(P.prod Q)`-integrable. -/
theorem HasCondBPrime.integrable_inv {P : Measure Ω_d} [IsProbabilityMeasure P]
    {Q : Measure Ω_w} [IsProbabilityMeasure Q] {dPlus : ℕ → Ω_d → ℕ} {r : ℕ → Ω_w → ℝ}
    (hd_meas : ∀ k ≥ 1, Measurable (dPlus k)) (henv : IsRandomWeightEnv Q r)
    (hB' : HasCondBPrime P Q dPlus r) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω : Ω_d × Ω_w ↦ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹) (P.prod Q) := by
  obtain ⟨cTilde, _, _, hc_pos, _, hle⟩ := hB'
  have hdk := hd_meas k hk
  have hrk := henv.measurable (by omega : 1 ≤ k + 1)
  have hmeas : Measurable (fun ω : Ω_d × Ω_w ↦ ((dPlus k ω.1 : ℝ) * r (k + 1) ω.2)⁻¹) := by
    fun_prop
  refine Integrable.of_mem_Icc 0 (cTilde k)⁻¹ hmeas.aemeasurable ?_
  filter_upwards [hle k hk] with _ hω
  exact ⟨inv_nonneg.mpr ((hc_pos k hk).le.trans hω), inv_anti₀ (hc_pos k hk) hω⟩

end EnvironmentDefs

/-- **Kronecker's lemma for the cumulative variance proxy**: if `∑_{n=2}^∞ τ_n² / log n < ∞`,
then `(∑_{i=1}^n τ_i²) / log n → 0` as `n → ∞`. -/
theorem tendsto_sum_div_log_zero_of_summable_div_log {τSq : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ τSq (k + 2) / Real.log ((k + 2 : ℕ) : ℝ))) :
    Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.Icc 1 n, τSq i) / Real.log n) atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun k ↦ Real.log ((k + 2 : ℕ) : ℝ)
  have hb_pos : ∀ k : ℕ, 0 < b k := fun k ↦
    Real.log_pos (by exact_mod_cast (show 1 < k + 2 by omega))
  have hb_mono : Monotone b := fun i j hij ↦
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 2)
  have hb_top : Tendsto b atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_add_atTop_iff_nat 2).mpr tendsto_natCast_atTop_atTop)
  have hkron := tendsto_sum_range_succ_div_zero_of_tendsto_sum_div hb_pos hb_mono hb_top
    hsum.hasSum.tendsto_sum_nat
  have h1 : Tendsto (fun m : ℕ ↦ τSq 1 / b m) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hb_top.inv_tendsto_atTop.const_mul (τSq 1)
  have hadd := h1.add hkron
  rw [zero_add] at hadd
  refine (tendsto_add_atTop_iff_nat 2).mp (hadd.congr fun m ↦ ?_)
  dsimp only [b]; rw [← add_div, ← sum_Icc_one_add_two τSq m]

end Papers.arxiv_2609_30648
