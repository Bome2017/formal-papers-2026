module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Romain Azaïs, Benoît Henry, Henri Péchoux,
"Mean squared error reduction of (plug-in) look-ahead estimators for Markov chains",
arXiv:2610.04069 (v1), https://arxiv.org/abs/2610.04069. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv-2610.04069/README.md.
-/

public import Papers.arxiv_2610_04069.KnownKernel.NonstationaryBias
public import Papers.arxiv_2610_04069.KnownKernel.NonstationaryVariance
public import Papers.arxiv_2610_04069.ParametricKernel.Regularity

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Parametric Look-Ahead Estimators: MSE Expansion (Theorem 3.1)

Formalizes the sample-split plug-in look-ahead estimator and Theorem 3.1 (`thm:mse-expansion`) of
Section 3 (`sec-theory-parametric-kernel.tex:156-171`) and Appendix B.2 (`appendix2.tex:53-197`)
in `arXiv:2610.04069v1`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal RealInnerProductSpace
open scoped Topology

namespace Papers.arxiv_2610_04069

/-! ### 1. Sample-Split Plug-In and Tail-Oracle Estimators -/

section SampleSplitEstimators

variable {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳]

private lemma finset_sum_apply_measure {ι : Type*} (s : Finset ι) (μ : ι → Measure 𝒳) (A : Set 𝒳) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Tail empirical probability measure `\hat{π}_{n-m}^0 = (n - m)⁻¹ ∑_{i=m+1}^n δ_{X_i}`. -/
def tailEmpiricalMeasure (X : ℕ → Ω → 𝒳) (m n : ℕ) (ω : Ω) : Measure 𝒳 :=
  ((n - m : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc (m + 1) n, Measure.dirac (X i ω)

theorem tailEmpiricalMeasure_def (X : ℕ → Ω → 𝒳) (m n : ℕ) (ω : Ω) :
    tailEmpiricalMeasure X m n ω =
      ((n - m : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc (m + 1) n, Measure.dirac (X i ω) := by rfl

/-- When `m < n`, `tailEmpiricalMeasure X m n ω` is a probability measure on `𝒳`. -/
theorem isProbabilityMeasure_tailEmpiricalMeasure (X : ℕ → Ω → 𝒳) {m n : ℕ} (hmn : m < n) (ω : Ω) :
    IsProbabilityMeasure (tailEmpiricalMeasure X m n ω) := ⟨by
  have hpos : 0 < n - m := Nat.sub_pos_of_lt hmn
  rw [tailEmpiricalMeasure_def, _root_.smul_apply, smul_eq_mul, finset_sum_apply_measure,
    Finset.sum_congr rfl fun _ _ ↦ measure_univ, Finset.sum_const, Nat.card_Icc,
    show n + 1 - (m + 1) = n - m by omega, nsmul_eq_mul, mul_one,
    ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top (n - m))]⟩

/-- Sample-split plug-in look-ahead estimator
`\hat{π}_{n-m}^k(\hat{θ}_m; x) = (n - m)⁻¹ ∑_{i=m+1}^n P_{\hat{θ}_m}^k(x | X_i)`. -/
def plugInLookAheadEst (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳)
    (thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) (k n : ℕ) (x : 𝒳) (ω : Ω) : ℝ :=
  ((n - m n : ℕ) : ℝ)⁻¹ *
    ∑ i ∈ Finset.Icc (m n + 1) n, lookAheadContrib (P (thetaHat (m n) ω)) k x (X i ω)

theorem plugInLookAheadEst_def (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳)
    (thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) (k n : ℕ) (x : 𝒳) (ω : Ω) :
    plugInLookAheadEst P X thetaHat m k n x ω = ((n - m n : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc (m n + 1) n, lookAheadContrib (P (thetaHat (m n) ω)) k x (X i ω) := by rfl

/-- Global matrix-product form `(\hat{π}_{n-m}^0 P_{\hat{θ}_m}^k)(x)`. -/
theorem plugInLookAheadEst_eq_bind_empiricalMeasure [MeasurableSingletonClass 𝒳]
    (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (X : ℕ → Ω → 𝒳)
    (thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (m : ℕ → ℕ) (k n : ℕ) (x : 𝒳) (ω : Ω)
    (hMarkov : IsMarkovKernel (P (thetaHat (m n) ω))) (hmn : m n < n) :
    plugInLookAheadEst P X thetaHat m k n x ω =
      ((P (thetaHat (m n) ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ tailEmpiricalMeasure X (m n) n ω).real {x} := by
  have := isProbabilityMeasure_tailEmpiricalMeasure X hmn ω
  rw [Measure.real, Measure.bind_apply (measurableSet_singleton x)
      (P (thetaHat (m n) ω) ^ k).aemeasurable,
    tailEmpiricalMeasure_def, lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [lintegral_dirac' _
    ((P (thetaHat (m n) ω) ^ k).measurable_coe (measurableSet_singleton x))]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, plugInLookAheadEst_def]
  simp_rw [lookAheadContrib_def, Measure.real]

/-- Tail-sample oracle look-ahead estimator evaluated at `θ_star`. -/
def tailOracleLookAheadEst (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳)
    (θ_star : EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → 𝒳) (m : ℕ → ℕ) (k n : ℕ) (x : 𝒳) (ω : Ω) :
    ℝ :=
  ((n - m n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.Icc (m n + 1) n, lookAheadContrib (P θ_star) k x (X i ω)

theorem tailOracleLookAheadEst_def (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳)
    (θ_star : EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → 𝒳) (m : ℕ → ℕ) (k n : ℕ) (x : 𝒳) (ω : Ω) :
    tailOracleLookAheadEst P θ_star X m k n x ω = ((n - m n : ℕ) : ℝ)⁻¹ *
      ∑ i ∈ Finset.Icc (m n + 1) n, lookAheadContrib (P θ_star) k x (X i ω) := by rfl

/-- Identification of `tailOracleLookAheadEst` with `lookAheadEst` on the shifted process. -/
theorem tailOracleLookAheadEst_eq_lookAheadEst_shift (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳)
    (θ_star : EuclideanSpace ℝ (Fin d)) (X : ℕ → Ω → 𝒳) (m : ℕ → ℕ) (k n : ℕ) :
    tailOracleLookAheadEst P θ_star X m k n =
      lookAheadEst (P θ_star) (fun i ω ↦ X (m n + i) ω) k (n - m n) := by
  ext x ω; rw [tailOracleLookAheadEst_def, lookAheadEst_def]; congr 1
  by_cases hmn : m n ≤ n
  · refine Finset.sum_nbij' (· - m n) (· + m n)
      (fun _ hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
      (fun _ hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ hi ↦ by have := Finset.mem_Icc.mp hi; omega) (fun _ _ ↦ by omega)
      (fun i hi ↦ by have := Finset.mem_Icc.mp hi; simp [Nat.add_sub_cancel' (by omega : m n ≤ i)])
  · rw [show n - m n = 0 by omega, Finset.Icc_eq_empty_of_lt (by omega),
      Finset.Icc_eq_empty_of_lt (by omega)]; simp

end SampleSplitEstimators

/-! ### 2. Analytic, Measure-Theoretic, and Markov Conditioning Helpers -/

section ExpansionHelpers

private lemma memLp_lookAheadEst {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {Y : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hY : IsMarkovScheme Y μ P Q) (k N : ℕ) (x : 𝒳) : MemLp (lookAheadEst P Y k N x) 2 Q := by
  have := hY.isProbabilityMeasure
  have hs : MemLp (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, lookAheadContrib P k x (Y i ω)) 2 Q := by
    rw [show (fun ω ↦ ∑ i ∈ Finset.Icc 1 N, lookAheadContrib P k x (Y i ω)) =
        ∑ i ∈ Finset.Icc 1 N, fun ω ↦ lookAheadContrib P k x (Y i ω) by ext; simp]
    exact memLp_finsetSum' _ fun i hi ↦ MemLp.of_bound
      ((measurable_lookAheadContrib P k x).comp_aemeasurable
        (hY.hasLaw_of_one_le (Finset.mem_Icc.mp hi).1).aemeasurable).aestronglyMeasurable
      1 (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using abs_lookAheadContrib_le_one _ _ _ _)
  exact (hs.const_mul (N : ℝ)⁻¹).ae_eq (.of_forall fun _ ↦ by simp [lookAheadEst_def])

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    |∫ x, a x * b x ∂μ| ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  have hi (u v : α → ℝ) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
      inner ℝ (hu.toLp u) (hv.toLp v) = ∫ x, u x * v x ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hn (u : α → ℝ) (hu : MemLp u 2 μ) : ‖hu.toLp u‖ = Real.sqrt (∫ x, u x ^ 2 ∂μ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hi u u hu hu]; simp [sq]
  simpa only [hi a b ha hb, hn a ha, hn b hb] using abs_real_inner_le_norm (ha.toLp a) (hb.toLp b)

private lemma abs_tsum_mul_le_l2 {𝒳 : Type*} {a b : 𝒳 → ℝ}
    (ha : Summable fun x ↦ a x ^ 2) (hb : Summable fun x ↦ b x ^ 2) :
    Summable (fun x ↦ |a x * b x|) ∧
      |∑' x, a x * b x| ≤ Real.sqrt (∑' x, a x ^ 2) * Real.sqrt (∑' x, b x ^ 2) := by
  have hs : Summable fun x ↦ |a x * b x| := ((ha.add hb).div_const 2).of_nonneg_of_le
    (fun _ ↦ abs_nonneg _) fun x ↦ by
      have h1 := two_mul_le_add_sq |a x| |b x|; rw [abs_mul]; simp only [sq_abs] at h1; linarith
  have hnorm : |∑' x, a x * b x| ≤ ∑' x, |a x * b x| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.of_abs.norm
  refine ⟨hs, hnorm.trans (le_of_tendsto hs.hasSum (Eventually.of_forall fun s ↦ ?_))⟩
  calc ∑ x ∈ s, |a x * b x| = ∑ x ∈ s, |a x| * |b x| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ Real.sqrt ((∑ x ∈ s, |a x| ^ 2) * ∑ x ∈ s, |b x| ^ 2) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s (fun x ↦ |a x|) (fun x ↦ |b x|))
    _ ≤ Real.sqrt (∑' x, a x ^ 2) * Real.sqrt (∑' x, b x ^ 2) := by
        rw [← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]; simp_rw [sq_abs]
        exact Real.sqrt_le_sqrt (mul_le_mul (ha.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
          (hb.sum_le_tsum s fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (tsum_nonneg fun _ ↦ sq_nonneg _))

private lemma tsum_prob_sub_sq_le_two {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] (μ ν : Measure 𝒳) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : ∑' x : 𝒳, (μ.real {x} - ν.real {x}) ^ 2 ≤ 2 := by
  refine ((summable_sq_measureReal_sub μ ν).tsum_le_tsum (fun x ↦ ?_)
    (summable_abs_measureReal_singleton_sub (μ := μ) (ν := ν))).trans ?_
  · rw [← sq_abs, sq]; refine mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_iff.mpr ⟨?_, ?_⟩)
    · linarith [measureReal_le_one (μ := μ) (s := {x}), measureReal_nonneg (μ := ν) (s := {x})]
    · linarith [measureReal_le_one (μ := ν) (s := {x}), measureReal_nonneg (μ := μ) (s := {x})]
  · rw [← tvDist_eq_tsum_abs_singleton]
    exact tvDist_le_add.trans_eq (by simp [probReal_univ]; norm_num)

private lemma aestronglyMeasurable_tsum_countable {𝒳 Ω : Type*} [Countable 𝒳] [MeasurableSpace Ω]
    {Q : Measure Ω} {f : 𝒳 → Ω → ℝ} (hf : ∀ x, AEStronglyMeasurable (f x) Q)
    (hsum : ∀ᵐ ω ∂Q, Summable fun x ↦ f x ω) :
    AEStronglyMeasurable (fun ω ↦ ∑' x : 𝒳, f x ω) Q := by
  classical
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat 𝒳
  let g (n : ℕ) (ω : Ω) : ℝ := if h : ∃ x : 𝒳, ι x = n then f h.choose ω else 0
  have hg (n : ℕ) : AEStronglyMeasurable (g n) Q := by
    by_cases h : ∃ x : 𝒳, ι x = n <;> simp [g, h, hf, aestronglyMeasurable_const]
  have happ (x : 𝒳) (ω : Ω) : g (ι x) ω = f x ω := by
    have h : ∃ y, ι y = ι x := ⟨x, rfl⟩; simp only [g, h, ↓reduceDIte, hι h.choose_spec]
  have hzero (ω : Ω) : ∀ n ∉ Set.range ι, g n ω = 0 := fun n hn ↦ by
    have h : ¬ ∃ x, ι x = n := by simpa [Set.mem_range] using hn
    simp [g, h]
  have heq (ω : Ω) : (∑' x : 𝒳, f x ω) = ∑' n : ℕ, g n ω := (tsum_congr fun x ↦
    (happ x ω).symm).trans (hι.tsum_eq fun n hn ↦ by_contra fun hnr ↦ hn (hzero ω n hnr))
  simp_rw [heq]
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun n _ ↦ hg n)
    (hsum.mono fun ω hω ↦ ((hι.summable_iff (hzero ω)).mp
      (hω.congr fun x ↦ (happ x ω).symm)).hasSum.tendsto_sum_nat)

private lemma integral_tsum_of_abs_sum_le {𝒳 Ω : Type*} [Countable 𝒳] [MeasurableSpace Ω]
    {Q : Measure Ω} {f : 𝒳 → Ω → ℝ} (hf_meas : ∀ x, AEStronglyMeasurable (f x) Q)
    (hf_sum : ∀ᵐ ω ∂Q, Summable fun x ↦ |f x ω|) {B : Ω → ℝ} (hB : Integrable B Q)
    (hbd : ∀ᵐ ω ∂Q, ∑' x : 𝒳, |f x ω| ≤ B ω) :
    Integrable (fun ω ↦ ∑' x : 𝒳, f x ω) Q ∧ Summable (fun x : 𝒳 ↦ ∫ ω, f x ω ∂Q) ∧
      ∫ ω, (∑' x : 𝒳, f x ω) ∂Q = ∑' x : 𝒳, ∫ ω, f x ω ∂Q := by
  have hle_lint : ∑' x : 𝒳, ∫⁻ ω, ‖f x ω‖ₑ ∂Q ≤ ∫⁻ ω, ‖B ω‖ₑ ∂Q := by
    rw [← lintegral_tsum fun x ↦ (hf_meas x).eNorm]
    refine lintegral_mono_ae ((hf_sum.and hbd).mono fun ω ⟨hs, hle⟩ ↦ ?_)
    have h1 : (∑' x : 𝒳, ‖f x ω‖ₑ) = ENNReal.ofReal (∑' x : 𝒳, |f x ω|) := by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs).symm
    rw [h1, Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hle.trans (le_abs_self _))
  have hne : ∑' x : 𝒳, ∫⁻ ω, ‖f x ω‖ₑ ∂Q ≠ ⊤ := (hle_lint.trans_lt hB.2).ne
  have hint_norm : ∫⁻ ω, ‖∑' x : 𝒳, f x ω‖ₑ ∂Q < ⊤ := by
    refine lt_of_le_of_lt ?_ (hle_lint.trans_lt hB.2)
    rw [← lintegral_tsum fun x ↦ (hf_meas x).eNorm]
    refine lintegral_mono_ae (hf_sum.mono fun ω hs ↦ ?_)
    rw [Real.eNorm_eq_ofReal_abs]
    have h1 : |∑' x : 𝒳, f x ω| ≤ ∑' x : 𝒳, |f x ω| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.of_abs.norm
    refine (ENNReal.ofReal_le_ofReal h1).trans_eq ?_; simp_rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hs
  exact ⟨⟨aestronglyMeasurable_tsum_countable hf_meas (hf_sum.mono fun _ h ↦ h.of_abs), hint_norm⟩,
    (ENNReal.summable_toReal hne).of_norm_bounded fun x ↦
      (norm_integral_le_integral_norm _).trans_eq (integral_norm_eq_lintegral_eNorm (hf_meas x)),
    integral_tsum hf_meas hne⟩

private lemma integral_tsum_prob_sub_sq {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω] {Q : Measure Ω} [IsFiniteMeasure Q]
    {μ ν : Ω → Measure 𝒳} (hμ : ∀ ω, IsProbabilityMeasure (μ ω))
    (hν : ∀ ω, IsProbabilityMeasure (ν ω))
    (hmeas : ∀ x : 𝒳, Measurable fun ω ↦ (μ ω).real {x} - (ν ω).real {x}) :
    Integrable (fun ω ↦ ∑' x : 𝒳, ((μ ω).real {x} - (ν ω).real {x}) ^ 2) Q ∧
      Summable (fun x : 𝒳 ↦ ∫ ω, ((μ ω).real {x} - (ν ω).real {x}) ^ 2 ∂Q) ∧
      ∫ ω, (∑' x : 𝒳, ((μ ω).real {x} - (ν ω).real {x}) ^ 2) ∂Q =
        ∑' x : 𝒳, ∫ ω, ((μ ω).real {x} - (ν ω).real {x}) ^ 2 ∂Q :=
  integral_tsum_of_abs_sum_le (fun x ↦ ((hmeas x).pow_const 2).aestronglyMeasurable)
    (.of_forall fun ω ↦ by
      have := hμ ω; have := hν ω
      exact (summable_sq_measureReal_sub _ _).congr fun x ↦ (abs_of_nonneg (sq_nonneg _)).symm)
    (integrable_const (2 : ℝ)) (.of_forall fun ω ↦ by
      have := hμ ω; have := hν ω
      exact (tsum_congr fun _ ↦ abs_of_nonneg (sq_nonneg _)).trans_le
        (tsum_prob_sub_sq_le_two _ _))

private lemma integral_tsum_mul_of_sum_sq_le {𝒳 Ω : Type*} [Countable 𝒳] [MeasurableSpace Ω]
    {Q : Measure Ω} [IsFiniteMeasure Q] {a b : Ω → 𝒳 → ℝ} (ha_m : ∀ x, Measurable (fun ω ↦ a ω x))
    (hb_m : ∀ x, Measurable (fun ω ↦ b ω x)) (ha_sum : ∀ ω, Summable fun x ↦ a ω x ^ 2)
    (hb_sum : ∀ ω, Summable fun x ↦ b ω x ^ 2) {M : ℝ}
    (hM : ∀ ω, (∑' x, a ω x ^ 2) + ∑' x, b ω x ^ 2 ≤ M) :
    Integrable (fun ω ↦ ∑' x : 𝒳, a ω x * b ω x) Q ∧
      Summable (fun x : 𝒳 ↦ ∫ ω, a ω x * b ω x ∂Q) ∧
      ∫ ω, (∑' x : 𝒳, a ω x * b ω x) ∂Q = ∑' x : 𝒳, ∫ ω, a ω x * b ω x ∂Q :=
  integral_tsum_of_abs_sum_le (fun x ↦ ((ha_m x).mul (hb_m x)).aestronglyMeasurable)
    (.of_forall fun ω ↦ (abs_tsum_mul_le_l2 (ha_sum ω) (hb_sum ω)).1) (integrable_const (M / 2))
    (.of_forall fun ω ↦ by
      have hm (x : 𝒳) : |a ω x * b ω x| ≤ (a ω x ^ 2 + b ω x ^ 2) / 2 := by
        have h1 := two_mul_le_add_sq |a ω x| |b ω x|
        rw [abs_mul]; simp only [sq_abs] at h1; linarith
      refine ((abs_tsum_mul_le_l2 (ha_sum ω) (hb_sum ω)).1.tsum_le_tsum hm
        (((ha_sum ω).add (hb_sum ω)).div_const 2)).trans ?_
      rw [tsum_div_const, (ha_sum ω).tsum_add (hb_sum ω)]; linarith [hM ω])

private lemma exists_comp_of_measurable_comap {Ω α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (b₀ : β) (pref : Ω → α) {f : Ω → β}
    (hf : Measurable[MeasurableSpace.comap pref inferInstance] f) :
    ∃ φ : α → β, (∀ ω, f ω = φ (pref ω)) ∧
      ∀ a, (∃ ω, pref ω = a) → ∃ ω₀, pref ω₀ = a ∧ φ a = f ω₀ := by
  classical
  let φ : α → β := fun a ↦ if h : ∃ ω, pref ω = a then f h.choose else b₀
  refine ⟨φ, fun ω ↦ ?_, fun a ⟨ω, hω⟩ ↦ ⟨_, (⟨ω, hω⟩ : ∃ ω', pref ω' = a).choose_spec, by
    simp only [φ, (⟨ω, hω⟩ : ∃ ω', pref ω' = a), ↓reduceDIte]⟩⟩
  have hex : ∃ ω', pref ω' = pref ω := ⟨ω, rfl⟩
  obtain ⟨S, _, hS⟩ := hf (measurableSet_singleton (f ω))
  have hfw := (Set.ext_iff.mp hS hex.choose).mp (by
    change pref hex.choose ∈ S; rw [hex.choose_spec]
    exact (Set.ext_iff.mp hS ω).mpr (Set.mem_singleton (f ω)))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfw
  change f ω = φ (pref ω); simp only [φ, hex, ↓reduceDIte]; exact hfw.symm

private lemma exists_measurable_path_ae_eq {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ω]
    {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳} {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X π P Q) :
    ∃ Z : ℕ → Ω → 𝒳, (∀ m, Measurable (Z m)) ∧ (∀ᵐ ω ∂Q, ∀ m, Z m ω = X (m + 1) ω) ∧
      HasLaw (fun ω m ↦ Z m ω) (markovChainLaw π P) Q := by
  have hm (m : ℕ) : AEMeasurable (fun ω ↦ X (m + 1) ω) Q :=
    (measurable_pi_apply m).comp_aemeasurable (isMarkovScheme_iff.mp hX).aemeasurable
  let Z : ℕ → Ω → 𝒳 := fun m ↦ (hm m).mk (fun ω ↦ X (m + 1) ω)
  have hmeas (m : ℕ) : Measurable (Z m) := (hm m).measurable_mk
  have hae : ∀ᵐ ω ∂Q, ∀ m, Z m ω = X (m + 1) ω := ae_all_iff.mpr fun m ↦ (hm m).ae_eq_mk.symm
  refine ⟨Z, hmeas, hae, ⟨(Measurable.of_eval hmeas).aemeasurable, ?_⟩⟩
  rw [← (isMarkovScheme_iff.mp hX).map_eq]; exact Measure.map_congr (hae.mono fun ω hω ↦ funext hω)

private theorem exists_uniform_totalMSE_bound {𝒳 : Type*} [MeasurableSpace 𝒳] [Countable 𝒳]
    [MeasurableSingletonClass 𝒳] {P : Kernel 𝒳 𝒳} [IsMarkovKernel P] {π : Measure 𝒳}
    [IsProbabilityMeasure π] (hP : IsUniformlyErgodic P π) (hπ : P.Invariant π) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure 𝒳}
      [IsProbabilityMeasure μ] {Y : ℕ → Ω' → 𝒳} {Q' : Measure Ω'},
      IsMarkovScheme Y μ P Q' → ∀ N : ℕ, 0 < N → totalMSE (lookAheadEst P Y k N) π Q' ≤ C / N := by
  obtain ⟨B, hB0, hbias⟩ := rem_2_2_uniform_bias_bound hP k
  obtain ⟨E, hE_lim, hvar⟩ := rem_2_2_uniform_variance_bound hP hπ k
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((tendsto_order.mp hE_lim).2 1 zero_lt_one)
  let N₁ := max N₀ 1
  let M_E := max 1 ((Finset.range N₁).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ E)
  have hE_le (N : ℕ) : E N ≤ M_E := by
    by_cases hN : N < N₁
    · exact (Finset.le_sup' E (Finset.mem_range.mpr hN)).trans (le_max_right _ _)
    · exact (hN₀ N (le_trans (le_max_left N₀ 1) (not_lt.mp hN))).le.trans (le_max_left _ _)
  let V₀ := ∑' x : 𝒳, asymptoticVarPt P π k x
  have hV₀0 : 0 ≤ V₀ := tsum_nonneg fun x ↦ asymptoticVarPt_nonneg hP hπ k x
  refine ⟨B + V₀ + max M_E 0, by positivity, fun {_} _ {μ} _ {Y} {Q'} hY N hN ↦ ?_⟩
  have := hY.isProbabilityMeasure
  rw [totalMSE_eq_totalSqBias_add_totalVariance (fun x ↦ memLp_lookAheadEst hY k N x)
    (summable_sq_pointwiseBias_lookAheadEst_of_isMarkovScheme hY k N)
    (summable_variance_lookAheadEst_of_isMarkovScheme hY k N)]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hb : totalSqBias (lookAheadEst P Y k N) π Q' ≤ B / N := (hbias hY N hN).trans
    (div_le_div_of_nonneg_left hB0 hN_pos (le_self_pow₀ (by exact_mod_cast hN) (by norm_num)))
  have hv : totalVariance (lookAheadEst P Y k N) Q' ≤ (V₀ + max M_E 0) / N := by
    have h1 := (abs_sub_le_iff.mp (hvar hY N hN)).1
    have h2 : (N : ℝ)⁻¹ * E N ≤ (N : ℝ)⁻¹ * max M_E 0 :=
      mul_le_mul_of_nonneg_left ((hE_le N).trans (le_max_left _ _)) (by positivity)
    linarith [show (V₀ + max M_E 0) / (N : ℝ) = (N : ℝ)⁻¹ * V₀ + (N : ℝ)⁻¹ * max M_E 0 by ring]
  linarith [show (B + V₀ + max M_E 0) / (N : ℝ) = B / N + (V₀ + max M_E 0) / N by ring]

private lemma mem_span_l2_bound {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    ∃ (r : ℕ) (b : Fin r → EuclideanSpace ℝ (Fin d)) (C : ℝ), (∀ i, b i ∈ S) ∧ 0 ≤ C ∧
      ∀ v ∈ Submodule.span ℝ S, ∃ c : Fin r → ℝ,
        v = ∑ i, c i • b i ∧ ∑ i, c i ^ 2 ≤ C * ‖v‖ ^ 2 := by
  classical
  obtain ⟨bset, hsub, hspan, hli⟩ := exists_linearIndependent ℝ S
  have : Finite bset := hli.finite; let _inst : Fintype bset := Fintype.ofFinite bset
  let r := Fintype.card bset; let e := (Fintype.equivFin bset).symm
  let b : Fin r → EuclideanSpace ℝ (Fin d) := fun i ↦ (e i).1
  let L : (Fin r → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun c ↦ ∑ i, c i • b i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.mpr fun c hc ↦ funext
    (Fintype.linearIndependent_iff.mp (hli.comp (fun i ↦ e i) e.injective) c hc)
  obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith L hker
  refine ⟨r, b, (r : ℝ) * (K : ℝ) ^ 2, fun i ↦ hsub (e i).2, by positivity, fun v hv ↦ ?_⟩
  have hrg : Set.range b = bset := by
    ext x; exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp [b]⟩⟩
  rw [← hspan, ← hrg, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, rfl⟩ := hv; refine ⟨c, rfl, ?_⟩
  have hpi (i : Fin r) : |c i| ≤ (K : ℝ) * ‖L c‖ :=
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm c i).trans (by
      simpa only [dist_zero_right, NNReal.coe_zero, map_zero, dist_eq_norm, sub_zero] using
        hK.le_mul_dist c 0)
  calc ∑ i : Fin r, c i ^ 2 ≤ ∑ _i : Fin r, ((K : ℝ) * ‖L c‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
        by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpi i) 2
    _ = (r : ℝ) * (K : ℝ) ^ 2 * ‖L c‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

private theorem exists_grad_l2_bound_of_conditionB {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    [Countable 𝒳] [MeasurableSingletonClass 𝒳] {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳}
    {π : Measure 𝒳} [IsProbabilityMeasure π] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ_star : EuclideanSpace ℝ (Fin d)} {k : ℕ} [IsMarkovKernel (P θ_star)]
    (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ)) (hB : ConditionB P π Θ θ_star k) :
    ∃ C_V ≥ (0 : ℝ), ∀ θ ∈ Θ,
      Summable (fun x : 𝒳 ↦ (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
        ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2) ∧
      Real.sqrt (∑' x : 𝒳, (((P θ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
        ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2) ≤ C_V * ‖θ - θ_star‖ := by
  obtain ⟨r, b, C_b, hbS, hCb, hrep⟩ := mem_span_l2_bound (S := (fun θ ↦ θ - θ_star) '' Θ)
  rw [conditionB_def] at hB; obtain ⟨C_rem, hCrem_pos, hrem⟩ := hB.2.2.2
  have hb_sum (i : Fin r) : Summable fun x : 𝒳 ↦ ⟪kernelPiGrad P π k θ_star x, b i⟫_ℝ ^ 2 := by
    obtain ⟨θi, hθi, hbi⟩ := hbS i; rw [← hbi]; exact (hrem θi hθi).2.1
  let K_g := C_b * ∑ i : Fin r, ∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, b i⟫_ℝ ^ 2
  refine ⟨Real.sqrt (K_g + C_rem + 2), Real.sqrt_nonneg _, fun θ hθ ↦ ⟨(hrem θ hθ).1, ?_⟩⟩
  rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  refine Real.sqrt_le_sqrt ?_; rw [mul_pow, Real.sq_sqrt (by positivity)]
  by_cases hnorm : ‖θ - θ_star‖ ≤ 1
  · obtain ⟨c, hc_eq, hc_bd⟩ := hrep (θ - θ_star) (Submodule.subset_span ⟨θ, hθ, rfl⟩)
    have hgrad_le : ∑' x : 𝒳, ⟪kernelPiGrad P π k θ_star x, θ - θ_star⟫_ℝ ^ 2 ≤
        K_g * ‖θ - θ_star‖ ^ 2 := by
      refine ((hrem θ hθ).2.1.tsum_le_tsum (fun x ↦ by
        rw [hc_eq, inner_sum]; simp_rw [inner_smul_right]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c _)
        ((summable_sum fun i _ ↦ hb_sum i).mul_left _)).trans ?_
      rw [tsum_mul_left, Summable.tsum_finsetSum fun i _ ↦ hb_sum i]
      exact (mul_le_mul_of_nonneg_right hc_bd (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦
        sq_nonneg _)).trans_eq (by dsimp only [K_g]; ring)
    have hdiff := (abs_sub_le_iff.mp (hrem θ hθ).2.2).1
    have hcube : ‖θ - θ_star‖ ^ 3 ≤ ‖θ - θ_star‖ ^ 2 := by
      rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hnorm
    linarith [mul_le_mul_of_nonneg_left hcube hCrem_pos.le, sq_nonneg ‖θ - θ_star‖]
  · have := hMarkov θ hθ; have h1 : 1 ≤ ‖θ - θ_star‖ := (not_le.mp hnorm).le
    have hge1 : 1 ≤ ‖θ - θ_star‖ ^ 2 := by nlinarith
    have hKg0 : 0 ≤ K_g := mul_nonneg hCb
      (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
    exact (tsum_prob_sub_sq_le_two _ _).trans (by
      calc (2 : ℝ) ≤ (K_g + C_rem + 2) * 1 := by linarith
        _ ≤ (K_g + C_rem + 2) * ‖θ - θ_star‖ ^ 2 := mul_le_mul_of_nonneg_left hge1 (by positivity))

/-- Under stationary `IsMarkovScheme X π (P θ_star) Q` (`(P θ_star).Invariant π`), the tail
oracle estimator has the exact same total MSE as `lookAheadEst (P θ_star) X k (n - m n)`. -/
theorem totalMSE_tailOracleLookAheadEst_eq_lookAheadEst {d : ℕ} {𝒳 Ω : Type*}
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {θ_star : EuclideanSpace ℝ (Fin d)}
    [IsMarkovKernel (P θ_star)] {π : Measure 𝒳} [IsProbabilityMeasure π]
    (hinv : (P θ_star).Invariant π) {X : ℕ → Ω → 𝒳} {Q : Measure Ω}
    (hX : IsMarkovScheme X π (P θ_star) Q) (m : ℕ → ℕ) (k n : ℕ) :
    totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q =
      totalMSE (lookAheadEst (P θ_star) X k (n - m n)) π Q := by
  have := hX.isProbabilityMeasure
  obtain ⟨Z, hZ_meas, hZ_ae, hZ_law⟩ := exists_measurable_path_ae_eq hX
  let N := n - m n; let M := m n
  have hshift_law : HasLaw (processShift Z M) (markovChainLaw π (P θ_star)) Q := by
    refine ⟨(measurable_processShift fun _ ↦ hZ_meas _).aemeasurable, ?_⟩
    rw [processShift_eq_shift_iterate, ← Measure.map_map (measurable_shift_iterate M)
      (Measurable.of_eval hZ_meas), hZ_law.map_eq, Measure.markovChainLaw_map_shift_iterate,
      hinv.pow_comp M]
  have hpt (x : 𝒳) : pointwiseMSE (tailOracleLookAheadEst P θ_star X m k n x) (π.real {x}) Q =
      pointwiseMSE (lookAheadEst (P θ_star) X k N x) (π.real {x}) Q := by
    let F : (ℕ → 𝒳) → ℝ := fun y ↦ ((N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
      lookAheadContrib (P θ_star) k x (y (i - 1)) - π.real {x}) ^ 2
    have hF : Measurable F := ((measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_lookAheadContrib (P θ_star) k x).comp (measurable_pi_apply _))).sub
      measurable_const).pow_const 2
    have hL : (fun ω ↦ (tailOracleLookAheadEst P θ_star X m k n x ω - π.real {x}) ^ 2) =ᵐ[Q]
        (F ∘ processShift Z M) := hZ_ae.mono fun ω hω ↦ by
      simp only [Function.comp_apply, F, tailOracleLookAheadEst_eq_lookAheadEst_shift,
        lookAheadEst_def]; congr 3; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := (Finset.mem_Icc.mp hi).1
      rw [processShift_apply, show m n + i = M + (i - 1) + 1 by omega, ← hω (M + (i - 1))]
    have hR : (fun ω ↦ (lookAheadEst (P θ_star) X k N x ω - π.real {x}) ^ 2) =ᵐ[Q]
        (F ∘ fun ω j ↦ Z j ω) := hZ_ae.mono fun ω hω ↦ by
      simp only [Function.comp_apply, F, lookAheadEst_def]; congr 3
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hω (i - 1), Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1]
    rw [pointwiseMSE_def, pointwiseMSE_def, integral_congr_ae hL, integral_congr_ae hR,
      hshift_law.integral_comp hF.aestronglyMeasurable,
      hZ_law.integral_comp hF.aestronglyMeasurable]
  rw [totalMSE_def, totalMSE_def]; exact tsum_congr hpt

end ExpansionHelpers

/-! ### 3. Theorem 3.1: Asymptotic Expansion of the Plug-In Look-Ahead MSE -/

section Theorem3_1

variable {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Countable 𝒳] [MeasurableSingletonClass 𝒳]
  [MeasurableSpace Ω]

private lemma ae_of_ae_inv_smul_restrict {Q : Measure Ω} {A : Set Ω} {p : Ω → Prop}
    (hp : ∀ᵐ ω ∂Q, p ω) : ∀ᵐ ω ∂((Q A)⁻¹ • Q.restrict A), p ω := by
  rw [ae_iff] at hp ⊢
  rw [_root_.smul_apply, smul_eq_mul,
    nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le A _).trans hp.le), mul_zero]

omit [Countable 𝒳] in
private lemma conditional_tail_markov {P₀ : Kernel 𝒳 𝒳} [IsMarkovKernel P₀] {π : Measure 𝒳}
    [IsProbabilityMeasure π] {Q : Measure Ω} [IsProbabilityMeasure Q] {Z : ℕ → Ω → 𝒳}
    (hZ_meas : ∀ m, Measurable (Z m)) (hZ_law : HasLaw (fun ω m ↦ Z m ω) (markovChainLaw π P₀) Q)
    {M n : ℕ} (hm_pos : 0 < M) (hmn : M < n) (w : Fin M → 𝒳)
    (hw0 : Q ((fun ω (i : Fin M) ↦ Z i.1 ω) ⁻¹' {w}) ≠ 0) :
    let A := (fun ω (i : Fin M) ↦ Z i.1 ω) ⁻¹' {w}
    let Q_w := (Q A)⁻¹ • Q.restrict A
    let Y_tail : ℕ → Ω → 𝒳 := fun i ω ↦ if i = 0 then Z 0 ω else Z (M + (i - 1)) ω
    let emp' : Ω → Measure 𝒳 := fun ω ↦
      tailEmpiricalMeasure (fun i ω ↦ if i = 0 then Z 0 ω else Z (i - 1) ω) M n ω
    IsProbabilityMeasure Q_w ∧ IsMarkovScheme Y_tail (P₀ (w ⟨M - 1, by omega⟩)) P₀ Q_w ∧
      (∀ᵐ ω ∂Q_w, (fun i : Fin M ↦ Z i.1 ω) = w ∧
        ∀ y : 𝒳, (emp' ω).real {y} = lookAheadEst P₀ Y_tail 0 (n - M) y ω) := by
  intro A Q_w Y_tail emp'; obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  have hprob : IsProbabilityMeasure Q_w := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply .univ, Set.univ_inter,
      ENNReal.inv_mul_cancel hw0 (measure_ne_top Q _)]⟩
  have hA_m : MeasurableSet A :=
    (measurable_pi_iff.mpr fun i ↦ hZ_meas i.1) (measurableSet_singleton w)
  have hshift := hZ_law.markovChainLaw_restrict_map_processShift hZ_meas r
    (⟨{w}, measurableSet_singleton w, rfl⟩ : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (r + 1)) ↦ Z i.1 ω) inferInstance] A)
  have hdir : (Q.restrict A).map (Z r) = Q A • Measure.dirac (w (Fin.last r)) := by
    ext s hs; rw [Measure.map_apply (hZ_meas r) hs, _root_.smul_apply, smul_eq_mul,
      Measure.restrict_apply ((hZ_meas r) hs), Measure.dirac_apply' _ hs]
    by_cases hw_mem : w (Fin.last r) ∈ s
    · simp only [hw_mem, Set.indicator_of_mem, Pi.one_apply, mul_one]; congr 1; ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, A, Set.mem_singleton_iff,
        and_iff_right_iff_imp]; intro hω
      have hZeq : Z r ω = w (Fin.last r) := congr_fun hω (Fin.last r); rwa [hZeq]
    · rw [Set.indicator_of_notMem hw_mem, mul_zero, show Z r ⁻¹' s ∩ A = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦
          hw_mem ((congr_fun h2 (Fin.last r)) ▸ h1), measure_empty]
  have hmc : markovChainLaw (Q A • Measure.dirac (w (Fin.last r))) P₀ =
      Q A • markovChainLaw (Measure.dirac (w (Fin.last r))) P₀ := by
    rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
    ext s hs; simp [Measure.bind_apply hs P₀.markovChainKernel.aemeasurable]
  rw [hdir, hmc] at hshift
  have hsmul : (Q_w.map fun ω m ↦ Y_tail (m + 1) ω) = markovChainLaw (P₀ (w (Fin.last r))) P₀ := by
    rw [show (fun ω m ↦ Y_tail (m + 1) ω) = (shift 𝒳)^[1] ∘ (processShift Z r) by
        ext ω m; simp [Y_tail, processShift_apply, add_assoc, add_comm 1 m],
      ← Measure.map_map (measurable_shift_iterate 1) (measurable_processShift fun _ ↦ hZ_meas _),
      show Q_w = (Q A)⁻¹ • Q.restrict A from rfl,
      Measure.map_smul _ (measurable_processShift fun _ ↦ hZ_meas _).aemeasurable,
      Measure.map_smul _ (measurable_shift_iterate 1).aemeasurable, hshift,
      Measure.map_smul _ (measurable_shift_iterate 1).aemeasurable,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind P₀.measurable,
      smul_smul, ENNReal.inv_mul_cancel hw0 (measure_ne_top Q _), one_smul]
  have hAe : ∀ᵐ ω ∂Q_w, ω ∈ A := by
    rw [ae_iff]; change Q_w Aᶜ = 0
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply hA_m.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  refine ⟨hprob, isMarkovScheme_iff.mpr ⟨(Measurable.of_eval fun _ ↦ hZ_meas _).aemeasurable,
    hsmul⟩, hAe.mono fun ω hω ↦ ⟨hω, fun y ↦ ?_⟩⟩
  rw [lookAheadEst_eq_bind_empiricalMeasure P₀ Y_tail 0 (Nat.sub_pos_of_lt hmn) y ω, pow_zero,
    Kernel.one_def, Measure.id_comp]; congr 2
  simp only [emp', tailEmpiricalMeasure_def, empiricalMeasure_def]; congr 1
  refine Finset.sum_nbij' (· - (r + 1)) (· + (r + 1))
    (fun _ hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun _ hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
    (fun _ hi ↦ by have := Finset.mem_Icc.mp hi; omega) (fun _ _ ↦ by omega) fun i hi ↦ by
      have := Finset.mem_Icc.mp hi
      simp [Y_tail, show i ≠ 0 by omega, show i - (r + 1) ≠ 0 by omega,
        show r + 1 + (i - (r + 1) - 1) = i - 1 by omega]

private lemma integral_U_atom_eq_bind_sub {P₀ P_φ : Kernel 𝒳 𝒳} [IsMarkovKernel P₀]
    [IsMarkovKernel P_φ] {π μ₀ : Measure 𝒳} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀]
    {Q_w : Measure Ω} [IsProbabilityMeasure Q_w] {Y_tail : ℕ → Ω → 𝒳}
    (hQw_mc : IsMarkovScheme Y_tail μ₀ P₀ Q_w) (hY_meas : ∀ m, Measurable (Y_tail m))
    {emp' : Ω → Measure 𝒳} (hemp_prob : ∀ ω, IsProbabilityMeasure (emp' ω)) {N : ℕ}
    (hemp_eq : ∀ᵐ ω ∂Q_w, ∀ y : 𝒳, (emp' ω).real {y} = lookAheadEst P₀ Y_tail 0 N y ω)
    (hN_pos : 0 < N) (k : ℕ) (x : 𝒳) :
    let ν_w : Measure 𝒳 := (N : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc 1 N, (P₀ ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ₀
    IsProbabilityMeasure ν_w ∧
      ∫ ω, (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
        ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ∂Q_w =
        ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν_w).real {x} - ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} ∧
      l2DistMeasure ν_w π = Real.sqrt (totalSqBias (lookAheadEst P₀ Y_tail 0 N) π Q_w) := by
  intro ν_w; have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hν_prob : IsProbabilityMeasure ν_w := ⟨by
    rw [_root_.smul_apply, smul_eq_mul, finset_sum_apply_measure,
      Finset.sum_congr rfl fun _ _ ↦ measure_univ, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_one,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hN_pos.ne') (ENNReal.natCast_ne_top N)]⟩
  have hν_real (y : 𝒳) : ν_w.real {y} = (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N,
      ((P₀ ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ₀).real {y} := by
    simp only [ν_w, Measure.real, _root_.smul_apply, smul_eq_mul, finset_sum_apply_measure,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    exact congrArg _ (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _)
  have hU_bind : (fun ω ↦ ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
      ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) =ᵐ[Q_w] fun ω ↦
      ∑' y : 𝒳, (lookAheadEst P₀ Y_tail 0 N y ω - π.real {y}) * lookAheadContrib P_φ k x y := by
    filter_upwards [hemp_eq] with ω heω
    have := hemp_prob ω; rw [bind_pow_real_singleton, bind_pow_real_singleton]
    have hs (μ : Measure 𝒳) [IsProbabilityMeasure μ] :=
      summable_measureReal_mul_bdd μ (abs_lookAheadContrib_le_one P_φ k x)
    rw [← (hs (emp' ω)).tsum_sub (hs π)]; exact tsum_congr fun y ↦ by rw [heω y]; ring
  have hY_meas' (y : 𝒳) : Measurable fun ω ↦ lookAheadEst P₀ Y_tail 0 N y ω - π.real {y} := by
    simp_rw [lookAheadEst_def]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_lookAheadContrib P₀ 0 y).comp (hY_meas i))).sub measurable_const
  have hle_y (ω : Ω) (y : 𝒳) :
      |((empiricalMeasure Y_tail N ω).real {y} - π.real {y}) * lookAheadContrib P_φ k x y| ≤
        |(empiricalMeasure Y_tail N ω).real {y} - π.real {y}| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_lookAheadContrib_le_one _ _ _ _)
  have hs_y := integral_tsum_of_abs_sum_le (Q := Q_w)
    (f := fun y ω ↦ (lookAheadEst P₀ Y_tail 0 N y ω - π.real {y}) * lookAheadContrib P_φ k x y)
    (fun y ↦ ((hY_meas' y).mul_const _).aestronglyMeasurable) (.of_forall fun ω ↦ by
      have := isProbabilityMeasure_empiricalMeasure Y_tail hN_pos ω
      simp_rw [lookAheadEst_zero_eq_empiricalMeasure P₀ Y_tail hN_pos]
      exact (summable_abs_measureReal_singleton_sub (μ := empiricalMeasure Y_tail N ω)
        (ν := π)).of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hle_y ω)) (integrable_const (2 : ℝ))
    (.of_forall fun ω ↦ by
      have := isProbabilityMeasure_empiricalMeasure Y_tail hN_pos ω
      simp_rw [lookAheadEst_zero_eq_empiricalMeasure P₀ Y_tail hN_pos]
      have hs1 : Summable fun y : 𝒳 ↦ |(empiricalMeasure Y_tail N ω).real {y} - π.real {y}| :=
        summable_abs_measureReal_singleton_sub
      refine ((hs1.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hle_y ω)).tsum_le_tsum
        (hle_y ω) hs1).trans ?_
      rw [← tvDist_eq_tsum_abs_singleton]; exact tvDist_le_add.trans_eq (by simp; norm_num))
  have hsub_y (y : 𝒳) : ∫ ω, (lookAheadEst P₀ Y_tail 0 N y ω - π.real {y}) *
      lookAheadContrib P_φ k x y ∂Q_w =
      (ν_w.real {y} - π.real {y}) * lookAheadContrib P_φ k x y := by
    rw [integral_mul_const, integral_sub ((memLp_lookAheadEst hQw_mc 0 N y).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_lookAheadEst_eq_of_isMarkovScheme_nonstationary hQw_mc 0 N y, hν_real y]; simp
  refine ⟨hν_prob, ?_, ?_⟩
  · rw [integral_congr_ae hU_bind, hs_y.2.2, bind_pow_real_singleton, bind_pow_real_singleton]
    simp_rw [hsub_y]; exact tsum_sub_measureReal_mul ν_w π (abs_lookAheadContrib_le_one P_φ k x)
  · rw [l2DistMeasure_def, totalSqBias_def]; congr 1; refine tsum_congr fun y ↦ ?_
    rw [pointwiseBias_lookAheadEst_eq_of_isMarkovScheme π hQw_mc 0 hN_pos y, hν_real y]
    simp_rw [add_zero]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show N + 1 - 1 = N by omega,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_real_pos.ne', one_mul]

omit [Countable 𝒳] [MeasurableSingletonClass 𝒳] in
private lemma mse_diff_expansion_eq {Q : Measure Ω} {plug orac : 𝒳 → Ω → ℝ} {π : Measure 𝒳}
    {U V U₀ W G_sq : Ω → 𝒳 → ℝ} (hW_eq : ∀ ω x, W ω x = U ω x - U₀ ω x)
    (hplug_eq : ∀ x, (fun ω ↦ plug x ω - π.real {x}) =ᵐ[Q] fun ω ↦ U ω x + V ω x)
    (horac_eq : ∀ x, (fun ω ↦ orac x ω - π.real {x}) =ᵐ[Q] fun ω ↦ U₀ ω x)
    (hU_sum : ∀ ω, Summable fun x ↦ U ω x ^ 2) (hV_sum : ∀ ω, Summable fun x ↦ V ω x ^ 2)
    (hU₀_sum : ∀ ω, Summable fun x ↦ U₀ ω x ^ 2) (hW_sum : ∀ ω, Summable fun x ↦ W ω x ^ 2)
    (hUV_sum : ∀ ω, Summable fun x ↦ |U ω x * V ω x|)
    (hUW_sum : ∀ ω, Summable fun x ↦ |U₀ ω x * W ω x|)
    (hs_U : Integrable (fun ω ↦ ∑' x, U ω x ^ 2) Q) (hs_V : Integrable (fun ω ↦ ∑' x, V ω x ^ 2) Q)
    (hs_U₀_int : Integrable (fun ω ↦ ∑' x, U₀ ω x ^ 2) Q)
    (hs_U₀_eq : ∫ ω, ∑' x, U₀ ω x ^ 2 ∂Q = ∑' x, ∫ ω, U₀ ω x ^ 2 ∂Q)
    (hs_W : Integrable (fun ω ↦ ∑' x, W ω x ^ 2) Q)
    (hs_UV : Integrable (fun ω ↦ ∑' x, U ω x * V ω x) Q)
    (hs_UW : Integrable (fun ω ↦ ∑' x, U₀ ω x * W ω x) Q)
    (hs_UV_sq : ∫ ω, ∑' x, (U ω x + V ω x) ^ 2 ∂Q = ∑' x, ∫ ω, (U ω x + V ω x) ^ 2 ∂Q) :
    totalMSE plug π Q - totalMSE orac π Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q =
      (∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q) +
        2 * (∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q) +
        (∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q) + 2 * (∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q) := by
  have hsq (a b : 𝒳 → ℝ) (ha : Summable fun x ↦ a x ^ 2) (hb : Summable fun x ↦ b x ^ 2)
      (hab : Summable fun x ↦ |a x * b x|) :
      ∑' x : 𝒳, (a x + b x) ^ 2 = (∑' x, a x ^ 2) + (∑' x, b x ^ 2) + 2 * ∑' x, a x * b x := by
    simp_rw [add_sq, mul_assoc]; have h2 := hab.of_abs.mul_left 2
    rw [(ha.add h2).tsum_add hb, ha.tsum_add h2, tsum_mul_left]; ring
  have h_orac : totalMSE orac π Q = ∫ ω, ∑' x : 𝒳, U₀ ω x ^ 2 ∂Q := by
    rw [totalMSE_def, hs_U₀_eq]
    exact tsum_congr fun x ↦ by
      rw [pointwiseMSE_def]; exact integral_congr_ae ((horac_eq x).mono fun _ h ↦ by simp [h])
  have h_plug : totalMSE plug π Q = (∫ ω, ∑' x : 𝒳, U ω x ^ 2 ∂Q) +
      (∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q) + 2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q := by
    rw [totalMSE_def, show (∑' x : 𝒳, pointwiseMSE (plug x) (π.real {x}) Q) =
        ∑' x : 𝒳, ∫ ω, (U ω x + V ω x) ^ 2 ∂Q from tsum_congr fun x ↦ by
          rw [pointwiseMSE_def]; exact integral_congr_ae ((hplug_eq x).mono fun _ h ↦ by simp [h]),
      ← hs_UV_sq]
    simp_rw [fun ω ↦ hsq (U ω) (V ω) (hU_sum ω) (hV_sum ω) (hUV_sum ω)]
    have h1 : Integrable (fun ω ↦ (∑' x : 𝒳, U ω x ^ 2) + ∑' x : 𝒳, V ω x ^ 2) Q := hs_U.add hs_V
    rw [integral_add h1 (hs_UV.const_mul 2), integral_add hs_U hs_V, integral_const_mul]
  have h_U : ∫ ω, ∑' x : 𝒳, U ω x ^ 2 ∂Q = totalMSE orac π Q +
      (∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q) + 2 * ∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q := by
    simp_rw [show ∀ ω x, U ω x ^ 2 = (U₀ ω x + W ω x) ^ 2 from fun ω x ↦ by rw [hW_eq ω x]; ring,
      fun ω ↦ hsq (U₀ ω) (W ω) (hU₀_sum ω) (hW_sum ω) (hUW_sum ω), h_orac]
    have h1 : Integrable (fun ω ↦ (∑' x : 𝒳, U₀ ω x ^ 2) + ∑' x : 𝒳, W ω x ^ 2) Q :=
      hs_U₀_int.add hs_W
    rw [integral_add h1 (hs_UW.const_mul 2), integral_add hs_U₀_int hs_W, integral_const_mul]
  rw [h_plug, h_U]; ring

private lemma atom_W_sq_integral_le {P₀ P_φ : Kernel 𝒳 𝒳} [IsMarkovKernel P₀] [IsMarkovKernel P_φ]
    {π : Measure 𝒳} [IsProbabilityMeasure π] {Q_w : Measure Ω} [IsProbabilityMeasure Q_w]
    {Y_tail : ℕ → Ω → 𝒳} (hY_meas : ∀ m, Measurable (Y_tail m)) {emp' : Ω → Measure 𝒳}
    (hemp_prob : ∀ ω, IsProbabilityMeasure (emp' ω)) {N k : ℕ} (hN_pos : 0 < N)
    (hemp_eq : ∀ᵐ ω ∂Q_w, ∀ y : 𝒳, (emp' ω).real {y} = lookAheadEst P₀ Y_tail 0 N y ω)
    {W_w : Ω → 𝒳 → ℝ}
    (hW_eq : ∀ ω x, W_w ω x = (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
      ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) -
      (((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} - ((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}))
    (hW_int : Integrable (fun ω ↦ ∑' x : 𝒳, W_w ω x ^ 2) Q_w) {L C₀ : ℝ} (hL : 0 ≤ L)
    (hres_lip : residualNorm (kernelDiff P_φ P₀ k) ≤ ENNReal.ofReal L)
    (hmse0 : totalMSE (lookAheadEst P₀ Y_tail 0 N) π Q_w ≤ C₀ / (N : ℝ)) :
    ∫ ω, ∑' x : 𝒳, W_w ω x ^ 2 ∂Q_w ≤ L ^ 2 * (C₀ / (N : ℝ)) := by
  have hY_meas' (y : 𝒳) : Measurable fun ω ↦ lookAheadEst P₀ Y_tail 0 N y ω - π.real {y} := by
    simp_rw [lookAheadEst_def]
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_lookAheadContrib P₀ 0 y).comp (hY_meas i))).sub measurable_const
  have hs_emp := integral_tsum_prob_sub_sq (Q := Q_w) (μ := fun ω ↦ empiricalMeasure Y_tail N ω)
    (ν := fun _ ↦ π) (fun ω ↦ isProbabilityMeasure_empiricalMeasure Y_tail hN_pos ω)
    (fun _ ↦ inferInstance) fun y ↦ by
      simpa only [lookAheadEst_zero_eq_empiricalMeasure P₀ Y_tail hN_pos] using hY_meas' y
  have hpt (ω : Ω) :
      ∑' x : 𝒳, W_w ω x ^ 2 ≤ L ^ 2 * ∑' y : 𝒳, ((emp' ω).real {y} - π.real {y}) ^ 2 := by
    have := hemp_prob ω
    obtain ⟨_, hbd⟩ := l2Norm_bind_diff_sub_le (P₁ := P_φ) (P₂ := P₀) (k := k)
      (hres_lip.trans_lt ENNReal.ofReal_lt_top) (emp' ω) π
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hbd.trans (mul_le_mul_of_nonneg_right
      (ENNReal.toReal_le_of_le_ofReal hL hres_lip) (l2DistMeasure_nonneg _ _))) 2
    rw [Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), mul_pow, l2DistMeasure_def,
      Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)] at hsq
    exact hsq.trans_eq' (tsum_congr fun x ↦ by rw [hW_eq ω x])
  have h_emp_eq : (fun ω ↦ ∑' y : 𝒳, ((empiricalMeasure Y_tail N ω).real {y} - π.real {y}) ^ 2) =
      fun ω ↦ ∑' y : 𝒳, (lookAheadEst P₀ Y_tail 0 N y ω - π.real {y}) ^ 2 := by
    ext ω; exact tsum_congr fun y ↦ by rw [lookAheadEst_zero_eq_empiricalMeasure P₀ Y_tail hN_pos]
  calc ∫ ω, ∑' x : 𝒳, W_w ω x ^ 2 ∂Q_w
      ≤ ∫ ω, L ^ 2 * ∑' y : 𝒳, (lookAheadEst P₀ Y_tail 0 N y ω - π.real {y}) ^ 2 ∂Q_w :=
        integral_mono_ae hW_int ((h_emp_eq ▸ hs_emp.1).const_mul _) (hemp_eq.mono fun ω heω ↦
          (hpt ω).trans_eq (congrArg (L ^ 2 * ·) (tsum_congr fun y ↦ by rw [heω y])))
    _ = L ^ 2 * totalMSE (lookAheadEst P₀ Y_tail 0 N) π Q_w := by
        rw [integral_const_mul, totalMSE_def, ← h_emp_eq, hs_emp.2.2]
        simp_rw [pointwiseMSE_def, lookAheadEst_zero_eq_empiricalMeasure P₀ Y_tail hN_pos]
    _ ≤ L ^ 2 * (C₀ / (N : ℝ)) := mul_le_mul_of_nonneg_left hmse0 (sq_nonneg _)

private lemma atom_UV_integral_abs_le {P₀ P_φ : Kernel 𝒳 𝒳} [IsMarkovKernel P₀]
    [IsMarkovKernel P_φ] {π μ₀ : Measure 𝒳} [IsProbabilityMeasure π] [IsProbabilityMeasure μ₀]
    {Q_w : Measure Ω} [IsProbabilityMeasure Q_w] {Y_tail : ℕ → Ω → 𝒳}
    (hQw_mc : IsMarkovScheme Y_tail μ₀ P₀ Q_w) (hY_meas : ∀ m, Measurable (Y_tail m))
    {emp' : Ω → Measure 𝒳} (hemp_prob : ∀ ω, IsProbabilityMeasure (emp' ω)) {N k : ℕ}
    (hN_pos : 0 < N)
    (hemp_eq : ∀ᵐ ω ∂Q_w, ∀ y : 𝒳, (emp' ω).real {y} = lookAheadEst P₀ Y_tail 0 N y ω)
    (hU_meas : ∀ x : 𝒳, Measurable fun ω ↦ ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
      ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x})
    {M_A B₀ v_norm : ℝ} (hMA : 0 ≤ M_A) (hB₀ : 0 ≤ B₀) (hv_sum : Summable fun x : 𝒳 ↦
      (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} - ((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2)
    (hres_A : residualNorm (kernelEntry P_φ k) ≤ ENNReal.ofReal M_A)
    (hbias0 : totalSqBias (lookAheadEst P₀ Y_tail 0 N) π Q_w ≤ B₀ / (N : ℝ) ^ 2)
    (hv_bd : Real.sqrt (∑' x : 𝒳, (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
      ((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ^ 2) ≤ v_norm) :
    |∫ ω, ∑' x : 𝒳, (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
        ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) *
      (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} - ((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ∂Q_w| ≤
      M_A * Real.sqrt B₀ / (N : ℝ) * v_norm := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure π
  let U_w : Ω → 𝒳 → ℝ := fun ω x ↦
    ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} - ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}
  let v_w : 𝒳 → ℝ := fun x ↦
    ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} - ((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}
  have hs_UV := integral_tsum_mul_of_sum_sq_le (Q := Q_w) (M := 4) (a := U_w) (b := fun _ ↦ v_w)
    hU_meas (fun _ ↦ measurable_const)
    (fun ω ↦ by have := hemp_prob ω; exact summable_sq_measureReal_sub _ _) (fun _ ↦ hv_sum)
    fun ω ↦ by
      have := hemp_prob ω
      linarith [tsum_prob_sub_sq_le_two ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω)
        ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π),
        tsum_prob_sub_sq_le_two ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π) ((P₀ ^ k : Kernel 𝒳 𝒳) ∘ₘ π)]
  let ν_w := (N : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.Icc 1 N, (P₀ ^ (i - 1) : Kernel 𝒳 𝒳) ∘ₘ μ₀
  have hU_eq (x : 𝒳) := integral_U_atom_eq_bind_sub (P_φ := P_φ) (π := π) (μ₀ := μ₀) hQw_mc
    hY_meas hemp_prob hemp_eq hN_pos k x
  have hν_prob := (hU_eq x₀).1; change |∫ ω, ∑' x : 𝒳, U_w ω x * v_w x ∂Q_w| ≤ _
  rw [hs_UV.2.2, show (∑' x : 𝒳, ∫ ω, U_w ω x * v_w x ∂Q_w) = ∑' x : 𝒳,
      (((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν_w).real {x} - ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) *
        v_w x from
    tsum_congr fun x ↦ by rw [integral_mul_const]; exact congrArg (· * v_w x) (hU_eq x).2.1]
  obtain ⟨_, hcs⟩ := abs_tsum_mul_le_l2
    (summable_sq_measureReal_sub ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν_w) ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π))
    hv_sum
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hL2_nu : l2DistMeasure ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν_w) ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π) ≤
      M_A * (Real.sqrt B₀ / (N : ℝ)) := by
    refine ((l2DistMeasure_bind_sub_le (P := P_φ) (k := k) (hres_A.trans_lt ENNReal.ofReal_lt_top)
      ν_w π).trans (mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hMA hres_A)
      (l2DistMeasure_nonneg _ _))).trans (mul_le_mul_of_nonneg_left ?_ hMA)
    rw [(hU_eq x₀).2.2]
    exact (Real.sqrt_le_sqrt hbias0).trans_eq (by
      rw [Real.sqrt_div hB₀, Real.sqrt_sq hN_real_pos.le])
  refine hcs.trans ?_; rw [← l2DistMeasure_def]
  calc l2DistMeasure ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ ν_w) ((P_φ ^ k : Kernel 𝒳 𝒳) ∘ₘ π) *
        Real.sqrt (∑' x : 𝒳, v_w x ^ 2)
      ≤ (M_A * (Real.sqrt B₀ / (N : ℝ))) * v_norm :=
        mul_le_mul hL2_nu hv_bd (Real.sqrt_nonneg _) (by positivity)
    _ = M_A * Real.sqrt B₀ / (N : ℝ) * v_norm := by ring

private lemma measurable_bind_tailEmpirical {Z : ℕ → Ω → 𝒳} (hZ_meas : ∀ m, Measurable (Z m))
    {M N n : ℕ} (hMN : M + N = n) (hκf : (Fin M → 𝒳) → Kernel 𝒳 𝒳) (x : 𝒳) :
    Measurable fun ω ↦ (hκf (fun i : Fin M ↦ Z i.1 ω) ∘ₘ
      tailEmpiricalMeasure (fun i ω ↦ if i = 0 then Z 0 ω else Z (i - 1) ω) M n ω).real {x} := by
  let G : (Fin M → 𝒳) × (Fin N → 𝒳) → ℝ := fun p ↦
    (hκf p.1 ∘ₘ ((N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (p.2 j))).real {x}
  have hN_eq : n - M = N := by omega
  have heq : (fun ω ↦ (hκf (fun i : Fin M ↦ Z i.1 ω) ∘ₘ
      tailEmpiricalMeasure (fun i ω ↦ if i = 0 then Z 0 ω else Z (i - 1) ω) M n ω).real {x}) =
      G ∘ fun ω ↦ (fun i : Fin M ↦ Z i.1 ω, fun j : Fin N ↦ Z (M + j.1) ω) := by
    ext ω
    have hμ : tailEmpiricalMeasure (fun i ω ↦ if i = 0 then Z 0 ω else Z (i - 1) ω) M n ω =
        (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (Z (M + j.1) ω) := by
      rw [tailEmpiricalMeasure_def, hN_eq]; congr 1
      refine (Finset.sum_nbij (fun j : Fin N ↦ M + 1 + j.1)
        (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp only at h; omega))
        (fun i hi ↦ by have := Finset.mem_Icc.mp hi; exact ⟨⟨i - (M + 1), by omega⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩)
        (fun j _ ↦ by simp [show M + 1 + j.1 - 1 = M + j.1 by omega])).symm
    dsimp only [Function.comp_apply, G]; rw [hμ]
  rw [heq]; exact (measurable_of_countable G).comp ((measurable_pi_iff.mpr fun (i : Fin M) ↦
    hZ_meas i.1).prodMk (measurable_pi_iff.mpr fun (j : Fin N) ↦ hZ_meas _))

/-- **Theorem 3.1 (`thm:mse-expansion`)**, uniform non-asymptotic bound. -/
theorem thm_3_1_mse_expansion_bound {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳}
    {π : Measure 𝒳} [IsProbabilityMeasure π] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ) [IsMarkovKernel (P θ_star)]
    (hUE : IsUniformlyErgodic (P θ_star) π) (hinv : (P θ_star).Invariant π)
    (hA : ConditionA P Θ θ_star k) (hB : ConditionB P π Θ θ_star k)
    (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ)) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∃ C₃ ≥ (0 : ℝ),
      ∀ {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {X : ℕ → Ω' → 𝒳}
        {thetaHat : ℕ → Ω' → EuclideanSpace ℝ (Fin d)} {m : ℕ → ℕ} {n : ℕ},
        IsMarkovScheme X π (P θ_star) Q → 0 < m n → m n < n → (∀ ω, thetaHat (m n) ω ∈ Θ) →
        Measurable[MeasurableSpace.comap
          (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)) →
        MemLp (fun ω ↦ thetaHat (m n) ω - θ_star) 3 Q →
        |totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
            totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
            ∑' x : 𝒳, ∫ ω,
              ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q| ≤
          C₁ * (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
            C₂ * (Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)) +
            C₃ * ((∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ)) := by
  classical
  obtain ⟨M_A, hMA, hresA⟩ := hA.exists_pos_residualNorm_bound
  rw [conditionA_def] at hA; obtain ⟨Lip, hLip, hresLip⟩ := hA.2
  obtain ⟨C_V, hCV, hgrad_l2⟩ := exists_grad_l2_bound_of_conditionB hMarkov hB
  rw [conditionB_def] at hB; obtain ⟨C_rem, hCrem_pos, hremB⟩ := hB.2.2.2
  obtain ⟨B₀, hB₀, hbias0⟩ := rem_2_2_uniform_bias_bound hUE 0
  obtain ⟨C₀, hC₀, hmse0⟩ := exists_uniform_totalMSE_bound hUE hinv 0
  obtain ⟨C_orac, hCorac, hmse_k⟩ := exists_uniform_totalMSE_bound hUE hinv k
  let C₁ := C_rem; let C₃ := Lip ^ 2 * C₀
  let C₂ := 2 * M_A * Real.sqrt B₀ * C_V + 2 * Real.sqrt (C_orac * (Lip ^ 2 * C₀))
  refine ⟨C₁, hCrem_pos.le, C₂, by positivity, C₃, by positivity, ?_⟩
  intro Ω' _ Q X thetaHat m n hX hm_pos hmn hTheta hhat_meas hL3
  have := hX.isProbabilityMeasure
  let M := m n; let N := n - M
  have hMN : M + N = n := by dsimp only [M, N]; omega
  have hN_pos : 0 < N := Nat.sub_pos_of_lt hmn
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  obtain ⟨Z, hZ_meas, hZ_ae, hZ_law⟩ := exists_measurable_path_ae_eq hX
  let pref : Ω' → (Fin M → 𝒳) := fun ω i ↦ X (i.1 + 1) ω
  let pref' : Ω' → (Fin M → 𝒳) := fun ω i ↦ Z i.1 ω
  have hpref'_meas : Measurable pref' := measurable_pi_iff.mpr fun i ↦ hZ_meas i.1
  have hpref_ae : pref =ᵐ[Q] pref' := hZ_ae.mono fun _ hω ↦ funext fun i ↦ (hω i.1).symm
  obtain ⟨φ, hφ_eq, hφ_range⟩ := exists_comp_of_measurable_comap θ_star pref hhat_meas
  have hhat_ae : thetaHat M =ᵐ[Q] fun ω ↦ φ (pref' ω) :=
    hpref_ae.mono fun ω hω ↦ by dsimp only; rw [hφ_eq, hω]
  let emp' : Ω' → Measure 𝒳 := fun ω ↦
    tailEmpiricalMeasure (fun i ω ↦ if i = 0 then Z 0 ω else Z (i - 1) ω) M n ω
  have hemp'_prob (ω : Ω') : IsProbabilityMeasure (emp' ω) :=
    isProbabilityMeasure_tailEmpiricalMeasure _ hmn ω
  have hemp_ae : ∀ᵐ ω ∂Q, tailEmpiricalMeasure X M n ω = emp' ω := hZ_ae.mono fun ω hω ↦ by
    simp only [emp', tailEmpiricalMeasure_def]
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hi1 : 1 ≤ i := by have := (Finset.mem_Icc.mp hi).1; omega
    simp [show i ≠ 0 by omega, hω (i - 1), Nat.sub_add_cancel hi1]
  let θ_ae : Ω' → EuclideanSpace ℝ (Fin d) := fun ω ↦
    if φ (pref' ω) ∈ Θ then φ (pref' ω) else θ_star
  have hθ_ae_markov (ω : Ω') : IsMarkovKernel (P (θ_ae ω)) := by
    dsimp only [θ_ae]; split_ifs with h; exacts [hMarkov _ h, inferInstance]
  have hθ_ae_eq : thetaHat M =ᵐ[Q] θ_ae := hhat_ae.mono fun ω hω ↦ by
    dsimp only at hω; have hmem : φ (pref' ω) ∈ Θ := hω ▸ hTheta ω; simp [θ_ae, hmem, hω]
  have hpi_inv (x : 𝒳) : ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} = π.real {x} := by
    rw [hinv.pow_comp k]
  let U : Ω' → 𝒳 → ℝ := fun ω x ↦ ((P (θ_ae ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
    ((P (θ_ae ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}
  let V : Ω' → 𝒳 → ℝ := fun ω x ↦
    ((P (θ_ae ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} - ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}
  let U₀ : Ω' → 𝒳 → ℝ := fun ω x ↦
    ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} - ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}
  let W : Ω' → 𝒳 → ℝ := fun ω x ↦ U ω x - U₀ ω x
  let G_sq : Ω' → 𝒳 → ℝ := fun ω x ↦ ⟪kernelPiGrad P π k θ_star x, thetaHat M ω - θ_star⟫_ℝ ^ 2
  have hplug_ae (x : 𝒳) : (fun ω ↦ plugInLookAheadEst P X thetaHat m k n x ω - π.real {x}) =ᵐ[Q]
      fun ω ↦ U ω x + V ω x := by
    filter_upwards [hθ_ae_eq, hemp_ae] with ω hθω heω
    rw [plugInLookAheadEst_eq_bind_empiricalMeasure P X thetaHat m k n x ω (hMarkov _ (hTheta ω))
      hmn]
    change ((P (thetaHat M ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ tailEmpiricalMeasure X M n ω).real {x} -
      π.real {x} = _
    dsimp only [U, V]; rw [hθω, heω, hpi_inv x]; ring
  have horac_ae (x : 𝒳) : (fun ω ↦ tailOracleLookAheadEst P θ_star X m k n x ω - π.real {x}) =ᵐ[Q]
      fun ω ↦ U₀ ω x := hemp_ae.mono fun ω heω ↦ by
    have h1 := plugInLookAheadEst_eq_bind_empiricalMeasure (fun _ ↦ P θ_star) X (fun _ _ ↦ θ_star)
      m k n x ω inferInstance hmn
    simp only [plugInLookAheadEst_def, ← tailOracleLookAheadEst_def] at h1
    dsimp only [U₀]; rw [h1, heω, hpi_inv x]
  have hV_m0 (x : 𝒳) : Measurable fun ω ↦ ((P (θ_ae ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} :=
    (measurable_of_countable fun w : Fin M → 𝒳 ↦
      ((P (if φ w ∈ Θ then φ w else θ_star) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}).comp hpref'_meas
  have hU_meas (x : 𝒳) : Measurable (fun ω ↦ U ω x) := (measurable_bind_tailEmpirical hZ_meas hMN
    (fun w ↦ P (if φ w ∈ Θ then φ w else θ_star) ^ k) x).sub (hV_m0 x)
  have hV_meas (x : 𝒳) : Measurable (fun ω ↦ V ω x) := (hV_m0 x).sub measurable_const
  have hU₀_meas (x : 𝒳) : Measurable (fun ω ↦ U₀ ω x) :=
    (measurable_bind_tailEmpirical hZ_meas hMN (fun _ ↦ P θ_star ^ k) x).sub measurable_const
  have hW_meas (x : 𝒳) : Measurable (fun ω ↦ W ω x) := (hU_meas x).sub (hU₀_meas x)
  have hΔ_mem1 : MemLp (fun ω ↦ ‖thetaHat M ω - θ_star‖) 2 Q :=
    (hL3.mono_exponent (by norm_num)).norm
  have hΔ_int1 : Integrable (fun ω ↦ ‖thetaHat M ω - θ_star‖) Q := hΔ_mem1.integrable one_le_two
  have hΔ_int2 : Integrable (fun ω ↦ ‖thetaHat M ω - θ_star‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq hΔ_mem1.aestronglyMeasurable).mp hΔ_mem1
  have hΔ_int3 : Integrable (fun ω ↦ ‖thetaHat M ω - θ_star‖ ^ 3) Q :=
    (hL3.integrable_norm_rpow (by norm_num) (by norm_num)).congr (.of_forall fun ω ↦ by
      dsimp only [M]; rw [show (3 : ℝ≥0∞).toReal = (3 : ℕ) by norm_num, Real.rpow_natCast])
  have hV_sum (ω : Ω') : Summable fun x ↦ V ω x ^ 2 :=
    by have := hθ_ae_markov ω; exact summable_sq_measureReal_sub _ _
  have hU_sum (ω : Ω') : Summable fun x ↦ U ω x ^ 2 :=
    by have := hθ_ae_markov ω; exact summable_sq_measureReal_sub _ _
  have hU₀_sum (ω : Ω') : Summable fun x ↦ U₀ ω x ^ 2 := summable_sq_measureReal_sub _ _
  have hW_sum (ω : Ω') : Summable fun x ↦ W ω x ^ 2 :=
    ((hU_sum ω).add (hU₀_sum ω)).mul_left 2 |>.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      fun x ↦ by dsimp only [W]; nlinarith [sq_nonneg (U ω x + U₀ ω x)]
  have hU2_le (ω : Ω') : ∑' x : 𝒳, U ω x ^ 2 ≤ 2 :=
    by have := hθ_ae_markov ω; exact tsum_prob_sub_sq_le_two _ _
  have hV2_le (ω : Ω') : ∑' x : 𝒳, V ω x ^ 2 ≤ 2 :=
    by have := hθ_ae_markov ω; exact tsum_prob_sub_sq_le_two _ _
  have hU₀2_le (ω : Ω') : ∑' x : 𝒳, U₀ ω x ^ 2 ≤ 2 := tsum_prob_sub_sq_le_two _ _
  have hW2_le (ω : Ω') : ∑' x : 𝒳, W ω x ^ 2 ≤ 8 := by
    refine ((hW_sum ω).tsum_le_tsum (fun x ↦ by dsimp only [W]; nlinarith [sq_nonneg (U ω x +
      U₀ ω x)]) (((hU_sum ω).add (hU₀_sum ω)).mul_left 2)).trans ?_
    rw [tsum_mul_left, (hU_sum ω).tsum_add (hU₀_sum ω)]; linarith [hU2_le ω, hU₀2_le ω]
  have hs_U := integral_tsum_prob_sub_sq (Q := Q)
    (fun ω ↦ by have := hθ_ae_markov ω; infer_instance)
    (fun ω ↦ by have := hθ_ae_markov ω; infer_instance) hU_meas
  have hs_V := integral_tsum_prob_sub_sq (Q := Q)
    (fun ω ↦ by have := hθ_ae_markov ω; infer_instance) (fun _ ↦ inferInstance) hV_meas
  have hs_U₀ := integral_tsum_prob_sub_sq (Q := Q) (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    hU₀_meas
  have hs_W := integral_tsum_of_abs_sum_le (Q := Q)
    (fun x ↦ ((hW_meas x).pow_const 2).aestronglyMeasurable)
    (.of_forall fun ω ↦ (hW_sum ω).congr fun _ ↦ (abs_of_nonneg (sq_nonneg _)).symm)
    (integrable_const 8) (.of_forall fun ω ↦ (tsum_congr fun _ ↦ abs_of_nonneg
      (sq_nonneg _)).trans_le (hW2_le ω))
  have hs_UV := integral_tsum_mul_of_sum_sq_le (Q := Q) (M := 4) hU_meas hV_meas hU_sum hV_sum
    fun ω ↦ by linarith [hU2_le ω, hV2_le ω]
  have hs_UW := integral_tsum_mul_of_sum_sq_le (Q := Q) (M := 10) hU₀_meas hW_meas hU₀_sum hW_sum
    fun ω ↦ by linarith [hU₀2_le ω, hW2_le ω]
  have hs_G := integral_tsum_of_abs_sum_le (Q := Q) (f := fun x ω ↦ G_sq ω x)
    (fun x ↦ (((continuous_const.inner continuous_id).comp_aestronglyMeasurable
      hL3.aestronglyMeasurable).pow 2)) (hθ_ae_eq.mono fun ω _ ↦
        ((hremB (thetaHat M ω) (hTheta ω)).2.1).congr fun _ ↦ (abs_of_nonneg (sq_nonneg _)).symm)
    ((integrable_const 2).add (hΔ_int3.const_mul C_rem)) (hθ_ae_eq.mono fun ω _ ↦ by
      have := hMarkov _ (hTheta ω)
      have hdiff := (abs_sub_le_iff.mp (hremB (thetaHat M ω) (hTheta ω)).2.2).2
      have hVbd := tsum_prob_sub_sq_le_two ((P (thetaHat M ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ π)
        ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π)
      exact (tsum_congr fun _ ↦ abs_of_nonneg (sq_nonneg _)).trans_le (by
        dsimp only [Pi.add_apply, G_sq]; linarith))
  have hs_UV_sq := integral_tsum_prob_sub_sq (Q := Q)
    (μ := fun ω ↦ (P (θ_ae ω) ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω)
    (ν := fun _ ↦ (P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π)
    (fun ω ↦ by have := hθ_ae_markov ω; infer_instance) (fun _ ↦ inferInstance)
    fun x ↦ (measurable_bind_tailEmpirical hZ_meas hMN
      (fun w ↦ P (if φ w ∈ Θ then φ w else θ_star) ^ k) x).sub measurable_const
  have hmse_diff := mse_diff_expansion_eq (plug := plugInLookAheadEst P X thetaHat m k n)
    (orac := tailOracleLookAheadEst P θ_star X m k n) (π := π) (U := U) (V := V) (U₀ := U₀)
    (W := W) (G_sq := G_sq) (fun _ _ ↦ rfl) hplug_ae horac_ae hU_sum hV_sum hU₀_sum hW_sum
    (fun ω ↦ (abs_tsum_mul_le_l2 (hU_sum ω) (hV_sum ω)).1)
    (fun ω ↦ (abs_tsum_mul_le_l2 (hU₀_sum ω) (hW_sum ω)).1) hs_U.1 hs_V.1 hs_U₀.1 hs_U₀.2.2
    hs_W.1 hs_UV.1 hs_UW.1 (by simpa only [U, V, sub_add_sub_cancel] using hs_UV_sq.2.2)
  let A : (Fin M → 𝒳) → Set Ω' := fun w ↦ pref' ⁻¹' {w}
  have hQ_sum : Q = Measure.sum (fun w : Fin M → 𝒳 ↦ Q.restrict (A w)) := by
    rw [← Measure.restrict_iUnion (fun w₁ w₂ hne ↦ Set.disjoint_left.mpr fun ω
        (h1 : pref' ω = w₁) (h2 : pref' ω = w₂) ↦ hne (h1.symm.trans h2))
        (fun w ↦ hpref'_meas (measurableSet_singleton w)),
      Set.eq_univ_of_forall fun ω ↦ Set.mem_iUnion.mpr ⟨pref' ω, rfl⟩, Measure.restrict_univ]
  let Y_tail : ℕ → Ω' → 𝒳 := fun i ω ↦ if i = 0 then Z 0 ω else Z (M + (i - 1)) ω
  have hY_meas (i : ℕ) : Measurable (Y_tail i) := by
    by_cases hi : i = 0 <;> simp [Y_tail, hi, hZ_meas]
  have hQw_markov (w : Fin M → 𝒳) (hw0 : Q (A w) ≠ 0) :
      IsProbabilityMeasure ((Q (A w))⁻¹ • Q.restrict (A w)) ∧ (φ w ∈ Θ) ∧
      IsMarkovScheme Y_tail ((P θ_star) (w ⟨M - 1, by omega⟩)) (P θ_star)
        ((Q (A w))⁻¹ • Q.restrict (A w)) ∧
      (∀ᵐ ω ∂((Q (A w))⁻¹ • Q.restrict (A w)), pref' ω = w ∧
        ∀ y : 𝒳, (emp' ω).real {y} = lookAheadEst (P θ_star) Y_tail 0 N y ω) := by
    obtain ⟨hprob, hmc, hae⟩ := conditional_tail_markov hZ_meas hZ_law hm_pos hmn w hw0
    refine ⟨hprob, ?_, hmc, hae⟩
    have hne : (pref ⁻¹' {w}).Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have h0 : Q (A w) = Q (pref ⁻¹' {w}) := measure_congr (hpref_ae.mono fun ω hω ↦ by
        change (pref' ω = w) ↔ (pref ω = w); rw [hω])
      rw [hem, measure_empty] at h0; exact hw0 h0
    obtain ⟨ω₁, _, hφ1⟩ := hφ_range w hne; rw [hφ1]; exact hTheta ω₁
  have hterm1 : |∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q| ≤
      C₁ * ∫ ω, ‖thetaHat M ω - θ_star‖ ^ 3 ∂Q := by
    rw [← hs_G.2.2, ← integral_sub hs_V.1 hs_G.1]
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hs_V.1.sub hs_G.1).abs
      (hΔ_int3.const_mul C₁) (hθ_ae_eq.mono fun ω hω ↦ ?_)).trans_eq (integral_const_mul _ _))
    dsimp only [Pi.sub_apply, G_sq]; rw [← hω]; exact (hremB (thetaHat M ω) (hTheta ω)).2.2
  have hterm3 : ∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q ≤
      C₃ * ((∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ)) := by
    have hΔ2_eq : Integrable (fun ω ↦ ‖θ_ae ω - θ_star‖ ^ 2) Q :=
      hΔ_int2.congr (hθ_ae_eq.mono fun _ hω ↦ by dsimp only; rw [hω])
    have hsum_W := hasSum_integral_measure (hQ_sum ▸ hs_W.1)
    have hsum_D := hasSum_integral_measure (hQ_sum ▸ hΔ2_eq)
    rw [show ∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q = ∫ ω, ‖θ_ae ω - θ_star‖ ^ 2 ∂Q from
        integral_congr_ae (hθ_ae_eq.mono fun _ hω ↦ congrArg (‖· - θ_star‖ ^ 2) hω),
      hQ_sum, ← hsum_W.tsum_eq, ← hsum_D.tsum_eq,
      show C₃ * ((∑' w : Fin M → 𝒳, ∫ ω, ‖θ_ae ω - θ_star‖ ^ 2 ∂Q.restrict (A w)) / (N : ℝ)) =
        ∑' w : Fin M → 𝒳, (C₃ / (N : ℝ)) * ∫ ω, ‖θ_ae ω - θ_star‖ ^ 2 ∂Q.restrict (A w) by
      rw [tsum_mul_left]; ring]
    refine hsum_W.summable.tsum_le_tsum (fun w ↦ ?_) (hsum_D.summable.mul_left _)
    by_cases hw0 : Q (A w) = 0
    · simp [Measure.restrict_eq_zero.mpr hw0]
    · obtain ⟨_, hφ_in, hQw_mc, hAw_ae⟩ := hQw_markov w hw0
      let Q_w := (Q (A w))⁻¹ • Q.restrict (A w)
      have hQ_res : Q.restrict (A w) = Q (A w) • Q_w := by
        simp [Q_w, smul_smul, ENNReal.mul_inv_cancel hw0 (measure_ne_top Q _)]
      rw [hQ_res, integral_smul_measure (μ := Q_w), integral_smul_measure (μ := Q_w), smul_eq_mul,
        smul_eq_mul, ← mul_assoc, mul_comm (C₃ / (N : ℝ)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have := hMarkov _ hφ_in
      have hθw : ∀ᵐ ω ∂Q_w, θ_ae ω = φ w := hAw_ae.mono fun _ ⟨hpw, _⟩ ↦ by simp [θ_ae, hpw, hφ_in]
      let W_w : Ω' → 𝒳 → ℝ := fun ω x ↦ (((P (φ w) ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
        ((P (φ w) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) - U₀ ω x
      have hW_int_w : Integrable (fun ω ↦ ∑' x : 𝒳, W_w ω x ^ 2) Q_w :=
        ((hs_W.1.mono_measure Measure.restrict_le_self).smul_measure
          (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hw0)).ne).congr
          (hθw.mono fun _ hθω ↦ tsum_congr fun _ ↦ by dsimp only [W, U, W_w]; rw [hθω])
      rw [show ∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q_w = ∫ ω, ∑' x : 𝒳, W_w ω x ^ 2 ∂Q_w from
        integral_congr_ae (hθw.mono fun _ hθω ↦ tsum_congr fun _ ↦ by
          dsimp only [W, U, W_w]; rw [hθω])]
      refine (atom_W_sq_integral_le hY_meas hemp'_prob hN_pos (hAw_ae.mono fun _ h ↦ h.2)
        (fun _ _ ↦ rfl) hW_int_w (mul_nonneg hLip.le (norm_nonneg _)) (hresLip _ hφ_in)
        (hmse0 hQw_mc N hN_pos)).trans_eq ?_
      rw [integral_congr_ae (hθw.mono fun _ hω ↦ congrArg (‖· - θ_star‖ ^ 2) hω), integral_const,
        probReal_univ, one_smul]; dsimp only [C₃]; ring
  have hterm2 : |2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q| ≤ (2 * M_A * Real.sqrt B₀ * C_V) *
      (Real.sqrt (∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ)) := by
    have hsum_UV_Q := hasSum_integral_measure (hQ_sum ▸ hs_UV.1)
    have hsum_Δ_Q := hasSum_integral_measure (hQ_sum ▸ hΔ_int1)
    have hbd_w (w : Fin M → 𝒳) : |∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q.restrict (A w)| ≤
        (M_A * Real.sqrt B₀ * C_V / (N : ℝ)) * ∫ ω, ‖thetaHat M ω - θ_star‖ ∂Q.restrict (A w) := by
      by_cases hw0 : Q (A w) = 0
      · simp [Measure.restrict_eq_zero.mpr hw0]
      · obtain ⟨_, hφ_in, hQw_mc, hAw_ae⟩ := hQw_markov w hw0
        let Q_w := (Q (A w))⁻¹ • Q.restrict (A w)
        have hQ_res : Q.restrict (A w) = Q (A w) • Q_w := by
          simp [Q_w, smul_smul, ENNReal.mul_inv_cancel hw0 (measure_ne_top Q _)]
        rw [hQ_res, integral_smul_measure (μ := Q_w), integral_smul_measure (μ := Q_w),
          smul_eq_mul, smul_eq_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, ← mul_assoc,
          mul_comm _ (Q (A w)).toReal, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have := hMarkov _ hφ_in
        have hθw : ∀ᵐ ω ∂Q_w, θ_ae ω = φ w :=
          hAw_ae.mono fun _ ⟨hpw, _⟩ ↦ by simp [θ_ae, hpw, hφ_in]
        have hΔw : ∀ᵐ ω ∂Q_w, thetaHat M ω = φ w := (ae_of_ae_inv_smul_restrict hhat_ae).mp
          (hAw_ae.mono fun _ ⟨hpw, _⟩ h ↦ by dsimp only at h; rwa [hpw] at h)
        rw [show ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q_w = ∫ ω, ∑' x : 𝒳,
            (((P (φ w) ^ k : Kernel 𝒳 𝒳) ∘ₘ emp' ω).real {x} -
              ((P (φ w) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) *
            (((P (φ w) ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x} -
              ((P θ_star ^ k : Kernel 𝒳 𝒳) ∘ₘ π).real {x}) ∂Q_w from
          integral_congr_ae (hθw.mono fun _ hθω ↦ tsum_congr fun _ ↦ by simp [U, V, hθω])]
        refine (atom_UV_integral_abs_le hQw_mc hY_meas hemp'_prob hN_pos
          (hAw_ae.mono fun _ h ↦ h.2)
          (fun x ↦ (measurable_bind_tailEmpirical hZ_meas hMN (fun _ ↦ P (φ w) ^ k) x).sub
            measurable_const) hMA.le hB₀ (hgrad_l2 (φ w) hφ_in).1 (hresA _ hφ_in)
          (hbias0 hQw_mc N hN_pos) (hgrad_l2 (φ w) hφ_in).2).trans_eq ?_
        rw [integral_congr_ae (hΔw.mono fun _ hω ↦ congrArg (‖· - θ_star‖) hω), integral_const,
          probReal_univ, one_smul]; ring
    have hnorm_sum : Summable fun w : Fin M → 𝒳 ↦
        |∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q.restrict (A w)| :=
      (hsum_Δ_Q.summable.mul_left (M_A * Real.sqrt B₀ * C_V / (N : ℝ))).of_nonneg_of_le
        (fun _ ↦ abs_nonneg _) hbd_w
    have h1 : |∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q| ≤
        (M_A * Real.sqrt B₀ * C_V / (N : ℝ)) * ∫ ω, ‖thetaHat M ω - θ_star‖ ∂Q := by
      rw [hQ_sum, ← hsum_UV_Q.tsum_eq, ← hsum_Δ_Q.tsum_eq, ← tsum_mul_left]
      have htri : |∑' w : Fin M → 𝒳, ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q.restrict (A w)| ≤
          ∑' w : Fin M → 𝒳, |∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q.restrict (A w)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum.of_abs.norm
      exact htri.trans (hnorm_sum.tsum_le_tsum hbd_w (hsum_Δ_Q.summable.mul_left _))
    have hcs1 : ∫ ω, ‖thetaHat M ω - θ_star‖ ∂Q ≤
        Real.sqrt (∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) := by
      have h2 := abs_integral_mul_le_sqrt_mul_sqrt hΔ_mem1 (memLp_const (1 : ℝ))
      simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one] at h2
      rwa [abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)] at h2
    rw [abs_mul, abs_of_nonneg zero_le_two]
    exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hcs1 (by positivity)))
      zero_le_two).trans_eq (by ring)
  have hterm4 : |2 * ∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q| ≤
      (2 * Real.sqrt (C_orac * (Lip ^ 2 * C₀))) *
        (Real.sqrt (∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ)) := by
    let a : Ω' → ℝ := fun ω ↦ Real.sqrt (∑' x : 𝒳, U₀ ω x ^ 2)
    let b : Ω' → ℝ := fun ω ↦ Real.sqrt (∑' x : 𝒳, W ω x ^ 2)
    have ha_mem : MemLp a 2 Q := MemLp.of_bound
      (Real.continuous_sqrt.comp_aestronglyMeasurable hs_U₀.1.aestronglyMeasurable) (Real.sqrt 2)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hU₀2_le ω))
    have hb_mem : MemLp b 2 Q := MemLp.of_bound
      (Real.continuous_sqrt.comp_aestronglyMeasurable hs_W.1.aestronglyMeasurable) (Real.sqrt 8)
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hW2_le ω))
    have ha2 : ∫ ω, a ω ^ 2 ∂Q ≤ C_orac / (N : ℝ) := by
      have h_or : totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q =
          ∫ ω, ∑' x : 𝒳, U₀ ω x ^ 2 ∂Q := by
        rw [totalMSE_def, hs_U₀.2.2]
        exact tsum_congr fun x ↦ by
          rw [pointwiseMSE_def]
          exact integral_congr_ae ((horac_ae x).mono fun _ hω ↦ by dsimp only at hω ⊢; rw [hω])
      rw [show (fun ω ↦ a ω ^ 2) = fun ω ↦ ∑' x : 𝒳, U₀ ω x ^ 2 from
        funext fun _ ↦ Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), ← h_or,
        totalMSE_tailOracleLookAheadEst_eq_lookAheadEst hinv hX m k n]
      exact hmse_k hX N hN_pos
    have hb2 : ∫ ω, b ω ^ 2 ∂Q ≤ C₃ * ((∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ)) := by
      rw [show (fun ω ↦ b ω ^ 2) = fun ω ↦ ∑' x : 𝒳, W ω x ^ 2 from
        funext fun _ ↦ Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]; exact hterm3
    have hint_cs : |∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q| ≤
        Real.sqrt (C_orac * C₃) * (Real.sqrt (∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ)) := by
      have hmono : ∫ ω, |∑' x : 𝒳, U₀ ω x * W ω x| ∂Q ≤ ∫ ω, a ω * b ω ∂Q :=
        integral_mono hs_UW.1.abs (ha_mem.integrable_mul hb_mem) fun ω ↦
          (abs_tsum_mul_le_l2 (hU₀_sum ω) (hW_sum ω)).2
      have hcs := abs_integral_mul_le_sqrt_mul_sqrt ha_mem hb_mem
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _))] at hcs
      calc |∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q|
          ≤ Real.sqrt (∫ ω, a ω ^ 2 ∂Q) * Real.sqrt (∫ ω, b ω ^ 2 ∂Q) :=
            abs_integral_le_integral_abs.trans (hmono.trans hcs)
        _ ≤ Real.sqrt (C_orac / (N : ℝ)) *
              Real.sqrt (C₃ * ((∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ))) :=
            mul_le_mul (Real.sqrt_le_sqrt ha2) (Real.sqrt_le_sqrt hb2) (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt (C_orac * C₃) *
              (Real.sqrt (∫ ω, ‖thetaHat M ω - θ_star‖ ^ 2 ∂Q) / (N : ℝ)) := by
            rw [Real.sqrt_div hCorac, Real.sqrt_mul (by positivity),
              Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _), Real.sqrt_mul hCorac]
            field_simp [hN_real_pos.ne']; rw [Real.sq_sqrt hN_real_pos.le]; ring
    rw [abs_mul, abs_of_nonneg zero_le_two]
    exact (mul_le_mul_of_nonneg_left hint_cs zero_le_two).trans_eq (by dsimp only [C₃]; ring)
  rw [show totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
      totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
      ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat M ω - θ_star⟫_ℝ ^ 2 ∂Q =
      (∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q) +
        (2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q) + (∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q) +
        (2 * ∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q) from hmse_diff]
  have h3_nn : 0 ≤ ∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q :=
    integral_nonneg fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _
  have hbd_all : |(∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q) +
      (2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q) + (∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q) +
      (2 * ∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q)| ≤
      |∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q| +
      |2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q| + (∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q) +
      |2 * ∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q| := by
    have h1 := abs_add_le ((∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q) +
      2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q + ∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q)
      (2 * ∫ ω, ∑' x : 𝒳, U₀ ω x * W ω x ∂Q)
    have h2 := abs_add_le ((∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q) +
      2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q) (∫ ω, ∑' x : 𝒳, W ω x ^ 2 ∂Q)
    have h3 := abs_add_le (∫ ω, ∑' x : 𝒳, V ω x ^ 2 ∂Q - ∑' x : 𝒳, ∫ ω, G_sq ω x ∂Q)
      (2 * ∫ ω, ∑' x : 𝒳, U ω x * V ω x ∂Q)
    rw [abs_of_nonneg h3_nn] at h2; linarith
  exact hbd_all.trans ((add_le_add (add_le_add (add_le_add hterm1 hterm2) hterm3)
    hterm4).trans_eq (by dsimp only [C₁, C₂, C₃, M, N]; ring))

/-- **Theorem 3.1 (`thm:mse-expansion`)**, asymptotic big-`O` remainder form (`=O[atTop]`). -/
theorem thm_3_1_mse_expansion {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳}
    [IsProbabilityMeasure π] {Θ : Set (EuclideanSpace ℝ (Fin d))}
    {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ) [IsMarkovKernel (P θ_star)]
    (hUE : IsUniformlyErgodic (P θ_star) π) (hinv : (P θ_star).Invariant π)
    (hA : ConditionA P Θ θ_star k) (hB : ConditionB P π Θ θ_star k)
    (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ)) {Q : Measure Ω} {X : ℕ → Ω → 𝒳}
    {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {m : ℕ → ℕ}
    (hX : IsMarkovScheme X π (P θ_star) Q) (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (hmn : ∀ᶠ n in atTop, m n < n) (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ n in atTop, MemLp (fun ω ↦ thetaHat (m n) ω - θ_star) 3 Q) :
    (fun n : ℕ ↦ totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
        totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
        ∑' x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, thetaHat (m n) ω - θ_star⟫_ℝ ^ 2 ∂Q)
      =O[atTop] fun n : ℕ ↦ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
          Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
          (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) := by
  obtain ⟨C₁, _, C₂, _, C₃, _, hbd⟩ := thm_3_1_mse_expansion_bound k hUE hinv hA hB hMarkov
  refine Asymptotics.isBigO_iff.mpr ⟨max C₁ (max C₂ C₃), ?_⟩
  filter_upwards [hm_pos, hmn, hTheta, hhat_meas, hL3] with n hm hn hΘ hm_meas hl3
  have h1 : 0 ≤ ∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q :=
    integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) 3
  have h2 : 0 ≤ Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) :=
    div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have h3 : 0 ≤ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) :=
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  linarith [hbd hX hm hn hΘ hm_meas hl3,
    mul_le_mul_of_nonneg_right (le_max_left C₁ (max C₂ C₃)) h1,
    mul_le_mul_of_nonneg_right ((le_max_left C₂ C₃).trans (le_max_right C₁ _)) h2,
    mul_le_mul_of_nonneg_right ((le_max_right C₂ C₃).trans (le_max_right C₁ _)) h3]

end Theorem3_1

section FiniteTrace

/-- Sample covariance matrix `E[Δ Δᵀ]` of estimation error `Δ : Ω → EuclideanSpace ℝ (Fin d)`. -/
def paramErrCovMatrix {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Δ : Ω → EuclideanSpace ℝ (Fin d)) (Q : Measure Ω) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Δ ω i * Δ ω j ∂Q

theorem paramErrCovMatrix_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Δ : Ω → EuclideanSpace ℝ (Fin d)) (Q : Measure Ω) :
    paramErrCovMatrix Δ Q = Matrix.of fun i j ↦ ∫ ω, Δ ω i * Δ ω j ∂Q := by rfl

/-- Finite-state-space trace identity
`∑ x, E[⟪∇(π P^k)(x), Δ⟫²] = Tr(∇(π P^k)ᵀ E[Δ Δᵀ] ∇(π P^k))`. -/
theorem sum_integral_inner_kernelPiGrad_sq_eq_trace {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳]
    [Fintype 𝒳] [MeasurableSpace Ω] (P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳) (π : Measure 𝒳)
    (k : ℕ) (θ_star : EuclideanSpace ℝ (Fin d)) {Δ : Ω → EuclideanSpace ℝ (Fin d)}
    {Q : Measure Ω} (hΔ : MemLp Δ 2 Q) :
    ∑ x : 𝒳, ∫ ω, ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2 ∂Q =
      ((kernelPiGradMatrix P π k θ_star)ᵀ * paramErrCovMatrix Δ Q *
        kernelPiGradMatrix P π k θ_star).trace := by
  classical
  have hcoord (i : Fin d) : MemLp (fun ω ↦ Δ ω i) 2 Q := hΔ.mono
    ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hΔ.aestronglyMeasurable)
    (.of_forall fun _ ↦ PiLp.norm_apply_le _ _)
  have hint_prod (i j : Fin d) : Integrable (fun ω ↦ Δ ω i * Δ ω j) Q :=
    (hcoord i).integrable_mul (hcoord j)
  have hint_x (x : 𝒳) : Integrable (fun ω ↦ ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ ^ 2) Q := by
    have hm : MemLp (fun ω ↦ ⟪kernelPiGrad P π k θ_star x, Δ ω⟫_ℝ) 2 Q :=
      (hΔ.norm.const_mul ‖kernelPiGrad P π k θ_star x‖).mono
        ((continuous_const.inner continuous_id).comp_aestronglyMeasurable hΔ.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
            using abs_real_inner_le_norm (kernelPiGrad P π k θ_star x) (Δ ω))
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  rw [← integral_finsetSum _ fun x _ ↦ hint_x x]
  simp_rw [sum_inner_kernelPiGrad_sq_eq_trace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, kernelPiGradMatrix_def, Matrix.of_apply, Matrix.vecMulVec_apply,
    paramErrCovMatrix_def]
  rw [integral_finsetSum _ fun _ _ ↦ integrable_finsetSum _ fun i _ ↦
    (integrable_finsetSum _ fun j _ ↦ (hint_prod j i).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦
    (integrable_finsetSum _ fun j _ ↦ (hint_prod j i).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_mul_const, integral_finsetSum _ fun j _ ↦ (hint_prod j i).const_mul _]
  exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _)

/-- **Theorem 3.1 (`thm:mse-expansion`)**, finite-state-space trace formulation. -/
theorem thm_3_1_mse_expansion_finite {d : ℕ} {𝒳 Ω : Type*} [MeasurableSpace 𝒳] [Fintype 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Ω]
    {P : EuclideanSpace ℝ (Fin d) → Kernel 𝒳 𝒳} {π : Measure 𝒳} [IsProbabilityMeasure π]
    {Θ : Set (EuclideanSpace ℝ (Fin d))} {θ_star : EuclideanSpace ℝ (Fin d)} (k : ℕ)
    [IsMarkovKernel (P θ_star)] (hUE : IsUniformlyErgodic (P θ_star) π)
    (hinv : (P θ_star).Invariant π) (hA : ConditionA P Θ θ_star k)
    (hB : ConditionB P π Θ θ_star k) (hMarkov : ∀ θ ∈ Θ, IsMarkovKernel (P θ))
    {Q : Measure Ω} {X : ℕ → Ω → 𝒳} {thetaHat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {m : ℕ → ℕ} (hX : IsMarkovScheme X π (P θ_star) Q)
    (hm_pos : ∀ᶠ n in atTop, 0 < m n) (hmn : ∀ᶠ n in atTop, m n < n)
    (hTheta : ∀ᶠ n in atTop, ∀ ω, thetaHat (m n) ω ∈ Θ)
    (hhat_meas : ∀ᶠ n in atTop, Measurable[MeasurableSpace.comap
      (fun ω (i : Fin (m n)) ↦ X (i.1 + 1) ω) inferInstance] (thetaHat (m n)))
    (hL3 : ∀ᶠ n in atTop, MemLp (fun ω ↦ thetaHat (m n) ω - θ_star) 3 Q) :
    (fun n : ℕ ↦ totalMSE (plugInLookAheadEst P X thetaHat m k n) π Q -
        totalMSE (tailOracleLookAheadEst P θ_star X m k n) π Q -
        ((kernelPiGradMatrix P π k θ_star)ᵀ *
          paramErrCovMatrix (fun ω ↦ thetaHat (m n) ω - θ_star) Q *
          kernelPiGradMatrix P π k θ_star).trace)
      =O[atTop] fun n : ℕ ↦ (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 3 ∂Q) +
          Real.sqrt (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) +
          (∫ ω, ‖thetaHat (m n) ω - θ_star‖ ^ 2 ∂Q) / ((n - m n : ℕ) : ℝ) := by
  have := hX.isProbabilityMeasure
  refine (thm_3_1_mse_expansion k hUE hinv hA hB hMarkov hX hm_pos hmn hTheta hhat_meas
    hL3).congr' (hL3.mono fun n hn ↦ ?_) (.of_forall fun _ ↦ rfl)
  dsimp only; rw [tsum_fintype, sum_integral_inner_kernelPiGrad_sq_eq_trace P π k θ_star
    (hn.mono_exponent (by norm_num))]

end FiniteTrace

end Papers.arxiv_2610_04069

end
