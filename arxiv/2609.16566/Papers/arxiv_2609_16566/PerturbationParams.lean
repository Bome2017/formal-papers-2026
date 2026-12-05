module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sichen Wang, Zhipeng Lu, "On Completion
   Times under Memoryless Catastrophe", arXiv:2609.16566, https://arxiv.org/abs/2609.16566.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16566.CompletionTime
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Normalized Completion Law, Perturbation Parameters, and Jet Bounds

This module formalizes the expected completion time `memMean`, the normalized completion-time law
`normalizedCompletionLaw`, and the perturbation parameters `memAlpha` and `memBeta`, proves their
fundamental cancellation identity, successful-attempt mean identity, and `O_q(p |ln p|)` vanishing
rate (`Proposition 4.2` and `Remark 4.5`), and establishes uniform factorial-jet and second-order
exponential PGF bounds under standard Lean axioms (`arXiv:2609.16566`, §§4.1–4.2).

## Main declarations

* `Papers.arxiv_2609_16566.memMean`, `normalizedCompletionLaw`, `memAlpha`, `memBeta` —
  expected completion time, normalized completion-time law, and perturbation parameters.
* `Papers.arxiv_2609_16566.memAlpha_fundamental_identity`,
  `integral_normalizedCompletionLaw_eq_one`, `succAttemptMean_div_memMean`,
  `abs_memAlpha_le_mul_log`, `tendsto_memAlpha_zero` — Proposition 4.2 and Remark 4.5.
* `Papers.arxiv_2609_16566.pow_mul_memJet_le`, `pgf_exp_neg_sub_linear_bounds` — uniform jet
  bounds and second-order PGF expansion at `exp(-ε) * (1 - q)`.

## Source correspondence

* `arXiv:2609.16566`, §4.1 Definition 4.1,
  Proposition 4.2, §4.2 Remark 4.5 and jet bounds in Theorem 4.4.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_16566

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Normalized Completion Law and Perturbation Parameters -/

/-- Expected completion time `μ = E[T] = (1 - p) / (q * p)` for base law `π` and rate `q`. -/
def memMean (π : Measure ℕ) (q : ℝ) : ℝ :=
  (1 - memSuccessProb π q) / (q * memSuccessProb π q)

/-- Unapplied defining equation for `memMean`. -/
theorem memMean_def :
    memMean = fun (π : Measure ℕ) (q : ℝ) ↦
      (1 - memSuccessProb π q) / (q * memSuccessProb π q) := by
  rfl

@[simp]
theorem memMean_apply (π : Measure ℕ) (q : ℝ) :
    memMean π q = (1 - memSuccessProb π q) / (q * memSuccessProb π q) := by
  rfl

/-- `memMean π q` is strictly positive for admissible `(π, q)`. -/
theorem memMean_pos {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : 0 < memMean π q := by
  have hp := memSuccessProb_mem_Ioo hπ0 hq
  rw [memMean_apply]
  exact div_pos (sub_pos.mpr hp.2) (mul_pos hq.1 hp.1)

/-- `memMean π q` is nonzero for admissible `(π, q)`. -/
theorem memMean_ne_zero {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) : memMean π q ≠ 0 :=
  (memMean_pos hπ0 hq).ne'

/-- Expected completion time equals `memMean π q`. -/
theorem integral_memorylessCompletionLaw_eq_memMean {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ n : ℕ, (n : ℝ) ∂(memorylessCompletionLaw π q) = memMean π q :=
  integral_memorylessCompletionLaw hπ0 hq

/-- Law of the normalized completion time `W = T / E[T]` on `ℝ`. -/
def normalizedCompletionLaw (π : Measure ℕ) (q : ℝ) : Measure ℝ :=
  (memorylessCompletionLaw π q).map (fun n : ℕ ↦ (n : ℝ) / memMean π q)

/-- Unapplied defining equation for `normalizedCompletionLaw`. -/
theorem normalizedCompletionLaw_def :
    normalizedCompletionLaw = fun (π : Measure ℕ) (q : ℝ) ↦
      (memorylessCompletionLaw π q).map (fun n : ℕ ↦ (n : ℝ) / memMean π q) := by
  rfl

@[simp]
theorem normalizedCompletionLaw_apply (π : Measure ℕ) (q : ℝ) :
    normalizedCompletionLaw π q =
      (memorylessCompletionLaw π q).map (fun n : ℕ ↦ (n : ℝ) / memMean π q) := by
  rfl

/-- `memorylessCompletionLaw π q` assigns zero mass to `0` for admissible `(π, q)`. -/
@[simp]
theorem memorylessCompletionLaw_singleton_zero {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memorylessCompletionLaw π q {0} = 0 := by
  have hcan := isMemorylessDecompForLaw_canonical hπ0 hq
  rw [congrFun₂ memorylessCompletionLaw_def π q,
    Measure.map_apply measurable_decompCompletionTime (measurableSet_singleton 0)]
  have hsub : decompCompletionTime ⁻¹' ({0} : Set ℕ) ⊆
      (fun ω : CatastropheDecompSpace ↦ ω.2.2) ⁻¹' {0} := fun ω hω ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, decompCompletionTime_apply,
      Nat.add_eq_zero_iff] at hω ⊢
    exact hω.2
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (f := fun ω : CatastropheDecompSpace ↦ ω.2.2)
    (measurable_snd.comp measurable_snd) (measurableSet_singleton 0),
    hcan.hasLaw_succ.map_eq, succAttemptLaw_singleton_zero]

/-- `normalizedCompletionLaw π q` is a probability measure on `ℝ` for admissible `(π, q)`. -/
theorem isProbabilityMeasure_normalizedCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (normalizedCompletionLaw π q) := by
  let _ : IsProbabilityMeasure (memorylessCompletionLaw π q) :=
    isProbabilityMeasure_memorylessCompletionLaw hπ0 hq
  exact ⟨by rw [normalizedCompletionLaw_apply,
    Measure.map_apply .of_discrete MeasurableSet.univ]; simp⟩

/-- `normalizedCompletionLaw π q` assigns zero mass to `(-∞, 0)` for admissible `(π, q)`. -/
theorem normalizedCompletionLaw_Iio_zero {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    normalizedCompletionLaw π q (Set.Iio 0) = 0 := by
  have hμ : 0 < memMean π q := memMean_pos hπ0 hq
  rw [normalizedCompletionLaw_apply, Measure.map_apply .of_discrete measurableSet_Iio]
  have hempty : (fun n : ℕ ↦ (n : ℝ) / memMean π q) ⁻¹' Set.Iio 0 = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
    exact div_nonneg (Nat.cast_nonneg n) hμ.le
  rw [hempty, measure_empty]

/-- `normalizedCompletionLaw π q` is almost everywhere nonnegative for admissible `(π, q)`. -/
theorem ae_nonneg_normalizedCompletionLaw {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᵐ x ∂(normalizedCompletionLaw π q), 0 ≤ x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp [not_le]
  rw [hset, normalizedCompletionLaw_Iio_zero hπ0 hq]

/-- Under `IsMemorylessDecompForLaw`, `(T ω : ℝ) / memMean π q` has law
`normalizedCompletionLaw π q`. -/
theorem IsMemorylessDecompForLaw.hasLaw_normalizedCompletionTime {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Measure ℕ} [IsProbabilityMeasure π]
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessDecompForLaw P π q N A B T) :
    HasLaw (fun ω ↦ (T ω : ℝ) / memMean π q) (normalizedCompletionLaw π q) P := by
  have hT := h.hasLaw_completionTime
  refine ⟨((measurable_from_top (α := ℕ)).comp_aemeasurable hT.aemeasurable).div_const _, ?_⟩
  rw [normalizedCompletionLaw_apply, ← hT.map_eq,
    AEMeasurable.map_map_of_aemeasurable .of_discrete hT.aemeasurable]
  rfl

/-- Under `IsMemorylessCatastropheDecomp`, `(T ω : ℝ) / memMean (P.map T₀) q` has law
`normalizedCompletionLaw (P.map T₀) q`. -/
theorem IsMemorylessCatastropheDecomp.hasLaw_normalizedCompletionTime {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℕ}
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T) :
    HasLaw (fun ω ↦ (T ω : ℝ) / memMean (P.map T₀) q)
      (normalizedCompletionLaw (P.map T₀) q) P := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  exact h.decomp.hasLaw_normalizedCompletionTime

/-- Laplace transform of `normalizedCompletionLaw π q` as the completion-time PGF evaluated at
`exp(-θ / memMean π q)`. -/
theorem integral_exp_neg_normalizedCompletionLaw_eq_pgf (π : Measure ℕ) (q θ : ℝ) :
    ∫ x, Real.exp (-θ * x) ∂(normalizedCompletionLaw π q) =
      pgf id (memorylessCompletionLaw π q) (Real.exp (-θ / memMean π q)) := by
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-θ * x)) := by fun_prop
  rw [normalizedCompletionLaw_apply, integral_map .of_discrete hcont.aestronglyMeasurable, pgf_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
  dsimp only [id_eq]; rw [← Real.exp_nat_mul]; congr 1; ring

/-- Perturbation parameter `α = (1 - q) * (p - q * D_1) / (1 - p)`. -/
def memAlpha (π : Measure ℕ) (q : ℝ) : ℝ :=
  (1 - q) * (memSuccessProb π q - q * memJet π q 1) / (1 - memSuccessProb π q)

/-- Unapplied defining equation for `memAlpha`. -/
theorem memAlpha_def :
    memAlpha = fun (π : Measure ℕ) (q : ℝ) ↦
      (1 - q) * (memSuccessProb π q - q * memJet π q 1) / (1 - memSuccessProb π q) := by
  rfl

@[simp]
theorem memAlpha_apply (π : Measure ℕ) (q : ℝ) :
    memAlpha π q =
      (1 - q) * (memSuccessProb π q - q * memJet π q 1) / (1 - memSuccessProb π q) := by
  rfl

/-- Companion denominator parameter `β = (1 - q * p - q * (1 - q) * D_1) / (1 - p)`. -/
def memBeta (π : Measure ℕ) (q : ℝ) : ℝ :=
  (1 - q * memSuccessProb π q - q * (1 - q) * memJet π q 1) / (1 - memSuccessProb π q)

/-- Unapplied defining equation for `memBeta`. -/
theorem memBeta_def :
    memBeta = fun (π : Measure ℕ) (q : ℝ) ↦
      (1 - q * memSuccessProb π q - q * (1 - q) * memJet π q 1) / (1 - memSuccessProb π q) := by
  rfl

@[simp]
theorem memBeta_apply (π : Measure ℕ) (q : ℝ) :
    memBeta π q =
      (1 - q * memSuccessProb π q - q * (1 - q) * memJet π q 1) / (1 - memSuccessProb π q) := by
  rfl

/-! ### Proposition 4.2: Fundamental Identity, Successful-Attempt Ratio, and Vanishing Rate -/

/-- Algebraic fundamental identity `1 + α - β = 0` whenever `memSuccessProb π q ≠ 1`. -/
theorem memAlpha_fundamental_identity_of_ne_one {π : Measure ℕ} {q : ℝ}
    (hp : memSuccessProb π q ≠ 1) : 1 + memAlpha π q - memBeta π q = 0 := by
  have h1p : 1 - memSuccessProb π q ≠ 0 := sub_ne_zero.mpr hp.symm
  rw [memAlpha_apply, memBeta_apply]; field_simp; ring

/-- Fundamental perturbation identity `1 + α - β = 0` (`Proposition 4.2(a)`). -/
theorem memAlpha_fundamental_identity {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    1 + memAlpha π q - memBeta π q = 0 :=
  memAlpha_fundamental_identity_of_ne_one (memSuccessProb_lt_one hπ0 hq).ne

/-- Equivalent form `β = 1 + α` of Proposition 4.2(a). -/
theorem memBeta_eq_one_add_memAlpha {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    memBeta π q = 1 + memAlpha π q := by
  linarith [memAlpha_fundamental_identity hπ0 hq]

/-- Unit-mean normalization `E[W] = 1` of `normalizedCompletionLaw π q` (`Remark 4.5`). -/
theorem integral_normalizedCompletionLaw_eq_one {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ w, w ∂(normalizedCompletionLaw π q) = 1 := by
  rw [normalizedCompletionLaw_apply,
    integral_map (f := fun w : ℝ ↦ w) .of_discrete continuous_id.aestronglyMeasurable]
  simp only [integral_div, integral_memorylessCompletionLaw_eq_memMean hπ0 hq,
    div_self (memMean_ne_zero hπ0 hq)]

/-- Random-variable unit-mean identity `E[T / E[T]] = 1` under `IsMemorylessCatastropheDecomp`. -/
theorem IsMemorylessCatastropheDecomp.integral_normalizedCompletionTime_eq_one {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T₀ : Ω → ℕ}
    {q : ℝ} {N : Ω → ℕ} {A : ℕ → Ω → ℕ} {B T : Ω → ℕ}
    (h : IsMemorylessCatastropheDecomp P T₀ q N A B T) :
    ∫ ω, ((T ω : ℝ) / memMean (P.map T₀) q) ∂P = 1 := by
  let _ : IsProbabilityMeasure (P.map T₀) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable h.aemeasurable_base MeasurableSet.univ]; simp⟩
  have hlaw := h.hasLaw_normalizedCompletionTime
  rw [← integral_normalizedCompletionLaw_eq_one h.decomp.base_zero h.decomp.rate_mem,
    ← hlaw.map_eq, integral_map (f := fun w : ℝ ↦ w) hlaw.aemeasurable
      continuous_id.aestronglyMeasurable]

/-- Successful-attempt mean ratio in terms of `memJet π q 1`:
`E[B] / μ = q * (1 - q) * D_1 / (1 - p)` (`Proposition 4.2(b)`). -/
theorem succAttemptMean_div_memMean_eq_jet {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ n : ℕ, (n : ℝ) ∂(succAttemptLaw π q)) / memMean π q =
      q * (1 - q) * memJet π q 1 / (1 - memSuccessProb π q) := by
  have hp := memSuccessProb_mem_Ioo hπ0 hq
  have hp0 : memSuccessProb π q ≠ 0 := hp.1.ne'
  have hp1 : 1 - memSuccessProb π q ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hq0 : q ≠ 0 := hq.1.ne'
  rw [integral_succAttemptLaw hπ0 hq, memMean_apply]
  field_simp

/-- Successful-attempt mean ratio in terms of `memAlpha`:
`E[B] / μ = (1 - q) * p / (1 - p) - α` (`Proposition 4.2(b)`). -/
theorem succAttemptMean_div_memMean {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ n : ℕ, (n : ℝ) ∂(succAttemptLaw π q)) / memMean π q =
      (1 - q) * memSuccessProb π q / (1 - memSuccessProb π q) - memAlpha π q := by
  have hp1 : 1 - memSuccessProb π q ≠ 0 := (sub_pos.mpr (memSuccessProb_lt_one hπ0 hq)).ne'
  rw [succAttemptMean_div_memMean_eq_jet hπ0 hq, memAlpha_apply]; field_simp; ring

/-! ### Jet Integral Representation and Uniform Exponential-Polynomial Bounds -/

private lemma pow_mul_pow_le_div_exp_log {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (n : ℝ) ^ k * s ^ n ≤ ((k : ℝ) / (Real.exp 1 * |Real.log s|)) ^ k := by
  have hlogs_neg : Real.log s < 0 := Real.log_neg hs.1 hs.2
  have ha_pos : 0 < |Real.log s| := abs_pos.mpr hlogs_neg.ne
  have ha_eq : |Real.log s| = -Real.log s := abs_of_neg hlogs_neg
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have ha_ne : |Real.log s| ≠ 0 := ha_pos.ne'
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let u := |Real.log s| * (n : ℝ) / (k : ℝ)
  have hpow : u ^ k ≤ (Real.exp (u - 1)) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (u - 1)]) k
  have hexp_pow : (Real.exp (u - 1)) ^ k = Real.exp (-(k : ℝ)) * s⁻¹ ^ n := by
    rw [← Real.exp_nat_mul]
    have hmul : (k : ℝ) * (u - 1) = -(k : ℝ) + (n : ℝ) * (-Real.log s) := by
      dsimp [u]; rw [ha_eq]; field_simp; ring
    rw [hmul, Real.exp_add, inv_pow, ← Real.rpow_natCast s n,
      Real.rpow_def_of_pos hs.1, ← Real.exp_neg]; ring
  rw [hexp_pow] at hpow
  have hs_pow_pos : 0 < s ^ n := pow_pos hs.1 n
  have hmul_s : u ^ k * s ^ n ≤ Real.exp (-(k : ℝ)) := by
    calc
      u ^ k * s ^ n ≤ (Real.exp (-(k : ℝ)) * s⁻¹ ^ n) * s ^ n :=
        mul_le_mul_of_nonneg_right hpow hs_pow_pos.le
      _ = Real.exp (-(k : ℝ)) := by
        rw [inv_pow, mul_assoc, inv_mul_cancel₀ hs_pow_pos.ne', mul_one]
  have hbase : ((k : ℝ) / |Real.log s|) * u = (n : ℝ) := by dsimp [u]; field_simp
  have hrewrite : (n : ℝ) ^ k * s ^ n = ((k : ℝ) / |Real.log s|) ^ k * (u ^ k * s ^ n) := by
    rw [← hbase, mul_pow, mul_assoc]
  have hexp_inv : Real.exp (-(k : ℝ)) = (Real.exp 1)⁻¹ ^ k := by
    rw [inv_pow, ← Real.exp_nat_mul, mul_one, Real.exp_neg]
  have hexp1_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [hrewrite]
  calc
    ((k : ℝ) / |Real.log s|) ^ k * (u ^ k * s ^ n)
        ≤ ((k : ℝ) / |Real.log s|) ^ k * Real.exp (-(k : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_s (by positivity)
    _ = ((k : ℝ) / (Real.exp 1 * |Real.log s|)) ^ k := by
          rw [hexp_inv, ← mul_pow]; congr 1; field_simp

/-- On `[0, 1)`, `z ^ k * g^{(k)}(z) = ∫ n, n.descFactorial k * z ^ n ∂π` for any finite measure
`π` on `ℕ`. -/
theorem pow_mul_iteratedDeriv_pgf_eq_integral (π : Measure ℕ) [IsFiniteMeasure π]
    {z : ℝ} (hz : z ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    z ^ k * iteratedDeriv k (pgf id π) z =
      ∫ n : ℕ, (n.descFactorial k : ℝ) * z ^ n ∂π := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [pow_zero, one_mul, iteratedDeriv_zero, pgf_def]; simp
  · rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
    · rw [zero_pow hk0, zero_mul]
      have hzero : (fun n : ℕ ↦ (n.descFactorial k : ℝ) * (0 : ℝ) ^ n) = 0 := by
        ext n; rcases eq_or_ne n 0 with rfl | hn0
        · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.pos_of_ne_zero hk0)]; simp
        · simp [zero_pow hn0]
      simp [hzero]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hz_Ioo : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz_pos, hz.2⟩
      have hz_ball : ‖z‖ₑ < (1 : ℝ≥0∞) := by
        rw [← ofReal_norm, ENNReal.ofReal_lt_one, Real.norm_eq_abs, abs_of_pos hz_pos]; exact hz.2
      have hint : Integrable (fun n : ℕ ↦ (n.descFactorial k : ℝ) * z ^ n) π := by
        refine (integrable_const (((k : ℝ) / (Real.exp 1 * |Real.log z|)) ^ k)).mono' .of_discrete
          (Filter.Eventually.of_forall fun n ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz_pos.le n))]
        have hdesc : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
          exact_mod_cast n.descFactorial_le_pow k
        exact (mul_le_mul_of_nonneg_right hdesc (pow_nonneg hz_pos.le n)).trans
          (pow_mul_pow_le_div_exp_log hz_Ioo hk1 n)
      rw [(hasFPowerSeriesOnBall_pgf π).iteratedDeriv_eq_tsum_descFactorial_mul_pow hz_ball k,
        ← tsum_mul_left, integral_countable hint]
      refine tsum_congr fun n ↦ ?_
      simp only [smul_eq_mul]
      by_cases hnk : k ≤ n
      · have hpow : z ^ k * z ^ (n - k) = z ^ n := by rw [← pow_add, Nat.add_sub_of_le hnk]
        calc
          z ^ k * ((n.descFactorial k : ℝ) * π.real {n} * z ^ (n - k))
              = π.real {n} * ((n.descFactorial k : ℝ) * (z ^ k * z ^ (n - k))) := by ring
          _ = π.real {n} * ((n.descFactorial k : ℝ) * z ^ n) := by rw [hpow]
      · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hnk)]

/-- Factorial-moment integral formula `(1 - q) ^ k * D_k = ∫ n, n.descFactorial k * (1 - q) ^ n ∂π`
for `q ∈ (0, 1)`. -/
theorem pow_mul_memJet_eq_integral (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    (1 - q) ^ k * memJet π q k = ∫ n : ℕ, (n.descFactorial k : ℝ) * (1 - q) ^ n ∂π := by
  rw [memJet_apply]
  exact pow_mul_iteratedDeriv_pgf_eq_integral π ⟨by linarith [hq.2], by linarith [hq.1]⟩ k

/-- All base PGF jet derivatives `D_k = g^{(k)}(1 - q)` are nonnegative for `q ∈ (0, 1)`. -/
theorem memJet_nonneg (π : Measure ℕ) [IsFiniteMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) : 0 ≤ memJet π q k := by
  have hs : 0 < 1 - q := sub_pos.mpr hq.2
  refine nonneg_of_mul_nonneg_right ?_ (pow_pos hs k)
  rw [pow_mul_memJet_eq_integral π hq k]
  exact integral_nonneg fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.le n)

/-- Uniform jet bound `z ^ k * g^{(k)}(z) ≤ (k / (e * |log(1 - q)|)) ^ k` on `[0, 1 - q]`. -/
theorem pow_mul_iteratedDeriv_pgf_le_on_Icc (π : Measure ℕ) [IsProbabilityMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 - q)) :
    z ^ k * iteratedDeriv k (pgf id π) z ≤
      ((k : ℝ) / (Real.exp 1 * |Real.log (1 - q)|)) ^ k := by
  have hs : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hs_pos : 0 < 1 - q := hs.1
  rw [pow_mul_iteratedDeriv_pgf_eq_integral π ⟨hz.1, hz.2.trans_lt hs.2⟩ k]
  let M := ((k : ℝ) / (Real.exp 1 * |Real.log (1 - q)|)) ^ k
  have hpt : ∀ n : ℕ, (n.descFactorial k : ℝ) * z ^ n ≤ M := fun n ↦ by
    have hdesc : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast n.descFactorial_le_pow k
    exact (mul_le_mul hdesc (pow_le_pow_left₀ hz.1 hz.2 n) (pow_nonneg hz.1 n)
      (by positivity)).trans (pow_mul_pow_le_div_exp_log hs hk n)
  have hint : Integrable (fun n : ℕ ↦ (n.descFactorial k : ℝ) * z ^ n) π := by
    refine (integrable_const M).mono' .of_discrete (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hz.1 n))]
    exact hpt n
  exact (integral_mono hint (integrable_const M) hpt).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

/-- Uniform jet bound `(1 - q) ^ k * D_k ≤ (k / (e * |log(1 - q)|)) ^ k`. -/
theorem pow_mul_memJet_le (π : Measure ℕ) [IsProbabilityMeasure π]
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {k : ℕ} (hk : 1 ≤ k) :
    (1 - q) ^ k * memJet π q k ≤
      ((k : ℝ) / (Real.exp 1 * |Real.log (1 - q)|)) ^ k := by
  rw [memJet_apply]
  exact pow_mul_iteratedDeriv_pgf_le_on_Icc π hq hk ⟨by linarith [hq.2], le_rfl⟩

/-- Concavity/Jensen bound `q * (1 - q) * D_1 ≤ (q / |log(1 - q)|) * (-p * log p)`
(`Proposition 4.2(c)`). -/
theorem mul_memJet_one_le_mul_neg_log {π : Measure ℕ} [IsProbabilityMeasure π]
    (hπ0 : π {0} = 0) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    q * (1 - q) * memJet π q 1 ≤
      (q / |Real.log (1 - q)|) * (-memSuccessProb π q * Real.log (memSuccessProb π q)) := by
  let s := 1 - q
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hp : memSuccessProb π q ∈ Set.Ioo (0 : ℝ) 1 := memSuccessProb_mem_Ioo hπ0 hq
  have hlogs_neg : Real.log s < 0 := Real.log_neg hs.1 hs.2
  have ha_pos : 0 < |Real.log s| := abs_pos.mpr hlogs_neg.ne
  have ha_eq : |Real.log s| = -Real.log s := abs_of_neg hlogs_neg
  let c₀ := -memSuccessProb π q * Real.log (memSuccessProb π q)
  let c₁ := 1 + Real.log (memSuccessProb π q)
  have htangent : ∀ n : ℕ, -(s ^ n) * Real.log (s ^ n) ≤
      c₀ - c₁ * (s ^ n - memSuccessProb π q) := fun n ↦ by
    have hy : 0 < s ^ n := pow_pos hs.1 n
    have hy_ne : s ^ n ≠ 0 := hy.ne'
    have hlog_div : Real.log (memSuccessProb π q) - Real.log (s ^ n) ≤
        memSuccessProb π q / s ^ n - 1 := by
      rw [← Real.log_div hp.1.ne' hy_ne]; exact Real.log_le_sub_one_of_pos (div_pos hp.1 hy)
    have hmul := mul_le_mul_of_nonneg_left hlog_div hy.le
    have hrhs : s ^ n * (memSuccessProb π q / s ^ n - 1) = memSuccessProb π q - s ^ n := by
      field_simp
    rw [hrhs] at hmul; dsimp [c₀, c₁]; linarith
  have hint_s : Integrable (fun n : ℕ ↦ s ^ n) π :=
    integrable_pow_of_abs_le_one aemeasurable_id (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  have hint_ns : Integrable (fun n : ℕ ↦ (n : ℝ) * s ^ n) π := by
    refine (integrable_const (((1 : ℝ) / (Real.exp 1 * |Real.log s|)) ^ 1)).mono' .of_discrete
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le n))]
    simpa using pow_mul_pow_le_div_exp_log hs le_rfl n
  have hlhs_eq : ∀ n : ℕ, -(s ^ n) * Real.log (s ^ n) = |Real.log s| * ((n : ℝ) * s ^ n) :=
    fun n ↦ by rw [Real.log_pow, ha_eq]; ring
  have hint_lhs : Integrable (fun n : ℕ ↦ -(s ^ n) * Real.log (s ^ n)) π := by
    simp_rw [hlhs_eq]; exact hint_ns.const_mul |Real.log s|
  let grhs : ℕ → ℝ := fun n ↦ c₁ * (s ^ n - memSuccessProb π q)
  have hgrhs_int : Integrable grhs π := (hint_s.sub (integrable_const _)).const_mul c₁
  have hint_le := integral_mono hint_lhs ((integrable_const c₀).sub hgrhs_int) htangent
  have hlhs_int : ∫ n : ℕ, (-(s ^ n) * Real.log (s ^ n)) ∂π =
      |Real.log s| * ((1 - q) * memJet π q 1) := by
    simp_rw [hlhs_eq]; rw [integral_const_mul]
    have hjet := pow_mul_memJet_eq_integral π hq 1
    simp only [pow_one, Nat.descFactorial_one] at hjet; rw [hjet]
  have hrhs_int : ∫ n : ℕ, (c₀ - grhs n) ∂π = c₀ := by
    rw [integral_sub (integrable_const c₀) hgrhs_int, integral_const, probReal_univ, one_smul]
    dsimp [grhs]
    rw [integral_const_mul, integral_sub hint_s (integrable_const _), integral_const,
      probReal_univ, one_smul]
    have hpgf : ∫ n : ℕ, s ^ n ∂π = memSuccessProb π q := by rw [memSuccessProb_apply, pgf_def]; rfl
    rw [hpgf, sub_self, mul_zero, sub_zero]
  change ∫ n : ℕ, (-(s ^ n) * Real.log (s ^ n)) ∂π ≤ ∫ n : ℕ, (c₀ - grhs n) ∂π at hint_le
  rw [hlhs_int, hrhs_int] at hint_le
  have hdiv : (1 - q) * memJet π q 1 ≤ c₀ / |Real.log s| := (le_div_iff₀' ha_pos).mpr hint_le
  calc
    q * (1 - q) * memJet π q 1 = q * ((1 - q) * memJet π q 1) := by ring
    _ ≤ q * (c₀ / |Real.log s|) := mul_le_mul_of_nonneg_left hdiv hq.1.le
    _ = (q / |Real.log (1 - q)|) * (-memSuccessProb π q * Real.log (memSuccessProb π q)) := by
          dsimp [s, c₀]; ring

/-- Explicit `O_q(p |ln p|)` bound on `memAlpha π q` when `memSuccessProb π q ≤ 1 / 2`
(`Proposition 4.2(c)`). -/
theorem abs_memAlpha_le_mul_log {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_q > 0, ∀ (π : Measure ℕ) [IsProbabilityMeasure π],
      π {0} = 0 → memSuccessProb π q ≤ 1 / 2 →
      |memAlpha π q| ≤ C_q * memSuccessProb π q * |Real.log (memSuccessProb π q)| := by
  have hs_pos : 0 < 1 - q := sub_pos.mpr hq.2
  have hq_pos : 0 < q := hq.1
  have ha_pos : 0 < |Real.log (1 - q)| := abs_pos.mpr (Real.log_neg hs_pos (by linarith)).ne
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  let C_q := 2 * ((1 - q) / Real.log 2 + q / |Real.log (1 - q)|)
  refine ⟨C_q, by dsimp [C_q]; positivity, fun π _ hπ0 hp_half ↦ ?_⟩
  have hp := memSuccessProb_mem_Ioo hπ0 hq
  have hp_pos : 0 < memSuccessProb π q := hp.1
  have hp1_pos : 0 < 1 - memSuccessProb π q := by linarith [hp.2]
  have hlogp_le : Real.log (memSuccessProb π q) ≤ -Real.log 2 := by
    have h1 := Real.log_le_log hp_pos hp_half
    rwa [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h1
  have habs_logp : |Real.log (memSuccessProb π q)| = -Real.log (memSuccessProb π q) :=
    abs_of_neg (by linarith)
  have hlog2_le : Real.log 2 ≤ |Real.log (memSuccessProb π q)| := by linarith
  have hp_le_plog : memSuccessProb π q ≤
      (1 / Real.log 2) * (memSuccessProb π q * |Real.log (memSuccessProb π q)|) := by
    calc
      memSuccessProb π q = (1 / Real.log 2) * (memSuccessProb π q * Real.log 2) := by field_simp
      _ ≤ (1 / Real.log 2) * (memSuccessProb π q * |Real.log (memSuccessProb π q)|) := by gcongr
  have hD_nn : 0 ≤ q * (1 - q) * memJet π q 1 :=
    mul_nonneg (mul_nonneg hq_pos.le hs_pos.le) (memJet_nonneg π hq 1)
  have hD_le : q * (1 - q) * memJet π q 1 ≤
      (q / |Real.log (1 - q)|) * (memSuccessProb π q * |Real.log (memSuccessProb π q)|) :=
    (mul_memJet_one_le_mul_neg_log hπ0 hq).trans_eq (by rw [habs_logp]; ring)
  have hnum_abs : |(1 - q) * (memSuccessProb π q - q * memJet π q 1)| ≤
      (1 - q) * memSuccessProb π q + q * (1 - q) * memJet π q 1 := by
    rw [show (1 - q) * (memSuccessProb π q - q * memJet π q 1) =
        (1 - q) * memSuccessProb π q - q * (1 - q) * memJet π q 1 by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg hD_nn])
  rw [memAlpha_apply, abs_div, abs_of_pos hp1_pos]
  calc
    |(1 - q) * (memSuccessProb π q - q * memJet π q 1)| / (1 - memSuccessProb π q)
        ≤ 2 * |(1 - q) * (memSuccessProb π q - q * memJet π q 1)| := by
            rw [div_le_iff₀ hp1_pos]
            nlinarith [abs_nonneg ((1 - q) * (memSuccessProb π q - q * memJet π q 1))]
    _ ≤ 2 * ((1 - q) * memSuccessProb π q + q * (1 - q) * memJet π q 1) := by gcongr
    _ ≤ 2 * ((1 - q) * ((1 / Real.log 2) *
          (memSuccessProb π q * |Real.log (memSuccessProb π q)|)) +
        (q / |Real.log (1 - q)|) *
          (memSuccessProb π q * |Real.log (memSuccessProb π q)|)) := by gcongr
    _ = C_q * memSuccessProb π q * |Real.log (memSuccessProb π q)| := by dsimp [C_q]; ring

private lemma mul_abs_log_le_two_sqrt {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    p * |Real.log p| ≤ 2 * Real.sqrt p := by
  have hp_pos : 0 < p := hp.1
  have hsqrt_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrt_ne : Real.sqrt p ≠ 0 := hsqrt_pos.ne'
  rw [abs_of_neg (Real.log_neg hp_pos hp.2)]
  have hlog_inv : -Real.log p = 2 * Real.log (1 / Real.sqrt p) := by
    rw [Real.log_div one_ne_zero hsqrt_ne, Real.log_one, zero_sub, Real.log_sqrt hp_pos.le]; ring
  have hle : Real.log (1 / Real.sqrt p) ≤ 1 / Real.sqrt p := by
    linarith [Real.log_le_sub_one_of_pos (div_pos one_pos hsqrt_pos)]
  calc
    p * (-Real.log p) = 2 * p * Real.log (1 / Real.sqrt p) := by rw [hlog_inv]; ring
    _ ≤ 2 * p * (1 / Real.sqrt p) := by gcongr
    _ = 2 * Real.sqrt p := by
          have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp_pos.le
          field_simp; linarith

/-- Explicit `O_q(√p)` upper bound on `|memAlpha π q|` when `memSuccessProb π q ≤ 1 / 2`. -/
theorem abs_memAlpha_le_sqrt {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C_q > 0, ∀ (π : Measure ℕ) [IsProbabilityMeasure π],
      π {0} = 0 → memSuccessProb π q ≤ 1 / 2 →
      |memAlpha π q| ≤ C_q * Real.sqrt (memSuccessProb π q) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_memAlpha_le_mul_log hq
  refine ⟨2 * C₀, by positivity, fun π _ hπ0 hp_half ↦ ?_⟩
  calc
    |memAlpha π q| ≤ C₀ * (memSuccessProb π q * |Real.log (memSuccessProb π q)|) := by
          linarith [hC₀ π hπ0 hp_half]
    _ ≤ C₀ * (2 * Real.sqrt (memSuccessProb π q)) :=
          mul_le_mul_of_nonneg_left (mul_abs_log_le_two_sqrt (memSuccessProb_mem_Ioo hπ0 hq))
            hC₀_pos.le
    _ = (2 * C₀) * Real.sqrt (memSuccessProb π q) := by ring

/-- `memAlpha (π i) q → 0` along any filter along which `memSuccessProb (π i) q → 0`
(`Proposition 4.2(c)`). -/
theorem tendsto_memAlpha_zero {ι : Type*} {l : Filter ι} {π : ι → Measure ℕ}
    [∀ i, IsProbabilityMeasure (π i)] {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hπ0 : ∀ᶠ i in l, (π i) {0} = 0)
    (hp : Tendsto (fun i ↦ memSuccessProb (π i) q) l (𝓝 0)) :
    Tendsto (fun i ↦ memAlpha (π i) q) l (𝓝 0) := by
  obtain ⟨C_q, _, hC⟩ := abs_memAlpha_le_sqrt hq
  have hp_half : ∀ᶠ i in l, memSuccessProb (π i) q ≤ 1 / 2 :=
    hp.eventually (ge_mem_nhds (by norm_num))
  have hsqrt : Tendsto (fun i ↦ C_q * Real.sqrt (memSuccessProb (π i) q)) l (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hp).const_mul C_q
  refine squeeze_zero_norm' ?_ hsqrt
  filter_upwards [hπ0, hp_half] with i hi0 hi_half
  simpa only [Real.norm_eq_abs] using hC (π i) hi0 hi_half

/-! ### Second-Order Exponential and Base-PGF Taylor Bounds -/

/-- Two-sided quadratic remainder bound `0 ≤ exp(-x) - (1 - x) ≤ x ^ 2 / 2` for `x ≥ 0`. -/
theorem exp_neg_sub_linear_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-x)], ?_⟩
  let f : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - (1 - t))
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (t + Real.exp (-t) - 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ((2 : ℝ) * t ^ (2 - 1) / 2) t :=
      (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-t) * (-1 : ℝ)) t :=
      (hasDerivAt_id' t).neg.exp
    have h3 : HasDerivAt (fun u : ℝ ↦ 1 - u) ((0 : ℝ) - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
    exact (h1.sub (h2.sub h3)).congr_deriv (by ring)
  have hf_mono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hf_deriv t).differentiableAt) fun t ↦ ?_
    rw [(hf_deriv t).deriv]; linarith [Real.add_one_le_exp (-t)]
  have hf0 : f 0 ≤ f x := hf_mono hx
  dsimp [f] at hf0; linarith [Real.exp_zero]

/-- Uniform second-order remainder bound for `g(exp(-ε) * (1 - q))` around `1 - q` (`ε ≥ 0`). -/
theorem pgf_exp_neg_sub_linear_bounds (π : Measure ℕ) [IsProbabilityMeasure π]
    {q ε : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hε : 0 ≤ ε) :
    0 ≤ pgf id π (Real.exp (-ε) * (1 - q)) -
        (memSuccessProb π q - (1 - q) * memJet π q 1 * ε) ∧
      pgf id π (Real.exp (-ε) * (1 - q)) -
        (memSuccessProb π q - (1 - q) * memJet π q 1 * ε) ≤
        2 / (Real.exp 1 * |Real.log (1 - q)|) ^ 2 * ε ^ 2 := by
  let s := 1 - q
  have hs : s ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  let u := Real.exp (-ε) * s
  have hu_nn : 0 ≤ u := mul_nonneg (Real.exp_pos _).le hs.1.le
  have hu_le_s : u ≤ s := mul_le_of_le_one_left hs.1.le (Real.exp_le_one_iff.mpr (by linarith))
  have hint_u : Integrable (fun n : ℕ ↦ u ^ n) π :=
    integrable_pow_of_abs_le_one aemeasurable_id (abs_le.mpr ⟨by linarith, hu_le_s.trans hs.2.le⟩)
  have hint_s : Integrable (fun n : ℕ ↦ s ^ n) π :=
    integrable_pow_of_abs_le_one aemeasurable_id (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩)
  have hint_ns : Integrable (fun n : ℕ ↦ (n : ℝ) * s ^ n) π := by
    refine (integrable_const (((1 : ℝ) / (Real.exp 1 * |Real.log s|)) ^ 1)).mono' .of_discrete
      (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1.le n))]
    simpa using pow_mul_pow_le_div_exp_log hs le_rfl n
  let M₂ := ((2 : ℝ) / (Real.exp 1 * |Real.log s|)) ^ 2
  have hpt : ∀ n : ℕ, u ^ n - (s ^ n - (n : ℝ) * s ^ n * ε) =
      s ^ n * (Real.exp (-((n : ℝ) * ε)) - (1 - (n : ℝ) * ε)) := fun n ↦ by
    dsimp [u]; rw [mul_pow, ← Real.exp_nat_mul]; ring
  have hjet1 : (1 - q) * memJet π q 1 = ∫ n : ℕ, (n : ℝ) * s ^ n ∂π := by
    simpa [s] using pow_mul_memJet_eq_integral π hq 1
  have hdiff_int : pgf id π u - (memSuccessProb π q - (1 - q) * memJet π q 1 * ε) =
      ∫ n : ℕ, (u ^ n - (s ^ n - (n : ℝ) * s ^ n * ε)) ∂π := by
    have hs1 := integral_sub hint_u (hint_s.sub (hint_ns.mul_const ε))
    have hs2 := integral_sub hint_s (hint_ns.mul_const ε)
    dsimp [Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2, integral_mul_const, ← hjet1, pgf_def, memSuccessProb_apply, pgf_def]
    rfl
  rw [hdiff_int]
  refine ⟨integral_nonneg fun n ↦ by
      rw [hpt n]
      exact mul_nonneg (pow_nonneg hs.1.le n)
        (exp_neg_sub_linear_bounds (mul_nonneg (Nat.cast_nonneg n) hε)).1, ?_⟩
  have hbound : ∀ n : ℕ, u ^ n - (s ^ n - (n : ℝ) * s ^ n * ε) ≤ (M₂ / 2) * ε ^ 2 := fun n ↦ by
    rw [hpt n]
    have hexp := (exp_neg_sub_linear_bounds (mul_nonneg (Nat.cast_nonneg n) hε)).2
    calc
      s ^ n * (Real.exp (-((n : ℝ) * ε)) - (1 - (n : ℝ) * ε))
          ≤ s ^ n * (((n : ℝ) * ε) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hexp (pow_nonneg hs.1.le n)
      _ = ((n : ℝ) ^ 2 * s ^ n) / 2 * ε ^ 2 := by ring
      _ ≤ (M₂ / 2) * ε ^ 2 := by gcongr; exact pow_mul_pow_le_div_exp_log hs (by norm_num) n
  calc
    (∫ n : ℕ, (u ^ n - (s ^ n - (n : ℝ) * s ^ n * ε)) ∂π)
        ≤ ∫ _ : ℕ, (M₂ / 2) * ε ^ 2 ∂π :=
          integral_mono (hint_u.sub (hint_s.sub (hint_ns.mul_const ε))) (integrable_const _) hbound
    _ = 2 / (Real.exp 1 * |Real.log (1 - q)|) ^ 2 * ε ^ 2 := by
          rw [integral_const, probReal_univ, one_smul]; dsimp only [M₂, s]; ring

end Papers.arxiv_2609_16566
