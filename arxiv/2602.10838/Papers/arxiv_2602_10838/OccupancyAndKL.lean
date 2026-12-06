module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, David Šiška, Lukasz Szpruch,
   "Mirror descent actor-critic methods for entropy regularised MDPs in general spaces:
   stability and convergence", arXiv:2602.10838, https://arxiv.org/abs/2602.10838. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_10838.Defs
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

/-!
# Occupancy Measures, Sequence Supremum Bounds, and KL Inequalities (`arXiv:2602.10838`)

Foundational analytic estimates for the stability and convergence proofs of entropy-regularised
actor-critic methods:

* Sequence supremum bound (`sup_sequence_bound`, `prefixSup`).
* Discounted state and state-action occupancy measure series expansions, lower bounds,
  nonpositive-function smoothing (`lemma_L_smooth`), and the one-step transition inequality
  `d^π_{J_π β} ≤ (1/γ) d^π_β` (`jointOccupancyMeasure_jTransitionOp_le`).
* Kullback-Leibler divergence formulas and bounds for admissible Gibbs policies
  (`AdmissiblePolicy`), including the normalized log-density bound (`technical_KL_ln`), finite
  action-space KL bound, total variation and Pinsker integral inequalities, and two-policy KL
  difference estimate.

## Main declarations

* `Papers.arxiv_2602_10838.prefixSup`, `sup_sequence_bound`: running prefix supremum and
  contractive recursion bound.
* `Papers.arxiv_2602_10838.stateOccupancyMeasure_apply`, `lintegral_stateOccupancyMeasure`,
  `integral_stateOccupancyMeasure`, `stateOccupancyMeasure_ge_one_sub_gamma`, `lemma_L_smooth`,
  `jointOccupancyMeasure_pow_series`, `jointOccupancyMeasure_jTransitionOp_le`,
  `integral_jointStepKernel_jointOccupancyMeasure_eq`,
  `integral_jointStepKernel_jointOccupancyMeasure_le`: occupancy measure identities and bounds.
* `Papers.arxiv_2602_10838.AdmissiblePolicy.klDiv_toKernel_ne_top`,
  `AdmissiblePolicy.klDiv_toKernel_eq`, `AdmissiblePolicy.toReal_klDiv_toKernel_eq`,
  `AdmissiblePolicy.toReal_klDiv_toKernel_le_sup_normalizedLogDensity`, `technical_KL_ln`,
  `toReal_klDiv_le_neg_log_inf_singleton`, `toReal_klDiv_le_log_card_of_uniform`,
  `abs_integral_sub_integral_le_tvDist`, `abs_integral_sub_integral_le_sqrt_two_mul_klDiv`,
  `AdmissiblePolicy.klDiv_toKernel_toKernel_ne_top`,
  `AdmissiblePolicy.toReal_klDiv_toKernel_toKernel_eq`,
  `AdmissiblePolicy.toReal_klDiv_toKernel_sub_toReal_klDiv_toKernel_le`: KL and Pinsker bounds.

## Source correspondence

* `arxiv_11_02-3.tex`: Corollary `cor:finite_action_space`
  (proof at L817-826), Lemma `lemma:technical_KL_ln` (L587-602), Lemma `lemma:sup_lemma`
  (L603-622), Lemma `lemma:L_smooth` (L678-690), Theorem `thm:lipschitz_holder` proof
  (L976-985), and `zorba2025` Lemma 5.1 (L1128).

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_10838

section SequenceSupremum

/-- Running prefix supremum `sup_{0 ≤ r ≤ n} a r`. -/
noncomputable def prefixSup (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ a

theorem prefixSup_def (a : ℕ → ℝ) (n : ℕ) :
    prefixSup a n =
      (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ a := by rfl

@[simp]
theorem prefixSup_zero (a : ℕ → ℝ) : prefixSup a 0 = a 0 := by
  simp [prefixSup_def]

theorem prefixSup_succ (a : ℕ → ℝ) (n : ℕ) :
    prefixSup a (n + 1) = max (prefixSup a n) (a (n + 1)) := by
  simp [prefixSup_def, Finset.range_add_one, Finset.sup'_insert, max_comm]

theorem le_prefixSup {a : ℕ → ℝ} {r n : ℕ} (hr : r ≤ n) : a r ≤ prefixSup a n := by
  rw [prefixSup_def]
  exact Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

theorem prefixSup_le_iff {a : ℕ → ℝ} {n : ℕ} {b : ℝ} :
    prefixSup a n ≤ b ↔ ∀ r ≤ n, a r ≤ b :=
  ⟨fun h _ hr ↦ (le_prefixSup hr).trans h,
    fun h ↦ Finset.sup'_le _ _ fun r hr ↦ h r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))⟩

theorem prefixSup_nonneg {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (n : ℕ) : 0 ≤ prefixSup a n :=
  (ha 0).trans (le_prefixSup (Nat.zero_le n))

/-- Contractive prefix-supremum recursion bound (`lemma:sup_lemma`): if `a n ≥ 0` and
`a (n + 1) ≤ κ * prefixSup a n + c` with `c ≥ 0`, `0 ≤ κ < 1`, then
`prefixSup a n ≤ a 0 + c / (1 - κ)` for all `n`. -/
theorem sup_sequence_bound {a : ℕ → ℝ} {κ c : ℝ} (ha : ∀ n, 0 ≤ a n) (hc : 0 ≤ c)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1) (hrec : ∀ n, a (n + 1) ≤ κ * prefixSup a n + c) :
    ∀ n : ℕ, prefixSup a n ≤ a 0 + c / (1 - κ) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ₁
  have hM : a 0 ≤ a 0 + c / (1 - κ) := le_add_of_nonneg_right (div_nonneg hc h1κ.le)
  have hstep : κ * (a 0 + c / (1 - κ)) + c ≤ a 0 + c / (1 - κ) := by
    have hmul : κ * (a 0 + c / (1 - κ)) + c = κ * a 0 + c / (1 - κ) := by
      have hne : 1 - κ ≠ 0 := h1κ.ne'
      field_simp [hne]; ring
    rw [hmul]; nlinarith [ha 0]
  intro n
  induction n with
  | zero => simpa using hM
  | succ n ih =>
    rw [prefixSup_succ]
    refine max_le ih ?_
    calc a (n + 1)
        ≤ κ * prefixSup a n + c := hrec n
      _ ≤ κ * (a 0 + c / (1 - κ)) + c := by gcongr
      _ ≤ a 0 + c / (1 - κ) := hstep

/-- Pointwise consequence of `sup_sequence_bound`: `a n ≤ a 0 + c / (1 - κ)` for all `n`. -/
theorem seq_le_of_sup_sequence_bound {a : ℕ → ℝ} {κ c : ℝ} (ha : ∀ n, 0 ≤ a n) (hc : 0 ≤ c)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ < 1) (hrec : ∀ n, a (n + 1) ≤ κ * prefixSup a n + c) :
    ∀ n : ℕ, a n ≤ a 0 + c / (1 - κ) :=
  fun n ↦ (le_prefixSup le_rfl).trans (sup_sequence_bound ha hc hκ₀ hκ₁ hrec n)

end SequenceSupremum

section OccupancyMeasures

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Series decomposition of `geomKernelSeries κ γ ∘ₘ ρ` as a countable sum of rescaled
multi-step pushforward measures. -/
theorem geomKernelSeries_comp_measure {α : Type*} [MeasurableSpace α]
    (κ : Kernel α α) (γ : ℝ) (ρ : Measure α) :
    geomKernelSeries κ γ ∘ₘ ρ =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((1 - γ) * γ ^ n) • ((κ ^ n : Kernel α α) ∘ₘ ρ) := by
  ext s hs
  rw [Measure.bind_apply hs (geomKernelSeries κ γ).aemeasurable, Measure.sum_apply _ hs]
  simp_rw [geomKernelSeries_apply' κ γ _ hs, smul_apply, smul_eq_mul,
    Measure.bind_apply hs (κ ^ _).aemeasurable]
  have hmeas : ∀ n : ℕ,
      AEMeasurable (fun a ↦ ENNReal.ofReal ((1 - γ) * γ ^ n) * (κ ^ n) a s) ρ :=
    fun n ↦ (measurable_const.mul ((κ ^ n).measurable_coe hs)).aemeasurable
  rw [lintegral_tsum hmeas]
  congr 1 with n
  rw [lintegral_const_mul _ ((κ ^ n).measurable_coe hs)]

/-- Series expansion of `stateOccupancyMeasure` as a countable sum of measures. -/
theorem stateOccupancyMeasure_eq_sum (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (ρ : Measure S) :
    stateOccupancyMeasure P pi γ ρ =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((1 - γ) * γ ^ n) • ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) := by
  rw [stateOccupancyMeasure_def, stateOccupancyKernel_def]
  exact geomKernelSeries_comp_measure (stateStepKernel P pi) γ ρ

/-- Set-wise series expansion of `stateOccupancyMeasure`. -/
theorem stateOccupancyMeasure_apply (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (ρ : Measure S) {E : Set S} (hE : MeasurableSet E) :
    stateOccupancyMeasure P pi γ ρ E =
      ∑' n : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ n) *
        ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) E := by
  rw [stateOccupancyMeasure_eq_sum, Measure.sum_apply _ hE]
  simp [smul_eq_mul]

/-- Lebesgue integral against `stateOccupancyMeasure` as a discounted series. -/
theorem lintegral_stateOccupancyMeasure (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (ρ : Measure S) (g : S → ℝ≥0∞) :
    ∫⁻ s, g s ∂(stateOccupancyMeasure P pi γ ρ) =
      ∑' n : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ n) *
        ∫⁻ s, g s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) := by
  rw [stateOccupancyMeasure_eq_sum, lintegral_sum_measure]
  simp [lintegral_smul_measure]

/-- Bochner integral against `stateOccupancyMeasure` for bounded measurable functions. -/
theorem integral_stateOccupancyMeasure (P : Kernel (S × A) S) (pi : Kernel S A)
    [IsMarkovKernel P] [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) [IsFiniteMeasure ρ] {f : S → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ s, |f s| ≤ M) :
    ∫ s, f s ∂(stateOccupancyMeasure P pi γ ρ) =
      (1 - γ) * ∑' n : ℕ, γ ^ n * ∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hMarkov : IsMarkovKernel (stateOccupancyKernel P pi γ) :=
    isMarkovKernel_stateOccupancyKernel P pi hγ₀ hγ₁
  have : IsFiniteMeasure (stateOccupancyMeasure P pi γ ρ) := by
    rw [stateOccupancyMeasure_def]; infer_instance
  have hf_int : Integrable f (stateOccupancyMeasure P pi γ ρ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ hM)
  rw [stateOccupancyMeasure_eq_sum] at hf_int ⊢
  rw [integral_sum_measure hf_int]
  have hterm : ∀ n : ℕ,
      ∫ s, f s ∂(ENNReal.ofReal ((1 - γ) * γ ^ n) •
          ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)) =
        (1 - γ) * (γ ^ n * ∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)) := by
    intro n
    have hnonneg : 0 ≤ (1 - γ) * γ ^ n :=
      mul_nonneg (sub_nonneg.mpr hγ₁.le) (pow_nonneg hγ₀ n)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hnonneg, smul_eq_mul, mul_assoc]
  simp_rw [hterm]
  have hsumm : Summable fun n : ℕ ↦
      γ ^ n * ∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_left
      (M * ρ.real Set.univ)) fun n ↦ ?_
    have : IsFiniteMeasure ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) := inferInstance
    have hf_n : Integrable f ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ hM)
    have hbound :
        ‖∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)‖ ≤ M * ρ.real Set.univ := by
      calc ‖∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)‖
          ≤ ∫ s, ‖f s‖ ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ : S, M ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) :=
            integral_mono hf_n.norm (integrable_const M) (fun s ↦ by simpa using hM s)
        _ = M * ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ).real Set.univ := by
            rw [integral_const, smul_eq_mul, mul_comm]
        _ = M * ρ.real Set.univ := by simp [Measure.real, Measure.comp_apply_univ]
    calc ‖γ ^ n * ∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)‖
        = γ ^ n * ‖∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)‖ := by
          rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hγ₀ n)]
      _ ≤ γ ^ n * (M * ρ.real Set.univ) := mul_le_mul_of_nonneg_left hbound (pow_nonneg hγ₀ n)
      _ = M * ρ.real Set.univ * γ ^ n := by ring
  rw [tsum_mul_left]

/-- Bochner integral against `stateOccupancyMeasure` for a `BoundedBorelMap`. -/
theorem integral_stateOccupancyMeasure_bb (P : Kernel (S × A) S) (pi : Kernel S A)
    [IsMarkovKernel P] [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) [IsFiniteMeasure ρ] (f : BoundedBorelMap S ℝ) :
    ∫ s, f s ∂(stateOccupancyMeasure P pi γ ρ) =
      (1 - γ) * ∑' n : ℕ, γ ^ n * ∫ s, f s ∂((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ) := by
  obtain ⟨M, _, hM⟩ := f.exists_bound
  exact integral_stateOccupancyMeasure P pi hγ₀ hγ₁ ρ f.measurable ⟨M, fun s ↦ hM s⟩

/-- Lower bound `ENNReal.ofReal (1 - γ) • ρ ≤ stateOccupancyMeasure P pi γ ρ` from the `n = 0`
term. -/
theorem stateOccupancyMeasure_ge_one_sub_gamma (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (ρ : Measure S) :
    ENNReal.ofReal (1 - γ) • ρ ≤ stateOccupancyMeasure P pi γ ρ := by
  rw [stateOccupancyMeasure_eq_sum]
  have h0 : ENNReal.ofReal (1 - γ) • ρ =
      ENNReal.ofReal ((1 - γ) * γ ^ 0) • ((stateStepKernel P pi ^ 0 : Kernel S S) ∘ₘ ρ) := by
    rw [pow_zero, mul_one, pow_zero, ProbabilityTheory.Kernel.one_def, Measure.id_comp]
  rw [h0]
  exact Measure.le_sum (fun n : ℕ ↦
    ENNReal.ofReal ((1 - γ) * γ ^ n) • ((stateStepKernel P pi ^ n : Kernel S S) ∘ₘ ρ)) 0

/-- Lebesgue integral lower bound `(1 - γ) * ∫⁻ f dρ ≤ ∫⁻ f d(stateOccupancyMeasure ...)` . -/
theorem lintegral_stateOccupancyMeasure_ge (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (ρ : Measure S) (g : S → ℝ≥0∞) :
    ENNReal.ofReal (1 - γ) * ∫⁻ s, g s ∂ρ ≤
      ∫⁻ s, g s ∂(stateOccupancyMeasure P pi γ ρ) := by
  calc ENNReal.ofReal (1 - γ) * ∫⁻ s, g s ∂ρ
      = ∫⁻ s, g s ∂(ENNReal.ofReal (1 - γ) • ρ) := by rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ∫⁻ s, g s ∂(stateOccupancyMeasure P pi γ ρ) :=
        lintegral_mono' (stateOccupancyMeasure_ge_one_sub_gamma P pi γ ρ) le_rfl

/-- Bochner integral lower bound for nonnegative bounded measurable functions against
`stateOccupancyMeasure`. -/
theorem integral_stateOccupancyMeasure_ge (P : Kernel (S × A) S) (pi : Kernel S A)
    [IsMarkovKernel P] [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : Measure S) [IsFiniteMeasure ρ] {f : S → ℝ} (hf_meas : Measurable f)
    (hf_bdd : ∃ M : ℝ, ∀ s, |f s| ≤ M) (hf_nonneg : ∀ s, 0 ≤ f s) :
    (1 - γ) * ∫ s, f s ∂ρ ≤ ∫ s, f s ∂(stateOccupancyMeasure P pi γ ρ) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hMarkov : IsMarkovKernel (stateOccupancyKernel P pi γ) :=
    isMarkovKernel_stateOccupancyKernel P pi hγ₀ hγ₁
  have : IsFiniteMeasure (stateOccupancyMeasure P pi γ ρ) := by
    rw [stateOccupancyMeasure_def]; infer_instance
  have hf_int : Integrable f (stateOccupancyMeasure P pi γ ρ) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ hM)
  have hle := integral_mono_measure (stateOccupancyMeasure_ge_one_sub_gamma P pi γ ρ)
    (ae_of_all _ hf_nonneg) hf_int
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (sub_nonneg.mpr hγ₁.le), smul_eq_mul] at hle

/-- Smoothing inequality for nonpositive functions (`lemma:L_smooth`):
if `F ≤ 0` is bounded measurable, then
`(1 / (1 - γ)) * ∫ s', F s' ∂(stateOccupancyMeasure P pi γ (Measure.dirac s)) ≤ F s`. -/
theorem lemma_L_smooth (P : Kernel (S × A) S) (pi : Kernel S A)
    [IsMarkovKernel P] [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S)
    {F : S → ℝ} (hF_meas : Measurable F) (hF_bdd : ∃ M : ℝ, ∀ s', |F s'| ≤ M)
    (hF_nonpos : ∀ s', F s' ≤ 0) :
    1 / (1 - γ) * ∫ s', F s' ∂(stateOccupancyMeasure P pi γ (Measure.dirac s)) ≤ F s := by
  obtain ⟨M, hM⟩ := hF_bdd
  have hge := integral_stateOccupancyMeasure_ge P pi hγ₀ hγ₁ (Measure.dirac s)
    hF_meas.neg ⟨M, fun s' ↦ by simpa using hM s'⟩ (fun s' ↦ neg_nonneg.mpr (hF_nonpos s'))
  change (1 - γ) * ∫ s', -F s' ∂Measure.dirac s ≤
    ∫ s', -F s' ∂stateOccupancyMeasure P pi γ (Measure.dirac s) at hge
  rw [integral_neg, integral_neg, integral_dirac' F s hF_meas.stronglyMeasurable] at hge
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hmul : ∫ s', F s' ∂(stateOccupancyMeasure P pi γ (Measure.dirac s)) ≤ (1 - γ) * F s := by
    linarith
  calc 1 / (1 - γ) * ∫ s', F s' ∂(stateOccupancyMeasure P pi γ (Measure.dirac s))
      ≤ 1 / (1 - γ) * ((1 - γ) * F s) := mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = F s := by field_simp [h1γ.ne']

/-- `BoundedBorelMap` version of `lemma_L_smooth`. -/
theorem lemma_L_smooth_bb (P : Kernel (S × A) S) (pi : Kernel S A)
    [IsMarkovKernel P] [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (s : S)
    (F : BoundedBorelMap S ℝ) (hF_nonpos : ∀ s', F s' ≤ 0) :
    1 / (1 - γ) * ∫ s', F s' ∂(stateOccupancyMeasure P pi γ (Measure.dirac s)) ≤ F s := by
  obtain ⟨M, _, hM⟩ := F.exists_bound
  exact lemma_L_smooth P pi hγ₀ hγ₁ s F.measurable ⟨M, fun s' ↦ hM s'⟩ hF_nonpos

/-- Series expansion of `jointOccupancyMeasure` as a countable sum of measures. -/
theorem jointOccupancyMeasure_pow_series (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (β : Measure (S × A)) :
    jointOccupancyMeasure P pi γ β =
      Measure.sum fun n : ℕ ↦
        ENNReal.ofReal ((1 - γ) * γ ^ n) •
          ((jointStepKernel P pi ^ n : Kernel (S × A) (S × A)) ∘ₘ β) := by
  rw [jointOccupancyMeasure_def, jointOccupancyKernel_def]
  exact geomKernelSeries_comp_measure (jointStepKernel P pi) γ β

/-- Intertwining of kernel power with one-step pushforward. -/
private theorem pow_comp_one_step {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (β : Measure α) (n : ℕ) :
    (κ ^ n : Kernel α α) ∘ₘ (κ ∘ₘ β) = (κ ^ (n + 1) : Kernel α α) ∘ₘ β := by
  have h : (κ ^ n) ∘ₖ κ = κ ^ (n + 1) := by
    simpa only [pow_one] using (ProbabilityTheory.Kernel.pow_add κ n 1).symm
  rw [Measure.comp_assoc, h]

/-- Commutativity of one-step pushforward with `jointStepKernel` and `jointOccupancyMeasure`. -/
private theorem one_step_comp_pow {α : Type*} [MeasurableSpace α] (κ : Kernel α α)
    (β : Measure α) (n : ℕ) :
    κ ∘ₘ ((κ ^ n : Kernel α α) ∘ₘ β) = (κ ^ (n + 1) : Kernel α α) ∘ₘ β := by
  have h : κ ∘ₖ (κ ^ n) = κ ^ (n + 1) := by
    simpa only [pow_one, Nat.add_comm 1 n] using (ProbabilityTheory.Kernel.pow_add κ 1 n).symm
  rw [Measure.comp_assoc, h]

/-- Pushing `jointOccupancyMeasure P pi γ β` forward by one step of `jointStepKernel P pi`
equals `jointOccupancyMeasure P pi γ (jTransitionOp P pi β)`. -/
theorem jointStepKernel_comp_jointOccupancyMeasure (P : Kernel (S × A) S) (pi : Kernel S A)
    (γ : ℝ) (β : Measure (S × A)) :
    jointStepKernel P pi ∘ₘ jointOccupancyMeasure P pi γ β =
      jointOccupancyMeasure P pi γ (jTransitionOp P pi β) := by
  ext E hE
  rw [Measure.bind_apply hE (jointStepKernel P pi).aemeasurable,
    jointOccupancyMeasure_pow_series, lintegral_sum_measure,
    jointOccupancyMeasure_pow_series, Measure.sum_apply _ hE]
  congr 1 with n
  rw [lintegral_smul_measure, smul_apply, smul_eq_mul, smul_eq_mul,
    ← Measure.bind_apply hE (jointStepKernel P pi).aemeasurable,
    one_step_comp_pow, jTransitionOp_def, pow_comp_one_step]

/-- Measure-level `zorba2025` Lemma 5.1 inequality:
`d^π_{J_π β} ≤ (1 / γ) d^π_β` for `0 < γ < 1`. -/
theorem jointOccupancyMeasure_jTransitionOp_le (P : Kernel (S × A) S) (pi : Kernel S A)
    {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (β : Measure (S × A)) :
    jointOccupancyMeasure P pi γ (jTransitionOp P pi β) ≤
      ENNReal.ofReal (1 / γ) • jointOccupancyMeasure P pi γ β := by
  refine Measure.le_iff.mpr fun E hE ↦ ?_
  rw [jointOccupancyMeasure_pow_series, Measure.sum_apply _ hE, smul_apply, smul_eq_mul,
    jointOccupancyMeasure_pow_series, Measure.sum_apply _ hE]
  simp only [smul_apply, smul_eq_mul, jTransitionOp_def, pow_comp_one_step]
  have hterm : ∀ n : ℕ,
      ENNReal.ofReal ((1 - γ) * γ ^ n) *
          ((jointStepKernel P pi ^ (n + 1) : Kernel (S × A) (S × A)) ∘ₘ β) E =
        ENNReal.ofReal (1 / γ) *
          (ENNReal.ofReal ((1 - γ) * γ ^ (n + 1)) *
            ((jointStepKernel P pi ^ (n + 1) : Kernel (S × A) (S × A)) ∘ₘ β) E) := by
    intro n
    have hcoeff : (1 - γ) * γ ^ n = (1 / γ) * ((1 - γ) * γ ^ (n + 1)) := by
      field_simp [hγ₀.ne']; ring
    rw [hcoeff, ENNReal.ofReal_mul (by positivity), mul_assoc]
  calc ∑' n : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ n) *
          ((jointStepKernel P pi ^ (n + 1) : Kernel (S × A) (S × A)) ∘ₘ β) E
      = ENNReal.ofReal (1 / γ) *
          ∑' n : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ (n + 1)) *
            ((jointStepKernel P pi ^ (n + 1) : Kernel (S × A) (S × A)) ∘ₘ β) E := by
        simp_rw [hterm, ENNReal.tsum_mul_left]
    _ ≤ ENNReal.ofReal (1 / γ) *
          ∑' m : ℕ, ENNReal.ofReal ((1 - γ) * γ ^ m) *
            ((jointStepKernel P pi ^ m : Kernel (S × A) (S × A)) ∘ₘ β) E :=
        mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_injective Nat.succ_injective fun m ↦
            ENNReal.ofReal ((1 - γ) * γ ^ m) *
              ((jointStepKernel P pi ^ m : Kernel (S × A) (S × A)) ∘ₘ β) E)
          bot_le

/-- Equality of integrals over `jointStepKernel P pi ∘ₘ jointOccupancyMeasure P pi γ β` and
`jointOccupancyMeasure P pi γ (jTransitionOp P pi β)`. -/
theorem integral_jointStepKernel_jointOccupancyMeasure_eq (P : Kernel (S × A) S)
    (pi : Kernel S A) (γ : ℝ) (β : Measure (S × A)) (f : S × A → ℝ) :
    ∫ sa, f sa ∂(jointStepKernel P pi ∘ₘ jointOccupancyMeasure P pi γ β) =
      ∫ sa, f sa ∂(jointOccupancyMeasure P pi γ (jTransitionOp P pi β)) := by
  rw [jointStepKernel_comp_jointOccupancyMeasure]

/-- Integral inequality from `zorba2025` Lemma 5.1: for nonnegative bounded measurable `f` and
`0 < γ < 1`, the one-step pushforward integral is bounded by `(1 / γ)` times the occupancy
integral. -/
theorem integral_jointStepKernel_jointOccupancyMeasure_le (P : Kernel (S × A) S)
    (pi : Kernel S A) [IsMarkovKernel P] [IsMarkovKernel pi] {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (β : Measure (S × A)) [IsProbabilityMeasure β] {f : S × A → ℝ}
    (hf_meas : Measurable f) (hf_bdd : ∃ M : ℝ, ∀ sa, |f sa| ≤ M)
    (hf_nonneg : ∀ sa, 0 ≤ f sa) :
    ∫ sa, f sa ∂(jointStepKernel P pi ∘ₘ jointOccupancyMeasure P pi γ β) ≤
      (1 / γ) * ∫ sa, f sa ∂(jointOccupancyMeasure P pi γ β) := by
  obtain ⟨M, hM⟩ := hf_bdd
  have hprob : IsProbabilityMeasure (jointOccupancyMeasure P pi γ β) :=
    isProbabilityMeasure_jointOccupancyMeasure P pi hγ₀.le hγ₁ β
  have hf_int : Integrable f (jointOccupancyMeasure P pi γ β) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M (ae_of_all _ hM)
  rw [integral_jointStepKernel_jointOccupancyMeasure_eq]
  have hle := integral_mono_measure (jointOccupancyMeasure_jTransitionOp_le P pi hγ₀ hγ₁ β)
    (ae_of_all _ hf_nonneg) (hf_int.smul_measure (by simp))
  rwa [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul] at hle

end OccupancyMeasures

section AdmissibleKL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace AdmissiblePolicy

/-- An admissible policy kernel is absolutely continuous with respect to the reference
measure `μ`. -/
theorem toKernel_absolutelyContinuous {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) : pi.toKernel s ≪ μ := by
  rw [pi.toKernel_apply s]
  exact tilted_absolutelyContinuous μ _

/-- The reference measure `μ` is absolutely continuous with respect to an admissible policy
kernel. -/
theorem absolutelyContinuous_toKernel {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) : μ ≪ pi.toKernel s := by
  rw [pi.toKernel_apply s]
  exact absolutelyContinuous_tilted (integrable_exp_potential μ pi.potential s)

/-- `llr (pi.toKernel s) μ` agrees `μ`-almost everywhere with `pi.logDensity s`. -/
theorem llr_toKernel_ae {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    llr (pi.toKernel s) μ =ᵐ[μ] fun a ↦ pi.logDensity s a := by
  rw [pi.toKernel_apply s]
  have hf_int := integrable_exp_potential μ pi.potential s
  have hf_meas : AEMeasurable (fun a ↦ pi.potential (s, a)) μ :=
    (pi.potential.measurable.comp measurable_prodMk_left).aemeasurable
  filter_upwards [llr_tilted_left Measure.AbsolutelyContinuous.rfl hf_int hf_meas,
    llr_self μ] with a ha hself
  rw [ha, hself, Pi.zero_apply, add_zero, pi.logDensity_def, policyPartition_def]

/-- `llr (pi.toKernel s) μ` agrees `pi.toKernel s`-almost everywhere with `pi.logDensity s`. -/
theorem llr_toKernel_ae_toKernel {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    llr (pi.toKernel s) μ =ᵐ[pi.toKernel s] fun a ↦ pi.logDensity s a :=
  (pi.toKernel_absolutelyContinuous s).ae_le (pi.llr_toKernel_ae s)

/-- Integrability of `pi.logDensity s` with respect to any finite measure. -/
private theorem integrable_logDensity_slice {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) (ν : Measure A) [IsFiniteMeasure ν] :
    Integrable (fun a ↦ pi.logDensity s a) ν := by
  have hm : Measurable (fun a ↦ pi.logDensity s a) :=
    pi.measurable_logDensity.comp measurable_prodMk_left
  exact Integrable.of_bound hm.aestronglyMeasurable (2 * ‖pi.potential‖)
    (ae_of_all _ (pi.abs_logDensity_le s))

/-- Integrability of `pi.normalizedLogDensity s` with respect to any finite measure. -/
private theorem integrable_normalizedLogDensity_slice {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) (ν : Measure A) [IsFiniteMeasure ν] :
    Integrable (fun a ↦ pi.normalizedLogDensity s a) ν := by
  have hm : Measurable (fun a ↦ pi.normalizedLogDensity s a) :=
    pi.measurable_normalizedLogDensity.comp measurable_prodMk_left
  exact Integrable.of_bound hm.aestronglyMeasurable (2 * ‖pi.potential‖)
    (ae_of_all _ (pi.abs_normalizedLogDensity_le s))

/-- `llr (pi.toKernel s) μ` is integrable with respect to `pi.toKernel s`. -/
theorem integrable_llr_toKernel {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    Integrable (llr (pi.toKernel s) μ) (pi.toKernel s) :=
  (integrable_congr (pi.llr_toKernel_ae_toKernel s)).mpr
    (pi.integrable_logDensity_slice s (pi.toKernel s))

/-- `klDiv (pi.toKernel s) μ` is finite for every admissible policy and state. -/
theorem klDiv_toKernel_ne_top {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    klDiv (pi.toKernel s) μ ≠ ∞ :=
  klDiv_ne_top (pi.toKernel_absolutelyContinuous s) (pi.integrable_llr_toKernel s)

/-- Exact `ENNReal` expression for `klDiv (pi.toKernel s) μ`. -/
theorem klDiv_toKernel_eq {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    klDiv (pi.toKernel s) μ = ENNReal.ofReal (∫ a, pi.logDensity s a ∂(pi.toKernel s)) := by
  rw [klDiv_of_ac_of_integrable (pi.toKernel_absolutelyContinuous s)
    (pi.integrable_llr_toKernel s), integral_congr_ae (pi.llr_toKernel_ae_toKernel s),
    probReal_univ, probReal_univ, add_sub_cancel_right]

/-- Real value of `klDiv (pi.toKernel s) μ` as the integral of `pi.logDensity s`. -/
theorem toReal_klDiv_toKernel_eq {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal = ∫ a, pi.logDensity s a ∂(pi.toKernel s) := by
  rw [toReal_klDiv_of_measure_eq (pi.toKernel_absolutelyContinuous s)
      (by rw [measure_univ, measure_univ]),
    integral_congr_ae (pi.llr_toKernel_ae_toKernel s)]

/-- Uniform potential bound `(klDiv (pi.toKernel s) μ).toReal ≤ 2 * ‖pi.potential‖`. -/
theorem toReal_klDiv_toKernel_le_two_mul_norm {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal ≤ 2 * ‖pi.potential‖ := by
  rw [pi.toReal_klDiv_toKernel_eq s]
  calc ∫ a, pi.logDensity s a ∂(pi.toKernel s)
      ≤ ∫ _ : A, 2 * ‖pi.potential‖ ∂(pi.toKernel s) :=
        integral_mono (pi.integrable_logDensity_slice s (pi.toKernel s)) (integrable_const _)
          (fun a ↦ (le_abs_self _).trans (pi.abs_logDensity_le s a))
    _ = 2 * ‖pi.potential‖ := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Measurability of `s ↦ (klDiv (pi.toKernel s) μ).toReal`. -/
theorem measurable_toReal_klDiv_toKernel {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) :
    Measurable fun s ↦ (klDiv (pi.toKernel s) μ).toReal := by
  have heq : (fun s ↦ (klDiv (pi.toKernel s) μ).toReal) =
      expectedCost pi.logDensityBB pi.toKernel := by
    ext s
    rw [pi.toReal_klDiv_toKernel_eq s, expectedCost_def]
    simp only [logDensityBB_apply]
  rw [heq]
  exact measurable_expectedCost pi.logDensityBB pi.toKernel

/-- Expressing `pi.logDensity s a` via `pi.normalizedLogDensity s a` and the normalized
partition integral. -/
private theorem logDensity_eq_normalizedLogDensity_sub_log {μ : Measure A}
    [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) (a : A) :
    pi.logDensity s a = pi.normalizedLogDensity s a -
      Real.log (∫ a' : A, Real.exp (pi.normalizedLogDensity s a') ∂μ) := by
  have hpart_pos : 0 < policyPartition μ pi.potential s :=
    policyPartition_pos μ pi.potential s
  have hexp_eq : (fun a' : A ↦ Real.exp (pi.normalizedLogDensity s a')) =
      fun a' : A ↦
        Real.exp (pi.potential (s, a')) * Real.exp (-∫ z : A, pi.potential (s, z) ∂μ) := by
    ext a'; rw [pi.normalizedLogDensity_eq_potential_sub_mean s a', sub_eq_add_neg, Real.exp_add]
  have hint_norm_eq :
      ∫ a' : A, Real.exp (pi.normalizedLogDensity s a') ∂μ =
        policyPartition μ pi.potential s * Real.exp (-∫ z : A, pi.potential (s, z) ∂μ) := by
    rw [hexp_eq, integral_mul_const, policyPartition_def]
  rw [hint_norm_eq, Real.log_mul hpart_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
    pi.normalizedLogDensity_eq_potential_sub_mean s a, pi.logDensity_def s a]
  ring

/-- `1 ≤ ∫ a, exp (pi.normalizedLogDensity s a) ∂μ` via `x + 1 ≤ exp x`. -/
private theorem one_le_integral_exp_normalizedLogDensity {μ : Measure A}
    [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) :
    1 ≤ ∫ a : A, Real.exp (pi.normalizedLogDensity s a) ∂μ := by
  have hint_pot : Integrable (fun a' : A ↦ pi.potential (s, a')) μ :=
    ((pi.potential.compL (fun a' ↦ (s, a')) measurable_prodMk_left).integrable μ).congr
      (ae_of_all _ fun a' ↦ BoundedBorelMap.compL_apply _ _ _ a')
  have hzero : ∫ a : A, pi.normalizedLogDensity s a ∂μ = 0 := by
    simp_rw [pi.normalizedLogDensity_eq_potential_sub_mean s]
    rw [integral_sub hint_pot (integrable_const _)]; simp
  have hint_l : Integrable (fun a : A ↦ pi.normalizedLogDensity s a) μ :=
    pi.integrable_normalizedLogDensity_slice s μ
  have hint_exp : Integrable (fun a : A ↦ Real.exp (pi.normalizedLogDensity s a)) μ := by
    have hm : Measurable (fun a : A ↦ Real.exp (pi.normalizedLogDensity s a)) :=
      Real.continuous_exp.measurable.comp
        (pi.measurable_normalizedLogDensity.comp measurable_prodMk_left)
    refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp (2 * ‖pi.potential‖))
      (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (pi.abs_normalizedLogDensity_le s a))
  calc 1 = (∫ a : A, pi.normalizedLogDensity s a ∂μ) + ∫ _ : A, (1 : ℝ) ∂μ := by
          simp [hzero]
    _ = ∫ a : A, (pi.normalizedLogDensity s a + 1) ∂μ :=
        (integral_add hint_l (integrable_const 1)).symm
    _ ≤ ∫ a : A, Real.exp (pi.normalizedLogDensity s a) ∂μ :=
        integral_mono (hint_l.add (integrable_const 1)) hint_exp
          (fun a ↦ Real.add_one_le_exp (pi.normalizedLogDensity s a))

/-- KL divergence bounded above by the integral of `pi.normalizedLogDensity s` against
`pi.toKernel s`. -/
theorem toReal_klDiv_toKernel_le_integral_normalizedLogDensity {μ : Measure A}
    [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal ≤
      ∫ a : A, pi.normalizedLogDensity s a ∂(pi.toKernel s) := by
  rw [pi.toReal_klDiv_toKernel_eq s]
  have hlog : 0 ≤ Real.log (∫ a' : A, Real.exp (pi.normalizedLogDensity s a') ∂μ) :=
    Real.log_nonneg (pi.one_le_integral_exp_normalizedLogDensity s)
  have hsub : ∫ a, pi.logDensity s a ∂(pi.toKernel s) =
      (∫ a, pi.normalizedLogDensity s a ∂(pi.toKernel s)) -
        Real.log (∫ a' : A, Real.exp (pi.normalizedLogDensity s a') ∂μ) := by
    simp_rw [pi.logDensity_eq_normalizedLogDensity_sub_log s]
    rw [integral_sub (pi.integrable_normalizedLogDensity_slice s (pi.toKernel s))
      (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- Slice-wise bound on `klDiv (pi.toKernel s) μ` from any pointwise bound on
`pi.normalizedLogDensity s`. -/
theorem toReal_klDiv_toKernel_le_of_abs_le {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) {B : ℝ}
    (hB : ∀ a : A, |pi.normalizedLogDensity s a| ≤ B) :
    (klDiv (pi.toKernel s) μ).toReal ≤ B := by
  calc (klDiv (pi.toKernel s) μ).toReal
      ≤ ∫ a : A, pi.normalizedLogDensity s a ∂(pi.toKernel s) :=
        pi.toReal_klDiv_toKernel_le_integral_normalizedLogDensity s
    _ ≤ ∫ _ : A, B ∂(pi.toKernel s) :=
        integral_mono (pi.integrable_normalizedLogDensity_slice s (pi.toKernel s))
          (integrable_const B) (fun a ↦ (le_abs_self _).trans (hB a))
    _ = B := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Tight bound `(klDiv (pi.toKernel s) μ).toReal ≤ ⨆ a, |pi.normalizedLogDensity s a|`. -/
theorem toReal_klDiv_toKernel_le_sup_normalizedLogDensity {μ : Measure A}
    [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal ≤ ⨆ a : A, |pi.normalizedLogDensity s a| := by
  refine pi.toReal_klDiv_toKernel_le_of_abs_le s fun a ↦
    le_ciSup (f := fun a' : A ↦ |pi.normalizedLogDensity s a'|) ?_ a
  exact ⟨2 * ‖pi.potential‖, fun _ ⟨a', ha'⟩ ↦ ha' ▸ pi.abs_normalizedLogDensity_le s a'⟩

/-- Tight global bound `(klDiv (pi.toKernel s) μ).toReal ≤ ‖pi.normalizedLogDensityBB‖`. -/
theorem toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB {μ : Measure A}
    [IsProbabilityMeasure μ] (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal ≤ ‖pi.normalizedLogDensityBB‖ :=
  pi.toReal_klDiv_toKernel_le_of_abs_le s fun a ↦ by
    simpa [AdmissiblePolicy.normalizedLogDensityBB_apply] using
      pi.normalizedLogDensityBB.norm_coe_le_norm (s, a)

end AdmissiblePolicy

/-- Exact statement of `lemma:technical_KL_ln`:
`(klDiv (pi.toKernel s) μ).toReal ≤ 2 * ‖pi.normalizedLogDensityBB‖`. -/
theorem technical_KL_ln {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal ≤ 2 * ‖pi.normalizedLogDensityBB‖ := by
  linarith [pi.toReal_klDiv_toKernel_le_norm_normalizedLogDensityBB s,
    norm_nonneg pi.normalizedLogDensityBB]

/-- Slice-wise statement of `lemma:technical_KL_ln`:
`(klDiv (pi.toKernel s) μ).toReal ≤ 2 * ⨆ a, |pi.normalizedLogDensity s a|`. -/
theorem technical_KL_ln_slice {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi.toKernel s) μ).toReal ≤ 2 * ⨆ a : A, |pi.normalizedLogDensity s a| := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hbdd : BddAbove (Set.range fun a : A ↦ |pi.normalizedLogDensity s a|) :=
    ⟨2 * ‖pi.potential‖, fun _ ⟨a', ha'⟩ ↦ ha' ▸ pi.abs_normalizedLogDensity_le s a'⟩
  have hnonneg : 0 ≤ ⨆ a : A, |pi.normalizedLogDensity s a| :=
    (abs_nonneg _).trans (le_ciSup hbdd a₀)
  linarith [pi.toReal_klDiv_toKernel_le_sup_normalizedLogDensity s]

/-- Any pointwise bound on `pi.normalizedLogDensity s` yields `klDiv ≤ 2 * B`. -/
theorem technical_KL_ln_of_bound {μ : Measure A} [IsProbabilityMeasure μ]
    (pi : AdmissiblePolicy S A μ) (s : S) {B : ℝ}
    (hB : ∀ a : A, |pi.normalizedLogDensity s a| ≤ B) :
    (klDiv (pi.toKernel s) μ).toReal ≤ 2 * B := by
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB a₀)
  linarith [pi.toReal_klDiv_toKernel_le_of_abs_le s hB]

end AdmissibleKL

section FiniteActionAndPinsker

variable {A : Type*} [MeasurableSpace A]

/-- On a measurable space where every singleton has positive `μ`-mass, every measure is
absolutely continuous with respect to `μ`. -/
theorem absolutelyContinuous_of_pos_singleton (μ : Measure A) (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (nu : Measure A) :
    nu ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun E _ hE ↦ ?_
  have hEmpty : E = ∅ := by
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    have hzero : μ {a} = 0 :=
      le_antisymm ((measure_mono (Set.singleton_subset_iff.mpr ha)).trans hE.le) bot_le
    linarith [hμ_pos a, show μ.real {a} = 0 by simp [Measure.real, hzero]]
  simp [hEmpty]

/-- Finiteness of `klDiv nu μ` on a finite space with full-support reference `μ`. -/
theorem klDiv_ne_top_of_finite [Finite A] [MeasurableSingletonClass A]
    (μ : Measure A) (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (nu : Measure A) [IsFiniteMeasure nu] :
    klDiv nu μ ≠ ∞ :=
  klDiv_ne_top (absolutelyContinuous_of_pos_singleton μ hμ_pos nu) Integrable.of_finite

/-- Finite action-space KL bound (`cor:finite_action_space` ingredient):
`(klDiv nu μ).toReal ≤ -Real.log (min_{a} μ.real {a})`. -/
theorem toReal_klDiv_le_neg_log_inf_singleton [Fintype A] [MeasurableSingletonClass A]
    {μ : Measure A} [IsProbabilityMeasure μ] (hμ_pos : ∀ a : A, 0 < μ.real {a})
    (nu : Measure A) [IsProbabilityMeasure nu] :
    (klDiv nu μ).toReal ≤
      -Real.log (Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (nonempty_of_isProbabilityMeasure μ))
        fun a ↦ μ.real {a}) := by
  have : Nonempty A := nonempty_of_isProbabilityMeasure μ
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a ↦ μ.real {a}
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hμ_pos a
  have hnuμ : nu ≪ μ := absolutelyContinuous_of_pos_singleton μ hμ_pos nu
  rw [toReal_klDiv_of_measure_eq hnuμ (by simp),
    integral_fintype (Integrable.of_finite (μ := nu))]
  have hterm : ∀ a : A, nu.real {a} * llr nu μ a ≤ nu.real {a} * (-Real.log m) := by
    intro a
    by_cases hna : nu.real {a} = 0
    · simp [hna]
    · have hna_pos : 0 < nu.real {a} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hna)
      have hsing : nu {a} = nu.rnDeriv μ a * μ {a} := by
        calc nu {a} = (μ.withDensity (nu.rnDeriv μ)) {a} := by
              rw [Measure.withDensity_rnDeriv_eq nu μ hnuμ]
          _ = ∫⁻ x in {a}, nu.rnDeriv μ x ∂μ := withDensity_apply' _ _
          _ = nu.rnDeriv μ a * μ {a} := by
              rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
                smul_eq_mul, mul_comm]
      have hrn_real : nu.real {a} = (nu.rnDeriv μ a).toReal * μ.real {a} := by
        simp only [Measure.real]; rw [hsing, ENNReal.toReal_mul]
      have hμa_pos : 0 < μ.real {a} := hμ_pos a
      have hrn_pos : 0 < (nu.rnDeriv μ a).toReal := by
        by_contra hle; push Not at hle
        have hle0 : (nu.rnDeriv μ a).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
        rw [hle0, zero_mul] at hrn_real; linarith
      have hm_le : m ≤ μ.real {a} := Finset.inf'_le _ (Finset.mem_univ a)
      have hrn_le : (nu.rnDeriv μ a).toReal ≤ 1 / m := by
        rw [le_div_iff₀ hm_pos]
        calc (nu.rnDeriv μ a).toReal * m
            ≤ (nu.rnDeriv μ a).toReal * μ.real {a} :=
              mul_le_mul_of_nonneg_left hm_le ENNReal.toReal_nonneg
          _ = nu.real {a} := hrn_real.symm
          _ ≤ 1 := measureReal_le_one
      have hllr_le : llr nu μ a ≤ -Real.log m := by
        rw [llr_def]; rw [one_div] at hrn_le
        exact (Real.log_le_log hrn_pos hrn_le).trans (by rw [Real.log_inv])
      exact mul_le_mul_of_nonneg_left hllr_le hna_pos.le
  have hsum_nu : ∑ a : A, nu.real {a} = 1 :=
    (sum_measureReal_singleton (μ := nu) (s := Finset.univ)).trans (by simp)
  calc ∑ a : A, nu.real {a} • llr nu μ a
      = ∑ a : A, nu.real {a} * llr nu μ a := by simp [smul_eq_mul]
    _ ≤ ∑ a : A, nu.real {a} * (-Real.log m) := Finset.sum_le_sum fun a _ ↦ hterm a
    _ = (∑ a : A, nu.real {a}) * (-Real.log m) := (Finset.sum_mul _ _ _).symm
    _ = -Real.log m := by rw [hsum_nu, one_mul]

/-- Uniform finite action-space KL bound: `(klDiv nu μ).toReal ≤ Real.log (Fintype.card A)`. -/
theorem toReal_klDiv_le_log_card_of_uniform [Fintype A] [MeasurableSingletonClass A]
    {μ : Measure A} [IsProbabilityMeasure μ]
    (hμ_unif : ∀ a : A, μ.real {a} = (Fintype.card A : ℝ)⁻¹)
    (nu : Measure A) [IsProbabilityMeasure nu] :
    (klDiv nu μ).toReal ≤ Real.log (Fintype.card A) := by
  have : Nonempty A := nonempty_of_isProbabilityMeasure μ
  have hcard : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hμ_pos : ∀ a : A, 0 < μ.real {a} := fun a ↦ (hμ_unif a) ▸ inv_pos.mpr hcard
  have hle := toReal_klDiv_le_neg_log_inf_singleton hμ_pos nu
  have hinf : Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (nonempty_of_isProbabilityMeasure μ))
      (fun a ↦ μ.real {a}) = (Fintype.card A : ℝ)⁻¹ := by
    apply le_antisymm
    · obtain ⟨a₀⟩ := ‹Nonempty A›
      exact (Finset.inf'_le _ (Finset.mem_univ a₀)).trans_eq (hμ_unif a₀)
    · exact Finset.le_inf' _ _ fun a _ ↦ (hμ_unif a).ge
  rwa [hinf, Real.log_inv, neg_neg] at hle

/-- Integral difference bounded by `tvDist` for integrable bounded functions. -/
theorem abs_integral_sub_integral_le_tvDist_of_integrable {α : Type*} [MeasurableSpace α]
    {nu mu : Measure α} [IsFiniteMeasure nu] [IsFiniteMeasure mu]
    {f : α → ℝ} (hnu : Integrable f nu) (hmu : Integrable f mu)
    {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂nu - ∫ x, f x ∂mu| ≤ M * tvDist nu mu := by
  set σ : SignedMeasure α := nu.toSignedMeasure - mu.toSignedMeasure
  have hjord : σ.toJordanDecomposition =
      Measure.jordanDecompositionOfToSignedMeasureSub nu mu :=
    Measure.toJordanDecomposition_toSignedMeasure_sub
  have h_int_pos : Integrable f (nu - mu) := hnu.mono_measure Measure.sub_le
  have h_int_neg : Integrable f (mu - nu) := hmu.mono_measure Measure.sub_le
  have h_int_var : σ.Integrable f := by
    change Integrable f σ.variation
    rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation, hjord]
    exact h_int_pos.add_measure h_int_neg
  have hsplit : ∫ x, f x ∂nu - ∫ x, f x ∂mu =
      ∫ x, f x ∂(nu - mu) - ∫ x, f x ∂(mu - nu) := by
    rw [← VectorMeasure.integral_mul_toSignedMeasure_sub hnu hmu,
      VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart σ h_int_var, hjord]
    rfl
  have htv : tvDist nu mu = (nu - mu).real Set.univ + (mu - nu).real Set.univ := by
    rw [tvDist, etvDist_eq_posPart_univ_add_negPart_univ,
      Measure.toJordanDecomposition_toSignedMeasure_sub,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have h1 : |∫ x, f x ∂(nu - mu)| ≤ M * (nu - mu).real Set.univ := by
    calc |∫ x, f x ∂(nu - mu)|
        ≤ ∫ x, |f x| ∂(nu - mu) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : α, M ∂(nu - mu) := integral_mono h_int_pos.abs (integrable_const M) hM
      _ = M * (nu - mu).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have h2 : |∫ x, f x ∂(mu - nu)| ≤ M * (mu - nu).real Set.univ := by
    calc |∫ x, f x ∂(mu - nu)|
        ≤ ∫ x, |f x| ∂(mu - nu) := abs_integral_le_integral_abs
      _ ≤ ∫ _ : α, M ∂(mu - nu) := integral_mono h_int_neg.abs (integrable_const M) hM
      _ = M * (mu - nu).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc |∫ x, f x ∂nu - ∫ x, f x ∂mu|
      = |∫ x, f x ∂(nu - mu) - ∫ x, f x ∂(mu - nu)| := by rw [hsplit]
    _ ≤ |∫ x, f x ∂(nu - mu)| + |∫ x, f x ∂(mu - nu)| := abs_sub _ _
    _ ≤ M * (nu - mu).real Set.univ + M * (mu - nu).real Set.univ := add_le_add h1 h2
    _ = M * tvDist nu mu := by rw [htv]; ring

/-- Integral difference bounded by `tvDist` for bounded measurable functions. -/
theorem abs_integral_sub_integral_le_tvDist {α : Type*} [MeasurableSpace α]
    {nu mu : Measure α} [IsFiniteMeasure nu] [IsFiniteMeasure mu]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂nu - ∫ x, f x ∂mu| ≤ M * tvDist nu mu :=
  abs_integral_sub_integral_le_tvDist_of_integrable
    (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM))
    (Integrable.of_bound hf.aestronglyMeasurable M (ae_of_all _ hM)) hM

/-- Unconditional `2 * M` bound on the difference of integrals between probability measures. -/
theorem abs_integral_sub_integral_le_two_mul {α : Type*} [MeasurableSpace α]
    {nu mu : Measure α} [IsProbabilityMeasure nu] [IsProbabilityMeasure mu]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂nu - ∫ x, f x ∂mu| ≤ 2 * M := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure nu
  have hM0 : 0 ≤ M := (abs_nonneg (f x₀)).trans (hM x₀)
  have htv2 : tvDist nu mu ≤ 2 :=
    tvDist_le_add.trans_eq (by rw [probReal_univ, probReal_univ]; norm_num)
  calc |∫ x, f x ∂nu - ∫ x, f x ∂mu|
      ≤ M * tvDist nu mu := abs_integral_sub_integral_le_tvDist hf hM
    _ ≤ M * 2 := mul_le_mul_of_nonneg_left htv2 hM0
    _ = 2 * M := mul_comm M 2

/-- Pinsker's inequality in terms of real `tvDist` for probability measures with finite KL. -/
theorem tvDist_le_sqrt_two_mul_klDiv {α : Type*} [MeasurableSpace α]
    {nu mu : Measure α} [IsProbabilityMeasure nu] [IsProbabilityMeasure mu]
    (hkl : klDiv nu mu ≠ ∞) :
    tvDist nu mu ≤ Real.sqrt (2 * (klDiv nu mu).toReal) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hsq : ENNReal.ofReal (tvDist nu mu ^ 2) ≤ ENNReal.ofReal (2 * (klDiv nu mu).toReal) := by
    rw [ENNReal.ofReal_pow tvDist_nonneg, ofReal_tvDist,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hkl]
    exact TauCeti.etvDist_sq_le_two_mul_klDiv
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)).mp hsq

/-- Pinsker integral bound: `|∫ f dnu - ∫ f dmu| ≤ M * √(2 * (klDiv nu mu).toReal)` when
`klDiv nu mu ≠ ∞`. -/
theorem abs_integral_sub_integral_le_sqrt_two_mul_klDiv {α : Type*} [MeasurableSpace α]
    {nu mu : Measure α} [IsProbabilityMeasure nu] [IsProbabilityMeasure mu]
    {f : α → ℝ} (hf : Measurable f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (hkl : klDiv nu mu ≠ ∞) :
    |∫ x, f x ∂nu - ∫ x, f x ∂mu| ≤ M * Real.sqrt (2 * (klDiv nu mu).toReal) := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure nu
  have hM0 : 0 ≤ M := (abs_nonneg (f x₀)).trans (hM x₀)
  exact (abs_integral_sub_integral_le_tvDist hf hM).trans
    (mul_le_mul_of_nonneg_left (tvDist_le_sqrt_two_mul_klDiv hkl) hM0)

end FiniteActionAndPinsker

section TwoPolicyKL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

namespace AdmissiblePolicy

/-- Mutual absolute continuity between two admissible policies at state `s`. -/
theorem toKernel_absolutelyContinuous_toKernel {μ : Measure A} [IsProbabilityMeasure μ]
    (pi' pi : AdmissiblePolicy S A μ) (s : S) :
    pi'.toKernel s ≪ pi.toKernel s :=
  (pi'.toKernel_absolutelyContinuous s).trans (pi.absolutelyContinuous_toKernel s)

/-- Log-likelihood ratio between two admissible policies at state `s` agrees
`pi'.toKernel s`-a.e. with `pi'.logDensity s - pi.logDensity s`. -/
theorem llr_toKernel_toKernel_ae {μ : Measure A} [IsProbabilityMeasure μ]
    (pi' pi : AdmissiblePolicy S A μ) (s : S) :
    llr (pi'.toKernel s) (pi.toKernel s) =ᵐ[pi'.toKernel s]
      fun a ↦ pi'.logDensity s a - pi.logDensity s a := by
  have h1 : llr (pi'.toKernel s) μ =ᵐ[pi'.toKernel s] fun a ↦ pi'.logDensity s a :=
    pi'.llr_toKernel_ae_toKernel s
  have h2 : llr μ (pi.toKernel s) =ᵐ[pi'.toKernel s] fun a ↦ -pi.logDensity s a := by
    have hneg := neg_llr (pi.toKernel_absolutelyContinuous s)
    have hae : llr μ (pi.toKernel s) =ᵐ[pi.toKernel s] fun a ↦ -pi.logDensity s a := by
      filter_upwards [hneg, pi.llr_toKernel_ae_toKernel s] with a hna ha
      rw [← hna, Pi.neg_apply, ha]
    have hae_μ : llr μ (pi.toKernel s) =ᵐ[μ] fun a ↦ -pi.logDensity s a :=
      (pi.absolutelyContinuous_toKernel s).ae_le hae
    exact (pi'.toKernel_absolutelyContinuous s).ae_le hae_μ
  have hchain2 := TauCeti.llr_add_llr (pi'.toKernel_absolutelyContinuous s)
    (pi'.toKernel_absolutelyContinuous_toKernel pi s)
  filter_upwards [hchain2, h1, h2] with a hc h1a h2a
  rw [← hc, Pi.add_apply, h1a, h2a, sub_eq_add_neg]

/-- Integrability of `llr (pi'.toKernel s) (pi.toKernel s)` wrt `pi'.toKernel s`. -/
theorem integrable_llr_toKernel_toKernel {μ : Measure A} [IsProbabilityMeasure μ]
    (pi' pi : AdmissiblePolicy S A μ) (s : S) :
    Integrable (llr (pi'.toKernel s) (pi.toKernel s)) (pi'.toKernel s) := by
  refine (integrable_congr (pi'.llr_toKernel_toKernel_ae pi s)).mpr ?_
  exact (pi'.integrable_logDensity_slice s (pi'.toKernel s)).sub
    (pi.integrable_logDensity_slice s (pi'.toKernel s))

/-- `klDiv (pi'.toKernel s) (pi.toKernel s)` is finite for any two admissible policies. -/
theorem klDiv_toKernel_toKernel_ne_top {μ : Measure A} [IsProbabilityMeasure μ]
    (pi' pi : AdmissiblePolicy S A μ) (s : S) :
    klDiv (pi'.toKernel s) (pi.toKernel s) ≠ ∞ :=
  klDiv_ne_top (pi'.toKernel_absolutelyContinuous_toKernel pi s)
    (pi'.integrable_llr_toKernel_toKernel pi s)

/-- Real value of `klDiv (pi'.toKernel s) (pi.toKernel s)` as the integral of the log-density
difference. -/
theorem toReal_klDiv_toKernel_toKernel_eq {μ : Measure A} [IsProbabilityMeasure μ]
    (pi' pi : AdmissiblePolicy S A μ) (s : S) :
    (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal =
      ∫ a, (pi'.logDensity s a - pi.logDensity s a) ∂(pi'.toKernel s) := by
  rw [toReal_klDiv_of_measure_eq (pi'.toKernel_absolutelyContinuous_toKernel pi s)
      (by rw [measure_univ, measure_univ]),
    integral_congr_ae (pi'.llr_toKernel_toKernel_ae pi s)]

/-- KL difference bound from lines 976-985 of the paper:
`|KL(pi'(·|s)|μ) - KL(pi(·|s)|μ)| ≤ KL(pi'(·|s)|pi(·|s)) + ‖l_pi‖ * √(2 * KL(pi'(·|s)|pi(·|s)))`.
-/
theorem toReal_klDiv_toKernel_sub_toReal_klDiv_toKernel_le {μ : Measure A}
    [IsProbabilityMeasure μ] (pi' pi : AdmissiblePolicy S A μ) (s : S) :
    |(klDiv (pi'.toKernel s) μ).toReal - (klDiv (pi.toKernel s) μ).toReal| ≤
      (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal +
        ‖pi.normalizedLogDensityBB‖ *
          Real.sqrt (2 * (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal) := by
  have hdiff1 : (klDiv (pi'.toKernel s) μ).toReal - (klDiv (pi.toKernel s) μ).toReal =
      (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal +
        (∫ a, pi.logDensity s a ∂(pi'.toKernel s) -
          ∫ a, pi.logDensity s a ∂(pi.toKernel s)) := by
    rw [pi'.toReal_klDiv_toKernel_eq s, pi.toReal_klDiv_toKernel_eq s,
      pi'.toReal_klDiv_toKernel_toKernel_eq pi s,
      integral_sub (pi'.integrable_logDensity_slice s (pi'.toKernel s))
        (pi.integrable_logDensity_slice s (pi'.toKernel s))]
    ring
  set C : ℝ := ∫ a' : A, pi.logDensity s a' ∂μ
  have hshift : ∀ (ν : Measure A) [IsProbabilityMeasure ν],
      ∫ a, pi.normalizedLogDensity s a ∂ν = (∫ a, pi.logDensity s a ∂ν) - C := by
    intro ν _
    simp_rw [pi.normalizedLogDensity_def]
    rw [integral_sub (pi.integrable_logDensity_slice s ν) (integrable_const C),
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hdiff2 :
      ∫ a, pi.logDensity s a ∂(pi'.toKernel s) - ∫ a, pi.logDensity s a ∂(pi.toKernel s) =
        ∫ a, pi.normalizedLogDensity s a ∂(pi'.toKernel s) -
          ∫ a, pi.normalizedLogDensity s a ∂(pi.toKernel s) := by
    rw [hshift (pi'.toKernel s), hshift (pi.toKernel s)]
    ring
  have hpinsker :
      |∫ a, pi.normalizedLogDensity s a ∂(pi'.toKernel s) -
        ∫ a, pi.normalizedLogDensity s a ∂(pi.toKernel s)| ≤
        ‖pi.normalizedLogDensityBB‖ *
          Real.sqrt (2 * (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal) := by
    refine abs_integral_sub_integral_le_sqrt_two_mul_klDiv
      (pi.measurable_normalizedLogDensity.comp measurable_prodMk_left) (fun a ↦ ?_)
      (pi'.klDiv_toKernel_toKernel_ne_top pi s)
    simpa [AdmissiblePolicy.normalizedLogDensityBB_apply] using
      pi.normalizedLogDensityBB.norm_coe_le_norm (s, a)
  calc |(klDiv (pi'.toKernel s) μ).toReal - (klDiv (pi.toKernel s) μ).toReal|
      = |(klDiv (pi'.toKernel s) (pi.toKernel s)).toReal +
          (∫ a, pi.normalizedLogDensity s a ∂(pi'.toKernel s) -
            ∫ a, pi.normalizedLogDensity s a ∂(pi.toKernel s))| := by
        rw [hdiff1, hdiff2]
    _ ≤ |(klDiv (pi'.toKernel s) (pi.toKernel s)).toReal| +
          |∫ a, pi.normalizedLogDensity s a ∂(pi'.toKernel s) -
            ∫ a, pi.normalizedLogDensity s a ∂(pi.toKernel s)| := abs_add_le _ _
    _ = (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal +
          |∫ a, pi.normalizedLogDensity s a ∂(pi'.toKernel s) -
            ∫ a, pi.normalizedLogDensity s a ∂(pi.toKernel s)| := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal +
          ‖pi.normalizedLogDensityBB‖ *
            Real.sqrt (2 * (klDiv (pi'.toKernel s) (pi.toKernel s)).toReal) :=
        add_le_add_right hpinsker _

end AdmissiblePolicy

end TwoPolicyKL

attribute [nolint defsWithUnderscore] prefixSup

end Papers.arxiv_2602_10838
