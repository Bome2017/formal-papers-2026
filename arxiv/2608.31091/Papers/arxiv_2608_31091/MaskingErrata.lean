module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_31091.MaskingUpperBound

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi

/-!
# Theorem 3 Non-Vacuity Witness and Masking / Section 4.2 Source Discrepancies

Provides the intended-domain non-vacuity witness `exists_masking_upper_bound_witness` for
Theorem 3 using the self-consistent Bernoulli masking process (`c = 1`), the exact expected
denominator identity `section42_expected_denominator_eq`, and explicit Lean counterexamples to the
unprojected pre-release estimator in Appendix B.3 and Eq. (12) in Section 4.2.

## Main declarations

* `Papers.arxiv_2608_31091.unprojected_masking_pre_release_counterexample`: refutation showing
  the unprojected linear combination in Appendix B.3 leaves $\Delta_2$.
* `Papers.arxiv_2608_31091.section42_expected_denominator_eq`: exact identity for the expected
  masking denominator.
* `Papers.arxiv_2608_31091.exists_masking_upper_bound_witness`: concrete non-vacuity witness
  for Theorem 3 (`c = 1`) via the self-consistent masking process.
* `Papers.arxiv_2608_31091.section42_eq12_counterexample`: refutation of Eq. (12) in Section 4.2.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Section 3.2 (lines 244–251), Section 4.2 (lines 306–310, Eq. (12)), and
  Appendix B.3 (lines 467–470).

## Formalization Notes

* Appendix B.3 (lines 467–470) constructs $\hat{P}_t^{(\mathrm{pre})}$ as an unprojected linear
  combination of previous estimates and samples $S_t \sim \hat{P}_t^{(\mathrm{pre})}$. Without
  simplex projection, $\hat{P}_1^{(\mathrm{pre})}$ can leave $\Delta_k$ (witnessed in
  `unprojected_masking_pre_release_counterexample` with coordinate $0$ equal to $-3/7$ and
  $-7/13$).
* Section 4.2 Eq. (12) (lines 306–310) states
  $E[n_0 + \sum_{i=1}^t n_i \alpha_i^2(1 - B_{i-1}) + n_i \alpha_i B_{i-1}] =
  \sum_{i=0}^t n_i \alpha_i^2 + \sum_{i=1}^t n_i \alpha_i \sigma_i^2$.
  The exact identity (`section42_expected_denominator_eq`) has $n_0$ at $i = 0$ and summands
  $n_i \alpha_i^2 + n_i \alpha_i(1 - \alpha_i) b_{i-1}$; refuted at $t = 1$ in
  `section42_eq12_counterexample` ($21/8 \neq 323/120$).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Non-vacuity witness and compiled-source discrepancy counterexamples -/

section WitnessAndErrata

/-- Counterexample showing an unprojected two-stage inverse-variance linear combination of the
stage-0 empirical distribution and the stage-1 intermediate estimate leaves $\Delta_2$ even when
$B_0 = \mathrm{false}$: for $k = 2$, $n_0 = 1$, $n_1 = 10$, $\alpha_1 = 1/2$, $X_0 = (0)$, and
$X_1 = (1, \dots, 1)$, both the unsharpened weights $(1, 5/2)$ and the sharpened variance-factor
weights $(1, 10/3)$ produce negative coordinate $0$ ($-3/7$ and $-7/13$, respectively). -/
theorem unprojected_masking_pre_release_counterexample :
    let α₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let X₀ : Fin 1 → Fin 2 := fun _ ↦ 0
    let X₁ : Fin 10 → Fin 2 := fun _ ↦ 1
    let p₀ : Simplex 2 := empiricalDist (by norm_num : 0 < 1) X₀
    let p₁Int : Fin 2 → ℝ := intermediateEst (by norm_num : 0 < 10) α₁ p₀ X₁
    let w₁ : ℝ := 1 / (1 + (10 : ℝ) * (α₁ : ℝ) ^ 2)
    let est₁ : Fin 2 → ℝ := fun x ↦ w₁ * p₀.1 x + (1 - w₁) * p₁Int x
    let w₂ : ℝ := 1 / (1 + (10 : ℝ) * (α₁ : ℝ) ^ 2 / (1 - (1 - (α₁ : ℝ)) ^ 2))
    let est₂ : Fin 2 → ℝ := fun x ↦ w₂ * p₀.1 x + (1 - w₂) * p₁Int x
    est₁ 0 = -3 / 7 ∧ est₁ 0 < 0 ∧ ¬ IsProbDist est₁ ∧
      est₂ 0 = -7 / 13 ∧ est₂ 0 < 0 ∧ ¬ IsProbDist est₂ := by
  intro α₁ X₀ X₁ p₀ p₁Int w₁ est₁ w₂ est₂
  have hp₀0 : p₀.1 0 = 1 := by simp [p₀, empiricalDist_apply, X₀]
  have hpemp10 : (empiricalDist (by norm_num : 0 < 10) X₁).1 0 = 0 := by
    simp [empiricalDist_apply, X₁]
  have hp₁Int0 : p₁Int 0 = -1 := by
    dsimp [p₁Int]; rw [intermediateEst_apply, hpemp10, hp₀0]; norm_num [α₁]
  have hest₁0 : est₁ 0 = -3 / 7 := by dsimp [est₁, w₁]; rw [hp₀0, hp₁Int0]; norm_num [α₁]
  have hest₂0 : est₂ 0 = -7 / 13 := by dsimp [est₂, w₂]; rw [hp₀0, hp₁Int0]; norm_num [α₁]
  refine ⟨hest₁0, by linarith, fun h ↦ ?_, hest₂0, by linarith, fun h ↦ ?_⟩
  · linarith [h.nonneg 0]
  · linarith [h.nonneg 0]

/-- Exact expected masking denominator identity:
$\mathbb{E}[n_0 + \sum_{i=1}^t (n_i\alpha_i^2(1 - B_{i-1}) + n_i\alpha_i B_{i-1})] =
n_0 + \sum_{i=1}^t (n_i\alpha_i^2 + n_i\alpha_i(1 - \alpha_i)\mathbb{P}(B_{i-1} = 1))$. -/
theorem section42_expected_denominator_eq (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (μB : Measure (ℕ → Bool)) [IsProbabilityMeasure μB] (t : ℕ) :
    ∫ b, maskingDenom n α b t ∂μB =
      (n 0 : ℝ) + ∑ i ∈ Finset.Icc 1 t,
        ((n i : ℝ) * (α i : ℝ) ^ 2 +
          (n i : ℝ) * (α i : ℝ) * (1 - (α i : ℝ)) * μB.real {b | b (i - 1) = true}) := by
  have hpt : ∀ b : ℕ → Bool, maskingDenom n α b t = (n 0 : ℝ) + ∑ i ∈ Finset.Icc 1 t,
      ((n i : ℝ) * (α i : ℝ) ^ 2 +
        (n i : ℝ) * (α i : ℝ) * (1 - (α i : ℝ)) * (if b (i - 1) then 1 else 0)) := fun b ↦ by
    rw [maskingDenom_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases b (i - 1) <;> simp; ring
  simp_rw [hpt]
  have hbit : ∀ i : ℕ, MeasurableSet {b : ℕ → Bool | b (i - 1) = true} := fun i ↦ by
    change MeasurableSet ((fun b : ℕ → Bool ↦ b (i - 1)) ⁻¹' {true})
    exact (measurable_pi_apply (i - 1)) (measurableSet_singleton true)
  have hind : ∀ i : ℕ, (fun b : ℕ → Bool ↦ if b (i - 1) then (1 : ℝ) else 0) =
      {b : ℕ → Bool | b (i - 1) = true}.indicator 1 := fun i ↦ by
    ext b; by_cases hbi : b (i - 1) = true <;> simp [hbi]
  have hi : ∀ i : ℕ, Integrable (fun b : ℕ → Bool ↦ if b (i - 1) then (1 : ℝ) else 0) μB :=
    fun i ↦ by rw [hind i]; exact (integrable_const 1).indicator (hbit i)
  have hint_term : ∀ i : ℕ, Integrable (fun b : ℕ → Bool ↦
      (n i : ℝ) * (α i : ℝ) ^ 2 +
        (n i : ℝ) * (α i : ℝ) * (1 - (α i : ℝ)) * (if b (i - 1) then (1 : ℝ) else 0)) μB :=
    fun i ↦ (integrable_const _).add ((hi i).const_mul _)
  rw [integral_add (integrable_const _)
      (integrable_finsetSum (Finset.Icc 1 t) fun i _ ↦ hint_term i),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_finsetSum (Finset.Icc 1 t) fun i _ ↦ hint_term i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_add (integrable_const _) ((hi i).const_mul _), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, hind i, integral_indicator_one (hbit i)]

private lemma one_sub_one_div_nat_nonneg'' (k : ℕ) : 0 ≤ 1 - 1 / (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · exact sub_nonneg.mpr
      (div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hk) (by positivity))

private lemma one_sub_one_div_nat_le_one'' (k : ℕ) : 1 - 1 / (k : ℝ) ≤ 1 := by
  linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) k)]

private noncomputable def sigmaSqPrefix (k : ℕ) (n : ℕ → ℕ) (α : ℕ → unitInterval) (i : ℕ)
    (pFin : (j : Finset.range i) → unitInterval) : ℝ :=
  ∫ bFin : (j : Finset.range i) → Bool,
    (1 - 1 / (k : ℝ)) / ((n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 i,
      if hr : r - 1 ∈ Finset.range i then
        ((n r : ℝ) * (α r : ℝ) ^ 2 * (if bFin ⟨r - 1, hr⟩ then 0 else 1) +
          (n r : ℝ) * (α r : ℝ) * (if bFin ⟨r - 1, hr⟩ then 1 else 0))
      else 0)
    ∂(Measure.pi fun j : Finset.range i ↦ bernoulliMeasure true false (pFin j))

private lemma sigmaSqPrefix_mem_Icc {k : ℕ} (n : ℕ → ℕ) (hn0 : 0 < n 0) (α : ℕ → unitInterval)
    (i : ℕ) (pFin : (j : Finset.range i) → unitInterval) :
    sigmaSqPrefix k n α i pFin ∈ Set.Icc (0 : ℝ) 1 := by
  let μFin : Measure ((j : Finset.range i) → Bool) :=
    Measure.pi fun j : Finset.range i ↦ bernoulliMeasure true false (pFin j)
  have hμFin : IsProbabilityMeasure μFin := by dsimp [μFin]; infer_instance
  have hterm_nn : ∀ (bFin : (j : Finset.range i) → Bool) (r : ℕ),
      0 ≤ if hr : r - 1 ∈ Finset.range i then
        ((n r : ℝ) * (α r : ℝ) ^ 2 * (if bFin ⟨r - 1, hr⟩ then 0 else 1) +
          (n r : ℝ) * (α r : ℝ) * (if bFin ⟨r - 1, hr⟩ then 1 else 0))
      else 0 := fun bFin r ↦ by
    have hα_nn := unitInterval.nonneg (α r)
    split_ifs <;> positivity
  have hden_ge : ∀ bFin : (j : Finset.range i) → Bool,
      (1 : ℝ) ≤ (n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 i,
        if hr : r - 1 ∈ Finset.range i then
          ((n r : ℝ) * (α r : ℝ) ^ 2 * (if bFin ⟨r - 1, hr⟩ then 0 else 1) +
            (n r : ℝ) * (α r : ℝ) * (if bFin ⟨r - 1, hr⟩ then 1 else 0))
        else 0 := fun bFin ↦ by
    have hn1 : (1 : ℝ) ≤ n 0 := by exact_mod_cast hn0
    have hs := Finset.sum_nonneg fun r (_ : r ∈ Finset.Icc 1 i) ↦ hterm_nn bFin r
    linarith
  refine ⟨integral_nonneg fun bFin ↦
      div_nonneg (one_sub_one_div_nat_nonneg'' k) (by linarith [hden_ge bFin]), ?_⟩
  calc sigmaSqPrefix k n α i pFin
      ≤ ∫ _bFin : (j : Finset.range i) → Bool, (1 : ℝ) ∂μFin :=
        integral_mono Integrable.of_finite (integrable_const _) fun bFin ↦
          div_le_one_of_le₀ ((one_sub_one_div_nat_le_one'' k).trans (hden_ge bFin))
            (by linarith [hden_ge bFin])
    _ = 1 := by simp

private noncomputable def selfConsistentMaskingProbs (k : ℕ) (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) : ℕ → unitInterval
  | i =>
    ⟨sigmaSqPrefix k n α i (fun j : Finset.range i ↦
        selfConsistentMaskingProbs k n hn0 α j.1),
      sigmaSqPrefix_mem_Icc n hn0 α i _⟩
termination_by i => i
decreasing_by exact Finset.mem_range.mp j.2

private lemma selfConsistentMaskingProbs_coe (k : ℕ) (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (i : ℕ) :
    (selfConsistentMaskingProbs k n hn0 α i : ℝ) =
      sigmaSqPrefix k n α i
        (fun j : Finset.range i ↦ selfConsistentMaskingProbs k n hn0 α j.1) := by
  rw [selfConsistentMaskingProbs]

private noncomputable def selfConsistentMaskingMeasure (k : ℕ) (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun i ↦ bernoulliMeasure true false (selfConsistentMaskingProbs k n hn0 α i)

private lemma selfConsistentMaskingMeasure_prob_eq (k : ℕ) (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (i : ℕ) :
    (selfConsistentMaskingMeasure k n hn0 α).real {b | b i = true} =
      (selfConsistentMaskingProbs k n hn0 α i : ℝ) := by
  have hset : {b : ℕ → Bool | b i = true} = (fun b : ℕ → Bool ↦ b i) ⁻¹' {true} := rfl
  rw [hset, Measure.real,
    ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton true)]
  dsimp [selfConsistentMaskingMeasure]
  rw [Measure.infinitePi_map_eval]
  exact bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)

private lemma maskingSigmaSq_selfConsistent (k : ℕ) (n : ℕ → ℕ) (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (i : ℕ) :
    maskingSigmaSq k n α (selfConsistentMaskingMeasure k n hn0 α) i =
      (selfConsistentMaskingProbs k n hn0 α i : ℝ) := by
  rw [maskingSigmaSq_def, selfConsistentMaskingProbs_coe, sigmaSqPrefix,
    selfConsistentMaskingMeasure]
  let fFin : ((j : Finset.range i) → Bool) → ℝ := fun bFin ↦
    (1 - 1 / (k : ℝ)) / ((n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 i,
      if hr : r - 1 ∈ Finset.range i then
        ((n r : ℝ) * (α r : ℝ) ^ 2 * (if bFin ⟨r - 1, hr⟩ then 0 else 1) +
          (n r : ℝ) * (α r : ℝ) * (if bFin ⟨r - 1, hr⟩ then 1 else 0))
      else 0)
  have hrew : (fun b : ℕ → Bool ↦ (1 - 1 / (k : ℝ)) / maskingDenom n α b i) =
      fun b ↦ fFin ((Finset.range i).restrict b) := by
    ext b; dsimp [fFin]; congr 1; rw [maskingDenom_def]; congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_mem : r - 1 ∈ Finset.range i := by
      rw [Finset.mem_range]; have := Finset.mem_Icc.mp hr; omega
    simp only [hr_mem, ↓reduceDIte]; rfl
  rw [hrew]
  exact integral_restrict_infinitePi (f := fFin)
    (μ := fun j ↦ bernoulliMeasure true false (selfConsistentMaskingProbs k n hn0 α j))
    (s := Finset.range i) (measurable_of_countable fFin).aestronglyMeasurable

/-- Concrete intended-domain witness for the masked estimator bound: on $k = 2$, $n \equiv 2$,
$\alpha_0 = 1$, $\alpha_i = 1/2$ ($i \ge 1$), and $c = 1$, the self-consistent Bernoulli masking
process satisfies $\mathbb{P}(B_i = 1) = \sigma_i^2 \le c \sigma_i^2$ for all $i \in \mathbb{N}$,
with strictly positive $\sigma_1^2 > 0$. -/
theorem exists_masking_upper_bound_witness :
    let k : ℕ := 2
    let n : ℕ → ℕ := fun _ ↦ 2
    let hn0 : 0 < n 0 := by decide
    let α : ℕ → unitInterval := fun i ↦ if i = 0 then 1 else ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ (μB : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μB),
      (∀ i : ℕ, μB.real {b | b i = true} ≤ (1 : ℝ) * maskingSigmaSq k n α μB i) ∧
      0 < maskingSigmaSq k n α μB 1 ∧
      (∀ p : Simplex k,
        ∫ uh, l2Sq (maskingEst n α hn0 1 uh.1 uh.2).1 p.1
            ∂(unassistedKernel n α (maskingAuxMeasure μB) (maskingEst n α hn0)
              (measurable_maskingEst n α hn0) 1 p) ≤
          2 * maskingSigmaSq k n α μB 1 * (1 + (1 : ℝ))) ∧
      unassistedMinimaxRisk n α (maskingAuxMeasure μB) (maskingEst (k := k) n α hn0)
        (measurable_maskingEst (k := k) n α hn0) 1 ≤
        ENNReal.ofReal (2 * maskingSigmaSq k n α μB 1 * (1 + (1 : ℝ))) := by
  intro k n hn0 α
  let μB := selfConsistentMaskingMeasure k n hn0 α
  have hμB : IsProbabilityMeasure μB := by dsimp [μB, selfConsistentMaskingMeasure]; infer_instance
  have hb : ∀ i : ℕ, μB.real {b | b i = true} ≤ (1 : ℝ) * maskingSigmaSq k n α μB i := fun i ↦ by
    rw [one_mul, selfConsistentMaskingMeasure_prob_eq, maskingSigmaSq_selfConsistent]
  exact ⟨μB, hμB, hb, maskingSigmaSq_pos (by decide : 2 ≤ k) hn0 α μB 1,
    fun p ↦ maskingEst_integral_l2Sq_le n hn0 α μB one_pos hb 1 p,
    masking_unassistedMinimaxRisk_le n hn0 α μB one_pos hb 1⟩

/-- Counterexample refuting the naive closed form for the expected masking denominator: for
$k = 2$, $n_0 = n_1 = 2$, $\alpha_0 = 1$, $\alpha_1 = 1/2$, and a Bernoulli product process $B$
satisfying $b_i = \sigma_i^2$ for all $i \in \mathbb{N}$, at $t = 1$ the true expected denominator
is $21/8$, whereas $(n_0 \alpha_0^2 + n_1 \alpha_1^2) + n_1 \alpha_1 \sigma_1^2$ evaluates to
$323/120 \ne 21/8$. -/
theorem section42_eq12_counterexample :
    let k : ℕ := 2
    let n : ℕ → ℕ := fun _ ↦ 2
    let α : ℕ → unitInterval := fun i ↦ if i = 0 then 1 else ⟨1 / 2, by norm_num, by norm_num⟩
    ∃ (μB : Measure (ℕ → Bool)) (_ : IsProbabilityMeasure μB),
      (∀ i : ℕ, μB.real {b | b i = true} = maskingSigmaSq k n α μB i) ∧
      ∫ b, maskingDenom n α b 1 ∂μB = 21 / 8 ∧
      ((n 0 : ℝ) * (α 0 : ℝ) ^ 2 + (n 1 : ℝ) * (α 1 : ℝ) ^ 2) +
          (n 1 : ℝ) * (α 1 : ℝ) * maskingSigmaSq k n α μB 1 = 323 / 120 ∧
      ∫ b, maskingDenom n α b 1 ∂μB ≠
        ((n 0 : ℝ) * (α 0 : ℝ) ^ 2 + (n 1 : ℝ) * (α 1 : ℝ) ^ 2) +
          (n 1 : ℝ) * (α 1 : ℝ) * maskingSigmaSq k n α μB 1 := by
  intro k n α
  have hn0 : 0 < n 0 := by decide
  let μB := selfConsistentMaskingMeasure k n hn0 α
  have hμB : IsProbabilityMeasure μB := by dsimp [μB, selfConsistentMaskingMeasure]; infer_instance
  have hmatch : ∀ i : ℕ, μB.real {b | b i = true} = maskingSigmaSq k n α μB i := fun i ↦ by
    rw [selfConsistentMaskingMeasure_prob_eq, maskingSigmaSq_selfConsistent]
  have hσ0 : maskingSigmaSq k n α μB 0 = 1 / 4 := by
    rw [maskingSigmaSq_def]; simp_rw [maskingDenom_zero]
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; norm_num [k, n]
  have hb0 : μB.real {b | b 0 = true} = 1 / 4 := (hmatch 0).trans hσ0
  have hden1 : ∫ b, maskingDenom n α b 1 ∂μB = 21 / 8 := by
    rw [section42_expected_denominator_eq]
    have hIcc1 : Finset.Icc 1 1 = {1} := by ext i; simp
    rw [hIcc1, Finset.sum_singleton]; simp only [Nat.sub_self, hb0]; norm_num [n, α]
  have hσ1 : maskingSigmaSq k n α μB 1 = 23 / 120 := by
    rw [maskingSigmaSq_selfConsistent, selfConsistentMaskingProbs_coe, sigmaSqPrefix]
    have hset : ∀ bFin : (j : Finset.range 1) → Bool,
        (1 - 1 / (k : ℝ)) / ((n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 1,
          if hr : r - 1 ∈ Finset.range 1 then
            ((n r : ℝ) * (α r : ℝ) ^ 2 * (if bFin ⟨r - 1, hr⟩ then 0 else 1) +
              (n r : ℝ) * (α r : ℝ) * (if bFin ⟨r - 1, hr⟩ then 1 else 0))
          else 0) =
          if bFin ⟨0, Finset.mem_range.mpr zero_lt_one⟩ then (1 / 6 : ℝ) else (1 / 5 : ℝ) :=
      fun bFin ↦ by
        have hIcc1 : Finset.Icc 1 1 = {1} := by ext i; simp
        rw [hIcc1, Finset.sum_singleton]
        have hmem : 1 - 1 ∈ Finset.range 1 := Finset.mem_range.mpr zero_lt_one
        simp only [hmem, ↓reduceDIte]
        cases hbFin : bFin ⟨0, Finset.mem_range.mpr zero_lt_one⟩ <;> norm_num [k, n, α, hbFin]
    simp_rw [hset]
    rw [integral_comp_eval (μ := fun j : Finset.range 1 ↦
        bernoulliMeasure true false (selfConsistentMaskingProbs k n hn0 α j.1))
        (i := ⟨0, Finset.mem_range.mpr zero_lt_one⟩)
        (f := fun z : Bool ↦ if z then (1 / 6 : ℝ) else (1 / 5 : ℝ))
        (measurable_of_countable _).aestronglyMeasurable,
      integral_bernoulliMeasure]
    have hp0 : (selfConsistentMaskingProbs k n hn0 α 0 : ℝ) = 1 / 4 := by
      rw [← maskingSigmaSq_selfConsistent k n hn0 α 0]; exact hσ0
    rw [hp0]; norm_num
  have hrhs : ((n 0 : ℝ) * (α 0 : ℝ) ^ 2 + (n 1 : ℝ) * (α 1 : ℝ) ^ 2) +
      (n 1 : ℝ) * (α 1 : ℝ) * maskingSigmaSq k n α μB 1 = 323 / 120 := by
    rw [hσ1]; norm_num [n, α]
  refine ⟨μB, hμB, hmatch, hden1, hrhs, ?_⟩
  rw [hden1, hrhs]; norm_num

end WitnessAndErrata

end Papers.arxiv_2608_31091
