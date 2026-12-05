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

public import Papers.arxiv_2608_31091.Discussion
public import Papers.arxiv_2608_31091.LinearEstimators

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Masked Estimator Construction and Variance Functional (Theorem 3 Preliminaries)

Formalizes the masking denominator and variance functional `maskingDenom`, `maskingSigmaSq`
(Eq. (10)), a measurable inverse-CDF categorical sampler
`sampleFromSimplex` pushing `uniform01` forward to `p.toMeasure`, and the recursive masked
estimator sequence `maskingPreEst`, `maskingEst` on `maskingAuxType`.

## Main declarations

* `Papers.arxiv_2608_31091.maskingDenom`, `Papers.arxiv_2608_31091.maskingSigmaSq`:
  random effective-sample-size denominator and masking variance quantity $\sigma_t^2$.
* `Papers.arxiv_2608_31091.simplexCum`, `Papers.arxiv_2608_31091.sampleFromSimplex`,
  `Papers.arxiv_2608_31091.uniform01`,
  `Papers.arxiv_2608_31091.map_sampleFromSimplex_uniform01`:
  measurable inverse-CDF categorical sampler on `Simplex k` pushing `uniform01` forward to
  `p.toMeasure`.
* `Papers.arxiv_2608_31091.maskingAuxType`, `Papers.arxiv_2608_31091.uniform01Pi`,
  `Papers.arxiv_2608_31091.maskingAuxMeasure`, `Papers.arxiv_2608_31091.stage0X`,
  `Papers.arxiv_2608_31091.maskingStepWeight`, `Papers.arxiv_2608_31091.maskingWeightSum`,
  `Papers.arxiv_2608_31091.maskingPreEst`, `Papers.arxiv_2608_31091.maskingEst`:
  projected recursive linear pre-release estimator and probabilistically masked estimator sequence.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Section 3.2 (lines 230–252) and Appendix B.3 (lines 449–489).

## Formalization Notes

See `Papers/arxiv_2608_31091/MaskingErrata.lean` and `README.md#formalization-notes` for
counterexamples showing the unprojected pre-release estimator leaves $\Delta_k$; `maskingPreEst`
applies `simplexProj` and `maskingEst` samples $S_t$ from the unbiased stage-0 empirical
distribution `empiricalDist hn0 (stage0X i h)`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Masking variance quantity and effective denominator -/

section MaskingSigmaSq

/-- Effective-sample-size denominator inside $\sigma_t^2$:
$n_0 + \sum_{i=1}^t \left(n_i \alpha_i^2 (1 - B_{i-1}) + n_i \alpha_i B_{i-1}\right)$. -/
noncomputable def maskingDenom (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (t : ℕ) : ℝ :=
  (n 0 : ℝ) + ∑ i ∈ Finset.Icc 1 t,
    ((n i : ℝ) * (α i : ℝ) ^ 2 * (if b (i - 1) then 0 else 1) +
      (n i : ℝ) * (α i : ℝ) * (if b (i - 1) then 1 else 0))

/-- Unfolding formula for `maskingDenom`. -/
lemma maskingDenom_def (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    maskingDenom n α b t = (n 0 : ℝ) + ∑ i ∈ Finset.Icc 1 t,
      ((n i : ℝ) * (α i : ℝ) ^ 2 * (if b (i - 1) then 0 else 1) +
        (n i : ℝ) * (α i : ℝ) * (if b (i - 1) then 1 else 0)) := by rfl

/-- Stage-0 evaluation of `maskingDenom`. -/
@[simp, grind =]
lemma maskingDenom_zero (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) :
    maskingDenom n α b 0 = (n 0 : ℝ) := by simp [maskingDenom_def]

/-- Successor recurrence for `maskingDenom`. -/
lemma maskingDenom_succ (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    maskingDenom n α b (t + 1) = maskingDenom n α b t +
      ((n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2 * (if b t then 0 else 1) +
        (n (t + 1) : ℝ) * (α (t + 1) : ℝ) * (if b t then 1 else 0)) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [maskingDenom_def, hIcc, Finset.sum_insert (by simp : t + 1 ∉ Finset.Icc 1 t),
    Nat.add_sub_cancel]
  ring

private lemma maskingDenom_term_nonneg (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (i : ℕ) :
    0 ≤ (n i : ℝ) * (α i : ℝ) ^ 2 * (if b (i - 1) then 0 else 1) +
      (n i : ℝ) * (α i : ℝ) * (if b (i - 1) then 1 else 0) := by
  cases b (i - 1) <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add,
    add_zero]
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _)

/-- Nonnegativity of `maskingDenom`. -/
lemma maskingDenom_nonneg (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    0 ≤ maskingDenom n α b t :=
  add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ maskingDenom_term_nonneg n α b i)

/-- Lower bound `n 0 ≤ maskingDenom n α b t`. -/
lemma natCast_le_maskingDenom (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    (n 0 : ℝ) ≤ maskingDenom n α b t :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ maskingDenom_term_nonneg n α b i)

/-- Strict positivity of `maskingDenom` whenever `0 < n 0`. -/
lemma maskingDenom_pos {n : ℕ → ℕ} (hn0 : 0 < n 0) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (t : ℕ) : 0 < maskingDenom n α b t :=
  lt_of_lt_of_le (Nat.cast_pos.mpr hn0) (natCast_le_maskingDenom n α b t)

/-- Deterministic upper bound on `maskingDenom`. -/
lemma maskingDenom_le_upper (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    maskingDenom n α b t ≤ (n 0 : ℝ) + ∑ i ∈ Finset.Icc 1 t,
      ((n i : ℝ) * (α i : ℝ) ^ 2 + (n i : ℝ) * (α i : ℝ)) := by
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  cases b (i - 1) <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add,
    add_zero]
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
  · exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-- Measurability of `maskingDenom` as a function of the masking process `b : ℕ → Bool`. -/
@[fun_prop]
lemma measurable_maskingDenom (n : ℕ → ℕ) (α : ℕ → unitInterval) (t : ℕ) :
    Measurable (fun b : ℕ → Bool ↦ maskingDenom n α b t) := by
  simp_rw [maskingDenom_def]
  refine measurable_const.add (Finset.measurable_sum _ fun i _ ↦ ?_)
  have hb : Measurable (fun b : ℕ → Bool ↦ b (i - 1)) := measurable_pi_apply (i - 1)
  exact (measurable_const.mul
    ((measurable_of_countable (fun x : Bool ↦ if x then (0 : ℝ) else 1)).comp hb)).add
    (measurable_const.mul
      ((measurable_of_countable (fun x : Bool ↦ if x then (1 : ℝ) else 0)).comp hb))

/-- Masking variance quantity $\sigma_t^2$:
$\sigma_t^2 = \mathbb{E}\left[\frac{1 - 1/k}{n_0 + \sum_{i=1}^t (n_i\alpha_i^2(1 - B_{i-1}) +
n_i\alpha_i B_{i-1})}\right]$. -/
noncomputable def maskingSigmaSq (k : ℕ) (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (μB : Measure (ℕ → Bool)) (t : ℕ) : ℝ :=
  ∫ b, (1 - 1 / (k : ℝ)) / maskingDenom n α b t ∂μB

/-- Unfolding formula for `maskingSigmaSq`. -/
lemma maskingSigmaSq_def (k : ℕ) (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (μB : Measure (ℕ → Bool)) (t : ℕ) :
    maskingSigmaSq k n α μB t = ∫ b, (1 - 1 / (k : ℝ)) / maskingDenom n α b t ∂μB := by rfl

/-- Measurability of the integrand defining `maskingSigmaSq`. -/
@[fun_prop]
lemma measurable_maskingSigmaSq_integrand (k : ℕ) (n : ℕ → ℕ) (α : ℕ → unitInterval) (t : ℕ) :
    Measurable (fun b : ℕ → Bool ↦ (1 - 1 / (k : ℝ)) / maskingDenom n α b t) :=
  measurable_const.div (measurable_maskingDenom n α t)

private lemma one_sub_one_div_nat_nonneg (k : ℕ) : 0 ≤ 1 - 1 / (k : ℝ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · exact sub_nonneg.mpr
      (div_le_one_of_le₀ (by exact_mod_cast Nat.pos_of_ne_zero hk) (by positivity))

private lemma one_sub_one_div_nat_le_one (k : ℕ) : 1 - 1 / (k : ℝ) ≤ 1 := by
  linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) k)]

/-- Integrability of the `maskingSigmaSq` integrand under any finite measure on `ℕ → Bool`
when `0 < n 0`. -/
lemma integrable_maskingSigmaSq_integrand (k : ℕ) {n : ℕ → ℕ} (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (μB : Measure (ℕ → Bool)) [IsFiniteMeasure μB] (t : ℕ) :
    Integrable (fun b : ℕ → Bool ↦ (1 - 1 / (k : ℝ)) / maskingDenom n α b t) μB := by
  refine Integrable.of_bound
    (measurable_maskingSigmaSq_integrand k n α t).aestronglyMeasurable
    (1 / (n 0 : ℝ)) (ae_of_all _ fun b ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (one_sub_one_div_nat_nonneg k)
    (maskingDenom_nonneg n α b t))]
  exact div_le_div₀ zero_le_one (one_sub_one_div_nat_le_one k) (Nat.cast_pos.mpr hn0)
    (natCast_le_maskingDenom n α b t)

/-- Nonnegativity of `maskingSigmaSq`. -/
lemma maskingSigmaSq_nonneg (k : ℕ) (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (μB : Measure (ℕ → Bool)) (t : ℕ) : 0 ≤ maskingSigmaSq k n α μB t :=
  integral_nonneg fun b ↦ div_nonneg (one_sub_one_div_nat_nonneg k) (maskingDenom_nonneg n α b t)

/-- Upper bound `maskingSigmaSq ≤ 1 / n 0` for any probability measure when `0 < n 0`. -/
lemma maskingSigmaSq_le_one_div (k : ℕ) {n : ℕ → ℕ} (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (μB : Measure (ℕ → Bool)) [IsProbabilityMeasure μB] (t : ℕ) :
    maskingSigmaSq k n α μB t ≤ 1 / (n 0 : ℝ) := by
  calc maskingSigmaSq k n α μB t
      ≤ ∫ _b : ℕ → Bool, 1 / (n 0 : ℝ) ∂μB :=
        integral_mono (integrable_maskingSigmaSq_integrand k hn0 α μB t) (integrable_const _)
          fun b ↦ div_le_div₀ zero_le_one (one_sub_one_div_nat_le_one k) (Nat.cast_pos.mpr hn0)
            (natCast_le_maskingDenom n α b t)
    _ = 1 / (n 0 : ℝ) := by simp

/-- Strict positivity of `maskingSigmaSq` whenever `2 ≤ k` and `0 < n 0`. -/
lemma maskingSigmaSq_pos {k : ℕ} (hk : 2 ≤ k) {n : ℕ → ℕ} (hn0 : 0 < n 0)
    (α : ℕ → unitInterval) (μB : Measure (ℕ → Bool)) [IsProbabilityMeasure μB] (t : ℕ) :
    0 < maskingSigmaSq k n α μB t := by
  let M : ℝ := (n 0 : ℝ) + ∑ i ∈ Finset.Icc 1 t,
    ((n i : ℝ) * (α i : ℝ) ^ 2 + (n i : ℝ) * (α i : ℝ))
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 t, ((n i : ℝ) * (α i : ℝ) ^ 2 + (n i : ℝ) * (α i : ℝ)) :=
      Finset.sum_nonneg fun i _ ↦
        add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
    linarith [Nat.cast_pos (α := ℝ).mpr hn0]
  have hk_num : 0 < 1 - 1 / (k : ℝ) := by
    have : 1 / (k : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
    linarith
  have hle : (1 - 1 / (k : ℝ)) / M ≤ maskingSigmaSq k n α μB t := by
    calc (1 - 1 / (k : ℝ)) / M = ∫ _b : ℕ → Bool, (1 - 1 / (k : ℝ)) / M ∂μB := by simp
      _ ≤ maskingSigmaSq k n α μB t :=
          integral_mono (integrable_const _) (integrable_maskingSigmaSq_integrand k hn0 α μB t)
            fun b ↦ div_le_div_of_nonneg_left hk_num.le (maskingDenom_pos hn0 α b t)
              (maskingDenom_le_upper n α b t)
  exact lt_of_lt_of_le (div_pos hk_num hM_pos) hle

end MaskingSigmaSq

/-! ### Inverse-CDF categorical sampler on `Simplex k` -/

section InverseCDFSampler

/-- Cumulative probability mass $\sum_{j < m} p[j]$ of the first `m` coordinates of `p`. -/
def simplexCum {k : ℕ} (p : Simplex k) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), p.1 j

/-- Unfolding formula for `simplexCum`. -/
lemma simplexCum_def {k : ℕ} (p : Simplex k) (m : ℕ) :
    simplexCum p m = ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < m), p.1 j := by rfl

/-- Stage-0 cumulative mass vanishes. -/
@[simp, grind =]
lemma simplexCum_zero {k : ℕ} (p : Simplex k) : simplexCum p 0 = 0 := by simp [simplexCum_def]

/-- Cumulative mass beyond `k` equals `1`. -/
lemma simplexCum_eq_one_of_le {k : ℕ} (p : Simplex k) {m : ℕ} (hm : k ≤ m) :
    simplexCum p m = 1 := by
  rw [simplexCum_def, Finset.filter_true_of_mem fun j _ ↦ lt_of_lt_of_le j.2 hm, p.2.sum_eq_one]

/-- Total cumulative mass up to `k` equals `1`. -/
@[simp, grind =]
lemma simplexCum_self {k : ℕ} (p : Simplex k) : simplexCum p k = 1 :=
  simplexCum_eq_one_of_le p le_rfl

/-- Step recurrence for `simplexCum` at coordinate `x`. -/
lemma simplexCum_succ_coe {k : ℕ} (p : Simplex k) (x : Fin k) :
    simplexCum p (x.1 + 1) = simplexCum p x.1 + p.1 x := by
  rw [simplexCum_def, simplexCum_def]
  have hf : Finset.univ.filter (fun j : Fin k ↦ j.1 < x.1 + 1) =
      insert x (Finset.univ.filter (fun j : Fin k ↦ j.1 < x.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hf, Finset.sum_insert (by simp : x ∉ Finset.univ.filter fun j : Fin k ↦ j.1 < x.1)]
  ring

/-- Monotonicity of `simplexCum p`. -/
lemma simplexCum_mono {k : ℕ} (p : Simplex k) : Monotone (simplexCum p) := by
  intro m₁ m₂ hm
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun j _ _ ↦ p.2.nonneg j)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact lt_of_lt_of_le hj hm

/-- Nonnegativity of `simplexCum p`. -/
lemma simplexCum_nonneg {k : ℕ} (p : Simplex k) (m : ℕ) : 0 ≤ simplexCum p m := by
  rw [← simplexCum_zero p]; exact simplexCum_mono p (Nat.zero_le m)

/-- Upper bound `simplexCum p m ≤ 1`. -/
lemma simplexCum_le_one {k : ℕ} (p : Simplex k) (m : ℕ) : simplexCum p m ≤ 1 := by
  rw [simplexCum_def, ← p.2.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ ↦ p.2.nonneg j

/-- Measurability of `simplexCum · m` on `Simplex k`. -/
@[fun_prop]
lemma measurable_simplexCum {k : ℕ} (m : ℕ) :
    Measurable (fun p : Simplex k ↦ simplexCum p m) := by
  simp_rw [simplexCum_def]
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_subtype_coe

/-- Inverse-CDF categorical sampler mapping `(p, v) : Simplex k × ℝ` to `Fin k`. -/
noncomputable def sampleFromSimplex {k : ℕ} [NeZero k] (p : Simplex k) (v : ℝ) : Fin k :=
  ⟨min (Finset.univ.filter fun j : Fin k ↦ simplexCum p (j.1 + 1) ≤ v).card (k - 1),
    Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos k) zero_lt_one)⟩

private lemma card_filter_fin_lt {k : ℕ} (x : Fin k) :
    (Finset.univ.filter fun j : Fin k ↦ j.1 < x.1).card = x.1 := by
  have heq : Finset.univ.filter (fun j : Fin k ↦ j.1 < x.1) =
      Finset.univ.image (Fin.castLE x.2.le) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, rfl⟩, by rintro ⟨r, rfl⟩; exact r.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]

/-- Characterization of `sampleFromSimplex p v = x` on `v ∈ [0, 1)`. -/
lemma sampleFromSimplex_mem_Ico {k : ℕ} [NeZero k] (p : Simplex k) {v : ℝ}
    (hv : v ∈ Set.Ico (0 : ℝ) 1) (x : Fin k) :
    sampleFromSimplex p v = x ↔ simplexCum p x.1 ≤ v ∧ v < simplexCum p (x.1 + 1) := by
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ simplexCum p (j.1 + 1) ≤ v
  have hkpos : 0 < k := NeZero.pos k
  have hlast : (⟨k - 1, Nat.sub_lt hkpos zero_lt_one⟩ : Fin k) ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    have hk1 : (⟨k - 1, Nat.sub_lt hkpos zero_lt_one⟩ : Fin k).1 + 1 = k := by simp; omega
    rw [hk1, simplexCum_self]; exact not_le_of_gt hv.2
  have hSsub : S ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.mpr fun h ↦ hlast (h ▸ Finset.mem_univ _)
  have hSlt : S.card < k := (Finset.card_lt_card hSsub).trans_eq (Finset.card_fin k)
  have hval : (sampleFromSimplex p v).1 = S.card := by
    simp [sampleFromSimplex, S, min_eq_left (Nat.le_sub_one_of_lt hSlt)]
  constructor
  · intro h
    have hxval : x.1 = S.card := by rw [← h, hval]
    refine ⟨?_, ?_⟩
    · by_contra! hlt
      rcases Nat.eq_zero_or_pos x.1 with hx0 | hxpos
      · rw [hx0, simplexCum_zero] at hlt; linarith [hv.1]
      · let j₀ : Fin k := ⟨x.1 - 1, by omega⟩
        have hj₀_not : j₀ ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, j₀]
          rw [Nat.sub_add_cancel hxpos]; exact not_le_of_gt hlt
        have hsub : S ⊆ Finset.univ.filter fun j : Fin k ↦ j.1 < j₀.1 := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_contra! hge
          exact hj₀_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (simplexCum_mono p (Nat.add_le_add_right hge 1)).trans (Finset.mem_filter.mp hj).2⟩)
        have hcard := (Finset.card_le_card hsub).trans_eq (card_filter_fin_lt j₀)
        dsimp [j₀] at hcard; omega
    · by_contra! hle
      have hsub : insert x (Finset.univ.filter fun j : Fin k ↦ j.1 < x.1) ⊆ S := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (simplexCum_mono p ?_).trans hle⟩
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · omega
        · have := (Finset.mem_filter.mp hj').2; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp), card_filter_fin_lt x] at hcard
      omega
  · rintro ⟨h1, h2⟩
    have hSeq : S = Finset.univ.filter fun j : Fin k ↦ j.1 < x.1 := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hj ↦ ?_, fun hj ↦ (simplexCum_mono p hj).trans h1⟩
      by_contra! hge
      have := simplexCum_mono p (Nat.add_le_add_right hge 1); linarith
    exact Fin.ext (by rw [hval, hSeq, card_filter_fin_lt])

private lemma measurable_finset_sum_nat {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (f : ι → α → ℕ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (measurable_of_countable (fun p : ℕ × ℕ ↦ p.1 + p.2)).comp
      ((hf a (Finset.mem_insert_self a s)).prodMk
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma measurable_sampleFromSimplex_of {α : Type*} [MeasurableSpace α] {k : ℕ} [NeZero k]
    (p : α → Simplex k) (hp : Measurable p) (v : α → ℝ) (hv : Measurable v) :
    Measurable (fun a ↦ sampleFromSimplex (p a) (v a)) := by
  let ind : Fin k → α → ℕ := fun j a ↦ if simplexCum (p a) (j.1 + 1) ≤ v a then 1 else 0
  have hsum : Measurable (fun a ↦ ∑ j : Fin k, ind j a) :=
    measurable_finset_sum_nat Finset.univ ind fun j _ ↦
      Measurable.ite (measurableSet_le ((measurable_simplexCum (j.1 + 1)).comp hp) hv)
        measurable_const measurable_const
  have hcard : Measurable (fun a ↦
      (Finset.univ.filter fun j : Fin k ↦ simplexCum (p a) (j.1 + 1) ≤ v a).card) := by
    rwa [show (fun a ↦ (Finset.univ.filter fun j : Fin k ↦
        simplexCum (p a) (j.1 + 1) ≤ v a).card) = fun a ↦ ∑ j : Fin k, ind j a from by
      ext a; simp [ind, Finset.sum_boole]]
  exact (measurable_of_countable fun c : ℕ ↦ (⟨min c (k - 1), Nat.lt_of_le_of_lt (min_le_right _ _)
    (Nat.sub_lt (NeZero.pos k) zero_lt_one)⟩ : Fin k)).comp hcard

/-- Joint measurability of `sampleFromSimplex` on `Simplex k × ℝ`. -/
@[fun_prop]
lemma measurable_sampleFromSimplex {k : ℕ} [NeZero k] :
    Measurable (fun pv : Simplex k × ℝ ↦ sampleFromSimplex pv.1 pv.2) :=
  measurable_sampleFromSimplex_of Prod.fst measurable_fst Prod.snd measurable_snd

/-- Measurability of `sampleFromSimplex p` for a fixed simplex distribution `p`. -/
lemma measurable_sampleFromSimplex_apply {k : ℕ} [NeZero k] (p : Simplex k) :
    Measurable (sampleFromSimplex p) :=
  measurable_sampleFromSimplex_of (fun _ ↦ p) measurable_const id measurable_id

/-- Uniform probability measure on $[0, 1] \subseteq \mathbb{R}$. -/
noncomputable def uniform01 : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureUniform01 : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01]⟩

/-- Pushing `uniform01` forward along `sampleFromSimplex p` yields `p.toMeasure`. -/
lemma map_sampleFromSimplex_uniform01 {k : ℕ} [NeZero k] (p : Simplex k) :
    uniform01.map (sampleFromSimplex p) = p.toMeasure := by
  ext s _
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Measure.map_apply (measurable_sampleFromSimplex_apply p) (measurableSet_singleton x),
    uniform01, Measure.restrict_apply
      ((measurable_sampleFromSimplex_apply p) (measurableSet_singleton x)),
    Simplex.toMeasure_singleton]
  have hpre : sampleFromSimplex p ⁻¹' {x} ∩ Set.Ico (0 : ℝ) 1 =
      Set.Ico (simplexCum p x.1) (simplexCum p (x.1 + 1)) := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
    refine ⟨fun ⟨h1, h2⟩ ↦ (sampleFromSimplex_mem_Ico p h2 x).mp h1, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hv_ico : v ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(simplexCum_nonneg p x.1).trans h1, lt_of_lt_of_le h2 (simplexCum_le_one p (x.1 + 1))⟩
    exact ⟨(sampleFromSimplex_mem_Ico p hv_ico x).mpr ⟨h1, h2⟩, hv_ico⟩
  have hvol : volume (sampleFromSimplex p ⁻¹' {x} ∩ Set.Icc (0 : ℝ) 1) =
      volume (sampleFromSimplex p ⁻¹' {x} ∩ Set.Ico (0 : ℝ) 1) := by
    refine le_antisymm ?_ (measure_mono (Set.inter_subset_inter_right _ Set.Ico_subset_Icc_self))
    have hsub : sampleFromSimplex p ⁻¹' {x} ∩ Set.Icc (0 : ℝ) 1 ⊆
        (sampleFromSimplex p ⁻¹' {x} ∩ Set.Ico (0 : ℝ) 1) ∪ {(1 : ℝ)} := by
      intro v ⟨hv1, hv2⟩
      rcases lt_or_eq_of_le hv2.2 with hvlt | rfl
      · exact Or.inl ⟨hv1, hv2.1, hvlt⟩
      · exact Or.inr rfl
    calc volume (sampleFromSimplex p ⁻¹' {x} ∩ Set.Icc (0 : ℝ) 1)
        ≤ volume ((sampleFromSimplex p ⁻¹' {x} ∩ Set.Ico (0 : ℝ) 1) ∪ {(1 : ℝ)}) :=
          measure_mono hsub
      _ ≤ volume (sampleFromSimplex p ⁻¹' {x} ∩ Set.Ico (0 : ℝ) 1) + volume {(1 : ℝ)} :=
          measure_union_le _ _
      _ = volume (sampleFromSimplex p ⁻¹' {x} ∩ Set.Ico (0 : ℝ) 1) := by simp
  rw [hvol, hpre, Real.volume_Ico, simplexCum_succ_coe, add_sub_cancel_left]

/-- Expectation of `f (sampleFromSimplex p v)` under `uniform01` equals `∫ x, f x ∂p.toMeasure`. -/
lemma integral_sampleFromSimplex_uniform01 {k : ℕ} [NeZero k] (p : Simplex k) (f : Fin k → ℝ) :
    ∫ v, f (sampleFromSimplex p v) ∂uniform01 = ∫ x, f x ∂p.toMeasure := by
  rw [← map_sampleFromSimplex_uniform01 p,
    integral_map (measurable_sampleFromSimplex_apply p).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]

/-- Expectation of `indicatorVec (sampleFromSimplex p v) x` under `uniform01` equals `p.1 x`. -/
lemma integral_indicatorVec_sampleFromSimplex_uniform01 {k : ℕ} [NeZero k] (p : Simplex k)
    (x : Fin k) :
    ∫ v, indicatorVec (sampleFromSimplex p v) x ∂uniform01 = p.1 x := by
  rw [integral_sampleFromSimplex_uniform01 p (fun z ↦ indicatorVec z x),
    integral_indicatorVec_apply]

end InverseCDFSampler

/-! ### Masked estimator sequence on `maskingAuxType` -/

section MaskedEstimator

/-- Auxiliary randomness type at each stage `i`: a masking bit `Bool` paired with a uniform
sampling seed `ℝ`. -/
abbrev maskingAuxType : ℕ → Type := fun _ ↦ Bool × ℝ

/-- Infinite product of `uniform01` over `ℕ → ℝ`. -/
noncomputable def uniform01Pi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ uniform01

instance instIsProbabilityMeasureUniform01Pi : IsProbabilityMeasure uniform01Pi := by
  dsimp [uniform01Pi]; infer_instance

/-- Marginal evaluation of `uniform01Pi` at coordinate `i` equals `uniform01`. -/
lemma map_eval_uniform01Pi (i : ℕ) : uniform01Pi.map (fun v ↦ v i) = uniform01 :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ uniform01) i

private lemma measurable_bvPair :
    Measurable (fun bv : (ℕ → Bool) × (ℕ → ℝ) ↦
      fun i : ℕ ↦ ((bv.1 i, bv.2 i) : maskingAuxType i)) :=
  Measurable.of_eval fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

/-- Auxiliary probability measure on `∀ i, maskingAuxType i` combining a Boolean masking process
`μB` with independent `uniform01` categorical sampling seeds. -/
noncomputable def maskingAuxMeasure (μB : Measure (ℕ → Bool)) : Measure (∀ i, maskingAuxType i) :=
  (μB.prod uniform01Pi).map (fun bv i ↦ (bv.1 i, bv.2 i))

/-- Unfolding formula for `maskingAuxMeasure`. -/
lemma maskingAuxMeasure_def (μB : Measure (ℕ → Bool)) :
    maskingAuxMeasure μB = (μB.prod uniform01Pi).map (fun bv i ↦ (bv.1 i, bv.2 i)) := by rfl

instance instIsProbabilityMeasureMaskingAuxMeasure (μB : Measure (ℕ → Bool))
    [IsProbabilityMeasure μB] : IsProbabilityMeasure (maskingAuxMeasure μB) := by
  rw [maskingAuxMeasure_def]
  exact ⟨by rw [Measure.map_apply measurable_bvPair .univ, Set.preimage_univ, measure_univ]⟩

/-- Integrating over the prefix `(maskingAuxMeasure μB).map (auxPrefix t)` reduces to integrating
over `(μB.prod uniform01Pi)`. -/
lemma integral_auxPrefix_maskingAuxMeasure (μB : Measure (ℕ → Bool)) (t : ℕ)
    (F : ((j : Fin (t + 1)) → maskingAuxType j.1) → ℝ) (hF : Measurable F) :
    ∫ u', F u' ∂((maskingAuxMeasure μB).map (auxPrefix t)) =
      ∫ bv : (ℕ → Bool) × (ℕ → ℝ), F (fun j ↦ (bv.1 j.1, bv.2 j.1)) ∂(μB.prod uniform01Pi) := by
  rw [maskingAuxMeasure_def, Measure.map_map (measurable_auxPrefix t) measurable_bvPair,
    integral_map ((measurable_auxPrefix t).comp measurable_bvPair).aemeasurable
      hF.aestronglyMeasurable]
  rfl

/-- Projection extracting the stage-0 batch $X_0^{n_0}$ from `UDataHist n k i`. -/
@[expose] def stage0X {n : ℕ → ℕ} {k : ℕ} : ∀ i, UDataHist n k i → (Fin (n 0) → Fin k)
  | 0, h => h
  | i + 1, h => stage0X i h.1

/-- Stage-`r` effective inverse-variance weight in the pre-release linear recursion. -/
noncomputable def maskingStepWeight (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (r : ℕ) : ℝ :=
  if b (r - 1) then (n r : ℝ) * (α r : ℝ) / 2 else (n r : ℝ) * (α r : ℝ) ^ 2

/-- Unfolding formula for `maskingStepWeight`. -/
lemma maskingStepWeight_def (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (r : ℕ) :
    maskingStepWeight n α b r =
      if b (r - 1) then (n r : ℝ) * (α r : ℝ) / 2 else (n r : ℝ) * (α r : ℝ) ^ 2 := by rfl

/-- Nonnegativity of `maskingStepWeight`. -/
lemma maskingStepWeight_nonneg (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (r : ℕ) :
    0 ≤ maskingStepWeight n α b r := by
  rw [maskingStepWeight_def]; split_ifs
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _)) zero_le_two
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- Cumulative weight $W_t(b) = n_0 + \sum_{r=1}^t w_r(b)$ used in `maskingPreEst`. -/
noncomputable def maskingWeightSum (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (t : ℕ) : ℝ :=
  (n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 t, maskingStepWeight n α b r

/-- Unfolding formula for `maskingWeightSum`. -/
lemma maskingWeightSum_def (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    maskingWeightSum n α b t =
      (n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 t, maskingStepWeight n α b r := by rfl

/-- Stage-0 evaluation of `maskingWeightSum`. -/
@[simp, grind =]
lemma maskingWeightSum_zero (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) :
    maskingWeightSum n α b 0 = (n 0 : ℝ) := by simp [maskingWeightSum_def]

/-- Successor recurrence for `maskingWeightSum`. -/
lemma maskingWeightSum_succ (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool) (t : ℕ) :
    maskingWeightSum n α b (t + 1) =
      maskingWeightSum n α b t + maskingStepWeight n α b (t + 1) := by
  have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  simp only [maskingWeightSum_def, hIcc, Finset.sum_insert (by simp : t + 1 ∉ Finset.Icc 1 t)]
  ring

/-- Strict positivity of `maskingWeightSum` whenever `0 < n 0`. -/
lemma maskingWeightSum_pos {n : ℕ → ℕ} (hn0 : 0 < n 0) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (t : ℕ) : 0 < maskingWeightSum n α b t := by
  rw [maskingWeightSum_def]
  have hsum : 0 ≤ ∑ r ∈ Finset.Icc 1 t, maskingStepWeight n α b r :=
    Finset.sum_nonneg fun r _ ↦ maskingStepWeight_nonneg n α b r
  linarith [Nat.cast_pos (α := ℝ).mpr hn0]

/-- Comparison `maskingDenom n α b t ≤ 2 * maskingWeightSum n α b t`. -/
lemma maskingDenom_le_two_mul_maskingWeightSum (n : ℕ → ℕ) (α : ℕ → unitInterval) (b : ℕ → Bool)
    (t : ℕ) : maskingDenom n α b t ≤ 2 * maskingWeightSum n α b t := by
  rw [maskingDenom_def, maskingWeightSum_def, mul_add, Finset.mul_sum]
  refine add_le_add (by linarith [Nat.cast_nonneg (α := ℝ) (n 0)]) (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [maskingStepWeight_def]
  cases b (r - 1) <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add,
    add_zero]
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (n r)) (sq_nonneg (α r : ℝ))]
  · ring_nf; rfl

private noncomputable def prefixWNew (n : ℕ → ℕ) (α : ℕ → unitInterval) (i : ℕ)
    (u : (j : Fin (i + 2)) → maskingAuxType j.1) : ℝ :=
  if (u (Fin.last i).castSucc).1 then (n (i + 1) : ℝ) * (α (i + 1) : ℝ) / 2
  else (n (i + 1) : ℝ) * (α (i + 1) : ℝ) ^ 2

private noncomputable def prefixWPrev (n : ℕ → ℕ) (α : ℕ → unitInterval) (i : ℕ)
    (u : (j : Fin (i + 2)) → maskingAuxType j.1) : ℝ :=
  (n 0 : ℝ) + ∑ r ∈ Finset.Icc 1 i,
    if (u ⟨min (r - 1) i, Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)⟩).1 then
      (n r : ℝ) * (α r : ℝ) / 2
    else (n r : ℝ) * (α r : ℝ) ^ 2

/-- Projected recursive pre-release estimator $\hat{P}_t^{(\mathrm{pre})}$ in `Simplex k`. -/
noncomputable def maskingPreEst {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) :
    ∀ i, ((j : Fin (i + 1)) → maskingAuxType j.1) → UDataHist n k i → Simplex k
  | 0, _, h => empiricalDist hn0 h
  | i + 1, u, h =>
      let prev := maskingPreEst n α hn0 i (fun j ↦ u j.castSucc) h.1
      let prevReleased : Simplex k :=
        if (u (Fin.last i).castSucc).1 then
          ⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X i h.1))
            (u (Fin.last i).castSucc).2), isProbDist_indicatorVec _⟩
        else prev
      if hna : 0 < n (i + 1) ∧ 0 < (α (i + 1) : ℝ) then
        let p_int := intermediateEst hna.1 (α (i + 1)) prevReleased h.2
        let lam := prefixWPrev n α i u / (prefixWPrev n α i u + prefixWNew n α i u)
        simplexProj (fun x ↦ lam * prev.1 x + (1 - lam) * p_int x)
      else prev

/-- Stage-`0` evaluation of `maskingPreEst`. -/
@[simp, grind =]
lemma maskingPreEst_zero {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval) (hn0 : 0 < n 0)
    (u : (j : Fin 1) → maskingAuxType j.1) (h : UDataHist n k 0) :
    maskingPreEst n α hn0 0 u h = empiricalDist hn0 h := by rfl

/-- Released masked estimator sequence $\hat{P}_t$ on `maskingAuxType`. -/
noncomputable def maskingEst {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (i : ℕ) (u : (j : Fin (i + 1)) → maskingAuxType j.1)
    (h : UDataHist n k i) : Simplex k :=
  if (u (Fin.last i)).1 then
    ⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X i h)) (u (Fin.last i)).2),
      isProbDist_indicatorVec _⟩
  else maskingPreEst n α hn0 i u h

/-- Unfolding formula for `maskingEst`. -/
lemma maskingEst_def {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval) (hn0 : 0 < n 0)
    (i : ℕ) (u : (j : Fin (i + 1)) → maskingAuxType j.1) (h : UDataHist n k i) :
    maskingEst n α hn0 i u h =
      if (u (Fin.last i)).1 then
        ⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X i h)) (u (Fin.last i)).2),
          isProbDist_indicatorVec _⟩
      else maskingPreEst n α hn0 i u h := by rfl

/-- Evaluation recurrence for `maskingPreEst` at stage `i + 1` along `u j = (b j.1, v j.1)`. -/
lemma maskingPreEst_eval_eq {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (b : ℕ → Bool) (v : ℕ → ℝ) (i : ℕ) (h : UDataHist n k (i + 1)) :
    let u : (j : Fin (i + 2)) → maskingAuxType j.1 := fun j ↦ (b j.1, v j.1)
    let prev := maskingPreEst n α hn0 i (fun j ↦ u j.castSucc) h.1
    let prevReleased := maskingEst n α hn0 i (fun j ↦ u j.castSucc) h.1
    let w_new := maskingStepWeight n α b (i + 1)
    let W_prev := maskingWeightSum n α b i
    maskingPreEst n α hn0 (i + 1) u h =
      if hna : 0 < n (i + 1) ∧ 0 < (α (i + 1) : ℝ) then
        let p_int := intermediateEst hna.1 (α (i + 1)) prevReleased h.2
        let lam := W_prev / (W_prev + w_new)
        simplexProj (fun x ↦ lam * prev.1 x + (1 - lam) * p_int x)
      else prev := by
  intro u prev prevReleased w_new W_prev
  have hw : prefixWNew n α i u = w_new := by simp [prefixWNew, u, w_new, maskingStepWeight_def]
  have hW : prefixWPrev n α i u = W_prev := by
    dsimp only [prefixWPrev, W_prev, maskingWeightSum]; congr 1
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r - 1 ≤ i := by have := (Finset.mem_Icc.mp hr).2; omega
    simp [u, maskingStepWeight_def, Nat.min_eq_left hr_le]
  by_cases hna : 0 < n (i + 1) ∧ 0 < (α (i + 1) : ℝ)
  · simp only [maskingPreEst, dite_eq_left_of_eq_true (eq_true hna), hw, hW]; rfl
  · simp only [maskingPreEst, dite_eq_right_of_eq_false (eq_false hna)]; rfl

private lemma measurable_prefixWNew (n : ℕ → ℕ) (α : ℕ → unitInterval) (i : ℕ) :
    Measurable (prefixWNew n α i) :=
  Measurable.ite ((measurable_fst.comp (measurable_pi_apply (Fin.last i).castSucc))
    (measurableSet_singleton true)) measurable_const measurable_const

private lemma measurable_prefixWPrev (n : ℕ → ℕ) (α : ℕ → unitInterval) (i : ℕ) :
    Measurable (prefixWPrev n α i) := by
  refine measurable_const.add (Finset.measurable_sum _ fun r _ ↦ ?_)
  exact Measurable.ite ((measurable_fst.comp (measurable_pi_apply
    (⟨min (r - 1) i, Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)⟩ : Fin (i + 2))))
    (measurableSet_singleton true)) measurable_const measurable_const

/-- Measurability of `maskingPreEst n α hn0 i · h` in the auxiliary randomness prefix. -/
lemma measurable_maskingPreEst {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) :
    ∀ i (h : UDataHist n k i), Measurable (fun u ↦ maskingPreEst n α hn0 i u h)
  | 0, _ => measurable_const
  | i + 1, h => by
      have hprev : Measurable (fun u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 ↦
          maskingPreEst n α hn0 i (fun j ↦ u j.castSucc) h.1) :=
        (measurable_maskingPreEst n α hn0 i h.1).comp
          (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)
      by_cases hna : 0 < n (i + 1) ∧ 0 < (α (i + 1) : ℝ)
      · have hbit : MeasurableSet
            {u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 |
              (u (Fin.last i).castSucc).1 = true} :=
          (measurable_fst.comp (measurable_pi_apply (Fin.last i).castSucc))
            (measurableSet_singleton true)
        have hsample : Measurable (fun u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 ↦
            (⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X i h.1))
              (u (Fin.last i).castSucc).2), isProbDist_indicatorVec _⟩ : Simplex k)) :=
          (measurable_of_countable (fun z : Fin k ↦
            (⟨indicatorVec z, isProbDist_indicatorVec z⟩ : Simplex k))).comp
            ((measurable_sampleFromSimplex_apply _).comp
              (measurable_snd.comp (measurable_pi_apply (Fin.last i).castSucc)))
        let prevRelFn : ((j : Fin (i + 1 + 1)) → maskingAuxType j.1) → Simplex k := fun u ↦
          if (u (Fin.last i).castSucc).1 then
            ⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X i h.1))
              (u (Fin.last i).castSucc).2), isProbDist_indicatorVec _⟩
          else maskingPreEst n α hn0 i (fun j ↦ u j.castSucc) h.1
        have hprevRel : Measurable prevRelFn := Measurable.ite hbit hsample hprev
        have hlam : Measurable (fun u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 ↦
            prefixWPrev n α i u / (prefixWPrev n α i u + prefixWNew n α i u)) :=
          (measurable_prefixWPrev n α i).div
            ((measurable_prefixWPrev n α i).add (measurable_prefixWNew n α i))
        have hp_int : Measurable (fun u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 ↦
            intermediateEst hna.1 (α (i + 1)) (prevRelFn u) h.2) :=
          (measurable_intermediateEst hna.1 (α (i + 1))).comp
            (hprevRel.prodMk (measurable_const (a := h.2)))
        have hcomb : Measurable (fun u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 ↦
            fun x : Fin k ↦
              (prefixWPrev n α i u / (prefixWPrev n α i u + prefixWNew n α i u)) *
                (maskingPreEst n α hn0 i (fun j ↦ u j.castSucc) h.1).1 x +
              (1 - prefixWPrev n α i u / (prefixWPrev n α i u + prefixWNew n α i u)) *
                intermediateEst hna.1 (α (i + 1)) (prevRelFn u) h.2 x) :=
          Measurable.of_eval fun x ↦
            (hlam.mul (((measurable_pi_apply x).comp measurable_subtype_coe).comp hprev)).add
              ((measurable_const.sub hlam).mul ((measurable_pi_apply x).comp hp_int))
        have hfun : (fun u : (j : Fin (i + 1 + 1)) → maskingAuxType j.1 ↦
              maskingPreEst n α hn0 (i + 1) u h) =
            simplexProj ∘ fun u x ↦
              (prefixWPrev n α i u / (prefixWPrev n α i u + prefixWNew n α i u)) *
                (maskingPreEst n α hn0 i (fun j ↦ u j.castSucc) h.1).1 x +
              (1 - prefixWPrev n α i u / (prefixWPrev n α i u + prefixWNew n α i u)) *
                intermediateEst hna.1 (α (i + 1)) (prevRelFn u) h.2 x := by
          ext1 u
          exact dite_eq_left_of_eq_true (eq_true hna)
        rw [hfun]
        exact (measurable_simplexProj (k := k)).comp hcomb
      · simpa only [maskingPreEst, dite_eq_right_of_eq_false (eq_false hna)] using hprev

/-- Measurability of `maskingEst n α hn0 i · h` in the auxiliary randomness prefix. -/
@[fun_prop]
lemma measurable_maskingEst {k : ℕ} [NeZero k] (n : ℕ → ℕ) (α : ℕ → unitInterval)
    (hn0 : 0 < n 0) (i : ℕ) (h : UDataHist n k i) :
    Measurable (fun u ↦ maskingEst n α hn0 i u h) := by
  have hbit : MeasurableSet
      {u : (j : Fin (i + 1)) → maskingAuxType j.1 | (u (Fin.last i)).1 = true} :=
    (measurable_fst.comp (measurable_pi_apply (Fin.last i))) (measurableSet_singleton true)
  have hsample : Measurable (fun u : (j : Fin (i + 1)) → maskingAuxType j.1 ↦
      (⟨indicatorVec (sampleFromSimplex (empiricalDist hn0 (stage0X i h))
        (u (Fin.last i)).2), isProbDist_indicatorVec _⟩ : Simplex k)) :=
    (measurable_of_countable (fun z : Fin k ↦
      (⟨indicatorVec z, isProbDist_indicatorVec z⟩ : Simplex k))).comp
      ((measurable_sampleFromSimplex_apply _).comp
        (measurable_snd.comp (measurable_pi_apply (Fin.last i))))
  exact Measurable.ite hbit hsample (measurable_maskingPreEst n α hn0 i h)

end MaskedEstimator

end Papers.arxiv_2608_31091
