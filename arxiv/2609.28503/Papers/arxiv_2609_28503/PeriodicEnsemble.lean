module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Ru Pei, "Uniform displacement bounds
   and Gibbs limits for periodic one-dimensional Riesz gases", arXiv:2609.28503 (v1),
   https://arxiv.org/abs/2609.28503. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity
public import PaperLib.Probability.RandomMeasure.CountingMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2609_28503.Kernel

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Periodic Riesz Ensemble and Stationary Counting-Measure Lift

This module formalizes the finite-volume labeled periodic Gibbs ensemble on
$\mathbb{T}_N = \mathbb{R} / (N\mathbb{Z})$ and its periodic counting-measure lift $\mu_N$ from
Sections 1.1–1.2 of Yan Ru Pei, "Uniform displacement bounds and Gibbs limits for periodic
one-dimensional Riesz gases" (`arXiv:2609.28503v1`), under standard Lean axioms.

## Main Declarations

- `wrapN`, `measurePreserving_wrapN_add`: torus wrapping modulo $N$ and translation invariance on
  $[0, N)$.
- `labeledEnergy`, `circleBox`, `labeledPartitionFn`, `labeledEnsembleLaw`: labeled Riesz energy,
  fundamental box $[0, N)^N$, partition function $Z_{N,\beta}$, and labeled Gibbs probability
  law, with permutation invariance, shift invariance, and a.s. distinctness.
- `setIntegral_exp_pos`, `gibbsLaw_prob_and_integral`: positivity and expectation helpers for Gibbs
  measures on compactly contained measurable regions.
- `periodicLift`, `periodicEnsembleLaw`, `isStationaryMeasureLaw_periodicEnsembleLaw`,
  `bind_periodicEnsembleLaw_eq_volume`: continuous periodic lift, law $\mu_N$ on
  `CountingMeasure ℝ`, stationarity under translations, and unit intensity.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2609_28503

/-! ### 1. Torus Wrapping and Measure Preservation -/

/-- Representative of `r : ℝ` in `[0, N)` modulo `N`. -/
def wrapN (N : ℕ) (r : ℝ) : ℝ := r - (⌊r / (N : ℝ)⌋ : ℝ) * (N : ℝ)

theorem wrapN_def (N : ℕ) (r : ℝ) : wrapN N r = r - (⌊r / (N : ℝ)⌋ : ℝ) * (N : ℝ) := by rfl

theorem wrapN_mem_Ico {N : ℕ} (hN : 1 ≤ N) (r : ℝ) : wrapN N r ∈ Ico (0 : ℝ) (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [wrapN_def, mem_Ico]
  exact ⟨by have := Int.floor_le (r / (N : ℝ)); rw [le_div_iff₀ hNpos] at this; linarith,
    by have := Int.lt_floor_add_one (r / (N : ℝ)); rw [div_lt_iff₀ hNpos] at this; linarith⟩

theorem wrapN_eq_self {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) (N : ℝ)) :
    wrapN N r = r := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hfl : ⌊r / (N : ℝ)⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hr.1 hNpos.le, (div_lt_one hNpos).mpr hr.2⟩
  simp [wrapN_def, hfl]

theorem wrapN_add_intCast {N : ℕ} (hN : 1 ≤ N) (r : ℝ) (m : ℤ) :
    wrapN N (r + (m : ℝ) * (N : ℝ)) = wrapN N r := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [wrapN_def, wrapN_def, show (r + (m : ℝ) * (N : ℝ)) / (N : ℝ) = r / (N : ℝ) + m by
    field_simp [hNpos.ne'], Int.floor_add_intCast, Int.cast_add]; ring

theorem wrapN_add_wrapN {N : ℕ} (hN : 1 ≤ N) (r t : ℝ) :
    wrapN N (r + wrapN N t) = wrapN N (r + t) := by
  have h := wrapN_add_intCast hN (r + wrapN N t) ⌊t / (N : ℝ)⌋
  rw [wrapN_def N t] at h ⊢
  rw [show r + (t - (⌊t / (N : ℝ)⌋ : ℝ) * (N : ℝ)) + (⌊t / (N : ℝ)⌋ : ℝ) * (N : ℝ) = r + t by
    ring] at h
  exact h.symm

@[fun_prop]
theorem measurable_wrapN (N : ℕ) : Measurable (wrapN N) := by
  have heq : wrapN N = fun r : ℝ ↦ r - (⌊r / (N : ℝ)⌋ : ℝ) * (N : ℝ) := funext (wrapN_def N)
  have hfl : Measurable (fun r : ℝ ↦ (⌊r / (N : ℝ)⌋ : ℝ)) :=
    measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const _))
  rw [heq]; exact measurable_id.sub (hfl.mul_const _)

private lemma measurePreserving_wrapN_add_of_mem_Ico {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht0 : 0 ≤ t) (htN : t < (N : ℝ)) :
    MeasurePreserving (fun r : ℝ ↦ wrapN N (r + t))
      (volume.restrict (Ico 0 (N : ℝ))) (volume.restrict (Ico 0 (N : ℝ))) := by
  have hm : Measurable (fun r : ℝ ↦ wrapN N (r + t)) :=
    (measurable_wrapN N).comp (measurable_add_const t)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.restrict_apply hs, Measure.restrict_apply (hm hs)]
  let A : Set ℝ := Ico 0 ((N : ℝ) - t)
  let B : Set ℝ := Ico ((N : ℝ) - t) (N : ℝ)
  have hAB : A ∪ B = Ico 0 (N : ℝ) := Ico_union_Ico_eq_Ico (by linarith) (by linarith)
  have hA_eq : ∀ r ∈ A, wrapN N (r + t) = r + t := fun r hr ↦
    wrapN_eq_self hN ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hB_eq : ∀ r ∈ B, wrapN N (r + t) = r + (t - (N : ℝ)) := fun r hr ↦ by
    have heq := wrapN_add_intCast hN (r + t) (-1)
    rw [show r + t + ((-1 : ℤ) : ℝ) * (N : ℝ) = r + (t - (N : ℝ)) by push_cast; ring] at heq
    rw [← heq, wrapN_eq_self hN ⟨by linarith [hr.1], by linarith [hr.2]⟩]
  have hpre : (fun r : ℝ ↦ wrapN N (r + t)) ⁻¹' s ∩ Ico 0 (N : ℝ) =
      ((· + t) ⁻¹' (s ∩ Ico t (N : ℝ))) ∪ ((· + (t - (N : ℝ))) ⁻¹' (s ∩ Ico 0 t)) := by
    ext r; constructor
    · rintro ⟨hrs, hr0, hrN⟩
      by_cases hrt : r < (N : ℝ) - t
      · exact Or.inl ⟨by simpa [hA_eq r ⟨hr0, hrt⟩] using hrs, by linarith, by linarith⟩
      · push Not at hrt
        exact Or.inr ⟨by simpa [hB_eq r ⟨hrt, hrN⟩] using hrs, by linarith, by linarith⟩
    · rintro (⟨hrs, h1, h2⟩ | ⟨hrs, h1, h2⟩)
      · have hrA : r ∈ A := ⟨by linarith, by linarith⟩
        exact ⟨by simpa [mem_preimage, hA_eq r hrA] using hrs, hAB ▸ Or.inl hrA⟩
      · have hrB : r ∈ B := ⟨by linarith, by linarith⟩
        exact ⟨by simpa [mem_preimage, hB_eq r hrB] using hrs, hAB ▸ Or.inr hrB⟩
  have hdisj_pre : Disjoint ((· + t) ⁻¹' (s ∩ Ico t (N : ℝ)))
      ((· + (t - (N : ℝ))) ⁻¹' (s ∩ Ico 0 t)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.1]
  have hmB : MeasurableSet ((· + (t - (N : ℝ))) ⁻¹' (s ∩ Ico 0 t)) :=
    measurable_add_const (t - (N : ℝ)) (hs.inter measurableSet_Ico)
  rw [hpre, measure_union hdisj_pre hmB]
  have hmapA := (measurePreserving_add_right volume t).measure_preimage
    (hs.inter measurableSet_Ico : MeasurableSet (s ∩ Ico t (N : ℝ))).nullMeasurableSet
  have hmapB := (measurePreserving_add_right volume (t - (N : ℝ))).measure_preimage
    (hs.inter measurableSet_Ico : MeasurableSet (s ∩ Ico 0 t)).nullMeasurableSet
  have hdisj_s : Disjoint (s ∩ Ico t (N : ℝ)) (s ∩ Ico 0 t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2.1 h2.2.2
  rw [hmapA, hmapB, ← measure_union hdisj_s (hs.inter measurableSet_Ico),
    ← inter_union_distrib_left, union_comm (Ico t (N : ℝ)), Ico_union_Ico_eq_Ico ht0 htN.le]

theorem measurePreserving_wrapN_add {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    MeasurePreserving (fun r : ℝ ↦ wrapN N (r + t))
      (volume.restrict (Ico 0 (N : ℝ))) (volume.restrict (Ico 0 (N : ℝ))) := by
  have heq : (fun r : ℝ ↦ wrapN N (r + t)) = fun r : ℝ ↦ wrapN N (r + wrapN N t) :=
    funext fun r ↦ (wrapN_add_wrapN hN r t).symm
  rw [heq]
  exact measurePreserving_wrapN_add_of_mem_Ico hN (wrapN_mem_Ico hN t).1 (wrapN_mem_Ico hN t).2

/-! ### 2. Labeled Ensemble on $\mathbb{T}_N^N$ -/

/-- Labeled pair energy $\sum_{i < j} g_N(x_i - x_j)$ on $\mathbb{R}^N$. -/
def labeledEnergy (a : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then periodicKernel a N (x i - x j) else 0

theorem labeledEnergy_def (a : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    labeledEnergy a N x =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then periodicKernel a N (x i - x j) else 0 := by rfl

theorem continuous_labeledEnergy {a : ℝ} (ha0 : 0 < a) (N : ℕ) :
    Continuous (labeledEnergy a N) := by
  have heq : labeledEnergy a N = fun x : Fin N → ℝ ↦
      ∑ i : Fin N, ∑ j : Fin N, if i < j then periodicKernel a N (x i - x j) else 0 :=
    funext (labeledEnergy_def a N)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    exact (continuous_periodicKernel ha0 N).comp ((continuous_apply i).sub (continuous_apply j))
  · simp [hij, continuous_const]

@[fun_prop]
theorem measurable_labeledEnergy {a : ℝ} (ha0 : 0 < a) (N : ℕ) :
    Measurable (labeledEnergy a N) :=
  (continuous_labeledEnergy ha0 N).measurable

private lemma labeledEnergy_eq_half_sum_ne (a : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    labeledEnergy a N x =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then periodicKernel a N (x i - x j) else 0 := by
  have hsym : (∑ i : Fin N, ∑ j : Fin N, if i < j then periodicKernel a N (x i - x j) else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if j < i then periodicKernel a N (x i - x j) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j < i
    · simp only [hji, ↓reduceIte]; rw [← periodicKernel_neg a N (x j - x i), neg_sub]
    · simp [hji]
  have hadd : (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then periodicKernel a N (x i - x j) else 0) =
      2 * labeledEnergy a N x := by
    rw [two_mul, labeledEnergy_def]
    calc (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then periodicKernel a N (x i - x j) else 0)
        = ∑ i : Fin N, ∑ j : Fin N,
            ((if i < j then periodicKernel a N (x i - x j) else 0) +
              (if j < i then periodicKernel a N (x i - x j) else 0)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rcases lt_trichotomy i j with h | rfl | h
          · simp [h.ne, h, h.not_gt]
          · simp
          · simp [h.ne', h, h.not_gt]
      _ = _ := by simp_rw [Finset.sum_add_distrib]; rw [hsym]
  linarith

theorem labeledEnergy_perm (a : ℝ) (N : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    labeledEnergy a N (x ∘ σ) = labeledEnergy a N x := by
  rw [labeledEnergy_eq_half_sum_ne, labeledEnergy_eq_half_sum_ne]
  congr 1
  rw [← Equiv.sum_comp σ
    (fun i ↦ ∑ j : Fin N, if i ≠ j then periodicKernel a N (x i - x j) else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Equiv.sum_comp σ (fun j ↦ if σ i ≠ j then periodicKernel a N (x (σ i) - x j) else 0)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [σ.injective.ne_iff]

theorem labeledEnergy_add_const (a : ℝ) (N : ℕ) (x : Fin N → ℝ) (t : ℝ) :
    labeledEnergy a N (fun i ↦ x i + t) = labeledEnergy a N x := by
  simp [labeledEnergy_def, add_sub_add_right_eq_sub]

theorem labeledEnergy_add_intCast (a : ℝ) (N : ℕ) (x : Fin N → ℝ) (m : Fin N → ℤ) :
    labeledEnergy a N (fun i ↦ x i + (m i : ℝ) * (N : ℝ)) = labeledEnergy a N x := by
  simp only [labeledEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]
    have heq : (x i + (m i : ℝ) * (N : ℝ)) - (x j + (m j : ℝ) * (N : ℝ)) =
        (x i - x j) + ((m i - m j : ℤ) : ℝ) * (N : ℝ) := by push_cast; ring
    rw [heq, periodicKernel_add_intCast]
  · simp [hij]

theorem labeledEnergy_wrapN (a : ℝ) (N : ℕ) (x : Fin N → ℝ) :
    labeledEnergy a N (fun i ↦ wrapN N (x i)) = labeledEnergy a N x := by
  have hx : x = fun i ↦ wrapN N (x i) + (⌊x i / (N : ℝ)⌋ : ℝ) * (N : ℝ) := by
    ext i; rw [wrapN_def]; ring
  calc labeledEnergy a N (fun i ↦ wrapN N (x i))
      = labeledEnergy a N (fun i ↦ wrapN N (x i) + (⌊x i / (N : ℝ)⌋ : ℝ) * (N : ℝ)) :=
          (labeledEnergy_add_intCast a N _ _).symm
    _ = labeledEnergy a N x := by rw [← hx]

/-- Fundamental box $[0, N)^N \subset \mathbb{R}^N$. -/
def circleBox (N : ℕ) : Set (Fin N → ℝ) := Set.univ.pi (fun _ : Fin N ↦ Ico (0 : ℝ) (N : ℝ))

theorem circleBox_def (N : ℕ) :
    circleBox N = Set.univ.pi (fun _ : Fin N ↦ Ico (0 : ℝ) (N : ℝ)) := by rfl

@[simp]
theorem mem_circleBox {N : ℕ} {x : Fin N → ℝ} :
    x ∈ circleBox N ↔ ∀ i : Fin N, 0 ≤ x i ∧ x i < (N : ℝ) := by simp [circleBox_def, mem_Ico]

theorem measurableSet_circleBox (N : ℕ) : MeasurableSet (circleBox N) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

theorem volume_circleBox (N : ℕ) : volume (circleBox N) = ENNReal.ofReal ((N : ℝ) ^ N) := by
  rw [circleBox_def, volume_pi_pi]; simp [Real.volume_Ico]

/-- Partition function $Z_{N,\beta} = \int_{[0, N)^N} e^{-\beta H(x)}\,dx$. -/
def labeledPartitionFn (a β : ℝ) (N : ℕ) : ℝ :=
  ∫ x in circleBox N, Real.exp (-β * labeledEnergy a N x)

theorem labeledPartitionFn_def (a β : ℝ) (N : ℕ) :
    labeledPartitionFn a β N = ∫ x in circleBox N, Real.exp (-β * labeledEnergy a N x) := by rfl

/-- Positivity of the Gibbs normalizing integral $\int_S e^{-\beta E(x)}\,d\mu$ for continuous
$E$ on a measurable set $S \subseteq K$ with compact $K$ and $0 < \mu(S) < \infty$. -/
theorem setIntegral_exp_pos {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {E : α → ℝ} (hE : Continuous E)
    (β : ℝ) {S K : Set α} (hK : IsCompact K) (hSK : S ⊆ K) (hS_meas : MeasurableSet S)
    (hne : K.Nonempty) (hvol : 0 < μ S) (hfin : μ S ≠ ⊤) :
    0 < ∫ x in S, Real.exp (-β * E x) ∂μ := by
  have hcont : Continuous (fun x ↦ Real.exp (-β * E x)) :=
    Real.continuous_exp.comp (continuous_const.mul hE)
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMinOn hne (continuous_const.mul hE).continuousOn
  obtain ⟨x₁, _, hx₁⟩ := hK.exists_isMaxOn hne hcont.continuousOn
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simp [hfin.lt_top]⟩
  have hint : IntegrableOn (fun x ↦ Real.exp (-β * E x)) S μ :=
    Integrable.of_bound hcont.measurable.aestronglyMeasurable (Real.exp (-β * E x₁))
      (ae_restrict_of_forall_mem hS_meas fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hx₁ (hSK hx))
  have hle := setIntegral_mono_on (integrableOn_const hfin) hint hS_meas fun x hx ↦
    Real.exp_le_exp.mpr (hx₀ (hSK hx))
  rw [setIntegral_const, smul_eq_mul, measureReal_def] at hle
  exact lt_of_lt_of_le (mul_pos (ENNReal.toReal_pos hvol.ne' hfin) (Real.exp_pos _)) hle

/-- Probability measure property and integration formula for Gibbs densities
$Z^{-1} e^{-\beta E(x)}$ on $S$. -/
theorem gibbsLaw_prob_and_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {E : α → ℝ} (hE : Measurable E) (β Z : ℝ)
    (hZ : Z = ∫ x in S, Real.exp (-β * E x) ∂μ) (hZpos : 0 < Z)
    (hint : IntegrableOn (fun x ↦ Real.exp (-β * E x)) S μ) :
    IsProbabilityMeasure ((μ.restrict S).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-β * E x) / Z))) ∧
    ∀ f : α → ℝ, ∫ x, f x ∂((μ.restrict S).withDensity
        (fun x ↦ ENNReal.ofReal (Real.exp (-β * E x) / Z))) =
      Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ := by
  refine ⟨⟨?_⟩, fun f ↦ ?_⟩
  · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint.div_const Z) (ae_of_all _ fun _ ↦ by positivity),
      integral_div, ← hZ, div_self hZpos.ne', ENNReal.ofReal_one]
  · have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (-β * E x) / Z)) :=
      ((Real.measurable_exp.comp (measurable_const.mul hE)).div_const Z).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    calc ∫ x in S, (ENNReal.ofReal (Real.exp (-β * E x) / Z)).toReal • f x ∂μ
        = ∫ x in S, Z⁻¹ * (Real.exp (-β * E x) * f x) ∂μ :=
          integral_congr_ae (ae_of_all _ fun x ↦ by
            dsimp only
            rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, div_eq_inv_mul, mul_assoc])
      _ = Z⁻¹ * ∫ x in S, Real.exp (-β * E x) * f x ∂μ := integral_const_mul _ _

private lemma integrableOn_circleBox_exp {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ) :
    IntegrableOn (fun x : Fin N → ℝ ↦ Real.exp (-β * labeledEnergy a N x)) (circleBox N) :=
  ((Real.continuous_exp.comp (continuous_const.mul (continuous_labeledEnergy ha0 N))).continuousOn
    ).integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc) |>.mono_set
    (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)

theorem labeledPartitionFn_pos {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    0 < labeledPartitionFn a β N := by
  refine setIntegral_exp_pos (continuous_labeledEnergy ha0 N) β
    (isCompact_univ_pi fun _ ↦ isCompact_Icc) (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)
    (measurableSet_circleBox N) ⟨0, fun _ _ ↦ ⟨le_rfl, Nat.cast_nonneg N⟩⟩ ?_ ?_
  · rw [volume_circleBox, ENNReal.ofReal_pos]; positivity
  · rw [volume_circleBox]; exact ENNReal.ofReal_ne_top

/-- Labeled Gibbs probability measure on $[0, N)^N$. -/
def labeledEnsembleLaw (a β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (volume.restrict (circleBox N)).withDensity
    (fun x ↦ ENNReal.ofReal (Real.exp (-β * labeledEnergy a N x) / labeledPartitionFn a β N))

theorem labeledEnsembleLaw_def (a β : ℝ) (N : ℕ) :
    labeledEnsembleLaw a β N = (volume.restrict (circleBox N)).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-β * labeledEnergy a N x) / labeledPartitionFn a β N)) :=
  by rfl

theorem isProbabilityMeasure_labeledEnsembleLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) : IsProbabilityMeasure (labeledEnsembleLaw a β N) :=
  (gibbsLaw_prob_and_integral (measurable_labeledEnergy ha0 N) β (labeledPartitionFn a β N)
    (labeledPartitionFn_def a β N) (labeledPartitionFn_pos ha0 β hN)
    (integrableOn_circleBox_exp ha0 β N)).1

theorem integral_labeledEnsembleLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (f : (Fin N → ℝ) → ℝ) :
    ∫ x, f x ∂(labeledEnsembleLaw a β N) =
      (labeledPartitionFn a β N)⁻¹ *
        ∫ x in circleBox N, Real.exp (-β * labeledEnergy a N x) * f x :=
  (gibbsLaw_prob_and_integral (measurable_labeledEnergy ha0 N) β (labeledPartitionFn a β N)
    (labeledPartitionFn_def a β N) (labeledPartitionFn_pos ha0 β hN)
    (integrableOn_circleBox_exp ha0 β N)).2 f

private lemma measurable_labeledDensity {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ) :
    Measurable (fun x : Fin N → ℝ ↦
      ENNReal.ofReal (Real.exp (-β * labeledEnergy a N x) / labeledPartitionFn a β N)) :=
  ((Real.continuous_exp.comp (continuous_const.mul
    (continuous_labeledEnergy ha0 N))).div_const _).measurable.ennreal_ofReal

theorem labeledEnsembleLaw_map_perm {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ)
    (σ : Equiv.Perm (Fin N)) :
    (labeledEnsembleLaw a β N).map (fun x ↦ x ∘ σ) = labeledEnsembleLaw a β N := by
  let e : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) := MeasurableEquiv.arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
  have he_fn : (e : (Fin N → ℝ) → (Fin N → ℝ)) = fun x ↦ x ∘ σ := by ext x i; rfl
  have hmp : MeasurePreserving (fun x : Fin N → ℝ ↦ x ∘ σ) volume volume := by
    rw [← he_fn]
    exact volume_preserving_arrowCongr' σ.symm (MeasurableEquiv.refl ℝ)
      (MeasurePreserving.id volume)
  have hpre : (fun x : Fin N → ℝ ↦ x ∘ σ) ⁻¹' circleBox N = circleBox N := by
    ext x; simp only [mem_preimage, mem_circleBox, Function.comp_apply]
    exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  have he_map : (volume.restrict (circleBox N)).map e = volume.restrict (circleBox N) := by
    have hres := hmp.restrict_preimage (measurableSet_circleBox N)
    rw [hpre] at hres; rw [he_fn]; exact hres.map_eq
  let dens : (Fin N → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-β * labeledEnergy a N x) / labeledPartitionFn a β N)
  have hinv : dens ∘ e = dens := by ext x; dsimp [dens]; rw [he_fn, labeledEnergy_perm]
  calc (labeledEnsembleLaw a β N).map (fun x ↦ x ∘ σ)
      = ((volume.restrict (circleBox N)).withDensity (dens ∘ e)).map e := by
          rw [labeledEnsembleLaw_def, ← he_fn, hinv]
    _ = ((volume.restrict (circleBox N)).map e).withDensity dens :=
          Measure.map_withDensity_comp e.measurable (measurable_labeledDensity ha0 β N)
    _ = labeledEnsembleLaw a β N := by rw [he_map, labeledEnsembleLaw_def]

theorem labeledEnsembleLaw_map_wrapN_add {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    (labeledEnsembleLaw a β N).map (fun x i ↦ wrapN N (x i + t)) = labeledEnsembleLaw a β N := by
  let T : (Fin N → ℝ) → (Fin N → ℝ) := fun x i ↦ wrapN N (x i + t)
  have hT_meas : Measurable T := measurable_pi_iff.mpr fun i ↦
    (measurable_wrapN N).comp ((continuous_apply i).add continuous_const).measurable
  have hT_mp : MeasurePreserving T (volume.restrict (circleBox N))
      (volume.restrict (circleBox N)) := by
    let μ₀ : Fin N → Measure ℝ := fun _ ↦ volume.restrict (Ico 0 (N : ℝ))
    have hpi : volume.restrict (circleBox N) = Measure.pi μ₀ := by
      change (Measure.pi (fun _ : Fin N ↦ (volume : Measure ℝ))).restrict
        (Set.univ.pi fun _ ↦ Ico 0 (N : ℝ)) = _
      exact Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ))
        (fun _ ↦ Ico 0 (N : ℝ))
    rw [hpi]
    exact measurePreserving_pi μ₀ μ₀ fun _ ↦ measurePreserving_wrapN_add hN t
  let dens : (Fin N → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-β * labeledEnergy a N x) / labeledPartitionFn a β N)
  have hcomp : dens ∘ T = dens := by
    ext x; dsimp [dens, T]; rw [labeledEnergy_wrapN, labeledEnergy_add_const]
  calc (labeledEnsembleLaw a β N).map T
      = ((volume.restrict (circleBox N)).withDensity (dens ∘ T)).map T := by
          rw [labeledEnsembleLaw_def, hcomp]
    _ = ((volume.restrict (circleBox N)).map T).withDensity dens :=
          Measure.map_withDensity_comp hT_meas (measurable_labeledDensity ha0 β N)
    _ = labeledEnsembleLaw a β N := by rw [hT_mp.map_eq, labeledEnsembleLaw_def]

theorem ae_pairwise_ne_labeledEnsembleLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ) (N : ℕ) :
    ∀ᵐ x ∂(labeledEnsembleLaw a β N), Pairwise fun i j : Fin N ↦ x i ≠ x j := by
  rw [labeledEnsembleLaw_def, ae_withDensity_iff (measurable_labeledDensity ha0 β N)]
  have hae_vol : ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)),
      Pairwise fun i j : Fin N ↦ x i ≠ x j := by
    rw [ae_iff]
    let p : Fin N → (Fin N → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj
    have hsub : {x : Fin N → ℝ | ¬ Pairwise fun i j : Fin N ↦ x i ≠ x j} ⊆
        ⋃ (i : Fin N) (j : Fin N) (_ : i ≠ j), (LinearMap.ker (p i - p j) : Set (Fin N → ℝ)) := by
      intro x hx
      simp only [Pairwise, not_forall, not_not, mem_ofPred_eq] at hx
      obtain ⟨i, j, hij, heq⟩ := hx
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, by
        simp [p, LinearMap.mem_ker, heq]⟩⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      measure_iUnion_null fun hij ↦ Measure.addHaar_submodule volume _ fun htop ↦ ?_)
    have h0 : (Pi.single i (1 : ℝ) : Fin N → ℝ) ∈
        (LinearMap.ker (p i - p j) : Set (Fin N → ℝ)) := by rw [htop]; trivial
    simp [p, LinearMap.mem_ker, hij.symm] at h0
  filter_upwards [ae_restrict_of_ae hae_vol] with x hx _
  exact hx

/-! ### 3. Periodic Lift and Stationary Process $\mu_N$ -/

private noncomputable def periodicLiftRaw (N : ℕ) (x : Fin N → ℝ) : Measure ℝ :=
  ∑ i : Fin N, Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ))

private lemma isIntegerValued_periodicLiftRaw (N : ℕ) (x : Fin N → ℝ) :
    (periodicLiftRaw N x).IsIntegerValued :=
  Finset.isIntegerValued_sum Finset.univ fun _ _ ↦
    Measure.IsIntegerValued.sum fun _ ↦ Measure.isIntegerValued_dirac _

private lemma not_mem_Ioo_of_abs_gt {N : ℕ} (hN : 1 ≤ N) {x R : ℝ} (m M : ℤ)
    (hM : (|x| + R) / (N : ℝ) < (M : ℝ)) (hm : m ∉ (Finset.Icc (-M) M : Finset ℤ)) :
    x + (m : ℝ) * (N : ℝ) ∉ Ioo (-R) R := by
  have hNpos : (0 : ℝ) < N := by positivity
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
  rintro ⟨ha, hb⟩
  have hm_abs : |(m : ℝ)| * (N : ℝ) < |x| + R := by
    rw [← abs_of_pos hNpos, ← abs_mul]
    have h1 := abs_sub_abs_le_abs_sub ((m : ℝ) * (N : ℝ)) (-x)
    rw [abs_neg] at h1
    have h2 : |x + (m : ℝ) * (N : ℝ)| < R := abs_lt.mpr ⟨ha, hb⟩
    have h3 : |(m : ℝ) * (N : ℝ)| ≤ |x + (m : ℝ) * (N : ℝ)| + |x| := by
      simpa [sub_neg_eq_add, add_comm] using h1
    linarith
  have hm_lt : |(m : ℝ)| < (M : ℝ) := (lt_div_iff₀ hNpos).mpr hm_abs |>.trans hM
  rw [← Int.cast_abs] at hm_lt
  have habs : |m| < M := by exact_mod_cast hm_lt
  rcases hm with hlt | hgt <;> linarith [(abs_lt.mp habs).1, (abs_lt.mp habs).2]

private lemma periodicLiftRaw_Ioo_lt_top {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (a b : ℝ) :
    periodicLiftRaw N x (Ioo a b) < ⊤ := by
  let R : ℝ := max (|a| + 1) (|b| + 1)
  have hsub : Ioo a b ⊆ Ioo (-R) R := fun r ⟨h1, h2⟩ ↦
    ⟨by linarith [abs_nonneg a, le_abs_self (-a), neg_abs_le a, le_max_left (|a| + 1) (|b| + 1)],
      by linarith [le_abs_self b, le_max_right (|a| + 1) (|b| + 1)]⟩
  refine (measure_mono hsub).trans_lt ?_
  simp only [periodicLiftRaw, sum_apply]
  refine ENNReal.sum_lt_top.mpr fun i _ ↦ ?_
  rw [Measure.sum_apply _ measurableSet_Ioo]
  let M : ℤ := ⌈(|x i| + R) / (N : ℝ)⌉ + 1
  have hM : (|x i| + R) / (N : ℝ) < (M : ℝ) := by
    calc (|x i| + R) / (N : ℝ) ≤ (⌈(|x i| + R) / (N : ℝ)⌉ : ℝ) := Int.le_ceil _
      _ < (M : ℝ) := by dsimp [M]; push_cast; linarith
  rw [tsum_eq_sum (s := Finset.Icc (-M) M) fun m hm ↦ by
    simp [Measure.dirac_apply' _ measurableSet_Ioo, not_mem_Ioo_of_abs_gt hN m M hM hm]]
  exact ENNReal.sum_lt_top.mpr fun m _ ↦ (measure_mono (subset_univ _)).trans_lt (by simp)

private lemma isLocallyFiniteMeasure_periodicLiftRaw {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    IsLocallyFiniteMeasure (periodicLiftRaw N x) :=
  ⟨fun r ↦ ⟨Ioo (r - 1) (r + 1), Ioo_mem_nhds (by linarith) (by linarith),
    periodicLiftRaw_Ioo_lt_top hN x (r - 1) (r + 1)⟩⟩

/-- Periodic counting-measure lift of `x : Fin N → ℝ` on $\mathbb{R}$. -/
def periodicLift (N : ℕ) (x : Fin N → ℝ) : CountingMeasure ℝ :=
  CountingMeasure.ofMeasure
    (∑ i : Fin N, Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ)))

theorem periodicLift_def (N : ℕ) (x : Fin N → ℝ) :
    periodicLift N x = CountingMeasure.ofMeasure
      (∑ i : Fin N, Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ))) := by rfl

theorem periodicLift_toMeasure {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    (periodicLift N x : Measure ℝ) =
      ∑ i : Fin N, Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ)) := by
  have : IsLocallyFiniteMeasure
      (∑ i : Fin N, Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ))) :=
    isLocallyFiniteMeasure_periodicLiftRaw hN x
  exact CountingMeasure.toMeasure_ofMeasure_of_isIntegerValued
    (isIntegerValued_periodicLiftRaw N x)

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add_measure
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    {s : Finset ι} {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      integral_add_measure (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_measure fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_periodicLift_eq_finset {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ)
    (f : CompactlySupportedContinuousMap ℝ ℝ) {R : ℝ}
    (hsupp : ∀ r : ℝ, r ∉ Ioo (-R) R → f r = 0) (M : ℤ)
    (hM : ∀ i : Fin N, ∀ m : ℤ, x i + (m : ℝ) * (N : ℝ) ∈ Ioo (-R) R →
      m ∈ (Finset.Icc (-M) M : Finset ℤ)) :
    ∫ y, f y ∂(periodicLift N x : Measure ℝ) =
      ∑ i : Fin N, ∑ m ∈ (Finset.Icc (-M) M : Finset ℤ), f (x i + (m : ℝ) * (N : ℝ)) := by
  classical
  have hres : (periodicLift N x : Measure ℝ).restrict (Ioo (-R) R) =
      ∑ i : Fin N, ∑ m ∈ (Finset.Icc (-M) M : Finset ℤ),
        (Measure.dirac (x i + (m : ℝ) * (N : ℝ))).restrict (Ioo (-R) R) := by
    ext A hA
    rw [Measure.restrict_apply hA, periodicLift_toMeasure hN]
    simp only [sum_apply, Measure.restrict_apply hA,
      Measure.sum_apply _ (hA.inter measurableSet_Ioo)]
    refine Finset.sum_congr rfl fun i _ ↦ tsum_eq_sum fun m hm ↦ ?_
    rw [Measure.dirac_apply' _ (hA.inter measurableSet_Ioo), Set.indicator_apply]
    split_ifs with h
    · exact (hm (hM i m h.2)).elim
    · rfl
  have hint_dirac : ∀ p : ℝ, Integrable (f : ℝ → ℝ) ((Measure.dirac p).restrict (Ioo (-R) R)) :=
    fun p ↦ (f.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-R) R) hsupp,
    hres, integral_finset_sum_measure (fun i _ ↦ integrable_finset_sum_measure fun m _ ↦
      hint_dirac _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finset_sum_measure fun m _ ↦ hint_dirac _]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-R) R) hsupp, integral_dirac]

theorem continuous_periodicLift {N : ℕ} (hN : 1 ≤ N) :
    Continuous (periodicLift N) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, CountingMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  obtain ⟨R₀, hR₀⟩ := f.hasCompactSupport.isBounded.subset_ball (0 : ℝ)
  set R : ℝ := max R₀ 1
  have hsupp : ∀ r : ℝ, r ∉ Ioo (-R) R → f r = 0 := fun r hr ↦ by
    apply image_eq_zero_of_notMem_tsupport; intro hmem
    have hball := hR₀ hmem
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hball
    exact hr ⟨by linarith [le_max_left R₀ 1], by linarith [le_max_left R₀ 1]⟩
  let B : Set (Fin N → ℝ) := ⋂ i : Fin N, {x | |x i - x₀ i| < 1}
  have hB_open : IsOpen B := isOpen_iInter_of_finite fun i ↦
    isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hx₀B : x₀ ∈ B := mem_iInter.mpr fun i ↦ by simp
  set K₀ : ℝ := R + 1 + ∑ i : Fin N, |x₀ i|
  set M : ℤ := ⌈K₀ / (N : ℝ)⌉ + 1
  have hNpos : (0 : ℝ) < N := by positivity
  have hM : ∀ x ∈ B, ∀ i : Fin N, ∀ m : ℤ, x i + (m : ℝ) * (N : ℝ) ∈ Ioo (-R) R →
      m ∈ (Finset.Icc (-M) M : Finset ℤ) := by
    intro x hx i m hm; by_contra hm_not
    have hxi_bd : |x i| ≤ 1 + ∑ j : Fin N, |x₀ j| := by
      have h1 : |x i - x₀ i| < 1 := mem_iInter.mp hx i
      have h2 : |x₀ i| ≤ ∑ j : Fin N, |x₀ j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (x₀ j)) (Finset.mem_univ i)
      linarith [abs_sub_abs_le_abs_sub (x i) (x₀ i)]
    have hM_lt : (|x i| + R) / (N : ℝ) < (M : ℝ) := by
      calc (|x i| + R) / (N : ℝ) ≤ K₀ / (N : ℝ) := by gcongr; linarith
        _ ≤ (⌈K₀ / (N : ℝ)⌉ : ℝ) := Int.le_ceil _
        _ < (M : ℝ) := by dsimp [M]; push_cast; linarith
    exact not_mem_Ioo_of_abs_gt hN m M hM_lt hm_not hm
  have hcont_fin : Continuous (fun x : Fin N → ℝ ↦
      ∑ i : Fin N, ∑ m ∈ (Finset.Icc (-M) M : Finset ℤ), f (x i + (m : ℝ) * (N : ℝ))) :=
    continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun m _ ↦
      f.continuous.comp ((continuous_apply i).add continuous_const)
  rw [integral_periodicLift_eq_finset hN x₀ f hsupp M (hM x₀ hx₀B)]
  refine (hcont_fin.continuousAt (x := x₀)).tendsto.congr' ?_
  filter_upwards [hB_open.mem_nhds hx₀B] with x hx
  exact (integral_periodicLift_eq_finset hN x f hsupp M (hM x hx)).symm

@[fun_prop]
theorem measurable_periodicLift {N : ℕ} (hN : 1 ≤ N) : Measurable (periodicLift N) :=
  (continuous_periodicLift hN).measurable

theorem periodicLift_add_const_toMeasure {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (t : ℝ) :
    (periodicLift N (fun i ↦ x i + t) : Measure ℝ) =
      (periodicLift N x : Measure ℝ).map (· + t) := by
  classical
  ext A hA
  rw [Measure.map_apply (measurable_add_const t) hA, periodicLift_toMeasure hN,
    periodicLift_toMeasure hN]
  simp only [sum_apply, Measure.sum_apply _ hA, Measure.sum_apply _ (measurable_add_const t hA),
    Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (measurable_add_const t hA)]
  refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun m ↦ ?_
  simp only [Set.indicator_apply, Pi.one_apply, mem_preimage, add_right_comm]

theorem periodicLift_add_const {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (t : ℝ) :
    periodicLift N (fun i ↦ x i + t) = CountingMeasure.shift t (periodicLift N x) := by
  apply CountingMeasure.toMeasure_injective
  rw [periodicLift_add_const_toMeasure hN, CountingMeasure.toMeasure_shift]

theorem periodicLift_add_intCast {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) (m : Fin N → ℤ) :
    periodicLift N (fun i ↦ x i + (m i : ℝ) * (N : ℝ)) = periodicLift N x := by
  apply CountingMeasure.toMeasure_injective
  ext A hA
  rw [periodicLift_toMeasure hN, periodicLift_toMeasure hN]
  simp only [sum_apply, Measure.sum_apply _ hA]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (Equiv.addRight (-(m i))).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  dsimp only [Equiv.coe_addRight]
  rw [show x i + (m i : ℝ) * (N : ℝ) + ((k + -(m i) : ℤ) : ℝ) * (N : ℝ) =
    x i + (k : ℝ) * (N : ℝ) by push_cast; ring]

theorem periodicLift_wrapN {N : ℕ} (hN : 1 ≤ N) (x : Fin N → ℝ) :
    periodicLift N (fun i ↦ wrapN N (x i)) = periodicLift N x := by
  have hx : x = fun i ↦ wrapN N (x i) + (⌊x i / (N : ℝ)⌋ : ℝ) * (N : ℝ) := by
    ext i; rw [wrapN_def]; ring
  calc periodicLift N (fun i ↦ wrapN N (x i))
      = periodicLift N (fun i ↦ wrapN N (x i) + (⌊x i / (N : ℝ)⌋ : ℝ) * (N : ℝ)) :=
          (periodicLift_add_intCast hN _ _).symm
    _ = periodicLift N x := by rw [← hx]

theorem periodicLift_perm (N : ℕ) (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    periodicLift N (x ∘ σ) = periodicLift N x := by
  simp only [periodicLift_def]
  congr 1
  exact Equiv.sum_comp σ (fun i ↦ Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ)))

theorem periodicLift_measure_Ico {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ} (hx : x ∈ circleBox N) :
    (periodicLift N x : Measure ℝ) (Ico 0 (N : ℝ)) = (N : ℝ≥0∞) := by
  rw [periodicLift_toMeasure hN, sum_apply]
  have hterm : ∀ i : Fin N,
      (Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ))) (Ico 0 (N : ℝ)) = 1 := by
    intro i
    rw [Measure.sum_apply _ measurableSet_Ico, tsum_eq_single (0 : ℤ)]
    · have hxi := mem_circleBox.mp hx i
      simp [Measure.dirac_apply' _ measurableSet_Ico, hxi.1, hxi.2]
    · intro m hm
      have hxi := mem_circleBox.mp hx i
      have hnot : x i + (m : ℝ) * (N : ℝ) ∉ Ico 0 (N : ℝ) := by
        rintro ⟨h1, h2⟩
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        · have : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith
      simp [Measure.dirac_apply' _ measurableSet_Ico, hnot]
  simp [hterm]

theorem periodicLift_countNat_Ico {N : ℕ} (hN : 1 ≤ N) {x : Fin N → ℝ} (hx : x ∈ circleBox N) :
    (periodicLift N x).countNat (Ico 0 (N : ℝ)) = N := by
  have hcast : ((periodicLift N x).countNat (Ico 0 (N : ℝ)) : ℝ≥0∞) = (N : ℝ≥0∞) := by
    rw [CountingMeasure.natCast_countNat_eq_measure measurableSet_Ico
      (by rw [periodicLift_measure_Ico hN hx]; exact ENNReal.natCast_lt_top N)]
    exact periodicLift_measure_Ico hN hx
  exact_mod_cast hcast

/-- Law $\mu_N$ of the periodic point process in `CountingMeasure ℝ`. -/
def periodicEnsembleLaw (a β : ℝ) (N : ℕ) : Measure (CountingMeasure ℝ) :=
  (labeledEnsembleLaw a β N).map (periodicLift N)

theorem periodicEnsembleLaw_def (a β : ℝ) (N : ℕ) :
    periodicEnsembleLaw a β N = (labeledEnsembleLaw a β N).map (periodicLift N) := by rfl

theorem isProbabilityMeasure_periodicEnsembleLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) : IsProbabilityMeasure (periodicEnsembleLaw a β N) := by
  have := isProbabilityMeasure_labeledEnsembleLaw ha0 β hN
  rw [periodicEnsembleLaw_def]; infer_instance

theorem isStationaryMeasureLaw_periodicEnsembleLaw {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    ProbabilityTheory.IsStationaryMeasureLaw
      ((periodicEnsembleLaw a β N).map CountingMeasure.toMeasure) := by
  rw [ProbabilityTheory.isStationaryMeasureLaw_iff]
  intro t
  have hm_lift : Measurable (periodicLift N) := measurable_periodicLift hN
  have hm_to : Measurable (CountingMeasure.toMeasure : CountingMeasure ℝ → Measure ℝ) :=
    CountingMeasure.measurable_toMeasure
  have hm_shift : Measurable (Measure.shift t : Measure ℝ → Measure ℝ) :=
    Measure.measurable_shift t
  have hwrap : Measurable (fun x : Fin N → ℝ ↦ fun i ↦ wrapN N (x i + (-t))) :=
    measurable_pi_iff.mpr fun i ↦
      (measurable_wrapN N).comp ((continuous_apply i).add continuous_const).measurable
  rw [periodicEnsembleLaw_def, Measure.map_map hm_to hm_lift,
    Measure.map_map hm_shift (hm_to.comp hm_lift)]
  have hcomp : (fun x : Fin N → ℝ ↦ Measure.shift t (periodicLift N x : Measure ℝ)) =
      fun x : Fin N → ℝ ↦ (periodicLift N (fun i ↦ wrapN N (x i + (-t))) : Measure ℝ) := by
    ext x
    rw [Measure.shift_def]
    simp_rw [sub_eq_add_neg]
    rw [← periodicLift_add_const_toMeasure hN x (-t),
      congrArg (CountingMeasure.toMeasure : CountingMeasure ℝ → Measure ℝ)
        (periodicLift_wrapN hN (fun i ↦ x i + (-t)))]
  calc (labeledEnsembleLaw a β N).map (fun x ↦ Measure.shift t (periodicLift N x : Measure ℝ))
      = (labeledEnsembleLaw a β N).map (fun x ↦
          (periodicLift N (fun i ↦ wrapN N (x i + (-t))) : Measure ℝ)) := by rw [hcomp]
    _ = ((labeledEnsembleLaw a β N).map (fun x i ↦ wrapN N (x i + (-t)))).map
          (CountingMeasure.toMeasure ∘ periodicLift N) :=
          (Measure.map_map (hm_to.comp hm_lift) hwrap).symm
    _ = (labeledEnsembleLaw a β N).map (CountingMeasure.toMeasure ∘ periodicLift N) := by
          rw [labeledEnsembleLaw_map_wrapN_add ha0 β hN (-t)]

theorem bind_periodicEnsembleLaw_eq_volume {a : ℝ} (ha0 : 0 < a) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) :
    (periodicEnsembleLaw a β N).bind CountingMeasure.toMeasure = volume := by
  let Q : Measure (Measure ℝ) := (periodicEnsembleLaw a β N).map CountingMeasure.toMeasure
  have := isProbabilityMeasure_labeledEnsembleLaw ha0 β hN
  have := isProbabilityMeasure_periodicEnsembleLaw ha0 β hN
  have : IsProbabilityMeasure Q := inferInstance
  have hstat : ProbabilityTheory.IsStationaryRandomMeasure Q id :=
    ProbabilityTheory.isStationaryRandomMeasure_id_iff.mpr
      (isStationaryMeasureLaw_periodicEnsembleLaw ha0 β hN)
  have hbind_eq : (periodicEnsembleLaw a β N).bind CountingMeasure.toMeasure = Q.bind id := by
    dsimp [Q]
    rw [Measure.bind_map CountingMeasure.measurable_toMeasure.aemeasurable
      measurable_id.aemeasurable]; rfl
  have hae_box : ∀ᵐ x ∂(labeledEnsembleLaw a β N), x ∈ circleBox N := by
    rw [labeledEnsembleLaw_def, ae_withDensity_iff (measurable_labeledDensity ha0 β N)]
    filter_upwards [ae_restrict_mem (measurableSet_circleBox N)] with x hx _; exact hx
  have hbind_apply : ∀ {s : Set ℝ}, MeasurableSet s →
      (Q.bind id) s = ∫⁻ x, (periodicLift N x : Measure ℝ) s ∂(labeledEnsembleLaw a β N) := by
    intro s hs
    rw [← hbind_eq, periodicEnsembleLaw_def,
      Measure.bind_apply hs CountingMeasure.measurable_toMeasure.aemeasurable]
    exact lintegral_map ((Measure.measurable_coe hs).comp CountingMeasure.measurable_toMeasure)
      (measurable_periodicLift hN)
  have hfin : IsFiniteMeasureOnCompacts (Q.bind id) := by
    refine ⟨fun K hK ↦ ?_⟩
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : ℝ)
    set R : ℝ := max R₀ 1
    have hK_sub : K ⊆ Ioo (-R) R := fun r hr ↦ by
      have h1 := hR₀ hr
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at h1
      exact ⟨by linarith [le_max_left R₀ 1], by linarith [le_max_left R₀ 1]⟩
    refine (measure_mono hK_sub).trans_lt ?_
    rw [hbind_apply measurableSet_Ioo]
    set M : ℤ := ⌈((N : ℝ) + R) / (N : ℝ)⌉ + 1
    have hbd : ∀ᵐ x ∂(labeledEnsembleLaw a β N),
        (periodicLift N x : Measure ℝ) (Ioo (-R) R) ≤
          (N : ℝ≥0∞) * (((Finset.Icc (-M) M : Finset ℤ).card : ℕ) : ℝ≥0∞) := by
      filter_upwards [hae_box] with x hx
      rw [periodicLift_toMeasure hN, sum_apply]
      calc ∑ i : Fin N, (Measure.sum fun m : ℤ ↦ Measure.dirac (x i + (m : ℝ) * (N : ℝ)))
            (Ioo (-R) R)
          ≤ ∑ i : Fin N, (((Finset.Icc (-M) M : Finset ℤ).card : ℕ) : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hxi := mem_circleBox.mp hx i
            have hM : (|x i| + R) / (N : ℝ) < (M : ℝ) := by
              have hNpos : (0 : ℝ) < N := by positivity
              have hxi_abs : |x i| ≤ (N : ℝ) := abs_le.mpr ⟨by linarith [hxi.1], hxi.2.le⟩
              calc (|x i| + R) / (N : ℝ) ≤ ((N : ℝ) + R) / (N : ℝ) := by gcongr
                _ ≤ (⌈((N : ℝ) + R) / (N : ℝ)⌉ : ℝ) := Int.le_ceil _
                _ < (M : ℝ) := by dsimp [M]; push_cast; linarith
            rw [Measure.sum_apply _ measurableSet_Ioo, tsum_eq_sum (s := Finset.Icc (-M) M)
              fun m hm ↦ by simp [Measure.dirac_apply' _ measurableSet_Ioo,
                not_mem_Ioo_of_abs_gt hN m M hM hm]]
            calc ∑ m ∈ Finset.Icc (-M) M, Measure.dirac (x i + (m : ℝ) * (N : ℝ)) (Ioo (-R) R)
                ≤ ∑ _m ∈ Finset.Icc (-M) M, (1 : ℝ≥0∞) := Finset.sum_le_sum fun _ _ ↦ by
                    rw [Measure.dirac_apply' _ measurableSet_Ioo]
                    exact Set.indicator_le_self _ _ _
              _ = (((Finset.Icc (-M) M : Finset ℤ).card : ℕ) : ℝ≥0∞) := by simp
        _ = (N : ℝ≥0∞) * (((Finset.Icc (-M) M : Finset ℤ).card : ℕ) : ℝ≥0∞) := by simp
    refine (lintegral_mono_ae hbd).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top N) (ENNReal.natCast_lt_top _)
  have hB0 : 0 < volume (Ico (0 : ℝ) (N : ℝ)) := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_pos]; positivity
  have hBtop : volume (Ico (0 : ℝ) (N : ℝ)) ≠ ⊤ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hmain := hstat.bind_eq_div_smul volume hB0 hBtop
  have hQIco : (Q.bind id) (Ico (0 : ℝ) (N : ℝ)) = (N : ℝ≥0∞) := by
    rw [hbind_apply measurableSet_Ico]
    have hae : (fun x : Fin N → ℝ ↦ (periodicLift N x : Measure ℝ) (Ico 0 (N : ℝ))) =ᵐ[
        labeledEnsembleLaw a β N] fun _ ↦ (N : ℝ≥0∞) := by
      filter_upwards [hae_box] with x hx; exact periodicLift_measure_Ico hN hx
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  have hvolIco : volume (Ico (0 : ℝ) (N : ℝ)) = (N : ℝ≥0∞) := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_natCast]
  rw [hQIco, hvolIco,
    ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top N),
    one_smul] at hmain
  rw [hbind_eq, hmain]

end Papers.arxiv_2609_28503
