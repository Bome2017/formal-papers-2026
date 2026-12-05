module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import Papers.arxiv_2610_26146.HadamardTriple1D
public import Papers.arxiv_2610_26146.BeurlingDensity

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier

/-!
# Fourier Translation Selection, Recurrent Enumerations, and Digit Normalization

Fourier lower-bound selection for positive Hadamard multipliers, recurrent enumerations, normalized
frequency digit sets in $\{0, \dots, q - 2\}$, and stage-frequency Fourier bounds for
one-dimensional self-similar spectral measures under standard Lean axioms:

1. **Positive multipliers and recurrent enumerations**: positive multiplier set $\mathcal{T}_+$
   (`hadamardMultipliersPos`), recurrent enumerations (`IsRecurrentEnumeration`), and existence of
   recurrent enumerations for nonempty countable sets and for $\mathcal{T}_+$
   (`exists_isRecurrentEnumeration`, `exists_recurrentEnumeration_hadamardMultipliersPos`).
2. **Uniform two-translation Fourier selection**: for any Hadamard triple $(q, D, L)$ with
   $2 \le \#D < q$ and $t \in \mathcal{T}_+$, uniform existence of two integer translations below
   $q^N$ keeping $|\widehat{\mu_{q,D}}(x + t u_j)| \ge 2\varepsilon$ across $x \in [0, t]$
   (`exists_two_translations_fourierTransform_ge`), together with its perturbation-stable selection
   map $\eta_t$ vanishing on the first branch near the origin
   (`exists_perturbed_translation_selection`).
3. **Frequency digit normalization and stage-frequency estimates**: normalized Hadamard partner
   $L' \subseteq \{0, \dots, q - 2\}$ containing $0$ with identical multiplier set
   (`exists_normalized_hadamardTriple1D`), strictly increasing digit map bridge
   (`exists_normalizedDigitMap_of_isHadamardTriple1D`,
   `digitSumFinset_eq_image_fullDigitFinset`), and perturbed Fourier lower bounds for
   $\psi_n^{(t)}(J, i)$ (`psiFreq`, `norm_fourierTransform_psiFreq_ge`,
   `psiFreq_zero_of_le_delta`, `exists_pow_shift_fourierTransform_ge_sq`).

## Main declarations

* `Papers.«arxiv-2610.26146».hadamardMultipliersPos`,
  `Papers.«arxiv-2610.26146».IsRecurrentEnumeration`,
  `Papers.«arxiv-2610.26146».exists_isRecurrentEnumeration`,
  `Papers.«arxiv-2610.26146».exists_recurrentEnumeration_hadamardMultipliersPos`,
  `Papers.«arxiv-2610.26146».exists_two_translations_fourierTransform_ge`,
  `Papers.«arxiv-2610.26146».exists_perturbed_translation_selection`,
  `Papers.«arxiv-2610.26146».exists_normalized_hadamardTriple1D`,
  `Papers.«arxiv-2610.26146».exists_normalizedDigitMap_of_isHadamardTriple1D`,
  `Papers.«arxiv-2610.26146».digitSumFinset_eq_image_fullDigitFinset`,
  `Papers.«arxiv-2610.26146».psiFreq`,
  `Papers.«arxiv-2610.26146».norm_fourierTransform_psiFreq_ge`,
  `Papers.«arxiv-2610.26146».psiFreq_zero_of_le_delta`,
  `Papers.«arxiv-2610.26146».exists_pow_shift_fourierTransform_ge_sq`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 2, Lemma 2.4 (`\label{thm2.4}`, lines 387–397):
    `exists_two_translations_fourierTransform_ge`.
  * Section 2, Definition 2.1 (`\label{de2.1}`, lines 404–411):
    `hadamardMultipliersPos`, `IsRecurrentEnumeration`, `exists_isRecurrentEnumeration`,
    `exists_recurrentEnumeration_hadamardMultipliersPos`.
  * Section 2, Lemma 2.5 (`\label{thm2.5}`, lines 416–471):
    `exists_perturbed_translation_selection`.
  * Section 3, Lemma 3.1 (`\label{thm3.1}`, lines 485–530):
    `exists_normalized_hadamardTriple1D`, `exists_normalizedDigitMap_of_isHadamardTriple1D`,
    `digitSumFinset_eq_image_fullDigitFinset`.
  * Section 3, Lemma 3.2 (`\label{thm3.2}`, lines 534–586):
    `psiFreq`, `psiFreq_mod_pow`, `norm_fourierTransform_psiFreq_ge`,
    `psiFreq_zero_of_le_delta`, `exists_pow_shift_fourierTransform_ge_sq`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2610_26146

/-! ### 1. Positive Hadamard Multipliers and Recurrent Enumerations -/

/-- Set of positive Hadamard multipliers
$\mathcal{T}_+ = \{t \in \mathbb{N} : 0 < t \text{ and } t \in \mathcal{T}\}$. -/
def hadamardMultipliersPos (q : ℕ) (D L : Finset ℤ) : Set ℕ :=
  {t : ℕ | 0 < t ∧ (t : ℤ) ∈ hadamardMultipliers q D L}

lemma hadamardMultipliersPos_def (q : ℕ) (D L : Finset ℤ) :
    hadamardMultipliersPos q D L = {t : ℕ | 0 < t ∧ (t : ℤ) ∈ hadamardMultipliers q D L} := rfl

@[simp, grind =] lemma mem_hadamardMultipliersPos_iff {q : ℕ} {D L : Finset ℤ} {t : ℕ} :
    t ∈ hadamardMultipliersPos q D L ↔ 0 < t ∧ (t : ℤ) ∈ hadamardMultipliers q D L := Iff.rfl

/-- $1$ belongs to $\mathcal{T}_+$ whenever $(q, D, L)$ is a one-dimensional Hadamard triple. -/
theorem one_mem_hadamardMultipliersPos {q : ℕ} {D L : Finset ℤ} (h : IsHadamardTriple1D q D L) :
    1 ∈ hadamardMultipliersPos q D L :=
  ⟨Nat.one_pos, by simpa using one_mem_hadamardMultipliers h⟩

/-- A sequence $a : \mathbb{N} \to \alpha$ is a recurrent enumeration of $A \subseteq \alpha$ if
every term belongs to $A$ and every element of $A$ appears infinitely many times. -/
def IsRecurrentEnumeration {α : Type*} (A : Set α) (a : ℕ → α) : Prop :=
  (∀ k : ℕ, a k ∈ A) ∧ ∀ x ∈ A, {k : ℕ | a k = x}.Infinite

lemma isRecurrentEnumeration_def {α : Type*} (A : Set α) (a : ℕ → α) :
    IsRecurrentEnumeration A a =
      ((∀ k : ℕ, a k ∈ A) ∧ ∀ x ∈ A, {k : ℕ | a k = x}.Infinite) := rfl

@[simp, grind =] lemma isRecurrentEnumeration_iff {α : Type*} {A : Set α} {a : ℕ → α} :
    IsRecurrentEnumeration A a ↔
      (∀ k : ℕ, a k ∈ A) ∧ ∀ x ∈ A, {k : ℕ | a k = x}.Infinite := Iff.rfl

/-- Every nonempty countable set admits a recurrent enumeration. -/
theorem exists_isRecurrentEnumeration {α : Type*} {A : Set α} (hA : A.Nonempty)
    (hcount : A.Countable) : ∃ a : ℕ → α, IsRecurrentEnumeration A a := by
  obtain ⟨f, rfl⟩ := hcount.exists_eq_range hA
  refine ⟨fun k ↦ f (Nat.unpair k).1, fun k ↦ ⟨(Nat.unpair k).1, rfl⟩, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ ↦ Nat.pair m j)
    (fun j₁ j₂ h ↦ by simpa [Nat.unpair_pair] using congrArg Nat.unpair h)
    (fun j ↦ by simp [Nat.unpair_pair])

/-- For every one-dimensional Hadamard triple $(q, D, L)$, the positive multiplier set
$\mathcal{T}_+$ admits a recurrent enumeration. -/
theorem exists_recurrentEnumeration_hadamardMultipliersPos {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) :
    ∃ a : ℕ → ℕ, IsRecurrentEnumeration (hadamardMultipliersPos q D L) a :=
  exists_isRecurrentEnumeration ⟨1, one_mem_hadamardMultipliersPos h⟩ (Set.to_countable _)

/-! ### 2. Uniform Two-Translation Fourier Selection -/

private lemma nat_lt_pow_of_two_le {q : ℕ} (hq : 2 ≤ q) : ∀ n : ℕ, n < q ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_lt_pow_of_two_le hq n
    have hp : 1 ≤ q ^ n := Nat.one_le_pow n q (by omega)
    calc n + 1 ≤ q ^ n := ih
      _ < q ^ n * 2 := by omega
      _ ≤ q ^ n * q := Nat.mul_le_mul_left (q ^ n) hq
      _ = q ^ (n + 1) := (pow_succ q n).symm

private def iterCenterFinset (q : ℕ) (D : Finset ℤ) : ℕ → Finset ℝ
  | 0 => {0}
  | k + 1 => D.biUnion fun d ↦ (iterCenterFinset q D k).image fun c ↦ (c + (d : ℝ)) / (q : ℝ)

private lemma card_iterCenterFinset_le (q : ℕ) (D : Finset ℤ) :
    ∀ k : ℕ, (iterCenterFinset q D k).card ≤ D.card ^ k
  | 0 => by simp [iterCenterFinset]
  | k + 1 => by
    classical
    rw [iterCenterFinset]
    refine Finset.card_biUnion_le.trans ?_
    have hle : ∀ d ∈ D,
        ((iterCenterFinset q D k).image fun c ↦ (c + (d : ℝ)) / (q : ℝ)).card ≤ D.card ^ k :=
      fun _ _ ↦ Finset.card_image_le.trans (card_iterCenterFinset_le q D k)
    exact (Finset.sum_le_sum hle).trans_eq (by rw [Finset.sum_const, smul_eq_mul, pow_succ'])

/-- Non-vanishing of $\widehat{\mu_{q,D}}(t b)$ at some positive integer $b \ge 1$ when
$\#D < q$, proved by wrapping $\mu_{q,D}$ onto $\mathrm{AddCircle}(t^{-1})$ and comparing
Haar measure with the iterated self-similar ball covering. -/
private lemma exists_pos_nat_fourierTransform_mul_ne_zero {q : ℕ} (hq : 2 ≤ q) {D : Finset ℤ}
    (hD : D.Nonempty) (hmq : D.card < q) {t : ℕ} (ht : 0 < t) :
    ∃ b : ℕ, 1 ≤ b ∧ fourierTransform (selfSimilarMeasure q D) ((t : ℝ) * (b : ℝ)) ≠ 0 := by
  classical
  by_contra hnone
  push Not at hnone
  let μ := selfSimilarMeasure q D
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_selfSimilarMeasure hq hD
  have hzero_int : ∀ n : ℤ, n ≠ 0 → fourierTransform μ ((t : ℝ) * (n : ℝ)) = 0 := by
    intro n hn
    rcases lt_trichotomy n 0 with hlt | rfl | hgt
    · let b : ℕ := (-n).toNat
      have hnb : n = -(b : ℤ) := by omega
      rw [hnb, Int.cast_neg, Int.cast_natCast, mul_neg, fourierTransform_neg,
        hnone b (by omega), star_zero]
    · exact (hn rfl).elim
    · let b : ℕ := n.toNat
      have hnb : n = (b : ℤ) := by omega
      rw [hnb, Int.cast_natCast]
      exact hnone b (by omega)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let T : ℝ := (t : ℝ)⁻¹
  have hT_pos : 0 < T := inv_pos.mpr ht_pos
  let _ : Fact (0 < T) := ⟨hT_pos⟩
  let π : ℝ → AddCircle T := QuotientAddGroup.mk
  have hπ_cont : Continuous π := continuous_quotient_mk'
  let ν : ProbabilityMeasure (AddCircle T) :=
    ⟨μ.map π, ⟨by rw [Measure.map_apply hπ_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩
  have hν_eq : (ν : Measure (AddCircle T)) = AddCircle.haarAddCircle := by
    have hmom : ∀ n : ℤ, n ≠ 0 → ∫ z, fourier n z ∂(ν : Measure (AddCircle T)) = 0 := by
      intro n hn
      change ∫ z, fourier n z ∂(μ.map π) = 0
      rw [integral_map hπ_cont.measurable.aemeasurable (fourier n).continuous.aestronglyMeasurable]
      let ξ : ℝ := (t : ℝ) * ((-n : ℤ) : ℝ)
      have hfun : (fun y : ℝ ↦ fourier n (π y)) =
          fun y : ℝ ↦ Complex.exp (-(2 * Real.pi * Complex.I * (ξ : ℂ) * (y : ℂ))) :=
        funext fun y ↦ by
          change fourier n (y : AddCircle T) = _
          rw [fourier_coe_apply]; congr 1; dsimp [T, ξ]; push_cast; field_simp [ht_pos.ne']
      rw [hfun]
      change fourierTransform μ ξ = 0
      exact hzero_int (-n) (neg_ne_zero.mpr hn)
    have htend : Tendsto (fun _ : ℕ ↦ ν) atTop (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) :=
      (MeasureTheory.ProbabilityMeasure.tendsto_haarAddCircle_iff
        (L := atTop) (μs := fun _ : ℕ ↦ ν)).mpr fun n hn ↦ by
          simp only [hmom n hn]; exact tendsto_const_nhds
    have hpm : ν = AddCircle.haarAddCircle.toProbabilityMeasure :=
      tendsto_nhds_unique tendsto_const_nhds htend
    exact congrArg (fun ρ : ProbabilityMeasure (AddCircle T) ↦ (ρ : Measure (AddCircle T))) hpm
  obtain ⟨R₀, hR₀⟩ := (isCompact_support_selfSimilarMeasure hq hD).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hsupp_R : μ.support ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let K : ℕ → Set ℝ := fun k ↦
    ⋃ c ∈ iterCenterFinset q D k, Metric.closedBall c (R / (q : ℝ) ^ k)
  have hK_closed : ∀ k : ℕ, IsClosed (K k) := fun k ↦
    (iterCenterFinset q D k).finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall
  have hK_compl_zero : ∀ k : ℕ, μ (K k)ᶜ = 0 := by
    intro k
    induction k with
    | zero =>
      have hK0 : K 0 = Metric.closedBall 0 R := by simp [K, iterCenterFinset]
      rw [hK0]
      exact measure_mono_null (Set.compl_subset_compl.mpr hsupp_R)
        (ae_iff.mp (Measure.support_mem_ae (μ := μ)))
    | succ k ih =>
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      rw [selfSimilarMeasure_apply_eq hq hD (hK_closed (k + 1)).measurableSet.compl]
      have hterm : ∀ d ∈ D, μ ((fun x : ℝ ↦ (q : ℝ) * x - (d : ℝ)) '' (K (k + 1))ᶜ) = 0 := by
        intro d hd
        refine measure_mono_null ?_ ih
        rintro y ⟨x, hx, rfl⟩ hy
        apply hx
        simp only [K, Set.mem_iUnion] at hy ⊢
        obtain ⟨c, hc, hy_ball⟩ := hy
        refine ⟨(c + (d : ℝ)) / (q : ℝ),
          Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq] at hy_ball ⊢
        have hrel : x - (c + (d : ℝ)) / (q : ℝ) = ((q : ℝ) * x - (d : ℝ) - c) / (q : ℝ) := by
          field_simp [hq_pos.ne']; ring
        rw [hrel, abs_div, abs_of_pos hq_pos, pow_succ, ← div_div]
        exact div_le_div_of_nonneg_right hy_ball hq_pos.le
      rw [Finset.sum_eq_zero hterm, mul_zero]
  have hle_T : ∀ k : ℕ, T ≤ 2 * R * ((D.card : ℝ) / (q : ℝ)) ^ k := by
    intro k
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    let U : Set (AddCircle T) :=
      ⋃ c ∈ iterCenterFinset q D k, Metric.closedBall (π c) (R / (q : ℝ) ^ k)
    have hU_meas : MeasurableSet U :=
      ((iterCenterFinset q D k).finite_toSet.isClosed_biUnion
        fun _ _ ↦ Metric.isClosed_closedBall).measurableSet
    have hsub_pre : K k ⊆ π ⁻¹' U := by
      intro x hx
      simp only [K, U, Set.mem_preimage, Set.mem_iUnion] at hx ⊢
      obtain ⟨c, hc, hx_ball⟩ := hx
      refine ⟨c, hc, ?_⟩
      rw [Metric.mem_closedBall] at hx_ball ⊢
      calc dist (π x) (π c)
          = ‖π (x - c)‖ := by rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
        _ ≤ ‖x - c‖ := QuotientAddGroup.norm_mk_le_norm
        _ = dist x c := (dist_eq_norm _ _).symm
        _ ≤ R / (q : ℝ) ^ k := hx_ball
    have hK_one : μ (K k) = 1 :=
      (prob_compl_eq_zero_iff (hK_closed k).measurableSet).mp (hK_compl_zero k)
    have hhaar_ge : (1 : ℝ≥0∞) ≤ AddCircle.haarAddCircle U := by
      have hmap_eq : (ν : Measure (AddCircle T)) U = μ (π ⁻¹' U) :=
        Measure.map_apply hπ_cont.measurable hU_meas
      rw [← hν_eq, hmap_eq, ← hK_one]
      exact measure_mono hsub_pre
    have hvol_ge : ENNReal.ofReal T ≤ volume U := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul]
      calc ENNReal.ofReal T = ENNReal.ofReal T * 1 := (mul_one _).symm
        _ ≤ ENNReal.ofReal T * AddCircle.haarAddCircle U := by gcongr
    have hvol_le : volume U ≤ ENNReal.ofReal (2 * R * ((D.card : ℝ) / (q : ℝ)) ^ k) := by
      refine (measure_biUnion_finset_le (iterCenterFinset q D k)
        (fun c ↦ Metric.closedBall (π c) (R / (q : ℝ) ^ k))).trans ?_
      have hball : ∀ c ∈ iterCenterFinset q D k,
          volume (Metric.closedBall (π c) (R / (q : ℝ) ^ k)) ≤
            ENNReal.ofReal (2 * (R / (q : ℝ) ^ k)) := fun _ _ ↦ by
        rw [AddCircle.volume_closedBall]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      refine (Finset.sum_le_sum hball).trans ?_
      rw [Finset.sum_const, ← ENNReal.ofReal_nsmul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : ((iterCenterFinset q D k).card : ℝ) ≤ (D.card : ℝ) ^ k := by
        exact_mod_cast card_iterCenterFinset_le q D k
      have hrad_nn : 0 ≤ 2 * (R / (q : ℝ) ^ k) := by positivity
      calc (iterCenterFinset q D k).card • (2 * (R / (q : ℝ) ^ k))
          = ((iterCenterFinset q D k).card : ℝ) * (2 * (R / (q : ℝ) ^ k)) := nsmul_eq_mul _ _
        _ ≤ (D.card : ℝ) ^ k * (2 * (R / (q : ℝ) ^ k)) :=
            mul_le_mul_of_nonneg_right hcard hrad_nn
        _ = 2 * R * ((D.card : ℝ) / (q : ℝ)) ^ k := by
            rw [div_pow]; field_simp [pow_ne_zero k hq_pos.ne']
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hvol_ge.trans hvol_le)
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hratio_lt : (D.card : ℝ) / (q : ℝ) < 1 :=
    (div_lt_one hq_pos).mpr (Nat.cast_lt.mpr hmq)
  have htend0 : Tendsto (fun k : ℕ ↦ 2 * R * ((D.card : ℝ) / (q : ℝ)) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hratio_lt).const_mul (2 * R)
  exact not_le_of_gt hT_pos (ge_of_tendsto htend0 (.of_forall hle_T))

/-- Holomorphic extension of $\widehat{\mu_{q,D}}$ to $\mathbb{C}$ and finiteness of its real zeros
in any compact interval $[0, t]$. -/
private lemma finite_zeros_fourierTransform_Icc {q : ℕ} (hq : 2 ≤ q) {D : Finset ℤ}
    (hD : D.Nonempty) (t : ℕ) :
    ({x : ℝ | fourierTransform (selfSimilarMeasure q D) x = 0} ∩ Set.Icc 0 (t : ℝ)).Finite := by
  let μ := selfSimilarMeasure q D
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_selfSimilarMeasure hq hD
  obtain ⟨R₀, hR₀⟩ := (isCompact_support_selfSimilarMeasure hq hD).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 1
  have hR_nn : 0 ≤ R := le_trans zero_le_one (le_max_right R₀ 1)
  have hae_R : ∀ᵐ y ∂μ, |y| ≤ R := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    have hb := hR₀ hy
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
    exact hb.trans (le_max_left R₀ 1)
  let F : ℂ → ℝ → ℂ := fun z y ↦ Complex.exp (-(2 * Real.pi * Complex.I * z * (y : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun z y ↦ (-(2 * Real.pi * Complex.I * (y : ℂ))) * F z y
  let G : ℂ → ℂ := fun z ↦ ∫ y : ℝ, F z y ∂μ
  have hnorm_two : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hF_norm : ∀ (z : ℂ) {y : ℝ}, |y| ≤ R →
      ‖F z y‖ ≤ Real.exp (2 * Real.pi * ‖z‖ * R) := fun z {y} hy ↦ by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have hnorm_arg : ‖-(2 * (Real.pi : ℂ) * Complex.I * z * (y : ℂ))‖ =
        2 * Real.pi * ‖z‖ * |y| := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, hnorm_two, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hnorm_arg]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hG_diff : Differentiable ℂ G := by
    intro z₀
    let B : ℝ := (2 * Real.pi * R) * Real.exp (2 * Real.pi * (‖z₀‖ + 1) * R)
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (x₀ := z₀) (s := Metric.ball z₀ 1) (bound := fun _ : ℝ ↦ B)
      (Metric.ball_mem_nhds z₀ zero_lt_one)
      (.of_forall fun z ↦ (by fun_prop : Continuous (F z)).aestronglyMeasurable)
      ((integrable_const (Real.exp (2 * Real.pi * ‖z₀‖ * R))).mono' (by fun_prop)
        (hae_R.mono fun y hy ↦ hF_norm z₀ hy))
      (by fun_prop : Continuous (F' z₀)).aestronglyMeasurable
      (hae_R.mono fun y hy z hz ↦ by
        have hz_le : ‖z‖ ≤ ‖z₀‖ + 1 := by
          have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
          linarith [norm_sub_norm_le z z₀]
        have hc : ‖-(2 * (Real.pi : ℂ) * Complex.I * (y : ℂ))‖ ≤ 2 * Real.pi * R := by
          rw [norm_neg, norm_mul, norm_mul, norm_mul, hnorm_two, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hy (by positivity)
        have hexp_le : ‖F z y‖ ≤ Real.exp (2 * Real.pi * (‖z₀‖ + 1) * R) :=
          (hF_norm z hy).trans (Real.exp_le_exp.mpr (by gcongr))
        rw [norm_mul]
        exact mul_le_mul hc hexp_le (norm_nonneg _) (by positivity))
      (integrable_const B)
      (.of_forall fun y z _ ↦ by
        let c : ℂ := -(2 * Real.pi * Complex.I * (y : ℂ))
        have heq : (fun w : ℂ ↦ F w y) = fun w : ℂ ↦ Complex.exp (c * w) :=
          funext fun w ↦ by dsimp [F, c]; congr 1; ring
        rw [heq]
        exact (((hasDerivAt_id z).const_mul c).cexp).congr_deriv
          (by dsimp [F', F, c]; rw [mul_one, mul_comm (Complex.exp _)]; congr 2; ring))
    exact hderiv.2.differentiableAt
  have hG_ana : AnalyticOnNhd ℂ G Set.univ := hG_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hG_real : ∀ x : ℝ, G (x : ℂ) = fourierTransform μ x := fun _ ↦ rfl
  have hG_not_zero : ¬ Set.EqOn G 0 Set.univ := fun h0 ↦ by
    have h1 : G (0 : ℂ) = 0 := h0 (Set.mem_univ _)
    rw [← Complex.ofReal_zero, hG_real 0, fourierTransform_zero] at h1
    exact one_ne_zero h1
  have hcodisc : ∀ᶠ z in codiscreteWithin Set.univ, G z ≠ 0 :=
    (hG_ana.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
      hG_not_zero
  have hiso : ∀ x : ℝ, ∃ δ > 0, ∀ y : ℝ, dist y x < δ →
      fourierTransform μ y = 0 → y = x := by
    intro x
    have hne := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hcodisc
      (x : ℂ) (Set.mem_univ _)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp hne
    refine ⟨δ, hδ_pos, fun y hy hz ↦ ?_⟩
    by_contra hyx
    have hdist_c : dist (y : ℂ) (x : ℂ) < δ := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq]
      exact hy
    exact hδ ⟨hdist_c, fun hc ↦ hyx (Complex.ofReal_injective hc)⟩ (Set.mem_univ _)
      (by rw [hG_real]; exact hz)
  choose δ hδ_pos hδ_iso using hiso
  obtain ⟨B, _, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun x : ℝ ↦ Metric.ball x (δ x))
    (fun x _ ↦ Metric.ball_mem_nhds x (hδ_pos x))
  let Z : Set ℝ := {x : ℝ | fourierTransform μ x = 0}
  have hsub : Z ∩ Set.Icc 0 (t : ℝ) ⊆ ⋃ b ∈ B, Z ∩ Metric.ball b (δ b) := by
    rintro x ⟨hxZ, hxI⟩
    obtain ⟨b, hbB, hxb⟩ := Set.mem_iUnion₂.mp (hcov hxI)
    exact Set.mem_iUnion₂.mpr ⟨b, hbB, hxZ, hxb⟩
  refine (B.finite_toSet.biUnion fun b _ ↦ ?_).subset hsub
  exact Set.Subsingleton.finite fun y₁ ⟨hy₁Z, hy₁B⟩ y₂ ⟨hy₂Z, hy₂B⟩ ↦
    (hδ_iso b y₁ hy₁B hy₁Z).trans (hδ_iso b y₂ hy₂B hy₂Z).symm

/-- If $0 \in D$, $\gcd_{d \in D} |d| = 1$, and $|m_D(\zeta)| = 1$, then $\zeta \in \mathbb{Z}$. -/
private lemma exists_int_eq_of_norm_digitMask_eq_one {D : Finset ℤ} (h0D : (0 : ℤ) ∈ D)
    (hgcd : D.gcd Int.natAbs = 1) {ζ : ℝ} (hnorm : ‖digitMask D ζ‖ = 1) :
    ∃ k : ℤ, ζ = (k : ℝ) := by
  have hD : D.Nonempty := ⟨0, h0D⟩
  let u : ℂ := digitMask D ζ
  have hu_norm : ‖u‖ = 1 := hnorm
  let w : ℤ → ℂ := fun d ↦ star u * Complex.exp (-(2 * Real.pi * Complex.I * (d : ℝ) * ζ))
  have hw_norm : ∀ d : ℤ, ‖w d‖ = 1 := fun d ↦ by
    rw [norm_mul, norm_star, hu_norm, one_mul,
      show -(2 * (Real.pi : ℂ) * Complex.I * (d : ℝ) * ζ) =
        ((-(2 * Real.pi * (d : ℝ) * ζ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hsum_re : ∑ d ∈ D, (1 - (w d).re) = 0 := by
    have hcard_pos : (0 : ℝ) < D.card := Nat.cast_pos.mpr hD.card_pos
    have huu : (star u * u).re = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
      norm_num
    let invC : ℝ := (D.card : ℝ)⁻¹
    have hexp : star u * u = (invC : ℂ) * ∑ d ∈ D, w d := by
      change star u * digitMask D ζ = (invC : ℂ) * ∑ d ∈ D, w d
      rw [digitMask_def, ← mul_assoc, mul_comm (star u), mul_assoc, Finset.mul_sum]; simp [invC, w]
    have hre := congrArg Complex.re hexp
    rw [huu, Complex.re_ofReal_mul, Complex.re_sum] at hre
    have hsum_eq : ∑ d ∈ D, (w d).re = (D.card : ℝ) := by
      dsimp [invC] at hre; field_simp [hcard_pos.ne'] at hre; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hsum_eq, sub_self]
  have hw_eq_one : ∀ d ∈ D, w d = 1 := by
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦
      sub_nonneg.mpr ((Complex.re_le_norm (w d)).trans_eq (hw_norm d))).mp hsum_re
    intro d hd
    have hre1 : (w d).re = 1 := by linarith [hzero d hd]
    have hnsq : (w d).re * (w d).re + (w d).im * (w d).im = 1 := by
      have h1 : Complex.normSq (w d) = 1 := by rw [Complex.normSq_eq_norm_sq, hw_norm d, one_pow]
      simpa [Complex.normSq_apply] using h1
    exact Complex.ext hre1 (by simp; nlinarith)
  have hu_one : u = 1 := by
    have hstar : star u = 1 := by simpa [w] using hw_eq_one 0 h0D
    simpa using congrArg star hstar
  have hd_int : ∀ d ∈ D, ∃ m : ℤ, ((d.natAbs : ℕ) : ℝ) * ζ = (m : ℝ) := by
    intro d hd
    have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I * (d : ℝ) * ζ)) = 1 := by
      simpa [w, hu_one] using hw_eq_one d hd
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdz_c : ((-((d : ℝ) * ζ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      apply mul_right_cancel₀ h2pi_ne
      calc ((-((d : ℝ) * ζ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = -(2 * Real.pi * Complex.I * (d : ℝ) * ζ) := by push_cast; ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = ((n : ℝ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; rfl
    have hdz : (d : ℝ) * ζ = ((-n : ℤ) : ℝ) := by
      have hdz_r : -((d : ℝ) * ζ) = (n : ℝ) := Complex.ofReal_injective hdz_c
      push_cast; linarith
    rcases Int.natAbs_eq d with hpos | hneg
    · refine ⟨-n, ?_⟩
      have hc : (d : ℝ) = ((d.natAbs : ℕ) : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) hpos
      rw [← hc, hdz]
    · refine ⟨n, ?_⟩
      have hc : (d : ℝ) = -((d.natAbs : ℕ) : ℝ) := by
        simpa using congrArg (Int.cast (R := ℝ)) hneg
      have hc' : ((d.natAbs : ℕ) : ℝ) = -(d : ℝ) := by linarith
      rw [hc', neg_mul, hdz]; push_cast; ring
  have hbezout : ∀ S : Finset ℤ,
      (∀ d ∈ S, ∃ m : ℤ, ((d.natAbs : ℕ) : ℝ) * ζ = (m : ℝ)) →
      ∃ m : ℤ, ((S.gcd Int.natAbs : ℕ) : ℝ) * ζ = (m : ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      intro hS
      obtain ⟨m₁, hm₁⟩ := hS a (Finset.mem_insert_self a s)
      obtain ⟨m₂, hm₂⟩ := ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)
      rw [Finset.gcd_insert]
      let u₁ := a.natAbs
      let u₂ := s.gcd Int.natAbs
      have hgab_r : ((Nat.gcd u₁ u₂ : ℕ) : ℝ) =
          (Nat.gcdA u₁ u₂ : ℝ) * (u₁ : ℝ) + (Nat.gcdB u₁ u₂ : ℝ) * (u₂ : ℝ) := by
        have hc : ((Nat.gcd u₁ u₂ : ℕ) : ℝ) =
            (((u₁ : ℤ) * Nat.gcdA u₁ u₂ + (u₂ : ℤ) * Nat.gcdB u₁ u₂ : ℤ) : ℝ) := by
          exact_mod_cast Nat.gcd_eq_gcd_ab u₁ u₂
        rw [hc]; push_cast; ring
      refine ⟨Nat.gcdA u₁ u₂ * m₁ + Nat.gcdB u₁ u₂ * m₂, ?_⟩
      change ((Nat.gcd u₁ u₂ : ℕ) : ℝ) * ζ = _
      rw [hgab_r, add_mul, mul_assoc, mul_assoc, hm₁, hm₂]; push_cast; ring
  obtain ⟨k, hk⟩ := hbezout D hd_int
  rw [hgcd, Nat.cast_one, one_mul] at hk
  exact ⟨k, hk⟩

private lemma digitMask_emod_toNat_eq {q : ℕ} (hq : 2 ≤ q) (D : Finset ℤ) (t : ℕ) (x : ℝ)
    (l : ℤ) :
    (l % (q : ℤ)).toNat < q ∧
      digitMask D ((x + (((t : ℤ) * l : ℤ) : ℝ)) / (q : ℝ)) =
        digitMask D ((x + (t : ℝ) * ((l % (q : ℤ)).toNat : ℝ)) / (q : ℝ)) := by
  have hq_zpos : (0 : ℤ) < q := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlt : l % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos l hq_zpos
  have hnn : 0 ≤ l % (q : ℤ) := Int.emod_nonneg l hq_zpos.ne'
  refine ⟨by omega, ?_⟩
  have hcast : ((l % (q : ℤ)).toNat : ℤ) = l % (q : ℤ) := Int.toNat_of_nonneg hnn
  have hdecomp : l = ((l % (q : ℤ)).toNat : ℤ) + (q : ℤ) * (l / (q : ℤ)) := by
    rw [hcast]; exact (Int.emod_add_mul_ediv l (q : ℤ)).symm
  have harg : (x + (((t : ℤ) * l : ℤ) : ℝ)) / (q : ℝ) =
      (x + (t : ℝ) * ((l % (q : ℤ)).toNat : ℝ)) / (q : ℝ) +
        (((t : ℤ) * (l / (q : ℤ)) : ℤ) : ℝ) := by
    conv_lhs => rw [hdecomp]
    push_cast; field_simp [hq_pos.ne']; ring
  rw [harg, digitMask_add_int]

/-- Every $t \mathbb{Z}$-coset in $\mathbb{R}$ contains a point where $\widehat{\mu_{q,D}} \neq 0$,
assuming $0 \in D$, $\gcd_{d \in D} |d| = 1$, $\#D < q$, and $(q, D, t L)$ is Hadamard. -/
private lemma forall_exists_int_fourierTransform_ne_zero {q : ℕ} {D L : Finset ℤ}
    (hmq : D.card < q) (h0D : (0 : ℤ) ∈ D) (hgcd : D.gcd Int.natAbs = 1)
    {t : ℕ} (ht_pos : 0 < t) (ht_had : IsHadamardTriple1D q D (intScaleFinset (t : ℤ) L))
    (x₀ : ℝ) :
    ∃ n : ℤ, fourierTransform (selfSimilarMeasure q D) (x₀ + (t : ℝ) * (n : ℝ)) ≠ 0 := by
  classical
  have hq : 2 ≤ q := ht_had.two_le
  have hD : D.Nonempty := ⟨0, h0D⟩
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht_rpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
  by_contra hnone
  push Not at hnone
  let μ := selfSimilarMeasure q D
  let S : Set ℝ := {x : ℝ | ∀ n : ℤ, fourierTransform μ (x + (t : ℝ) * (n : ℝ)) = 0}
  have hS_per : ∀ {x : ℝ}, x ∈ S → ∀ m : ℤ, x + (t : ℝ) * (m : ℝ) ∈ S := fun hx m n ↦ by
    simpa [Int.cast_add, mul_add, add_assoc] using hx (m + n)
  let FS : Set ℝ := S ∩ Set.Ico 0 (t : ℝ)
  have hFS_ne : FS.Nonempty := by
    let m : ℤ := ⌊x₀ / (t : ℝ)⌋
    refine ⟨x₀ + (t : ℝ) * ((-m : ℤ) : ℝ), hS_per hnone (-m), ?_⟩
    have hm1 : (m : ℝ) * (t : ℝ) ≤ x₀ := (le_div_iff₀ ht_rpos).mp (Int.floor_le _)
    have hm2 : x₀ < ((m : ℝ) + 1) * (t : ℝ) := (div_lt_iff₀ ht_rpos).mp (Int.lt_floor_add_one _)
    simp only [Int.cast_neg, mul_neg, Set.mem_Ico]; constructor <;> linarith
  have hFS_fin : FS.Finite :=
    (finite_zeros_fourierTransform_Icc hq hD t).subset fun x ⟨hxS, hxI⟩ ↦
      ⟨by simpa using hxS 0, Set.Ico_subset_Icc_self hxI⟩
  have hS_down : ∀ {x : ℝ}, x ∈ S → ∀ r : ℕ,
      digitMask D ((x + (t : ℝ) * (r : ℝ)) / (q : ℝ)) ≠ 0 →
      (x + (t : ℝ) * (r : ℝ)) / (q : ℝ) ∈ S := by
    intro x hxS r hmask k
    have hz := hxS ((r : ℤ) + (q : ℤ) * k)
    rw [fourierTransform_selfSimilarMeasure_eq_mul hq hD 1, selfSimilarPartialMeasure_one,
      fourierTransform_uniformFinsetMeasure_scaledDigitFinset (by omega), pow_one] at hz
    have hsplit : (x + (t : ℝ) * (((r : ℤ) + (q : ℤ) * k : ℤ) : ℝ)) / (q : ℝ) =
        (x + (t : ℝ) * (r : ℝ)) / (q : ℝ) + (((t : ℤ) * k : ℤ) : ℝ) := by
      push_cast; field_simp [hq_pos.ne']; ring
    rw [hsplit, digitMask_add_int] at hz
    simpa [Int.cast_mul] using (mul_eq_zero.mp hz).resolve_left hmask
  let Rset : ℝ → Finset ℕ := fun x ↦
    (Finset.range q).filter fun r : ℕ ↦ digitMask D ((x + (t : ℝ) * (r : ℝ)) / (q : ℝ)) ≠ 0
  let Φ : ℝ → Finset ℝ := fun x ↦
    (Rset x).image fun r : ℕ ↦ (x + (t : ℝ) * (r : ℝ)) / (q : ℝ)
  have hΦ_card : ∀ x : ℝ, (Φ x).card = (Rset x).card := fun x ↦
    Finset.card_image_of_injective _ fun r₁ r₂ heq ↦ Nat.cast_injective
      (mul_left_cancel₀ ht_rpos.ne' (add_left_cancel ((div_left_inj₀ hq_pos.ne').mp heq)))
  have hRset_ne : ∀ x : ℝ, (Rset x).Nonempty := by
    intro x
    have hparseval := (isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD ht_had.card_eq).mp
      ht_had x
    have hex : ∃ a ∈ intScaleFinset (t : ℤ) L, digitMask D ((x + (a : ℝ)) / (q : ℝ)) ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : ∑ a ∈ intScaleFinset (t : ℤ) L, ‖digitMask D ((x + (a : ℝ)) / (q : ℝ))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun a ha ↦ by simp [hall a ha]
      linarith
    obtain ⟨_, ha, hmask_ne⟩ := hex
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hr_lt, hr_eq⟩ := digitMask_emod_toNat_eq hq D t x l
    exact ⟨(l % (q : ℤ)).toNat, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hr_lt, hr_eq ▸ hmask_ne⟩⟩
  let F₀ : Finset ℝ := hFS_fin.toFinset
  have hΦ_sub : ∀ x ∈ F₀, Φ x ⊆ F₀ := by
    intro x hx y hy
    have hxFS : x ∈ FS := hFS_fin.mem_toFinset.mp hx
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hr_range, hr_mask⟩ := Finset.mem_filter.mp hr
    have hr_le : (r : ℝ) ≤ (q : ℝ) - 1 := by
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hr_range)
      push_cast at h2; linarith
    refine hFS_fin.mem_toFinset.mpr ⟨hS_down hxFS.1 r hr_mask, ?_⟩
    rw [Set.mem_Ico]
    exact ⟨by have := hxFS.2.1; positivity,
      (div_lt_iff₀ hq_pos).mpr (by nlinarith [hxFS.2.2])⟩
  have hΦ_disj : (F₀ : Set ℝ).PairwiseDisjoint Φ := by
    intro x₁ hx₁ x₂ hx₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨r₁, _, heq₁⟩ := Finset.mem_image.mp hy₁
    obtain ⟨r₂, _, heq₂⟩ := Finset.mem_image.mp hy₂
    have hx₁I := (hFS_fin.mem_toFinset.mp hx₁).2
    have hx₂I := (hFS_fin.mem_toFinset.mp hx₂).2
    have hmul : x₁ + (t : ℝ) * (r₁ : ℝ) = x₂ + (t : ℝ) * (r₂ : ℝ) :=
      (div_left_inj₀ hq_pos.ne').mp (heq₁.trans heq₂.symm)
    let z : ℤ := (r₂ : ℤ) - (r₁ : ℤ)
    have hdiff : x₁ - x₂ = (t : ℝ) * (z : ℝ) := by dsimp [z]; push_cast; linarith
    have habs : |(z : ℝ)| < 1 := by
      have hlt_t : |x₁ - x₂| < (t : ℝ) := abs_sub_lt_iff.mpr
        ⟨by linarith [hx₁I.2, hx₂I.1], by linarith [hx₂I.2, hx₁I.1]⟩
      rw [hdiff, abs_mul, abs_of_pos ht_rpos] at hlt_t; nlinarith
    have hz1 : z < 1 := by exact_mod_cast (abs_lt.mp habs).2
    have hz2 : -1 < z := by exact_mod_cast (abs_lt.mp habs).1
    have hr12 : r₁ = r₂ := by dsimp [z] at hz1 hz2; omega
    subst hr12; exact hne (by linarith)
  have hRset_card_one : ∀ x ∈ F₀, (Rset x).card = 1 := by
    have hcard_le : ∑ x ∈ F₀, (Φ x).card ≤ F₀.card := by
      rw [← Finset.card_biUnion hΦ_disj]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr hΦ_sub)
    have hge1 : ∀ x ∈ F₀, 1 ≤ (Φ x).card := fun x _ ↦ by
      rw [hΦ_card x]; exact (hRset_ne x).card_pos
    intro x hx
    rw [← hΦ_card x]
    by_contra hne1
    have hlt_sum := Finset.sum_lt_sum hge1 ⟨x, hx, lt_of_le_of_ne (hge1 x hx) (Ne.symm hne1)⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one] at hlt_sum; omega
  obtain ⟨x, hxFS⟩ := hFS_ne
  obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp (hRset_card_one x (hFS_fin.mem_toFinset.mpr hxFS))
  have hr₀_mem : r₀ ∈ Rset x := by rw [hr₀_eq]; exact Finset.mem_singleton_self r₀
  have hr₀_lt : r₀ < q := Finset.mem_range.mp (Finset.mem_filter.mp hr₀_mem).1
  have hr₀_mask : digitMask D ((x + (t : ℝ) * (r₀ : ℝ)) / (q : ℝ)) ≠ 0 :=
    (Finset.mem_filter.mp hr₀_mem).2
  have hr_iff : ∀ r < q,
      digitMask D ((x + (t : ℝ) * (r : ℝ)) / (q : ℝ)) ≠ 0 ↔ r = r₀ := fun r hr ↦
    ⟨fun hm ↦ Finset.mem_singleton.mp
      (hr₀_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hm⟩),
     by rintro rfl; exact hr₀_mask⟩
  have hcop : Nat.Coprime t q := by
    rw [Nat.Coprime]
    let d := Nat.gcd t q
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right t (by omega)
    by_contra hd_ne
    have hd2 : 2 ≤ d := by omega
    let s := q / d
    have hds : d * s = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right t q)
    have hs_pos : 1 ≤ s := by
      rcases eq_or_ne s 0 with hs0 | hs0
      · rw [hs0, mul_zero] at hds; omega
      · exact Nat.one_le_iff_ne_zero.mpr hs0
    have hs_lt : s < q := by nlinarith
    let r₁ := (r₀ + s) % q
    have hr₁_lt : r₁ < q := Nat.mod_lt _ (by omega)
    have hr₁_ne : r₁ ≠ r₀ := by
      by_cases hlt_q : r₀ + s < q
      · have heq : r₁ = r₀ + s := Nat.mod_eq_of_lt hlt_q; omega
      · have hdiv_lt : (r₀ + s) / q < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hdiv_ge : 1 ≤ (r₀ + s) / q := Nat.div_pos (by omega) (by omega)
        have hdiv_eq : (r₀ + s) / q = 1 := by omega
        have hmod := Nat.mod_add_div (r₀ + s) q
        rw [hdiv_eq, mul_one] at hmod; change r₁ + q = r₀ + s at hmod; omega
    let k := t / d
    have hdk : d * k = t := Nat.mul_div_cancel' (Nat.gcd_dvd_left t q)
    let m := (r₀ + s) / q
    have hr₁_mod : r₁ + q * m = r₀ + s := Nat.mod_add_div (r₀ + s) q
    have hz_shift : (x + (t : ℝ) * (r₁ : ℝ)) / (q : ℝ) =
        (x + (t : ℝ) * (r₀ : ℝ)) / (q : ℝ) + (((k : ℤ) - (t : ℤ) * (m : ℤ) : ℤ) : ℝ) := by
      have hint : (t : ℤ) * ((r₁ : ℤ) - (r₀ : ℤ)) =
          (q : ℤ) * ((k : ℤ) - (t : ℤ) * (m : ℤ)) := by
        have hm_z : (r₁ : ℤ) - (r₀ : ℤ) = (s : ℤ) - (q : ℤ) * (m : ℤ) := by
          have hc : ((r₁ + q * m : ℕ) : ℤ) = ((r₀ + s : ℕ) : ℤ) := congrArg Nat.cast hr₁_mod
          push_cast at hc; linarith
        have hdk_z : (t : ℤ) = (d : ℤ) * (k : ℤ) := by exact_mod_cast hdk.symm
        have hds_z : (d : ℤ) * (s : ℤ) = (q : ℤ) := by exact_mod_cast hds
        calc (t : ℤ) * ((r₁ : ℤ) - (r₀ : ℤ))
            = ((d : ℤ) * (k : ℤ)) * ((s : ℤ) - (q : ℤ) * (m : ℤ)) := by rw [hdk_z, hm_z]
          _ = ((d : ℤ) * (s : ℤ)) * (k : ℤ) - (q : ℤ) * (((d : ℤ) * (k : ℤ)) * (m : ℤ)) := by ring
          _ = (q : ℤ) * ((k : ℤ) - (t : ℤ) * (m : ℤ)) := by rw [hds_z, ← hdk_z]; ring
      have hreal : (t : ℝ) * ((r₁ : ℝ) - (r₀ : ℝ)) =
          (q : ℝ) * (((k : ℤ) - (t : ℤ) * (m : ℤ) : ℤ) : ℝ) := by exact_mod_cast hint
      field_simp [hq_pos.ne']; linarith
    exact hr₁_ne ((hr_iff r₁ hr₁_lt).mp (by rw [hz_shift, digitMask_add_int]; exact hr₀_mask))
  have hnorm_r₀ : ‖digitMask D ((x + (t : ℝ) * (r₀ : ℝ)) / (q : ℝ))‖ = 1 := by
    have hparseval := (isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD ht_had.card_eq).mp
      ht_had x
    have ht_ne : (t : ℤ) ≠ 0 := by omega
    rw [intScaleFinset_def,
      Finset.sum_image (fun _ _ _ _ h ↦ mul_left_cancel₀ ht_ne h)] at hparseval
    have hq_zpos : (0 : ℤ) < q := by omega
    let rOf : ℤ → ℕ := fun l ↦ (l % (q : ℤ)).toNat
    have hrOf_inj : ∀ l₁ ∈ L, ∀ l₂ ∈ L, rOf l₁ = rOf l₂ → l₁ = l₂ := by
      intro l₁ hl₁ l₂ hl₂ heq
      have hc1 := Int.toNat_of_nonneg (Int.emod_nonneg l₁ hq_zpos.ne')
      have hc2 := Int.toNat_of_nonneg (Int.emod_nonneg l₂ hq_zpos.ne')
      have hmod : l₁ % (q : ℤ) = l₂ % (q : ℤ) := by dsimp [rOf] at heq; omega
      have htmod : ((t : ℤ) * l₁) % (q : ℤ) = ((t : ℤ) * l₂) % (q : ℤ) := by
        rw [Int.mul_emod, hmod, ← Int.mul_emod]
      exact mul_left_cancel₀ ht_ne
        (ht_had.injOn_emod (Finset.mem_image_of_mem _ hl₁) (Finset.mem_image_of_mem _ hl₂) htmod)
    have hex_l₀ : ∃ l₀ ∈ L, rOf l₀ = r₀ := by
      by_contra hno; push Not at hno
      have h0 : ∑ l ∈ L, ‖digitMask D ((x + (((t : ℤ) * l : ℤ) : ℝ)) / (q : ℝ))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          obtain ⟨hr_lt, hr_eq⟩ := digitMask_emod_toNat_eq hq D t x l
          have hm0 : digitMask D ((x + (t : ℝ) * (rOf l : ℝ)) / (q : ℝ)) = 0 := by
            by_contra hne0; exact hno l hl ((hr_iff (rOf l) hr_lt).mp hne0)
          rw [hr_eq]; simp [rOf, hm0]
      linarith
    obtain ⟨l₀, hl₀, hrl₀⟩ := hex_l₀
    have hsingle : ∑ l ∈ L, ‖digitMask D ((x + (((t : ℤ) * l : ℤ) : ℝ)) / (q : ℝ))‖ ^ 2 =
        ‖digitMask D ((x + (t : ℝ) * (r₀ : ℝ)) / (q : ℝ))‖ ^ 2 := by
      rw [Finset.sum_eq_single l₀]
      · rw [(digitMask_emod_toNat_eq hq D t x l₀).2]; simp [rOf, hrl₀]
      · intro l hl hne
        obtain ⟨hr_lt, hr_eq⟩ := digitMask_emod_toNat_eq hq D t x l
        have hr_ne : rOf l ≠ r₀ := fun heq ↦ hne (hrOf_inj l hl l₀ hl₀ (heq.trans hrl₀.symm))
        have hm0 : digitMask D ((x + (t : ℝ) * (rOf l : ℝ)) / (q : ℝ)) = 0 := by
          by_contra hne0; exact hr_ne ((hr_iff (rOf l) hr_lt).mp hne0)
        rw [hr_eq]; simp [rOf, hm0]
      · intro hnot; exact (hnot hl₀).elim
    rw [hsingle] at hparseval
    nlinarith [norm_nonneg (digitMask D ((x + (t : ℝ) * (r₀ : ℝ)) / (q : ℝ)))]
  obtain ⟨k₀, hk₀⟩ := exists_int_eq_of_norm_digitMask_eq_one h0D hgcd hnorm_r₀
  have hsum_range_mask : ∑ j ∈ Finset.range q, digitMask D ((j : ℝ) / (q : ℝ)) = 1 := by
    have hq_zpos : (0 : ℤ) < q := by omega
    let jMap : ℕ → ℕ := fun r ↦ (((t : ℤ) * ((r : ℤ) - (r₀ : ℤ))) % (q : ℤ)).toNat
    have hjMap_sub : (Finset.range q).image jMap ⊆ Finset.range q := by
      intro j hj
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      have hlt := Int.emod_lt_of_pos ((t : ℤ) * ((r : ℤ) - (r₀ : ℤ))) hq_zpos
      have hnn := Int.emod_nonneg ((t : ℤ) * ((r : ℤ) - (r₀ : ℤ))) hq_zpos.ne'
      rw [Finset.mem_range]; dsimp [jMap]; omega
    have hjMap_inj : (Finset.range q : Set ℕ).InjOn jMap := by
      intro r₁ hr₁ r₂ hr₂ heq
      have hr₁_lt := Finset.mem_range.mp hr₁
      have hr₂_lt := Finset.mem_range.mp hr₂
      have hc1 := Int.toNat_of_nonneg
        (Int.emod_nonneg ((t : ℤ) * ((r₁ : ℤ) - (r₀ : ℤ))) hq_zpos.ne')
      have hc2 := Int.toNat_of_nonneg
        (Int.emod_nonneg ((t : ℤ) * ((r₂ : ℤ) - (r₀ : ℤ))) hq_zpos.ne')
      have hmod : ((t : ℤ) * ((r₁ : ℤ) - (r₀ : ℤ))) % (q : ℤ) =
          ((t : ℤ) * ((r₂ : ℤ) - (r₀ : ℤ))) % (q : ℤ) := by dsimp [jMap] at heq; omega
      have hdvd_z : (q : ℤ) ∣ (t : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) := by
        rw [show (t : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) =
          (t : ℤ) * ((r₁ : ℤ) - (r₀ : ℤ)) - (t : ℤ) * ((r₂ : ℤ) - (r₀ : ℤ)) by ring]
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
      rcases le_total r₂ r₁ with hle | hle
      · have hc : ((t * (r₁ - r₂) : ℕ) : ℤ) = (t : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub hle]
        have hz := Nat.eq_zero_of_dvd_of_lt
          (hcop.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp (hc ▸ hdvd_z))) (by omega)
        omega
      · have hc : ((t * (r₂ - r₁) : ℕ) : ℤ) = -((t : ℤ) * ((r₁ : ℤ) - (r₂ : ℤ))) := by
          rw [Nat.cast_mul, Nat.cast_sub hle]; ring
        have hz := Nat.eq_zero_of_dvd_of_lt
          (hcop.symm.dvd_of_dvd_mul_left (Int.ofNat_dvd.mp (hc ▸ hdvd_z.neg_right))) (by omega)
        omega
    have hjMap_img : (Finset.range q).image jMap = Finset.range q :=
      Finset.eq_of_subset_of_card_le hjMap_sub (by rw [Finset.card_image_of_injOn hjMap_inj])
    rw [← hjMap_img, Finset.sum_image hjMap_inj]
    have hcongr : ∀ r ∈ Finset.range q, digitMask D ((jMap r : ℝ) / (q : ℝ)) =
        digitMask D ((x + (t : ℝ) * (r : ℝ)) / (q : ℝ)) := fun r _ ↦ by
      have hj_cast : (jMap r : ℤ) = ((t : ℤ) * ((r : ℤ) - (r₀ : ℤ))) % (q : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hq_zpos.ne')
      let Q : ℤ := ((t : ℤ) * ((r : ℤ) - (r₀ : ℤ))) / (q : ℤ)
      have hdecomp : (t : ℤ) * ((r : ℤ) - (r₀ : ℤ)) = (jMap r : ℤ) + (q : ℤ) * Q := by
        rw [hj_cast]; exact (Int.emod_add_mul_ediv _ (q : ℤ)).symm
      have hx_eq : x = (q : ℝ) * (k₀ : ℝ) - (t : ℝ) * (r₀ : ℝ) := by
        linarith [(div_eq_iff hq_pos.ne').mp hk₀]
      have harg : (x + (t : ℝ) * (r : ℝ)) / (q : ℝ) =
          (jMap r : ℝ) / (q : ℝ) + ((k₀ + Q : ℤ) : ℝ) := by
        have hdecomp_r : (t : ℝ) * ((r : ℝ) - (r₀ : ℝ)) =
            (jMap r : ℝ) + (q : ℝ) * (Q : ℝ) := by exact_mod_cast hdecomp
        rw [hx_eq]; push_cast; field_simp [hq_pos.ne']; linarith
      rw [harg, digitMask_add_int]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_eq_single r₀]
    · rw [hk₀, digitMask_int hD]
    · intro r hr hne
      by_contra hne0; exact hne ((hr_iff r (Finset.mem_range.mp hr)).mp hne0)
    · intro hnot; exact (hnot (Finset.mem_range.mpr hr₀_lt)).elim
  have hgeom : ∀ (n : ℕ) (ω : ℂ), (∑ j ∈ Finset.range n, ω ^ j) * (ω - 1) = ω ^ n - 1 := by
    intro n ω; induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
  have hd_sum : ∀ d ∈ D,
      (∑ j ∈ Finset.range q,
        Complex.exp (-(2 * Real.pi * Complex.I * ((d : ℝ) : ℂ) * (((j : ℝ) / (q : ℝ) : ℝ) : ℂ)))) =
        if (q : ℤ) ∣ d then (q : ℂ) else 0 := by
    intro d _
    have hq_ne_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let ω : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (d : ℂ) / (q : ℂ)))
    have hpow : ∀ j : ℕ,
        Complex.exp (-(2 * Real.pi * Complex.I * ((d : ℝ) : ℂ) * (((j : ℝ) / (q : ℝ) : ℝ) : ℂ))) =
          ω ^ j := fun j ↦ by
      dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    simp_rw [hpow]
    have hωq : ω ^ q = 1 := by
      dsimp [ω]; rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (-(2 * Real.pi * Complex.I * (d : ℂ) / (q : ℂ))) =
          ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hq_ne_c]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    split_ifs with hdvd
    · obtain ⟨m, rfl⟩ := hdvd
      have hω1 : ω = 1 := by
        dsimp [ω]
        have harg : -(2 * (Real.pi : ℂ) * Complex.I * (((q : ℤ) * m : ℤ) : ℂ) / (q : ℂ)) =
            ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((q : ℂ) * (m : ℂ)) / (q : ℂ) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := (div_eq_iff hq_ne_c).mpr (by ring)
          rw [h1]; ring
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      simp [hω1]
    · have hω_ne : ω - 1 ≠ 0 := by
        intro hsub0
        obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hsub0)
        have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hd_c : (d : ℂ) = -((q : ℂ) * (n : ℂ)) := by
          apply mul_right_cancel₀ h2pi_ne
          have h1 := congrArg (· * (q : ℂ)) hn
          have h2 : -(2 * (Real.pi : ℂ) * Complex.I * (d : ℂ) / (q : ℂ)) * (q : ℂ) =
              -(2 * Real.pi * Complex.I * (d : ℂ)) := by field_simp [hq_ne_c]
          rw [h2] at h1
          calc (d : ℂ) * (2 * Real.pi * Complex.I)
              = -(-(2 * Real.pi * Complex.I * (d : ℂ))) := by ring
            _ = -(((n : ℂ) * (2 * Real.pi * Complex.I)) * (q : ℂ)) := by rw [h1]
            _ = -((q : ℂ) * (n : ℂ)) * (2 * Real.pi * Complex.I) := by ring
        have hd_z : d = (q : ℤ) * (-n) := by
          have hd_z' : (d : ℂ) = (((q : ℤ) * (-n) : ℤ) : ℂ) := by
            push_cast; rw [hd_c]; ring
          exact_mod_cast hd_z'
        exact hdvd ⟨-n, hd_z⟩
      exact (mul_eq_zero.mp (by rw [hgeom q ω, hωq, sub_self])).resolve_right hω_ne
  have hexpand : ∑ j ∈ Finset.range q, digitMask D ((j : ℝ) / (q : ℝ)) =
      (D.card : ℂ)⁻¹ * (((D.filter ((q : ℤ) ∣ ·)).card : ℂ) * (q : ℂ)) := by
    simp_rw [digitMask_def, ← Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
    rw [Finset.sum_congr rfl hd_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hexpand] at hsum_range_mask
  have hcard_ne_c : (D.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.card_pos.ne'
  have hcard_eq : (D.filter ((q : ℤ) ∣ ·)).card * q = D.card := by
    have hc : (((D.filter ((q : ℤ) ∣ ·)).card * q : ℕ) : ℂ) = (D.card : ℂ) := by
      push_cast; exact ((inv_mul_eq_one₀ hcard_ne_c).mp hsum_range_mask).symm
    exact_mod_cast hc
  have hfilt_pos : 1 ≤ (D.filter ((q : ℤ) ∣ ·)).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0D, dvd_zero _⟩⟩
  have hq_le : q ≤ D.card := by nlinarith
  omega

/-- Two-translation Fourier lower bound under the normalized assumptions $0 \in D$ and
$\gcd_{d \in D} |d| = 1$. -/
private lemma exists_two_translations_fourierTransform_ge_of_gcd_one {q : ℕ} {D L : Finset ℤ}
    (hmq : D.card < q) (h0D : (0 : ℤ) ∈ D) (hgcd : D.gcd Int.natAbs = 1)
    {t : ℕ} (ht_pos : 0 < t) (ht_had : IsHadamardTriple1D q D (intScaleFinset (t : ℤ) L)) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 1 ≤ N ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), ∃ u₁ u₂ : ℕ,
        u₁ < u₂ ∧ u₂ < q ^ N ∧
        2 * ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (u₁ : ℝ))‖ ∧
        2 * ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (u₂ : ℝ))‖ := by
  have hq : 2 ≤ q := ht_had.two_le
  have hD : D.Nonempty := ⟨0, h0D⟩
  let μ := selfSimilarMeasure q D
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_selfSimilarMeasure hq hD
  obtain ⟨b, hb1, hb_ne⟩ := exists_pos_nat_fourierTransform_mul_ne_zero hq hD hmq ht_pos
  have hpt : ∀ x : ℝ, ∃ u₁ u₂ : ℕ, u₁ < u₂ ∧
      fourierTransform μ (x + (t : ℝ) * (u₁ : ℝ)) ≠ 0 ∧
      fourierTransform μ (x + (t : ℝ) * (u₂ : ℝ)) ≠ 0 := by
    intro x
    obtain ⟨n, hn_ne⟩ := forall_exists_int_fourierTransform_ne_zero hmq h0D hgcd ht_pos ht_had x
    let z : ℝ := x + (t : ℝ) * (n : ℝ)
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have hz_tend : Tendsto (fun r : ℕ ↦ z / (q : ℝ) ^ r + (t : ℝ) * (b : ℝ))
        atTop (𝓝 ((t : ℝ) * (b : ℝ))) := by
      have ht0 : Tendsto (fun r : ℕ ↦ z * ((q : ℝ)⁻¹) ^ r) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
          (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul z
      simpa only [div_eq_mul_inv, inv_pow, zero_add] using ht0.add_const ((t : ℝ) * (b : ℝ))
    obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
      ((((continuous_fourierTransform μ).tendsto _).comp hz_tend).eventually_ne hb_ne)
    let r₁ : ℕ := max R₁ n.natAbs
    let r₂ : ℕ := r₁ + 1
    have hpow_ge : ∀ r : ℕ, n.natAbs ≤ r → 0 ≤ n + (q : ℤ) ^ r * (b : ℤ) := fun r hr ↦ by
      have hqr : r < q ^ r := nat_lt_pow_of_two_le hq r
      have hqr_z : (n.natAbs : ℤ) ≤ (q : ℤ) ^ r := by
        exact_mod_cast (show n.natAbs ≤ q ^ r by omega)
      have hmul_ge : (q : ℤ) ^ r ≤ (q : ℤ) ^ r * (b : ℤ) :=
        le_mul_of_one_le_right (by positivity) (by exact_mod_cast hb1)
      linarith [neg_le_of_abs_le (by simp : |n| ≤ (n.natAbs : ℤ))]
    let u₁ : ℕ := (n + (q : ℤ) ^ r₁ * (b : ℤ)).toNat
    let u₂ : ℕ := (n + (q : ℤ) ^ r₂ * (b : ℤ)).toNat
    have hu₁_z : (u₁ : ℤ) = n + (q : ℤ) ^ r₁ * (b : ℤ) :=
      Int.toNat_of_nonneg (hpow_ge r₁ (le_max_right R₁ n.natAbs))
    have hu₂_z : (u₂ : ℤ) = n + (q : ℤ) ^ r₂ * (b : ℤ) :=
      Int.toNat_of_nonneg (hpow_ge r₂ ((le_max_right R₁ n.natAbs).trans (Nat.le_succ r₁)))
    have hu_lt : u₁ < u₂ := by
      have hpow_lt : (q : ℤ) ^ r₁ < (q : ℤ) ^ r₂ :=
        pow_lt_pow_right₀ (by omega : (1 : ℤ) < q) (Nat.lt_succ_self r₁)
      have hmul_lt := mul_lt_mul_of_pos_right hpow_lt (by omega : (0 : ℤ) < b)
      exact Int.ofNat_lt.mp (by rw [hu₁_z, hu₂_z]; linarith)
    have hne_at : ∀ (r : ℕ) (u : ℕ), R₁ ≤ r → (u : ℤ) = n + (q : ℤ) ^ r * (b : ℤ) →
        fourierTransform μ (x + (t : ℝ) * (u : ℝ)) ≠ 0 := by
      intro r u hr hu
      have hur : (u : ℝ) = (n : ℝ) + (q : ℝ) ^ r * (b : ℝ) := by exact_mod_cast hu
      have harg : x + (t : ℝ) * (u : ℝ) =
          z + (q : ℝ) ^ r * (((t : ℤ) * (b : ℤ) : ℤ) : ℝ) := by dsimp [z]; rw [hur]; push_cast; ring
      rw [harg, fourierTransform_selfSimilarMeasure_eq_mul hq hD r,
        fourierTransform_selfSimilarPartialMeasure_periodic (by omega)]
      have hdiv : (z + (q : ℝ) ^ r * (((t : ℤ) * (b : ℤ) : ℤ) : ℝ)) / (q : ℝ) ^ r =
          z / (q : ℝ) ^ r + (t : ℝ) * (b : ℝ) := by
        push_cast; rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero r hq_pos.ne')]
      rw [hdiv]
      refine mul_ne_zero (fun hp0 ↦ ?_) (hR₁ r hr)
      have hle := norm_fourierTransform_selfSimilarMeasure_le_partial hq hD r z
      rw [hp0, norm_zero] at hle
      exact hn_ne (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    exact ⟨u₁, u₂, hu_lt,
      hne_at r₁ u₁ (le_max_left R₁ n.natAbs) hu₁_z,
      hne_at r₂ u₂ ((le_max_left R₁ n.natAbs).trans (Nat.le_succ r₁)) hu₂_z⟩
  choose u₁ u₂ hu_lt hne₁ hne₂ using hpt
  let c : ℝ → ℝ := fun x ↦
    min ‖fourierTransform μ (x + (t : ℝ) * (u₁ x : ℝ))‖
      ‖fourierTransform μ (x + (t : ℝ) * (u₂ x : ℝ))‖ / 4
  have hc_pos : ∀ x : ℝ, 0 < c x := fun x ↦
    div_pos (lt_min (norm_pos_iff.mpr (hne₁ x)) (norm_pos_iff.mpr (hne₂ x))) (by norm_num)
  let V : ℝ → Set ℝ := fun x ↦
    {x' : ℝ | 2 * c x < ‖fourierTransform μ (x' + (t : ℝ) * (u₁ x : ℝ))‖ ∧
      2 * c x < ‖fourierTransform μ (x' + (t : ℝ) * (u₂ x : ℝ))‖}
  have hV_open : ∀ x : ℝ, IsOpen (V x) := fun x ↦
    (isOpen_lt continuous_const
      (continuous_norm.comp ((continuous_fourierTransform μ).comp (by fun_prop)))).inter
    (isOpen_lt continuous_const
      (continuous_norm.comp ((continuous_fourierTransform μ).comp (by fun_prop))))
  have hx_mem_V : ∀ x : ℝ, x ∈ V x := fun x ↦ by
    have h1 := min_le_left ‖fourierTransform μ (x + (t : ℝ) * (u₁ x : ℝ))‖
      ‖fourierTransform μ (x + (t : ℝ) * (u₂ x : ℝ))‖
    have h2 := min_le_right ‖fourierTransform μ (x + (t : ℝ) * (u₁ x : ℝ))‖
      ‖fourierTransform μ (x + (t : ℝ) * (u₂ x : ℝ))‖
    have hc_x := hc_pos x; dsimp [c] at hc_x
    exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  obtain ⟨B, _, hcov⟩ := isCompact_Icc.elim_nhds_subcover V
    (fun x _ ↦ (hV_open x).mem_nhds (hx_mem_V x))
  obtain ⟨b₀, hb₀, _⟩ := Set.mem_iUnion₂.mp (hcov ⟨le_rfl, Nat.cast_nonneg t⟩)
  have hB_ne : B.Nonempty := ⟨b₀, hb₀⟩
  let ε : ℝ := B.inf' hB_ne c
  let N : ℕ := B.sup' hB_ne u₂ + 1
  refine ⟨ε, N, (Finset.lt_inf'_iff hB_ne).mpr fun b _ ↦ hc_pos b, Nat.succ_pos _, fun x hx ↦ ?_⟩
  obtain ⟨b, hbB, hxVb⟩ := Set.mem_iUnion₂.mp (hcov hx)
  have hε_le : ε ≤ c b := Finset.inf'_le c hbB
  have hu₂_lt : u₂ b < q ^ N := by
    have hle := Finset.le_sup' u₂ hbB
    have hpow := nat_lt_pow_of_two_le hq N
    dsimp [N] at hpow ⊢; omega
  exact ⟨u₁ b, u₂ b, hu_lt b, hu₂_lt, by linarith [hxVb.1], by linarith [hxVb.2]⟩

/-- **Uniform two-translation Fourier selection**: for every one-dimensional Hadamard triple
$(q, D, L)$ with $2 \le \#D < q$ and every positive multiplier $t \in \mathcal{T}_+$, there exist
$\varepsilon > 0$ and $N \ge 1$ such that for every $x \in [0, t]$ there are two integers
$0 \le u_1 < u_2 < q^N$ satisfying $|\widehat{\mu_{q,D}}(x + t u_j)| \ge 2\varepsilon$. -/
theorem exists_two_translations_fourierTransform_ge {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) (hm : 2 ≤ D.card) (hmq : D.card < q)
    {t : ℕ} (ht : t ∈ hadamardMultipliersPos q D L) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ 1 ≤ N ∧
      ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), ∃ u₁ u₂ : ℕ,
        u₁ < u₂ ∧ u₂ < q ^ N ∧
        2 * ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (u₁ : ℝ))‖ ∧
        2 * ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (u₂ : ℝ))‖ := by
  have hq : 2 ≤ q := h.two_le
  have hD : D.Nonempty := h.nonempty_left
  obtain ⟨ht_pos, ht_had⟩ := ht
  let d₀ : ℤ := D.min' hD
  let D₁ : Finset ℤ := D.image (· - d₀)
  have h0D₁ : (0 : ℤ) ∈ D₁ := Finset.mem_image.mpr ⟨d₀, Finset.min'_mem D hD, sub_self d₀⟩
  have hD₁_ne : D₁.Nonempty := ⟨0, h0D₁⟩
  have hcard_D₁ : D₁.card = D.card := Finset.card_image_of_injective D sub_left_injective
  have hmask_D₁ : ∀ ξ : ℝ, ‖digitMask D₁ ξ‖ = ‖digitMask D ξ‖ := by
    intro ξ
    let phase : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d₀ : ℂ) * (ξ : ℂ))
    have heq : digitMask D₁ ξ = phase * digitMask D ξ := by
      have hsum_img : ∑ d ∈ D₁, Complex.exp (-(2 * Real.pi * Complex.I * (d : ℝ) * ξ)) =
          ∑ d ∈ D, Complex.exp (-(2 * Real.pi * Complex.I * ((d - d₀ : ℤ) : ℝ) * ξ)) :=
        Finset.sum_image fun _ _ _ _ h ↦ sub_left_injective h
      rw [digitMask_def, digitMask_def, hcard_D₁, hsum_img, mul_left_comm phase]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [phase]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [heq, norm_mul]
    have hp1 : ‖phase‖ = 1 := by
      dsimp [phase]
      have harg : (2 : ℂ) * Real.pi * Complex.I * (d₀ : ℂ) * (ξ : ℂ) =
          ((2 * Real.pi * (d₀ : ℝ) * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hp1, one_mul]
  have hft_D₁ : ∀ ξ : ℝ,
      ‖fourierTransform (selfSimilarMeasure q D₁) ξ‖ =
        ‖fourierTransform (selfSimilarMeasure q D) ξ‖ := by
    intro ξ
    have hp₁ := (continuous_norm.tendsto _).comp
      (hasProd_digitMask_fourierTransform_selfSimilarMeasure hq hD₁_ne ξ).tendsto_prod_nat
    have hp₀ := (continuous_norm.tendsto _).comp
      (hasProd_digitMask_fourierTransform_selfSimilarMeasure hq hD ξ).tendsto_prod_nat
    refine tendsto_nhds_unique hp₁ (hp₀.congr fun n ↦ ?_)
    simp only [Function.comp_def, norm_prod]
    exact Finset.prod_congr rfl fun k _ ↦ (hmask_D₁ _).symm
  let g : ℕ := D₁.gcd Int.natAbs
  obtain ⟨d₁, hd₁_mem, hd₁_ne0⟩ := Finset.exists_mem_ne (by omega : 1 < D₁.card) 0
  have hg_ne0 : g ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨d₁, hd₁_mem, Int.natAbs_ne_zero.mpr hd₁_ne0⟩
  have hg_pos : 0 < g := Nat.pos_of_ne_zero hg_ne0
  have hd_mul_div : ∀ d ∈ D₁, (g : ℤ) * (d / (g : ℤ)) = d := fun d hd ↦
    Int.mul_ediv_cancel' (Int.ofNat_dvd_left.mpr (Finset.gcd_dvd hd))
  have hdiv_inj : (D₁ : Set ℤ).InjOn (· / (g : ℤ)) := fun a ha b hb heq ↦ by
    dsimp at heq
    rw [← hd_mul_div a ha, ← hd_mul_div b hb, heq]
  let D₂ : Finset ℤ := D₁.image (· / (g : ℤ))
  have h0D₂ : (0 : ℤ) ∈ D₂ := Finset.mem_image.mpr ⟨0, h0D₁, Int.zero_ediv _⟩
  have hD₂_ne : D₂.Nonempty := ⟨0, h0D₂⟩
  have hcard_D₂ : D₂.card = D.card := (Finset.card_image_of_injOn hdiv_inj).trans hcard_D₁
  have hgcd_D₂ : D₂.gcd Int.natAbs = 1 := by
    rw [Finset.gcd_image]
    have hcongr : D₁.gcd (Int.natAbs ∘ (· / (g : ℤ))) = D₁.gcd (fun d ↦ d.natAbs / g) :=
      Finset.gcd_congr rfl fun d hd ↦ by
        have h1 : d.natAbs = g * (d / (g : ℤ)).natAbs := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs (hd_mul_div d hd).symm
        rw [Function.comp_apply, h1, Nat.mul_div_cancel_left _ hg_pos]
    rw [hcongr]
    exact Finset.gcd_div_eq_one hd₁_mem (Int.natAbs_ne_zero.mpr hd₁_ne0)
  have hmask_D₂ : ∀ ξ : ℝ, digitMask D₂ ((g : ℝ) * ξ) = digitMask D₁ ξ := by
    intro ξ
    rw [digitMask_def, digitMask_def, Finset.card_image_of_injOn hdiv_inj,
      Finset.sum_image hdiv_inj]
    congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmul_c : ((g : ℂ) * (((d / (g : ℤ) : ℤ) : ℝ) : ℂ)) = ((d : ℝ) : ℂ) := by
      exact_mod_cast hd_mul_div d hd
    congr 1; push_cast
    calc -(2 * (Real.pi : ℂ) * Complex.I * (((d / (g : ℤ) : ℤ) : ℝ) : ℂ) * ((g : ℂ) * (ξ : ℂ)))
        = -(2 * Real.pi * Complex.I * ((g : ℂ) * (((d / (g : ℤ) : ℤ) : ℝ) : ℂ)) * (ξ : ℂ)) := by
            ring
      _ = -(2 * Real.pi * Complex.I * ((d : ℝ) : ℂ) * (ξ : ℂ)) := by rw [hmul_c]
      _ = _ := by push_cast; ring
  have hft_D₂ : ∀ ξ : ℝ, fourierTransform (selfSimilarMeasure q D₁) ξ =
      fourierTransform (selfSimilarMeasure q D₂) ((g : ℝ) * ξ) := by
    intro ξ
    have hp₁ := (hasProd_digitMask_fourierTransform_selfSimilarMeasure hq hD₁_ne ξ).tendsto_prod_nat
    have hp₂ := (hasProd_digitMask_fourierTransform_selfSimilarMeasure hq hD₂_ne
      ((g : ℝ) * ξ)).tendsto_prod_nat
    refine tendsto_nhds_unique hp₁ (hp₂.congr fun n ↦ Finset.prod_congr rfl fun k _ ↦ ?_)
    rw [mul_div_assoc, hmask_D₂]
  have hgt_pos : 0 < g * t := Nat.mul_pos hg_pos ht_pos
  have hgt_had : IsHadamardTriple1D q D₂ (intScaleFinset ((g * t : ℕ) : ℤ) L) := by
    have hgt_ne : ((g * t : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hgt_pos.ne'
    have ht_ne : (t : ℤ) ≠ 0 := by omega
    have hcard_gt : D₂.card = (intScaleFinset ((g * t : ℕ) : ℤ) L).card := by
      rw [hcard_D₂, card_intScaleFinset_of_ne_zero hgt_ne, h.card_eq]
    rw [isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD₂_ne hcard_gt]
    intro ξ
    have hg_r_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_ne0
    let η : ℝ := ξ / (g : ℝ)
    have hparseval₁ := (isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD ht_had.card_eq).mp
      ht_had η
    rw [intScaleFinset_def, Finset.sum_image (fun _ _ _ _ heq ↦ mul_left_cancel₀ hgt_ne heq)]
    rw [intScaleFinset_def, Finset.sum_image (fun _ _ _ _ heq ↦ mul_left_cancel₀ ht_ne heq)]
      at hparseval₁
    rw [← hparseval₁]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have harg : (ξ + ((((g * t : ℕ) : ℤ) * l : ℤ) : ℝ)) / (q : ℝ) =
        (g : ℝ) * ((η + (((t : ℤ) * l : ℤ) : ℝ)) / (q : ℝ)) := by
      dsimp [η]; push_cast; field_simp [hg_r_ne]
    rw [harg, hmask_D₂, hmask_D₁]
  obtain ⟨ε, N, hε, hN, hsel⟩ := exists_two_translations_fourierTransform_ge_of_gcd_one
    (hcard_D₂ ▸ hmq) h0D₂ hgcd_D₂ hgt_pos hgt_had
  refine ⟨ε, N, hε, hN, fun x hx ↦ ?_⟩
  have hgx_mem : (g : ℝ) * x ∈ Set.Icc (0 : ℝ) ((g * t : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Set.mem_Icc]
    exact ⟨mul_nonneg (Nat.cast_nonneg g) hx.1,
      mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg g)⟩
  obtain ⟨u₁, u₂, hu_lt, hu₂_lt, hge₁, hge₂⟩ := hsel ((g : ℝ) * x) hgx_mem
  refine ⟨u₁, u₂, hu_lt, hu₂_lt, ?_, ?_⟩
  · rw [← hft_D₁, hft_D₂]; simpa [Nat.cast_mul, mul_add, mul_assoc] using hge₁
  · rw [← hft_D₁, hft_D₂]; simpa [Nat.cast_mul, mul_add, mul_assoc] using hge₂

/-! ### 3. Perturbed Two-Branch Translation Selection -/

/-- **Perturbation-stable translation selection**: for every Hadamard triple $(q, D, L)$ with
$2 \le \#D < q$ and every $t \in \mathcal{T}_+$, there exist $\varepsilon \in (0, 1/2)$,
$\delta \in (0, 1/4)$, $N \ge 1$ with $t q^{-N} < \delta / 4$, and a two-branch map
$\eta : \mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{N}$ whose values on $[0, t]$ satisfy
$\eta(x, 0) < \eta(x, 1) < q^N$, $|\widehat{\mu_{q,D}}(x + t\eta(x, j) + y)| \ge \varepsilon$ for
$|y| < \delta$, $\eta(x, 0) = 0$ for $x \le \delta$, $|\widehat{\mu_{q,D}}(v)| \ge 1/2$ for
$|v| < 2\delta$, and $0 < \eta(0, 1)$. -/
theorem exists_perturbed_translation_selection {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) (hm : 2 ≤ D.card) (hmq : D.card < q)
    {t : ℕ} (ht : t ∈ hadamardMultipliersPos q D L) :
    ∃ (ε δ : ℝ) (N : ℕ) (η : ℝ → Fin 2 → ℕ),
      0 < ε ∧ ε < 1 / 2 ∧
      0 < δ ∧ δ < 1 / 4 ∧
      1 ≤ N ∧ (t : ℝ) / (q : ℝ) ^ N < δ / 4 ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ),
        η x 0 < η x 1 ∧ η x 1 < q ^ N ∧
        (∀ (j : Fin 2) (y : ℝ), |y| < δ →
          ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (η x j : ℝ) + y)‖) ∧
        (x ≤ δ → η x 0 = 0)) ∧
      (∀ v : ℝ, |v| < 2 * δ →
        (1 / 2 : ℝ) ≤ ‖fourierTransform (selfSimilarMeasure q D) v‖) ∧
      0 < η 0 1 := by
  classical
  have hq : 2 ≤ q := h.two_le
  have hD : D.Nonempty := h.nonempty_left
  let μ := selfSimilarMeasure q D
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_selfSimilarMeasure hq hD
  obtain ⟨ε₀, N₀, hε₀_pos, hN₀_ge, hsel⟩ :=
    exists_two_translations_fourierTransform_ge h hm hmq ht
  let ε : ℝ := min ε₀ (1 / 4)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by norm_num)
  have hε_lt_half : ε < 1 / 2 := (min_le_right ε₀ (1 / 4)).trans_lt (by norm_num)
  have hε_le_ε₀ : ε ≤ ε₀ := min_le_left ε₀ (1 / 4)
  have huc := uniformContinuous_fourierTransform_selfSimilarMeasure hq hD
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp huc ε hε_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuous_iff.mp huc (1 / 2) (by norm_num)
  let δ : ℝ := min (min δ₁ (δ₂ / 2)) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos (half_pos hδ₂_pos)) (by norm_num)
  have hδ_lt : δ < 1 / 4 := (min_le_right _ (1 / 8)).trans_lt (by norm_num)
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_half_δ₂ : δ ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hv_bound : ∀ v : ℝ, |v| < 2 * δ → (1 / 2 : ℝ) ≤ ‖fourierTransform μ v‖ := by
    intro v hv
    have hclose := hδ₂ (by rw [Real.dist_eq, sub_zero]; linarith : dist v 0 < δ₂)
    rw [dist_eq_norm, fourierTransform_zero] at hclose
    have htri := norm_sub_norm_le (1 : ℂ) (fourierTransform μ v)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hpair : ∀ x : ℝ, ∃ u₁ u₂ : ℕ,
      (x ∈ Set.Icc (0 : ℝ) (t : ℝ) →
        u₁ < u₂ ∧ u₂ < q ^ N₀ ∧
        2 * ε₀ ≤ ‖fourierTransform μ (x + (t : ℝ) * (u₁ : ℝ))‖ ∧
        2 * ε₀ ≤ ‖fourierTransform μ (x + (t : ℝ) * (u₂ : ℝ))‖) := fun x ↦
    if hx : x ∈ Set.Icc (0 : ℝ) (t : ℝ) then
      let ⟨u₁, u₂, h1, h2, h3, h4⟩ := hsel x hx
      ⟨u₁, u₂, fun _ ↦ ⟨h1, h2, h3, h4⟩⟩
    else ⟨0, 1, fun hmem ↦ (hx hmem).elim⟩
  choose u₁ u₂ hu_spec using hpair
  let η : ℝ → Fin 2 → ℕ := fun x j ↦
    if j = 0 then (if x ≤ δ then 0 else u₁ x) else u₂ x
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have htend0 : Tendsto (fun n : ℕ ↦ (t : ℝ) / (q : ℝ) ^ n) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul (t : ℝ)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (htend0.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)))
  let N : ℕ := max N₀ N₁
  have hpert : ∀ {z y : ℝ}, 2 * ε₀ ≤ ‖fourierTransform μ z‖ → |y| < δ →
      ε ≤ ‖fourierTransform μ (z + y)‖ := by
    intro z y hz hy
    have hdist : dist (z + y) z < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left]; exact hy.trans_le hδ_le_δ₁
    have hclose := hδ₁ hdist
    rw [dist_eq_norm, norm_sub_rev] at hclose
    linarith [norm_sub_norm_le (fourierTransform μ z) (fourierTransform μ (z + y)), hε_le_ε₀]
  have hmain : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ),
      η x 0 < η x 1 ∧ η x 1 < q ^ N ∧
      (∀ (j : Fin 2) (y : ℝ), |y| < δ →
        ε ≤ ‖fourierTransform μ (x + (t : ℝ) * (η x j : ℝ) + y)‖) ∧
      (x ≤ δ → η x 0 = 0) := by
    intro x hx
    obtain ⟨hu_lt, hu₂_lt, hge₁, hge₂⟩ := hu_spec x hx
    refine ⟨by dsimp [η]; split_ifs <;> omega,
      by dsimp [η]; exact hu₂_lt.trans_le (Nat.pow_le_pow_right (by omega) (le_max_left N₀ N₁)),
      ?_, fun hxδ ↦ by dsimp [η]; simp [hxδ]⟩
    intro j y hy
    fin_cases j
    · change ε ≤ ‖fourierTransform μ (x + (t : ℝ) * (η x 0 : ℝ) + y)‖
      dsimp [η]; split_ifs with hxδ
      · rw [Nat.cast_zero, mul_zero, add_zero]
        have habs : |x + y| < 2 * δ := by
          linarith [abs_add_le x y, abs_of_nonneg hx.1]
        linarith [hv_bound (x + y) habs, min_le_right ε₀ (1 / 4)]
      · exact hpert hge₁ hy
    · change ε ≤ ‖fourierTransform μ (x + (t : ℝ) * (η x 1 : ℝ) + y)‖
      dsimp [η]; exact hpert hge₂ hy
  have hη01_pos : 0 < η 0 1 := by
    have hlt := (hmain 0 ⟨le_rfl, Nat.cast_nonneg t⟩).1; omega
  exact ⟨ε, δ, N, η, hε_pos, hε_lt_half, hδ_pos, hδ_lt,
    hN₀_ge.trans (le_max_left N₀ N₁), hN₁ N (le_max_right N₀ N₁), hmain, hv_bound, hη01_pos⟩

/-! ### 4. Normalized Frequency Digit Sets and Word-Evaluation Sumsets -/

/-- **Normalization of frequency digit sets**: every one-dimensional Hadamard triple $(q, D, L)$
with $\#D < q$ admits a partner $L' \subseteq \{0, \dots, q - 2\}$ containing $0$ with
$\#L' = \#L$, $(q, D, L')$ a Hadamard triple, and $\mathcal{T}(q, D, L') = \mathcal{T}(q, D, L)$. -/
theorem exists_normalized_hadamardTriple1D {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) (hmq : D.card < q) :
    ∃ L' : Finset ℤ,
      (0 : ℤ) ∈ L' ∧
      (∀ l ∈ L', 0 ≤ l ∧ l ≤ (q : ℤ) - 2) ∧
      L'.card = L.card ∧
      IsHadamardTriple1D q D L' ∧
      hadamardMultipliers q D L' = hadamardMultipliers q D L := by
  have hq : 2 ≤ q := h.two_le
  have hD : D.Nonempty := h.nonempty_left
  have hL : L.Nonempty := h.nonempty_right
  have hq_zpos : (0 : ℤ) < q := by omega
  have hq_rpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  let R : Finset ℤ := L.image (· % (q : ℤ))
  have hR_card : R.card = L.card := Finset.card_image_of_injOn h.injOn_emod
  have hex_gap : ∃ c ∈ R, (c - 1) % (q : ℤ) ∉ R := by
    by_contra hall; push Not at hall
    have hR_ne : R.Nonempty := Finset.image_nonempty.mpr hL
    obtain ⟨c₀, hc₀⟩ := hR_ne
    have hstep : ∀ k : ℕ, (c₀ - (k : ℤ)) % (q : ℤ) ∈ R := by
      intro k
      induction k with
      | zero =>
        obtain ⟨l₀, _, rfl⟩ := Finset.mem_image.mp hc₀
        simpa [Int.emod_emod] using hc₀
      | succ k ih =>
        have h1 := hall _ ih
        have hmod_eq : ((c₀ - (k : ℤ)) % (q : ℤ) - 1) % (q : ℤ) =
            (c₀ - ((k + 1 : ℕ) : ℤ)) % (q : ℤ) := by
          rw [Int.sub_emod ((c₀ - (k : ℤ)) % (q : ℤ)) 1, Int.emod_emod, ← Int.sub_emod]
          congr 1; push_cast; ring
        rwa [hmod_eq] at h1
    let f : ℕ → ℤ := fun k ↦ (c₀ - (k : ℤ)) % (q : ℤ)
    have hf_sub : (Finset.range q).image f ⊆ R := fun y hy ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy; exact hstep k
    have hf_inj : (Finset.range q : Set ℕ).InjOn f := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁_lt := Finset.mem_range.mp hk₁
      have hk₂_lt := Finset.mem_range.mp hk₂
      have hdvd : (q : ℤ) ∣ (k₂ : ℤ) - (k₁ : ℤ) := by
        rw [show (k₂ : ℤ) - (k₁ : ℤ) = (c₀ - (k₁ : ℤ)) - (c₀ - (k₂ : ℤ)) by ring]
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
      have hz := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
      omega
    have hcard_ge : q ≤ R.card := by
      calc q = (Finset.range q).card := (Finset.card_range q).symm
        _ = ((Finset.range q).image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ R.card := Finset.card_le_card hf_sub
    have hL_lt : L.card < q := h.card_eq ▸ hmq
    omega
  obtain ⟨c, hcR, hc_gap⟩ := hex_gap
  let shiftMod : ℤ → ℤ := fun l ↦ (l - c) % (q : ℤ)
  let L' : Finset ℤ := L.image shiftMod
  have h0_mem : (0 : ℤ) ∈ L' := by
    obtain ⟨l₀, hl₀, hl₀_mod⟩ := Finset.mem_image.mp hcR
    refine Finset.mem_image.mpr ⟨l₀, hl₀, ?_⟩
    dsimp [shiftMod]
    have hc_mod : c % (q : ℤ) = c := by rw [← hl₀_mod, Int.emod_emod]
    rw [Int.sub_emod, hl₀_mod, hc_mod, sub_self, Int.zero_emod]
  have hL'_bounds : ∀ a ∈ L', 0 ≤ a ∧ a ≤ (q : ℤ) - 2 := by
    intro a ha
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ha
    dsimp [shiftMod]
    have hnn : 0 ≤ (l - c) % (q : ℤ) := Int.emod_nonneg _ hq_zpos.ne'
    have hlt : (l - c) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq_zpos
    refine ⟨hnn, ?_⟩
    by_contra hgt
    have heq_q1 : (l - c) % (q : ℤ) = (q : ℤ) - 1 := by omega
    have hmod_eq : l % (q : ℤ) = (c - 1) % (q : ℤ) := by
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ?_
      rw [show l - (c - 1) = (l - c) + 1 by ring, Int.add_emod, heq_q1,
        Int.emod_eq_of_lt zero_le_one (by omega), show (q : ℤ) - 1 + 1 = (q : ℤ) by ring,
        Int.emod_self]
    exact hc_gap (hmod_eq ▸ Finset.mem_image_of_mem _ hl)
  have hshift_inj : (L : Set ℤ).InjOn shiftMod := by
    intro l₁ hl₁ l₂ hl₂ heq
    dsimp [shiftMod] at heq
    have h1 : ((l₁ - c) + c) % (q : ℤ) = ((l₂ - c) + c) % (q : ℤ) := by
      rw [Int.add_emod, heq, ← Int.add_emod]
    exact h.injOn_emod hl₁ hl₂ (by simpa using h1)
  have hL'_card : L'.card = L.card := Finset.card_image_of_injOn hshift_inj
  have hmult_eq : hadamardMultipliers q D L' = hadamardMultipliers q D L := by
    ext t
    simp only [mem_hadamardMultipliers_iff]
    by_cases ht0 : t = 0
    · subst ht0
      have hscale0 : ∀ {S : Finset ℤ}, S.Nonempty → intScaleFinset 0 S = {0} := by
        intro S ⟨s₀, hs₀⟩
        ext x; simp only [intScaleFinset_def, Finset.mem_image, zero_mul, Finset.mem_singleton]
        exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨s₀, hs₀, hx.symm⟩⟩
      rw [hscale0 ⟨0, h0_mem⟩, hscale0 hL]
    · have hc1 : D.card = (intScaleFinset t L').card := by
        rw [card_intScaleFinset_of_ne_zero ht0, hL'_card, h.card_eq]
      have hc2 : D.card = (intScaleFinset t L).card := by
        rw [card_intScaleFinset_of_ne_zero ht0, h.card_eq]
      rw [isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD hc1,
        isHadamardTriple1D_iff_sum_norm_digitMask_sq_eq_one hq hD hc2]
      have hsum_rel : ∀ ξ : ℝ,
          ∑ a ∈ intScaleFinset t L', ‖digitMask D ((ξ + (a : ℝ)) / (q : ℝ))‖ ^ 2 =
            ∑ b ∈ intScaleFinset t L,
              ‖digitMask D (((ξ - (t : ℝ) * (c : ℝ)) + (b : ℝ)) / (q : ℝ))‖ ^ 2 := by
        intro ξ
        rw [intScaleFinset_def, Finset.sum_image fun _ _ _ _ heq ↦ mul_left_cancel₀ ht0 heq,
          Finset.sum_image hshift_inj, intScaleFinset_def,
          Finset.sum_image fun _ _ _ _ heq ↦ mul_left_cancel₀ ht0 heq]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hdecomp : shiftMod l = (l - c) - (q : ℤ) * ((l - c) / (q : ℤ)) := by
          dsimp [shiftMod]; linarith [Int.emod_add_mul_ediv (l - c) (q : ℤ)]
        have harg : (ξ + ((t * shiftMod l : ℤ) : ℝ)) / (q : ℝ) =
            ((ξ - (t : ℝ) * (c : ℝ)) + ((t * l : ℤ) : ℝ)) / (q : ℝ) +
              ((-t * ((l - c) / (q : ℤ)) : ℤ) : ℝ) := by
          rw [hdecomp]; push_cast; field_simp [hq_rpos.ne']; ring
        rw [harg, digitMask_add_int]
      exact ⟨fun h1 η ↦ by simpa [add_sub_cancel_right] using
          (hsum_rel (η + (t : ℝ) * (c : ℝ))).symm.trans (h1 (η + (t : ℝ) * (c : ℝ))),
        fun h2 ξ ↦ (hsum_rel ξ).trans (h2 (ξ - (t : ℝ) * (c : ℝ)))⟩
  have hL'_had : IsHadamardTriple1D q D L' := by
    simpa [mem_hadamardMultipliers_iff] using
      (hmult_eq ▸ one_mem_hadamardMultipliers h : (1 : ℤ) ∈ hadamardMultipliers q D L')
  exact ⟨L', h0_mem, hL'_bounds, hL'_card, hL'_had, hmult_eq⟩

/-- **Normalized digit map associated with a Hadamard triple**: for any one-dimensional Hadamard
triple $(q, D, L)$ with $2 \le \#D < q$, there exists a strictly increasing digit map
$l : \mathrm{Fin}\,\#D \to \mathbb{N}$ satisfying `IsNormalizedDigitMap q D.card l` whose integer
range forms a Hadamard partner of $(q, D)$ with the same multiplier set as $L$. -/
theorem exists_normalizedDigitMap_of_isHadamardTriple1D {q : ℕ} {D L : Finset ℤ}
    (h : IsHadamardTriple1D q D L) (hm : 2 ≤ D.card) (hmq : D.card < q) :
    ∃ l : Fin D.card → ℕ, IsNormalizedDigitMap q D.card l ∧
      IsHadamardTriple1D q D (Finset.univ.image fun i : Fin D.card ↦ (l i : ℤ)) ∧
      hadamardMultipliers q D (Finset.univ.image fun i : Fin D.card ↦ (l i : ℤ)) =
        hadamardMultipliers q D L := by
  have hq : 2 ≤ q := h.two_le
  obtain ⟨L', h0L', hL'_bd, hL'_card, hL'_had, hL'_mult⟩ := exists_normalized_hadamardTriple1D h hmq
  let Lnat : Finset ℕ := L'.image Int.toNat
  have htoNat_inj : (L' : Set ℤ).InjOn Int.toNat := fun a ha b hb heq ↦ by
    have hc := congrArg (Nat.cast (R := ℤ)) heq
    rwa [Int.toNat_of_nonneg (hL'_bd a ha).1, Int.toNat_of_nonneg (hL'_bd b hb).1] at hc
  have hLnat_card : Lnat.card = D.card :=
    (Finset.card_image_of_injOn htoNat_inj).trans (hL'_card.trans h.card_eq.symm)
  let e : Fin D.card ↪o ℕ := Lnat.orderEmbOfFin hLnat_card
  let l : Fin D.card → ℕ := fun i ↦ e i
  have himg_nat : Finset.univ.image l = Lnat := Finset.coe_injective (by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin Lnat hLnat_card)
  have himg_int : (Finset.univ.image fun i : Fin D.card ↦ (l i : ℤ)) = L' := by
    rw [show (Finset.univ.image fun i : Fin D.card ↦ (l i : ℤ)) =
      (Finset.univ.image l).image ((↑) : ℕ → ℤ) by ext z; simp, himg_nat]
    ext z; simp only [Lnat, Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rwa [Int.toNat_of_nonneg (hL'_bd a ha).1],
      fun hz ↦ ⟨z.toNat, ⟨z, hz, rfl⟩, Int.toNat_of_nonneg (hL'_bd z hz).1⟩⟩
  have hl_zero : ∀ h0 : 0 < D.card, l ⟨0, h0⟩ = 0 := fun h0 ↦ by
    have h0_mem_nat : 0 ∈ Finset.univ.image l := by
      rw [himg_nat]; exact Finset.mem_image.mpr ⟨0, h0L', rfl⟩
    obtain ⟨j, _, hj0⟩ := Finset.mem_image.mp h0_mem_nat
    have hle : l ⟨0, h0⟩ ≤ l j := e.monotone (show (⟨0, h0⟩ : Fin D.card) ≤ j from Nat.zero_le j.1)
    omega
  have hl_le : ∀ i : Fin D.card, l i ≤ q - 2 := fun i ↦ by
    have hi_mem : l i ∈ Lnat := by
      rw [← himg_nat]; exact Finset.mem_image_of_mem l (Finset.mem_univ i)
    obtain ⟨a, ha, ha_eq⟩ := Finset.mem_image.mp hi_mem
    exact Int.ofNat_le.mp (by
      rw [← ha_eq, Int.toNat_of_nonneg (hL'_bd a ha).1, Nat.cast_sub hq]; exact (hL'_bd a ha).2)
  exact ⟨l, ⟨hm, hmq, e.strictMono, hl_zero, hl_le⟩, himg_int ▸ hL'_had, himg_int ▸ hL'_mult⟩

/-- **Bridge between `digitSumFinset` and `fullDigitFinset`**: for every digit map
$l : \mathrm{Fin}\,m \to \mathbb{N}$ and stage $n \in \mathbb{N}$, the base-$q$ integer sumset
$L + qL + \dots + q^{n-1} L$ for $L = \{l_0, \dots, l_{m-1}\}$ equals the cast image of
`fullDigitFinset q l n`. -/
theorem digitSumFinset_eq_image_fullDigitFinset (q : ℕ) {m : ℕ} (l : Fin m → ℕ) (n : ℕ) :
    digitSumFinset q (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)) n =
      (fullDigitFinset q l n).image ((↑) : ℕ → ℤ) := by
  induction n with
  | zero =>
    ext z; simp only [digitSumFinset_zero, fullDigitFinset_def, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro rfl; exact ⟨0, ⟨emptyWord m, wordEval_empty q m l⟩, rfl⟩,
      by rintro ⟨_, ⟨w, rfl⟩, rfl⟩; rw [Subsingleton.elim w (emptyWord m), wordEval_empty]; rfl⟩
  | succ n ih =>
    rw [digitSumFinset_succ, ih]; ext z
    simp only [fullDigitFinset_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, _, ⟨_, ⟨J', rfl⟩, rfl⟩, rfl⟩
      let J : DigitWord m (n + 1) := Fin.cons i J'
      have hsplit : wordEval q l J = l i + q * wordEval q l J' := by
        rw [wordEval_def, Fin.sum_univ_succ]; simp only [J, Fin.val_zero, pow_zero, mul_one,
          Fin.cons_zero, Fin.cons_succ, Fin.val_succ, pow_succ', wordEval_def, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact ⟨wordEval q l J, ⟨J, rfl⟩, by rw [hsplit]; push_cast; rfl⟩
    · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
      let J' : DigitWord m n := fun r ↦ J r.succ
      have hsplit : wordEval q l J = l (J 0) + q * wordEval q l J' := by
        rw [wordEval_def, Fin.sum_univ_succ]; simp only [J', Fin.val_zero, pow_zero, mul_one,
          Fin.val_succ, pow_succ', wordEval_def, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact ⟨(l (J 0) : ℤ), ⟨J 0, rfl⟩, (wordEval q l J' : ℤ),
        ⟨wordEval q l J', ⟨J', rfl⟩, rfl⟩, by rw [hsplit]; push_cast; rfl⟩

/-! ### 5. Stage-Frequency Selection Map and Tail Fourier Bounds -/

/-- Stage-frequency extension $\psi_n^{(t)}(J, i) = T_n(J) + q^n \eta(t q^{-n} T_n(J), i)$. -/
def psiFreq (q : ℕ) {m n : ℕ} (l : Fin m → ℕ) (t : ℕ) (η : ℝ → Fin 2 → ℕ)
    (J : DigitWord m n) (i : Fin 2) : ℕ :=
  wordEval q l J + q ^ n * η ((t : ℝ) * (wordEval q l J : ℝ) / (q : ℝ) ^ n) i

lemma psiFreq_def (q : ℕ) {m n : ℕ} (l : Fin m → ℕ) (t : ℕ) (η : ℝ → Fin 2 → ℕ)
    (J : DigitWord m n) (i : Fin 2) : psiFreq q l t η J i =
      wordEval q l J + q ^ n * η ((t : ℝ) * (wordEval q l J : ℝ) / (q : ℝ) ^ n) i := rfl

/-- Congruence $\psi_n^{(t)}(J, i) \bmod q^n = T_n(J) \bmod q^n$. -/
@[simp] theorem psiFreq_mod_pow (q : ℕ) {m n : ℕ} (l : Fin m → ℕ) (t : ℕ)
    (η : ℝ → Fin 2 → ℕ) (J : DigitWord m n) (i : Fin 2) :
    psiFreq q l t η J i % q ^ n = wordEval q l J % q ^ n := by
  rw [psiFreq_def, add_comm, Nat.mul_add_mod]

theorem psiFreq_mod_pow_eq_wordEval {q m n : ℕ} (hq : 2 ≤ q) {l : Fin m → ℕ}
    (hl : ∀ k : Fin m, l k ≤ q - 2) (t : ℕ) (η : ℝ → Fin 2 → ℕ)
    (J : DigitWord m n) (i : Fin 2) : psiFreq q l t η J i % q ^ n = wordEval q l J := by
  rw [psiFreq_mod_pow, Nat.mod_eq_of_lt (wordEval_lt_pow hq hl J)]

theorem mul_wordEval_div_pow_mem_Icc {q m n : ℕ} (hq : 2 ≤ q) {l : Fin m → ℕ}
    (hl : ∀ k : Fin m, l k ≤ q - 2) (t : ℕ) (J : DigitWord m n) :
    (t : ℝ) * (wordEval q l J : ℝ) / (q : ℝ) ^ n ∈ Set.Icc (0 : ℝ) (t : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast (show 0 < q by omega)) n
  have hlt : (wordEval q l J : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast (wordEval_lt_pow hq hl J).le
  exact ⟨by positivity,
    (div_le_iff₀ hq_pos).mpr (mul_le_mul_of_nonneg_left hlt (Nat.cast_nonneg t))⟩

/-- Perturbed Fourier lower bound $|\widehat{\mu_{q,D}}(y + t q^{-n} \psi_n^{(t)}(J, i))| \ge
\varepsilon$ for $|y| < \delta$. -/
theorem norm_fourierTransform_psiFreq_ge {q m n : ℕ} (hq : 2 ≤ q) (D : Finset ℤ)
    {l : Fin m → ℕ} (hl : ∀ k : Fin m, l k ≤ q - 2) {t : ℕ} {ε δ : ℝ} {η : ℝ → Fin 2 → ℕ}
    (hη : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), ∀ (j : Fin 2) (y : ℝ), |y| < δ →
      ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (η x j : ℝ) + y)‖)
    (J : DigitWord m n) (i : Fin 2) {y : ℝ} (hy : |y| < δ) :
    ε ≤ ‖fourierTransform (selfSimilarMeasure q D)
      (y + (t : ℝ) * (psiFreq q l t η J i : ℝ) / (q : ℝ) ^ n)‖ := by
  let x : ℝ := (t : ℝ) * (wordEval q l J : ℝ) / (q : ℝ) ^ n
  have hx : x ∈ Set.Icc (0 : ℝ) (t : ℝ) := mul_wordEval_div_pow_mem_Icc hq hl t J
  have hqn_ne : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
  have harg : y + (t : ℝ) * (psiFreq q l t η J i : ℝ) / (q : ℝ) ^ n =
      x + (t : ℝ) * (η x i : ℝ) + y := by
    dsimp [x]; rw [psiFreq_def]; push_cast; field_simp [hqn_ne]; ring
  rw [harg]; exact hη x hx i y hy

/-- Zero-carry retention $\psi_n^{(t)}(J, 0) = T_n(J)$ when $t q^{-n} T_n(J) \le \delta$. -/
theorem psiFreq_zero_of_le_delta {q m n : ℕ} (hq : 2 ≤ q) {l : Fin m → ℕ}
    (hl : ∀ k : Fin m, l k ≤ q - 2) {t : ℕ} {δ : ℝ} {η : ℝ → Fin 2 → ℕ}
    (hη0 : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), x ≤ δ → η x 0 = 0)
    {J : DigitWord m n} (hle : (t : ℝ) * (wordEval q l J : ℝ) / (q : ℝ) ^ n ≤ δ) :
    psiFreq q l t η J 0 = wordEval q l J := by
  rw [psiFreq_def, hη0 _ (mul_wordEval_div_pow_mem_Icc hq hl t J) hle, mul_zero, add_zero]

/-- **Lacunary power-shift Fourier lower bound**: if $x \in [0, t]$, $|y| < \delta$, and
$z = x + y + t \eta(x, j)$, then for any lower bound $R_0 \in \mathbb{N}$ there exists $r \ge R_0$
such that $|\widehat{\mu_{q,D}}(z + t q^{r'} \eta(0, 1))| \ge \varepsilon^2$ for every
$r' \ge r$. -/
theorem exists_pow_shift_fourierTransform_ge_sq {q : ℕ} (hq : 2 ≤ q) {D : Finset ℤ}
    (hD : D.Nonempty) {t : ℕ} {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {η : ℝ → Fin 2 → ℕ}
    (hη : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), ∀ (j : Fin 2) (y : ℝ), |y| < δ →
      ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (η x j : ℝ) + y)‖)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (t : ℝ)) {y : ℝ} (hy : |y| < δ) (j : Fin 2) (R₀ : ℕ) :
    ∃ r : ℕ, R₀ ≤ r ∧ ∀ r' : ℕ, r ≤ r' →
      ε ^ 2 ≤ ‖fourierTransform (selfSimilarMeasure q D)
        (x + y + (t : ℝ) * (η x j : ℝ) + (t : ℝ) * (q : ℝ) ^ r' * (η 0 1 : ℝ))‖ := by
  let z : ℝ := x + y + (t : ℝ) * (η x j : ℝ)
  have hz_ge : ε ≤ ‖fourierTransform (selfSimilarMeasure q D) z‖ := by
    rw [show z = x + (t : ℝ) * (η x j : ℝ) + y by dsimp [z]; ring]
    exact hη x hx j y hy
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have htend0 : Tendsto (fun r : ℕ ↦ |z| / (q : ℝ) ^ r) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv, ← inv_pow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
      (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul |z|
  obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hδ))
  refine ⟨max R₀ r₁, le_max_left R₀ r₁, fun r' hr' ↦ ?_⟩
  have hz_div_lt : |z / (q : ℝ) ^ r'| < δ := by
    rw [abs_div, abs_of_pos (pow_pos hq_pos r')]
    exact (div_le_div_of_nonneg_left (abs_nonneg z) (pow_pos hq_pos r₁)
      (pow_le_pow_right₀ hq_gt1.le ((le_max_right R₀ r₁).trans hr'))).trans_lt (hr₁ r₁ le_rfl)
  have hshift_eq : z + (t : ℝ) * (q : ℝ) ^ r' * (η 0 1 : ℝ) =
      z + (q : ℝ) ^ r' * (((t : ℤ) * (η 0 1 : ℤ) : ℤ) : ℝ) := by push_cast; ring
  change ε ^ 2 ≤ ‖fourierTransform (selfSimilarMeasure q D)
    (z + (t : ℝ) * (q : ℝ) ^ r' * (η 0 1 : ℝ))‖
  rw [hshift_eq, fourierTransform_selfSimilarMeasure_eq_mul hq hD r', norm_mul,
    fourierTransform_selfSimilarPartialMeasure_periodic (by omega)]
  have hpart_ge : ε ≤ ‖fourierTransform (selfSimilarPartialMeasure q D r') z‖ :=
    hz_ge.trans (norm_fourierTransform_selfSimilarMeasure_le_partial hq hD r' z)
  have htail_eq : (z + (q : ℝ) ^ r' * (((t : ℤ) * (η 0 1 : ℤ) : ℤ) : ℝ)) / (q : ℝ) ^ r' =
      (0 : ℝ) + (t : ℝ) * (η 0 1 : ℝ) + z / (q : ℝ) ^ r' := by
    push_cast; rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero r' hq_pos.ne')]; ring
  rw [htail_eq, sq]
  exact mul_le_mul hpart_ge
    (hη 0 ⟨le_rfl, Nat.cast_nonneg t⟩ 1 (z / (q : ℝ) ^ r') hz_div_lt) hε (norm_nonneg _)

end Papers.arxiv_2610_26146
