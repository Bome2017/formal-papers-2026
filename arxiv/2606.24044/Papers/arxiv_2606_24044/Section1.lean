module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludovick Bouthat, Pierre-Olivier Parisé,
   "Weighted Hardy Inequalities for Nested Averages", arXiv:2606.24044 (v1),
   https://arxiv.org/abs/2606.24044. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Discrete
public import PaperLib.MeasureTheory.Measure.SemifiniteDual
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Count

/-!
# Nested-Average Hardy Operators and Background Theorem of Vincent–Sohani

Shared nested-partition Hardy functionals (`nestedUnion`, `eHardyMeasureLHS`, `eHardyMeasureRHS`,
`weightSeq`) and formalization under standard Lean axioms of the background theorem of Vincent
and Sohani (2025) and Bouthat–Mashreghi–Morneau-Guérin (2023) for weighted Hardy averages over
nested measurable partitions.

## Main declarations

- `Papers.«arxiv-2606.24044».nestedUnion`: cumulative prefix union `⋃ k ≤ n, X_set k`.
- `Papers.«arxiv-2606.24044».eHardyMeasureLHS`,
  `Papers.«arxiv-2606.24044».eHardyMeasureRHS`: extended left- and right-hand seminorms of the
  weighted nested-average Hardy inequality across `1 ≤ p ≤ q ≤ ∞`.
- `Papers.«arxiv-2606.24044».weightSeq`, `Papers.«arxiv-2606.24044».weightSeq_one`,
  `Papers.«arxiv-2606.24044».weightSeq_of_one_lt`,
  `Papers.«arxiv-2606.24044».weightSeq_top`: partition weight sequence `w_n` (`L^{p'}` norm on
  `X_n` for `p > 1`, `L^∞` essential supremum on `X_n` for `p = 1`).
- `Papers.«arxiv-2606.24044».vincentSohaniConst`,
  `Papers.«arxiv-2606.24044».eHardyMeasureLHS_one_le_vincentSohani`,
  `Papers.«arxiv-2606.24044».vincentSohani_theorem`,
  `Papers.«arxiv-2606.24044».bouthat2023_discrete_hardy`: background inequalities of Vincent–Sohani
  and Bouthat–Mashreghi–Morneau-Guérin.

## Source correspondence

- `arXiv:2606.24044v1`:
  Section 1 (Theorem 1 and the nested-average Hardy inequality) and Section 2 (block weight
  sequence `w_n`).
-/

public section

namespace Papers.arxiv_2606_24044

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- Discrete measurable space structure on `ℕ+` scoped to `Papers.«arxiv-2606.24044»`. -/
scoped instance instMeasurableSpacePNat : MeasurableSpace ℕ+ := ⊤

/-- Discrete measurable-set property on `ℕ+` scoped to `Papers.«arxiv-2606.24044»`. -/
scoped instance instDiscreteMeasurableSpacePNat : DiscreteMeasurableSpace ℕ+ :=
  ⟨fun _ ↦ trivial⟩

/-! ### Shared Nested-Partition Hardy Definitions -/

/-- Cumulative prefix union `X^{(n)} = ⋃_{k ≤ n} X_k` of a countable family `X_set : ℕ → Set X`. -/
@[expose] noncomputable def nestedUnion {X : Type*} (X_set : ℕ → Set X) (n : ℕ) : Set X :=
  ⋃ k ∈ Finset.Iic n, X_set k

theorem nestedUnion_def {X : Type*} (X_set : ℕ → Set X) (n : ℕ) :
    nestedUnion X_set n = ⋃ k ∈ Finset.Iic n, X_set k :=
  rfl

/-- Each cumulative prefix union `nestedUnion X_set n` of measurable sets is measurable. -/
theorem measurableSet_nestedUnion {X : Type*} [MeasurableSpace X] {X_set : ℕ → Set X}
    (hXm : ∀ k, MeasurableSet (X_set k)) (n : ℕ) :
    MeasurableSet (nestedUnion X_set n) :=
  Finset.measurableSet_biUnion (Finset.Iic n) fun k _ ↦ hXm k

/-- Lebesgue integral over `nestedUnion X_set n` splits into the finite sum over `k ≤ n` for
pairwise disjoint measurable blocks. -/
theorem setLIntegral_nestedUnion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j)) (n : ℕ) (g : X → ℝ≥0∞) :
    ∫⁻ x in nestedUnion X_set n, g x ∂μ = ∑ k ∈ Finset.Iic n, ∫⁻ x in X_set k, g x ∂μ :=
  lintegral_biUnion_finset (fun _ _ _ _ hij ↦ hXd hij) (fun k _ ↦ hXm k) g

/-- Left-hand `ℓ^q(b)` seminorm of the weighted nested-average operator across `1 ≤ q ≤ ∞`. -/
@[expose] noncomputable def eHardyMeasureLHS {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (q : ℝ≥0∞)
    (m f : X → 𝕜) : ℝ≥0∞ :=
  weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) q

theorem eHardyMeasureLHS_def {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b M : ℕ → ℝ≥0∞) (q : ℝ≥0∞)
    (m f : X → 𝕜) :
    eHardyMeasureLHS μ X_set b M q m f =
      weightedSeqELpNorm b (fun n ↦ (M n)⁻¹ * ‖∫ x in nestedUnion X_set n, m x * f x ∂μ‖ₑ) q :=
  rfl

/-- Right-hand `ℓ^p(b; L^p(X_n))` seminorm of the weighted nested-average Hardy inequality
across `1 ≤ p ≤ ∞`. -/
@[expose] noncomputable def eHardyMeasureRHS {X 𝕜 : Type*} [MeasurableSpace X]
    [NormedAddCommGroup 𝕜] (μ : Measure X) (X_set : ℕ → Set X) (b : ℕ → ℝ≥0∞)
    (p : ℝ≥0∞) (f : X → 𝕜) : ℝ≥0∞ :=
  weightedSeqELpNorm b (fun n ↦ eLpNorm f p (μ.restrict (X_set n))) p

theorem eHardyMeasureRHS_def {X 𝕜 : Type*} [MeasurableSpace X] [NormedAddCommGroup 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (b : ℕ → ℝ≥0∞) (p : ℝ≥0∞) (f : X → 𝕜) :
    eHardyMeasureRHS μ X_set b p f =
      weightedSeqELpNorm b (fun n ↦ eLpNorm f p (μ.restrict (X_set n))) p :=
  rfl

/-- Partition weight sequence `w_n = ‖m‖_{L^{p'}(X_n, μ)}` (equal to `(∫_{X_n} |m|^{p'} dμ)^{1/p'}`
for `1 < p < ∞`, `∫_{X_n} |m| dμ` for `p = ∞`, and `essSup_{X_n} |m|` for `p = 1`). -/
@[expose] noncomputable def weightSeq {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (m : X → 𝕜) (p : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  eLpNorm m (ENNReal.conjExponent p) (μ.restrict (X_set n))

theorem weightSeq_def {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) (m : X → 𝕜) (p : ℝ≥0∞) (n : ℕ) :
    weightSeq μ X_set m p n = eLpNorm m (ENNReal.conjExponent p) (μ.restrict (X_set n)) :=
  rfl

/-- At `p = 1`, `weightSeq` equals the essential supremum `essSup_{x ∈ X_n} ‖m x‖ₑ`. -/
theorem weightSeq_one {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) {m : X → 𝕜} {n : ℕ}
    (hm : AEStronglyMeasurable m (μ.restrict (X_set n))) :
    weightSeq μ X_set m 1 n = eLpNormEssSup m (μ.restrict (X_set n)) := by
  have hconj : ENNReal.conjExponent 1 = ∞ := by simp [ENNReal.conjExponent]
  rw [weightSeq_def, hconj, eLpNorm_exponent_top hm]

/-- At `p = ∞`, `weightSeq` equals the `L^1` integral `∫⁻ x in X_set n, ‖m x‖ₑ ∂μ`. -/
theorem weightSeq_top {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) {m : X → 𝕜} {n : ℕ}
    (hm : AEStronglyMeasurable m (μ.restrict (X_set n))) :
    weightSeq μ X_set m ∞ n = ∫⁻ x in X_set n, ‖m x‖ₑ ∂μ := by
  have hconj : ENNReal.conjExponent ∞ = 1 := by simp [ENNReal.conjExponent]
  rw [weightSeq_def, hconj, eLpNorm_one_eq_lintegral_eNorm hm]

/-- For `p > 1` (including `p = ∞`), `weightSeq` equals
`(∫⁻ x in X_n, ‖m x‖ₑ ^ p' ∂μ) ^ (1 / p')`. -/
theorem weightSeq_of_one_lt {X 𝕜 : Type*} [MeasurableSpace X] [RCLike 𝕜]
    (μ : Measure X) (X_set : ℕ → Set X) {m : X → 𝕜} {p : ℝ≥0∞}
    (hp1 : 1 < p) {n : ℕ}
    (hm : AEStronglyMeasurable m (μ.restrict (X_set n))) :
    weightSeq μ X_set m p n =
      (∫⁻ x in X_set n, ‖m x‖ₑ ^ (ENNReal.conjExponent p).toReal ∂μ) ^
        (1 / (ENNReal.conjExponent p).toReal) := by
  have hc : p.HolderConjugate (ENNReal.conjExponent p) := .conjExponent hp1.le
  have hqt : ENNReal.conjExponent p ≠ ∞ := fun h ↦
    hp1.ne' (inv_involutive.injective (by simpa [h] using hc.inv_add_inv_eq_one))
  rw [weightSeq_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hc.symm.ne_zero hqt hm]

/-- For unit weights `b ≡ 1` on a measurable partition of `X`, the right-hand seminorm
`eHardyMeasureRHS μ X_set 1 p f` coincides with `‖f‖_{L^p(μ)}` across `1 ≤ p ≤ ∞`. -/
theorem eHardyMeasureRHS_one_eq_eLpNorm {X 𝕜 : Type*} [MeasurableSpace X]
    [NormedAddCommGroup 𝕜] (μ : Measure X) {X_set : ℕ → Set X}
    (hXm : ∀ k, MeasurableSet (X_set k)) (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j))
    (hXu : ⋃ k, X_set k = univ) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : X → 𝕜}
    (hf : AEStronglyMeasurable f μ) :
    eHardyMeasureRHS μ X_set 1 p f = eLpNorm f p μ := by
  rw [eHardyMeasureRHS_def]
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp only [weightedSeqELpNorm_top, Pi.one_apply, one_ne_zero, ↓reduceIte]
    refine le_antisymm (iSup_le fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self) ?_
    calc eLpNorm f ∞ μ
        = eLpNorm f ∞ (μ.restrict univ) := by rw [Measure.restrict_univ]
      _ = eLpNorm f ∞ (μ.restrict (⋃ k, X_set k)) := by rw [hXu]
      _ ≤ ⨆ k, eLpNorm f ∞ (μ.restrict (X_set k)) := by
          rw [eLpNorm_exponent_top hf.restrict]
          refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
          rw [ae_restrict_iff' (MeasurableSet.iUnion hXm), ae_iff]
          have hnull : μ {x | ¬ (x ∈ ⋃ k, X_set k →
              ‖f x‖ₑ ≤ ⨆ k, eLpNorm f ∞ (μ.restrict (X_set k)))} = 0 := by
            let B : ℕ → Set X := fun k ↦
              {x | ¬ (x ∈ X_set k → ‖f x‖ₑ ≤ ⨆ m, eLpNorm f ∞ (μ.restrict (X_set m)))}
            refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null (s := B) fun k ↦ ?_)
            · obtain ⟨hxU, hxgt⟩ := not_imp.mp hx
              obtain ⟨k, hxk⟩ := mem_iUnion.mp hxU
              exact mem_iUnion.mpr ⟨k, fun hle ↦ hxgt (hle hxk)⟩
            · have hk_ae : ∀ᵐ x ∂μ.restrict (X_set k),
                  ‖f x‖ₑ ≤ eLpNorm f ∞ (μ.restrict (X_set k)) := by
                rw [eLpNorm_exponent_top (hf.mono_measure Measure.restrict_le_self)]
                exact ae_le_eLpNormEssSup
              rw [ae_restrict_iff' (hXm k), ae_iff] at hk_ae
              refine measure_mono_null (s := B k) ?_ hk_ae
              intro x hx
              rw [mem_ofPred_eq] at hx ⊢
              intro hle
              exact hx fun hxk ↦
                (hle hxk).trans (le_iSup (fun m ↦ eLpNorm f ∞ (μ.restrict (X_set m))) k)
          exact hnull
  · have hp0 : 0 < p.toReal := one_pos.trans_le (by simpa using ENNReal.toReal_mono hpt hp)
    rw [weightedSeqELpNorm_of_ne_top _ _ hpt]
    simp_rw [Pi.one_apply, one_mul]
    symm
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' hpt hf]
    conv_lhs => rw [← Measure.restrict_univ (μ := μ), ← hXu, lintegral_iUnion hXm hXd]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans_le hp).ne' hpt hf.restrict,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-! ### Section 1: Background Theorem of Vincent–Sohani (2025) -/

/-- Sufficient constant of Vincent–Sohani (2025) and Bouthat–Mashreghi–Morneau-Guérin (2023):
`ρ = (sup_n w_n ∑_{k ≥ n} (w_0 + ⋯ + w_k)^{p - 1} / M_k^p)^{1/p}`. -/
@[expose] noncomputable def vincentSohaniConst (w M : ℕ → ℝ≥0∞) (p : ℝ≥0∞) : ℝ≥0∞ :=
  (⨆ n : ℕ, w n * ∑' k : ℕ,
    if n ≤ k then (∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) / M k ^ p.toReal else 0) ^
      (1 / p.toReal)

theorem vincentSohaniConst_def (w M : ℕ → ℝ≥0∞) (p : ℝ≥0∞) :
    vincentSohaniConst w M p = (⨆ n : ℕ, w n * ∑' k : ℕ,
      if n ≤ k then (∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) / M k ^ p.toReal else 0) ^
        (1 / p.toReal) :=
  rfl

private lemma vincentSohani_seq_le {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (w M F : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ((M k)⁻¹ * ∑ j ∈ Finset.Iic k, w j * F j) ^ p.toReal) ^ (1 / p.toReal) ≤
      vincentSohaniConst w M p * (∑' j : ℕ, F j ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  set q := ENNReal.conjExponent p
  have hc : p.HolderConjugate q := .conjExponent hp1.le
  have hcr : p.toReal.HolderConjugate q.toReal := hc.toReal hpr
  have hq0 : 0 < q.toReal := hcr.symm.pos
  have hpq_exp : p.toReal / q.toReal = p.toReal - 1 := by
    have hinv := hcr.inv_add_inv_eq_one
    field_simp [hp0.ne', hq0.ne'] at hinv ⊢
    linarith
  have hinner (k : ℕ) : (∑ j ∈ Finset.Iic k, w j * F j) ^ p.toReal ≤
      (∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) * ∑ j ∈ Finset.Iic k, w j * F j ^ p.toReal := by
    have hsplit : ∑ j ∈ Finset.Iic k, w j * F j =
        ∑ j ∈ Finset.Iic k, (w j ^ (1 / p.toReal) * F j) * w j ^ (1 / q.toReal) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (one_div_pos.mpr hp0).le
        (one_div_pos.mpr hq0).le, one_div, one_div, hcr.inv_add_inv_eq_one, ENNReal.rpow_one]
    rw [hsplit]
    have hhold := ENNReal.inner_le_Lp_mul_Lq (Finset.Iic k)
      (fun j ↦ w j ^ (1 / p.toReal) * F j) (fun j ↦ w j ^ (1 / q.toReal)) hcr
    have hrpow := ENNReal.rpow_le_rpow hhold hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at hrpow
    have h1 : ((∑ j ∈ Finset.Iic k, (w j ^ (1 / p.toReal) * F j) ^ p.toReal) ^
        (1 / p.toReal)) ^ p.toReal = ∑ j ∈ Finset.Iic k, w j * F j ^ p.toReal := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    have h2 : ((∑ j ∈ Finset.Iic k, (w j ^ (1 / q.toReal)) ^ q.toReal) ^
        (1 / q.toReal)) ^ p.toReal = (∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) := by
      rw [← ENNReal.rpow_mul, one_div_mul_eq_div, hpq_exp]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
    rw [h1, h2, mul_comm] at hrpow
    exact hrpow
  have hsum : ∑' k : ℕ, ((M k)⁻¹ * ∑ j ∈ Finset.Iic k, w j * F j) ^ p.toReal ≤
      (vincentSohaniConst w M p) ^ p.toReal * ∑' j : ℕ, F j ^ p.toReal := by
    have hpow_const : (vincentSohaniConst w M p) ^ p.toReal = ⨆ n : ℕ, w n * ∑' k : ℕ,
        if n ≤ k then (∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) / M k ^ p.toReal else 0 := by
      rw [vincentSohaniConst_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    let g : ℕ → ℕ → ℝ≥0∞ := fun k j ↦ if j ≤ k then F j ^ p.toReal *
      (w j * ((∑ i ∈ Finset.Iic k, w i) ^ (p.toReal - 1) / M k ^ p.toReal)) else 0
    have hrow (k : ℕ) : (M k ^ p.toReal)⁻¹ * ((∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) *
        ∑ j ∈ Finset.Iic k, w j * F j ^ p.toReal) = ∑' j : ℕ, g k j := by
      have hfin : (M k ^ p.toReal)⁻¹ * ((∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) *
          ∑ j ∈ Finset.Iic k, w j * F j ^ p.toReal) = ∑ j ∈ Finset.Iic k, g k j := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hle : j ≤ k := Finset.mem_Iic.mp hj
        simp only [g, hle, ↓reduceIte, div_eq_mul_inv]
        ring
      have hts : ∑' j : ℕ, g k j = ∑ j ∈ Finset.Iic k, g k j :=
        tsum_eq_sum fun j hj ↦ by
          have hnle : ¬ j ≤ k := fun h ↦ hj (Finset.mem_Iic.mpr h)
          simp [g, hnle]
      exact hfin.trans hts.symm
    have hcol (j : ℕ) : ∑' k : ℕ, g k j = F j ^ p.toReal * (w j * ∑' k : ℕ,
        if j ≤ k then (∑ i ∈ Finset.Iic k, w i) ^ (p.toReal - 1) / M k ^ p.toReal else 0) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      by_cases hle : j ≤ k
      · simp [g, hle]
      · simp [g, hle]
    calc ∑' k : ℕ, ((M k)⁻¹ * ∑ j ∈ Finset.Iic k, w j * F j) ^ p.toReal
        = ∑' k : ℕ, (M k ^ p.toReal)⁻¹ * (∑ j ∈ Finset.Iic k, w j * F j) ^ p.toReal := by
            refine tsum_congr fun k ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.inv_rpow]
      _ ≤ ∑' k : ℕ, (M k ^ p.toReal)⁻¹ * ((∑ j ∈ Finset.Iic k, w j) ^ (p.toReal - 1) *
            ∑ j ∈ Finset.Iic k, w j * F j ^ p.toReal) :=
            tsum_le_tsum fun k ↦ mul_le_mul_right (hinner k) _
      _ = ∑' k : ℕ, ∑' j : ℕ, g k j := tsum_congr hrow
      _ = ∑' j : ℕ, ∑' k : ℕ, g k j := tsum_comm (f := g)
      _ = ∑' j : ℕ, F j ^ p.toReal * (w j * ∑' k : ℕ,
            if j ≤ k then (∑ i ∈ Finset.Iic k, w i) ^ (p.toReal - 1) / M k ^ p.toReal else 0) :=
            tsum_congr hcol
      _ ≤ ∑' j : ℕ, F j ^ p.toReal * (vincentSohaniConst w M p) ^ p.toReal := by
            rw [hpow_const]
            refine tsum_le_tsum fun j ↦ mul_le_mul_right (le_iSup (fun n ↦ w n * ∑' k : ℕ,
              if n ≤ k then (∑ i ∈ Finset.Iic k, w i) ^ (p.toReal - 1) / M k ^ p.toReal
              else 0) j) (F j ^ p.toReal)
      _ = (vincentSohaniConst w M p) ^ p.toReal * ∑' j : ℕ, F j ^ p.toReal := by
            rw [ENNReal.tsum_mul_right, mul_comm]
  calc (∑' k : ℕ, ((M k)⁻¹ * ∑ j ∈ Finset.Iic k, w j * F j) ^ p.toReal) ^ (1 / p.toReal)
      ≤ ((vincentSohaniConst w M p) ^ p.toReal * ∑' j : ℕ, F j ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow hsum (one_div_pos.mpr hp0).le
    _ = vincentSohaniConst w M p * (∑' j : ℕ, F j ^ p.toReal) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp0).le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- General measure-space form of the Vincent–Sohani nested Hardy inequality: for any measurable
partition `X_set` of `(X, μ)`, `1 < p < ∞`, measurable `g : X → ℝ`, and `M : ℕ → ℝ≥0∞`,
`eHardyMeasureLHS μ X_set 1 M p (fun x ↦ (g x : ℂ)) f ≤ vincentSohaniConst w M p * ‖f‖_{L^p(μ)}`. -/
theorem eHardyMeasureLHS_one_le_vincentSohani {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {X_set : ℕ → Set X} (hXm : ∀ k, MeasurableSet (X_set k))
    (hXd : Pairwise fun i j ↦ Disjoint (X_set i) (X_set j)) (hXu : ⋃ k, X_set k = univ)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞) {g : X → ℝ} (hg_meas : Measurable g)
    (M : ℕ → ℝ≥0∞) {f : X → ℂ} (hf_meas : AEStronglyMeasurable f μ) :
    eHardyMeasureLHS μ X_set 1 M p (fun x ↦ (g x : ℂ)) f ≤
      vincentSohaniConst (weightSeq μ X_set (fun x ↦ (g x : ℂ)) p) M p * eLpNorm f p μ := by
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  let w : ℕ → ℝ≥0∞ := weightSeq μ X_set (fun x ↦ (g x : ℂ)) p
  let F : ℕ → ℝ≥0∞ := fun j ↦ eLpNorm f p (μ.restrict (X_set j))
  have hRHS : (∑' j : ℕ, F j ^ p.toReal) ^ (1 / p.toReal) = eLpNorm f p μ := by
    rw [← eHardyMeasureRHS_one_eq_eLpNorm μ hXm hXd hXu hp1.le hf_meas, eHardyMeasureRHS_def,
      weightedSeqELpNorm_of_ne_top _ _ hp_top]
    simp [F]
  rw [← hRHS, eHardyMeasureLHS_def, weightedSeqELpNorm_of_ne_top _ _ hp_top]
  simp only [Pi.one_apply, one_mul]
  refine le_trans ?_ (vincentSohani_seq_le hp1 hp_top w M F)
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun k ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
    (one_div_pos.mpr hp0).le
  gcongr
  calc ‖∫ x in nestedUnion X_set k, (g x : ℂ) * f x ∂μ‖ₑ
      ≤ ∫⁻ x in nestedUnion X_set k, ‖(g x : ℂ) * f x‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∑ j ∈ Finset.Iic k, ∫⁻ x in X_set j, ‖(g x : ℂ) * f x‖ₑ ∂μ :=
        setLIntegral_nestedUnion μ hXm hXd k _
    _ ≤ ∑ j ∈ Finset.Iic k, w j * F j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmul_eq : (fun x ↦ ‖(g x : ℂ) * f x‖ₑ) = fun x ↦ ‖g x‖ₑ * ‖f x‖ₑ := by
          ext x
          rw [eNorm_mul, ← eNorm_norm ((g x : ℂ)), Complex.norm_real, eNorm_norm]
        rw [hmul_eq]
        have hc : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal :=
          (ENNReal.HolderConjugate.conjExponent hp1.le).toReal hpr
        have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (X_set j)) hc.symm
          (hg_meas.aemeasurable.eNorm) hf_meas.restrict.eNorm
        have hw_eq : w j = (∫⁻ x in X_set j, ‖g x‖ₑ ^ (ENNReal.conjExponent p).toReal ∂μ) ^
            (1 / (ENNReal.conjExponent p).toReal) := by
          simp only [w, weightSeq_def]
          have hgm : Measurable fun x ↦ (g x : ℂ) :=
            Complex.continuous_ofReal.measurable.comp hg_meas
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
            (ENNReal.HolderConjugate.conjExponent hp1.le).symm.ne_zero
            (fun h ↦ hp1.ne' (inv_involutive.injective (by
              simpa [h] using (ENNReal.HolderConjugate.conjExponent hp1.le).inv_add_inv_eq_one)))
            hgm.aestronglyMeasurable.restrict]
          congr 1
          refine setLIntegral_congr_fun (hXm j) fun x _ ↦ ?_
          rw [← eNorm_norm ((g x : ℝ) : ℂ), Complex.norm_real, eNorm_norm]
        have hF_eq : F j = (∫⁻ x in X_set j, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (one_pos.trans hp1).ne' hp_top hf_meas.restrict
        rw [hw_eq, hF_eq]
        exact hhold

/-- Euclidean nested-average Hardy inequality of Vincent and Sohani (2025): for any measurable
partition `(A_i)` of `ℝ^m` (`EuclideanSpace ℝ (Fin m)`), `1 < p < ∞`, measurable `g : ℝ^m → ℝ`,
and weights `(M_n)`, `(∑_{n} |M_n^{-1} ∫_{B_n} g f|^p)^{1/p} ≤ ρ (∫_{ℝ^m} |f|^p)^{1/p}`. -/
theorem vincentSohani_theorem {m : ℕ} {A : ℕ → Set (EuclideanSpace ℝ (Fin m))}
    (hAm : ∀ k, MeasurableSet (A k)) (hAd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (hAu : ⋃ k, A k = univ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg_meas : Measurable g) (M : ℕ → ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin m) → ℂ} (hf_meas : AEStronglyMeasurable f volume) :
    eHardyMeasureLHS volume A 1 M p (fun x ↦ (g x : ℂ)) f ≤
      vincentSohaniConst (weightSeq volume A (fun x ↦ (g x : ℂ)) p) M p *
        eLpNorm f p volume :=
  eHardyMeasureLHS_one_le_vincentSohani volume hAm hAd hAu hp1 hp_top hg_meas M hf_meas

/-- Discrete nested Hardy inequality of Bouthat, Mashreghi, and Morneau-Guérin (2023):
for a partition `(N_k)` of `ℕ`, `1 < p < ∞`, and nonnegative weights `m_j, M_k`, the nested `ℓ^p`
Hardy inequality holds with constant `vincentSohaniConst w M p`. -/
theorem bouthat2023_discrete_hardy {N : ℕ → Set ℕ} (hNd : Pairwise fun i j ↦ Disjoint (N i) (N j))
    (hNu : ⋃ k, N k = univ) {p : ℝ≥0∞} (hp1 : 1 < p) (hp_top : p ≠ ∞)
    (m M : ℕ → ℝ≥0∞) (a : ℕ → ℂ) :
    seqELpNorm (fun n ↦ (M n)⁻¹ *
        ‖∑' j, (nestedUnion N n).indicator (fun k ↦ ((m k).toReal : ℂ) * a k) j‖ₑ) p ≤
      vincentSohaniConst (fun k ↦ seqELpNorm ((N k).indicator m) (ENNReal.conjExponent p)) M p *
        seqELpNorm (fun j ↦ ‖a j‖ₑ) p := by
  classical
  have hpr : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp0 : 0 < p.toReal := zero_lt_one.trans hpr
  set q := ENNReal.conjExponent p
  have hc : p.HolderConjugate q := .conjExponent hp1.le
  have hqt : q ≠ ∞ := fun h ↦ hp1.ne' (inv_involutive.injective (by
    simpa [q, h] using hc.inv_add_inv_eq_one))
  have hcr : p.toReal.HolderConjugate q.toReal := hc.toReal hpr
  let w : ℕ → ℝ≥0∞ := fun k ↦ seqELpNorm ((N k).indicator m) q
  let F : ℕ → ℝ≥0∞ := fun k ↦ seqELpNorm ((N k).indicator (fun j ↦ ‖a j‖ₑ)) p
  have hRHS : (∑' k : ℕ, F k ^ p.toReal) ^ (1 / p.toReal) = seqELpNorm (fun j ↦ ‖a j‖ₑ) p := by
    rw [seqELpNorm_of_ne_top _ hp_top]
    congr 1
    have hF_eq (k : ℕ) : F k ^ p.toReal = ∫⁻ j in N k, ‖a j‖ₑ ^ p.toReal ∂Measure.count := by
      simp only [F]
      rw [seqELpNorm_indicator_eq_tsum _ _ hp_top, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ← lintegral_count,
        ← lintegral_indicator MeasurableSet.of_discrete]
    simp_rw [hF_eq]
    rw [← lintegral_iUnion (fun _ ↦ MeasurableSet.of_discrete) hNd, hNu, Measure.restrict_univ,
      lintegral_count]
  rw [← hRHS, seqELpNorm_of_ne_top _ hp_top]
  refine le_trans ?_ (vincentSohani_seq_le hp1 hp_top w M F)
  refine ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦ ENNReal.rpow_le_rpow ?_ hp0.le)
    (one_div_pos.mpr hp0).le
  gcongr
  have hpiece (k : ℕ) :
      ∫⁻ j in N k, ‖((m j).toReal : ℂ) * a j‖ₑ ∂Measure.count ≤ w k * F k := by
    have hmul : (fun j ↦ ‖((m j).toReal : ℂ) * a j‖ₑ) =
        fun j ↦ ENNReal.ofReal (m j).toReal * ‖a j‖ₑ := by
      ext j
      rw [eNorm_mul, ← eNorm_norm (((m j).toReal : ℝ) : ℂ), Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    rw [hmul]
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count.restrict (N k)) hcr.symm
      (f := fun j ↦ ENNReal.ofReal (m j).toReal) (g := fun j ↦ ‖a j‖ₑ)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    refine hhold.trans (mul_le_mul' ?_ ?_)
    · simp only [w]
      rw [seqELpNorm_indicator_eq_tsum _ _ hqt, ← lintegral_count,
        ← lintegral_indicator MeasurableSet.of_discrete]
      refine ENNReal.rpow_le_rpow (lintegral_mono_ae (ae_of_all _ fun j ↦
        indicator_le_indicator' fun _ ↦
          ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hcr.symm.pos.le))
        (one_div_pos.mpr hcr.symm.pos).le
    · simp only [F]
      rw [seqELpNorm_indicator_eq_tsum _ _ hp_top, ← lintegral_count,
        ← lintegral_indicator MeasurableSet.of_discrete]
  calc ‖∑' j, (nestedUnion N n).indicator (fun k ↦ ((m k).toReal : ℂ) * a k) j‖ₑ
      ≤ ∑' j, ‖(nestedUnion N n).indicator (fun k ↦ ((m k).toReal : ℂ) * a k) j‖ₑ :=
        eNorm_tsum_le_tsum_eNorm
    _ = ∫⁻ j in nestedUnion N n, ‖((m j).toReal : ℂ) * a j‖ₑ ∂Measure.count := by
        rw [← lintegral_count, ← lintegral_indicator MeasurableSet.of_discrete]
        congr 1
        ext j
        by_cases hj : j ∈ nestedUnion N n <;> simp [hj]
    _ = ∑ k ∈ Finset.Iic n, ∫⁻ j in N k, ‖((m j).toReal : ℂ) * a j‖ₑ ∂Measure.count :=
        setLIntegral_nestedUnion Measure.count (fun _ ↦ MeasurableSet.of_discrete) hNd n _
    _ ≤ ∑ k ∈ Finset.Iic n, w k * F k := Finset.sum_le_sum fun k _ ↦ hpiece k

end Papers.arxiv_2606_24044
