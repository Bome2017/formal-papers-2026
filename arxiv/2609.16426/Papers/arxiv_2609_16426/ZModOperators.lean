module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Słomian, "Sharp bounds in
   Ionescu--Wainger multiplier theorem for canonical fractions", arXiv:2609.16426,
   https://arxiv.org/abs/2609.16426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Papers.arxiv_2609_16426.Defs

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Canonical $L^p(\mathbb{Z}/Q\mathbb{Z})$ Spaces and Bounded Operators

This module lifts the finite cyclic group norm `zmodLpNorm` and linear operators
(`projCanonicalZMod`, `projPrimitiveZMod`, `avgZMod`, `I - avgZMod`) to Mathlib's
`MeasureTheory.Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)` with normalized
counting measure $Q^{-1} \cdot \mathrm{count}$, identifying operator norms directly with
`ContinuousLinearMap.opNorm`.

## Main declarations

- `Papers.arxiv_2609_16426.zmodNormMeasure`: Normalized counting measure on
  $\mathbb{Z}/Q\mathbb{Z}$.
- `Papers.arxiv_2609_16426.zmodToLp`, `Papers.arxiv_2609_16426.norm_zmodToLp`:
  Embedding of `ZMod Q → ℂ` into `MeasureTheory.Lp`.
- `Papers.arxiv_2609_16426.zmodLinearToCLM`, `Papers.arxiv_2609_16426.zmodLpOpNorm`,
  `Papers.arxiv_2609_16426.le_zmodLpOpNorm_of_witness`,
  `Papers.arxiv_2609_16426.zmodLpOpNorm_le_of_bound`,
  `Papers.arxiv_2609_16426.exists_witness_of_lt_zmodLpOpNorm`,
  `Papers.arxiv_2609_16426.sub_le_zmodLpOpNorm_id_sub`.
- `Papers.arxiv_2609_16426.projCanonicalZModLM`,
  `Papers.arxiv_2609_16426.projPrimitiveZModLM`,
  `Papers.arxiv_2609_16426.avgZModLM`,
  `Papers.arxiv_2609_16426.subAvgZModLM`.

## Source correspondence

- `main.tex` (Section 2.3, Section 3, Section 4, Section 5).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2609_16426

open scoped BigOperators ENNReal
open MeasureTheory

public section

/-- Normalized counting measure $Q^{-1} \cdot \mathrm{count}$ on $\mathbb{Z}/Q\mathbb{Z}$. -/
noncomputable def zmodNormMeasure (Q : ℕ) : Measure (ZMod Q) :=
  (Q : ℝ≥0∞)⁻¹ • Measure.count

lemma isProbabilityMeasure_zmodNormMeasure (Q : ℕ) [NeZero Q] :
    IsProbabilityMeasure (zmodNormMeasure Q) := by
  refine ⟨?_⟩
  rw [zmodNormMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ZMod.card Q, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne Q)) (ENNReal.natCast_ne_top Q)

lemma zmodLp_ae_eq_iff (Q : ℕ) {f g : ZMod Q → ℂ} :
    f =ᵐ[zmodNormMeasure Q] g ↔ ∀ x, f x = g x := by
  constructor
  · intro h x
    by_contra hne
    have hpos : 0 < zmodNormMeasure Q {x} := by
      rw [zmodNormMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
      exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top Q)
    have hle : zmodNormMeasure Q {x} ≤ zmodNormMeasure Q {y | f y ≠ g y} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp h] at hle
    exact not_lt_of_ge hle hpos
  · exact Filter.Eventually.of_forall

lemma zmodLp_memLp (Q : ℕ) [NeZero Q] (p : ℝ) (F : ZMod Q → ℂ) :
    MemLp F (ENNReal.ofReal p) (zmodNormMeasure Q) := by
  have _ : IsProbabilityMeasure (zmodNormMeasure Q) :=
    isProbabilityMeasure_zmodNormMeasure Q
  refine MemLp.of_bound (measurable_of_countable F).aestronglyMeasurable
    (∑ x : ZMod Q, ‖F x‖) (Filter.Eventually.of_forall fun x ↦ ?_)
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ x)

/-- Embeds `F : ZMod Q → ℂ` into Mathlib's `Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)`. -/
noncomputable def zmodToLp (Q : ℕ) [NeZero Q] (p : ℝ) (F : ZMod Q → ℂ) :
    Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q) :=
  (zmodLp_memLp Q p F).toLp F

lemma zmodToLp_apply (Q : ℕ) [NeZero Q] (p : ℝ) (F : ZMod Q → ℂ) (x : ZMod Q) :
    (zmodToLp Q p F : ZMod Q → ℂ) x = F x :=
  (zmodLp_ae_eq_iff Q).mp (MemLp.coeFn_toLp (zmodLp_memLp Q p F)) x

lemma zmodToLp_surjective (Q : ℕ) [NeZero Q] (p : ℝ)
    (f : Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) :
    zmodToLp Q p (fun x ↦ (f : ZMod Q → ℂ) x) = f := by
  refine Lp.ext ((zmodLp_ae_eq_iff Q).mpr fun x ↦ ?_)
  exact zmodToLp_apply Q p (fun y ↦ (f : ZMod Q → ℂ) y) x

lemma zmodToLp_add (Q : ℕ) [NeZero Q] (p : ℝ) (F G : ZMod Q → ℂ) :
    zmodToLp Q p (F + G) = zmodToLp Q p F + zmodToLp Q p G := by
  refine Lp.ext ((zmodLp_ae_eq_iff Q).mpr fun x ↦ ?_)
  have hx := (zmodLp_ae_eq_iff Q).mp (Lp.coeFn_add (zmodToLp Q p F) (zmodToLp Q p G)) x
  rw [zmodToLp_apply, hx]
  simp only [Pi.add_apply, zmodToLp_apply]

lemma zmodToLp_sub (Q : ℕ) [NeZero Q] (p : ℝ) (F G : ZMod Q → ℂ) :
    zmodToLp Q p (F - G) = zmodToLp Q p F - zmodToLp Q p G := by
  refine Lp.ext ((zmodLp_ae_eq_iff Q).mpr fun x ↦ ?_)
  have hx := (zmodLp_ae_eq_iff Q).mp (Lp.coeFn_sub (zmodToLp Q p F) (zmodToLp Q p G)) x
  rw [zmodToLp_apply, hx]
  simp only [Pi.sub_apply, zmodToLp_apply]

lemma zmodToLp_smul (Q : ℕ) [NeZero Q] (p : ℝ) (c : ℂ) (F : ZMod Q → ℂ) :
    zmodToLp Q p (c • F) = c • zmodToLp Q p F := by
  refine Lp.ext ((zmodLp_ae_eq_iff Q).mpr fun x ↦ ?_)
  have hx := (zmodLp_ae_eq_iff Q).mp (Lp.coeFn_smul c (zmodToLp Q p F)) x
  rw [zmodToLp_apply, hx]
  simp only [Pi.smul_apply, zmodToLp_apply]

lemma norm_zmodToLp (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p) (F : ZMod Q → ℂ) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
    ‖zmodToLp Q p F‖ = zmodLpNorm Q p F := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hp_neTop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [Lp.norm_def, zmodLpNorm_def]
  have hae : eLpNorm ((zmodToLp Q p F : Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) :
      ZMod Q → ℂ) (ENNReal.ofReal p) (zmodNormMeasure Q) =
      eLpNorm F (ENNReal.ofReal p) (zmodNormMeasure Q) :=
    eLpNorm_congr_ae (MemLp.coeFn_toLp (zmodLp_memLp Q p F))
  rw [hae, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_neTop
    (measurable_of_countable F).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
  have hlint : ∫⁻ x : ZMod Q, ‖F x‖ₑ ^ p ∂zmodNormMeasure Q =
      ENNReal.ofReal ((1 / (Q : ℝ)) * ∑ x : ZMod Q, ‖F x‖ ^ p) := by
    rw [zmodNormMeasure, lintegral_smul_measure, lintegral_count, tsum_fintype,
      ENNReal.ofReal_mul (by positivity), one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos Q)), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hlint, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)]

lemma zmodLpNorm_triangle (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p) (F G : ZMod Q → ℂ) :
    zmodLpNorm Q p (F + G) ≤ zmodLpNorm Q p F + zmodLpNorm Q p G := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [← norm_zmodToLp Q hp, ← norm_zmodToLp Q hp F, ← norm_zmodToLp Q hp G, zmodToLp_add]
  exact norm_add_le _ _

lemma zmodLpNorm_smul (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p) (c : ℂ) (F : ZMod Q → ℂ) :
    zmodLpNorm Q p (c • F) = ‖c‖ * zmodLpNorm Q p F := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [← norm_zmodToLp Q hp, ← norm_zmodToLp Q hp F, zmodToLp_smul, norm_smul]

lemma zmodLpNorm_sum_le (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p) {ι : Type*}
    (s : Finset ι) (f : ι → ZMod Q → ℂ) :
    zmodLpNorm Q p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, zmodLpNorm Q p (f i) := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hsum : zmodToLp Q p (∑ i ∈ s, f i) = ∑ i ∈ s, zmodToLp Q p (f i) := by
    refine Lp.ext ((zmodLp_ae_eq_iff Q).mpr fun x ↦ ?_)
    have hpt : ∀ (t : Finset ι) (y : ZMod Q),
        ((∑ i ∈ t, zmodToLp Q p (f i) : Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) :
          ZMod Q → ℂ) y = ∑ i ∈ t, f i y := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
          intro y
          simp only [Finset.sum_empty]
          exact (zmodLp_ae_eq_iff Q).mp (Lp.coeFn_zero ℂ (ENNReal.ofReal p)
            (zmodNormMeasure Q)) y
      | @insert a t ha ih =>
          intro y
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd := (zmodLp_ae_eq_iff Q).mp
            (Lp.coeFn_add (zmodToLp Q p (f a)) (∑ i ∈ t, zmodToLp Q p (f i))) y
          rw [hadd, Pi.add_apply, zmodToLp_apply, ih y]
    rw [zmodToLp_apply, hpt s x, Finset.sum_apply]
  rw [← norm_zmodToLp Q hp, hsum]
  calc ‖∑ i ∈ s, zmodToLp Q p (f i)‖
      ≤ ∑ i ∈ s, ‖zmodToLp Q p (f i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, zmodLpNorm Q p (f i) :=
        Finset.sum_congr rfl fun i _ ↦ norm_zmodToLp Q hp (f i)

/-- Lifts any linear endomorphism `T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)` to a bounded linear
operator on Mathlib's `Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)`. -/
noncomputable def zmodLinearToCLM (Q : ℕ) [NeZero Q] (p : ℝ)
    [hp : Fact (1 ≤ ENNReal.ofReal p)]
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) :
    Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q) →L[ℂ]
      Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q) :=
  let hp_real : 1 ≤ p := ENNReal.one_le_ofReal.mp hp.out
  let C : ℝ := (Q : ℝ) ^ (1 / p) * ∑ y : ZMod Q, zmodLpNorm Q p (T (Pi.single y 1))
  LinearMap.mkContinuous
    { toFun := fun f ↦ zmodToLp Q p (T fun x ↦ (f : ZMod Q → ℂ) x)
      map_add' := fun f g ↦ by
        have hfg : (fun x ↦ ((f + g : Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) :
            ZMod Q → ℂ) x) =
            (fun x ↦ (f : ZMod Q → ℂ) x) + (fun x ↦ (g : ZMod Q → ℂ) x) := by
          ext x
          exact (zmodLp_ae_eq_iff Q).mp (Lp.coeFn_add f g) x
        rw [hfg, T.map_add, zmodToLp_add]
      map_smul' := fun c f ↦ by
        have hcf : (fun x ↦ ((c • f : Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) :
            ZMod Q → ℂ) x) = c • fun x ↦ (f : ZMod Q → ℂ) x := by
          ext x
          exact (zmodLp_ae_eq_iff Q).mp (Lp.coeFn_smul c f) x
        rw [hcf, T.map_smul, zmodToLp_smul]
        rfl }
    C
    fun f ↦ by
      let F : ZMod Q → ℂ := fun x ↦ (f : ZMod Q → ℂ) x
      have hF_norm : ‖f‖ = zmodLpNorm Q p F := by
        rw [← zmodToLp_surjective Q p f]
        exact norm_zmodToLp Q hp_real F
      have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp_real
      have hQpos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
      have hpt : ∀ y : ZMod Q, ‖F y‖ ≤ (Q : ℝ) ^ (1 / p) * zmodLpNorm Q p F := by
        intro y
        have h1 : (Q : ℝ)⁻¹ * ‖F y‖ ^ p ≤ (1 / (Q : ℝ)) * ∑ x : ZMod Q, ‖F x‖ ^ p := by
          rw [one_div]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.single_le_sum (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
            (Finset.mem_univ y)
        have h2 : ((Q : ℝ)⁻¹ * ‖F y‖ ^ p) ^ (1 / p) ≤ zmodLpNorm Q p F := by
          rw [zmodLpNorm_def]
          exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
        have hrpow_y : (‖F y‖ ^ p) ^ (1 / p) = ‖F y‖ := by
          rw [one_div]
          exact Real.rpow_rpow_inv (norm_nonneg _) hp0.ne'
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) p),
          hrpow_y, Real.inv_rpow hQpos.le] at h2
        calc ‖F y‖ = (Q : ℝ) ^ (1 / p) * ((Q : ℝ) ^ (1 / p))⁻¹ * ‖F y‖ := by
              field_simp [(Real.rpow_pos_of_pos hQpos (1 / p)).ne']
          _ ≤ (Q : ℝ) ^ (1 / p) * zmodLpNorm Q p F := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hF_decomp : F = ∑ y : ZMod Q, F y • (Pi.single y (1 : ℂ) : ZMod Q → ℂ) := by
        ext x
        simp [Pi.single_apply, Finset.sum_apply]
      have hTF : T F = ∑ y : ZMod Q, F y • T (Pi.single y 1) := by
        conv_lhs => rw [hF_decomp]
        simp only [map_sum, map_smul]
      change ‖zmodToLp Q p (T F)‖ ≤ C * ‖f‖
      rw [hF_norm, norm_zmodToLp Q hp_real, hTF]
      calc zmodLpNorm Q p (∑ y : ZMod Q, F y • T (Pi.single y 1))
          ≤ ∑ y : ZMod Q, zmodLpNorm Q p (F y • T (Pi.single y 1)) :=
            zmodLpNorm_sum_le Q hp_real Finset.univ _
        _ = ∑ y : ZMod Q, ‖F y‖ * zmodLpNorm Q p (T (Pi.single y 1)) :=
            Finset.sum_congr rfl fun y _ ↦ zmodLpNorm_smul Q hp_real _ _
        _ ≤ ∑ y : ZMod Q, ((Q : ℝ) ^ (1 / p) * zmodLpNorm Q p F) *
              zmodLpNorm Q p (T (Pi.single y 1)) :=
            Finset.sum_le_sum fun y _ ↦
              mul_le_mul_of_nonneg_right (hpt y) (zmodLpNorm_nonneg Q p _)
        _ = C * zmodLpNorm Q p F := by
            simp only [C, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            ring

lemma zmodLinearToCLM_zmodToLp (Q : ℕ) [NeZero Q] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) (F : ZMod Q → ℂ) :
    zmodLinearToCLM Q p T (zmodToLp Q p F) = zmodToLp Q p (T F) := by
  refine Lp.ext ((zmodLp_ae_eq_iff Q).mpr fun x ↦ ?_)
  have hfn : (fun y ↦ ((zmodToLp Q p F : Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) :
      ZMod Q → ℂ) y) = F := funext (zmodToLp_apply Q p F)
  change (zmodToLp Q p (T fun y ↦ (zmodToLp Q p F : ZMod Q → ℂ) y) : ZMod Q → ℂ) x =
    (zmodToLp Q p (T F) : ZMod Q → ℂ) x
  rw [hfn]

lemma zmodLinearToCLM_id (Q : ℕ) [NeZero Q] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] :
    zmodLinearToCLM Q p LinearMap.id =
      ContinuousLinearMap.id ℂ (Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)) := by
  ext1 f
  rw [← zmodToLp_surjective Q p f, zmodLinearToCLM_zmodToLp]
  simp only [LinearMap.id_apply, ContinuousLinearMap.coe_id', id_eq]

lemma zmodLinearToCLM_sub (Q : ℕ) [NeZero Q] (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (T₁ T₂ : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) :
    zmodLinearToCLM Q p (T₁ - T₂) = zmodLinearToCLM Q p T₁ - zmodLinearToCLM Q p T₂ := by
  ext1 f
  rw [← zmodToLp_surjective Q p f]
  simp only [FunLike.coe_sub, Pi.sub_apply, zmodLinearToCLM_zmodToLp,
    LinearMap.sub_apply, zmodToLp_sub]

/-- Operator norm on Mathlib's `Lp ℂ (ENNReal.ofReal p) (zmodNormMeasure Q)` of a linear
operator `T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)`. -/
noncomputable def zmodLpOpNorm (Q : ℕ) [NeZero Q] (p : ℝ) (hp : 1 ≤ p)
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) : ℝ :=
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  ‖zmodLinearToCLM Q p T‖

lemma zmodLpOpNorm_nonneg (Q : ℕ) [NeZero Q] (p : ℝ) (hp : 1 ≤ p)
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) :
    0 ≤ zmodLpOpNorm Q p hp T := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  exact norm_nonneg (zmodLinearToCLM Q p T)

lemma le_zmodLpOpNorm_of_witness (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) {F : ZMod Q → ℂ} (hF : F ≠ 0) :
    zmodLpNorm Q p (T F) / zmodLpNorm Q p F ≤ zmodLpOpNorm Q p hp T := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hpos : 0 < zmodLpNorm Q p F := zmodLpNorm_pos Q p hF
  rw [← norm_zmodToLp Q hp (T F), ← norm_zmodToLp Q hp F, ← zmodLinearToCLM_zmodToLp]
  exact div_le_of_le_mul₀ (norm_nonneg _) (norm_nonneg _)
    (ContinuousLinearMap.le_opNorm (zmodLinearToCLM Q p T) (zmodToLp Q p F))

lemma zmodLpOpNorm_le_of_bound (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ F : ZMod Q → ℂ, zmodLpNorm Q p (T F) ≤ C * zmodLpNorm Q p F) :
    zmodLpOpNorm Q p hp T ≤ C := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  refine ContinuousLinearMap.opNorm_le_bound (zmodLinearToCLM Q p T) hC fun f ↦ ?_
  rw [← zmodToLp_surjective Q p f, zmodLinearToCLM_zmodToLp, norm_zmodToLp Q hp,
    norm_zmodToLp Q hp]
  exact hbound _

lemma exists_witness_of_lt_zmodLpOpNorm (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < zmodLpOpNorm Q p hp T) :
    ∃ F : ZMod Q → ℂ, F ≠ 0 ∧ r * zmodLpNorm Q p F < zmodLpNorm Q p (T F) := by
  by_contra hnone
  push Not at hnone
  have hle : ∀ F : ZMod Q → ℂ, zmodLpNorm Q p (T F) ≤ r * zmodLpNorm Q p F := by
    intro F
    by_cases hF : F = 0
    · subst hF
      simp only [map_zero]
      have h0 : zmodLpNorm Q p 0 = 0 := by
        simpa using zmodLpNorm_smul Q hp (0 : ℂ) 0
      rw [h0, mul_zero]
    · exact hnone F hF
  exact (not_lt_of_ge (zmodLpOpNorm_le_of_bound Q hp T hr0 hle)) hr

lemma zmodLpOpNorm_congr (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    {T₁ T₂ : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)} (h : ∀ F, T₁ F = T₂ F) :
    zmodLpOpNorm Q p hp T₁ = zmodLpOpNorm Q p hp T₂ := by
  have heq : T₁ = T₂ := LinearMap.ext h
  rw [heq]

lemma sub_le_zmodLpOpNorm_id_sub (Q : ℕ) [NeZero Q] {p : ℝ} (hp : 1 ≤ p)
    (T : (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ)) :
    zmodLpOpNorm Q p hp T - 1 ≤ zmodLpOpNorm Q p hp (LinearMap.id - T) := by
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have htri : ‖zmodLinearToCLM Q p T‖ ≤
      ‖zmodLinearToCLM Q p LinearMap.id‖ + ‖zmodLinearToCLM Q p (LinearMap.id - T)‖ := by
    calc ‖zmodLinearToCLM Q p T‖
        = ‖zmodLinearToCLM Q p LinearMap.id - zmodLinearToCLM Q p (LinearMap.id - T)‖ := by
            rw [← zmodLinearToCLM_sub, sub_sub_cancel]
      _ ≤ ‖zmodLinearToCLM Q p LinearMap.id‖ + ‖zmodLinearToCLM Q p (LinearMap.id - T)‖ :=
            norm_sub_le _ _
  have hid : ‖zmodLinearToCLM Q p LinearMap.id‖ ≤ 1 := by
    rw [zmodLinearToCLM_id]
    exact ContinuousLinearMap.norm_id_le
  change ‖zmodLinearToCLM Q p T‖ - 1 ≤ ‖zmodLinearToCLM Q p (LinearMap.id - T)‖
  linarith

/-- Linear-map bundle for `projCanonicalZMod Q N`. -/
noncomputable def projCanonicalZModLM (Q N : ℕ) [NeZero Q] :
    (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ) where
  toFun := projCanonicalZMod Q N
  map_add' F G := by
    ext x
    simp only [projCanonicalZMod_def, zmodFourier_def, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c F := by
    ext x
    simp only [projCanonicalZMod_def, zmodFourier_def, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

@[simp]
lemma projCanonicalZModLM_apply (Q N : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) :
    projCanonicalZModLM Q N F x = projCanonicalZMod Q N F x := by
  rfl

/-- Linear-map bundle for `projPrimitiveZMod Q`. -/
noncomputable def projPrimitiveZModLM (Q : ℕ) [NeZero Q] :
    (ZMod Q → ℂ) →ₗ[ℂ] (ZMod Q → ℂ) where
  toFun := projPrimitiveZMod Q
  map_add' F G := by
    ext x
    simp only [projPrimitiveZMod_def, zmodFourier_def, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c F := by
    ext x
    simp only [projPrimitiveZMod_def, zmodFourier_def, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

@[simp]
lemma projPrimitiveZModLM_apply (Q : ℕ) [NeZero Q] (F : ZMod Q → ℂ) (x : ZMod Q) :
    projPrimitiveZModLM Q F x = projPrimitiveZMod Q F x := by
  rfl

/-- Linear-map bundle for `avgZMod q`. -/
noncomputable def avgZModLM (q : ℕ) [NeZero q] : (ZMod q → ℂ) →ₗ[ℂ] (ZMod q → ℂ) where
  toFun := avgZMod q
  map_add' f g := by
    ext x
    simp only [avgZMod_def, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    ext x
    simp only [avgZMod_def, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring

@[simp]
lemma avgZModLM_apply (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (x : ZMod q) :
    avgZModLM q f x = avgZMod q f x := by
  rfl

/-- The one-dimensional operator $I - E_q$ on $\mathbb{Z}/q\mathbb{Z}$. -/
noncomputable def subAvgZModLM (q : ℕ) [NeZero q] : (ZMod q → ℂ) →ₗ[ℂ] (ZMod q → ℂ) :=
  LinearMap.id - avgZModLM q

@[simp]
lemma subAvgZModLM_apply (q : ℕ) [NeZero q] (f : ZMod q → ℂ) (x : ZMod q) :
    subAvgZModLM q f x = f x - avgZMod q f x := by
  rfl

end

end Papers.arxiv_2609_16426
