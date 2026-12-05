module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae-Hwan Choi, Ildoo Kim, "Well-Posedness
   for Cauchy Problems with Singular Time-Measurable Pseudo-Differential Operators in
   Quasi-decreasing Weighted $\mathrm{L}_2$-Spaces", arXiv:2608.19717 (v1),
   https://arxiv.org/abs/2608.19717. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19717.Weights

import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Weighted Local Mixed-Norm Spaces for `arXiv:2608.19717v1`

Defines the weighted mixed-norm seminorm `weightedMixedELpNorm`, the fixed-horizon space
`MemWeightedMixedLp`, the local space `MemWeightedMixedLpLoc`, and local sequential convergence
`TendstoWeightedMixedLpLoc`, together with algebraic closure, `(2, 2)` and `(∞, 2)` formulas, and
weighted-to-unweighted embeddings under `IsQuasiDecreasingWeight`.

## Main declarations

* `Papers.«arxiv-2608.19717».weightedMixedELpNorm`: weighted mixed-norm extended seminorm.
* `Papers.«arxiv-2608.19717».MemWeightedMixedLp`: fixed-horizon weighted mixed-norm membership.
* `Papers.«arxiv-2608.19717».MemWeightedMixedLpLoc`: local weighted mixed-norm membership.
* `Papers.«arxiv-2608.19717».TendstoWeightedMixedLpLoc`: sequential convergence in
  `L_{p,q,loc}((0, T) × E, W)`.
* `Papers.«arxiv-2608.19717».memWeightedMixedLpLoc_one_of_weight`: continuous embedding
  `L_{2,loc}(w) ⊆ L_{2,loc}` under `IsQuasiDecreasingWeight`.
* `Papers.«arxiv-2608.19717».memWeightedMixedLpLoc_time_weight_of_div_sq`: embedding
  `L_{2,loc}(w/t^2) ⊆ L_{2,loc}(w)`.

## Source correspondence

* `main.tex` (`arXiv:2608.19717v1`):
  * `\label{weight local space}` (part 1): `weightedMixedELpNorm`, `MemWeightedMixedLp`,
    `MemWeightedMixedLpLoc`, `TendstoWeightedMixedLpLoc`.
  * `\eqref{20260324 50}`: `memWeightedMixedLpLoc_one_of_weight`,
    `tendstoWeightedMixedLpLoc_one_of_weight`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_19717

section WeightedMixedLp

variable {E : Type*} [MeasureSpace E]

/-- The weighted mixed-norm extended seminorm on `ℝ × E` with temporal measure `μ`, nonnegative
weight `(t, x) ↦ max (W (t, x)) 0`, inner spatial exponent `q`, and outer temporal exponent `p`,
defined via `Measure.withDensity` as `‖t ↦ ‖u(t, ·)‖_{L^q(max(W(t, ·), 0) dx)}‖_{L^p(μ)}`. -/
@[expose]
def weightedMixedELpNorm (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun t : ℝ ↦
    eLpNorm (fun x : E ↦ u (t, x)) q
      (volume.withDensity fun x : E ↦ ENNReal.ofReal (max (W (t, x)) 0))) p μ

/-- Definitional unfolding of `weightedMixedELpNorm`. -/
theorem weightedMixedELpNorm_def (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) :
    weightedMixedELpNorm q p μ W u =
      eLpNorm (fun t : ℝ ↦
        eLpNorm (fun x : E ↦ u (t, x)) q
          (volume.withDensity fun x : E ↦ ENNReal.ofReal (max (W (t, x)) 0))) p μ := rfl

@[simp, grind =]
theorem weightedMixedELpNorm_zero (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ) :
    weightedMixedELpNorm q p μ W (0 : ℝ × E → ℂ) = 0 := by
  simp [weightedMixedELpNorm_def]

@[simp, grind =]
theorem weightedMixedELpNorm_neg (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ)
    (u : ℝ × E → ℂ) : weightedMixedELpNorm q p μ W (-u) = weightedMixedELpNorm q p μ W u := by
  rw [weightedMixedELpNorm_def, weightedMixedELpNorm_def]
  exact eLpNorm_congr_ae (.of_forall fun t ↦ eLpNorm_neg (fun x : E ↦ u (t, x)) q _)

/-- Monotonicity of `weightedMixedELpNorm` in the temporal measure `μ`. -/
theorem weightedMixedELpNorm_mono_measure (q p : ℝ≥0∞) {μ₁ μ₂ : Measure ℝ} (hμ : μ₁ ≤ μ₂)
    (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) :
    weightedMixedELpNorm q p μ₁ W u ≤ weightedMixedELpNorm q p μ₂ W u :=
  eLpNorm_mono_measure _ hμ

/-- Restricting to `[0, t]` vs `(0, t)` leaves `weightedMixedELpNorm` unchanged. -/
theorem weightedMixedELpNorm_restrict_Icc_eq_Ioo (q p : ℝ≥0∞) (t : ℝ) (W : ℝ × E → ℝ)
    (u : ℝ × E → ℂ) :
    weightedMixedELpNorm q p (volume.restrict (Icc 0 t)) W u =
      weightedMixedELpNorm q p (volume.restrict (Ioo 0 t)) W u := by
  rw [weightedMixedELpNorm_def, weightedMixedELpNorm_def,
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

private lemma aestronglyMeasurable_weightFactor {q : ℝ≥0∞} {μ : Measure ℝ} {W : ℝ × E → ℝ}
    {u : ℝ × E → ℂ} (hW : AEMeasurable W (μ.prod volume))
    (hu : AEStronglyMeasurable u (μ.prod volume)) :
    AEStronglyMeasurable (fun z : ℝ × E ↦
      ENNReal.ofReal (max (W z) 0) ^ (1 / q.toReal) * ‖u z‖ₑ) (μ.prod volume) :=
  (((ENNReal.measurable_ofReal.comp_aemeasurable
    ((measurable_id.max measurable_const).comp_aemeasurable hW)).pow_const _).mul
    hu.eNorm).aestronglyMeasurable

/-- With constant unit weight `W ≡ 1`, `weightedMixedELpNorm` coincides identically with the
canonical unweighted mixed seminorm `eMixedLpNorm (u ∘ Prod.swap) q p volume μ`. -/
theorem weightedMixedELpNorm_one_eq_eMixedLpNorm_swap (q p : ℝ≥0∞) (μ : Measure ℝ)
    (u : ℝ × E → ℂ) :
    weightedMixedELpNorm q p μ (fun _ ↦ 1) u = eMixedLpNorm (u ∘ Prod.swap) q p volume μ := by
  rw [weightedMixedELpNorm_def, eMixedLpNorm_swap]
  simp only [max_eq_left zero_le_one, ENNReal.ofReal_one]
  exact congrArg (fun ν : Measure E ↦
    eLpNorm (fun t : ℝ ↦ eLpNorm (fun x : E ↦ u (t, x)) q ν) p μ) withDensity_one

/-- For finite nonzero spatial exponent `0 < q < ∞`, `weightedMixedELpNorm` equals the iterated
`eLpNorm` of `ENNReal.ofReal (max (W (t, x)) 0) ^ (1 / q.toReal) * ‖u (t, x)‖ₑ` against Lebesgue
`volume`. -/
theorem weightedMixedELpNorm_eq_eLpNorm_rpow {q p : ℝ≥0∞} (hq0 : q ≠ 0) (hq_top : q ≠ ⊤)
    {μ : Measure ℝ} [SFinite (volume : Measure E)] {W : ℝ × E → ℝ} {u : ℝ × E → ℂ}
    (hW : AEMeasurable W (μ.prod volume)) (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm q p μ W u =
      eLpNorm (fun t : ℝ ↦
        eLpNorm (fun x : E ↦
          ENNReal.ofReal (max (W (t, x)) 0) ^ (1 / q.toReal) * ‖u (t, x)‖ₑ) q volume) p μ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
  have hmW : AEStronglyMeasurable (fun z : ℝ × E ↦ ENNReal.ofReal (max (W z) 0)) (μ.prod volume) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      ((measurable_id.max measurable_const).comp_aemeasurable hW)).aestronglyMeasurable
  have hmF := aestronglyMeasurable_weightFactor (q := q) hW hu
  rw [weightedMixedELpNorm_def]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hmW.prodMk_left, hu.prodMk_left, hmF.prodMk_left] with t htW htu htF
  let w_t : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (max (W (t, x)) 0)
  have htu_wd : AEStronglyMeasurable (fun x : E ↦ u (t, x)) (volume.withDensity w_t) :=
    htu.mono_ac (withDensity_absolutelyContinuous volume w_t)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top htu_wd,
    TauCeti.eLpNorm_eq_lintegral_rpow hq0 hq_top htF.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ htW.aemeasurable (htu.eNorm.pow_const q.toReal)]
  refine congrArg (· ^ (1 / q.toReal)) (lintegral_congr fun x ↦ ?_)
  dsimp only [Pi.mul_apply, w_t]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]

/-- Monotonicity of `weightedMixedELpNorm` in the weight `W` (`0 < q < ∞`). -/
theorem weightedMixedELpNorm_mono_weight {q p : ℝ≥0∞} (hq0 : 0 < q) (hq_top : q ≠ ⊤)
    {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {W₁ W₂ : ℝ × E → ℝ} {u : ℝ × E → ℂ}
    (hW₁ : AEMeasurable W₁ (μ.prod volume)) (hW₂ : AEMeasurable W₂ (μ.prod volume))
    (hu : AEStronglyMeasurable u (μ.prod volume))
    (hle : ∀ᵐ z ∂μ.prod volume, W₁ z ≤ W₂ z) :
    weightedMixedELpNorm q p μ W₁ u ≤ weightedMixedELpNorm q p μ W₂ u := by
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow hq0.ne' hq_top hW₁ hu,
    weightedMixedELpNorm_eq_eLpNorm_rpow hq0.ne' hq_top hW₂ hu]
  have hm₁ := aestronglyMeasurable_weightFactor (q := q) hW₁ hu
  refine eLpNorm_mono_eNorm_ae hm₁.eLpNorm_prod_right ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hle, hm₁.prodMk_left] with t htle ht₁
  rw [eNorm_eq_self, eNorm_eq_self]
  refine eLpNorm_mono_eNorm_ae ht₁ (htle.mono fun x hx ↦ ?_)
  rw [eNorm_eq_self, eNorm_eq_self]
  exact mul_le_mul_of_nonneg_right
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (max_le_max_right 0 hx)) (by positivity))
    bot_le

/-- Congruence of `weightedMixedELpNorm` under product-a.e. equality. -/
theorem weightedMixedELpNorm_congr_ae {q p : ℝ≥0∞} {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {W : ℝ × E → ℝ} {u v : ℝ × E → ℂ} (huv : u =ᵐ[μ.prod volume] v) :
    weightedMixedELpNorm q p μ W u = weightedMixedELpNorm q p μ W v := by
  rw [weightedMixedELpNorm_def, weightedMixedELpNorm_def]
  exact eLpNorm_congr_ae ((Measure.ae_ae_of_ae_prod huv).mono fun t hteq ↦
    eLpNorm_congr_ae ((withDensity_absolutelyContinuous volume _).ae_eq hteq))

/-- Congruence of `weightedMixedELpNorm` in the weight under product-a.e. equality. -/
theorem weightedMixedELpNorm_congr_weight_ae {q p : ℝ≥0∞} {μ : Measure ℝ}
    [SFinite (volume : Measure E)] {W₁ W₂ : ℝ × E → ℝ} (hW : W₁ =ᵐ[μ.prod volume] W₂)
    (u : ℝ × E → ℂ) :
    weightedMixedELpNorm q p μ W₁ u = weightedMixedELpNorm q p μ W₂ u := by
  rw [weightedMixedELpNorm_def, weightedMixedELpNorm_def]
  exact eLpNorm_congr_ae ((Measure.ae_ae_of_ae_prod hW).mono fun t hteq ↦
    congrArg (fun ν ↦ eLpNorm (fun x ↦ u (t, x)) q ν)
      (withDensity_congr_ae (hteq.mono fun _ hx ↦
        congrArg (fun r : ℝ ↦ ENNReal.ofReal (max r 0)) hx)))

/-- Minkowski triangle inequality for `weightedMixedELpNorm` (`1 ≤ p`, `1 ≤ q < ∞`). -/
theorem weightedMixedELpNorm_add_le {q p : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    {μ : Measure ℝ} [SFinite (volume : Measure E)] {W : ℝ × E → ℝ} {u v : ℝ × E → ℂ}
    (hW : AEMeasurable W (μ.prod volume))
    (hu : AEStronglyMeasurable u (μ.prod volume)) (hv : AEStronglyMeasurable v (μ.prod volume)) :
    weightedMixedELpNorm q p μ W (u + v) ≤
      weightedMixedELpNorm q p μ W u + weightedMixedELpNorm q p μ W v := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow hq0 hq_top hW (hu.add hv),
    weightedMixedELpNorm_eq_eLpNorm_rpow hq0 hq_top hW hu,
    weightedMixedELpNorm_eq_eLpNorm_rpow hq0 hq_top hW hv]
  have huv_f := aestronglyMeasurable_weightFactor (q := q) hW (hu.add hv)
  refine (eLpNorm_mono_eNorm_ae huv_f.eLpNorm_prod_right ?_).trans (eLpNorm_add_le hp)
  filter_upwards [huv_f.prodMk_left] with t htuv
  rw [eNorm_eq_self, Pi.add_apply, eNorm_eq_self]
  refine (eLpNorm_mono_eNorm_ae htuv ?_).trans (eLpNorm_add_le hq)
  exact .of_forall fun x ↦ by
    rw [eNorm_eq_self, Pi.add_apply, eNorm_eq_self, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (eNorm_add_le (u (t, x)) (v (t, x))) bot_le

/-- Complex scalar homogeneity of `weightedMixedELpNorm` for `0 < p`. -/
theorem weightedMixedELpNorm_const_smul {q p : ℝ≥0∞} (hp : 0 < p) {μ : Measure ℝ}
    (W : ℝ × E → ℝ) (c : ℂ) (u : ℝ × E → ℂ) :
    weightedMixedELpNorm q p μ W (c • u) = ‖c‖ₑ * weightedMixedELpNorm q p μ W u := by
  rw [weightedMixedELpNorm_def, weightedMixedELpNorm_def]
  have hinner : (fun t : ℝ ↦ eLpNorm (fun x : E ↦ (c • u) (t, x)) q
      (volume.withDensity fun x : E ↦ ENNReal.ofReal (max (W (t, x)) 0))) =
      fun t : ℝ ↦ ‖c‖ₑ * eLpNorm (fun x : E ↦ u (t, x)) q
      (volume.withDensity fun x : E ↦ ENNReal.ofReal (max (W (t, x)) 0)) := by
    ext t
    exact eLpNorm_const_smul c (fun x : E ↦ u (t, x)) q _
  rw [hinner, eLpNorm_const_mul_ennreal_of_pos hp]

/-- Squared `L^{2,2}` weighted seminorm expressed as an iterated Lebesgue integral. -/
theorem weightedMixedELpNorm_two_two_sq {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {W : ℝ × E → ℝ} {u : ℝ × E → ℂ} (hW : AEMeasurable W (μ.prod volume))
    (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm 2 2 μ W u ^ 2 =
      ∫⁻ t : ℝ, ∫⁻ x : E,
        ENNReal.ofReal (max (W (t, x)) 0) * ‖u (t, x)‖ₑ ^ 2 ∂volume ∂μ := by
  let F : ℝ × E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (max (W z) 0) ^ (1 / (2 : ℝ≥0∞).toReal) * ‖u z‖ₑ
  have hF : AEStronglyMeasurable F (μ.prod volume) := aestronglyMeasurable_weightFactor hW hu
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hW hu,
    ← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hF]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  have hF_sq : (fun z : ℝ × E ↦ F z ^ (2 : ℝ)) =
      fun z ↦ ENNReal.ofReal (max (W z) 0) * ‖u z‖ₑ ^ 2 := by
    ext z
    dsimp only [F]
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
      one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]
  rw [hF_sq, lintegral_prod]
  exact (((ENNReal.measurable_ofReal.comp_aemeasurable
    ((measurable_id.max measurable_const).comp_aemeasurable hW))).mul
    (hu.eNorm.pow_const 2))

private lemma essSup_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : α → ℝ≥0∞) :
    essSup g μ ^ 2 = essSup (fun a ↦ g a ^ 2) μ := by
  refine le_antisymm ?_ ?_
  · have hle : essSup g μ ≤ essSup (fun a ↦ g a ^ 2) μ ^ (2⁻¹ : ℝ) := by
      refine essSup_le_of_ae_le _ ((ae_le_essSup (f := fun a ↦ g a ^ 2)).mono fun a ha ↦ ?_)
      rw [← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) zero_lt_two, ← ENNReal.rpow_mul,
        inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast]
      exact ha
    have hsq := pow_le_pow_left₀ bot_le hle 2
    rwa [← ENNReal.rpow_natCast (essSup (fun a ↦ g a ^ 2) μ ^ (2⁻¹ : ℝ)) 2,
      Nat.cast_ofNat, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one] at hsq
  · refine essSup_le_of_ae_le _ ((ae_le_essSup (f := g)).mono fun a ha ↦ ?_)
    exact pow_le_pow_left₀ bot_le ha 2

/-- Squared `L^{∞,2}` weighted seminorm expressed as an essential supremum of spatial integrals. -/
theorem weightedMixedELpNorm_two_top_sq {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {W : ℝ × E → ℝ} {u : ℝ × E → ℂ} (hW : AEMeasurable W (μ.prod volume))
    (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm 2 ⊤ μ W u ^ 2 =
      essSup (fun t : ℝ ↦
        ∫⁻ x : E, ENNReal.ofReal (max (W (t, x)) 0) * ‖u (t, x)‖ₑ ^ 2 ∂volume) μ := by
  let F : ℝ × E → ℝ≥0∞ := fun z ↦
    ENNReal.ofReal (max (W z) 0) ^ (1 / (2 : ℝ≥0∞).toReal) * ‖u z‖ₑ
  have hF : AEStronglyMeasurable F (μ.prod volume) := aestronglyMeasurable_weightFactor hW hu
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hW hu,
    eLpNorm_exponent_top hF.eLpNorm_prod_right,
    eLpNormEssSup_eq_essSup_eNorm]
  simp only [eNorm_eq_self]
  rw [essSup_sq_eq]
  refine essSup_congr_ae ?_
  filter_upwards [hF.prodMk_left] with t ht
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ht]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self, one_div]
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat, ENNReal.rpow_inv_rpow two_ne_zero]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [F]
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ENNReal.toReal_ofNat,
    one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

/-- Squared `L^{2,2}` seminorm for a purely temporal weight `w(t)`. -/
theorem weightedMixedELpNorm_two_two_time_weight_sq {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {w : ℝ → ℝ} {u : ℝ × E → ℂ} (hw : AEMeasurable w μ)
    (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm 2 2 μ (fun p : ℝ × E ↦ w p.1) u ^ 2 =
      ∫⁻ t : ℝ, ENNReal.ofReal (max (w t) 0) * ∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume ∂μ := by
  rw [weightedMixedELpNorm_two_two_sq hw.comp_fst hu]
  refine lintegral_congr_ae (hu.prodMk_left.mono fun t ht ↦ ?_)
  dsimp only
  exact lintegral_const_mul'' _ (ht.eNorm.pow_const 2)

/-- Squared `L^{∞,2}` seminorm for a purely temporal weight `w(t)`. -/
theorem weightedMixedELpNorm_two_top_time_weight_sq {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {w : ℝ → ℝ} {u : ℝ × E → ℂ} (hw : AEMeasurable w μ)
    (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm 2 ⊤ μ (fun p : ℝ × E ↦ w p.1) u ^ 2 =
      essSup (fun t : ℝ ↦
        ENNReal.ofReal (max (w t) 0) * ∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume) μ := by
  rw [weightedMixedELpNorm_two_top_sq hw.comp_fst hu]
  refine essSup_congr_ae (hu.prodMk_left.mono fun t ht ↦ ?_)
  dsimp only
  exact lintegral_const_mul'' _ (ht.eNorm.pow_const 2)

/-- Unweighted `L^{1,2}` seminorm expressed as an outer `∫⁻` of `L²` spatial norms. -/
theorem weightedMixedELpNorm_two_one_eq {μ : Measure ℝ} [SFinite (volume : Measure E)]
    {u : ℝ × E → ℂ} (hu : AEStronglyMeasurable u (μ.prod volume)) :
    weightedMixedELpNorm 2 1 μ (fun _ ↦ 1) u =
      ∫⁻ t : ℝ, (∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) ∂μ := by
  rw [weightedMixedELpNorm_one_eq_eMixedLpNorm_swap, eMixedLpNorm_swap,
    eLpNorm_one_eq_lintegral_eNorm hu.eLpNorm_prod_right]
  refine lintegral_congr_ae (hu.prodMk_left.mono fun t ht ↦ ?_)
  dsimp only
  rw [eNorm_eq_self, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top ht]
  simp only [ENNReal.toReal_ofNat, one_div]
  refine congrArg (· ^ (2⁻¹ : ℝ)) (lintegral_congr fun x ↦ ?_)
  rw [← ENNReal.rpow_natCast _ 2, Nat.cast_ofNat]

/-- Membership in the fixed-horizon weighted mixed-norm space `L_{p,q}(μ ⊗ dx, W)`. -/
@[expose]
def MemWeightedMixedLp (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) : Prop :=
  AEStronglyMeasurable u (μ.prod volume) ∧ weightedMixedELpNorm q p μ W u < ⊤

/-- Definitional unfolding of `MemWeightedMixedLp`. -/
theorem memWeightedMixedLp_def (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) :
    MemWeightedMixedLp q p μ W u =
      (AEStronglyMeasurable u (μ.prod volume) ∧ weightedMixedELpNorm q p μ W u < ⊤) := rfl

/-- The zero function belongs to `MemWeightedMixedLp`. -/
theorem memWeightedMixedLp_zero (q p : ℝ≥0∞) (μ : Measure ℝ) (W : ℝ × E → ℝ) :
    MemWeightedMixedLp q p μ W (0 : ℝ × E → ℂ) :=
  ⟨aestronglyMeasurable_zero, by simp⟩

namespace MemWeightedMixedLp

variable {q p : ℝ≥0∞} {μ : Measure ℝ} {W : ℝ × E → ℝ} {u v : ℝ × E → ℂ}

theorem aestronglyMeasurable (hu : MemWeightedMixedLp q p μ W u) :
    AEStronglyMeasurable u (μ.prod volume) := hu.1

theorem norm_lt_top (hu : MemWeightedMixedLp q p μ W u) :
    weightedMixedELpNorm q p μ W u < ⊤ := hu.2

theorem congr_ae [SFinite (volume : Measure E)] (hu : MemWeightedMixedLp q p μ W u)
    (huv : u =ᵐ[μ.prod volume] v) :
    MemWeightedMixedLp q p μ W v :=
  ⟨hu.1.congr huv, (weightedMixedELpNorm_congr_ae huv.symm).symm ▸ hu.2⟩

theorem add [SFinite (volume : Measure E)] (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hW : AEMeasurable W (μ.prod volume))
    (hu : MemWeightedMixedLp q p μ W u) (hv : MemWeightedMixedLp q p μ W v) :
    MemWeightedMixedLp q p μ W (u + v) :=
  ⟨hu.1.add hv.1,
    (weightedMixedELpNorm_add_le hp hq hq_top hW hu.1 hv.1).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩

theorem neg (hu : MemWeightedMixedLp q p μ W u) : MemWeightedMixedLp q p μ W (-u) :=
  ⟨hu.1.neg, by simpa using hu.2⟩

theorem sub [SFinite (volume : Measure E)] (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hW : AEMeasurable W (μ.prod volume))
    (hu : MemWeightedMixedLp q p μ W u) (hv : MemWeightedMixedLp q p μ W v) :
    MemWeightedMixedLp q p μ W (u - v) :=
  sub_eq_add_neg u v ▸ hu.add hp hq hq_top hW hv.neg

theorem smul (hp : 0 < p) (c : ℂ)
    (hu : MemWeightedMixedLp q p μ W u) :
    MemWeightedMixedLp q p μ W (c • u) :=
  ⟨hu.1.const_smul c, by
    rw [weightedMixedELpNorm_const_smul hp]
    exact ENNReal.mul_lt_top eNorm_lt_top hu.2⟩

/-- For a positive temporal weight `w`, finite `MemWeightedMixedLp 2 p μ w u` (`p ≠ 0`) ensures
almost every spatial slice `u (t, ·)` lies in `L²(E)`. -/
theorem ae_memLp_two_of_time_weight [SFinite (volume : Measure E)] (hp0 : p ≠ 0) {w : ℝ → ℝ}
    (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ t ∂μ, 0 < w t)
    (hu : MemWeightedMixedLp 2 p μ (fun z : ℝ × E ↦ w z.1) u) :
    ∀ᵐ t ∂μ, MemLp (fun x : E ↦ u (t, x)) 2 volume := by
  have hnorm := hu.2
  rw [weightedMixedELpNorm_eq_eLpNorm_rpow two_ne_zero ENNReal.ofNat_ne_top hw_meas.comp_fst hu.1]
    at hnorm
  have hlt : ∀ᵐ t ∂μ, eLpNorm (fun x : E ↦
      ENNReal.ofReal (max (w t) 0) ^ (1 / (2 : ℝ≥0∞).toReal) * ‖u (t, x)‖ₑ) 2 volume < ⊤ :=
    (TauCeti.ae_lt_top_of_eLpNorm_ne_top hp0 hnorm.ne).mono fun _ h ↦ h
  filter_upwards [hw_pos, hu.1.prodMk_left, hlt] with t hwt htu hfin
  rw [memLp_iff]
  have hconst : eLpNorm (fun x : E ↦ ENNReal.ofReal (max (w t) 0) ^ (1 / (2 : ℝ≥0∞).toReal) *
      ‖u (t, x)‖ₑ) 2 volume =
      ENNReal.ofReal (w t) ^ (1 / 2 : ℝ) * eLpNorm (fun x : E ↦ u (t, x)) 2 volume := by
    rw [max_eq_left hwt.le, ENNReal.toReal_ofNat,
      eLpNorm_const_mul_ennreal htu.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ htu]
  rw [hconst] at hfin
  have hc0 : ENNReal.ofReal (w t) ^ (1 / 2 : ℝ) ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hwt) ENNReal.ofReal_ne_top).ne'
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top hc0] at hfin
  exact (lt_irrefl ⊤) hfin

end MemWeightedMixedLp

/-- Membership in the local weighted mixed-norm space `L_{p,q,loc}((0, T) × E, W)`:
`u` belongs to `MemWeightedMixedLp q p (volume.restrict (Ioo 0 T')) W` for every
`T' ∈ IooENN T`. -/
@[expose]
def MemWeightedMixedLpLoc (T q p : ℝ≥0∞) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) : Prop :=
  ∀ T' : ℝ, T' ∈ IooENN T → MemWeightedMixedLp q p (volume.restrict (Ioo 0 T')) W u

/-- Definitional unfolding of `MemWeightedMixedLpLoc`. -/
theorem memWeightedMixedLpLoc_def (T q p : ℝ≥0∞) (W : ℝ × E → ℝ) (u : ℝ × E → ℂ) :
    MemWeightedMixedLpLoc T q p W u =
      (∀ T' : ℝ, T' ∈ IooENN T → MemWeightedMixedLp q p (volume.restrict (Ioo 0 T')) W u) := rfl

/-- The zero function belongs to `MemWeightedMixedLpLoc`. -/
theorem memWeightedMixedLpLoc_zero (T q p : ℝ≥0∞) (W : ℝ × E → ℝ) :
    MemWeightedMixedLpLoc T q p W (0 : ℝ × E → ℂ) :=
  fun _ _ ↦ memWeightedMixedLp_zero q p _ W

/-- Patching local joint measurability from `(0, T') × E` (`T' < T`) to `(0, T) × E`. -/
theorem aestronglyMeasurable_IooENN [SFinite (volume : Measure E)] {T : ℝ≥0∞} {u : ℝ × E → ℂ}
    (hu : ∀ T' : ℝ, T' ∈ IooENN T →
      AEStronglyMeasurable u ((volume.restrict (Ioo 0 T')).prod volume)) :
    AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume) := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero]
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  have hle : (volume.restrict (IooENN T)).prod (volume : Measure E) ≤
      Measure.sum (fun k : ℕ ↦ (volume.restrict (Ioo 0 (Tseq k))).prod volume) := by
    rw [← Measure.prod_sum_left]
    refine Measure.prod_mono ?_ le_rfl
    rw [hTseq_union]
    exact Measure.restrict_iUnion_le
  refine AEStronglyMeasurable.mono_measure ?_ hle
  rw [aestronglyMeasurable_sum_measure_iff]
  exact fun k ↦ hu (Tseq k) ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩

/-- Patching slicewise `L²(E)` membership from `(0, T')` (`T' < T`) to `(0, T)`. -/
theorem ae_memLp_two_IooENN {T : ℝ≥0∞} {u : ℝ × E → ℂ}
    (hu : ∀ T' : ℝ, T' ∈ IooENN T →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T'), MemLp (fun x : E ↦ u (t, x)) 2 volume) :
    ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume := by
  rcases eq_or_lt_of_le (bot_le : 0 ≤ T) with rfl | hT
  · simp [IooENN_zero]
  obtain ⟨Tseq, _, hTseq_bnd, _, hTseq_union⟩ := exists_seq_tendsto_IooENN hT
  have hle : volume.restrict (IooENN T) ≤
      Measure.sum (fun k : ℕ ↦ volume.restrict (Ioo 0 (Tseq k))) := by
    rw [hTseq_union]; exact Measure.restrict_iUnion_le
  exact ae_mono hle (Measure.ae_sum_iff.mpr fun k ↦ hu (Tseq k) ⟨(hTseq_bnd k).1, (hTseq_bnd k).2⟩)

namespace MemWeightedMixedLpLoc

variable {T q p : ℝ≥0∞} {W : ℝ × E → ℝ} {u v : ℝ × E → ℂ}

theorem aestronglyMeasurable_IooENN [SFinite (volume : Measure E)]
    (hu : MemWeightedMixedLpLoc T q p W u) :
    AEStronglyMeasurable u ((volume.restrict (IooENN T)).prod volume) :=
  Papers.arxiv_2608_19717.aestronglyMeasurable_IooENN fun T' hT' ↦ (hu T' hT').1

theorem congr_ae [SFinite (volume : Measure E)] (hu : MemWeightedMixedLpLoc T q p W u)
    (huv : u =ᵐ[(volume.restrict (IooENN T)).prod volume] v) :
    MemWeightedMixedLpLoc T q p W v := fun T' hT' ↦
  (hu T' hT').congr_ae (ae_mono (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl) le_rfl) huv)

theorem add [SFinite (volume : Measure E)] (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hW : AEMeasurable W ((volume.restrict (IooENN T)).prod volume))
    (hu : MemWeightedMixedLpLoc T q p W u) (hv : MemWeightedMixedLpLoc T q p W v) :
    MemWeightedMixedLpLoc T q p W (u + v) := fun T' hT' ↦
  (hu T' hT').add hp hq hq_top (hW.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl) le_rfl)) (hv T' hT')

theorem neg (hu : MemWeightedMixedLpLoc T q p W u) : MemWeightedMixedLpLoc T q p W (-u) :=
  fun T' hT' ↦ (hu T' hT').neg

theorem sub [SFinite (volume : Measure E)] (hp : 1 ≤ p) (hq : 1 ≤ q) (hq_top : q ≠ ⊤)
    (hW : AEMeasurable W ((volume.restrict (IooENN T)).prod volume))
    (hu : MemWeightedMixedLpLoc T q p W u) (hv : MemWeightedMixedLpLoc T q p W v) :
    MemWeightedMixedLpLoc T q p W (u - v) := fun T' hT' ↦
  (hu T' hT').sub hp hq hq_top (hW.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl) le_rfl)) (hv T' hT')

theorem smul (hp : 0 < p) (c : ℂ)
    (hu : MemWeightedMixedLpLoc T q p W u) :
    MemWeightedMixedLpLoc T q p W (c • u) := fun T' hT' ↦ (hu T' hT').smul hp c

/-- Every function in the weighted local mixed-norm space `L_{p,2,loc}((0, T) × E, w(t))` with
`p ≠ 0` and an almost everywhere positive measurable time weight `w` has `L^2(E)` spatial slices
for almost every `t ∈ (0, T)`. -/
theorem ae_memLp_two_IooENN_of_time_weight [SFinite (volume : Measure E)] (hp0 : p ≠ 0)
    {w : ℝ → ℝ} (hw_meas : AEMeasurable w (volume.restrict (IooENN T)))
    (hw_pos : ∀ᵐ t ∂volume.restrict (IooENN T), 0 < w t)
    (hu : MemWeightedMixedLpLoc T 2 p (fun z : ℝ × E ↦ w z.1) u) :
    ∀ᵐ t ∂volume.restrict (IooENN T), MemLp (fun x : E ↦ u (t, x)) 2 volume :=
  ae_memLp_two_IooENN fun T' hT' ↦ by
    have hμ : volume.restrict (Ioo 0 T') ≤ volume.restrict (IooENN T) :=
      Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
    exact (hu T' hT').ae_memLp_two_of_time_weight hp0 (hw_meas.mono_measure hμ)
      (ae_mono hμ hw_pos)

end MemWeightedMixedLpLoc

/-- Under `IsQuasiDecreasingWeight`, any function in `L_{2,loc}((0,T) × E, w(t) dtdx)` belongs to
the unweighted space `L_{2,loc}((0,T) × E)`. -/
theorem memWeightedMixedLpLoc_one_of_weight [SFinite (volume : Measure E)]
    {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw) {u : ℝ × E → ℂ}
    (hu : MemWeightedMixedLpLoc T 2 2 (fun z : ℝ × E ↦ w z.1) u) :
    MemWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) u := by
  intro T' hT'
  refine ⟨(hu T' hT').1, ?_⟩
  obtain ⟨c, hc_pos, hc_ae⟩ := hw.exists_ae_ge_on_Ioo hT'
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hsq_lt : weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) u ^ 2 < ⊤ := by
    rw [weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const (hu T' hT').1]
    have hle : ∫⁻ t : ℝ, ENNReal.ofReal (max 1 0) * ∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume ∂μT' ≤
        ENNReal.ofReal c⁻¹ * ∫⁻ t : ℝ, ENNReal.ofReal (max (w t) 0) *
          ∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume ∂μT' := by
      rw [← lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [hc_ae] with t ht
      rw [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul, max_eq_left (hc_pos.le.trans ht),
        ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      refine le_mul_of_one_le_left bot_le ?_
      rw [ENNReal.one_le_ofReal, one_le_inv_mul₀ hc_pos]
      exact ht
    rw [← weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le)
      (hu T' hT').1] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (hu T' hT').2))
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop] at hsq_lt
  simp at hsq_lt

/-- Embedding `L_{2,loc}(w(t)/t^2)` into `L_{2,loc}(w(t))` with quantitative `(T')²` factor. -/
theorem memWeightedMixedLpLoc_time_weight_of_div_sq [SFinite (volume : Measure E)]
    {T : ℝ≥0∞} {w : ℝ → ℝ} (hw : AEMeasurable w (volume.restrict (IooENN T))) {u : ℝ × E → ℂ}
    (hu : MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1 / p.1 ^ 2) u) :
    MemWeightedMixedLpLoc T 2 2 (fun p : ℝ × E ↦ w p.1) u := by
  intro T' hT'
  refine ⟨(hu T' hT').1, ?_⟩
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hw_m : AEMeasurable w μT' := hw.mono_measure hμ_le
  have hwd_m : AEMeasurable (fun t : ℝ ↦ w t / t ^ 2) μT' :=
    hw_m.div (measurable_id.pow_const 2).aemeasurable
  have hsq_lt : weightedMixedELpNorm 2 2 μT' (fun p : ℝ × E ↦ w p.1) u ^ 2 < ⊤ := by
    rw [weightedMixedELpNorm_two_two_time_weight_sq hw_m (hu T' hT').1]
    have hle : ∫⁻ t : ℝ, ENNReal.ofReal (max (w t) 0) * ∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume ∂μT' ≤
        ENNReal.ofReal (T' ^ 2) * ∫⁻ t : ℝ, ENNReal.ofReal (max (w t / t ^ 2) 0) *
          ∫⁻ x : E, ‖u (t, x)‖ₑ ^ 2 ∂volume ∂μT' := by
      rw [← lintegral_const_mul' (ENNReal.ofReal (T' ^ 2)) _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht.1
      have hsq_le : t ^ 2 ≤ T' ^ 2 := by nlinarith [ht.1, ht.2]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg T')]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
      rcases le_or_gt (w t) 0 with hw0 | hw0
      · rw [max_eq_right hw0, max_eq_right (div_nonpos_of_nonpos_of_nonneg hw0 (sq_nonneg t))]
        simp
      · rw [max_eq_left hw0.le, max_eq_left (div_nonneg hw0.le (sq_nonneg t)), mul_div_assoc']
        exact (le_div_iff₀ (sq_pos_of_pos ht_pos)).mpr
          (by rw [mul_comm (T' ^ 2)]; exact mul_le_mul_of_nonneg_left hsq_le hw0.le)
    rw [← weightedMixedELpNorm_two_two_time_weight_sq hwd_m (hu T' hT').1] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (hu T' hT').2))
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop] at hsq_lt
  simp at hsq_lt

/-- Sequential convergence in the local weighted mixed-norm space `L_{p,q,loc}((0, T) × E, W)`:
`uSeq n` and `u` belong to `MemWeightedMixedLpLoc T q p W`, and the truncated norms on
`(0, T') × E` of `u - uSeq n` converge to `0` for every `T' ∈ IooENN T`. -/
@[expose]
def TendstoWeightedMixedLpLoc (T q p : ℝ≥0∞) (W : ℝ × E → ℝ)
    (uSeq : ℕ → ℝ × E → ℂ) (u : ℝ × E → ℂ) : Prop :=
  MemWeightedMixedLpLoc T q p W u ∧
  (∀ n : ℕ, MemWeightedMixedLpLoc T q p W (uSeq n)) ∧
  ∀ T' : ℝ, T' ∈ IooENN T →
    Tendsto (fun n : ℕ ↦ weightedMixedELpNorm q p (volume.restrict (Ioo 0 T')) W (u - uSeq n))
      atTop (𝓝 0)

/-- Definitional unfolding of `TendstoWeightedMixedLpLoc`. -/
theorem tendstoWeightedMixedLpLoc_def (T q p : ℝ≥0∞) (W : ℝ × E → ℝ)
    (uSeq : ℕ → ℝ × E → ℂ) (u : ℝ × E → ℂ) :
    TendstoWeightedMixedLpLoc T q p W uSeq u =
      (MemWeightedMixedLpLoc T q p W u ∧
        (∀ n : ℕ, MemWeightedMixedLpLoc T q p W (uSeq n)) ∧
        ∀ T' : ℝ, T' ∈ IooENN T →
          Tendsto (fun n : ℕ ↦ weightedMixedELpNorm q p (volume.restrict (Ioo 0 T')) W (u - uSeq n))
            atTop (𝓝 0)) := rfl

/-- Under `IsQuasiDecreasingWeight`, convergence in `L_{2,loc}(w)` implies convergence in
unweighted `L_{2,loc}`. -/
theorem tendstoWeightedMixedLpLoc_one_of_weight [SFinite (volume : Measure E)]
    {T : ℝ≥0∞} {w : ℝ → ℝ} {Nw : ℝ} (hw : IsQuasiDecreasingWeight T w Nw)
    {uSeq : ℕ → ℝ × E → ℂ} {u : ℝ × E → ℂ}
    (htend : TendstoWeightedMixedLpLoc T 2 2 (fun z : ℝ × E ↦ w z.1) uSeq u) :
    TendstoWeightedMixedLpLoc T 2 2 (fun _ ↦ 1) uSeq u := by
  refine ⟨memWeightedMixedLpLoc_one_of_weight hw htend.1,
    fun n ↦ memWeightedMixedLpLoc_one_of_weight hw (htend.2.1 n), fun T' hT' ↦ ?_⟩
  obtain ⟨c, hc_pos, hc_ae⟩ := hw.exists_ae_ge_on_Ioo hT'
  let μT' := volume.restrict (Ioo 0 T')
  have hμ_le : μT' ≤ volume.restrict (IooENN T) :=
    Measure.restrict_mono (Ioo_subset_IooENN hT'.2.le) le_rfl
  have hbound : ∀ n : ℕ, weightedMixedELpNorm 2 2 μT' (fun _ ↦ 1) (u - uSeq n) ≤
      ENNReal.ofReal (c⁻¹ ^ (1 / 2 : ℝ)) *
        weightedMixedELpNorm 2 2 μT' (fun z : ℝ × E ↦ w z.1) (u - uSeq n) := fun n ↦ by
    have hdiff_meas : AEStronglyMeasurable (u - uSeq n) (μT'.prod volume) :=
      (htend.1 T' hT').1.sub (htend.2.1 n T' hT').1
    rw [← ENNReal.rpow_le_rpow_iff (z := (2 : ℝ)) zero_lt_two,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast, ENNReal.rpow_natCast,
      mul_pow, weightedMixedELpNorm_two_two_time_weight_sq aemeasurable_const hdiff_meas,
      weightedMixedELpNorm_two_two_time_weight_sq (hw.aemeasurable.mono_measure hμ_le) hdiff_meas,
      ← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (inv_nonneg.mpr hc_pos.le),
      show (1 / ((2 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one, ← lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hc_ae] with t ht
    rw [max_eq_left zero_le_one, ENNReal.ofReal_one, one_mul, max_eq_left (hc_pos.le.trans ht),
      ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
    refine le_mul_of_one_le_left bot_le ?_
    rw [ENNReal.one_le_ofReal, one_le_inv_mul₀ hc_pos]
    exact ht
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c⁻¹ ^ (1 / 2 : ℝ)) *
      weightedMixedELpNorm 2 2 μT' (fun z : ℝ × E ↦ w z.1) (u - uSeq n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (htend.2.2 T' hT')
      (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ bot_le) hbound

end WeightedMixedLp

end Papers.arxiv_2608_19717
