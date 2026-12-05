module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sheldy Ombrosi and Guillermo Rey,
"Improved weighted bounds for the strong maximal function", arXiv:2609.17246 (v1),
https://arxiv.org/abs/2609.17246. Original paper copyright (c) 2026 Sheldy Ombrosi and
Guillermo Rey, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.StrongMaximal.Marcinkiewicz
public import PaperLib.Analysis.StrongMaximal.SliceReverseHolder
public import Papers.arxiv_2609_17246.DyadicTwoDimWeak

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Two-Dimensional Dyadic Strong Maximal Strong-Type `(p, p)` Bound

This module formalizes Theorem 2.7 of Ombrosi–Rey
(`arXiv:2609.17246v1`, Section 2, lines 954–1013), establishing the improved strong-type
`(p, p)` bound
`‖M_{ℛ_2}‖_{L^p(w) → L^p(w)} ≲_p [w]_{A_p(ℛ_2)}^{(1 / p)(2 + 3 / (2(p - 1)))}` for every
`1 < p < ∞` and every two-dimensional dyadic strong Muckenhoupt weight `w ∈ A_p(ℛ_2)`:

1. **Exponent and constant definitions (`strongDyadicTwoDimExp`, `weakDyadicTwoDimUpperBound`,
   `strongDyadicTwoDimConst`)**: explicit two-dimensional strong-type exponent
   `(1 / p)(2 + 3 / (2(p - 1)))` (evaluating to `7 / 4` at `p = 2`) and explicit positive
   `p`-dependent prefactor independent of `[w]_{A_p(ℛ_2)}`.
2. **Quantitative left-openness + Marcinkiewicz interpolation
   (`eLpNorm_dyadicStrongMaximal_two_le`)**: applying biparameter dyadic reverse Hölder
   left-openness (`exists_left_open_two`) to obtain `r = p - ε` with `(p - 1) / 2 ≤ r - 1`,
   `ε ∼_p A^{-1 / (p - 1)}`, and `[w]_{A_r(ℛ_2)} ≤ 4^{p - 1} A`, combining with the
   two-dimensional dyadic weak-type `(r, r)` bound
   (`rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le`), interpolating against `L^∞` via
   `lintegral_rpow_le_of_weak_rpow_of_le_const`, and bounding the residual exponent shift
   `A^{(1 / (2p))(1 / (r - 1) - 1 / (p - 1))} ≤ exp(leftOpenUpperConst p / (p(p - 1)))`.
3. **Concrete two-dimensional strong-type benchmark
   (`dyadicStrongMaximal_two_strong_unitBox_benchmark`)**: verifying
   `strongDyadicTwoDimExp 2 = 7 / 4` and the strong-type bound on `[0, 1) × [0, 1)` at `p = 2`
   and `w ≡ 1`.

## Main declarations

* `Papers.arxiv_2609_17246.strongDyadicTwoDimExp`,
  `Papers.arxiv_2609_17246.strongDyadicTwoDimExp_def`,
  `Papers.arxiv_2609_17246.strongDyadicTwoDimExp_two`.
* `Papers.arxiv_2609_17246.strongDyadicTwoDimConst`,
  `Papers.arxiv_2609_17246.strongDyadicTwoDimConst_def`,
  `Papers.arxiv_2609_17246.strongDyadicTwoDimConst_pos`.
* `Papers.arxiv_2609_17246.eLpNorm_dyadicStrongMaximal_two_le`: Theorem 2.7.
* `Papers.arxiv_2609_17246.dyadicStrongMaximal_two_strong_unitBox_benchmark`: concrete benchmark
  on `[0, 1) × [0, 1)` at `p = 2, w ≡ 1`.

## Source correspondence

* `\label{strong:dyadic:2dim}` (`arXiv:2609.17246v1`, Section 2, Theorem 2.7, lines 954–1013):
  `Papers.arxiv_2609_17246.strongDyadicTwoDimExp`,
  `Papers.arxiv_2609_17246.strongDyadicTwoDimConst`,
  `Papers.arxiv_2609_17246.eLpNorm_dyadicStrongMaximal_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

section Helpers

private lemma ae_of_ae_withDensity_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {w : α → ℝ≥0∞} (hw_meas : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x)
    {P : α → Prop} (hP : ∀ᵐ x ∂(μ.withDensity w), P x) : ∀ᵐ x ∂μ, P x := by
  let S := toMeasurable (μ.withDensity w) {x | ¬ P x}
  have hS_pos : ∀ {T : Set α}, MeasurableSet T → 0 < μ T → 0 < (μ.withDensity w) T := by
    intro T hTm hT0
    rw [withDensity_apply _ hTm, lintegral_congr_ae (ae_restrict_of_ae hw_meas.ae_eq_mk),
      lintegral_pos_iff_support hw_meas.measurable_mk]
    have hae : ∀ᵐ y ∂μ.restrict T, y ∈ Function.support (hw_meas.mk w) := by
      filter_upwards [ae_restrict_of_ae hw_pos, ae_restrict_of_ae hw_meas.ae_eq_mk] with y hy hmk
      exact Function.mem_support.mpr (hmk ▸ hy.ne')
    by_contra hle
    have huniv : (μ.restrict T) univ = 0 := by
      rw [← union_compl_self (Function.support (hw_meas.mk w))]
      exact measure_union_null (nonpos_iff_eq_zero.mp (not_lt.mp hle)) (ae_iff.mp hae)
    rw [Measure.restrict_apply_univ] at huniv
    exact hT0.ne' huniv
  have hS_μ : μ S = 0 := by
    by_contra h0
    exact (hS_pos (measurableSet_toMeasurable _ _) (pos_iff_ne_zero.mpr h0)).ne'
      (by rw [measure_toMeasurable]; exact ae_iff.mp hP)
  exact (ae_iff.mpr (measure_mono_null (subset_toMeasurable _ _) hS_μ)).mono fun _ h ↦ h

private lemma weakDyadicTwoDimConst_le_upper {p r : ℝ} (hp : 1 < p)
    (hr_half : (p - 1) / 2 ≤ r - 1) (hr_le : r ≤ p) :
    weakDyadicTwoDimConst r ≤
      (2 : ℝ) ^ (1 + 2 * p) *
        ((2 : ℝ) ^ ((p + 1) / (p - 1) + 4 * p) *
          (4 : ℝ) ^ ((p + 1) / (p - 1))) ^ ((1 : ℝ) / 2) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hr1 : 0 < r - 1 := lt_of_lt_of_le (by positivity) hr_half
  have hr : 1 < r := by linarith
  have hr_pos : 0 < r := zero_lt_one.trans hr
  let qr : ℝ := r / (r - 1)
  have hqr_sub : qr - 1 = 1 / (r - 1) := by
    dsimp [qr]; field_simp [hr1.ne']; ring
  have hqr_le : qr ≤ (p + 1) / (p - 1) := by
    have h1 : 1 / (r - 1) ≤ 2 / (p - 1) := by
      rw [div_le_div_iff₀ hr1 hp1]
      nlinarith
    have h2 : qr = 1 + 1 / (r - 1) := by linarith
    rw [h2, show (p + 1) / (p - 1) = 1 + 2 / (p - 1) by field_simp [hp1.ne']; ring]
    linarith
  have hexp_half : ((qr - 1) / 2) * (r - 1) = (1 : ℝ) / 2 := by
    rw [hqr_sub]; field_simp [hr1.ne']
  rw [weakDyadicTwoDimConst_def, dualSparseChainConst_def]
  dsimp only
  change (2 : ℝ) ^ (1 + 2 * r) *
      (((2 : ℝ) ^ (qr + 4 * r) * (4 : ℝ) ^ qr) ^ ((qr - 1) / 2)) ^ (r - 1) ≤ _
  rw [← Real.rpow_mul (by positivity), hexp_half]
  gcongr
  · norm_num
  · norm_num
  · norm_num

private lemma log_mul_rpow_neg_inv_le {A c : ℝ} (hA : 1 ≤ A) (hc : 0 < c) :
    Real.log A * A ^ (-c) ≤ 1 / c := by
  have hA_pos : 0 < A := zero_lt_one.trans_le hA
  set y : ℝ := A ^ c
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hA_pos c
  have hlogy : Real.log y = c * Real.log A := Real.log_rpow hA_pos c
  have hlog_le : Real.log y ≤ y := by
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hy_inv : A ^ (-c) = y⁻¹ := by
    dsimp [y]; rw [Real.rpow_neg hA_pos.le]
  rw [hy_inv]
  have hmul : c * (Real.log A * y⁻¹) ≤ 1 := by
    calc c * (Real.log A * y⁻¹)
        = (c * Real.log A) * y⁻¹ := by ring
      _ = Real.log y * y⁻¹ := by rw [hlogy]
      _ ≤ y * y⁻¹ := mul_le_mul_of_nonneg_right hlog_le (inv_nonneg.mpr hy_pos.le)
      _ = 1 := mul_inv_cancel₀ hy_pos.ne'
  rw [le_div_iff₀ hc]
  linarith [mul_comm c (Real.log A * y⁻¹)]

end Helpers

/-! ### 1. Exponent and Constant Definitions -/

section Definitions

/-- Improved two-dimensional strong-type exponent `(1 / p)(2 + 3 / (2(p - 1)))` from Theorem 2.7
of Ombrosi–Rey (`arXiv:2609.17246v1`). -/
noncomputable def strongDyadicTwoDimExp (p : ℝ) : ℝ :=
  (1 / p) * (2 + 3 / (2 * (p - 1)))

theorem strongDyadicTwoDimExp_def (p : ℝ) :
    strongDyadicTwoDimExp p = (1 / p) * (2 + 3 / (2 * (p - 1))) :=
  rfl

/-- At `p = 2`, the two-dimensional strong-type exponent evaluates to `7 / 4`. -/
@[simp]
theorem strongDyadicTwoDimExp_two : strongDyadicTwoDimExp 2 = 7 / 4 := by
  rw [strongDyadicTwoDimExp_def]
  norm_num

/-- Uniform upper bound on `weakDyadicTwoDimConst r` over `r ∈ [(p + 1) / 2, p]` for `1 < p`. -/
noncomputable def weakDyadicTwoDimUpperBound (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + 2 * p) *
    ((2 : ℝ) ^ ((p + 1) / (p - 1) + 4 * p) * (4 : ℝ) ^ ((p + 1) / (p - 1))) ^ ((1 : ℝ) / 2)

theorem weakDyadicTwoDimUpperBound_def (p : ℝ) :
    weakDyadicTwoDimUpperBound p =
      (2 : ℝ) ^ (1 + 2 * p) *
        ((2 : ℝ) ^ ((p + 1) / (p - 1) + 4 * p) * (4 : ℝ) ^ ((p + 1) / (p - 1))) ^ ((1 : ℝ) / 2) :=
  rfl

/-- Strict positivity of `weakDyadicTwoDimUpperBound p` for `1 < p`. -/
theorem weakDyadicTwoDimUpperBound_pos {p : ℝ} (hp : 1 < p) :
    0 < weakDyadicTwoDimUpperBound p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [weakDyadicTwoDimUpperBound_def]
  positivity

/-- Explicit `p`-dependent constant `C_strong2(p) > 0` in the two-dimensional dyadic strong-type
`(p, p)` bound (`arXiv:2609.17246v1`, Theorem 2.7). -/
noncomputable def strongDyadicTwoDimConst (p : ℝ) : ℝ :=
  (p * 2 ^ p / leftOpenLowerConst p) ^ (1 / p) *
    weakDyadicTwoDimUpperBound p ^ (1 / p) *
    (4 : ℝ) ^ ((p - 1) * (2 + 1 / (p - 1)) / p) *
    Real.exp (leftOpenUpperConst p / (p * (p - 1)))

theorem strongDyadicTwoDimConst_def (p : ℝ) :
    strongDyadicTwoDimConst p =
      (p * 2 ^ p / leftOpenLowerConst p) ^ (1 / p) *
        weakDyadicTwoDimUpperBound p ^ (1 / p) *
        (4 : ℝ) ^ ((p - 1) * (2 + 1 / (p - 1)) / p) *
        Real.exp (leftOpenUpperConst p / (p * (p - 1))) :=
  rfl

/-- Strict positivity of `strongDyadicTwoDimConst p` whenever `1 < p`. -/
theorem strongDyadicTwoDimConst_pos {p : ℝ} (hp : 1 < p) : 0 < strongDyadicTwoDimConst p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlow := leftOpenLowerConst_pos hp
  have hup := weakDyadicTwoDimUpperBound_pos hp
  rw [strongDyadicTwoDimConst_def]
  positivity

end Definitions

/-! ### 2. Two-Dimensional Dyadic Strong Maximal Strong-Type `(p, p)` Theorem -/

section StrongDyadicTwoDim

/-- **Theorem 2.7: two-dimensional dyadic strong maximal
`L^p(w) → L^p(w)` strong-type bound.** For `1 < p`, any product dyadic grid `𝒟` on
`Fin 2 → ℝ`, any `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, and any `f : (Fin 2 → ℝ) → F`
(`NormedAddCommGroup F`),
`eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
ENNReal.ofReal (strongDyadicTwoDimConst p) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p *
eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLpNorm_dyadicStrongMaximal_two_le {𝒟 : Fin 2 → DyadicGrid}
    {p : ℝ} (hp : 1 < p) {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [NormedAddCommGroup F] (f : (Fin 2 → ℝ) → F) :
    eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) (volume.withDensity w) ≤
      ENNReal.ofReal (strongDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hAw_ge1 : 1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
    one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1
  have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w := zero_lt_one.trans_le hAw_ge1
  let ν : Measure (Fin 2 → ℝ) := volume.withDensity w
  by_cases hf : AEStronglyMeasurable f ν
  · set K : ℝ≥0 := (dyadicStrongMuckenhouptConst 𝒟 p w).toNNReal
    have hK_eq : (K : ℝ≥0∞) = dyadicStrongMuckenhouptConst 𝒟 p w :=
      ENNReal.coe_toNNReal hw.2.2.ne
    let A : ℝ := (K : ℝ)
    have hA_eq_toReal : A = (dyadicStrongMuckenhouptConst 𝒟 p w).toReal := rfl
    have hA_ge1 : 1 ≤ A := by
      have h1 : (1 : ℝ≥0) ≤ K := ENNReal.coe_le_coe.mp (hK_eq.symm ▸ hAw_ge1)
      exact_mod_cast h1
    have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
    have hA_ofReal : ENNReal.ofReal A = dyadicStrongMuckenhouptConst 𝒟 p w := by
      rw [ENNReal.ofReal_coe_nnreal, hK_eq]
    obtain ⟨⟨hr, hrp, hr1_half, hε_pos, _⟩, ⟨hw_r, hr_const⟩,
        ⟨hlow_pos, hup_pos, hε_lower, hε_upper⟩⟩ :=
      hw.exists_left_open_two hp (le_of_eq hK_eq.symm)
    set q : ℝ := p / (p - 1)
    set Kq : ℝ≥0 := Real.toNNReal (A ^ (q - 1))
    set δ : ℝ := reverseHolderExponent q Kq
    set r : ℝ := 1 + (p - 1) / (1 + δ)
    set ε : ℝ := p - r
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    have hr_pos : 0 < r := zero_lt_one.trans hr
    have hδ_pos : 0 < δ := by
      have hKq_pos : 0 < Kq :=
        Real.toNNReal_pos.mpr (Real.rpow_pos_of_pos hA_pos (q - 1))
      exact reverseHolderExponent_pos q hKq_pos
    let C_weak_r : ℝ :=
      weakDyadicTwoDimConst r * (4 ^ ((p - 1) / (1 + δ)) * A) ^ (2 + 1 / (2 * (r - 1)))
    have hC_weak_r_pos : 0 < C_weak_r := by
      have hw_pos_r := weakDyadicTwoDimConst_pos hr
      dsimp [C_weak_r]
      positivity
    let C_strong_r : ℝ := (p * 2 ^ p / ε * C_weak_r) ^ (1 / p)
    have hC_strong_r_pos : 0 < C_strong_r := by
      dsimp [C_strong_r]; positivity
    set f₀ : (Fin 2 → ℝ) → F := hf.mk f
    have hf₀_sm : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
    have hf_vol : f =ᵐ[volume] f₀ :=
      ae_of_ae_withDensity_two hw.1 (hw.2.1.mono fun _ h ↦ h.1) hf.ae_eq_mk
    rw [dyadicStrongMaximal_congr_ae (hf_vol.mono fun _ hy ↦ congrArg _ hy),
      eLpNorm_congr_ae hf.ae_eq_mk,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top
        (measurable_dyadicStrongMaximal 𝒟 f₀).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf₀_sm.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp_pos.le]
    have hint := lintegral_rpow_le_of_weak_rpow_of_le_const (μ := ν) (ν := ν)
      (T := dyadicStrongMaximal 𝒟) (f := f₀) (A := ENNReal.ofReal C_weak_r)
      hf₀_sm.eNorm.aemeasurable
      (measurable_dyadicStrongMaximal 𝒟 f₀).aemeasurable hr_pos hrp
      (fun s hs ↦ Eventually.of_forall fun x ↦ by
        conv_lhs => rw [← indicator_self_add_compl s f₀]
        exact dyadicStrongMaximal_add_le
          ((hf₀_sm.indicator hs).eNorm.aemeasurable) x)
      (fun g b hgb ↦ Eventually.of_forall fun x ↦ dyadicStrongMaximal_le_of_forall_le hgb x)
      (fun s hs t ht ↦ by
        have hweak := rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le hr hw_r (s.indicator f₀) ht
        refine hweak.trans (mul_le_mul_left ?_ _)
        have hpow_const :
            dyadicStrongMuckenhouptConst 𝒟 r w ^ (2 + 1 / (2 * (r - 1))) ≤
              ENNReal.ofReal ((4 ^ ((p - 1) / (1 + δ)) * A) ^ (2 + 1 / (2 * (r - 1)))) :=
          (ENNReal.rpow_le_rpow hr_const (by positivity)).trans_eq
            (ENNReal.ofReal_rpow_of_pos (by positivity))
        exact (mul_le_mul_right hpow_const _).trans_eq
          (ENNReal.ofReal_mul (weakDyadicTwoDimConst_pos hr).le).symm)
    have hnorm_r :
        (∫⁻ x, ‖dyadicStrongMaximal 𝒟 f₀ x‖ₑ ^ p ∂ν) ^ (1 / p) ≤
          ENNReal.ofReal C_strong_r * (∫⁻ x, ‖f₀ x‖ₑ ^ p ∂ν) ^ (1 / p) := by
      refine (ENNReal.rpow_le_rpow hint (by positivity)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.ofReal_rpow_of_pos hC_weak_r_pos,
        ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow (by positivity) hC_weak_r_pos.le]
    have hCr_le : C_strong_r ≤ strongDyadicTwoDimConst p * A ^ strongDyadicTwoDimExp p := by
      have hfactor1 :
          (p * 2 ^ p / ε) ^ (1 / p) ≤
            (p * 2 ^ p / leftOpenLowerConst p) ^ (1 / p) * A ^ (1 / (p * (p - 1))) := by
        have hdiv : p * 2 ^ p / ε ≤ p * 2 ^ p / leftOpenLowerConst p * A ^ (1 / (p - 1)) := by
          rw [div_le_iff₀ hε_pos]
          calc p * 2 ^ p
              = (p * 2 ^ p / leftOpenLowerConst p) * leftOpenLowerConst p := by
                rw [div_mul_cancel₀ _ hlow_pos.ne']
            _ = (p * 2 ^ p / leftOpenLowerConst p * A ^ (1 / (p - 1))) *
                  (leftOpenLowerConst p * A ^ (-(1 / (p - 1)))) := by
                rw [Real.rpow_neg hA_pos.le]
                calc (p * 2 ^ p / leftOpenLowerConst p) * leftOpenLowerConst p
                    = (p * 2 ^ p / leftOpenLowerConst p) * leftOpenLowerConst p *
                        (A ^ (1 / (p - 1)) * (A ^ (1 / (p - 1)))⁻¹) := by
                      rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hA_pos _).ne', mul_one]
                  _ = (p * 2 ^ p / leftOpenLowerConst p * A ^ (1 / (p - 1))) *
                        (leftOpenLowerConst p * (A ^ (1 / (p - 1)))⁻¹) := by ring
            _ ≤ (p * 2 ^ p / leftOpenLowerConst p * A ^ (1 / (p - 1))) * ε :=
                mul_le_mul_of_nonneg_left hε_lower (by positivity)
        calc (p * 2 ^ p / ε) ^ (1 / p)
            ≤ (p * 2 ^ p / leftOpenLowerConst p * A ^ (1 / (p - 1))) ^ (1 / p) :=
              Real.rpow_le_rpow (by positivity) hdiv (by positivity)
          _ = (p * 2 ^ p / leftOpenLowerConst p) ^ (1 / p) *
                (A ^ (1 / (p - 1))) ^ (1 / p) :=
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hA_pos.le _)
          _ = (p * 2 ^ p / leftOpenLowerConst p) ^ (1 / p) * A ^ (1 / (p * (p - 1))) := by
              rw [← Real.rpow_mul hA_pos.le, one_div_mul_one_div, mul_comm (p - 1) p]
      have hfactor2 : weakDyadicTwoDimConst r ^ (1 / p) ≤ weakDyadicTwoDimUpperBound p ^ (1 / p) :=
        Real.rpow_le_rpow (weakDyadicTwoDimConst_pos hr).le
          (weakDyadicTwoDimConst_le_upper hp hr1_half hrp.le) (by positivity)
      have hfactor3 :
          ((4 : ℝ) ^ ((p - 1) / (1 + δ))) ^ ((2 + 1 / (2 * (r - 1))) * (1 / p)) ≤
            (4 : ℝ) ^ ((p - 1) * (2 + 1 / (p - 1)) / p) := by
        rw [← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : (p - 1) / (1 + δ) ≤ p - 1 := div_le_self hp1.le (by linarith)
        have h2 : 1 / (2 * (r - 1)) ≤ 1 / (p - 1) := by
          rw [div_le_div_iff₀ (by positivity) hp1]
          nlinarith
        calc ((p - 1) / (1 + δ)) * ((2 + 1 / (2 * (r - 1))) * (1 / p))
            ≤ (p - 1) * ((2 + 1 / (p - 1)) * (1 / p)) := by gcongr
          _ = (p - 1) * (2 + 1 / (p - 1)) / p := by ring
      have hfactor4 :
          A ^ ((2 + 1 / (2 * (r - 1))) * (1 / p)) ≤
            A ^ ((1 / p) * (2 + 1 / (2 * (p - 1)))) *
              Real.exp (leftOpenUpperConst p / (p * (p - 1))) := by
        have hexp_split :
            (2 + 1 / (2 * (r - 1))) * (1 / p) =
              (1 / p) * (2 + 1 / (2 * (p - 1))) +
                (1 / (2 * p)) * (1 / (r - 1) - 1 / (p - 1)) := by
          field_simp [hp_pos.ne', hr1.ne', hp1.ne']
          ring
        rw [hexp_split, Real.rpow_add hA_pos]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hA_pos.le _)
        rw [Real.rpow_def_of_pos hA_pos]
        refine Real.exp_le_exp.mpr ?_
        have hdiff_eq : 1 / (r - 1) - 1 / (p - 1) = ε / ((r - 1) * (p - 1)) := by
          dsimp [ε]
          field_simp [hr1.ne', hp1.ne']
          ring
        have hdiff_le :
            1 / (r - 1) - 1 / (p - 1) ≤
              2 * leftOpenUpperConst p * A ^ (-(1 / (p - 1))) / (p - 1) ^ 2 := by
          rw [hdiff_eq]
          calc ε / ((r - 1) * (p - 1))
              ≤ (leftOpenUpperConst p * A ^ (-(1 / (p - 1)))) / (((p - 1) / 2) * (p - 1)) :=
                div_le_div₀ (mul_nonneg hup_pos.le (Real.rpow_nonneg hA_pos.le _)) hε_upper
                  (by positivity) (mul_le_mul_of_nonneg_right hr1_half hp1.le)
            _ = 2 * leftOpenUpperConst p * A ^ (-(1 / (p - 1))) / (p - 1) ^ 2 := by
                field_simp [hp1.ne']
        have hlog_bound := log_mul_rpow_neg_inv_le hA_ge1 (one_div_pos.mpr hp1)
        rw [one_div_one_div] at hlog_bound
        calc Real.log A * ((1 / (2 * p)) * (1 / (r - 1) - 1 / (p - 1)))
            ≤ Real.log A * ((1 / (2 * p)) *
                (2 * leftOpenUpperConst p * A ^ (-(1 / (p - 1))) / (p - 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
                (Real.log_nonneg hA_ge1)
          _ = (Real.log A * A ^ (-(1 / (p - 1)))) *
                (leftOpenUpperConst p / (p * (p - 1) ^ 2)) := by
              field_simp [hp_pos.ne', hp1.ne']
          _ ≤ (p - 1) * (leftOpenUpperConst p / (p * (p - 1) ^ 2)) :=
              mul_le_mul_of_nonneg_right hlog_bound (by positivity)
          _ = leftOpenUpperConst p / (p * (p - 1)) := by
              field_simp [hp_pos.ne', hp1.ne']
      have hlow : 0 < leftOpenLowerConst p := leftOpenLowerConst_pos hp
      have hup : 0 < weakDyadicTwoDimUpperBound p := weakDyadicTwoDimUpperBound_pos hp
      have h4_nonneg : 0 ≤ (4 : ℝ) ^ ((p - 1) / (1 + δ)) := Real.rpow_nonneg (by norm_num) _
      calc C_strong_r
          = (p * 2 ^ p / ε) ^ (1 / p) * weakDyadicTwoDimConst r ^ (1 / p) *
              (((4 : ℝ) ^ ((p - 1) / (1 + δ))) ^ ((2 + 1 / (2 * (r - 1))) * (1 / p)) *
                A ^ ((2 + 1 / (2 * (r - 1))) * (1 / p))) := by
            dsimp [C_strong_r, C_weak_r]
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (weakDyadicTwoDimConst_pos hr).le (by positivity),
              Real.mul_rpow h4_nonneg hA_pos.le,
              Real.mul_rpow (Real.rpow_nonneg h4_nonneg _) (Real.rpow_nonneg hA_pos.le _),
              ← Real.rpow_mul h4_nonneg,
              ← Real.rpow_mul hA_pos.le]
            ring
        _ ≤ ((p * 2 ^ p / leftOpenLowerConst p) ^ (1 / p) * A ^ (1 / (p * (p - 1)))) *
              weakDyadicTwoDimUpperBound p ^ (1 / p) *
              ((4 : ℝ) ^ ((p - 1) * (2 + 1 / (p - 1)) / p) *
                (A ^ ((1 / p) * (2 + 1 / (2 * (p - 1)))) *
                  Real.exp (leftOpenUpperConst p / (p * (p - 1))))) :=
            mul_le_mul
              (mul_le_mul hfactor1 hfactor2
                (Real.rpow_nonneg (weakDyadicTwoDimConst_pos hr).le _)
                (mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) hlow.le) _)
                  (Real.rpow_nonneg hA_pos.le _)))
              (mul_le_mul hfactor3 hfactor4
                (Real.rpow_nonneg hA_pos.le _)
                (Real.rpow_nonneg (by norm_num) _))
              (mul_nonneg (Real.rpow_nonneg h4_nonneg _) (Real.rpow_nonneg hA_pos.le _))
              (mul_nonneg
                (mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) hlow.le) _)
                  (Real.rpow_nonneg hA_pos.le _))
                (Real.rpow_nonneg hup.le _))
        _ = strongDyadicTwoDimConst p *
              (A ^ (1 / (p * (p - 1))) * A ^ ((1 / p) * (2 + 1 / (2 * (p - 1))))) := by
            rw [strongDyadicTwoDimConst_def]; ring
        _ = strongDyadicTwoDimConst p * A ^ strongDyadicTwoDimExp p := by
            rw [← Real.rpow_add hA_pos, strongDyadicTwoDimExp_def]
            congr 2
            field_simp [hp_pos.ne', hp1.ne']
            ring
    refine hnorm_r.trans (mul_le_mul_left ?_ _)
    refine (ENNReal.ofReal_le_ofReal hCr_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (strongDyadicTwoDimConst_pos hp).le,
      ← ENNReal.ofReal_rpow_of_pos hA_pos, hA_ofReal]
  · change eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (strongDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p *
        eLpNorm f (ENNReal.ofReal p) ν
    have hexp_pos : 0 < strongDyadicTwoDimExp p := by
      rw [strongDyadicTwoDimExp_def]; positivity
    have hCpos :
        (0 : ℝ≥0∞) <
          ENNReal.ofReal (strongDyadicTwoDimConst p) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ strongDyadicTwoDimExp p :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (strongDyadicTwoDimConst_pos hp)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hCpos.ne']
    exact le_top

end StrongDyadicTwoDim

/-! ### 3. Concrete Two-Dimensional Strong-Type Benchmark -/

section Benchmarks

/-- **Concrete two-dimensional benchmark for Theorem 2.7.** For
the standard product dyadic grid `𝒟`, exponent `p = 2`, unit weight `w ≡ 1`, and the unit-square
indicator `f = 1_{[0, 1) × [0, 1)}`, `strongDyadicTwoDimExp 2 = 7 / 4`,
`0 < strongDyadicTwoDimConst 2`, `IsDyadicStrongMuckenhouptWeight 𝒟 2 w`,
`eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1`, and
`eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal 2) (volume.withDensity w) ≤
ENNReal.ofReal (strongDyadicTwoDimConst 2)`. -/
theorem dyadicStrongMaximal_two_strong_unitBox_benchmark :
    let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
    let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    let U : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1]
    let f : (Fin 2 → ℝ) → ℝ := U.indicator 1
    strongDyadicTwoDimExp 2 = 7 / 4 ∧
      0 < strongDyadicTwoDimConst 2 ∧
      IsDyadicStrongMuckenhouptWeight 𝒟 2 w ∧
      eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1 ∧
      eLpNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal 2) (volume.withDensity w) ≤
        ENNReal.ofReal (strongDyadicTwoDimConst 2) := by
  let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
  let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
  let U : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1]
  let f : (Fin 2 → ℝ) → ℝ := U.indicator 1
  have hp : (1 : ℝ) < 2 := by norm_num
  have hw : IsDyadicStrongMuckenhouptWeight 𝒟 2 w := isDyadicStrongMuckenhouptWeight_const_one 𝒟 hp
  have hwith : volume.withDensity w = volume := withDensity_one
  have hU_meas : MeasurableSet U :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ico
  have hU_vol : volume U = 1 := by
    rw [volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Ico]
  have hf_meas : AEStronglyMeasurable f volume :=
    (aestronglyMeasurable_const.indicator hU_meas)
  have hLp : eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1 := by
    rw [hwith, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hf_meas,
      ENNReal.toReal_ofReal (by norm_num)]
    have hint : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂volume = 1 := by
      rw [← hU_vol, ← setLIntegral_one, ← lintegral_indicator hU_meas]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ U <;> simp [f, hx, ENNReal.zero_rpow_of_pos two_pos]
    rw [hint, ENNReal.one_rpow]
  refine ⟨strongDyadicTwoDimExp_two, strongDyadicTwoDimConst_pos hp, hw, hLp, ?_⟩
  have hbound := eLpNorm_dyadicStrongMaximal_two_le (𝒟 := 𝒟) hp hw f
  rw [dyadicStrongMuckenhouptConst_const_one 𝒟 hp, ENNReal.one_rpow, mul_one, hLp, mul_one]
    at hbound
  exact hbound

end Benchmarks

end Papers.arxiv_2609_17246
