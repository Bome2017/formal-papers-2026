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

public import PaperLib.Analysis.StrongMaximal.StrongWeight
public import Papers.arxiv_2609_17246.DualSparseChain
public import Papers.arxiv_2609_17246.WeightedSelection

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Two-Dimensional Dyadic Strong Maximal Weak-Type `(p, p)` Bound

This module formalizes Theorem 2.6 of Ombrosi–Rey
(`arXiv:2609.17246v1`, Section 2), establishing the sharp weak-type `(p, p)` bound
`‖M_{ℛ_2}‖_{L^p(w) → L^{p, ∞}(w)} ≤ c_p [w]_{A_p(ℛ_2)}^{(1 / p)(2 + 1 / (2(p - 1)))}` for every
`1 < p < ∞` and every two-dimensional dyadic strong Muckenhoupt weight `w ∈ A_p(ℛ_2)`:

1. **Converse Hölder duality (`rpow_mul_withDensity_rectShadow_le`)**:
   combining weighted $(P_2)$ selection (`p2_weighted_selection`), Hölder duality between `L^p(w)`
   and `L^q(σ)`, and the dual sparse-chain inequality
   (`lintegral_rpow_sum_indicator_withDensity_dual_le`) gives the uniform bound
   `t^p w(sh(ℰ)) ≤ weakDyadicTwoDimConst p * [w]_{A_p(ℛ_2)}^{2 + 1 / (2(p - 1))} ∫ ‖f‖ₑ^p dw`
   for every finite family `ℰ` of dyadic rectangles where `⨍_R ‖f‖ₑ > t`.
2. **Theorem 2.6 (`rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le`,
   `rpow_mul_withDensity_le_dyadicStrongMaximal_two_le`,
   `eLorentzNorm_dyadicStrongMaximal_two_le`)**: exhausting `{M_{ℛ_2} f > t}` by an increasing
   sequence of finite subfamilies of `{R | IsDyadicRect 𝒟 R ∧ t < ⨍_R ‖f‖ₑ}` via
   `countable_setOf_isDyadicRect` and `Monotone.measure_iUnion` yields the level-set and weak
   `L^{p, ∞}(w)` bounds for `dyadicStrongMaximal`.
3. **Concrete two-dimensional benchmark (`dyadicStrongMaximal_two_unitBox_benchmark`)**:
   verifying non-vacuity and explicit constant positivity on the unit square `[0, 1) × [0, 1)` at
   `p = 2` and `w ≡ 1`.

## Main declarations

* `Papers.arxiv_2609_17246.weakDyadicTwoDimConst`,
  `Papers.arxiv_2609_17246.weakDyadicTwoDimConst_pos`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_rectShadow_le`.
* `Papers.arxiv_2609_17246.rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicStrongMaximal_two_le`,
  `Papers.arxiv_2609_17246.eLorentzNorm_dyadicStrongMaximal_two_le`.
* `Papers.arxiv_2609_17246.dyadicStrongMaximal_two_unitBox_benchmark`.

## Source correspondence

* `\label{weak:dyadic:2dim}` (`arXiv:2609.17246v1`, Section 2, Theorem 2.6, lines 792–949):
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_rectShadow_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le`,
  `Papers.arxiv_2609_17246.rpow_mul_withDensity_le_dyadicStrongMaximal_two_le`,
  `Papers.arxiv_2609_17246.eLorentzNorm_dyadicStrongMaximal_two_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_17246

/-! ### 3. Converse Hölder Duality and Finite-Family Shadow Bound -/

section ConverseHolderAndShadow

/-- Explicit constant `C_weak2(p) > 0` in the two-dimensional dyadic weak-type `(p, p)` bound
(`arXiv:2609.17246v1`, Theorem 2.6) for `1 < p`. -/
noncomputable def weakDyadicTwoDimConst (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + 2 * p) * dualSparseChainConst p ^ (p - 1)

theorem weakDyadicTwoDimConst_def (p : ℝ) :
    weakDyadicTwoDimConst p = (2 : ℝ) ^ (1 + 2 * p) * dualSparseChainConst p ^ (p - 1) :=
  rfl

/-- Positivity of `weakDyadicTwoDimConst p` for `1 < p`. -/
theorem weakDyadicTwoDimConst_pos {p : ℝ} (hp : 1 < p) : 0 < weakDyadicTwoDimConst p := by
  have hdual := dualSparseChainConst_pos hp
  rw [weakDyadicTwoDimConst_def]
  positivity

private lemma exists_measurable_le_setLIntegral_eq_finset {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (ℰ : Finset (Set α)) (hℰ : ∀ R ∈ ℰ, MeasurableSet R) (φ : α → ℝ≥0∞) :
    ∃ ψ : α → ℝ≥0∞, Measurable ψ ∧ (∀ x, ψ x ≤ φ x) ∧
      ∀ R ∈ ℰ, ∫⁻ y in R, ψ y ∂μ = ∫⁻ y in R, φ y ∂μ := by
  classical
  have hex : ∀ R ∈ ℰ, ∃ u : α → ℝ≥0∞, Measurable u ∧ u ≤ φ ∧
      ∫⁻ y in R, u y ∂μ = ∫⁻ y in R, φ y ∂μ := by
    intro R _
    obtain ⟨u, hum, hule, hueq⟩ := exists_measurable_le_lintegral_eq (μ.restrict R) φ
    exact ⟨u, hum, hule, hueq.symm⟩
  let u : Set α → α → ℝ≥0∞ := fun R ↦ if hR : R ∈ ℰ then Classical.choose (hex R hR) else 0
  have hu_spec : ∀ {R : Set α} (hR : R ∈ ℰ),
      Measurable (u R) ∧ u R ≤ φ ∧ ∫⁻ y in R, u R y ∂μ = ∫⁻ y in R, φ y ∂μ := by
    intro R hR
    have h := Classical.choose_spec (hex R hR)
    simpa only [u, hR, ↓reduceDIte] using h
  have hmeas_sup : ∀ s : Finset (Set α), (∀ R ∈ s, MeasurableSet R) →
      (∀ R ∈ s, Measurable (u R)) → Measurable fun x ↦ s.sup (fun R ↦ R.indicator (u R)) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert S s' _ ih =>
      intro hs hsu
      simp only [Finset.sup_insert]
      exact ((hsu S (Finset.mem_insert_self S s')).indicator
        (hs S (Finset.mem_insert_self S s'))).sup
        (ih (fun T hT ↦ hs T (Finset.mem_insert_of_mem hT))
          (fun T hT ↦ hsu T (Finset.mem_insert_of_mem hT)))
  refine ⟨fun x ↦ ℰ.sup (fun R ↦ R.indicator (u R)) x,
    hmeas_sup ℰ hℰ (fun _ hR ↦ (hu_spec hR).1), fun x ↦ ?_, fun R hR ↦ ?_⟩
  · simp only [Finset.sup_apply]
    refine Finset.sup_le fun R hR ↦ ?_
    by_cases hxR : x ∈ R
    · rw [Set.indicator_of_mem hxR]
      exact (hu_spec hR).2.1 x
    · simp [hxR]
  · refine le_antisymm ?_ ?_
    · refine lintegral_mono fun y ↦ ?_
      simp only [Finset.sup_apply]
      refine Finset.sup_le fun S hS ↦ ?_
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS]
        exact (hu_spec hS).2.1 y
      · simp [hyS]
    · rw [← (hu_spec hR).2.2]
      refine lintegral_mono_ae ((ae_restrict_mem (hℰ R hR)).mono fun y hyR ↦ ?_)
      simp only [Finset.sup_apply]
      calc u R y = R.indicator (u R) y := (Set.indicator_of_mem hyR (u R)).symm
        _ ≤ ℰ.sup (fun S ↦ S.indicator (u S) y) :=
          Finset.le_sup (f := fun S ↦ S.indicator (u S) y) hR

private lemma mul_rpow_sub_one_eq_rpow_two {a : ℝ≥0∞} (ha₀ : a ≠ 0) (ha_top : a ≠ ∞) (p : ℝ) :
    a * a ^ (p - 1) = a ^ p := by
  have h := (ENNReal.rpow_add (x := a) 1 (p - 1) ha₀ ha_top).symm
  rwa [ENNReal.rpow_one, add_sub_cancel] at h

/-- **Uniform weighted shadow bound for finite families of high-average dyadic rectangles.**
For `1 < p`, `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, `t > 0`, and any finite family `ℰ` of
two-dimensional `𝒟`-dyadic rectangles with `ENNReal.ofReal t < ⨍⁻ y in R, ‖f y‖ₑ ∂volume` for
every `R ∈ ℰ`,
`ENNReal.ofReal t ^ p * (volume.withDensity w) (rectShadow ℰ) ≤
ENNReal.ofReal (weakDyadicTwoDimConst p) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w)`. -/
theorem rpow_mul_withDensity_rectShadow_le {𝒟 : Fin 2 → DyadicGrid} {p : ℝ} (hp : 1 < p)
    {w : (Fin 2 → ℝ) → ℝ≥0∞} (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [ENorm F] (f : (Fin 2 → ℝ) → F) {t : ℝ} (_ht : 0 < t)
    (ℰ : Finset (Set (Fin 2 → ℝ))) (hℰ : ∀ R ∈ ℰ, IsDyadicRect 𝒟 R)
    (hℰ_gt : ∀ R ∈ ℰ, ENNReal.ofReal t < ⨍⁻ y in R, ‖f y‖ₑ ∂volume) :
    ENNReal.ofReal t ^ p * (volume.withDensity w) (rectShadow ℰ) ≤
      ENNReal.ofReal (weakDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hq : 1 < q := hpq.symm.lt
  have hq_pos : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := hpq.symm.sub_one_pos
  have hpq_mul : (p - 1) * q = p := by
    dsimp [q]
    field_simp [hp1.ne']
  have hAw_ge1 : 1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
    one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1
  have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w := zero_lt_one.trans_le hAw_ge1
  let μw : Measure (Fin 2 → ℝ) := volume.withDensity w
  rcases eq_or_ne (∫⁻ x, ‖f x‖ₑ ^ p ∂μw) ∞ with hftop | hffin
  · have hCpos : (0 : ℝ≥0∞) < ENNReal.ofReal (weakDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (weakDyadicTwoDimConst_pos hp)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [hftop, ENNReal.mul_top hCpos.ne']
    exact le_top
  obtain ⟨ψ, hψ_meas, hψ_le, hψ_int⟩ := exists_measurable_le_setLIntegral_eq_finset volume ℰ
    (fun R hR ↦ (hℰ R hR).measurableSet) (fun x ↦ ‖f x‖ₑ)
  have hψp_le : ∫⁻ x, ψ x ^ p ∂μw ≤ ∫⁻ x, ‖f x‖ₑ ^ p ∂μw :=
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hψ_le x) hp_pos.le
  have hψfin : ∫⁻ x, ψ x ^ p ∂μw ≠ ∞ := ne_top_of_le_ne_top hffin hψp_le
  suffices hmain :
      ENNReal.ofReal t ^ p * μw (rectShadow ℰ) ≤
        ENNReal.ofReal (weakDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
          ∫⁻ x, ψ x ^ p ∂μw from
    hmain.trans (mul_le_mul_right hψp_le _)
  let σ : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦ w x ^ (-(1 / (p - 1)))
  let μσ : Measure (Fin 2 → ℝ) := volume.withDensity σ
  have hσ : IsDyadicStrongMuckenhouptWeight 𝒟 q σ :=
    (isDyadicStrongMuckenhouptWeight_dual_iff 𝒟 hpq hw.1 hw.2.1).mpr hw
  have hσ_pos_lt : ∀ᵐ x ∂volume, 0 < σ x ∧ σ x < ∞ := hσ.2.1
  obtain ⟨𝒢, h𝒢ℰ, hP2, hsel⟩ := p2_weighted_selection hp hw ℰ hℰ
  have h𝒢 : ∀ R ∈ 𝒢, IsDyadicRect 𝒟 R := fun R hR ↦ hℰ R (h𝒢ℰ hR)
  let g : (Fin 2 → ℝ) → ℝ≥0∞ := fun y ↦ ψ y * w y ^ (1 / (p - 1))
  have hg_aemeas_vol : AEMeasurable g volume :=
    hψ_meas.aemeasurable.mul (hw.1.pow_const _)
  have hg_aemeas : AEMeasurable g μσ :=
    hg_aemeas_vol.mono_ac (withDensity_absolutelyContinuous volume σ)
  have hg_lintegral_eq : ∀ R : Set (Fin 2 → ℝ), MeasurableSet R →
      ∫⁻ y in R, g y ∂μσ = ∫⁻ y in R, ψ y ∂volume := by
    intro R hRm
    rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume hσ.1.restrict _ hRm
      (ae_restrict_of_ae (hσ_pos_lt.mono fun _ h ↦ h.2))]
    refine lintegral_congr_ae <| (ae_restrict_of_ae hw.2.1).mono fun y ⟨hy0, hytop⟩ ↦ ?_
    dsimp [g, σ]
    rw [mul_left_comm, ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne, neg_add_cancel, ENNReal.rpow_zero,
      mul_one]
  have hgp_eq : ∫⁻ x, g x ^ p ∂μσ = ∫⁻ x, ψ x ^ p ∂μw := by
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hσ.1
        (hσ_pos_lt.mono fun _ h ↦ h.2),
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume hw.1
        (hw.2.1.mono fun _ h ↦ h.2)]
    refine lintegral_congr_ae <| hw.2.1.mono fun y ⟨hy0, hytop⟩ ↦ ?_
    dsimp [g, σ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul, mul_left_comm,
      ← ENNReal.rpow_add _ _ hy0.ne' hytop.ne,
      show -(1 / (p - 1)) + 1 / (p - 1) * p = 1 by field_simp [hp1.ne']; ring,
      ENNReal.rpow_one, mul_comm]
  have hgR_lt_top : ∀ R ∈ 𝒢, ∫⁻ y in R, g y ∂μσ < ∞ := by
    intro R hR
    obtain ⟨k, m, rfl⟩ := (isDyadicRect_def 𝒟 R).mp (h𝒢 R hR)
    have hR_meas := measurableSet_dyadicRect 𝒟 k m
    have h1 : ∫⁻ y in dyadicRect 𝒟 k m, g y ∂μσ =
        ∫⁻ y, g y * (dyadicRect 𝒟 k m).indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂μσ := by
      rw [← lintegral_indicator hR_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ dyadicRect 𝒟 k m <;> simp [hy]
    rw [h1]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μσ hpq hg_aemeas
      (measurable_const.indicator hR_meas).aemeasurable).trans_lt ?_
    have hind_q : ∫⁻ y, ((dyadicRect 𝒟 k m).indicator (fun _ ↦ (1 : ℝ≥0∞)) y) ^ q ∂μσ =
        μσ (dyadicRect 𝒟 k m) := by
      rw [← setLIntegral_one, ← lintegral_indicator hR_meas]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ dyadicRect 𝒟 k m <;> simp [hy, ENNReal.zero_rpow_of_pos hq_pos]
    rw [hgp_eq, hind_q]
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hψfin)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (hσ.withDensity_dyadicRect_lt_top hq k m).ne)
  let c : Set (Fin 2 → ℝ) → ℝ := fun R ↦
    ((μσ R).toReal⁻¹ * (∫⁻ y in R, g y ∂μσ).toReal) ^ (p - 1)
  have hc_nonneg : ∀ R ∈ 𝒢, 0 ≤ c R := fun R _ ↦
    Real.rpow_nonneg (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) ENNReal.toReal_nonneg) _
  have hc_ofReal : ∀ R ∈ 𝒢,
      ENNReal.ofReal (c R) = ((μσ R)⁻¹ * ∫⁻ y in R, g y ∂μσ) ^ (p - 1) := by
    intro R hR
    obtain ⟨k, m, rfl⟩ := (isDyadicRect_def 𝒟 R).mp (h𝒢 R hR)
    have hμσ0 : μσ (dyadicRect 𝒟 k m) ≠ 0 := (hσ.withDensity_dyadicRect_pos k m).ne'
    have hμσtop : μσ (dyadicRect 𝒟 k m) ≠ ∞ := (hσ.withDensity_dyadicRect_lt_top hq k m).ne
    have hgtop : ∫⁻ y in dyadicRect 𝒟 k m, g y ∂μσ ≠ ∞ := (hgR_lt_top _ hR).ne
    dsimp [c]
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1.le,
      ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hμσ0 hμσtop),
      ENNReal.ofReal_toReal hμσtop, ENNReal.ofReal_toReal hgtop]
  have hc_q_mul : ∀ R ∈ 𝒢,
      ENNReal.ofReal (c R) ^ q * μσ R = (μσ R ^ (p - 1))⁻¹ * (∫⁻ y in R, g y ∂μσ) ^ p := by
    intro R hR
    obtain ⟨k, m, rfl⟩ := (isDyadicRect_def 𝒟 R).mp (h𝒢 R hR)
    have hμσ0 : μσ (dyadicRect 𝒟 k m) ≠ 0 := (hσ.withDensity_dyadicRect_pos k m).ne'
    have hμσtop : μσ (dyadicRect 𝒟 k m) ≠ ∞ := (hσ.withDensity_dyadicRect_lt_top hq k m).ne
    rw [hc_ofReal _ hR, ← ENNReal.rpow_mul, hpq_mul,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      ← mul_rpow_sub_one_eq_rpow_two (ENNReal.inv_ne_zero.mpr hμσtop)
        (ENNReal.inv_ne_top.mpr hμσ0) p,
      ENNReal.inv_rpow]
    calc (((μσ (dyadicRect 𝒟 k m))⁻¹ * ((μσ (dyadicRect 𝒟 k m)) ^ (p - 1))⁻¹) *
            (∫⁻ y in dyadicRect 𝒟 k m, g y ∂μσ) ^ p) * μσ (dyadicRect 𝒟 k m)
        = (((μσ (dyadicRect 𝒟 k m))⁻¹ * μσ (dyadicRect 𝒟 k m)) *
            ((μσ (dyadicRect 𝒟 k m)) ^ (p - 1))⁻¹) *
            (∫⁻ y in dyadicRect 𝒟 k m, g y ∂μσ) ^ p := by ring
      _ = ((μσ (dyadicRect 𝒟 k m)) ^ (p - 1))⁻¹ *
            (∫⁻ y in dyadicRect 𝒟 k m, g y ∂μσ) ^ p := by
          rw [ENNReal.inv_mul_cancel hμσ0 hμσtop, one_mul]
  have hc_dual_id : ∀ R ∈ 𝒢,
      ENNReal.ofReal (c R) ^ q * μσ R = ENNReal.ofReal (c R) * ∫⁻ y in R, g y ∂μσ := by
    intro R hR
    rw [hc_q_mul R hR, hc_ofReal R hR, ENNReal.mul_rpow_of_nonneg _ _ hp1.le, ENNReal.inv_rpow]
    calc ((μσ R) ^ (p - 1))⁻¹ * (∫⁻ y in R, g y ∂μσ) ^ p
      _ = ((μσ R) ^ (p - 1))⁻¹ *
            ((∫⁻ y in R, g y ∂μσ) * (∫⁻ y in R, g y ∂μσ) ^ (p - 1)) := by
          by_cases hI0 : ∫⁻ y in R, g y ∂μσ = 0
          · simp [hI0, ENNReal.zero_rpow_of_pos hp_pos]
          · rw [mul_rpow_sub_one_eq_rpow_two hI0 (hgR_lt_top R hR).ne p]
      _ = ((μσ R) ^ (p - 1))⁻¹ * (∫⁻ y in R, g y ∂μσ) ^ (p - 1) *
            ∫⁻ y in R, g y ∂μσ := by ring
  set S_c : ℝ≥0∞ := ∑ R ∈ 𝒢, ENNReal.ofReal (c R) ^ q * μσ R
  have hSc_ne_top : S_c ≠ ∞ := by
    refine ENNReal.sum_ne_top.mpr fun R hR ↦ ?_
    obtain ⟨k, m, rfl⟩ := (isDyadicRect_def 𝒟 R).mp (h𝒢 R hR)
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq_pos.le ENNReal.ofReal_ne_top)
      (hσ.withDensity_dyadicRect_lt_top hq k m).ne
  have h𝒢_bound :
      ENNReal.ofReal t ^ p * μw (rectShadow 𝒢) ≤ dyadicStrongMuckenhouptConst 𝒟 p w * S_c := by
    have hsub_union : μw (rectShadow 𝒢) ≤ ∑ R ∈ 𝒢, μw R := measure_biUnion_finset_le 𝒢 _
    calc ENNReal.ofReal t ^ p * μw (rectShadow 𝒢)
      _ ≤ ENNReal.ofReal t ^ p * ∑ R ∈ 𝒢, μw R := mul_le_mul_right hsub_union _
      _ = ∑ R ∈ 𝒢, ENNReal.ofReal t ^ p * μw R := Finset.mul_sum _ _ _
      _ ≤ ∑ R ∈ 𝒢, dyadicStrongMuckenhouptConst 𝒟 p w * (ENNReal.ofReal (c R) ^ q * μσ R) := by
          refine Finset.sum_le_sum fun R hR ↦ ?_
          have hR_mem_ℰ : R ∈ ℰ := h𝒢ℰ hR
          have hR_int_eq := hψ_int R hR_mem_ℰ
          obtain ⟨k, m, rfl⟩ := (isDyadicRect_def 𝒟 R).mp (h𝒢 R hR)
          set R₀ : Set (Fin 2 → ℝ) := dyadicRect 𝒟 k m
          have hR₀_meas := measurableSet_dyadicRect 𝒟 k m
          have hR₀0 : 0 < volume R₀ := volume_dyadicRect_pos 𝒟 k m
          have hR₀top : volume R₀ ≠ ∞ := volume_dyadicRect_ne_top 𝒟 k m
          have hμσ0 : μσ R₀ ≠ 0 := (hσ.withDensity_dyadicRect_pos k m).ne'
          have hμσtop : μσ R₀ ≠ ∞ := (hσ.withDensity_dyadicRect_lt_top hq k m).ne
          have hgt_int : ENNReal.ofReal t * volume R₀ ≤ ∫⁻ y in R₀, ψ y ∂volume := by
            have h := (hℰ_gt R₀ hR_mem_ℰ).le
            rw [setLAverage_eq, ← hR_int_eq] at h
            exact (ENNReal.le_div_iff_mul_le (.inl hR₀0.ne') (.inl hR₀top)).mp h
          have hpow_int :
              ENNReal.ofReal t ^ p * volume R₀ ^ p ≤ (∫⁻ y in R₀, g y ∂μσ) ^ p := by
            rw [hg_lintegral_eq R₀ hR₀_meas]
            exact (ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le).symm.trans_le
              (ENNReal.rpow_le_rpow hgt_int hp_pos.le)
          have hI_eq :
              (∫⁻ y in R₀, g y ∂μσ) ^ p =
                μσ R₀ ^ (p - 1) * (ENNReal.ofReal (c R₀) ^ q * μσ R₀) := by
            rw [hc_q_mul R₀ hR, ← mul_assoc,
              ENNReal.mul_inv_cancel
                (ENNReal.rpow_pos (hσ.withDensity_dyadicRect_pos k m) hμσtop).ne'
                (ENNReal.rpow_ne_top_of_nonneg hp1.le hμσtop),
              one_mul]
          have hvol_cancel : (volume R₀ ^ p)⁻¹ * volume R₀ ^ p = 1 :=
            ENNReal.inv_mul_cancel (ENNReal.rpow_pos hR₀0 hR₀top).ne'
              (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hR₀top)
          calc ENNReal.ofReal t ^ p * μw R₀
            _ = ((volume R₀ ^ p)⁻¹ * (ENNReal.ofReal t ^ p * volume R₀ ^ p)) * μw R₀ := by
                rw [mul_left_comm (volume R₀ ^ p)⁻¹, hvol_cancel, mul_one]
            _ ≤ ((volume R₀ ^ p)⁻¹ * (μσ R₀ ^ (p - 1) * (ENNReal.ofReal (c R₀) ^ q * μσ R₀))) *
                  μw R₀ :=
                mul_le_mul_left (mul_le_mul_right (hpow_int.trans_eq hI_eq) _) _
            _ = ((⨍⁻ y in R₀, w y ∂volume) * (⨍⁻ y in R₀, σ y ∂volume) ^ (p - 1)) *
                  (ENNReal.ofReal (c R₀) ^ q * μσ R₀) := by
                dsimp [μw, μσ]
                rw [withDensity_apply w hR₀_meas, withDensity_apply σ hR₀_meas,
                  ← measure_mul_setLAverage w hR₀top,
                  ← measure_mul_setLAverage σ hR₀top,
                  ENNReal.mul_rpow_of_nonneg _ _ hp1.le]
                have hring :
                    ((volume R₀ ^ p)⁻¹ *
                        ((volume R₀ ^ (p - 1) * (⨍⁻ y in R₀, σ y ∂volume) ^ (p - 1)) *
                          (ENNReal.ofReal (c R₀) ^ q * (volume R₀ * ⨍⁻ y in R₀, σ y ∂volume)))) *
                      (volume R₀ * ⨍⁻ y in R₀, w y ∂volume) =
                    ((volume R₀ ^ p)⁻¹ * (volume R₀ * volume R₀ ^ (p - 1))) *
                      (((⨍⁻ y in R₀, w y ∂volume) * (⨍⁻ y in R₀, σ y ∂volume) ^ (p - 1)) *
                        (ENNReal.ofReal (c R₀) ^ q * (volume R₀ * ⨍⁻ y in R₀, σ y ∂volume))) := by
                  ring
                rw [hring, mul_rpow_sub_one_eq_rpow_two hR₀0.ne' hR₀top p, hvol_cancel, one_mul]
            _ ≤ dyadicStrongMuckenhouptConst 𝒟 p w * (ENNReal.ofReal (c R₀) ^ q * μσ R₀) :=
                mul_le_mul_left (mul_rpow_setLAverage_dyadicRect_le 𝒟 p w k m) _
      _ = dyadicStrongMuckenhouptConst 𝒟 p w * S_c := by
          rw [← Finset.mul_sum]
  let H : (Fin 2 → ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (∑ R ∈ 𝒢, R.indicator (fun _ ↦ c R) x)
  have hH_meas : Measurable H := by
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum 𝒢 fun R hR ↦ ?_)
    exact measurable_const.indicator (h𝒢 R hR).measurableSet
  have hSc_eq_int : S_c = ∫⁻ x, g x * H x ∂μσ := by
    have hterm : ∀ R ∈ 𝒢,
        ENNReal.ofReal (c R) ^ q * μσ R =
          ∫⁻ x, g x * ENNReal.ofReal (R.indicator (fun _ ↦ c R) x) ∂μσ := by
      intro R hR
      rw [hc_dual_id R hR, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_indicator (h𝒢 R hR).measurableSet]
      refine lintegral_congr fun x ↦ ?_
      by_cases hxR : x ∈ R <;> simp [hxR, mul_comm]
    have hsum_int : ∀ s : Finset (Set (Fin 2 → ℝ)),
        (∀ R ∈ s, MeasurableSet R) →
        ∑ R ∈ s, ∫⁻ x, g x * ENNReal.ofReal (R.indicator (fun _ ↦ c R) x) ∂μσ =
          ∫⁻ x, ∑ R ∈ s, g x * ENNReal.ofReal (R.indicator (fun _ ↦ c R) x) ∂μσ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert S s' hS ih =>
        intro hs
        rw [Finset.sum_insert hS, ih (fun R hR ↦ hs R (Finset.mem_insert_of_mem hR))]
        symm
        calc ∫⁻ x, ∑ R ∈ insert S s', g x * ENNReal.ofReal (R.indicator (fun _ ↦ c R) x) ∂μσ
            = ∫⁻ x, (g x * ENNReal.ofReal (S.indicator (fun _ ↦ c S) x) +
                ∑ R ∈ s', g x * ENNReal.ofReal (R.indicator (fun _ ↦ c R) x)) ∂μσ := by
              refine lintegral_congr fun x ↦ ?_
              rw [Finset.sum_insert hS]
          _ = ∫⁻ x, g x * ENNReal.ofReal (S.indicator (fun _ ↦ c S) x) ∂μσ +
                ∫⁻ x, ∑ R ∈ s', g x * ENNReal.ofReal (R.indicator (fun _ ↦ c R) x) ∂μσ :=
              lintegral_add_left'
                (hg_aemeas.mul (ENNReal.measurable_ofReal.comp
                  (measurable_const.indicator
                    (hs S (Finset.mem_insert_self S s')))).aemeasurable) _
    change ∑ R ∈ 𝒢, ENNReal.ofReal (c R) ^ q * μσ R = ∫⁻ x, g x * H x ∂μσ
    rw [Finset.sum_congr rfl hterm, hsum_int 𝒢 (fun R hR ↦ (h𝒢 R hR).measurableSet)]
    refine lintegral_congr fun x ↦ ?_
    dsimp [H]
    rw [ENNReal.ofReal_sum_of_nonneg fun R hR ↦ Set.indicator_nonneg (fun _ _ ↦ hc_nonneg R hR) x,
      Finset.mul_sum]
  have hSc_self :
      S_c ≤
        (∫⁻ x, ψ x ^ p ∂μw) ^ (1 / p) *
          (ENNReal.ofReal (dualSparseChainConst p) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ ((q - 1) ^ 2 / 2) * S_c) ^ (1 / q) := by
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μσ hpq hg_aemeas hH_meas.aemeasurable
    have hdual : ∫⁻ x, H x ^ q ∂μσ ≤
        ENNReal.ofReal (dualSparseChainConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ ((q - 1) ^ 2 / 2) * S_c :=
      lintegral_rpow_sum_indicator_withDensity_dual_le hp hw hP2 h𝒢 hc_nonneg
    rw [hSc_eq_int]
    refine hhold.trans ?_
    rw [hgp_eq, ← hSc_eq_int]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hdual (by positivity : 0 ≤ 1 / q)) _
  have hSc_bound :
      S_c ≤
        ENNReal.ofReal (dualSparseChainConst p ^ (p - 1)) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (1 / (2 * (p - 1))) *
          ∫⁻ x, ψ x ^ p ∂μw := by
    by_cases hSc0 : S_c = 0
    · rw [hSc0]
      exact zero_le
    · have hSc_pow := ENNReal.rpow_le_rpow hSc_self hp_pos.le
      have hp_div_q : p / q = p - 1 := by
        dsimp [q]
        field_simp [hp_pos.ne', hp1.ne']
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul, one_div_mul_eq_div, hp_div_q,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
        ENNReal.mul_rpow_of_nonneg _ _ hp1.le,
        ENNReal.ofReal_rpow_of_pos (dualSparseChainConst_pos hp),
        ← ENNReal.rpow_mul,
        show ((q - 1) ^ 2 / 2) * (p - 1) = 1 / (2 * (p - 1)) by
          dsimp [q]
          field_simp [hp1.ne']
          ring,
        ← mul_rpow_sub_one_eq_rpow_two hSc0 hSc_ne_top p] at hSc_pow
      have hrearr :
          (∫⁻ x, ψ x ^ p ∂μw) *
              ((ENNReal.ofReal (dualSparseChainConst p ^ (p - 1)) *
                  dyadicStrongMuckenhouptConst 𝒟 p w ^ (1 / (2 * (p - 1)))) *
                S_c ^ (p - 1)) =
            ((ENNReal.ofReal (dualSparseChainConst p ^ (p - 1)) *
                dyadicStrongMuckenhouptConst 𝒟 p w ^ (1 / (2 * (p - 1)))) *
              ∫⁻ x, ψ x ^ p ∂μw) * S_c ^ (p - 1) := by
        ring
      rw [hrearr] at hSc_pow
      exact (ENNReal.mul_le_mul_iff_left
        (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hSc0) hSc_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp1.le hSc_ne_top)).mp hSc_pow
  calc ENNReal.ofReal t ^ p * μw (rectShadow ℰ)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
          (ENNReal.ofReal t ^ p * μw (rectShadow 𝒢)) := by
        calc ENNReal.ofReal t ^ p * μw (rectShadow ℰ)
          _ ≤ ENNReal.ofReal t ^ p *
                (ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
                  μw (rectShadow 𝒢)) :=
              mul_le_mul_right hsel _
          _ = ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
                (ENNReal.ofReal t ^ p * μw (rectShadow 𝒢)) := by ring
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
          (dyadicStrongMuckenhouptConst 𝒟 p w * S_c) :=
        mul_le_mul_right h𝒢_bound _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 + 2 * p)) * dyadicStrongMuckenhouptConst 𝒟 p w *
          (dyadicStrongMuckenhouptConst 𝒟 p w *
            (ENNReal.ofReal (dualSparseChainConst p ^ (p - 1)) *
              dyadicStrongMuckenhouptConst 𝒟 p w ^ (1 / (2 * (p - 1))) *
              ∫⁻ x, ψ x ^ p ∂μw)) :=
        mul_le_mul_right (mul_le_mul_right hSc_bound _) _
    _ = ENNReal.ofReal (weakDyadicTwoDimConst p) *
          dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
          ∫⁻ x, ψ x ^ p ∂μw := by
        rw [weakDyadicTwoDimConst_def,
          ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _),
          show (2 : ℝ) + 1 / (2 * (p - 1)) = 1 + 1 + 1 / (2 * (p - 1)) by ring,
          ENNReal.rpow_add _ _ hAw_pos.ne' hw.2.2.ne,
          ENNReal.rpow_add _ _ hAw_pos.ne' hw.2.2.ne,
          ENNReal.rpow_one]
        ring

end ConverseHolderAndShadow

/-! ### 4. Two-Dimensional Dyadic Strong Maximal Weak-Type `(p, p)` Theorem -/

section WeakDyadicTwoDim

/-- **Two-dimensional dyadic strong maximal weak-type `(p, p)` inequality (`<` level set,
Theorem 2.6).** For `1 < p`, any product dyadic grid `𝒟` on
`Fin 2 → ℝ`, any `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, any `f : (Fin 2 → ℝ) → F`, and any
`t > 0`,
`ENNReal.ofReal t ^ p * (volume.withDensity w) {x | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 f x} ≤
ENNReal.ofReal (weakDyadicTwoDimConst p) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w)`. -/
theorem rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le {𝒟 : Fin 2 → DyadicGrid}
    {p : ℝ} (hp : 1 < p) {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [ENorm F] (f : (Fin 2 → ℝ) → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w) {x | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 f x} ≤
      ENNReal.ofReal (weakDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  let 𝒮 : Set (Set (Fin 2 → ℝ)) :=
    {R | IsDyadicRect 𝒟 R ∧ ENNReal.ofReal t < ⨍⁻ y in R, ‖f y‖ₑ ∂volume}
  have hlevel_eq :
      {x : Fin 2 → ℝ | ENNReal.ofReal t < dyadicStrongMaximal 𝒟 f x} = ⋃ R ∈ 𝒮, R := by
    ext x
    simp only [𝒮, mem_ofPred_eq, lt_dyadicStrongMaximal_iff, mem_iUnion, exists_prop]
    exact ⟨fun ⟨R, hR, hxR, hgt⟩ ↦ ⟨R, ⟨hR, hgt⟩, hxR⟩,
      fun ⟨R, ⟨hR, hgt⟩, hxR⟩ ↦ ⟨R, hR, hxR, hgt⟩⟩
  rw [hlevel_eq]
  rcases 𝒮.eq_empty_or_nonempty with h𝒮_empty | h𝒮_ne
  · simp [h𝒮_empty]
  · have h𝒮_count : 𝒮.Countable :=
      (countable_setOf_isDyadicRect 𝒟).mono fun _ h ↦ h.1
    have : Countable 𝒮 := h𝒮_count.to_subtype
    have : Nonempty 𝒮 := h𝒮_ne.to_subtype
    obtain ⟨g, hg⟩ := exists_surjective_nat 𝒮
    classical
    let ℰ : ℕ → Finset (Set (Fin 2 → ℝ)) := fun n ↦
      (Finset.range (n + 1)).image fun i ↦ (g i).1
    have hℰ_mem : ∀ n : ℕ, ∀ R ∈ ℰ n, R ∈ 𝒮 := by
      intro n R hR
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hR
      exact (g i).2
    have hℰ_mono : Monotone ℰ := fun _ _ hnm ↦
      Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hnm 1))
    have hsh_mono : Monotone (fun n ↦ rectShadow (ℰ n)) := fun _ _ hnm ↦
      rectShadow_mono (hℰ_mono hnm)
    have hunion_eq : (⋃ R ∈ 𝒮, R) = ⋃ n : ℕ, rectShadow (ℰ n) := by
      ext x
      simp only [mem_iUnion, exists_prop, mem_rectShadow_iff]
      constructor
      · rintro ⟨R, hR, hxR⟩
        obtain ⟨i, hi⟩ := hg ⟨R, hR⟩
        refine ⟨i, (g i).1, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_self i)),
          ?_⟩
        rwa [hi]
      · rintro ⟨n, R, hR, hxR⟩
        exact ⟨R, hℰ_mem n R hR, hxR⟩
    rw [hunion_eq, hsh_mono.measure_iUnion, ENNReal.mul_iSup]
    refine iSup_le fun n ↦ ?_
    exact rpow_mul_withDensity_rectShadow_le hp hw f ht (ℰ n)
      (fun R hR ↦ (hℰ_mem n R hR).1) (fun R hR ↦ (hℰ_mem n R hR).2)

/-- **Two-dimensional dyadic strong maximal weak-type `(p, p)` inequality (`≤` level set,
Theorem 2.6).** -/
theorem rpow_mul_withDensity_le_dyadicStrongMaximal_two_le {𝒟 : Fin 2 → DyadicGrid}
    {p : ℝ} (hp : 1 < p) {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [ENorm F] (f : (Fin 2 → ℝ) → F) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ p *
        (volume.withDensity w) {x | ENNReal.ofReal t ≤ dyadicStrongMaximal 𝒟 f x} ≤
      ENNReal.ofReal (weakDyadicTwoDimConst p) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂(volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let ν : Measure (Fin 2 → ℝ) := volume.withDensity w
  set RHS : ℝ≥0∞ :=
    ENNReal.ofReal (weakDyadicTwoDimConst p) *
      dyadicStrongMuckenhouptConst 𝒟 p w ^ (2 + 1 / (2 * (p - 1))) *
      ∫⁻ x, ‖f x‖ₑ ^ p ∂ν
  rcases eq_or_ne RHS ∞ with htop | hfin
  · rw [htop]
    exact le_top
  let s : ℕ → ℝ := fun n ↦ t * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by
    dsimp [s]
    positivity
  have hs_lt : ∀ n : ℕ, s n < t := fun n ↦ by
    dsimp [s]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hs_mono : Monotone s := fun n m hnm ↦ by
    dsimp [s]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
    nlinarith
  have hs_tendsto : Tendsto s atTop (𝓝 t) := by
    have h1 : Tendsto (fun n : ℕ ↦ t * (1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (t * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero, mul_one] at h1
    refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
    dsimp [s, Function.comp_def]
    push_cast
    field_simp [show (n : ℝ) + 2 ≠ 0 by positivity]
    ring
  let E : ℕ → Set (Fin 2 → ℝ) := fun n ↦ {x | ENNReal.ofReal (s n) < dyadicStrongMaximal 𝒟 f x}
  have hE_anti : Antitone E := fun _ _ hnm _ hx ↦
    (ENNReal.ofReal_le_ofReal (hs_mono hnm)).trans_lt hx
  have hE_inter : {x | ENNReal.ofReal t ≤ dyadicStrongMaximal 𝒟 f x} = ⋂ n : ℕ, E n := by
    ext x
    simp only [E, mem_ofPred_eq, mem_iInter]
    refine ⟨fun hx n ↦ ((ENNReal.ofReal_lt_ofReal_iff ht).mpr (hs_lt n)).trans_le hx, fun hall ↦ ?_⟩
    exact le_of_tendsto_of_tendsto' ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto)
      tendsto_const_nhds fun n ↦ (hall n).le
  have hE0_fin : ν (E 0) ≠ ∞ := fun hinf ↦ hfin <| top_le_iff.mp <|
    (ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (hs_pos 0))
      ENNReal.ofReal_ne_top).ne') ▸ hinf ▸
      rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le hp hw f (hs_pos 0)
  rw [hE_inter]
  exact le_of_tendsto (ENNReal.Tendsto.mul ((ENNReal.continuous_rpow_const.tendsto _).comp
      ((ENNReal.continuous_ofReal.tendsto t).comp hs_tendsto))
      (.inr (ne_top_of_le_ne_top hE0_fin (measure_mono (iInter_subset E 0))))
      (tendsto_measure_iInter_atTop (fun n ↦ nullMeasurableSet_lt aemeasurable_const
        (measurable_dyadicStrongMaximal 𝒟 f).aemeasurable) hE_anti ⟨0, hE0_fin⟩)
      (.inr (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)))
    (Eventually.of_forall fun n ↦
      rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le hp hw f (hs_pos n))

/-- **Theorem 2.6: two-dimensional dyadic strong maximal
`L^p(w) → L^{p, ∞}(w)` quasinorm bound.** For `1 < p`, any product dyadic grid `𝒟` on
`Fin 2 → ℝ`, any `w ∈ IsDyadicStrongMuckenhouptWeight 𝒟 p`, and any `f : (Fin 2 → ℝ) → F`,
`eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ∞ (volume.withDensity w) ≤
ENNReal.ofReal (weakDyadicTwoDimConst p ^ (1 / p)) *
dyadicStrongMuckenhouptConst 𝒟 p w ^ ((1 / p) * (2 + 1 / (2 * (p - 1)))) *
eLpNorm f (ENNReal.ofReal p) (volume.withDensity w)`. -/
theorem eLorentzNorm_dyadicStrongMaximal_two_le {𝒟 : Fin 2 → DyadicGrid}
    {p : ℝ} (hp : 1 < p) {w : (Fin 2 → ℝ) → ℝ≥0∞}
    (hw : IsDyadicStrongMuckenhouptWeight 𝒟 p w)
    {F : Type*} [TopologicalSpace F] [ContinuousENorm F] (f : (Fin 2 → ℝ) → F) :
    eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ∞ (volume.withDensity w) ≤
      ENNReal.ofReal (weakDyadicTwoDimConst p ^ (1 / p)) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ ((1 / p) * (2 + 1 / (2 * (p - 1)))) *
        eLpNorm f (ENNReal.ofReal p) (volume.withDensity w) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hAw_ge1 : 1 ≤ dyadicStrongMuckenhouptConst 𝒟 p w :=
    one_le_dyadicStrongMuckenhouptConst hp hw.1 hw.2.1
  have hAw_pos : 0 < dyadicStrongMuckenhouptConst 𝒟 p w := zero_lt_one.trans_le hAw_ge1
  let ν : Measure (Fin 2 → ℝ) := volume.withDensity w
  by_cases hf : AEStronglyMeasurable f ν
  · rw [eLorentzNorm_top_right_eq_iSup_meas_lt (dyadicStrongMaximal 𝒟 f) hp_ne0 hp_top ν,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_top hf,
      ENNReal.toReal_ofReal hp_pos.le]
    refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hpinv : ((ENNReal.ofReal p)⁻¹).toReal = 1 / p := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp_pos.le, one_div]
    rw [hpinv]
    simp only [eNorm_eq_self]
    have hweak := rpow_mul_withDensity_lt_dyadicStrongMaximal_two_le hp hw f ht
    have hpow := ENNReal.rpow_le_rpow hweak (by positivity : 0 ≤ 1 / p)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_pos (weakDyadicTwoDimConst_pos hp),
      ← ENNReal.rpow_mul, mul_comm (2 + 1 / (2 * (p - 1))) (1 / p)] at hpow
    exact hpow
  · change eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal p) ∞ ν ≤
      ENNReal.ofReal (weakDyadicTwoDimConst p ^ (1 / p)) *
        dyadicStrongMuckenhouptConst 𝒟 p w ^ ((1 / p) * (2 + 1 / (2 * (p - 1)))) *
        eLpNorm f (ENNReal.ofReal p) ν
    have hCpos :
        (0 : ℝ≥0∞) <
          ENNReal.ofReal (weakDyadicTwoDimConst p ^ (1 / p)) *
            dyadicStrongMuckenhouptConst 𝒟 p w ^ ((1 / p) * (2 + 1 / (2 * (p - 1)))) :=
      ENNReal.mul_pos
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (weakDyadicTwoDimConst_pos hp) _)).ne'
        (ENNReal.rpow_pos hAw_pos hw.2.2.ne).ne'
    rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top hCpos.ne']
    exact le_top

end WeakDyadicTwoDim

/-! ### 5. Concrete Two-Dimensional Benchmark -/

section Benchmarks

/-- **Concrete two-dimensional benchmark for Theorem 2.6.** For
the standard product dyadic grid `𝒟`, exponent `p = 2`, unit weight `w ≡ 1`, and the unit-square
indicator `f = 1_{[0, 1) × [0, 1)}`, `0 < weakDyadicTwoDimConst 2`,
`IsDyadicStrongMuckenhouptWeight 𝒟 2 w`, `eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1`,
and `eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal 2) ∞ (volume.withDensity w) ≤
ENNReal.ofReal (weakDyadicTwoDimConst 2 ^ (1 / (2 : ℝ)))`. -/
theorem dyadicStrongMaximal_two_unitBox_benchmark :
    let 𝒟 : Fin 2 → DyadicGrid := fun _ ↦ DyadicGrid.standard
    let w : (Fin 2 → ℝ) → ℝ≥0∞ := fun _ ↦ 1
    let U : Set (Fin 2 → ℝ) := Set.univ.pi ![Ico (0 : ℝ) 1, Ico (0 : ℝ) 1]
    let f : (Fin 2 → ℝ) → ℝ := U.indicator 1
    0 < weakDyadicTwoDimConst 2 ∧
      IsDyadicStrongMuckenhouptWeight 𝒟 2 w ∧
      eLpNorm f (ENNReal.ofReal 2) (volume.withDensity w) = 1 ∧
      eLorentzNorm (dyadicStrongMaximal 𝒟 f) (ENNReal.ofReal 2) ∞ (volume.withDensity w) ≤
        ENNReal.ofReal (weakDyadicTwoDimConst 2 ^ (1 / (2 : ℝ))) := by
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
  refine ⟨weakDyadicTwoDimConst_pos hp, hw, hLp, ?_⟩
  have hbound := eLorentzNorm_dyadicStrongMaximal_two_le (𝒟 := 𝒟) hp hw f
  rw [dyadicStrongMuckenhouptConst_const_one 𝒟 hp, ENNReal.one_rpow, mul_one, hLp, mul_one]
    at hbound
  exact hbound

end Benchmarks

end Papers.arxiv_2609_17246
