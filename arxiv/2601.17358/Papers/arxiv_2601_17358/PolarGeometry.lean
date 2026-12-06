module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Fiedorowicz, Muthu Veerappan
   Ramalingam, "Generalizations of the Squircle-Lemniscate Relation and Keplerian Dynamics",
   arXiv:2601.17358 (v5), https://arxiv.org/abs/2601.17358. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_17358.Curves
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Polar Sector Areas and Derivative-Form Arc Lengths

Geometric justification of the polar area formula (eq. (8)) via 2D Lebesgue
measure in polar coordinates and literal `deriv`-form sinusoidal spiral arc lengths
(eqs. (4)–(7)) for `arXiv:2601.17358v5`.

## Main declarations

- `Papers.arxiv_2601_17358.polarSectorSet`: geometric polar sector
  `{polarPoint ρ θ | θ ∈ [θ₁, θ₂], 0 ≤ ρ ≤ r θ}` in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2601_17358.volume_polarSectorSet_eq`,
  `Papers.arxiv_2601_17358.volume_polarSectorSet_eq_of_sub_le_two_pi`: equality between the 2D
  Lebesgue measure of `polarSectorSet r θ₁ θ₂` and `ENNReal.ofReal (polarSectorArea r θ₁ θ₂)`.
- `Papers.arxiv_2601_17358.lame_polarSectorSet_volume_eq`: instantiation to radial sectors of
  the Lamé curve `|x|^(2n) + |y|^(2n) = 1`.
- `Papers.arxiv_2601_17358.hasDerivAt_polarPoint_curve`,
  `Papers.arxiv_2601_17358.norm_deriv_polarPoint_curve`: derivative and Euclidean velocity norm
  `√(r(θ)^2 + r'(θ)^2)` of a polar curve `t ↦ polarPoint (r t) t` in `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2601_17358.sinusoidalSpiral_deriv_of_pos`,
  `Papers.arxiv_2601_17358.sinusoidalSpiral_deriv_of_neg`: pointwise `deriv` formulas on
  `(0, π / (2n))` and `(-π / (2n), 0)`.
- `Papers.arxiv_2601_17358.sinusoidalSpiral_angular_arcLength_deriv_eq`: literal `deriv`
  version of the angular arc-length integral on `[Θ₂, Θ₁]`.
- `Papers.arxiv_2601_17358.sinusoidalSpiralPoint_arcLength_eq`: Euclidean arc-length integral
  `∫ θ in Θ₂..Θ₁, ‖deriv (sinusoidalSpiralPoint n) θ‖ = sinusoidalArcLength n R₁ R₂`.

## Source correspondence

- Section 2 (eqs. (4)–(8)):
  `polarSectorSet`, `volume_polarSectorSet_eq`, `volume_polarSectorSet_eq_of_sub_le_two_pi`,
  `hasDerivAt_polarPoint_curve`, `norm_deriv_polarPoint_curve`,
  `sinusoidalSpiral_angular_arcLength_deriv_eq`, `sinusoidalSpiralPoint_arcLength_eq`.
- Section 4, Corollary 6: `lame_polarSectorSet_volume_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_17358

open Real Set MeasureTheory

/-- Geometric polar sector `{p | ∃ θ ∈ [θ₁, θ₂], ∃ ρ ∈ [0, r θ], p = polarPoint ρ θ}` in
`EuclideanSpace ℝ (Fin 2)`. -/
def polarSectorSet (r : ℝ → ℝ) (θ₁ θ₂ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ θ ∈ Icc θ₁ θ₂, ∃ ρ ∈ Icc 0 (r θ), p = polarPoint ρ θ}

@[simp]
theorem mem_polarSectorSet_iff {r : ℝ → ℝ} {θ₁ θ₂ : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ polarSectorSet r θ₁ θ₂ ↔ ∃ θ ∈ Icc θ₁ θ₂, ∃ ρ ∈ Icc 0 (r θ), p = polarPoint ρ θ := by
  unfold polarSectorSet; rfl

private lemma measurableSet_polarCoord_symm_image {K : Set (ℝ × ℝ)} (hK : MeasurableSet K)
    (hsub : K ⊆ polarCoord.target) : MeasurableSet (polarCoord.symm '' K) := by
  have himg : polarCoord.symm '' K =
      Subtype.val '' ((polarCoord.source.domRestrict polarCoord) ⁻¹' K) := by
    ext q
    simp only [mem_image, Subtype.exists, mem_preimage, Set.domRestrict_apply, exists_and_right,
      exists_eq_right]
    constructor
    · rintro ⟨p, hpK, rfl⟩
      have hsrc : polarCoord.symm p ∈ polarCoord.source := polarCoord.map_target (hsub hpK)
      refine ⟨hsrc, ?_⟩
      rwa [polarCoord.right_inv (hsub hpK)]
    · rintro ⟨hq, hmem⟩
      refine ⟨polarCoord q, hmem, ?_⟩
      exact polarCoord.left_inv hq
  rw [himg]
  have hmeas_res : Measurable (polarCoord.source.domRestrict polarCoord) :=
    (continuousOn_iff_continuous_domRestrict.mp polarCoord.continuousOn_toFun).measurable
  exact (MeasurableEmbedding.subtype_coe
    polarCoord.open_source.measurableSet).measurableSet_image.mpr (hmeas_res hK)

private lemma volume_polarCoord_symm_image {K : Set (ℝ × ℝ)} (hK : MeasurableSet K)
    (hsub : K ⊆ polarCoord.target) :
    volume (polarCoord.symm '' K) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * K.indicator (fun _ ↦ 1) p := by
  have himg_meas : MeasurableSet (polarCoord.symm '' K) :=
    measurableSet_polarCoord_symm_image hK hsub
  rw [← lintegral_indicator_one himg_meas, ← lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
  rw [smul_eq_mul]
  by_cases hpK : p ∈ K
  · have h1 : (polarCoord.symm '' K).indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal))
        (polarCoord.symm p) = 1 :=
      Set.indicator_of_mem (mem_image_of_mem _ hpK) _
    have h2 : K.indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) p = 1 :=
      Set.indicator_of_mem hpK _
    change ENNReal.ofReal p.1 *
        (polarCoord.symm '' K).indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) (polarCoord.symm p) =
      ENNReal.ofReal p.1 * K.indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) p
    rw [h1, h2]
  · have hnot : polarCoord.symm p ∉ polarCoord.symm '' K := by
      rintro ⟨p', hp'K, heq⟩
      have heq' : p' = p := polarCoord.symm.injOn (hsub hp'K) hp heq
      exact hpK (heq' ▸ hp'K)
    have h1 : (polarCoord.symm '' K).indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal))
        (polarCoord.symm p) = 0 :=
      Set.indicator_of_notMem hnot _
    have h2 : K.indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) p = 0 :=
      Set.indicator_of_notMem hpK _
    change ENNReal.ofReal p.1 *
        (polarCoord.symm '' K).indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) (polarCoord.symm p) =
      ENNReal.ofReal p.1 * K.indicator (fun _ : ℝ × ℝ ↦ (1 : ENNReal)) p
    rw [h1, h2]

private lemma volume_polarCoord_symm_ray_zero {θ₀ R : ℝ} (hθ : θ₀ ∈ Ioo (-Real.pi) Real.pi) :
    volume (polarCoord.symm '' (Ioc (0 : ℝ) R ×ˢ {θ₀})) = 0 := by
  have hK : MeasurableSet (Ioc (0 : ℝ) R ×ˢ ({θ₀} : Set ℝ)) :=
    measurableSet_Ioc.prod (measurableSet_singleton θ₀)
  have hsub : Ioc (0 : ℝ) R ×ˢ ({θ₀} : Set ℝ) ⊆ polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθmem⟩
    dsimp only [mem_singleton_iff] at hθmem
    rw [hθmem]
    exact ⟨hρ.1, hθ⟩
  rw [volume_polarCoord_symm_image hK hsub]
  have hne : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p.2 ≠ θ₀ := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    have hs : (volume : Measure ℝ) ({θ₀} : Set ℝ) = 0 := measure_singleton θ₀
    have hnull : ((volume : Measure ℝ).prod (volume : Measure ℝ))
        (Set.univ ×ˢ ({θ₀} : Set ℝ)) = 0 := by
      rw [Measure.prod_prod, hs, mul_zero]
    rw [ae_iff]
    refine measure_mono_null (fun p hp ↦ ?_) hnull
    simp only [Set.mem_ofPred_eq, Classical.not_not] at hp
    exact ⟨mem_univ _, hp⟩
  have hae0 : ∀ᵐ p ∂(volume.restrict polarCoord.target),
      ENNReal.ofReal p.1 * (Ioc (0 : ℝ) R ×ˢ ({θ₀} : Set ℝ)).indicator (fun _ ↦ 1) p = 0 := by
    rw [ae_restrict_iff' polarCoord.open_target.measurableSet]
    filter_upwards [hne] with p hp _
    have hnot : p ∉ Ioc (0 : ℝ) R ×ˢ ({θ₀} : Set ℝ) := fun hmem ↦ hp hmem.2
    rw [Set.indicator_of_notMem hnot, mul_zero]
  rw [MeasureTheory.lintegral_congr_ae hae0, lintegral_zero]

/-- Polar area theorem (eq. (8)): for `-π < θ₁ ≤ θ₂ < π`, if `r` is
continuous on `(θ₁, θ₂)`, nonnegative on `[θ₁, θ₂]`, and `r^2 / 2` is interval integrable on
`θ₁..θ₂`, then the 2D Lebesgue measure of `polarSectorSet r θ₁ θ₂` equals
`ENNReal.ofReal (polarSectorArea r θ₁ θ₂)`. -/
theorem volume_polarSectorSet_eq {r : ℝ → ℝ} {θ₁ θ₂ : ℝ} (hθ₁ : -Real.pi < θ₁)
    (hθ₁₂ : θ₁ ≤ θ₂) (hθ₂ : θ₂ < Real.pi) (hr_cont : ContinuousOn r (Ioo θ₁ θ₂))
    (hr_nonneg : ∀ θ ∈ Icc θ₁ θ₂, 0 ≤ r θ)
    (hr_int : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2) * r θ ^ 2) volume θ₁ θ₂) :
    volume (polarSectorSet r θ₁ θ₂) = ENNReal.ofReal (polarSectorArea r θ₁ θ₂) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he_polar : ∀ ρ θ : ℝ, e (polarPoint ρ θ) = polarCoord.symm (ρ, θ) := fun ρ θ ↦ by
    ext <;> simp [e, polarPoint_apply_zero, polarPoint_apply_one]
  let S : Set (ℝ × ℝ) :=
    {q | ∃ θ ∈ Icc θ₁ θ₂, ∃ ρ ∈ Icc 0 (r θ), q = polarCoord.symm (ρ, θ)}
  have hpre : e ⁻¹' S = polarSectorSet r θ₁ θ₂ := by
    ext p
    rw [mem_preimage, mem_polarSectorSet_iff]
    constructor
    · rintro ⟨θ, hθ, ρ, hρ, hq⟩
      refine ⟨θ, hθ, ρ, hρ, ?_⟩
      apply e.injective
      rw [hq, he_polar]
    · rintro ⟨θ, hθ, ρ, hρ, rfl⟩
      exact ⟨θ, hθ, ρ, hρ, he_polar ρ θ⟩
  rw [← hpre, he.measure_preimage_equiv]
  let rCut : ℝ → ℝ := (Ioo θ₁ θ₂).piecewise r (fun _ ↦ 0)
  have hrCut_meas : Measurable rCut :=
    ContinuousOn.measurable_piecewise hr_cont continuousOn_const measurableSet_Ioo
  let Kopen : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo θ₁ θ₂ ∧ 0 < p.1 ∧ p.1 ≤ rCut p.2}
  have hKopen_meas : MeasurableSet Kopen := by
    have h1 : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo θ₁ θ₂} :=
      measurableSet_Ioo.preimage measurable_snd
    have h2 : MeasurableSet {p : ℝ × ℝ | (0 : ℝ) < p.1} :=
      measurableSet_Ioi.preimage measurable_fst
    have h3 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ rCut p.2} :=
      measurableSet_le measurable_fst (hrCut_meas.comp measurable_snd)
    exact h1.inter (h2.inter h3)
  have hKopen_sub : Kopen ⊆ polarCoord.target := by
    rintro ⟨ρ, θ⟩ ⟨hθ, hρ, _⟩
    exact ⟨hρ, hθ₁.trans hθ.1, hθ.2.trans hθ₂⟩
  let Sopen : Set (ℝ × ℝ) := polarCoord.symm '' Kopen
  let R₁ : Set (ℝ × ℝ) := polarCoord.symm '' (Ioc (0 : ℝ) (r θ₁) ×ˢ {θ₁})
  let R₂ : Set (ℝ × ℝ) := polarCoord.symm '' (Ioc (0 : ℝ) (r θ₂) ×ˢ {θ₂})
  have hR₁_zero : volume R₁ = 0 :=
    volume_polarCoord_symm_ray_zero ⟨hθ₁, hθ₁₂.trans_lt hθ₂⟩
  have hR₂_zero : volume R₂ = 0 :=
    volume_polarCoord_symm_ray_zero ⟨hθ₁.trans_le hθ₁₂, hθ₂⟩
  have hSopen_sub : Sopen ⊆ S := by
    rintro q ⟨⟨ρ, θ⟩, ⟨hθ, hρ0, hρr⟩, rfl⟩
    have hrCut_eq : rCut θ = r θ := Set.piecewise_eq_of_mem _ _ _ hθ
    rw [hrCut_eq] at hρr
    exact ⟨θ, ⟨hθ.1.le, hθ.2.le⟩, ρ, ⟨hρ0.le, hρr⟩, rfl⟩
  have hS_sub : S ⊆ Sopen ∪ ({(0, 0)} ∪ R₁ ∪ R₂) := by
    rintro _ ⟨θ, hθ, ρ, hρ, rfl⟩
    rcases eq_or_lt_of_le hρ.1 with hρ0_eq | hρ0
    · right
      left
      left
      simp [polarCoord, ← hρ0_eq]
    · rcases eq_or_lt_of_le hθ.1 with hθ1_eq | hθ1_lt
      · right
        left
        right
        refine ⟨(ρ, θ₁), ⟨⟨hρ0, hθ1_eq ▸ hρ.2⟩, mem_singleton _⟩, ?_⟩
        rw [hθ1_eq]
      · rcases eq_or_lt_of_le hθ.2 with hθ2_eq | hθ2_lt
        · right
          right
          refine ⟨(ρ, θ₂), ⟨⟨hρ0, hθ2_eq ▸ hρ.2⟩, mem_singleton _⟩, ?_⟩
          rw [hθ2_eq]
        · left
          refine ⟨(ρ, θ), ?_, rfl⟩
          dsimp only [Kopen, rCut]
          have hmem : θ ∈ Ioo θ₁ θ₂ := ⟨hθ1_lt, hθ2_lt⟩
          refine ⟨hmem, hρ0, ?_⟩
          rw [Set.piecewise_eq_of_mem _ _ _ hmem]
          exact hρ.2
  have hnull_bd : volume ({(0, 0)} ∪ R₁ ∪ R₂ : Set (ℝ × ℝ)) = 0 := by
    have h0 : volume ({(0, 0)} : Set (ℝ × ℝ)) = 0 := measure_singleton (0, 0)
    refine le_antisymm ?_ bot_le
    calc volume ({(0, 0)} ∪ R₁ ∪ R₂ : Set (ℝ × ℝ))
        ≤ volume ({(0, 0)} ∪ R₁ : Set (ℝ × ℝ)) + volume R₂ := measure_union_le _ _
      _ ≤ (volume ({(0, 0)} : Set (ℝ × ℝ)) + volume R₁) + volume R₂ :=
          add_le_add_left (measure_union_le _ _) _
      _ = 0 := by rw [h0, hR₁_zero, hR₂_zero, zero_add, zero_add]
  have hvol_eq : volume S = volume Sopen := by
    refine le_antisymm ?_ (measure_mono hSopen_sub)
    calc volume S ≤ volume (Sopen ∪ ({(0, 0)} ∪ R₁ ∪ R₂)) := measure_mono hS_sub
      _ ≤ volume Sopen + volume ({(0, 0)} ∪ R₁ ∪ R₂ : Set (ℝ × ℝ)) := measure_union_le _ _
      _ = volume Sopen := by rw [hnull_bd, add_zero]
  rw [hvol_eq, volume_polarCoord_symm_image hKopen_meas hKopen_sub]
  have hfull :
      (∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 * Kopen.indicator (fun _ ↦ 1) p) =
      ∫⁻ p : ℝ × ℝ, Kopen.indicator (fun q ↦ ENNReal.ofReal q.1) p := by
    rw [← lintegral_indicator polarCoord.open_target.measurableSet]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ polarCoord.target
    · rw [Set.indicator_of_mem hp]
      by_cases hpK : p ∈ Kopen
      · rw [Set.indicator_of_mem hpK, Set.indicator_of_mem hpK, mul_one]
      · rw [Set.indicator_of_notMem hpK, Set.indicator_of_notMem hpK, mul_zero]
    · rw [Set.indicator_of_notMem hp]
      have hpK : p ∉ Kopen := fun hmem ↦ hp (hKopen_sub hmem)
      rw [Set.indicator_of_notMem hpK]
  rw [hfull, Measure.volume_eq_prod]
  have hint_meas : Measurable (Kopen.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).indicator hKopen_meas
  rw [lintegral_prod_symm' _ hint_meas]
  have houter :
      (∫⁻ θ : ℝ, ∫⁻ ρ : ℝ, Kopen.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) (ρ, θ)) =
      ∫⁻ θ in Ioo θ₁ θ₂, ENNReal.ofReal ((1 / 2) * r θ ^ 2) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hθ : θ ∈ Ioo θ₁ θ₂
    · rw [Set.indicator_of_mem hθ]
      have hr0 : 0 ≤ r θ := hr_nonneg θ ⟨hθ.1.le, hθ.2.le⟩
      have hind_eq : (fun ρ : ℝ ↦ Kopen.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) (ρ, θ)) =
          (Ioc (0 : ℝ) (r θ)).indicator ENNReal.ofReal := by
        ext ρ
        by_cases hρ : ρ ∈ Ioc (0 : ℝ) (r θ)
        · have hmem : (ρ, θ) ∈ Kopen := by
            refine ⟨hθ, hρ.1, ?_⟩
            dsimp only [rCut]
            rw [Set.piecewise_eq_of_mem _ _ _ hθ]
            exact hρ.2
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hρ]
        · have hnot : (ρ, θ) ∉ Kopen := by
            rintro ⟨_, hρ0, hρr⟩
            dsimp only [rCut] at hρr
            rw [Set.piecewise_eq_of_mem _ _ _ hθ] at hρr
            exact hρ ⟨hρ0, hρr⟩
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hρ]
      rw [hind_eq, lintegral_indicator measurableSet_Ioc]
      have hid_int : IntegrableOn (fun ρ : ℝ ↦ ρ) (Ioc (0 : ℝ) (r θ)) volume :=
        continuous_id.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hid_nonneg : ∀ᵐ ρ ∂volume.restrict (Ioc (0 : ℝ) (r θ)), (0 : ℝ) ≤ ρ :=
        ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ ↦ hρ.1.le
      rw [← ofReal_integral_eq_lintegral_ofReal hid_int hid_nonneg,
        ← intervalIntegral.integral_of_le hr0, integral_id]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hθ]
      have hzero :
          (fun ρ : ℝ ↦ Kopen.indicator (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1) (ρ, θ)) =
          fun _ ↦ 0 := by
        ext ρ
        have hnot : (ρ, θ) ∉ Kopen := fun hmem ↦ hθ hmem.1
        rw [Set.indicator_of_notMem hnot]
      rw [hzero, lintegral_zero]
  rw [houter, setLIntegral_congr Ioo_ae_eq_Ioc]
  have hf_nonneg : ∀ᵐ θ ∂volume.restrict (Ioc θ₁ θ₂), (0 : ℝ) ≤ (1 / 2) * r θ ^ 2 :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hr_int.1 hf_nonneg,
    ← intervalIntegral.integral_of_le hθ₁₂, polarSectorArea_def]

private noncomputable def polarRotationFun (φ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0 * Real.cos φ - p 1 * Real.sin φ, p 0 * Real.sin φ + p 1 * Real.cos φ]

private noncomputable def polarRotation (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := polarRotationFun φ
  invFun := polarRotationFun (-φ)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [polarRotationFun] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [polarRotationFun] <;> ring
  left_inv x := by
    have hpy : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    ext i
    fin_cases i <;> simp [polarRotationFun, Real.cos_neg, Real.sin_neg]
    · linear_combination x 0 * hpy
    · linear_combination x 1 * hpy
  right_inv x := by
    have hpy : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    ext i
    fin_cases i <;> simp [polarRotationFun, Real.cos_neg, Real.sin_neg]
    · linear_combination x 0 * hpy
    · linear_combination x 1 * hpy
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    dsimp [polarRotationFun]
    have hpy : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    calc (x 0 * Real.cos φ - x 1 * Real.sin φ) ^ 2 +
          (x 0 * Real.sin φ + x 1 * Real.cos φ) ^ 2
        = (x 0 ^ 2 + x 1 ^ 2) * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = x 0 ^ 2 + x 1 ^ 2 := by rw [hpy, mul_one]

private lemma polarRotation_polarPoint (φ ρ θ : ℝ) :
    polarRotation φ (polarPoint ρ θ) = polarPoint ρ (θ + φ) := by
  ext i
  fin_cases i <;>
    simp [polarRotation, polarRotationFun, polarPoint_apply_zero, polarPoint_apply_one,
      Real.cos_add, Real.sin_add] <;>
    ring

private lemma volume_polarSectorSet_shift (r : ℝ → ℝ) (φ θ₁ θ₂ : ℝ) :
    volume (polarSectorSet r θ₁ θ₂) =
      volume (polarSectorSet (fun t ↦ r (t + φ)) (θ₁ - φ) (θ₂ - φ)) := by
  have hmp : MeasurePreserving (polarRotation φ).toMeasurableEquiv.symm volume volume :=
    (polarRotation φ).symm.measurePreserving
  have hpre : (polarRotation φ).toMeasurableEquiv.symm ⁻¹'
      polarSectorSet (fun t ↦ r (t + φ)) (θ₁ - φ) (θ₂ - φ) = polarSectorSet r θ₁ θ₂ := by
    ext p
    rw [mem_preimage, LinearIsometryEquiv.coe_symm_toMeasurableEquiv,
      mem_polarSectorSet_iff, mem_polarSectorSet_iff]
    constructor
    · rintro ⟨t, ht, ρ, hρ, hp⟩
      refine ⟨t + φ, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ρ, hρ, ?_⟩
      have hp' := congrArg (polarRotation φ) hp
      rw [(polarRotation φ).apply_symm_apply, polarRotation_polarPoint] at hp'
      exact hp'
    · rintro ⟨θ, hθ, ρ, hρ, rfl⟩
      refine ⟨θ - φ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ρ, ?_, ?_⟩
      · simpa [sub_add_cancel] using hρ
      · rw [show (polarRotation φ).symm (polarPoint ρ θ) = polarRotation (-φ) (polarPoint ρ θ) by
          apply (polarRotation φ).injective
          rw [(polarRotation φ).apply_symm_apply, polarRotation_polarPoint,
          polarRotation_polarPoint]
          simp]
        rw [polarRotation_polarPoint, sub_eq_add_neg]
  rw [← hpre, hmp.measure_preimage_equiv]

private lemma volume_polarSectorSet_eq_of_sub_lt_two_pi {r : ℝ → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁₂ : θ₁ ≤ θ₂) (hlt : θ₂ - θ₁ < 2 * Real.pi) (hr_cont : ContinuousOn r (Ioo θ₁ θ₂))
    (hr_nonneg : ∀ θ ∈ Icc θ₁ θ₂, 0 ≤ r θ)
    (hr_int : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2) * r θ ^ 2) volume θ₁ θ₂) :
    volume (polarSectorSet r θ₁ θ₂) = ENNReal.ofReal (polarSectorArea r θ₁ θ₂) := by
  let φ : ℝ := (θ₁ + θ₂) / 2
  have h1 : -Real.pi < θ₁ - φ := by dsimp [φ]; linarith
  have h12 : θ₁ - φ ≤ θ₂ - φ := by linarith
  have h2 : θ₂ - φ < Real.pi := by dsimp [φ]; linarith
  have hcont_s : ContinuousOn (fun t ↦ r (t + φ)) (Ioo (θ₁ - φ) (θ₂ - φ)) := by
    refine hr_cont.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ ?_
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnonneg_s : ∀ t ∈ Icc (θ₁ - φ) (θ₂ - φ), 0 ≤ r (t + φ) := fun t ht ↦
    hr_nonneg (t + φ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_s :
      IntervalIntegrable (fun t : ℝ ↦ (1 / 2) * r (t + φ) ^ 2) volume (θ₁ - φ) (θ₂ - φ) := by
    have := hr_int.comp_add_right φ
    simpa [sub_add_cancel] using this
  have hvol := volume_polarSectorSet_eq h1 h12 h2 hcont_s hnonneg_s hint_s
  rw [← volume_polarSectorSet_shift r φ θ₁ θ₂] at hvol
  have harea : polarSectorArea (fun t ↦ r (t + φ)) (θ₁ - φ) (θ₂ - φ) = polarSectorArea r θ₁ θ₂ := by
    rw [polarSectorArea_def, polarSectorArea_def, intervalIntegral.integral_comp_add_right
      (fun t : ℝ ↦ (1 / 2) * r t ^ 2) φ]
    simp [sub_add_cancel]
  rwa [harea] at hvol

/-- Polar area theorem on any angular interval of length at most `2 π`: for `θ₁ ≤ θ₂` with
`θ₂ - θ₁ ≤ 2 π`, if `r` is continuous on `(θ₁, θ₂)`, nonnegative on `[θ₁, θ₂]`, and `r^2 / 2` is
interval integrable on `θ₁..θ₂`, then the 2D Lebesgue measure of `polarSectorSet r θ₁ θ₂` equals
`ENNReal.ofReal (polarSectorArea r θ₁ θ₂)`. -/
theorem volume_polarSectorSet_eq_of_sub_le_two_pi {r : ℝ → ℝ} {θ₁ θ₂ : ℝ}
    (hθ₁₂ : θ₁ ≤ θ₂) (hle : θ₂ - θ₁ ≤ 2 * Real.pi) (hr_cont : ContinuousOn r (Ioo θ₁ θ₂))
    (hr_nonneg : ∀ θ ∈ Icc θ₁ θ₂, 0 ≤ r θ)
    (hr_int : IntervalIntegrable (fun θ : ℝ ↦ (1 / 2) * r θ ^ 2) volume θ₁ θ₂) :
    volume (polarSectorSet r θ₁ θ₂) = ENNReal.ofReal (polarSectorArea r θ₁ θ₂) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact volume_polarSectorSet_eq_of_sub_lt_two_pi hθ₁₂ hlt hr_cont hr_nonneg hr_int
  · let mid : ℝ := (θ₁ + θ₂) / 2
    have hθ₁_mid : θ₁ ≤ mid := by dsimp [mid]; linarith
    have hmid_θ₂ : mid ≤ θ₂ := by dsimp [mid]; linarith
    have hlt1 : mid - θ₁ < 2 * Real.pi := by dsimp [mid]; linarith [Real.pi_pos]
    have hlt2 : θ₂ - mid < 2 * Real.pi := by dsimp [mid]; linarith [Real.pi_pos]
    have hvol1 : volume (polarSectorSet r θ₁ mid) = ENNReal.ofReal (polarSectorArea r θ₁ mid) :=
      volume_polarSectorSet_eq_of_sub_lt_two_pi hθ₁_mid hlt1
        (hr_cont.mono (Ioo_subset_Ioo le_rfl hmid_θ₂))
        (fun θ hθ ↦ hr_nonneg θ ⟨hθ.1, hθ.2.trans hmid_θ₂⟩)
        (hr_int.mono_set (by
          rw [uIcc_of_le hθ₁_mid, uIcc_of_le hθ₁₂]; exact Icc_subset_Icc_right hmid_θ₂))
    have hvol2 : volume (polarSectorSet r mid θ₂) = ENNReal.ofReal (polarSectorArea r mid θ₂) :=
      volume_polarSectorSet_eq_of_sub_lt_two_pi hmid_θ₂ hlt2
        (hr_cont.mono (Ioo_subset_Ioo hθ₁_mid le_rfl))
        (fun θ hθ ↦ hr_nonneg θ ⟨hθ₁_mid.trans hθ.1, hθ.2⟩)
        (hr_int.mono_set (by
          rw [uIcc_of_le hmid_θ₂, uIcc_of_le hθ₁₂]; exact Icc_subset_Icc_left hθ₁_mid))
    have harea1 : 0 ≤ polarSectorArea r θ₁ mid := by
      rw [polarSectorArea_def]
      exact intervalIntegral.integral_nonneg hθ₁_mid fun _ _ ↦ by positivity
    have harea2 : 0 ≤ polarSectorArea r mid θ₂ := by
      rw [polarSectorArea_def]
      exact intervalIntegral.integral_nonneg hmid_θ₂ fun _ _ ↦ by positivity
    have harea_add : polarSectorArea r θ₁ mid + polarSectorArea r mid θ₂ =
        polarSectorArea r θ₁ θ₂ := by
      rw [polarSectorArea_def, polarSectorArea_def, polarSectorArea_def]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hr_int.mono_set (by
          rw [uIcc_of_le hθ₁_mid, uIcc_of_le hθ₁₂]; exact Icc_subset_Icc_right hmid_θ₂))
        (hr_int.mono_set (by
          rw [uIcc_of_le hmid_θ₂, uIcc_of_le hθ₁₂]; exact Icc_subset_Icc_left hθ₁_mid))
    have h_ub : volume (polarSectorSet r θ₁ θ₂) ≤ ENNReal.ofReal (polarSectorArea r θ₁ θ₂) := by
      have hunion : polarSectorSet r θ₁ θ₂ =
          polarSectorSet r θ₁ mid ∪ polarSectorSet r mid θ₂ := by
        ext p
        simp only [mem_polarSectorSet_iff, mem_union]
        constructor
        · rintro ⟨θ, ⟨h1, h2⟩, ρ, hρ, rfl⟩
          rcases le_total θ mid with hm | hm
          · exact Or.inl ⟨θ, ⟨h1, hm⟩, ρ, hρ, rfl⟩
          · exact Or.inr ⟨θ, ⟨hm, h2⟩, ρ, hρ, rfl⟩
        · rintro (⟨θ, ⟨h1, h2⟩, ρ, hρ, rfl⟩ | ⟨θ, ⟨h1, h2⟩, ρ, hρ, rfl⟩)
          · exact ⟨θ, ⟨h1, h2.trans hmid_θ₂⟩, ρ, hρ, rfl⟩
          · exact ⟨θ, ⟨hθ₁_mid.trans h1, h2⟩, ρ, hρ, rfl⟩
      calc volume (polarSectorSet r θ₁ θ₂)
          ≤ volume (polarSectorSet r θ₁ mid) + volume (polarSectorSet r mid θ₂) := by
            rw [hunion]; exact measure_union_le _ _
        _ = ENNReal.ofReal (polarSectorArea r θ₁ mid) +
              ENNReal.ofReal (polarSectorArea r mid θ₂) := by rw [hvol1, hvol2]
        _ = ENNReal.ofReal (polarSectorArea r θ₁ θ₂) := by
            rw [← ENNReal.ofReal_add harea1 harea2, harea_add]
    have h_lb : ENNReal.ofReal (polarSectorArea r θ₁ θ₂) ≤ volume (polarSectorSet r θ₁ θ₂) := by
      let seq : ℕ → ℝ := fun k : ℕ ↦ θ₂ - 1 / ((k : ℝ) + 1)
      have hseq_tendsto : Filter.Tendsto seq Filter.atTop (nhds θ₂) := by
        have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq] using tendsto_const_nhds.sub h0
      have hcont_area : ContinuousOn (fun t : ℝ ↦ polarSectorArea r θ₁ t) (Icc θ₁ θ₂) := by
        have hint_icc :
            IntegrableOn (fun θ : ℝ ↦ (1 / 2) * r θ ^ 2) (uIcc θ₁ θ₂) volume := by
          rw [uIcc_of_le hθ₁₂]
          exact intervalIntegrable_iff_integrableOn_Icc_of_le hθ₁₂ |>.mp hr_int
        have hprim := intervalIntegral.continuousOn_primitive_interval (a := θ₁) (b := θ₂)
          hint_icc
        simpa only [uIcc_of_le hθ₁₂, polarSectorArea_def] using hprim
      have harea_tendsto :
          Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (polarSectorArea r θ₁ (seq k)))
            Filter.atTop (nhds (ENNReal.ofReal (polarSectorArea r θ₁ θ₂))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        have h_ev : ∀ᶠ k : ℕ in Filter.atTop, seq k ∈ Icc θ₁ θ₂ := by
          have h_lb_k : ∀ᶠ k : ℕ in Filter.atTop, θ₁ ≤ seq k := by
            have hlt_θ : θ₁ < θ₂ := by linarith [Real.pi_pos]
            exact (hseq_tendsto.eventually (Ioi_mem_nhds hlt_θ)).mono fun k hk ↦ hk.le
          refine h_lb_k.mono fun k hk ↦ ⟨hk, ?_⟩
          dsimp [seq]
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        exact (hcont_area.continuousWithinAt ⟨hθ₁₂, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto h_ev)
      refine le_of_tendsto harea_tendsto ?_
      have h_ge : ∃ N : ℕ, ∀ k ≥ N, θ₁ ≤ seq k := by
        have hlt_θ : θ₁ < θ₂ := by linarith [Real.pi_pos]
        exact Filter.eventually_atTop.mp (hseq_tendsto.eventually (Ioi_mem_nhds hlt_θ)) |>.imp
          fun N hN k hk ↦ (hN k hk).le
      obtain ⟨N, hN⟩ := h_ge
      refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
      have hθ₁_seq : θ₁ ≤ seq k := hN k hk
      have hseq_lt : seq k < θ₂ := by
        dsimp [seq]
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hsub_lt : seq k - θ₁ < 2 * Real.pi := by linarith
      have hvol_k : volume (polarSectorSet r θ₁ (seq k)) =
          ENNReal.ofReal (polarSectorArea r θ₁ (seq k)) :=
        volume_polarSectorSet_eq_of_sub_lt_two_pi hθ₁_seq hsub_lt
          (hr_cont.mono (Ioo_subset_Ioo le_rfl hseq_lt.le))
          (fun θ hθ ↦ hr_nonneg θ ⟨hθ.1, hθ.2.trans hseq_lt.le⟩)
          (hr_int.mono_set (by
            rw [uIcc_of_le hθ₁_seq, uIcc_of_le hθ₁₂]; exact Icc_subset_Icc_right hseq_lt.le))
      rw [← hvol_k]
      refine measure_mono fun p hp ↦ ?_
      rcases hp with ⟨θ, ⟨h1, h2⟩, ρ, hρ, rfl⟩
      exact ⟨θ, ⟨h1, h2.trans hseq_lt.le⟩, ρ, hρ, rfl⟩
    exact le_antisymm h_ub h_lb

/-- For `n > 0` and `-π < α₁ ≤ α₂ < π`, the 2D Lebesgue measure of the Lamé curve radial
sector `polarSectorSet (lamePolarRadius n) α₁ α₂` equals
`ENNReal.ofReal (polarSectorArea (lamePolarRadius n) α₁ α₂)`. -/
theorem lame_polarSectorSet_volume_eq {n α₁ α₂ : ℝ} (hn : 0 < n) (hα₁ : -Real.pi < α₁)
    (hα₁₂ : α₁ ≤ α₂) (hα₂ : α₂ < Real.pi) :
    volume (polarSectorSet (lamePolarRadius n) α₁ α₂) =
      ENNReal.ofReal (polarSectorArea (lamePolarRadius n) α₁ α₂) := by
  have hcont : Continuous (lamePolarRadius n) := by
    have hfun : lamePolarRadius n =
        fun θ : ℝ ↦ (|Real.cos θ| ^ (2 * n) + |Real.sin θ| ^ (2 * n)) ^ (-(1 / (2 * n))) := by
      ext θ; rw [lamePolarRadius_def]
    rw [hfun]
    refine Continuous.rpow_const ?_ (fun θ ↦ Or.inl (cos_rpow_add_sin_rpow_pos hn θ).ne')
    exact (Real.continuous_cos.abs.rpow_const (fun _ ↦ Or.inr (by positivity))).add
      (Real.continuous_sin.abs.rpow_const (fun _ ↦ Or.inr (by positivity)))
  have hcont_sq : Continuous (fun θ : ℝ ↦ (1 / 2) * lamePolarRadius n θ ^ 2) :=
    continuous_const.mul (hcont.pow 2)
  exact volume_polarSectorSet_eq hα₁ hα₁₂ hα₂ hcont.continuousOn
    (fun θ _ ↦ (lamePolarRadius_pos hn θ).le) (hcont_sq.intervalIntegrable α₁ α₂)

/-- Derivative of `sinusoidalSpiralRadius n` on `0 < θ < π / (2 n)`. -/
theorem sinusoidalSpiral_deriv_of_pos {n θ : ℝ} (hn : 0 < n)
    (hθ0 : 0 < θ) (hθ1 : θ < Real.pi / (2 * n)) :
    deriv (sinusoidalSpiralRadius n) θ =
      -(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ) :=
  (sinusoidalSpiral_hasDerivAt hn hθ0 hθ1).deriv

/-- Derivative of `sinusoidalSpiralRadius n` on `-π / (2 n) < θ < 0`. -/
theorem sinusoidalSpiral_deriv_of_neg {n θ : ℝ} (hn : 0 < n)
    (hθ0 : -(Real.pi / (2 * n)) < θ) (hθ1 : θ < 0) :
    deriv (sinusoidalSpiralRadius n) θ =
      -(Real.cos (n * θ)) ^ (1 / n - 1) * Real.sin (n * θ) := by
  have hneg := sinusoidalSpiral_hasDerivAt hn (neg_pos.mpr hθ1) (neg_lt.mpr hθ0)
  have hcomp : HasDerivAt (fun t : ℝ ↦ sinusoidalSpiralRadius n (-t))
      ((-(Real.cos (n * (-θ))) ^ (1 / n - 1) * Real.sin (n * (-θ))) * (-1)) θ :=
    hneg.comp θ (hasDerivAt_id θ).neg
  have hfun : (fun t : ℝ ↦ sinusoidalSpiralRadius n (-t)) = sinusoidalSpiralRadius n := by
    ext t; exact sinusoidalSpiralRadius_neg n t
  rw [hfun] at hcomp
  have hmul : n * -θ = -(n * θ) := mul_neg n θ
  rw [hcomp.deriv, hmul, Real.cos_neg, Real.sin_neg]
  ring

/-- Literal `deriv`-form angular arc-length integral of the sinusoidal spiral `r^n = cos(n θ)` on
`[arccos(R₂^n) / n, arccos(R₁^n) / n]` (eq. (7)):
`∫ θ in Θ₂..Θ₁, √(r(θ)^2 + (deriv r θ)^2) = sinusoidalArcLength n R₁ R₂`. -/
theorem sinusoidalSpiral_angular_arcLength_deriv_eq {n R₁ R₂ : ℝ} (hn : 0 < n)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ ≤ 1) :
    (∫ θ in (Real.arccos (R₂ ^ n) / n)..(Real.arccos (R₁ ^ n) / n),
      Real.sqrt (sinusoidalSpiralRadius n θ ^ 2 + deriv (sinusoidalSpiralRadius n) θ ^ 2)) =
      sinusoidalArcLength n R₁ R₂ := by
  rw [← sinusoidalSpiral_arcLength_eq hn hR₁ hR₁₂ hR₂]
  set a := Real.arccos (R₂ ^ n) / n
  set b := Real.arccos (R₁ ^ n) / n
  have ha0 : 0 ≤ a := div_nonneg (Real.arccos_nonneg _) hn.le
  have hab : a ≤ b := div_le_div_of_nonneg_right
    (Real.arccos_le_arccos (Real.rpow_le_rpow hR₁ hR₁₂ hn.le)) hn.le
  have hb_le : b ≤ Real.pi / (2 * n) := by
    have harc : Real.arccos (R₁ ^ n) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (Real.rpow_nonneg hR₁ n)
    calc b = Real.arccos (R₁ ^ n) / n := rfl
      _ ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
      _ = Real.pi / (2 * n) := by ring
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ a ∧ θ ≠ b :=
    Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton a))
      (compl_mem_ae_iff.mpr (measure_singleton b))
  filter_upwards [hne] with θ ⟨hθa, hθb⟩ hθmem
  rw [uIoc_of_le hab] at hθmem
  have hθ0 : 0 < θ := ha0.trans_lt hθmem.1
  have hθ1 : θ < Real.pi / (2 * n) := (lt_of_le_of_ne hθmem.2 hθb).trans_le hb_le
  rw [sinusoidalSpiral_deriv_of_pos hn hθ0 hθ1, sinusoidalSpiral_speed_eq hn hθ0 hθ1]

/-- Derivative of a polar curve `t ↦ polarPoint (r t) t` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_polarPoint_curve {r : ℝ → ℝ} {r' θ : ℝ} (hr : HasDerivAt r r' θ) :
    HasDerivAt (fun t : ℝ ↦ polarPoint (r t) t)
      (WithLp.toLp 2 ![r' * Real.cos θ - r θ * Real.sin θ,
        r' * Real.sin θ + r θ * Real.cos θ]) θ := by
  have hx : HasDerivAt (fun t : ℝ ↦ r t * Real.cos t)
      (r' * Real.cos θ - r θ * Real.sin θ) θ := by
    have h := hr.mul (Real.hasDerivAt_cos θ)
    convert h using 1
    ring
  have hy : HasDerivAt (fun t : ℝ ↦ r t * Real.sin t)
      (r' * Real.sin θ + r θ * Real.cos θ) θ :=
    hr.mul (Real.hasDerivAt_sin θ)
  have hpi : HasDerivAt (fun t : ℝ ↦ ![r t * Real.cos t, r t * Real.sin t])
      ![r' * Real.cos θ - r θ * Real.sin θ, r' * Real.sin θ + r θ * Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hx
    · simpa using hy
  have hcomp :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt
      (x := ![r θ * Real.cos θ, r θ * Real.sin θ])).comp_hasDerivAt θ hpi
  have hfun : ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘
      fun t : ℝ ↦ ![r t * Real.cos t, r t * Real.sin t]) =
      fun t : ℝ ↦ polarPoint (r t) t := by
    ext t i
    fin_cases i <;> simp [polarPoint_apply_zero, polarPoint_apply_one]
  rw [hfun] at hcomp
  exact hcomp

/-- Euclidean velocity norm `‖deriv (fun t ↦ polarPoint (r t) t) θ‖ = √(r(θ)^2 + r'(θ)^2)` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_deriv_polarPoint_curve {r : ℝ → ℝ} {θ : ℝ} (hr : DifferentiableAt ℝ r θ) :
    ‖deriv (fun t : ℝ ↦ polarPoint (r t) t) θ‖ = Real.sqrt (r θ ^ 2 + deriv r θ ^ 2) := by
  have hd := (hasDerivAt_polarPoint_curve hr.hasDerivAt).deriv
  rw [hd, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  congr 1
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc (deriv r θ * Real.cos θ - r θ * Real.sin θ) ^ 2 +
        (deriv r θ * Real.sin θ + r θ * Real.cos θ) ^ 2
      = (r θ ^ 2 + deriv r θ ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = r θ ^ 2 + deriv r θ ^ 2 := by rw [htrig, mul_one]

/-- Euclidean arc-length integral of the planar curve `sinusoidalSpiralPoint n` on
`[arccos(R₂^n) / n, arccos(R₁^n) / n]`:
`∫ θ in Θ₂..Θ₁, ‖deriv (sinusoidalSpiralPoint n) θ‖ = sinusoidalArcLength n R₁ R₂`. -/
theorem sinusoidalSpiralPoint_arcLength_eq {n R₁ R₂ : ℝ} (hn : 0 < n)
    (hR₁ : 0 ≤ R₁) (hR₁₂ : R₁ ≤ R₂) (hR₂ : R₂ ≤ 1) :
    (∫ θ in (Real.arccos (R₂ ^ n) / n)..(Real.arccos (R₁ ^ n) / n),
      ‖deriv (sinusoidalSpiralPoint n) θ‖) = sinusoidalArcLength n R₁ R₂ := by
  rw [← sinusoidalSpiral_angular_arcLength_deriv_eq hn hR₁ hR₁₂ hR₂]
  set a := Real.arccos (R₂ ^ n) / n
  set b := Real.arccos (R₁ ^ n) / n
  have ha0 : 0 ≤ a := div_nonneg (Real.arccos_nonneg _) hn.le
  have hab : a ≤ b := div_le_div_of_nonneg_right
    (Real.arccos_le_arccos (Real.rpow_le_rpow hR₁ hR₁₂ hn.le)) hn.le
  have hb_le : b ≤ Real.pi / (2 * n) := by
    have harc : Real.arccos (R₁ ^ n) ≤ Real.pi / 2 :=
      Real.arccos_le_pi_div_two.mpr (Real.rpow_nonneg hR₁ n)
    calc b = Real.arccos (R₁ ^ n) / n := rfl
      _ ≤ (Real.pi / 2) / n := div_le_div_of_nonneg_right harc hn.le
      _ = Real.pi / (2 * n) := by ring
  have hfun : sinusoidalSpiralPoint n = fun t : ℝ ↦ polarPoint (sinusoidalSpiralRadius n t) t := by
    funext t
    exact sinusoidalSpiralPoint_def n t
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ a ∧ θ ≠ b :=
    Filter.Eventually.and (compl_mem_ae_iff.mpr (measure_singleton a))
      (compl_mem_ae_iff.mpr (measure_singleton b))
  filter_upwards [hne] with θ ⟨_, hθb⟩ hθmem
  rw [uIoc_of_le hab] at hθmem
  have hθ0 : 0 < θ := ha0.trans_lt hθmem.1
  have hθ1 : θ < Real.pi / (2 * n) := (lt_of_le_of_ne hθmem.2 hθb).trans_le hb_le
  rw [hfun, norm_deriv_polarPoint_curve (sinusoidalSpiral_hasDerivAt hn hθ0 hθ1).differentiableAt]

end Papers.arxiv_2601_17358
