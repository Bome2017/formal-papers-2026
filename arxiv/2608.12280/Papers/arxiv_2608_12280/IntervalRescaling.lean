module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interval Rescaling and Piecewise $L^2$ Extension (`arXiv:2608.12280v1`)

This module develops the Lebesgue measure rescaling and piecewise $L^2$ gluing machinery on subsets
of the unit interval $[0, 1] \subset \mathbb{R}$ for *Grothendieck's theorem for Bessel sequences*
by Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (`arXiv:2608.12280v1`).

Given a subset $A \subseteq [0, 1]$ of positive Lebesgue measure $\delta = \lambda(A)$, the
normalized cumulative distribution map $\sigma_A(x) = \lambda(A \cap [0, x]) / \delta$ pushes the
normalized restriction measure $\mu_A = \delta^{-1} \lambda|_A$ forward to Lebesgue measure on
$[0, 1]$. Pulling back an $L^\infty([0, 1])$ family along $\sigma_A$ and scaling by $\delta^{-1/2}$
produces an $L^\infty(A)$ family with exact $\delta^{-1/2}$-scaled $L^\infty$ norms and identical
$L^2$ Gram inner products. Combined with continuous linear $L^2$ restriction to a Lebesgue
measurable subset $E \subseteq [0, 1]$ and indicator gluing across $E \sqcup ([0, 1] \setminus E)$,
this provides the analytic reduction and constant-optimality estimate underlying Olevskii's
orthonormal extension theorem.

## Main declarations (`Papers.arxiv_2608_12280.MeasureTheory`)

- **Normalized cumulative Lebesgue distribution**:
  `cumulMeasureRatio`, `cumulMeasureRatio_def`, `cumulMeasureRatio_of_mem_Icc`,
  `cumulMeasureRatio_of_nonpos`, `cumulMeasureRatio_zero`, `volume_ne_top_of_subset_Icc`,
  `volume_real_pos_of_subset_Icc`, `cumulMeasureRatio_of_one_le`, `cumulMeasureRatio_one`,
  `cumulMeasureRatio_mem_Icc`, `monotone_cumulMeasureRatio`, `continuous_cumulMeasureRatio`,
  `measurable_cumulMeasureRatio`, `normRestrictMeasure`, `normRestrictMeasure_def`,
  `isProbabilityMeasure_normRestrictMeasure`, `map_cumulMeasureRatio_normRestrictMeasure`,
  `measurePreserving_cumulMeasureRatio`.
- **$L^\infty$-to-$L^2$ embedding and subset rescaling**:
  `instIsFiniteMeasureRestrictDiff`, `lpTopToLp2`, `lpTopToLp2_def`, `coeFn_lpTopToLp2`,
  `inner_lpTopToLp2_eq_integral`, `exists_lpTop_rescale_subset_general`,
  `exists_lpTop_rescale_subset`.
- **Canonical $L^2$ restriction, complement gluing, and optimality bound**:
  `restrictLp2`, `restrictLp2_def`, `coeFn_restrictLp2`, `restrictLp2_eq_iff`,
  `norm_restrictLp2_le_one`, `norm_restrictLp2_apply_le`, `glueComplementLp2`,
  `glueComplementLp2_def`, `coeFn_glueComplementLp2`, `coeFn_glueComplementLp2_ae_restrict`,
  `coeFn_glueComplementLp2_ae_diff`, `restrictLp2_glueComplementLp2`,
  `memLp_top_glueComplementLp2_diff`, `eLpNorm_glueComplementLp2_diff`,
  `eLpNorm_glueComplementLp2_diff_le`, `inner_glueComplementLp2`,
  `inv_sqrt_volume_le_of_norm_eq_one_of_restrictLp2_eq_zero`.

## Source correspondence

- Lemma 2.8 (`\label{lem:rescaling}`, `paper.tex` lines 627–700): `cumulMeasureRatio`,
  `normRestrictMeasure`, `map_cumulMeasureRatio_normRestrictMeasure`,
  `exists_lpTop_rescale_subset_general`, `exists_lpTop_rescale_subset`.
- Section 1.5 & Proof of Theorem 1.2 (`\label{thm:main2}`, `paper.tex` lines 187–241, 701–778):
  `restrictLp2`, `glueComplementLp2`, `restrictLp2_glueComplementLp2`,
  `eLpNorm_glueComplementLp2_diff_le`, `inner_glueComplementLp2`,
  `inv_sqrt_volume_le_of_norm_eq_one_of_restrictLp2_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2608_12280

open _root_.MeasureTheory

namespace MeasureTheory

/-! ### 1. Normalized Cumulative Lebesgue Distribution on Subsets of `[0, 1]` -/

section CumulMeasureRatio

/-- Clamps a real number `x` into the closed unit interval `[0, 1]`. -/
private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min x 1)

private theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private theorem clampUnit_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit x = x := by
  simp [clampUnit, min_eq_left hx.2, max_eq_right hx.1]

private theorem clampUnit_of_nonpos {x : ℝ} (hx : x ≤ 0) : clampUnit x = 0 := by
  simp [clampUnit, min_eq_left (hx.trans zero_le_one), max_eq_left hx]

private theorem clampUnit_of_one_le {x : ℝ} (hx : 1 ≤ x) : clampUnit x = 1 := by
  simp [clampUnit, min_eq_right hx]

private theorem monotone_clampUnit : Monotone clampUnit :=
  fun _ _ hxy ↦ max_le_max_left 0 (min_le_min_right 1 hxy)

private theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_id.min continuous_const)

private noncomputable def cumulVolumeReal (A : Set ℝ) (x : ℝ) : ℝ :=
  volume.real (A ∩ Set.Icc (0 : ℝ) (clampUnit x))

private theorem cumulVolumeReal_sub_le (A : Set ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) :
    volume.real (A ∩ Set.Icc (0 : ℝ) v) - volume.real (A ∩ Set.Icc (0 : ℝ) u) ≤ v - u := by
  have hv_fin : volume (A ∩ Set.Icc (0 : ℝ) v) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have hsplit := measureReal_inter_add_sdiff (s := A ∩ Set.Icc (0 : ℝ) v)
    (t := Set.Icc (0 : ℝ) u) measurableSet_Icc hv_fin
  have hinter : (A ∩ Set.Icc (0 : ℝ) v) ∩ Set.Icc (0 : ℝ) u = A ∩ Set.Icc (0 : ℝ) u := by
    rw [Set.inter_assoc, Set.inter_eq_right.mpr (Set.Icc_subset_Icc_right huv)]
  have hsdiff_sub : (A ∩ Set.Icc (0 : ℝ) v) \ Set.Icc (0 : ℝ) u ⊆ Set.Ioc u v := by
    rintro z ⟨⟨_, hzv⟩, hzu⟩
    refine ⟨?_, hzv.2⟩
    by_contra! hle
    exact hzu ⟨hzv.1, hle⟩
  have hsdiff_le :
      volume.real ((A ∩ Set.Icc (0 : ℝ) v) \ Set.Icc (0 : ℝ) u) ≤ v - u := by
    calc
      volume.real ((A ∩ Set.Icc (0 : ℝ) v) \ Set.Icc (0 : ℝ) u)
          ≤ volume.real (Set.Ioc u v) :=
        measureReal_mono hsdiff_sub measure_Ioc_lt_top.ne
      _ = v - u := by
        simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  have hnonneg : 0 ≤ u := hu
  linarith [hinter ▸ hsplit, hnonneg]

private theorem dist_cumulVolumeReal_le (A : Set ℝ) (x y : ℝ) :
    dist (cumulVolumeReal A x) (cumulVolumeReal A y) ≤ dist (clampUnit x) (clampUnit y) := by
  simp only [cumulVolumeReal, Real.dist_eq]
  rcases le_total (clampUnit x) (clampUnit y) with hle | hle
  · have hmono :
        volume.real (A ∩ Set.Icc (0 : ℝ) (clampUnit x)) ≤
          volume.real (A ∩ Set.Icc (0 : ℝ) (clampUnit y)) :=
      measureReal_mono (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right hle))
        ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
    have hsub := cumulVolumeReal_sub_le A (clampUnit_mem_Icc x).1 hle
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono),
      abs_sub_comm (clampUnit x), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hsub
  · have hmono :
        volume.real (A ∩ Set.Icc (0 : ℝ) (clampUnit y)) ≤
          volume.real (A ∩ Set.Icc (0 : ℝ) (clampUnit x)) :=
      measureReal_mono (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right hle))
        ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
    have hsub := cumulVolumeReal_sub_le A (clampUnit_mem_Icc y).1 hle
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hsub

private theorem continuous_cumulVolumeReal (A : Set ℝ) : Continuous (cumulVolumeReal A) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp continuous_clampUnit.continuousAt ε hε
  exact ⟨δ, hδ_pos, fun y hy ↦ (dist_cumulVolumeReal_le A y x).trans_lt (hδ hy)⟩

/-- For a subset `A ⊆ ℝ` and `x ∈ ℝ`, the normalized cumulative Lebesgue measure ratio
`λ(A ∩ [0, max(0, min(x, 1))]) / λ(A)`. For `A ⊆ [0, 1]` of positive Lebesgue measure and
`x ∈ [0, 1]`, this equals `λ(A ∩ [0, x]) / λ(A)`. -/
noncomputable def cumulMeasureRatio (A : Set ℝ) (x : ℝ) : ℝ :=
  volume.real (A ∩ Set.Icc (0 : ℝ) (max 0 (min x 1))) / volume.real A

/-- Definitional expansion of `MeasureTheory.cumulMeasureRatio`. -/
theorem cumulMeasureRatio_def (A : Set ℝ) (x : ℝ) :
    cumulMeasureRatio A x =
      volume.real (A ∩ Set.Icc (0 : ℝ) (max 0 (min x 1))) / volume.real A :=
  rfl

/-- On `[0, 1]`, `MeasureTheory.cumulMeasureRatio` simplifies to `λ(A ∩ [0, x]) / λ(A)`. -/
theorem cumulMeasureRatio_of_mem_Icc {A : Set ℝ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cumulMeasureRatio A x = volume.real (A ∩ Set.Icc (0 : ℝ) x) / volume.real A := by
  rw [cumulMeasureRatio_def, show max 0 (min x 1) = clampUnit x from rfl,
    clampUnit_of_mem_Icc hx]

/-- For `x ≤ 0`, `MeasureTheory.cumulMeasureRatio` vanishes. -/
theorem cumulMeasureRatio_of_nonpos {A : Set ℝ} {x : ℝ} (hx : x ≤ 0) :
    cumulMeasureRatio A x = 0 := by
  rw [cumulMeasureRatio_def, show max 0 (min x 1) = clampUnit x from rfl,
    clampUnit_of_nonpos hx, Set.Icc_self]
  have hnull : volume (A ∩ {(0 : ℝ)}) = 0 :=
    measure_mono_null Set.inter_subset_right Real.volume_singleton
  simp [Measure.real, hnull]

/-- At `0`, `MeasureTheory.cumulMeasureRatio` vanishes. -/
@[simp, grind =]
theorem cumulMeasureRatio_zero (A : Set ℝ) : cumulMeasureRatio A 0 = 0 :=
  cumulMeasureRatio_of_nonpos le_rfl

/-- Every subset of `[0, 1]` has finite outer Lebesgue measure. -/
theorem volume_ne_top_of_subset_Icc {A : Set ℝ} (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) :
    volume A ≠ ⊤ :=
  ((measure_mono hA_sub).trans_lt measure_Icc_lt_top).ne

/-- Every subset of `[0, 1]` of positive outer Lebesgue measure has strictly positive real
Lebesgue measure `volume.real A`. -/
theorem volume_real_pos_of_subset_Icc {A : Set ℝ} (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume A) : 0 < volume.real A :=
  ENNReal.toReal_pos hA_pos.ne' (volume_ne_top_of_subset_Icc hA_sub)

/-- For `A ⊆ [0, 1]` of positive Lebesgue measure and `1 ≤ x`, `cumulMeasureRatio A x = 1`. -/
theorem cumulMeasureRatio_of_one_le {A : Set ℝ} (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume A) {x : ℝ} (hx : 1 ≤ x) :
    cumulMeasureRatio A x = 1 := by
  rw [cumulMeasureRatio_def, show max 0 (min x 1) = clampUnit x from rfl,
    clampUnit_of_one_le hx, Set.inter_eq_left.mpr hA_sub]
  exact div_self (volume_real_pos_of_subset_Icc hA_sub hA_pos).ne'

/-- At `1`, `MeasureTheory.cumulMeasureRatio A 1 = 1` for `A ⊆ [0, 1]` of positive Lebesgue
measure. -/
@[simp, grind =]
theorem cumulMeasureRatio_one {A : Set ℝ} (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume A) : cumulMeasureRatio A 1 = 1 :=
  cumulMeasureRatio_of_one_le hA_sub hA_pos le_rfl

/-- Values of `MeasureTheory.cumulMeasureRatio` always lie in `[0, 1]`. -/
theorem cumulMeasureRatio_mem_Icc (A : Set ℝ) (x : ℝ) :
    cumulMeasureRatio A x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [cumulMeasureRatio_def]
  refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := A)) with hzero | hpos
  · simp [← hzero]
  · have hA_fin : volume A ≠ ⊤ := by
      intro htop
      simp [Measure.real, htop] at hpos
    exact (div_le_one hpos).mpr (measureReal_mono Set.inter_subset_left hA_fin)

/-- `MeasureTheory.cumulMeasureRatio A` is monotone on `ℝ`. -/
theorem monotone_cumulMeasureRatio (A : Set ℝ) : Monotone (cumulMeasureRatio A) := by
  intro x y hxy
  rw [cumulMeasureRatio_def, cumulMeasureRatio_def]
  refine div_le_div_of_nonneg_right ?_ measureReal_nonneg
  exact measureReal_mono
    (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right (monotone_clampUnit hxy)))
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne

/-- `MeasureTheory.cumulMeasureRatio A` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_cumulMeasureRatio (A : Set ℝ) : Continuous (cumulMeasureRatio A) :=
  (continuous_cumulVolumeReal A).div_const (volume.real A)

/-- `MeasureTheory.cumulMeasureRatio A` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_cumulMeasureRatio (A : Set ℝ) : Measurable (cumulMeasureRatio A) :=
  (continuous_cumulMeasureRatio A).measurable

/-- The normalized Lebesgue restriction measure `(volume A)⁻¹ • volume.restrict A` on `A ⊆ ℝ`. -/
noncomputable def normRestrictMeasure (A : Set ℝ) : Measure ℝ :=
  (volume A)⁻¹ • volume.restrict A

/-- Definitional expansion of `MeasureTheory.normRestrictMeasure`. -/
theorem normRestrictMeasure_def (A : Set ℝ) :
    normRestrictMeasure A = (volume A)⁻¹ • volume.restrict A :=
  rfl

/-- When `A ⊆ [0, 1]` has positive Lebesgue measure, `normRestrictMeasure A` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_normRestrictMeasure {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A) :
    IsProbabilityMeasure (normRestrictMeasure A) := by
  refine ⟨?_⟩
  rw [normRestrictMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hA_pos.ne' (volume_ne_top_of_subset_Icc hA_sub)

private theorem preimage_cumulMeasureRatio_Iic_eq {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1,
      cumulMeasureRatio A b = s ∧ (cumulMeasureRatio A) ⁻¹' Set.Iic s = Set.Iic b := by
  let L : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (cumulMeasureRatio A) ⁻¹' {s}
  have hL_compact : IsCompact L :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage (continuous_cumulMeasureRatio A))
  have hs_mem_range : s ∈ cumulMeasureRatio A '' Set.Icc (0 : ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one (continuous_cumulMeasureRatio A).continuousOn
    rw [cumulMeasureRatio_zero, cumulMeasureRatio_one hA_sub hA_pos]
    exact ⟨hs0, hs1.le⟩
  rcases hs_mem_range with ⟨x₀, hx₀_Icc, hx₀_eq⟩
  have hL_ne : L.Nonempty := ⟨x₀, hx₀_Icc, hx₀_eq⟩
  let b : ℝ := sSup L
  have hb_mem : b ∈ L := hL_compact.sSup_mem hL_ne
  refine ⟨b, hb_mem.1, hb_mem.2, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_Iic]
  constructor
  · intro hxs
    by_contra! hbx
    rcases le_or_gt 1 x with hx1 | hx1
    · have hx_eq : cumulMeasureRatio A x = 1 :=
        cumulMeasureRatio_of_one_le hA_sub hA_pos hx1
      linarith
    · have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hb_mem.1.1.trans hbx.le, hx1.le⟩
      have hs_le : s ≤ cumulMeasureRatio A x := by
        rw [← hb_mem.2]
        exact monotone_cumulMeasureRatio A hbx.le
      have hx_L : x ∈ L := ⟨hx_Icc, le_antisymm hxs hs_le⟩
      exact (le_csSup hL_compact.bddAbove hx_L).not_gt hbx
  · intro hxb
    calc
      cumulMeasureRatio A x ≤ cumulMeasureRatio A b := monotone_cumulMeasureRatio A hxb
      _ = s := hb_mem.2

/-- For a subset `A ⊆ [0, 1]` of positive Lebesgue measure, the pushforward of
`normRestrictMeasure A` under `cumulMeasureRatio A` equals Lebesgue measure restricted to
`[0, 1]`. -/
theorem map_cumulMeasureRatio_normRestrictMeasure {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A) :
    (normRestrictMeasure A).map (cumulMeasureRatio A) =
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have hprob : IsProbabilityMeasure (normRestrictMeasure A) :=
    isProbabilityMeasure_normRestrictMeasure hA_sub hA_pos
  have hmap_fin : IsFiniteMeasure ((normRestrictMeasure A).map (cumulMeasureRatio A)) :=
    ⟨by
      rw [Measure.map_apply (measurable_cumulMeasureRatio A) MeasurableSet.univ]
      exact measure_lt_top _ _⟩
  apply Measure.ext_of_Iic
  intro s
  rw [Measure.map_apply (measurable_cumulMeasureRatio A) measurableSet_Iic]
  rcases lt_or_ge s 0 with hs0 | hs0
  · have hpre : (cumulMeasureRatio A) ⁻¹' Set.Iic s = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hs0.trans_le (cumulMeasureRatio_mem_Icc A x).1
    have hinter : Set.Iic s ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxs, hx0, _⟩
      linarith
    rw [hpre, measure_empty, Measure.restrict_apply measurableSet_Iic, hinter, measure_empty]
  · rcases le_or_gt 1 s with hs1 | hs1
    · have hpre : (cumulMeasureRatio A) ⁻¹' Set.Iic s = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact (cumulMeasureRatio_mem_Icc A x).2.trans hs1
      have hinter : Set.Iic s ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
        Set.inter_eq_right.mpr fun x hx ↦ hx.2.trans hs1
      rw [hpre, hprob.measure_univ, Measure.restrict_apply measurableSet_Iic, hinter,
        Real.volume_Icc]
      simp
    · obtain ⟨b, hb_Icc, hb_eq, hpre⟩ :=
        preimage_cumulMeasureRatio_Iic_eq hA_sub hA_pos hs0 hs1
      rw [hpre, normRestrictMeasure_def, smul_apply, Measure.restrict_apply measurableSet_Iic,
        smul_eq_mul]
      have hinter_b : Set.Iic b ∩ A = A ∩ Set.Icc (0 : ℝ) b := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hxb, hxA⟩ ↦ ⟨hxA, (hA_sub hxA).1, hxb⟩,
          fun ⟨hxA, _, hxb⟩ ↦ ⟨hxb, hxA⟩⟩
      have hinter_s : Set.Iic s ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) s := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨hxs, hx0, _⟩ ↦ ⟨hx0, hxs⟩,
          fun ⟨hx0, hxs⟩ ↦ ⟨hxs, hx0, hxs.trans hs1.le⟩⟩
      have hs_formula :
          s = volume.real (A ∩ Set.Icc (0 : ℝ) b) / volume.real A := by
        rw [← hb_eq, cumulMeasureRatio_of_mem_Icc hb_Icc]
      have hA_fin : volume A ≠ ⊤ := volume_ne_top_of_subset_Icc hA_sub
      have hb_fin : volume (A ∩ Set.Icc (0 : ℝ) b) ≠ ⊤ :=
        measure_ne_top_of_subset Set.inter_subset_left hA_fin
      have hA_real_pos : 0 < volume.real A := volume_real_pos_of_subset_Icc hA_sub hA_pos
      rw [hinter_b, Measure.restrict_apply measurableSet_Iic, hinter_s, Real.volume_Icc, sub_zero,
        hs_formula, ENNReal.ofReal_div_of_pos hA_real_pos, ofReal_measureReal hb_fin,
        ofReal_measureReal hA_fin, div_eq_mul_inv, mul_comm]

/-- `cumulMeasureRatio A` is measure-preserving from `normRestrictMeasure A` to Lebesgue measure
restricted to `[0, 1]`. -/
theorem measurePreserving_cumulMeasureRatio {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A) :
    MeasurePreserving (cumulMeasureRatio A) (normRestrictMeasure A)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨measurable_cumulMeasureRatio A,
    map_cumulMeasureRatio_normRestrictMeasure hA_sub hA_pos⟩

end CumulMeasureRatio

/-! ### 2. Embedding `L^∞` into `L^2` and Exact Subset Rescaling -/

section Rescaling

/-- Restricting a measure to a set difference `S \ E` preserves finiteness whenever the restriction
to `S` is a finite measure. -/
scoped instance instIsFiniteMeasureRestrictDiff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (S E : Set X) [IsFiniteMeasure (μ.restrict S)] :
    IsFiniteMeasure (μ.restrict (S \ E)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Set.sdiff_subset).trans_lt
      (by simpa [Measure.restrict_apply_univ] using measure_lt_top (μ.restrict S) Set.univ)⟩

/-- Canonical continuous embedding of `L^∞(μ)` into `L^2(μ)` on a finite measure space. -/
noncomputable def lpTopToLp2 {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (g : Lp 𝕜 ⊤ μ) : Lp 𝕜 2 μ :=
  MemLp.toLp g ((Lp.memLp g).mono_exponent le_top)

/-- Definitional expansion of `MeasureTheory.lpTopToLp2`. -/
theorem lpTopToLp2_def {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (g : Lp 𝕜 ⊤ μ) :
    lpTopToLp2 g = MemLp.toLp g ((Lp.memLp g).mono_exponent le_top) :=
  rfl

/-- `lpTopToLp2 g` agrees almost everywhere with `g`. -/
theorem coeFn_lpTopToLp2 {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (g : Lp 𝕜 ⊤ μ) :
    (lpTopToLp2 g : X → 𝕜) =ᵐ[μ] (g : X → 𝕜) :=
  MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent le_top)

/-- The `L^2(μ)` inner product `⟪lpTopToLp2 g₁, lpTopToLp2 g₂⟫_𝕜` equals the Bochner integral
`∫ x, g₂ x * star (g₁ x) ∂μ`. -/
theorem inner_lpTopToLp2_eq_integral {𝕜 X : Type*} [RCLike 𝕜] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] (g₁ g₂ : Lp 𝕜 ⊤ μ) :
    ⟪lpTopToLp2 g₁, lpTopToLp2 g₂⟫_𝕜 =
      ∫ x, (g₂ : X → 𝕜) x * star ((g₁ : X → 𝕜) x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpTopToLp2 g₁, coeFn_lpTopToLp2 g₂] with x hx₁ hx₂
  rw [hx₁, hx₂, RCLike.inner_apply, ← RCLike.star_def, mul_comm]

private theorem memLp_top_comp_cumulMeasureRatio {𝕜 : Type*} [RCLike 𝕜] {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A)
    (g : Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (volume.restrict A) ∧
      eLpNorm ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (volume.restrict A) =
        eLpNorm g ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hmp := measurePreserving_cumulMeasureRatio hA_sub hA_pos
  have hmem_norm : MemLp ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (normRestrictMeasure A) :=
    (Lp.memLp g).comp_measurePreserving hmp
  have heq_norm :
      eLpNorm ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (normRestrictMeasure A) =
        eLpNorm g ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp
  have hA_fin : volume A ≠ ⊤ := volume_ne_top_of_subset_Icc hA_sub
  have hrestrict_eq : volume.restrict A = (volume A) • normRestrictMeasure A := by
    rw [normRestrictMeasure_def, smul_smul, ENNReal.mul_inv_cancel hA_pos.ne' hA_fin, one_smul]
  have haesm_A :
      AEStronglyMeasurable ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) (volume.restrict A) := by
    rw [hrestrict_eq]
    exact hmem_norm.aestronglyMeasurable.smul_measure (volume A)
  have heq_A :
      eLpNorm ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (volume.restrict A) =
        eLpNorm ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (normRestrictMeasure A) := by
    rw [eLpNorm_exponent_top haesm_A, eLpNorm_exponent_top hmem_norm.aestronglyMeasurable,
      hrestrict_eq, eLpNormEssSup_ennreal_smul_measure hA_pos.ne']
  have hmem_A : MemLp ((g : ℝ → 𝕜) ∘ cumulMeasureRatio A) ⊤ (volume.restrict A) :=
    memLp_iff.mpr ((heq_A.trans heq_norm).trans_lt (Lp.eLpNorm_lt_top g))
  exact ⟨hmem_A, heq_A.trans heq_norm⟩

/-- General index and scalar-field (`[RCLike 𝕜]`) rescaling theorem: for every subset
`A ⊆ [0, 1]` of positive Lebesgue measure and every family `f : ι → L^∞([0, 1]; 𝕜)`, there exists a
family `v : ι → L^∞(A; 𝕜)` scaling `L^∞` norms by `1 / √(λ(A))` while preserving all pairwise `L^2`
inner products and correlation integrals. -/
theorem exists_lpTop_rescale_subset_general {𝕜 ι : Type*} [RCLike 𝕜] {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A)
    (f : ι → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    let _ : IsFiniteMeasure (volume.restrict A) :=
      isFiniteMeasure_restrict.mpr (volume_ne_top_of_subset_Icc hA_sub)
    ∃ v : ι → Lp 𝕜 ⊤ (volume.restrict A),
      (∀ j : ι, ‖v j‖ = (1 / Real.sqrt (volume.real A)) * ‖f j‖) ∧
      (∀ j k : ι, ⟪lpTopToLp2 (v k), lpTopToLp2 (v j)⟫_𝕜 =
        ⟪lpTopToLp2 (f k), lpTopToLp2 (f j)⟫_𝕜) ∧
      (∀ j k : ι, ∫ x in A, (v j : ℝ → 𝕜) x * star ((v k : ℝ → 𝕜) x) =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)) := by
  let instFinA : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr (volume_ne_top_of_subset_Icc hA_sub)
  have hδ_pos : 0 < volume.real A := volume_real_pos_of_subset_Icc hA_sub hA_pos
  have hsqrt_pos : 0 < Real.sqrt (volume.real A) := Real.sqrt_pos.mpr hδ_pos
  let c : ℝ := 1 / Real.sqrt (volume.real A)
  have hc_nonneg : 0 ≤ c := div_nonneg zero_le_one hsqrt_pos.le
  have hc_sq : c * c = (volume.real A)⁻¹ := by
    dsimp only [c]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hδ_pos.le, one_div]
  let hg := fun j : ι ↦ memLp_top_comp_cumulMeasureRatio hA_sub hA_pos (f j)
  let v : ι → Lp 𝕜 ⊤ (volume.restrict A) :=
    fun j ↦ c • (hg j).1.toLp ((f j : ℝ → 𝕜) ∘ cumulMeasureRatio A)
  have hv_int : ∀ j k : ι,
      ∫ x in A, (v j : ℝ → 𝕜) x * star ((v k : ℝ → 𝕜) x) =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t) := by
    intro j k
    have hvj_ae : (v j : ℝ → 𝕜) =ᵐ[volume.restrict A]
        fun x ↦ c • (f j : ℝ → 𝕜) (cumulMeasureRatio A x) := by
      filter_upwards [Lp.coeFn_smul c ((hg j).1.toLp _), MemLp.coeFn_toLp (hg j).1] with x hx₁ hx₂
      rw [hx₁, Pi.smul_apply, hx₂, Function.comp_apply]
    have hvk_ae : (v k : ℝ → 𝕜) =ᵐ[volume.restrict A]
        fun x ↦ c • (f k : ℝ → 𝕜) (cumulMeasureRatio A x) := by
      filter_upwards [Lp.coeFn_smul c ((hg k).1.toLp _), MemLp.coeFn_toLp (hg k).1] with x hx₁ hx₂
      rw [hx₁, Pi.smul_apply, hx₂, Function.comp_apply]
    have hae_mul :
        (fun x ↦ (v j : ℝ → 𝕜) x * star ((v k : ℝ → 𝕜) x)) =ᵐ[volume.restrict A]
          fun x ↦ (volume.real A)⁻¹ •
            ((f j : ℝ → 𝕜) (cumulMeasureRatio A x) *
              star ((f k : ℝ → 𝕜) (cumulMeasureRatio A x))) := by
      filter_upwards [hvj_ae, hvk_ae] with x hxj hxk
      rw [hxj, hxk, RCLike.real_smul_eq_coe_mul, RCLike.real_smul_eq_coe_mul,
        RCLike.real_smul_eq_coe_mul, star_mul, RCLike.star_def, RCLike.conj_ofReal,
        ← RCLike.star_def]
      calc
        ((c : 𝕜) * (f j : ℝ → 𝕜) (cumulMeasureRatio A x)) *
            (star ((f k : ℝ → 𝕜) (cumulMeasureRatio A x)) * (c : 𝕜))
            = ((c : 𝕜) * (c : 𝕜)) *
                ((f j : ℝ → 𝕜) (cumulMeasureRatio A x) *
                  star ((f k : ℝ → 𝕜) (cumulMeasureRatio A x))) := by ring
        _ = (((volume.real A)⁻¹ : ℝ) : 𝕜) *
              ((f j : ℝ → 𝕜) (cumulMeasureRatio A x) *
                star ((f k : ℝ → 𝕜) (cumulMeasureRatio A x))) := by
            rw [← RCLike.ofReal_mul, hc_sq]
    rw [integral_congr_ae hae_mul, integral_smul]
    let F : ℝ → 𝕜 := fun t ↦ (f j : ℝ → 𝕜) t * star ((f k : ℝ → 𝕜) t)
    have hsmul_int :
        (volume.real A)⁻¹ • ∫ x in A, F (cumulMeasureRatio A x) =
          ∫ x, F (cumulMeasureRatio A x) ∂(normRestrictMeasure A) := by
      rw [normRestrictMeasure_def, integral_smul_measure, ENNReal.toReal_inv]
      rfl
    rw [hsmul_int]
    have haesm_prod : AEStronglyMeasurable F (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      (Lp.aestronglyMeasurable (f j)).mul (Lp.aestronglyMeasurable (f k)).star
    have hmap := map_cumulMeasureRatio_normRestrictMeasure hA_sub hA_pos
    rw [← hmap] at haesm_prod
    rw [← integral_map (measurable_cumulMeasureRatio A).aemeasurable haesm_prod, hmap]
  refine ⟨v, ?_, ?_, hv_int⟩
  · intro j
    rw [norm_smul, Real.norm_of_nonneg hc_nonneg, Lp.norm_toLp, (hg j).2, Lp.norm_def]
  · intro j k
    rw [inner_lpTopToLp2_eq_integral, inner_lpTopToLp2_eq_integral]
    exact hv_int j k

/-- Rescaling of countable complex `L^∞([0, 1])` families onto a subset `A ⊆ [0, 1]` of
positive Lebesgue measure, scaling `L^∞` norms by `1 / √(λ(A))` and preserving all pairwise `L^2`
inner products and correlation integrals. -/
theorem exists_lpTop_rescale_subset {A : Set ℝ}
    (hA_sub : A ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume A)
    (f : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    let _ : IsFiniteMeasure (volume.restrict A) :=
      isFiniteMeasure_restrict.mpr (volume_ne_top_of_subset_Icc hA_sub)
    ∃ v : ℕ → Lp ℂ ⊤ (volume.restrict A),
      (∀ j : ℕ, ‖v j‖ = (1 / Real.sqrt (volume.real A)) * ‖f j‖) ∧
      (∀ j k : ℕ, ⟪lpTopToLp2 (v k), lpTopToLp2 (v j)⟫_ℂ =
        ⟪lpTopToLp2 (f k), lpTopToLp2 (f j)⟫_ℂ) ∧
      (∀ j k : ℕ, ∫ x in A, (v j : ℝ → ℂ) x * star ((v k : ℝ → ℂ) x) =
        ∫ t in Set.Icc (0 : ℝ) 1, (f j : ℝ → ℂ) t * star ((f k : ℝ → ℂ) t)) :=
  exists_lpTop_rescale_subset_general hA_sub hA_pos f

end Rescaling

/-! ### 3. Canonical `L^2` Restriction, Complement Gluing, and Optimality Lower Bound -/

section RestrictionAndGluing

/-- Canonical continuous linear restriction operator from `L^2(S)` to `L^2(E)` for `E ⊆ S ⊆ ℝ`. -/
noncomputable def restrictLp2 {S E : Set ℝ} (hES : E ⊆ S) :
    Lp ℂ 2 (volume.restrict S) →L[ℂ] Lp ℂ 2 (volume.restrict E) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        MemLp.toLp (f : ℝ → ℂ) ((Lp.memLp f).mono_measure (Measure.restrict_mono hES le_rfl))
      map_add' := fun f g ↦ by
        have hle : volume.restrict E ≤ volume.restrict S := Measure.restrict_mono hES le_rfl
        have hae : ((f + g : Lp ℂ 2 (volume.restrict S)) : ℝ → ℂ) =ᵐ[volume.restrict E]
            (f : ℝ → ℂ) + (g : ℝ → ℂ) :=
          Measure.absolutelyContinuous_of_le hle (Lp.coeFn_add f g)
        exact (MemLp.toLp_congr ((Lp.memLp (f + g)).mono_measure hle)
          (((Lp.memLp f).mono_measure hle).add ((Lp.memLp g).mono_measure hle)) hae).trans
          (MemLp.toLp_add ((Lp.memLp f).mono_measure hle) ((Lp.memLp g).mono_measure hle))
      map_smul' := fun c f ↦ by
        have hle : volume.restrict E ≤ volume.restrict S := Measure.restrict_mono hES le_rfl
        have hae : ((c • f : Lp ℂ 2 (volume.restrict S)) : ℝ → ℂ) =ᵐ[volume.restrict E]
            c • (f : ℝ → ℂ) :=
          Measure.absolutelyContinuous_of_le hle (Lp.coeFn_smul c f)
        simpa using (MemLp.toLp_congr ((Lp.memLp (c • f)).mono_measure hle)
          (((Lp.memLp f).mono_measure hle).const_smul c) hae).trans
          (MemLp.toLp_const_smul c ((Lp.memLp f).mono_measure hle)) }
    1
    (fun f ↦ by
      rw [one_mul]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure (f : ℝ → ℂ) (Measure.restrict_mono hES le_rfl)))

/-- Evaluation formula for `MeasureTheory.restrictLp2`. -/
theorem restrictLp2_def {S E : Set ℝ} (hES : E ⊆ S) (f : Lp ℂ 2 (volume.restrict S)) :
    restrictLp2 hES f =
      MemLp.toLp (f : ℝ → ℂ) ((Lp.memLp f).mono_measure (Measure.restrict_mono hES le_rfl)) :=
  rfl

/-- `restrictLp2 hES f` agrees with `f` almost everywhere on `E`. -/
theorem coeFn_restrictLp2 {S E : Set ℝ} (hES : E ⊆ S) (f : Lp ℂ 2 (volume.restrict S)) :
    (restrictLp2 hES f : ℝ → ℂ) =ᵐ[volume.restrict E] (f : ℝ → ℂ) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (Measure.restrict_mono hES le_rfl))

/-- Characterization of `restrictLp2 hES f = u` via almost-everywhere equality on `E`. -/
theorem restrictLp2_eq_iff {S E : Set ℝ} (hES : E ⊆ S) (f : Lp ℂ 2 (volume.restrict S))
    (u : Lp ℂ 2 (volume.restrict E)) :
    restrictLp2 hES f = u ↔ (f : ℝ → ℂ) =ᵐ[volume.restrict E] (u : ℝ → ℂ) := by
  rw [Lp.ext_iff]
  exact ⟨fun h ↦ (coeFn_restrictLp2 hES f).symm.trans h,
    fun h ↦ (coeFn_restrictLp2 hES f).trans h⟩

/-- The operator norm of `restrictLp2 hES` is at most `1`. -/
theorem norm_restrictLp2_le_one {S E : Set ℝ} (hES : E ⊆ S) :
    ‖restrictLp2 hES‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Restricting an `L^2(S)` function to `E ⊆ S` does not increase its `L^2` norm. -/
theorem norm_restrictLp2_apply_le {S E : Set ℝ} (hES : E ⊆ S)
    (f : Lp ℂ 2 (volume.restrict S)) :
    ‖restrictLp2 hES f‖ ≤ ‖f‖ :=
  ((restrictLp2 hES).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_restrictLp2_le_one hES))

/-- Piecewise `L^2([0, 1])` gluing of `u ∈ L^2(E)` on a Lebesgue measurable subset `E ⊆ [0, 1]`
and `v ∈ L^∞([0, 1] \ E)` on its complement `[0, 1] \ E`. -/
noncomputable def glueComplementLp2 {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.toLp (E.indicator (u : ℝ → ℂ) + Eᶜ.indicator (v : ℝ → ℂ))
    (by
      have hu : MemLp (E.indicator (u : ℝ → ℂ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        have hE_res : NullMeasurableSet E (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          hE_meas.mono Measure.restrict_le_self
        rw [memLp_indicator_iff_restrict hE_res, Measure.restrict_restrict₀ hE_res,
          Set.inter_eq_left.mpr hE_sub]
        exact Lp.memLp u
      have hv : MemLp (Eᶜ.indicator (v : ℝ → ℂ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        have hEc_res : NullMeasurableSet Eᶜ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
          hE_meas.compl.mono Measure.restrict_le_self
        rw [memLp_indicator_iff_restrict hEc_res, Measure.restrict_restrict₀ hEc_res]
        have hcompl_inter : Eᶜ ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 \ E := by
          rw [Set.inter_comm, Set.sdiff_eq]
        rw [hcompl_inter]
        exact (Lp.memLp v).mono_exponent le_top
      exact hu.add hv)

/-- Definitional expansion of `MeasureTheory.glueComplementLp2`. -/
theorem glueComplementLp2_def {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    ∃ hmem : MemLp (E.indicator (u : ℝ → ℂ) + Eᶜ.indicator (v : ℝ → ℂ)) 2
        (volume.restrict (Set.Icc (0 : ℝ) 1)),
      glueComplementLp2 hE_meas hE_sub u v =
        hmem.toLp (E.indicator (u : ℝ → ℂ) + Eᶜ.indicator (v : ℝ → ℂ)) :=
  ⟨_, rfl⟩

/-- Almost-everywhere pointwise representation of `glueComplementLp2` on `[0, 1]`. -/
theorem coeFn_glueComplementLp2 {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    (glueComplementLp2 hE_meas hE_sub u v : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      E.indicator (u : ℝ → ℂ) + Eᶜ.indicator (v : ℝ → ℂ) := by
  obtain ⟨hmem, hdef⟩ := glueComplementLp2_def hE_meas hE_sub u v
  rw [hdef]
  exact MemLp.coeFn_toLp hmem

/-- On `E`, `glueComplementLp2 hE_meas hE_sub u v` agrees almost everywhere with `u`. -/
theorem coeFn_glueComplementLp2_ae_restrict {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    (glueComplementLp2 hE_meas hE_sub u v : ℝ → ℂ) =ᵐ[volume.restrict E] (u : ℝ → ℂ) := by
  have hae_E := Measure.absolutelyContinuous_of_le (Measure.restrict_mono hE_sub le_rfl)
    (coeFn_glueComplementLp2 hE_meas hE_sub u v)
  filter_upwards [hae_E, ae_restrict_mem₀ hE_meas] with x hx hxE
  simp [hx, hxE]

/-- On `[0, 1] \ E`, `glueComplementLp2 hE_meas hE_sub u v` agrees almost everywhere with `v`. -/
theorem coeFn_glueComplementLp2_ae_diff {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    (glueComplementLp2 hE_meas hE_sub u v : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1 \ E)]
      (v : ℝ → ℂ) := by
  have hae_diff := Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono (Set.sdiff_subset : Set.Icc (0 : ℝ) 1 \ E ⊆ Set.Icc (0 : ℝ) 1) le_rfl)
    (coeFn_glueComplementLp2 hE_meas hE_sub u v)
  filter_upwards [hae_diff, ae_restrict_mem₀ (measurableSet_Icc.nullMeasurableSet.diff hE_meas)]
    with x hx hx_diff
  simp [hx, hx_diff.2]

/-- Restricting `glueComplementLp2 hE_meas hE_sub u v` to `E` recovers `u`. -/
@[simp, grind =]
theorem restrictLp2_glueComplementLp2 {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    restrictLp2 hE_sub (glueComplementLp2 hE_meas hE_sub u v) = u :=
  (restrictLp2_eq_iff hE_sub _ u).mpr (coeFn_glueComplementLp2_ae_restrict hE_meas hE_sub u v)

/-- The glued function belongs to `L^∞([0, 1] \ E)`. -/
theorem memLp_top_glueComplementLp2_diff {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    MemLp (glueComplementLp2 hE_meas hE_sub u v) ⊤
      (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) :=
  (Lp.memLp v).ae_eq (coeFn_glueComplementLp2_ae_diff hE_meas hE_sub u v).symm

/-- On `[0, 1] \ E`, the extended `L^∞` seminorm of `glueComplementLp2 hE_meas hE_sub u v`
equals that of `v`. -/
@[simp, grind =]
theorem eLpNorm_glueComplementLp2_diff {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    eLpNorm (glueComplementLp2 hE_meas hE_sub u v) ⊤
        (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) =
      eLpNorm v ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) :=
  eLpNorm_congr_ae (coeFn_glueComplementLp2_ae_diff hE_meas hE_sub u v)

/-- On `[0, 1] \ E`, the extended `L^∞` seminorm of `glueComplementLp2 hE_meas hE_sub u v`
is bounded by `ENNReal.ofReal ‖v‖`. -/
theorem eLpNorm_glueComplementLp2_diff_le {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u : Lp ℂ 2 (volume.restrict E))
    (v : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    eLpNorm (glueComplementLp2 hE_meas hE_sub u v) ⊤
        (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
      ENNReal.ofReal ‖v‖ := by
  rw [eLpNorm_glueComplementLp2_diff, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top v)]

/-- Orthogonal decomposition of the `L^2([0, 1])` inner product of glued functions into the
`L^2(E)` and `L^2([0, 1] \ E)` inner products. -/
theorem inner_glueComplementLp2 {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (u₁ u₂ : Lp ℂ 2 (volume.restrict E))
    (v₁ v₂ : Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) :
    ⟪glueComplementLp2 hE_meas hE_sub u₁ v₁,
      glueComplementLp2 hE_meas hE_sub u₂ v₂⟫_ℂ =
      ⟪u₁, u₂⟫_ℂ + ⟪lpTopToLp2 v₁, lpTopToLp2 v₂⟫_ℂ := by
  let φ₁ := glueComplementLp2 hE_meas hE_sub u₁ v₁
  let φ₂ := glueComplementLp2 hE_meas hE_sub u₂ v₂
  let g₁ : ℝ → ℂ := φ₁
  let g₂ : ℝ → ℂ := φ₂
  have hint : Integrable (fun x : ℝ ↦ ⟪g₁ x, g₂ x⟫_ℂ)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    L2.integrable_inner φ₁ φ₂
  have hunion : E ∪ (Set.Icc (0 : ℝ) 1 \ E) = Set.Icc (0 : ℝ) 1 :=
    Set.union_sdiff_cancel hE_sub
  have hint_E : IntegrableOn (fun x : ℝ ↦ ⟪g₁ x, g₂ x⟫_ℂ) E volume :=
    hint.mono_measure (Measure.restrict_mono hE_sub le_rfl)
  have hint_diff : IntegrableOn (fun x : ℝ ↦ ⟪g₁ x, g₂ x⟫_ℂ)
      (Set.Icc (0 : ℝ) 1 \ E) volume :=
    hint.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)
  change ∫ x in Set.Icc (0 : ℝ) 1, ⟪g₁ x, g₂ x⟫_ℂ =
    ⟪u₁, u₂⟫_ℂ + ⟪lpTopToLp2 v₁, lpTopToLp2 v₂⟫_ℂ
  nth_rw 1 [← hunion]
  rw [setIntegral_union₀ disjoint_sdiff_self_right.aedisjoint
    (measurableSet_Icc.nullMeasurableSet.diff hE_meas) hint_E hint_diff,
    L2.inner_def, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_glueComplementLp2_ae_restrict hE_meas hE_sub u₁ v₁,
      coeFn_glueComplementLp2_ae_restrict hE_meas hE_sub u₂ v₂] with x hx₁ hx₂
    dsimp only [g₁, g₂, φ₁, φ₂]
    rw [hx₁, hx₂]
  · refine integral_congr_ae ?_
    filter_upwards [coeFn_glueComplementLp2_ae_diff hE_meas hE_sub u₁ v₁,
      coeFn_glueComplementLp2_ae_diff hE_meas hE_sub u₂ v₂,
      coeFn_lpTopToLp2 v₁, coeFn_lpTopToLp2 v₂] with x hx₁ hx₂ hy₁ hy₂
    dsimp only [g₁, g₂, φ₁, φ₂]
    rw [hx₁, hx₂, hy₁, hy₂]

/-- Optimality lower bound for orthonormal extension from `E ⊆ [0, 1]`: any unit vector
`φ ∈ L^2([0, 1])` vanishing almost everywhere on `E` whose essential supremum norm on
`[0, 1] \ E` is at most `C` satisfies `1 / √(λ([0, 1] \ E)) ≤ C`. -/
theorem inv_sqrt_volume_le_of_norm_eq_one_of_restrictLp2_eq_zero {E : Set ℝ}
    (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {φ : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))} {C : ℝ}
    (hφ_norm : ‖φ‖ = 1) (hφ_E : restrictLp2 hE_sub φ = 0)
    (hφ_top : eLpNorm φ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤ ENNReal.ofReal C) :
    1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E)) ≤ C := by
  let A : Set ℝ := Set.Icc (0 : ℝ) 1 \ E
  let g : ℝ → ℂ := φ
  have hA_meas : NullMeasurableSet A volume := measurableSet_Icc.nullMeasurableSet.diff hE_meas
  have hA_sub : A ⊆ Set.Icc (0 : ℝ) 1 := Set.sdiff_subset
  have hA_fin : volume A ≠ ⊤ := volume_ne_top_of_subset_Icc hA_sub
  have hA_real_pos : 0 < volume.real A := volume_real_pos_of_subset_Icc hA_sub hA_pos
  have hφ_E_ae : g =ᵐ[volume.restrict E] 0 :=
    ((restrictLp2_eq_iff hE_sub φ 0).mp hφ_E).trans (Lp.coeFn_zero ℂ 2 (volume.restrict E))
  have hφ_ind : g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] A.indicator g := by
    have hunion : E ∪ A = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hE_sub
    rw [← hunion, Filter.EventuallyEq, ae_restrict_union_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hφ_E_ae, ae_restrict_mem₀ hE_meas] with x hx₀ hxE
      have hxA : x ∉ A := fun hx ↦ hx.2 hxE
      simp [hx₀, hxA]
    · filter_upwards [ae_restrict_mem₀ hA_meas] with x hxA
      simp [hxA]
  have heLp_one : eLpNorm g 2 (volume.restrict A) = 1 := by
    have hnorm_Icc : eLpNorm g 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) = 1 := by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top φ), ← Lp.norm_def, hφ_norm,
        ENNReal.ofReal_one]
    have hA_res : NullMeasurableSet A (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      hA_meas.mono Measure.restrict_le_self
    rw [← hnorm_Icc, eLpNorm_congr_ae hφ_ind, eLpNorm_indicator_eq_eLpNorm_restrict hA_res,
      Measure.restrict_restrict₀ hA_res, Set.inter_eq_left.mpr hA_sub]
  have heLp_le :
      (1 : ℝ≥0∞) ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt (volume.real A)) := by
    calc
      (1 : ℝ≥0∞) = eLpNorm g 2 (volume.restrict A) := heLp_one.symm
      _ ≤ eLpNorm g ⊤ (volume.restrict A) *
            (volume.restrict A Set.univ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ le_top
          ((Lp.aestronglyMeasurable φ).mono_measure (Measure.restrict_mono hA_sub le_rfl))
      _ = eLpNorm g ⊤ (volume.restrict A) * (volume A) ^ (1 / 2 : ℝ) := by
        simp
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt (volume.real A)) := by
        gcongr
        rw [← ofReal_measureReal hA_fin,
          ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg (by positivity),
          ← Real.sqrt_eq_rpow]
  have hC_nonneg : 0 ≤ C := by
    by_contra! hC_neg
    rw [ENNReal.ofReal_of_nonpos hC_neg.le, zero_mul] at heLp_le
    exact zero_lt_one.not_ge heLp_le
  rw [← ENNReal.ofReal_mul hC_nonneg, ← ENNReal.ofReal_one] at heLp_le
  have hmul_ge : 1 ≤ C * Real.sqrt (volume.real A) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nonneg (Real.sqrt_nonneg _))).mp heLp_le
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hA_real_pos)).mpr hmul_ge

end RestrictionAndGluing

end MeasureTheory

end Papers.arxiv_2608_12280
