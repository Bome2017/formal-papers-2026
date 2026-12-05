module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyin Wang, "Primitive inhomogeneous
   approximation for fixed non-singular frequencies", arXiv:2606.04371,
   https://arxiv.org/abs/2606.04371. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04371.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Multi-Dimensional Weyl Equidistribution on `[0, 1)^d`

This module establishes multi-dimensional Weyl equidistribution on the half-open unit cube
`unitCube d` (`[0, 1)^d`) for Jordan measurable sets (`IsJordanMeasurable`), together with the
congruence-restricted counting reduction `divCount` (`D_r(A, N)`) needed for the primitive
discrepancy theorem of Xueyin Wang's paper *"Primitive inhomogeneous approximation for fixed
non-singular frequencies"* (`arXiv:2606.04371`).

## Main declarations

- **Real-valued Cesàro equidistribution on the torus**:
  `tendsto_cesaro_range_continuousMap_real`, `tendsto_cesaro_Icc_continuousMap_real`,
  `tendsto_cesaro_Icc_torusMk_smul_real`.
- **Measure correspondence between `unitCube d` and `UnitAddTorus (Fin d)`**:
  `injOn_torusMk_unitCube`, `image_torusMk_unitCube`, `torusMk_mem_image_iff_of_subset_unitCube`,
  `measurableSet_torusMk_image`, `volume_torusMk_image`, `volume_real_torusMk_image`,
  `volume_univ_unitAddTorus`.
- **Weyl equidistribution for Jordan measurable sets**:
  `tendsto_cesaro_indicator_of_isJordanMeasurable`,
  `tendsto_ncard_fractVec_mem_div_of_isJordanMeasurable`,
  `tendsto_card_filter_fractVec_mem_div_of_isJordanMeasurable`,
  `tendsto_cesaro_indicator_of_mem_nonSingularFreq`.
- **Subcubes, pullback sets, and congruence counting `D_r(A, N)`**:
  `subCube`, `pullbackSet`, `isJordanMeasurable_pullbackSet`, `volume_pullbackSet`,
  `volume_real_pullbackSet`, `divCount`, `divCount_eq_card_filter`,
  `divCount_eq_ncard_pullbackSet`, `divCount_eq_sum_indicator_pullbackSet`,
  `tendsto_divCount_div`, `tendsto_divCount_div_of_mem_nonSingularFreq`.

## Source correspondence

- Section 3 (Primitive discrepancy estimates): `subCube` (`Q_{r,c}`), `pullbackSet` (`A_{r,b}`),
  `isJordanMeasurable_pullbackSet`, `volume_real_pullbackSet`, `divCount` (`D_r(A, N)`),
  `divCount_eq_ncard_pullbackSet`, `tendsto_divCount_div`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_04371

open MeasureTheory

/-! ### Real-valued Cesàro equidistribution on `UnitAddTorus` -/

section CesaroReal

/-- Real-valued discrete Cesàro equidistribution for continuous functions on `UnitAddTorus ι` over
`0 ≤ ℓ < N`. -/
theorem tendsto_cesaro_range_continuousMap_real {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) (f : C(UnitAddTorus ι, ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, f (ℓ • UnitAddTorus.torusMk α))
      Filter.atTop (nhds (∫ y : UnitAddTorus ι, f y)) := by
  let fc : C(UnitAddTorus ι, ℂ) :=
    ⟨fun y ↦ (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hc := UnitAddTorus.tendsto_cesaro_continuousMap_complex_of_isNonResonantModZ hα fc
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hc
  have hlimc : (∫ y : UnitAddTorus ι, (f y : ℂ)) = ((∫ y : UnitAddTorus ι, f y : ℝ) : ℂ) :=
    integral_ofReal
  have hlim : (∫ y : UnitAddTorus ι, fc y).re = ∫ y : UnitAddTorus ι, f y := by
    change (∫ y : UnitAddTorus ι, (f y : ℂ)).re = ∫ y : UnitAddTorus ι, f y
    rw [hlimc, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr fun N ↦ ?_
  dsimp only [Function.comp_def, fc, ContinuousMap.coe_mk]
  have hval : ((N : ℂ)⁻¹ * ∑ ℓ ∈ Finset.range N, ((f (ℓ • UnitAddTorus.torusMk α) : ℝ) : ℂ)) =
      (((N : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range N, f (ℓ • UnitAddTorus.torusMk α) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hval, Complex.ofReal_re]

private lemma sum_range_succ_eq_zero_add_Icc {G : Type*} [AddCommMonoid G] (g : ℕ → G) (L : ℕ) :
    ∑ ℓ ∈ Finset.range (L + 1), g ℓ = g 0 + ∑ ℓ ∈ Finset.Icc 1 L, g ℓ := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- Real-valued discrete Cesàro equidistribution for continuous functions on `UnitAddTorus ι` over
`1 ≤ ℓ ≤ L`. -/
theorem tendsto_cesaro_Icc_continuousMap_real {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) (f : C(UnitAddTorus ι, ℝ)) :
    Filter.Tendsto
      (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L, f (ℓ • UnitAddTorus.torusMk α))
      Filter.atTop (nhds (∫ y : UnitAddTorus ι, f y)) := by
  have hsucc : Filter.Tendsto
      (fun L : ℕ ↦
        ((L + 1 : ℕ) : ℝ)⁻¹ * ∑ ℓ ∈ Finset.range (L + 1), f (ℓ • UnitAddTorus.torusMk α))
      Filter.atTop (nhds (∫ y : UnitAddTorus ι, f y)) :=
    (tendsto_cesaro_range_continuousMap_real hα f).comp (Filter.tendsto_add_atTop_nat 1)
  have hratio : Filter.Tendsto (fun L : ℕ ↦ ((L : ℝ) + 1) / (L : ℝ)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) + (L : ℝ)⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hL0]
  have hf0 : Filter.Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹ * f 0) Filter.atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (f 0)
  have hprod := (hratio.mul hsucc).sub hf0
  rw [one_mul, sub_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [sum_range_succ_eq_zero_add_Icc (fun ℓ ↦ f (ℓ • UnitAddTorus.torusMk α)) L, zero_smul]
  have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  field_simp [hL0]
  ring

/-- Real-valued discrete Cesàro equidistribution over `1 ≤ ℓ ≤ L` written with
`UnitAddTorus.torusMk ((ℓ : ℝ) • α)`. -/
theorem tendsto_cesaro_Icc_torusMk_smul_real {ι : Type*} [Fintype ι] {α : ι → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) (f : C(UnitAddTorus ι, ℝ)) :
    Filter.Tendsto
      (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L, f (UnitAddTorus.torusMk ((ℓ : ℝ) • α)))
      Filter.atTop (nhds (∫ y : UnitAddTorus ι, f y)) := by
  refine (tendsto_cesaro_Icc_continuousMap_real hα f).congr fun L ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  have hsmul : (ℓ : ℝ) • α = ℓ • α := Nat.cast_smul_eq_nsmul ℝ ℓ α
  rw [hsmul, UnitAddTorus.torusMk_nsmul]

end CesaroReal

/-! ### Measure correspondence between `unitCube d` and `UnitAddTorus (Fin d)` -/

section TorusUnitCubeMeasure

private def torusToUnitCubeCoord (t : UnitAddCircle) : ℝ :=
  ((AddCircle.measurableEquivIco (1 : ℝ) 0 t : Set.Ico (0 : ℝ) (0 + 1)) : ℝ)

private lemma measurable_torusToUnitCubeCoord : Measurable torusToUnitCubeCoord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

private lemma torusToUnitCubeCoord_coe_of_mem {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    torusToUnitCubeCoord (x : UnitAddCircle) = x := by
  have hx' : x ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa using hx
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hx')

private lemma measurePreserving_torusToUnitCubeCoord :
    MeasurePreserving torusToUnitCubeCoord volume (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨measurable_torusToUnitCubeCoord, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_torusToUnitCubeCoord hs,
    Measure.restrict_apply' measurableSet_Ico,
    AddCircle.add_projection_respects_measure (1 : ℝ) 0
      (hs.preimage measurable_torusToUnitCubeCoord)]
  let S : Set ℝ := QuotientAddGroup.mk ⁻¹' (torusToUnitCubeCoord ⁻¹' s) ∩ Set.Ioc (0 : ℝ) (0 + 1)
  change volume S = volume (s ∩ Set.Ico (0 : ℝ) 1)
  have hIoo : S ∩ Set.Ioo (0 : ℝ) 1 = (s ∩ Set.Ico (0 : ℝ) 1) ∩ Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨hxs, _, _⟩, hx0, hx1⟩
      have hxIco : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx0.le, hx1⟩
      have hmk : (QuotientAddGroup.mk x : UnitAddCircle) = (x : UnitAddCircle) := rfl
      rw [hmk, torusToUnitCubeCoord_coe_of_mem hxIco] at hxs
      exact ⟨⟨hxs, hxIco⟩, hx0, hx1⟩
    · rintro ⟨⟨hxs, hxIco⟩, hx0, hx1⟩
      have hmk : (QuotientAddGroup.mk x : UnitAddCircle) = (x : UnitAddCircle) := rfl
      refine ⟨⟨?_, hx0, by linarith⟩, hx0, hx1⟩
      rw [hmk, torusToUnitCubeCoord_coe_of_mem hxIco]
      exact hxs
  have hS_eq : volume S = volume (S ∩ Set.Ioo (0 : ℝ) 1) := by
    refine (PaperLib.MeasureTheory.volume_eq_of_subset_union_null Set.inter_subset_left
      (fun x hx ↦ ?_) (measure_singleton (1 : ℝ))).symm
    by_cases hx1 : x = 1
    · exact Or.inr hx1
    · left
      refine ⟨hx, hx.2.1, lt_of_le_of_ne (by linarith [hx.2.2]) hx1⟩
  have hT_eq : volume (s ∩ Set.Ico (0 : ℝ) 1) =
      volume ((s ∩ Set.Ico (0 : ℝ) 1) ∩ Set.Ioo (0 : ℝ) 1) := by
    refine (PaperLib.MeasureTheory.volume_eq_of_subset_union_null Set.inter_subset_left
      (fun x hx ↦ ?_) (measure_singleton (0 : ℝ))).symm
    by_cases hx0 : x = 0
    · exact Or.inr hx0
    · left
      exact ⟨hx, lt_of_le_of_ne hx.2.1 (Ne.symm hx0), hx.2.2⟩
  rw [hS_eq, hIoo, ← hT_eq]

private def torusToUnitCube {d : ℕ} (z : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun i ↦ torusToUnitCubeCoord (z i)

private lemma torusToUnitCube_mem_unitCube {d : ℕ} (z : UnitAddTorus (Fin d)) :
    torusToUnitCube z ∈ unitCube d := by
  rw [mem_unitCube_iff]
  intro i
  have hmem := (AddCircle.measurableEquivIco (1 : ℝ) 0 (z i)).2
  dsimp only [torusToUnitCube, torusToUnitCubeCoord]
  exact ⟨hmem.1, by simpa using hmem.2⟩

private lemma torusMk_torusToUnitCube {d : ℕ} (z : UnitAddTorus (Fin d)) :
    UnitAddTorus.torusMk (torusToUnitCube z) = z := by
  ext i
  exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ)) (y := z i)

private lemma torusToUnitCube_torusMk {d : ℕ} (x : Fin d → ℝ) :
    torusToUnitCube (UnitAddTorus.torusMk x) = fractVec x := by
  ext i
  rw [← torusMk_fractVec x, torusToUnitCube, UnitAddTorus.torusMk_apply]
  exact torusToUnitCubeCoord_coe_of_mem (mem_unitCube_iff.mp (fractVec_mem_unitCube x) i)

private lemma torusToUnitCube_torusMk_of_mem {d : ℕ} {x : Fin d → ℝ} (hx : x ∈ unitCube d) :
    torusToUnitCube (UnitAddTorus.torusMk x) = x := by
  rw [torusToUnitCube_torusMk, fractVec_eq_self_of_mem_unitCube hx]

private lemma measurePreserving_torusToUnitCube {d : ℕ} :
    MeasurePreserving (torusToUnitCube (d := d)) volume (volume.restrict (unitCube d)) := by
  have hpi : MeasurePreserving (torusToUnitCube (d := d))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ ↦ measurePreserving_torusToUnitCubeCoord
  rw [← volume_pi, ← Measure.restrict_pi_pi, ← volume_pi, ← unitCube_def] at hpi
  exact hpi

/-- `UnitAddTorus.torusMk` is injective on `unitCube d`. -/
theorem injOn_torusMk_unitCube (d : ℕ) :
    Set.InjOn (UnitAddTorus.torusMk (d := Fin d)) (unitCube d) := by
  intro x hx y hy hxy
  rw [← fractVec_eq_fractVec_iff_torusMk_eq, fractVec_eq_self_of_mem_unitCube hx,
    fractVec_eq_self_of_mem_unitCube hy] at hxy
  exact hxy

/-- `UnitAddTorus.torusMk` maps `unitCube d` onto all of `UnitAddTorus (Fin d)`. -/
theorem image_torusMk_unitCube (d : ℕ) :
    UnitAddTorus.torusMk '' (unitCube d) = Set.univ := by
  ext z
  simp only [Set.mem_image, Set.mem_univ, iff_true]
  exact ⟨torusToUnitCube z, torusToUnitCube_mem_unitCube z, torusMk_torusToUnitCube z⟩

/-- For any `B ⊆ unitCube d`, `torusMk x ∈ torusMk '' B` if and only if `fractVec x ∈ B`. -/
theorem torusMk_mem_image_iff_of_subset_unitCube {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ⊆ unitCube d) (x : Fin d → ℝ) :
    UnitAddTorus.torusMk x ∈ UnitAddTorus.torusMk '' B ↔ fractVec x ∈ B := by
  constructor
  · rintro ⟨y, hyB, hyx⟩
    rw [← torusMk_fractVec x] at hyx
    rwa [injOn_torusMk_unitCube d (hB hyB) (fractVec_mem_unitCube x) hyx] at hyB
  · intro hxB
    exact ⟨fractVec x, hxB, torusMk_fractVec x⟩

private lemma image_torusMk_eq_preimage_torusToUnitCube {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ⊆ unitCube d) :
    UnitAddTorus.torusMk '' B = torusToUnitCube ⁻¹' B := by
  ext z
  constructor
  · rintro ⟨x, hxB, rfl⟩
    rw [Set.mem_preimage, torusToUnitCube_torusMk_of_mem (hB hxB)]
    exact hxB
  · intro hz
    exact ⟨torusToUnitCube z, hz, torusMk_torusToUnitCube z⟩

/-- If `B ⊆ unitCube d` is Borel measurable, then `UnitAddTorus.torusMk '' B` is Borel measurable
in `UnitAddTorus (Fin d)`. -/
theorem measurableSet_torusMk_image {d : ℕ} {B : Set (Fin d → ℝ)} (hB : B ⊆ unitCube d)
    (hm : MeasurableSet B) : MeasurableSet (UnitAddTorus.torusMk '' B) := by
  rw [image_torusMk_eq_preimage_torusToUnitCube hB]
  exact measurePreserving_torusToUnitCube.measurable hm

/-- For any `NullMeasurableSet` `B ⊆ unitCube d`, `UnitAddTorus.torusMk '' B` has the same Haar
measure on `UnitAddTorus (Fin d)` as the Lebesgue measure of `B`. -/
theorem volume_torusMk_image {d : ℕ} {B : Set (Fin d → ℝ)} (hB : B ⊆ unitCube d)
    (hm : NullMeasurableSet B volume) :
    (volume : Measure (UnitAddTorus (Fin d))) (UnitAddTorus.torusMk '' B) = volume B := by
  rw [image_torusMk_eq_preimage_torusToUnitCube hB]
  have hm_res : NullMeasurableSet B (volume.restrict (unitCube d)) :=
    hm.mono_ac Measure.restrict_le_self.absolutelyContinuous
  have hmap : Measure.map (torusToUnitCube (d := d)) volume = volume.restrict (unitCube d) :=
    measurePreserving_torusToUnitCube.map_eq
  rw [← Measure.map_apply₀ measurePreserving_torusToUnitCube.measurable.aemeasurable
      (hmap.symm ▸ hm_res), hmap, Measure.restrict_apply' (measurableSet_unitCube d),
    Set.inter_eq_left.mpr hB]

/-- Real-valued version of `volume_torusMk_image`. -/
theorem volume_real_torusMk_image {d : ℕ} {B : Set (Fin d → ℝ)} (hB : B ⊆ unitCube d)
    (hm : NullMeasurableSet B volume) :
    (volume : Measure (UnitAddTorus (Fin d))).real (UnitAddTorus.torusMk '' B) =
      volume.real B := by
  simp only [Measure.real, volume_torusMk_image hB hm]

/-- The Haar volume of the entire unit torus `UnitAddTorus (Fin d)` equals `1`. -/
theorem volume_univ_unitAddTorus (d : ℕ) :
    (volume : Measure (UnitAddTorus (Fin d))) Set.univ = 1 := by
  rw [← image_torusMk_unitCube d,
    volume_torusMk_image Set.Subset.rfl (measurableSet_unitCube d).nullMeasurableSet,
    volume_unitCube d]

end TorusUnitCubeMeasure

/-! ### Multi-dimensional Weyl equidistribution for Jordan measurable sets -/

section WeylJordanMeasurable

private lemma eventually_sub_lt_cesaro_indicator_of_isJordanMeasurable {d : ℕ} {α : Fin d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) {B : Set (Fin d → ℝ)} (hB : IsJordanMeasurable B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℕ in Filter.atTop,
      volume.real B - ε <
        (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L,
          B.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) := by
  let U : Set (UnitAddTorus (Fin d)) := UnitAddTorus.torusMk '' (interior B)
  have hU_open : IsOpen U :=
    UnitAddTorus.isOpenQuotientMap_torusMk.isOpenMap (interior B) isOpen_interior
  have hint_sub : interior B ⊆ unitCube d := interior_subset.trans hB.subset_unitCube
  have hvolU : (volume : Measure (UnitAddTorus (Fin d))).real U = volume.real B := by
    rw [volume_real_torusMk_image hint_sub isOpen_interior.measurableSet.nullMeasurableSet]
    exact PaperLib.MeasureTheory.volume_real_interior_eq_of_frontier_zero hB.volume_frontier
  have hpt_le : ∀ ℓ : ℕ,
      U.indicator (1 : UnitAddTorus (Fin d) → ℝ) (UnitAddTorus.torusMk ((ℓ : ℝ) • α)) ≤
        B.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) := by
    intro ℓ
    by_cases hx : fractVec ((ℓ : ℝ) • α) ∈ interior B
    · have hUmem : UnitAddTorus.torusMk ((ℓ : ℝ) • α) ∈ U :=
        (torusMk_mem_image_iff_of_subset_unitCube hint_sub _).mpr hx
      simp [hUmem, interior_subset hx]
    · have hUnot : UnitAddTorus.torusMk ((ℓ : ℝ) • α) ∉ U := by
        rwa [torusMk_mem_image_iff_of_subset_unitCube hint_sub]
      simp only [Set.indicator_of_notMem hUnot]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  by_cases hU_univ : U = Set.univ
  · have hvolB1 : volume.real B = 1 := by
      rw [← hvolU, hU_univ, Measure.real, volume_univ_unitAddTorus, ENNReal.toReal_one]
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsum1 : ∀ ℓ : ℕ, B.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) = 1 := by
      intro ℓ
      have hmem : UnitAddTorus.torusMk ((ℓ : ℝ) • α) ∈ U := by rw [hU_univ]; trivial
      have hle := hpt_le ℓ
      simp only [Set.indicator_of_mem hmem, Pi.one_apply] at hle
      have hge : B.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) ≤ 1 := by
        by_cases hb : fractVec ((ℓ : ℝ) • α) ∈ B <;> simp [hb]
      linarith
    simp_rw [hsum1]
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hL0, hvolB1]
    linarith
  · have hUc : Uᶜ.Nonempty := Set.nonempty_compl.mpr hU_univ
    let g : ℕ → C(UnitAddTorus (Fin d), ℝ) := fun k ↦
      ⟨fun y ↦ min 1 ((k : ℝ) * Metric.infDist y Uᶜ), by fun_prop⟩
    have hg_nonneg : ∀ (k : ℕ) (y : UnitAddTorus (Fin d)), 0 ≤ g k y := fun k y ↦
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg)
    have hg_le_ind : ∀ (k : ℕ) (y : UnitAddTorus (Fin d)),
        g k y ≤ U.indicator (1 : UnitAddTorus (Fin d) → ℝ) y := by
      intro k y
      by_cases hy : y ∈ U
      · simp only [Set.indicator_of_mem hy, Pi.one_apply]
        exact min_le_left _ _
      · have hyc : y ∈ Uᶜ := hy
        simp only [g, ContinuousMap.coe_mk, Metric.infDist_zero_of_mem hyc, mul_zero,
          min_eq_right zero_le_one, Set.indicator_of_notMem hy, le_refl]
    have hg_lim : ∀ y : UnitAddTorus (Fin d),
        Filter.Tendsto (fun k : ℕ ↦ g k y) Filter.atTop
          (nhds (U.indicator (1 : UnitAddTorus (Fin d) → ℝ) y)) := by
      intro y
      by_cases hy : y ∈ U
      · have hpos : 0 < Metric.infDist y Uᶜ :=
          (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun hyc ↦ hyc hy)
        obtain ⟨K, hK⟩ := exists_nat_ge (1 / Metric.infDist y Uᶜ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop K] with k hk
        have hkK : (1 / Metric.infDist y Uᶜ) ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
        have h1le : 1 ≤ (k : ℝ) * Metric.infDist y Uᶜ := by
          calc (1 : ℝ) = (1 / Metric.infDist y Uᶜ) * Metric.infDist y Uᶜ := by
                field_simp [hpos.ne']
            _ ≤ (k : ℝ) * Metric.infDist y Uᶜ := mul_le_mul_of_nonneg_right hkK hpos.le
        simp only [g, ContinuousMap.coe_mk, Set.indicator_of_mem hy, Pi.one_apply]
        exact (min_eq_left h1le).symm
      · refine tendsto_const_nhds.congr fun k ↦ ?_
        have hyc : y ∈ Uᶜ := hy
        simp only [g, ContinuousMap.coe_mk, Metric.infDist_zero_of_mem hyc, mul_zero,
          min_eq_right zero_le_one, Set.indicator_of_notMem hy]
    have hfin_univ : (volume : Measure (UnitAddTorus (Fin d))) Set.univ ≠ ⊤ := by
      rw [volume_univ_unitAddTorus]
      exact ENNReal.one_ne_top
    have hdct : Filter.Tendsto (fun k : ℕ ↦ ∫ y : UnitAddTorus (Fin d), g k y)
        Filter.atTop (nhds (volume.real B)) := by
      rw [← hvolU, ← integral_indicator_one hU_open.measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ (g k).continuous.aestronglyMeasurable)
        (integrable_const_iff.mpr (Or.inr ⟨lt_top_iff_ne_top.mpr hfin_univ⟩))
        (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
        (Filter.Eventually.of_forall hg_lim)
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg k y)]
      exact min_le_left _ _
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hdct (ε / 2) (half_pos hε)
    have hgk_int : volume.real B - ε / 2 < ∫ y : UnitAddTorus (Fin d), g k y := by
      have hk' := hk k le_rfl
      rw [Real.dist_eq, abs_lt] at hk'
      linarith
    have hces := tendsto_cesaro_Icc_torusMk_smul_real hα (g k)
    have hev := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hces (ε / 2) (half_pos hε))
    filter_upwards [hev, Filter.eventually_ge_atTop 1] with L hL _
    rw [Real.dist_eq, abs_lt] at hL
    have hsum_le :
        (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L, g k (UnitAddTorus.torusMk ((ℓ : ℝ) • α)) ≤
          (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L,
            B.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ℓ _ ↦ ?_) (by positivity)
      exact (hg_le_ind k (UnitAddTorus.torusMk ((ℓ : ℝ) • α))).trans (hpt_le ℓ)
    linarith

/-- **Multi-dimensional Weyl equidistribution on `[0, 1)^d` for Jordan measurable sets**: if
`α : Fin d → ℝ` is non-resonant modulo `ℤ^d` and `A ⊆ unitCube d` is Jordan measurable, then the
Cesàro frequencies of `fractVec ((ℓ : ℝ) • α) ∈ A` for `1 ≤ ℓ ≤ L` converge to `volume.real A`. -/
theorem tendsto_cesaro_indicator_of_isJordanMeasurable {d : ℕ} {α : Fin d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto
      (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L,
        A.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)))
      Filter.atTop (nhds (volume.real A)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcomp : IsJordanMeasurable (unitCube d \ A) := (isJordanMeasurable_unitCube d).sdiff hA
  have hvol_comp : volume.real (unitCube d \ A) = 1 - volume.real A := by
    have hfinU : volume (unitCube d) ≠ ⊤ := by
      rw [volume_unitCube]
      exact ENNReal.one_ne_top
    have hsub1 : unitCube d \ A ⊆ unitCube d \ interior A :=
      Set.sdiff_subset_sdiff_right interior_subset
    have hsub2 : unitCube d \ interior A ⊆ (unitCube d \ A) ∪ frontier A := by
      rintro x ⟨hxU, hxint⟩
      by_cases hxA : x ∈ A
      · exact Or.inr ⟨subset_closure hxA, hxint⟩
      · exact Or.inl ⟨hxU, hxA⟩
    rw [PaperLib.MeasureTheory.volume_real_eq_of_subset_union_null hsub1 hsub2 hA.volume_frontier,
      measureReal_sdiff (interior_subset.trans hA.subset_unitCube) isOpen_interior.measurableSet
        hfinU,
      volume_real_unitCube,
      PaperLib.MeasureTheory.volume_real_interior_eq_of_frontier_zero hA.volume_frontier]
  have hlow := eventually_sub_lt_cesaro_indicator_of_isJordanMeasurable hα hA hε
  have hup := eventually_sub_lt_cesaro_indicator_of_isJordanMeasurable hα hcomp hε
  rw [← Filter.eventually_atTop]
  filter_upwards [hlow, hup, Filter.eventually_ge_atTop 1] with L hL_low hL_up hL1
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpt_sum : ∀ ℓ : ℕ,
      A.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) +
        (unitCube d \ A).indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) = 1 := by
    intro ℓ
    by_cases hmem : fractVec ((ℓ : ℝ) • α) ∈ A
    · have hnot : fractVec ((ℓ : ℝ) • α) ∉ unitCube d \ A := fun h ↦ h.2 hmem
      simp [hmem, hnot]
    · have hmem' : fractVec ((ℓ : ℝ) • α) ∈ unitCube d \ A :=
        ⟨fractVec_mem_unitCube _, hmem⟩
      simp [hmem, hmem']
  have havg_sum :
      (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L,
          A.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) +
        (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L,
          (unitCube d \ A).indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) = 1 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hpt_sum]
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hL0
  rw [hvol_comp] at hL_up
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `Set.ncard` formulation of multi-dimensional Weyl equidistribution on `unitCube d` for Jordan
measurable sets. -/
theorem tendsto_ncard_fractVec_mem_div_of_isJordanMeasurable {d : ℕ} {α : Fin d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto
      (fun L : ℕ ↦
        ({ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ L ∧ fractVec ((ℓ : ℝ) • α) ∈ A}.ncard : ℝ) / (L : ℝ))
      Filter.atTop (nhds (volume.real A)) := by
  refine (tendsto_cesaro_indicator_of_isJordanMeasurable hα hA).congr fun L ↦ ?_
  classical
  have hset : {ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ L ∧ fractVec ((ℓ : ℝ) • α) ∈ A} =
      (((Finset.Icc 1 L).filter fun ℓ : ℕ ↦ fractVec ((ℓ : ℝ) • α) ∈ A : Finset ℕ) : Set ℕ) := by
    ext ℓ
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hmem : fractVec ((ℓ : ℝ) • α) ∈ A <;> simp [hmem]

/-- `Finset.filter` cardinality formulation of multi-dimensional Weyl equidistribution on
`unitCube d` for Jordan measurable sets. -/
theorem tendsto_card_filter_fractVec_mem_div_of_isJordanMeasurable {d : ℕ} {α : Fin d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A)
    [DecidablePred fun ℓ : ℕ ↦ fractVec ((ℓ : ℝ) • α) ∈ A] :
    Filter.Tendsto
      (fun L : ℕ ↦
        (((Finset.Icc 1 L).filter (fun ℓ : ℕ ↦ fractVec ((ℓ : ℝ) • α) ∈ A)).card : ℝ) /
          (L : ℝ))
      Filter.atTop (nhds (volume.real A)) := by
  refine (tendsto_ncard_fractVec_mem_div_of_isJordanMeasurable hα hA).congr fun L ↦ ?_
  have hset : {ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ L ∧ fractVec ((ℓ : ℝ) • α) ∈ A} =
      (((Finset.Icc 1 L).filter (fun ℓ : ℕ ↦ fractVec ((ℓ : ℝ) • α) ∈ A) : Finset ℕ) :
        Set ℕ) := by
    ext ℓ
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

/-- Specialization of `tendsto_cesaro_indicator_of_isJordanMeasurable` to non-singular
frequencies `α ∈ NonSingularFreq d`. -/
theorem tendsto_cesaro_indicator_of_mem_nonSingularFreq {d : ℕ} {α : Fin d → ℝ}
    (hα : α ∈ NonSingularFreq d) {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto
      (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ ℓ ∈ Finset.Icc 1 L,
        A.indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)))
      Filter.atTop (nhds (volume.real A)) :=
  tendsto_cesaro_indicator_of_isJordanMeasurable (isNonResonantModZ_of_mem_nonSingularFreq hα) hA

end WeylJordanMeasurable

/-! ### Subcubes, pullback sets, and congruence counting `D_r(A, N)` -/

section SubCubeAndDivCount

/-- The scaled half-open subcube `Q_{r,c} = ∏ i, [c i / r, (c i + 1) / r)`.
For meaningful division, use with `1 ≤ r`. -/
def subCube {d : ℕ} (r : ℕ) (c : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Set.Ico ((c i : ℝ) / (r : ℝ)) (((c i : ℝ) + 1) / (r : ℝ))

/-- Unfolding lemma for `subCube`. -/
lemma subCube_def {d : ℕ} (r : ℕ) (c : Fin d → ℤ) :
    subCube r c =
      Set.univ.pi fun i ↦ Set.Ico ((c i : ℝ) / (r : ℝ)) (((c i : ℝ) + 1) / (r : ℝ)) :=
  rfl

/-- Coordinatewise membership characterization for `subCube`. -/
@[simp, grind =]
lemma mem_subCube_iff {d : ℕ} {r : ℕ} {c : Fin d → ℤ} {y : Fin d → ℝ} :
    y ∈ subCube r c ↔
      ∀ i : Fin d, (c i : ℝ) / (r : ℝ) ≤ y i ∧ y i < ((c i : ℝ) + 1) / (r : ℝ) := by
  simp [subCube_def]

/-- `subCube r c` coincides definitionally with `PaperLib.MeasureTheory.scaledCube r c`. -/
lemma subCube_eq_scaledCube {d : ℕ} (r : ℕ) (c : Fin d → ℤ) :
    subCube r c = PaperLib.MeasureTheory.scaledCube r c :=
  rfl

/-- If `1 ≤ r` and `0 ≤ c i < r` for every coordinate `i`, then `subCube r c ⊆ unitCube d`. -/
lemma subCube_subset_unitCube {d : ℕ} {r : ℕ} (hr : 1 ≤ r) {c : Fin d → ℤ}
    (hc : ∀ i : Fin d, 0 ≤ c i ∧ c i < (r : ℤ)) : subCube r c ⊆ unitCube d := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  intro y hy
  rw [mem_subCube_iff] at hy
  rw [mem_unitCube_iff]
  intro i
  obtain ⟨hy1, hy2⟩ := hy i
  obtain ⟨hc0, hcr⟩ := hc i
  have hc0R : (0 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast hc0
  have hc1R : (c i : ℝ) + 1 ≤ (r : ℝ) := by
    exact_mod_cast (by omega : c i + 1 ≤ (r : ℤ))
  exact ⟨le_trans (div_nonneg hc0R hrpos.le) hy1,
    lt_of_lt_of_le hy2 (by rw [div_le_one hrpos]; exact hc1R)⟩

/-- The congruence-restricted pullback set
`A_{r,b} = {y ∈ Q_{r, c} : (r * y_1 - c_1, …, r * y_d - c_d) ∈ A}` with `c_i = b_i mod r`.
For meaningful reduction, use with `1 ≤ r`. -/
def pullbackSet {d : ℕ} (r : ℕ) (b : Fin d → ℤ) (A : Set (Fin d → ℝ)) : Set (Fin d → ℝ) :=
  {y ∈ subCube r (fun i ↦ b i % (r : ℤ)) |
    (fun i ↦ (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ)) ∈ A}

/-- Unfolding lemma for `pullbackSet`. -/
lemma pullbackSet_def {d : ℕ} (r : ℕ) (b : Fin d → ℤ) (A : Set (Fin d → ℝ)) :
    pullbackSet r b A =
      {y ∈ subCube r (fun i ↦ b i % (r : ℤ)) |
        (fun i ↦ (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ)) ∈ A} :=
  rfl

/-- Membership characterization for `pullbackSet`. -/
@[simp, grind =]
lemma mem_pullbackSet_iff {d : ℕ} {r : ℕ} {b : Fin d → ℤ} {A : Set (Fin d → ℝ)}
    {y : Fin d → ℝ} :
    y ∈ pullbackSet r b A ↔
      y ∈ subCube r (fun i ↦ b i % (r : ℤ)) ∧
        (fun i ↦ (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ)) ∈ A :=
  Iff.rfl

/-- For `1 ≤ r`, `pullbackSet r b A` is contained in `unitCube d`. -/
lemma pullbackSet_subset_unitCube {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ)
    (A : Set (Fin d → ℝ)) : pullbackSet r b A ⊆ unitCube d := by
  have hrZ : (0 : ℤ) < (r : ℤ) := Int.natCast_pos.mpr hr
  refine Set.sep_subset _ _ |>.trans (subCube_subset_unitCube hr fun i ↦ ?_)
  exact ⟨Int.emod_nonneg _ hrZ.ne', Int.emod_lt_of_pos _ hrZ⟩

private def affinePullbackHomeomorph {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ) :
    (Fin d → ℝ) ≃ₜ (Fin d → ℝ) where
  toFun y := (r : ℝ) • y - fun i ↦ ((b i % (r : ℤ) : ℤ) : ℝ)
  invFun x := (r : ℝ)⁻¹ • (x + fun i ↦ ((b i % (r : ℤ) : ℤ) : ℝ))
  left_inv y := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext i
    simp [hr0]
  right_inv x := by
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    ext i
    simp [hr0]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma affinePullbackHomeomorph_apply {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ)
    (y : Fin d → ℝ) (i : Fin d) :
    affinePullbackHomeomorph hr b y i = (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ) :=
  rfl

private lemma volume_preimage_affinePullbackHomeomorph {d : ℕ} {r : ℕ} (hr : 1 ≤ r)
    (b : Fin d → ℤ) (S : Set (Fin d → ℝ)) :
    volume (affinePullbackHomeomorph hr b ⁻¹' S) = ENNReal.ofReal (((r : ℝ) ^ d)⁻¹) * volume S := by
  let cR : Fin d → ℝ := fun i ↦ ((b i % (r : ℤ) : ℤ) : ℝ)
  have hpre : affinePullbackHomeomorph hr b ⁻¹' S =
      ((r : ℝ) • ·) ⁻¹' ((fun x ↦ x + (-cR)) ⁻¹' S) := by
    ext y
    simp [affinePullbackHomeomorph, cR, sub_eq_add_neg]
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [hpre, Measure.addHaar_preimage_smul volume hrpos.ne',
    measure_preimage_add_right volume (-cR) S, Module.finrank_fin_fun ℝ,
    abs_of_pos (inv_pos.mpr (pow_pos hrpos d))]

/-- When `1 ≤ r` and `A ⊆ unitCube d`, `pullbackSet r b A` is the full affine preimage of `A`
under `y ↦ r • y - (b mod r)`. -/
lemma pullbackSet_eq_preimage {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ) {A : Set (Fin d → ℝ)}
    (hA : A ⊆ unitCube d) :
    pullbackSet r b A =
      (fun y : Fin d → ℝ ↦ (fun i ↦ (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ))) ⁻¹' A := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  ext y
  rw [mem_pullbackSet_iff, Set.mem_preimage]
  refine ⟨fun h ↦ h.2, fun hyA ↦ ⟨?_, hyA⟩⟩
  have hyCube := mem_unitCube_iff.mp (hA hyA)
  rw [mem_subCube_iff]
  intro i
  obtain ⟨h0, h1⟩ := hyCube i
  refine ⟨(div_le_iff₀ hrpos).mpr ?_, (lt_div_iff₀ hrpos).mpr ?_⟩
  · linarith
  · linarith

/-- If `1 ≤ r` and `A` is Jordan measurable, then `pullbackSet r b A` is Jordan measurable. -/
theorem isJordanMeasurable_pullbackSet {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    IsJordanMeasurable (pullbackSet r b A) := by
  refine ⟨pullbackSet_subset_unitCube hr b A, ?_⟩
  have hfn : ⇑(affinePullbackHomeomorph hr b) =
      fun y i ↦ (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ) := by
    ext y i
    rfl
  have hpre : pullbackSet r b A = affinePullbackHomeomorph hr b ⁻¹' A := by
    rw [hfn]
    exact pullbackSet_eq_preimage hr b hA.subset_unitCube
  rw [hpre, ← (affinePullbackHomeomorph hr b).preimage_frontier,
    volume_preimage_affinePullbackHomeomorph hr b (frontier A), hA.volume_frontier, mul_zero]

/-- If `1 ≤ r` and `A ⊆ unitCube d`, then `volume (pullbackSet r b A) = r ^ (-d) * volume A`. -/
theorem volume_pullbackSet {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ) {A : Set (Fin d → ℝ)}
    (hA : A ⊆ unitCube d) :
    volume (pullbackSet r b A) = ENNReal.ofReal (((r : ℝ) ^ d)⁻¹) * volume A := by
  have hfn : ⇑(affinePullbackHomeomorph hr b) =
      fun y i ↦ (r : ℝ) * y i - ((b i % (r : ℤ) : ℤ) : ℝ) := by
    ext y i
    rfl
  have hpre : pullbackSet r b A = affinePullbackHomeomorph hr b ⁻¹' A := by
    rw [hfn]
    exact pullbackSet_eq_preimage hr b hA
  rw [hpre, volume_preimage_affinePullbackHomeomorph hr b A]

/-- If `1 ≤ r` and `A ⊆ unitCube d`, then `volume.real (pullbackSet r b A) = volume.real A / r ^ d`.
-/
theorem volume_real_pullbackSet {d : ℕ} {r : ℕ} (hr : 1 ≤ r) (b : Fin d → ℤ) {A : Set (Fin d → ℝ)}
    (hA : A ⊆ unitCube d) :
    volume.real (pullbackSet r b A) = volume.real A / (r : ℝ) ^ d := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [Measure.real, volume_pullbackSet hr b hA, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← Measure.real, inv_mul_eq_div]

/-- The congruence-restricted orbit count
`D_r(A, N) = #{ 1 ≤ n ≤ N : r ∣ gcd(n, ⌊n α_1⌋ - b_1, …, ⌊n α_d⌋ - b_d), {n α} ∈ A }`.
For meaningful reduction, use with `1 ≤ r`. -/
def divCount {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (r : ℕ) (A : Set (Fin d → ℝ))
    (N : ℕ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧
    fractVec ((n : ℝ) • α) ∈ A}.ncard

/-- Unfolding lemma for `divCount`. -/
lemma divCount_def {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (r : ℕ) (A : Set (Fin d → ℝ))
    (N : ℕ) :
    divCount α b r A N =
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧
        fractVec ((n : ℝ) • α) ∈ A}.ncard :=
  rfl

/-- `Finset.filter` cardinality characterization of `divCount`. -/
lemma divCount_eq_card_filter {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) (r : ℕ)
    (A : Set (Fin d → ℝ)) (N : ℕ)
    [DecidablePred fun n ↦ r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧
      fractVec ((n : ℝ) • α) ∈ A] :
    divCount α b r A N =
      ((Finset.Icc 1 N).filter fun n ↦
        r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧ fractVec ((n : ℝ) • α) ∈ A).card := by
  rw [divCount_def]
  have hset :
      {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧
          fractVec ((n : ℝ) • α) ∈ A} =
        (((Finset.Icc 1 N).filter fun n ↦
          r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧
            fractVec ((n : ℝ) • α) ∈ A : Finset ℕ) : Set ℕ) := by
    ext n
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset]

private lemma mul_mul_split_floor_fract (r ℓ : ℕ) (x : ℝ) :
    ((r * ℓ : ℕ) : ℝ) * x =
      (((r : ℤ) * ⌊(ℓ : ℝ) * x⌋ : ℤ) : ℝ) + (r : ℝ) * Int.fract ((ℓ : ℝ) * x) := by
  have hfl : (ℓ : ℝ) * x = (⌊(ℓ : ℝ) * x⌋ : ℝ) + Int.fract ((ℓ : ℝ) * x) :=
    (Int.floor_add_fract ((ℓ : ℝ) * x)).symm
  push_cast
  calc (r : ℝ) * (ℓ : ℝ) * x = (r : ℝ) * ((ℓ : ℝ) * x) := by ring
    _ = (r : ℝ) * ((⌊(ℓ : ℝ) * x⌋ : ℝ) + Int.fract ((ℓ : ℝ) * x)) :=
        congrArg ((r : ℝ) * ·) hfl
    _ = (r : ℝ) * (⌊(ℓ : ℝ) * x⌋ : ℝ) + (r : ℝ) * Int.fract ((ℓ : ℝ) * x) := by ring

private lemma floor_mul_mul_eq {r ℓ : ℕ} (x : ℝ) :
    ⌊((r * ℓ : ℕ) : ℝ) * x⌋ = (r : ℤ) * ⌊(ℓ : ℝ) * x⌋ + ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ := by
  rw [mul_mul_split_floor_fract, Int.floor_intCast_add]

private lemma dvd_floor_sub_iff_mem_Ico {r ℓ : ℕ} (hr : 1 ≤ r) (x : ℝ) (bi : ℤ) :
    (r : ℤ) ∣ ⌊((r * ℓ : ℕ) : ℝ) * x⌋ - bi ↔
      ((bi % (r : ℤ) : ℤ) : ℝ) / (r : ℝ) ≤ Int.fract ((ℓ : ℝ) * x) ∧
        Int.fract ((ℓ : ℝ) * x) < (((bi % (r : ℤ) : ℤ) : ℝ) + 1) / (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hsub : ⌊((r * ℓ : ℕ) : ℝ) * x⌋ - bi =
      (r : ℤ) * ⌊(ℓ : ℝ) * x⌋ + (⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ - bi) := by
    rw [floor_mul_mul_eq]
    ring
  rw [hsub, dvd_add_right (dvd_mul_right (r : ℤ) _)]
  have hbounds : 0 ≤ ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ ∧
      ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ < (r : ℤ) := by
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg hrpos.le (Int.fract_nonneg _)),
      Int.floor_lt.mpr ?_⟩
    simpa [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one ((ℓ : ℝ) * x)) hrpos
  have hdvd_eq :
      (r : ℤ) ∣ ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ - bi ↔
        ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ = bi % (r : ℤ) := by
    constructor
    · intro hdvd
      have hmod' : ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ % (r : ℤ) = bi % (r : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
      rwa [Int.emod_eq_of_lt hbounds.1 hbounds.2] at hmod'
    · intro heq
      rw [heq]
      refine ⟨-(bi / (r : ℤ)), ?_⟩
      have hdm := Int.emod_add_mul_ediv bi (r : ℤ)
      linarith
  rw [hdvd_eq, Int.floor_eq_iff, ← div_le_iff₀' hrpos, ← lt_div_iff₀' hrpos]

private lemma fract_mul_mul_eq_of_dvd {r ℓ : ℕ} (hr : 1 ≤ r) (x : ℝ) (bi : ℤ)
    (hdvd : (r : ℤ) ∣ ⌊((r * ℓ : ℕ) : ℝ) * x⌋ - bi) :
    Int.fract (((r * ℓ : ℕ) : ℝ) * x) =
      (r : ℝ) * Int.fract ((ℓ : ℝ) * x) - ((bi % (r : ℤ) : ℤ) : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hIco := (dvd_floor_sub_iff_mem_Ico hr x bi).mp hdvd
  have hfl_eq : ⌊(r : ℝ) * Int.fract ((ℓ : ℝ) * x)⌋ = bi % (r : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨(div_le_iff₀' hrpos).mp hIco.1, (lt_div_iff₀' hrpos).mp hIco.2⟩
  rw [mul_mul_split_floor_fract, Int.fract_intCast_add, Int.fract, hfl_eq]

/-- Counting reduction for `divCount`: when `1 ≤ r`,
`D_r(A, N) = #{ 1 ≤ ℓ ≤ ⌊N / r⌋ : {ℓ α} ∈ A_{r, b} }`. -/
theorem divCount_eq_ncard_pullbackSet {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) {r : ℕ}
    (hr : 1 ≤ r) (A : Set (Fin d → ℝ)) (N : ℕ) :
    divCount α b r A N =
      {ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ N / r ∧ fractVec ((ℓ : ℝ) • α) ∈ pullbackSet r b A}.ncard := by
  let S : Set ℕ := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ r ∣ gcdVec n (fun i ↦ ⌊(n : ℝ) * α i⌋ - b i) ∧
    fractVec ((n : ℝ) • α) ∈ A}
  let T : Set ℕ := {ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ N / r ∧ fractVec ((ℓ : ℝ) • α) ∈ pullbackSet r b A}
  change S.ncard = T.ncard
  symm
  refine Set.ncard_congr (fun ℓ _ ↦ r * ℓ) ?_ ?_ ?_
  · intro ℓ hℓ
    obtain ⟨h1, hN, hpb⟩ := hℓ
    rw [mem_pullbackSet_iff, mem_subCube_iff] at hpb
    have hcoord : ∀ i : Fin d, (r : ℤ) ∣ ⌊((r * ℓ : ℕ) : ℝ) * α i⌋ - b i := fun i ↦ by
      refine (dvd_floor_sub_iff_mem_Ico hr (α i) (b i)).mpr ?_
      simpa [fractVec_apply, Pi.smul_apply, smul_eq_mul] using hpb.1 i
    have hfr : fractVec (((r * ℓ : ℕ) : ℝ) • α) =
        fun i ↦ (r : ℝ) * fractVec ((ℓ : ℝ) • α) i - ((b i % (r : ℤ) : ℤ) : ℝ) := by
      ext i
      simpa [fractVec_apply, Pi.smul_apply, smul_eq_mul] using
        fract_mul_mul_eq_of_dvd hr (α i) (b i) (hcoord i)
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact Nat.succ_le_of_lt (Nat.mul_pos hr h1)
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hr).mp hN
    · rw [intCast_dvd_gcdVec_iff]
      exact ⟨dvd_mul_right r ℓ, hcoord⟩
    · rw [hfr]
      exact hpb.2
  · intro ℓ₁ _ ℓ₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hr heq
  · intro n hn
    obtain ⟨hn1, hnN, hdvd, hnA⟩ := hn
    rw [intCast_dvd_gcdVec_iff] at hdvd
    obtain ⟨⟨ℓ, rfl⟩, hcoord⟩ := hdvd
    have h1 : 1 ≤ ℓ := by
      by_contra hlt
      have h0 : ℓ = 0 := by omega
      subst h0
      simp at hn1
    have hN : ℓ ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa [mul_comm] using hnN)
    have hsub : fractVec ((ℓ : ℝ) • α) ∈ subCube r (fun i ↦ b i % (r : ℤ)) := by
      rw [mem_subCube_iff]
      intro i
      simpa [fractVec_apply, Pi.smul_apply, smul_eq_mul] using
        (dvd_floor_sub_iff_mem_Ico hr (α i) (b i)).mp (hcoord i)
    have hfr : fractVec (((r * ℓ : ℕ) : ℝ) • α) =
        fun i ↦ (r : ℝ) * fractVec ((ℓ : ℝ) • α) i - ((b i % (r : ℤ) : ℤ) : ℝ) := by
      ext i
      simpa [fractVec_apply, Pi.smul_apply, smul_eq_mul] using
        fract_mul_mul_eq_of_dvd hr (α i) (b i) (hcoord i)
    refine ⟨ℓ, ⟨h1, hN, mem_pullbackSet_iff.mpr ⟨hsub, ?_⟩⟩, rfl⟩
    rwa [← hfr]

/-- Indicator-sum expression for `divCount` in terms of `pullbackSet r b A`. -/
lemma divCount_eq_sum_indicator_pullbackSet {d : ℕ} (α : Fin d → ℝ) (b : Fin d → ℤ) {r : ℕ}
    (hr : 1 ≤ r) (A : Set (Fin d → ℝ)) (N : ℕ) :
    (divCount α b r A N : ℝ) =
      ∑ ℓ ∈ Finset.Icc 1 (N / r),
        (pullbackSet r b A).indicator (1 : (Fin d → ℝ) → ℝ) (fractVec ((ℓ : ℝ) • α)) := by
  classical
  rw [divCount_eq_ncard_pullbackSet α b hr A N]
  have hset :
      {ℓ : ℕ | 1 ≤ ℓ ∧ ℓ ≤ N / r ∧ fractVec ((ℓ : ℝ) • α) ∈ pullbackSet r b A} =
        (((Finset.Icc 1 (N / r)).filter fun ℓ ↦
          fractVec ((ℓ : ℝ) • α) ∈ pullbackSet r b A : Finset ℕ) : Set ℕ) := by
    ext ℓ
    simp [Finset.mem_Icc, and_assoc]
  rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hmem : fractVec ((ℓ : ℝ) • α) ∈ pullbackSet r b A <;> simp [hmem]

private lemma tendsto_natCast_div_div_self {r : ℕ} (hr : 1 ≤ r) :
    Filter.Tendsto (fun N : ℕ ↦ ((N / r : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((r : ℝ)⁻¹)) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN₀N : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_of_max_le_left hN)
  have hdiv_eq : (r : ℝ) * ((N / r : ℕ) : ℝ) + ((N % r : ℕ) : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_add_mod N r
  have hdiff : ((N / r : ℕ) : ℝ) / (N : ℝ) - (r : ℝ)⁻¹ =
      -(((N % r : ℕ) : ℝ) / ((r : ℝ) * (N : ℝ))) := by
    have hmul : (r : ℝ) * ((N / r : ℕ) : ℝ) = (N : ℝ) - ((N % r : ℕ) : ℝ) := by linarith
    field_simp [hrpos.ne', hNpos.ne']
    linarith
  have hmod_nonneg : (0 : ℝ) ≤ ((N % r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmod_lt : ((N % r : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast Nat.mod_lt N hr
  rw [Real.dist_eq, hdiff, abs_neg, abs_of_nonneg (by positivity)]
  have hbound : ((N % r : ℕ) : ℝ) / ((r : ℝ) * (N : ℝ)) < (N : ℝ)⁻¹ := by
    rw [div_lt_iff₀ (mul_pos hrpos hNpos)]
    calc ((N % r : ℕ) : ℝ) < (r : ℝ) := hmod_lt
      _ = (N : ℝ)⁻¹ * ((r : ℝ) * (N : ℝ)) := by field_simp [hNpos.ne']
  have hN_inv : (N : ℝ)⁻¹ < ε := by
    rw [inv_eq_one_div, div_lt_iff₀ hNpos, mul_comm ε (N : ℝ)]
    calc (1 : ℝ) = (1 / ε) * ε := by field_simp
      _ < (N₀ : ℝ) * ε := mul_lt_mul_of_pos_right hN₀ hε
      _ ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hN₀N hε.le
  exact hbound.trans hN_inv

/-- **Congruence-restricted Weyl asymptotic**: for any `α` non-resonant modulo `ℤ^d`,
`b : Fin d → ℤ`, `1 ≤ r`, and Jordan measurable `A ⊆ unitCube d`,
`D_r(A, N) / N → volume.real A / r ^ (d + 1)` as `N → ∞`. -/
theorem tendsto_divCount_div {d : ℕ} {α : Fin d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) (b : Fin d → ℤ) {r : ℕ} (hr : 1 ≤ r)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto (fun N : ℕ ↦ (divCount α b r A N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (volume.real A / (r : ℝ) ^ (d + 1))) := by
  have hpb_jm : IsJordanMeasurable (pullbackSet r b A) := isJordanMeasurable_pullbackSet hr b hA
  have hweyl := tendsto_cesaro_indicator_of_isJordanMeasurable hα hpb_jm
  have hdiv_tendsto : Filter.Tendsto (fun N : ℕ ↦ N / r) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M * r, fun N hN ↦ (Nat.le_div_iff_mul_le hr).mpr hN⟩
  have hfactor2 := hweyl.comp hdiv_tendsto
  rw [volume_real_pullbackSet hr b hA.subset_unitCube] at hfactor2
  have hfactor1 := tendsto_natCast_div_div_self hr
  have hprod := hfactor1.mul hfactor2
  have hlim : (r : ℝ)⁻¹ * (volume.real A / (r : ℝ) ^ d) = volume.real A / (r : ℝ) ^ (d + 1) := by
    rw [pow_succ']
    field_simp
  rw [hlim] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop r] with N hN
  have hL1 : 1 ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by simpa using hN)
  have hL0 : ((N / r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [Function.comp_def]
  rw [divCount_eq_sum_indicator_pullbackSet α b hr A N]
  field_simp [hL0, hN0]

/-- Specialization of `tendsto_divCount_div` to non-singular frequencies `α ∈ NonSingularFreq d`.
-/
theorem tendsto_divCount_div_of_mem_nonSingularFreq {d : ℕ} {α : Fin d → ℝ}
    (hα : α ∈ NonSingularFreq d) (b : Fin d → ℤ) {r : ℕ} (hr : 1 ≤ r)
    {A : Set (Fin d → ℝ)} (hA : IsJordanMeasurable A) :
    Filter.Tendsto (fun N : ℕ ↦ (divCount α b r A N : ℝ) / (N : ℝ))
      Filter.atTop (nhds (volume.real A / (r : ℝ) ^ (d + 1))) :=
  tendsto_divCount_div (isNonResonantModZ_of_mem_nonSingularFreq hα) b hr hA

end SubCubeAndDivCount

end Papers.arxiv_2606_04371
