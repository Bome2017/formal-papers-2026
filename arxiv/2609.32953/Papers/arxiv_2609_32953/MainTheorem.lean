module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyu Cheng, Amitabh Basu, "A centerpoint
   theorem for three planar convex bodies", arXiv:2609.32953v1, https://arxiv.org/abs/2609.32953v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Papers.arxiv_2609_32953.Defs

import PaperLib.Geometry.Convex.Grunbaum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Continuity
import Papers.arxiv_2609_32953.CoveringLemma
import Papers.arxiv_2609_32953.Sharpness
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Three-Slice Centerpoint Theorem (`arXiv:2609.32953`)

This module formalizes §3 (and Theorem 1 of §1) of Hongyu Cheng and Amitabh Basu, *"A centerpoint
theorem for three planar convex bodies"* (`arXiv:2609.32953`), proving both the planar three-slice
centerpoint theorem with the sharp constant `2 / 9` and its mixed-integer centerpoint consequence
in `ℤ × ℝ²` when exactly three integer slices have positive area.

## Proof outline

1. **Outer-slice Grünbaum case**: if `|A 0| > 1 / 2` or `|A 2| > 1 / 2`, Grünbaum's centroid
   halfspace theorem (`Convex.grunbaum_halfspace_volume_nonpos`) at the barycenter of that slice
   gives halfspace depth at least `(4 / 9) * |A i| > 2 / 9`.
2. **Middle-slice open-halfspace reduction**: when `|A 0|, |A 2| ≤ 1 / 2`, assuming every point of
   `{1} × A 1` has depth `< 2 / 9`, measure continuity from above yields an open halfspace of mass
   `< 2 / 9` around each `(1, x)` for `x ∈ A 1`. Compactness extracts a finite cover whose slice-`1`
   fibers cannot be horizontal (else two full slices of mass `≥ 1 / 2` would be covered).
3. **Covering lemma + Brunn–Minkowski contradiction**: `covering_lemma` selects `H¹, H²` whose
   uncovered compact convex subsets `K i = A i \ sliceFiber (H¹ ∪ H²) i` satisfy
   `|K 0| + |K 2| > 1 / 2 + (9 / 2) * (|K 1| - 1 / 9) ^ 2` by inclusion-exclusion, so `K 0, K 2`
   have positive area, inherit `(1 / 2) • (K 0 + K 2) ⊆ K 1`, and contradict Brunn–Minkowski.
4. **Mixed-integer consequence**: convexity implies that `{z : ℤ | 0 < |sliceFiber C z|}` is
   order-connected; having cardinality `3`, it equals `{z₀, z₀ + 1, z₀ + 2}`, so translating `z₀`
   to `0` and scaling planar coordinates by `(√(mixedIntVolume C))⁻¹` reduces to Part 1.

## Main declarations

- `Papers.«arxiv-2609.32953».threeSlice_centerpoint`: Part 1 of Theorem 1 (`\label{thm:main}`).
- `Papers.«arxiv-2609.32953».threeSlice_mixedInt_centerpoint`: Part 2 of Theorem 1
  (`\label{thm:main}`).
- `Papers.«arxiv-2609.32953».threeSlice_witness`: joint non-vacuity and tightness witness at
  `ε = 1 / 6` instantiating both main theorems alongside `threeSlice_sharpness` and
  `threeSlice_mixedInt_sharpness`.

## Source correspondence

`three_slice_manuscript.tex` (`\label{sec:intro}`,
`\label{sec:proof}`, `arXiv:2609.32953`):
- `\label{thm:main}` (`threeSlice_centerpoint`, `threeSlice_mixedInt_centerpoint`).
-/

public section

open MeasureTheory Set Filter
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2609_32953

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-! ### Part 1a: Outer-slice Grünbaum case -/

/-- The barycenter of a compact convex planar set of positive area belongs to the set. -/
private lemma barycenter_mem_of_pos_volume {K : Set Plane} (hconv : Convex ℝ K)
    (hcomp : IsCompact K) (hvol : 0 < volume.real K) :
    Convex.barycenter K ∈ K := by
  by_contra hb
  obtain ⟨f, t, hlt, hgt⟩ := geometric_hahn_banach_closed_point hconv hcomp.isClosed hb
  let v : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hv_apply : ∀ x : Plane, ⟪v, x⟫ = f x := fun _ ↦ InnerProductSpace.toDual_symm_apply
  have hne : K.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvol
  obtain ⟨x₀, hx₀⟩ := hne
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : ⟪v, x₀⟫ = 0 := by simp [hv0]
    have h2 : ⟪v, Convex.barycenter K⟫ = 0 := by simp [hv0]
    rw [hv_apply] at h1 h2; linarith [hlt x₀ hx₀]
  have hemp_half : {x ∈ K | 0 ≤ ⟪v, x - Convex.barycenter K⟫} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hxK hge
    have hdiff : ⟪v, x - Convex.barycenter K⟫ = f x - f (Convex.barycenter K) := by
      rw [inner_sub_right, hv_apply, hv_apply]
    linarith [hlt x hxK]
  have hrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hgrun := Convex.grunbaum_halfspace_volume (by omega) hconv hcomp hvol hv_ne
  rw [hrank, hemp_half, measureReal_empty] at hgrun
  norm_num at hgrun; linarith

/-- If a slice `A i` has area strictly greater than `1 / 2`, its embedded barycenter has halfspace
depth at least `(4 / 9) * |A i| > 2 / 9` by Grünbaum's theorem (`§3`, p. 4, l. 183). -/
private lemma outer_slice_grunbaum (A : Fin 3 → ConvexBody Plane) (i : Fin 3)
    (hvol : 1 / 2 < volume.real (A i : Set Plane)) :
    ∃ y ∈ threeSliceSet (fun j ↦ (A j : Set Plane)),
      2 / 9 ≤ halfspaceDepth (threeSliceSet (fun j ↦ (A j : Set Plane))) y := by
  have hpos : 0 < volume.real (A i : Set Plane) := by linarith
  let b : Plane := Convex.barycenter (A i : Set Plane)
  have hb : b ∈ (A i : Set Plane) := barycenter_mem_of_pos_volume (A i).convex (A i).isCompact hpos
  refine ⟨sliceEmbed (i : ℝ) b, sliceEmbed_mem_threeSliceSet hb, ?_⟩
  rw [le_halfspaceDepth_threeSliceSet_iff]
  intro H hH hyH
  have hfin : ∀ j : Fin 3, volume (A j : Set Plane) ≠ ⊤ := fun j ↦ (A j).isCompact.measure_lt_top.ne
  have hsingle : volume.real ((A i : Set Plane) ∩ sliceFiber H (i : ℝ)) ≤
      sliceMass (fun j ↦ (A j : Set Plane)) H := by
    rw [sliceMass_eq_sum _ hfin H]
    exact Finset.single_le_sum
      (f := fun j : Fin 3 ↦ volume.real ((A j : Set Plane) ∩ sliceFiber H (j : ℝ)))
      (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ i)
  obtain ⟨w, c, _, rfl⟩ := (isClosedHalfspace_def H).mp hH
  let a : ℝ := w 0
  let u : Plane := TauCeti.euclideanHalfSpaceBoundaryProj 2 w
  have hw_eq : sliceEmbed a u = w := sliceEmbed_surj w
  have hy_in : a * (i : ℝ) + ⟪u, b⟫ ≤ c := by
    have h : ⟪sliceEmbed a u, sliceEmbed (i : ℝ) b⟫ ≤ c := by rw [hw_eq]; exact hyH
    rwa [inner_sliceEmbed] at h
  by_cases hu : u = 0
  · have hsub : (A i : Set Plane) ⊆
        (A i : Set Plane) ∩ sliceFiber {p : Space | ⟪w, p⟫ ≤ c} (i : ℝ) := by
      intro x hx; refine ⟨hx, ?_⟩
      rw [mem_sliceFiber_iff]; change ⟪w, sliceEmbed (i : ℝ) x⟫ ≤ c
      rw [← hw_eq, inner_sliceEmbed, hu, inner_zero_left]
      rw [hu, inner_zero_left] at hy_in; exact hy_in
    have hle : volume.real (A i : Set Plane) ≤
        volume.real ((A i : Set Plane) ∩ sliceFiber {p : Space | ⟪w, p⟫ ≤ c} (i : ℝ)) :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left))
        (measure_mono hsub)
    linarith
  · have hsub : {x ∈ (A i : Set Plane) | ⟪u, x - b⟫ ≤ 0} ⊆
        (A i : Set Plane) ∩ sliceFiber {p : Space | ⟪w, p⟫ ≤ c} (i : ℝ) := by
      intro x ⟨hxA, hx_in⟩; refine ⟨hxA, ?_⟩
      rw [mem_sliceFiber_iff]; change ⟪w, sliceEmbed (i : ℝ) x⟫ ≤ c
      rw [← hw_eq, inner_sliceEmbed]; rw [inner_sub_right] at hx_in; linarith
    have hle : volume.real {x ∈ (A i : Set Plane) | ⟪u, x - b⟫ ≤ 0} ≤
        volume.real ((A i : Set Plane) ∩ sliceFiber {p : Space | ⟪w, p⟫ ≤ c} (i : ℝ)) :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left))
        (measure_mono hsub)
    have hrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    have hlow := (Convex.grunbaum_halfspace_volume_nonpos (by omega)
      (A i).convex (A i).isCompact hpos hu).trans hle
    rw [hrank] at hlow; norm_num at hlow; linarith

/-! ### Part 1b: Open-halfspace perturbation and non-horizontal fibers -/

/-- By measure continuity from above, any point `y` with `halfspaceDepth S y < β` belongs to an
open halfspace `G ⊆ ℝ³` with `sliceMass A G < β` (`§3`, p. 4, l. 183). -/
private lemma exists_openHalfspace_lt_of_depth_lt (A : Fin 3 → ConvexBody Plane)
    {y : Space} {β : ℝ}
    (hdepth : halfspaceDepth (threeSliceSet (fun i ↦ (A i : Set Plane))) y < β) :
    ∃ G : Set Space, IsOpenHalfspace G ∧ y ∈ G ∧
      sliceMass (fun i ↦ (A i : Set Plane)) G < β := by
  let Aset : Fin 3 → Set Plane := fun i ↦ (A i : Set Plane)
  have hfin : ∀ i : Fin 3, volume (Aset i) ≠ ⊤ := fun i ↦ (A i).isCompact.measure_lt_top.ne
  obtain ⟨H, hH, hyH, hmass⟩ := (halfspaceDepth_lt_iff (threeSliceSet Aset) y β).mp hdepth
  rw [← sliceMass_def] at hmass
  obtain ⟨w, c, hw, rfl⟩ := (isClosedHalfspace_def H).mp hH
  let F : ℕ → Set Space := fun n ↦ {p : Space | ⟪w, p⟫ ≤ c + 1 / ((n : ℝ) + 1)}
  let G : ℕ → Set Space := fun n ↦ {p : Space | ⟪w, p⟫ < c + 1 / ((n : ℝ) + 1)}
  have htend_slice : ∀ i : Fin 3,
      Tendsto (fun n ↦ volume.real (Aset i ∩ sliceFiber (F n) (i : ℝ))) atTop
        (nhds (volume.real (Aset i ∩ sliceFiber {p : Space | ⟪w, p⟫ ≤ c} (i : ℝ)))) := by
    intro i
    let Si : ℕ → Set Plane := fun n ↦ Aset i ∩ sliceFiber (F n) (i : ℝ)
    have hmeas : ∀ n : ℕ, NullMeasurableSet (Si n) volume := fun n ↦ by
      have hFn : IsClosed (F n) :=
        isClosed_le (continuous_const.inner continuous_id) continuous_const
      exact ((A i).isCompact.isClosed.measurableSet.inter
        (measurableSet_sliceFiber hFn.measurableSet (i : ℝ))).nullMeasurableSet
    have hanti : Antitone Si := fun m n hmn x ⟨hxA, hxF⟩ ↦ by
      refine ⟨hxA, ?_⟩; rw [mem_sliceFiber_iff] at hxF ⊢
      change ⟪w, sliceEmbed (i : ℝ) x⟫ ≤ c + 1 / ((n : ℝ) + 1) at hxF
      change ⟪w, sliceEmbed (i : ℝ) x⟫ ≤ c + 1 / ((m : ℝ) + 1)
      have hle_div : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      linarith
    have hfin0 : ∃ n : ℕ, volume (Si n) ≠ ⊤ :=
      ⟨0, ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left)⟩
    have hiInter : (⋂ n : ℕ, Si n) = Aset i ∩ sliceFiber {p : Space | ⟪w, p⟫ ≤ c} (i : ℝ) := by
      ext x; simp only [Si, mem_iInter, mem_inter_iff, mem_sliceFiber_iff]
      change (∀ n : ℕ, x ∈ Aset i ∧ ⟪w, sliceEmbed (i : ℝ) x⟫ ≤ c + 1 / ((n : ℝ) + 1)) ↔
        x ∈ Aset i ∧ ⟪w, sliceEmbed (i : ℝ) x⟫ ≤ c
      refine ⟨fun hall ↦ ⟨(hall 0).1, le_of_not_gt fun hgt ↦ ?_⟩, fun ⟨hxA, hle⟩ n ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        linarith [(hall n).2]
      · have hpos_div : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact ⟨hxA, by linarith⟩
    have ht := tendsto_measure_iInter_atTop hmeas hanti hfin0
    rw [hiInter] at ht
    exact (ENNReal.tendsto_toReal
      (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left))).comp ht
  have htend_mass : Tendsto (fun n ↦ sliceMass Aset (F n)) atTop
      (nhds (sliceMass Aset {p : Space | ⟪w, p⟫ ≤ c})) := by
    have heq : (fun n ↦ sliceMass Aset (F n)) = fun n ↦
        volume.real (Aset 0 ∩ sliceFiber (F n) ((0 : Fin 3) : ℝ)) +
        volume.real (Aset 1 ∩ sliceFiber (F n) ((1 : Fin 3) : ℝ)) +
        volume.real (Aset 2 ∩ sliceFiber (F n) ((2 : Fin 3) : ℝ)) := by
      ext n; rw [sliceMass_eq_sum Aset hfin (F n), Fin.sum_univ_three]
    rw [heq, sliceMass_eq_sum Aset hfin, Fin.sum_univ_three]
    exact ((htend_slice 0).add (htend_slice 1)).add (htend_slice 2)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend_mass).2 β hmass)
  refine ⟨G N, (isOpenHalfspace_def _).mpr ⟨w, c + 1 / ((N : ℝ) + 1), hw, rfl⟩, ?_, ?_⟩
  · change ⟪w, y⟫ < c + 1 / ((N : ℝ) + 1)
    change ⟪w, y⟫ ≤ c at hyH
    have hpos_div : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    linarith
  · have hsub : G N ⊆ F N := fun p (hp : ⟪w, p⟫ < c + 1 / ((N : ℝ) + 1)) ↦ le_of_lt hp
    exact (sliceMass_mono Aset hfin hsub).trans_lt (hN N le_rfl)

/-- When `|A 0| ≤ 1 / 2` and `|A 2| ≤ 1 / 2` with `∑ i, |A i| = 1`, any open halfspace `H ⊆ ℝ³` of
mass `< 2 / 9` whose slice-`1` fiber meets `A 1` cannot be bounded by a horizontal plane, so
`sliceFiber H 1` is an open halfplane in `ℝ²` (`§3`, p. 4, l. 183). -/
private lemma sliceFiber_isOpenHalfspace_of_inter_middle (A : Fin 3 → ConvexBody Plane)
    (hsum : (∑ i : Fin 3, volume.real (A i : Set Plane)) = 1)
    (hA0 : volume.real (A 0 : Set Plane) ≤ 1 / 2)
    (hA2 : volume.real (A 2 : Set Plane) ≤ 1 / 2)
    {H : Set Space} (hH : IsOpenHalfspace H)
    (hmass : sliceMass (fun i ↦ (A i : Set Plane)) H < 2 / 9)
    (hne : ((A 1 : Set Plane) ∩ sliceFiber H 1).Nonempty) :
    IsOpenHalfspace (sliceFiber H 1) := by
  have hfin : ∀ i : Fin 3, volume (A i : Set Plane) ≠ ⊤ :=
    fun i ↦ (A i).isCompact.measure_lt_top.ne
  obtain ⟨w, c, hw, rfl⟩ := (isOpenHalfspace_def H).mp hH
  let a : ℝ := w 0
  let u : Plane := TauCeti.euclideanHalfSpaceBoundaryProj 2 w
  have hw_eq : sliceEmbed a u = w := sliceEmbed_surj w
  have hu : u ≠ 0 := by
    intro hu0
    have ha_ne : a ≠ 0 := fun ha0 ↦ hw (by rw [← hw_eq, ha0, hu0, sliceEmbed_zero])
    obtain ⟨x₁, _, hx₁H⟩ := hne
    rw [mem_sliceFiber_iff] at hx₁H; change ⟪w, sliceEmbed 1 x₁⟫ < c at hx₁H
    rw [← hw_eq, inner_sliceEmbed, hu0, inner_zero_left] at hx₁H
    have hac : a < c := by linarith
    have hfull : ∀ j : Fin 3, a * (j : ℝ) < c →
        (A j : Set Plane) ∩ sliceFiber {p : Space | ⟪w, p⟫ < c} (j : ℝ) = (A j : Set Plane) := by
      intro j hj; ext x
      simp only [mem_inter_iff, mem_sliceFiber_iff, and_iff_left_iff_imp]
      intro _; change ⟪w, sliceEmbed (j : ℝ) x⟫ < c
      rw [← hw_eq, inner_sliceEmbed, hu0, inner_zero_left, add_zero]; exact hj
    have hm_eq := sliceMass_eq_sum (fun i ↦ (A i : Set Plane)) hfin {p : Space | ⟪w, p⟫ < c}
    rw [Fin.sum_univ_three] at hm_eq hsum
    have h1_full : (A 1 : Set Plane) ∩
        sliceFiber {p : Space | ⟪w, p⟫ < c} ((1 : Fin 3) : ℝ) = (A 1 : Set Plane) :=
      hfull 1 (by norm_num; exact hac)
    rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
    · have h2_full : (A 2 : Set Plane) ∩
          sliceFiber {p : Space | ⟪w, p⟫ < c} ((2 : Fin 3) : ℝ) = (A 2 : Set Plane) :=
        hfull 2 (by norm_num; linarith)
      have h0_nn : 0 ≤ volume.real ((A 0 : Set Plane) ∩
          sliceFiber {p : Space | ⟪w, p⟫ < c} ((0 : Fin 3) : ℝ)) := measureReal_nonneg
      rw [h1_full, h2_full] at hm_eq; linarith
    · have h0_full : (A 0 : Set Plane) ∩
          sliceFiber {p : Space | ⟪w, p⟫ < c} ((0 : Fin 3) : ℝ) = (A 0 : Set Plane) :=
        hfull 0 (by norm_num; linarith)
      have h2_nn : 0 ≤ volume.real ((A 2 : Set Plane) ∩
          sliceFiber {p : Space | ⟪w, p⟫ < c} ((2 : Fin 3) : ℝ)) := measureReal_nonneg
      rw [h0_full, h1_full] at hm_eq; linarith
  refine (isOpenHalfspace_def _).mpr ⟨u, c - a, hu, ?_⟩
  ext x; rw [mem_sliceFiber_iff]; change ⟪w, sliceEmbed 1 x⟫ < c ↔ ⟪u, x⟫ < c - a
  rw [← hw_eq, inner_sliceEmbed]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Part 1c: Two-halfspace trimming, Brunn–Minkowski, and main theorem -/

/-- Algebraic core of the uncovered-area contradiction (`§3`, p. 5, ll. 248–251):
`u, v ≤ 1 / 2`, `1 / 2 + (9 / 2) * (σ - 1 / 9) ^ 2 < u + v`, and `√u + √v ≤ 2 * √σ` are
mutually inconsistent for `0 ≤ u, v, σ`. -/
private lemma uncovered_algebra_contradiction {u v σ : ℝ}
    (hu_nn : 0 ≤ u) (hv_nn : 0 ≤ v) (hσ_nn : 0 ≤ σ)
    (hu_le : u ≤ 1 / 2) (hv_le : v ≤ 1 / 2)
    (huv_gt : 1 / 2 + (9 / 2 : ℝ) * (σ - 1 / 9) ^ 2 < u + v)
    (hsqrt_bound : Real.sqrt u + Real.sqrt v ≤ 2 * Real.sqrt σ) :
    False := by
  have hbm_sq : u + v + 2 * Real.sqrt (u * v) ≤ 4 * σ := by
    have hnn : 0 ≤ Real.sqrt u + Real.sqrt v :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq : (Real.sqrt u + Real.sqrt v) ^ 2 ≤ (2 * Real.sqrt σ) ^ 2 :=
      pow_le_pow_left₀ hnn hsqrt_bound 2
    have hlhs : (Real.sqrt u + Real.sqrt v) ^ 2 = u + v + 2 * Real.sqrt (u * v) := by
      calc (Real.sqrt u + Real.sqrt v) ^ 2
          = Real.sqrt u ^ 2 + Real.sqrt v ^ 2 + 2 * (Real.sqrt u * Real.sqrt v) := by ring
        _ = u + v + 2 * Real.sqrt (u * v) := by
            rw [Real.sq_sqrt hu_nn, Real.sq_sqrt hv_nn, ← Real.sqrt_mul hu_nn]
    have hrhs : (2 * Real.sqrt σ) ^ 2 = 4 * σ := by
      calc (2 * Real.sqrt σ) ^ 2 = 4 * Real.sqrt σ ^ 2 := by ring
        _ = 4 * σ := by rw [Real.sq_sqrt hσ_nn]
    linarith
  have hprod_gt : 3 * σ - 1 / 3 < 2 * Real.sqrt (u * v) := by
    have hfac : 0 ≤ (1 - 2 * u) * (1 - 2 * v) := mul_nonneg (by linarith) (by linarith)
    have h4uv : 9 * (σ - 1 / 9) ^ 2 < 4 * (u * v) := by linarith
    have hsq_uv : (2 * Real.sqrt (u * v)) ^ 2 = 4 * (u * v) := by
      calc (2 * Real.sqrt (u * v)) ^ 2 = 4 * Real.sqrt (u * v) ^ 2 := by ring
        _ = 4 * (u * v) := by rw [Real.sq_sqrt (mul_nonneg hu_nn hv_nn)]
    have hsq_lhs : (3 * σ - 1 / 3) ^ 2 = 9 * (σ - 1 / 9) ^ 2 := by ring
    have hnn_rhs : 0 ≤ 2 * Real.sqrt (u * v) := by positivity
    nlinarith [hsq_lhs, hsq_uv, h4uv, hnn_rhs]
  have hid : (1 / 2 + (9 / 2 : ℝ) * (σ - 1 / 9) ^ 2) + (3 * σ - 1 / 3) =
      4 * σ + (9 / 2 : ℝ) * (σ - 2 / 9) ^ 2 := by ring
  have hge0 : 0 ≤ (9 / 2 : ℝ) * (σ - 2 / 9) ^ 2 := by positivity
  linarith

/-- Given two open halfspaces `H¹, H² ⊆ ℝ³` of mass `< 2 / 9` satisfying the planar covering-lemma
bound `σ ^ 2 ≤ (2 / 9) * τ` on `A 1`, inclusion-exclusion and planar Brunn–Minkowski on the
uncovered subsets `K i = A i \ sliceFiber (H¹ ∪ H²) i` yield a contradiction (`§3`, pp. 4–5,
ll. 239–251). -/
private lemma uncovered_brunn_minkowski_contradiction (A : Fin 3 → ConvexBody Plane)
    (hsum : (∑ i : Fin 3, volume.real (A i : Set Plane)) = 1)
    (hmid : (1 / 2 : ℝ) • ((A 0 : Set Plane) + (A 2 : Set Plane)) ⊆ (A 1 : Set Plane))
    (hA0 : volume.real (A 0 : Set Plane) ≤ 1 / 2)
    (hA2 : volume.real (A 2 : Set Plane) ≤ 1 / 2)
    {H₁ H₂ : Set Space} (hH₁ : IsOpenHalfspace H₁) (hH₂ : IsOpenHalfspace H₂)
    (hmass₁ : sliceMass (fun i ↦ (A i : Set Plane)) H₁ < 2 / 9)
    (hmass₂ : sliceMass (fun i ↦ (A i : Set Plane)) H₂ < 2 / 9)
    (hcov_bound :
      volume.real ((A 1 : Set Plane) \ (sliceFiber H₁ 1 ∪ sliceFiber H₂ 1)) ^ 2 ≤
        (2 / 9 : ℝ) * volume.real ((A 1 : Set Plane) ∩ sliceFiber H₁ 1 ∩ sliceFiber H₂ 1)) :
    False := by
  let Aset : Fin 3 → Set Plane := fun i ↦ (A i : Set Plane)
  have hfin : ∀ i : Fin 3, volume (Aset i) ≠ ⊤ := fun i ↦ (A i).isCompact.measure_lt_top.ne
  have hmeasA : ∀ i : Fin 3, MeasurableSet (Aset i) :=
    fun i ↦ (A i).isCompact.isClosed.measurableSet
  let K : Fin 3 → Set Plane := fun i ↦ Aset i \ sliceFiber (H₁ ∪ H₂) (i : ℝ)
  set u_vol : ℝ := volume.real (K 0)
  set σ : ℝ := volume.real (K 1)
  set v_vol : ℝ := volume.real (K 2)
  set τ : ℝ := volume.real (Aset 1 ∩ sliceFiber (H₁ ∩ H₂) 1)
  have hσ_eq : σ = volume.real (Aset 1 \ (sliceFiber H₁ 1 ∪ sliceFiber H₂ 1)) := by
    change volume.real (Aset 1 \ sliceFiber (H₁ ∪ H₂) ((1 : Fin 3) : ℝ)) = _
    rw [show ((1 : Fin 3) : ℝ) = 1 by norm_num, sliceFiber_union]
  have hτ_eq : τ = volume.real (Aset 1 ∩ sliceFiber H₁ 1 ∩ sliceFiber H₂ 1) := by
    change volume.real (Aset 1 ∩ sliceFiber (H₁ ∩ H₂) 1) = _; rw [sliceFiber_inter, inter_assoc]
  have hτ_ge : (9 / 2 : ℝ) * σ ^ 2 ≤ τ := by rw [hσ_eq, hτ_eq]; linarith
  have hie := sliceMass_union_add_inter Aset hfin hmeasA (E := H₁) hH₂.measurableSet
  have hU_meas : ∀ i : Fin 3, MeasurableSet (sliceFiber (H₁ ∪ H₂) (i : ℝ)) :=
    fun i ↦ measurableSet_sliceFiber (hH₁.isOpen.union hH₂.isOpen).measurableSet (i : ℝ)
  have hpart : ∀ i : Fin 3,
      volume.real (K i) + volume.real (Aset i ∩ sliceFiber (H₁ ∪ H₂) (i : ℝ)) =
        volume.real (Aset i) := fun i ↦ by
    have hm := measure_union (disjoint_sdiff_inter :
      Disjoint (K i) (Aset i ∩ sliceFiber (H₁ ∪ H₂) (i : ℝ)))
      ((hmeasA i).inter (hU_meas i)) (μ := volume)
    rw [sdiff_union_inter (Aset i) (sliceFiber (H₁ ∪ H₂) (i : ℝ))] at hm
    have hreal := congrArg ENNReal.toReal hm
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top (hfin i) (measure_mono sdiff_subset))
      (ne_top_of_le_ne_top (hfin i) (measure_mono inter_subset_left))] at hreal
    exact hreal.symm
  have hmass_union : sliceMass Aset (H₁ ∪ H₂) = 1 - u_vol - σ - v_vol := by
    have hmu := sliceMass_eq_sum Aset hfin (H₁ ∪ H₂); rw [Fin.sum_univ_three] at hmu
    have hsum3 := hsum; rw [Fin.sum_univ_three] at hsum3
    change volume.real (Aset 0) + volume.real (Aset 1) + volume.real (Aset 2) = 1 at hsum3
    linarith [hpart 0, hpart 1, hpart 2]
  have hmass_inter : τ ≤ sliceMass Aset (H₁ ∩ H₂) := by
    rw [sliceMass_eq_sum Aset hfin (H₁ ∩ H₂)]
    have hle := Finset.single_le_sum
      (f := fun i : Fin 3 ↦ volume.real (Aset i ∩ sliceFiber (H₁ ∩ H₂) (i : ℝ)))
      (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ (1 : Fin 3))
    simpa [τ, show ((1 : Fin 3) : ℝ) = 1 by norm_num] using hle
  have huv_gt : 1 / 2 + (9 / 2 : ℝ) * (σ - 1 / 9) ^ 2 < u_vol + v_vol := by
    have hsq_id : 5 / 9 + (9 / 2 : ℝ) * σ ^ 2 - σ = 1 / 2 + (9 / 2 : ℝ) * (σ - 1 / 9) ^ 2 := by
      ring
    change sliceMass Aset H₁ < 2 / 9 at hmass₁; change sliceMass Aset H₂ < 2 / 9 at hmass₂
    linarith
  have hu_le : u_vol ≤ 1 / 2 :=
    (ENNReal.toReal_mono (hfin 0) (measure_mono sdiff_subset)).trans hA0
  have hv_le : v_vol ≤ 1 / 2 :=
    (ENNReal.toReal_mono (hfin 2) (measure_mono sdiff_subset)).trans hA2
  have hsq_nn : 0 ≤ (9 / 2 : ℝ) * (σ - 1 / 9) ^ 2 := by positivity
  have hu_pos : 0 < u_vol := by linarith
  have hv_pos : 0 < v_vol := by linarith
  have hK0_ne : (K 0).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [u_vol, hemp] at hu_pos
  have hK2_ne : (K 2).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [v_vol, hemp] at hv_pos
  have hK_meas : ∀ i : Fin 3, NullMeasurableSet (K i) volume :=
    fun i ↦ ((hmeasA i).diff (hU_meas i)).nullMeasurableSet
  have hcompl_conv : Convex ℝ ((H₁ ∪ H₂)ᶜ) := by
    rw [compl_union]
    exact hH₁.isClosedHalfspace_compl.convex.inter hH₂.isClosedHalfspace_compl.convex
  have hK_mid : (1 / 2 : ℝ) • K 0 + (1 / 2 : ℝ) • K 2 ⊆ K 1 := by
    rintro _ ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩; dsimp only; rw [← smul_add]
    refine ⟨hmid ⟨x₀ + x₂, ⟨x₀, hx₀.1, x₂, hx₂.1, rfl⟩, rfl⟩, ?_⟩
    have hcomb := hcompl_conv (fun h ↦ hx₀.2 ((mem_sliceFiber_iff _ _ _).mpr h))
      (fun h ↦ hx₂.2 ((mem_sliceFiber_iff _ _ _).mpr h))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← sliceEmbed_smul, ← sliceEmbed_smul, ← sliceEmbed_add, ← smul_add,
      show (1 / 2 : ℝ) * ((0 : Fin 3) : ℝ) + (1 / 2 : ℝ) * ((2 : Fin 3) : ℝ) =
        ((1 : Fin 3) : ℝ) by norm_num] at hcomb
    exact fun h ↦ hcomb ((mem_sliceFiber_iff _ _ _).mp h)
  have hsum_fin : volume ((1 / 2 : ℝ) • K 0 + (1 / 2 : ℝ) • K 2) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin 1) (measure_mono (hK_mid.trans sdiff_subset))
  have hrank : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hbm : (1 / 2 : ℝ) * volume.real (K 0) ^ ((Module.finrank ℝ Plane : ℝ)⁻¹) +
      (1 / 2 : ℝ) * volume.real (K 2) ^ ((Module.finrank ℝ Plane : ℝ)⁻¹) ≤
      volume.real ((1 / 2 : ℝ) • K 0 + (1 / 2 : ℝ) • K 2) ^
        ((Module.finrank ℝ Plane : ℝ)⁻¹) := by
    apply TauCeti.mul_volume_real_rpow_add_mul_volume_real_rpow_le <;>
      first
      | exact hK0_ne
      | exact hK2_ne
      | exact hK_meas 2
      | exact hsum_fin
      | (rw [hrank]; decide)
      | norm_num
  have hvol_mid_le : volume.real ((1 / 2 : ℝ) • K 0 + (1 / 2 : ℝ) • K 2) ≤ σ :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (hfin 1) (measure_mono sdiff_subset))
      (measure_mono hK_mid)
  have hsqrt_bound : Real.sqrt u_vol + Real.sqrt v_vol ≤ 2 * Real.sqrt σ := by
    have hrpow_le : volume.real ((1 / 2 : ℝ) • K 0 + (1 / 2 : ℝ) • K 2) ^ (1 / 2 : ℝ) ≤
        σ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow measureReal_nonneg hvol_mid_le (by norm_num)
    rw [hrank, show ((2 : ℕ) : ℝ)⁻¹ = 1 / 2 by norm_num] at hbm
    have hbm' := hbm.trans hrpow_le
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hbm'; linarith
  exact uncovered_algebra_contradiction hu_pos.le hv_pos.le measureReal_nonneg hu_le hv_le
    huv_gt hsqrt_bound

/-- **Three-Slice Centerpoint Theorem, Part 1** (`§1, Theorem 1`, `\label{thm:main}`):
for planar convex bodies `A 0, A 1, A 2 ⊆ ℝ²` with `|A 0| + |A 1| + |A 2| = 1` and
`(1 / 2) • (A 0 + A 2) ⊆ A 1`, there exists `y ∈ S = ⋃ i : Fin 3, {i} × A i` with
`halfspaceDepth S y ≥ 2 / 9`. -/
theorem threeSlice_centerpoint (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hsum : (∑ i : Fin 3, volume.real (A i : Set (EuclideanSpace ℝ (Fin 2)))) = 1)
    (hmid : (1 / 2 : ℝ) • ((A 0 : Set (EuclideanSpace ℝ (Fin 2))) +
      (A 2 : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ (A 1 : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ y ∈ threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2)))),
      2 / 9 ≤
        halfspaceDepth (threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2))))) y := by
  by_cases hA0 : 1 / 2 < volume.real (A 0 : Set Plane)
  · exact outer_slice_grunbaum A 0 hA0
  by_cases hA2 : 1 / 2 < volume.real (A 2 : Set Plane)
  · exact outer_slice_grunbaum A 2 hA2
  push Not at hA0 hA2
  let Aset : Fin 3 → Set Plane := fun i ↦ (A i : Set Plane)
  by_contra hall; push Not at hall
  have hmid_lt : ∀ p : (A 1 : Set Plane),
      ∃ H : Set Space, IsOpenHalfspace H ∧ sliceEmbed 1 p.1 ∈ H ∧ sliceMass Aset H < 2 / 9 := by
    intro p
    have hpS : sliceEmbed 1 p.1 ∈ threeSliceSet Aset := by
      rw [show (1 : ℝ) = ((1 : Fin 3) : ℝ) by norm_num]; exact sliceEmbed_mem_threeSliceSet p.2
    exact exists_openHalfspace_lt_of_depth_lt A (hall (sliceEmbed 1 p.1) hpS)
  choose Hx hHx_open hHx_mem hHx_mass using hmid_lt
  have hU_open : ∀ p : (A 1 : Set Plane), IsOpen (sliceFiber (Hx p) 1) := fun p ↦ by
    rw [sliceFiber_def]; exact (hHx_open p).isOpen.preimage (continuous_sliceEmbed 1)
  have hU_cov : (A 1 : Set Plane) ⊆ ⋃ p : (A 1 : Set Plane), sliceFiber (Hx p) 1 :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, (mem_sliceFiber_iff _ _ _).mpr (hHx_mem ⟨x, hx⟩)⟩
  obtain ⟨t, ht_cov⟩ := (A 1).isCompact.elim_finite_subcover _ hU_open hU_cov
  let m : ℕ := t.card
  let e : t ≃ Fin m := t.equivFin
  let H : Fin m → Set Space := fun j ↦ Hx (e.symm j).1
  let G : Fin m → Set Plane := fun j ↦ sliceFiber (H j) 1
  have hG_open : ∀ j : Fin m, IsOpenHalfspace (G j) := fun j ↦ by
    let p := (e.symm j).1
    exact sliceFiber_isOpenHalfspace_of_inter_middle A hsum hA0 hA2 (hHx_open p) (hHx_mass p)
      ⟨p.1, p.2, (mem_sliceFiber_iff _ _ _).mpr (hHx_mem p)⟩
  have hG_cov : (A 1 : Set Plane) ⊆ ⋃ j : Fin m, G j := fun x hx ↦ by
    obtain ⟨p, hp_mem_t, hxp⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact mem_iUnion.mpr ⟨e ⟨p, hp_mem_t⟩, by simpa [G, H] using hxp⟩
  have hfin : ∀ i : Fin 3, volume (Aset i) ≠ ⊤ := fun i ↦ (A i).isCompact.measure_lt_top.ne
  have hG_vol : ∀ j : Fin m, volume.real ((A 1 : Set Plane) ∩ G j) ≤ 2 / 9 := fun j ↦ by
    have hle : volume.real (Aset 1 ∩ sliceFiber (H j) ((1 : Fin 3) : ℝ)) ≤
        sliceMass Aset (H j) := by
      rw [sliceMass_eq_sum Aset hfin (H j)]
      exact Finset.single_le_sum
        (f := fun k : Fin 3 ↦ volume.real (Aset k ∩ sliceFiber (H j) (k : ℝ)))
        (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ (1 : Fin 3))
    rw [show ((1 : Fin 3) : ℝ) = 1 by norm_num] at hle
    exact hle.trans (hHx_mass (e.symm j).1).le
  obtain ⟨r, s, hrs⟩ := covering_lemma (A 1) (by norm_num : (0 : ℝ) < 2 / 9) G hG_open hG_cov hG_vol
  exact uncovered_brunn_minkowski_contradiction A hsum hmid hA0 hA2
    (hHx_open (e.symm r).1) (hHx_open (e.symm s).1)
    (hHx_mass (e.symm r).1) (hHx_mass (e.symm s).1) hrs

/-! ### Part 2: Mixed-integer consequence (`ℤ × ℝ²`) -/

/-- If a convex compact set `C ⊆ ℝ³` has positive planar area at heights `z₁ < z₂`, then every
intermediate height `z ∈ (z₁, z₂)` also has positive planar area (`§3`, p. 5, l. 252). -/
private lemma pos_volume_sliceFiber_between {C : Set Space} (hC_comp : IsCompact C)
    (hC_conv : Convex ℝ C) {z₁ z z₂ : ℝ} (hz₁ : z₁ < z) (hz₂ : z < z₂)
    (hvol₁ : 0 < volume.real (sliceFiber C z₁)) (hvol₂ : 0 < volume.real (sliceFiber C z₂)) :
    0 < volume.real (sliceFiber C z) := by
  have hne₂ : (sliceFiber C z₂).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hvol₂
  obtain ⟨x₂, hx₂⟩ := hne₂
  let t : ℝ := (z - z₁) / (z₂ - z₁)
  have hden : 0 < z₂ - z₁ := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hden
  have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
  have h1t : 0 < 1 - t := by linarith
  let S_sub : Set Plane := (t • x₂) +ᵥ ((1 - t) • sliceFiber C z₁)
  have hsub : S_sub ⊆ sliceFiber C z := by
    rintro _ ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩; dsimp only
    rw [vadd_eq_add, add_comm, mem_sliceFiber_iff]
    have hz_comb : z = (1 - t) * z₁ + t * z₂ := by simp only [t]; field_simp [hden.ne']; ring
    rw [hz_comb, sliceEmbed_add, sliceEmbed_smul, sliceEmbed_smul]
    exact hC_conv ((mem_sliceFiber_iff _ _ _).mp hx₁) ((mem_sliceFiber_iff _ _ _).mp hx₂)
      h1t.le ht0.le (by ring)
  have hmeas₁_pos : 0 < volume (sliceFiber C z₁) := (ENNReal.toReal_pos_iff.mp hvol₁).1
  have hsub_pos : 0 < volume S_sub := by
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume h1t.le]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos h1t _)).ne' hmeas₁_pos.ne'
  exact ENNReal.toReal_pos (hsub_pos.trans_le (measure_mono hsub)).ne'
    (isCompact_sliceFiber hC_comp z).measure_lt_top.ne

/-- Any set of integers of cardinality `3` that contains every integer strictly between any two of
its elements equals `{z₀, z₀ + 1, z₀ + 2}` for some `z₀ : ℤ`. -/
private lemma consecutive_three_integers {P : Set ℤ} (hcard : P.ncard = 3)
    (hconn : ∀ z₁ z z₂ : ℤ, z₁ ∈ P → z₂ ∈ P → z₁ < z → z < z₂ → z ∈ P) :
    ∃ z₀ : ℤ, P = ({z₀, z₀ + 1, z₀ + 2} : Set ℤ) := by
  have hfin : P.Finite := finite_of_ncard_pos (by omega)
  let s : Finset ℤ := hfin.toFinset
  have hscard : s.card = 3 := (ncard_eq_toFinset_card P hfin).symm.trans hcard
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  let z₀ : ℤ := s.min' hs_ne
  let z_max : ℤ := s.max' hs_ne
  have hz₀_mem : z₀ ∈ s := s.min'_mem hs_ne
  have hzmax_mem : z_max ∈ s := s.max'_mem hs_ne
  have hIcc : ∀ z : ℤ, z ∈ s ↔ z₀ ≤ z ∧ z ≤ z_max := fun z ↦
    ⟨fun hz ↦ ⟨s.min'_le z hz, s.le_max' z hz⟩, fun ⟨h1, h2⟩ ↦ by
      rcases eq_or_lt_of_le h1 with rfl | hlt1
      · exact hz₀_mem
      rcases eq_or_lt_of_le h2 with rfl | hlt2
      · exact hzmax_mem
      exact (Finite.mem_toFinset hfin).mpr
        (hconn z₀ z z_max ((Finite.mem_toFinset hfin).mp hz₀_mem)
          ((Finite.mem_toFinset hfin).mp hzmax_mem) hlt1 hlt2)⟩
  have hmax_eq : z_max = z₀ + 2 := by
    have hle : z₀ ≤ z_max := s.min'_le z_max hzmax_mem
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub2 : s ⊆ ({z₀, z₀ + 1} : Finset ℤ) := fun z hz ↦ by
        have h := (hIcc z).mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hc2 := Finset.card_le_card hsub2
      have hle2 : ({z₀, z₀ + 1} : Finset ℤ).card ≤ 2 :=
        (Finset.card_insert_le z₀ {z₀ + 1}).trans (by simp)
      omega
    · have hsub4 : ({z₀, z₀ + 1, z₀ + 2, z₀ + 3} : Finset ℤ) ⊆ s := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        exact (hIcc z).mpr (by omega)
      have hc4 : ({z₀, z₀ + 1, z₀ + 2, z₀ + 3} : Finset ℤ).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
          Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      have hge4 := Finset.card_le_card hsub4; omega
  refine ⟨z₀, ?_⟩; ext z
  rw [← Finite.mem_toFinset hfin, hIcc, hmax_eq]
  simp only [mem_insert_iff, mem_singleton_iff]; omega

/-- **Three-Slice Mixed-Integer Centerpoint Theorem, Part 2** (`§1, Theorem 1`, `\label{thm:main}`):
if `C ⊆ ℝ³` is a compact convex set whose slices `C ∩ ({z} × ℝ²)` have positive area for exactly
three integers `z : ℤ`, then `C ∩ (ℤ × ℝ²)` contains a point `y` such that every closed halfspace
`H` containing `y` satisfies `μ(C ∩ H) ≥ (2 / 9) * μ(C)`. -/
theorem threeSlice_mixedInt_centerpoint {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    (hC_three : {z : ℤ | 0 < volume.real (sliceFiber C (z : ℝ))}.ncard = 3) :
    ∃ y ∈ C, (∃ z : ℤ, y 0 = (z : ℝ)) ∧
      ∀ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H → y ∈ H →
        (2 / 9 : ℝ) * mixedIntVolume C ≤ mixedIntVolume (C ∩ H) := by
  set P : Set ℤ := {z : ℤ | 0 < volume.real (sliceFiber C (z : ℝ))}
  obtain ⟨z₀, hP_eq⟩ := consecutive_three_integers hC_three fun z₁ z z₂ hz₁ hz₂ h1 h2 ↦
    pos_volume_sliceFiber_between hC_comp hC_conv (by exact_mod_cast h1) (by exact_mod_cast h2)
      hz₁ hz₂
  let s : Finset ℤ := {z₀, z₀ + 1, z₀ + 2}
  have hzero_out : ∀ z : ℤ, z ∉ s → volume (sliceFiber C (z : ℝ)) = 0 := fun z hz_not ↦ by
    have hz_not_P : z ∉ P := by rw [hP_eq]; simpa [s] using hz_not
    by_contra hne0
    exact hz_not_P
      (ENNReal.toReal_pos hne0 (isCompact_sliceFiber hC_comp (z : ℝ)).measure_lt_top.ne)
  let F : Fin 3 → Set Plane := fun i ↦ sliceFiber C ((z₀ : ℝ) + (i : ℝ))
  have hF_pos : ∀ i : Fin 3, 0 < volume.real (F i) := fun i ↦ by
    have hmem : z₀ + (i : ℕ) ∈ P := by
      have hi := i.isLt; rw [hP_eq]; simp only [mem_insert_iff, mem_singleton_iff]; omega
    have hcast : ((z₀ + (i : ℕ) : ℤ) : ℝ) = (z₀ : ℝ) + (i : ℝ) := by push_cast; rfl
    change 0 < volume.real (sliceFiber C ((z₀ + (i : ℕ) : ℤ) : ℝ)) at hmem; rwa [hcast] at hmem
  have hF_ne : ∀ i : Fin 3, (F i).Nonempty := fun i ↦ by
    by_contra hemp; have hp := hF_pos i; change 0 < volume.real (F i) at hp
    rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hp
  have hs_sum : ∀ g : ℤ → ℝ, ∑ z ∈ s, g z = g z₀ + g (z₀ + 1) + g (z₀ + 2) := fun g ↦ by
    simp only [s]
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton, add_assoc]
  have hM_eq : mixedIntVolume C = ∑ i : Fin 3, volume.real (F i) := by
    rw [mixedIntVolume_eq_sum_finset C s hzero_out
      (fun z _ ↦ (isCompact_sliceFiber hC_comp (z : ℝ)).measure_lt_top.ne),
      hs_sum, Fin.sum_univ_three]
    nth_rw 1 [show ((z₀ : ℤ) : ℝ) = (z₀ : ℝ) + ((0 : Fin 3) : ℝ) by norm_num]
    rw [show ((z₀ + 1 : ℤ) : ℝ) = (z₀ : ℝ) + ((1 : Fin 3) : ℝ) by push_cast; norm_num,
      show ((z₀ + 2 : ℤ) : ℝ) = (z₀ : ℝ) + ((2 : Fin 3) : ℝ) by push_cast; norm_num]
  set M : ℝ := mixedIntVolume C
  have hM_pos : 0 < M := by rw [hM_eq, Fin.sum_univ_three]; linarith [hF_pos 0, hF_pos 1, hF_pos 2]
  let r : ℝ := (Real.sqrt M)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hM_pos)
  have hr_sq : r ^ 2 = M⁻¹ := by rw [inv_pow, Real.sq_sqrt hM_pos.le]
  let A : Fin 3 → ConvexBody Plane := fun i ↦
    { carrier := r • F i
      convex' := (convex_sliceFiber hC_conv _).smul r
      isCompact' := (isCompact_sliceFiber hC_comp _).image (continuous_const_smul r)
      nonempty' := (hF_ne i).smul_set }
  have hA_vol : ∀ i : Fin 3, volume.real (A i : Set Plane) = M⁻¹ * volume.real (F i) := fun i ↦ by
    change (volume (r • F i)).toReal = M⁻¹ * volume.real (F i)
    rw [Measure.addHaar_smul_of_nonneg volume hr_pos.le (F i), finrank_euclideanSpace_fin,
      hr_sq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hM_pos.le)]; rfl
  have hA_sum : (∑ i : Fin 3, volume.real (A i : Set Plane)) = 1 := by
    simp_rw [hA_vol, ← Finset.mul_sum, ← hM_eq]; exact inv_mul_cancel₀ hM_pos.ne'
  have hF_mid : (1 / 2 : ℝ) • (F 0 + F 2) ⊆ F 1 := by
    rintro _ ⟨_, ⟨x₀, hx₀, x₂, hx₂, rfl⟩, rfl⟩; rw [mem_sliceFiber_iff]
    have hcomb := hC_conv ((mem_sliceFiber_iff _ _ _).mp hx₀)
      ((mem_sliceFiber_iff _ _ _).mp hx₂) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [← sliceEmbed_smul, ← sliceEmbed_smul, ← sliceEmbed_add, ← smul_add] at hcomb
    have hz_eq : (1 / 2 : ℝ) * ((z₀ : ℝ) + ((0 : Fin 3) : ℝ)) +
        (1 / 2 : ℝ) * ((z₀ : ℝ) + ((2 : Fin 3) : ℝ)) =
        (z₀ : ℝ) + ((1 : Fin 3) : ℝ) := by norm_num; ring
    rwa [hz_eq] at hcomb
  have hA_mid : (1 / 2 : ℝ) • ((A 0 : Set Plane) + (A 2 : Set Plane)) ⊆ (A 1 : Set Plane) := by
    rintro _ ⟨_, ⟨_, ⟨x₀, hx₀, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩, rfl⟩
    dsimp only; rw [← smul_add, smul_comm]
    exact ⟨(1 / 2 : ℝ) • (x₀ + x₂), hF_mid ⟨x₀ + x₂, ⟨x₀, hx₀, x₂, hx₂, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨y', hy'_mem, hy'_depth⟩ := threeSlice_centerpoint A hA_sum hA_mid
  obtain ⟨i₀, _, ⟨x₀, hx₀, rfl⟩, rfl⟩ := (mem_threeSliceSet_iff _ y').mp hy'_mem
  refine ⟨sliceEmbed ((z₀ : ℝ) + (i₀ : ℝ)) x₀, (mem_sliceFiber_iff _ _ _).mp hx₀,
    ⟨z₀ + (i₀ : ℕ), by rw [sliceEmbed_apply_zero]; push_cast; rfl⟩, ?_⟩
  intro H hH hyH
  obtain ⟨w, c, hw, rfl⟩ := (isClosedHalfspace_def H).mp hH
  let a : ℝ := w 0
  let u : Plane := TauCeti.euclideanHalfSpaceBoundaryProj 2 w
  have hw_eq : sliceEmbed a u = w := sliceEmbed_surj w
  let w' : Space := sliceEmbed a (r⁻¹ • u)
  let c' : ℝ := c - a * (z₀ : ℝ)
  let H' : Set Space := {p : Space | ⟪w', p⟫ ≤ c'}
  have hw'_ne : w' ≠ 0 := fun hw'0 ↦ by
    rw [sliceEmbed_eq_zero] at hw'0
    have hu0 : u = 0 := (smul_eq_zero.mp hw'0.2).resolve_left (inv_ne_zero hr_pos.ne')
    exact hw (by rw [← hw_eq, hw'0.1, hu0, sliceEmbed_zero])
  have hH' : IsClosedHalfspace H' := (isClosedHalfspace_def _).mpr ⟨w', c', hw'_ne, rfl⟩
  have hy'H' : sliceEmbed (i₀ : ℝ) (r • x₀) ∈ H' := by
    change ⟪w', sliceEmbed (i₀ : ℝ) (r • x₀)⟫ ≤ c'
    change ⟪w, sliceEmbed ((z₀ : ℝ) + (i₀ : ℝ)) x₀⟫ ≤ c at hyH
    rw [← hw_eq, inner_sliceEmbed] at hyH
    rw [inner_sliceEmbed, real_inner_smul_left, real_inner_smul_right,
      inv_mul_cancel_left₀ hr_pos.ne']
    linarith
  have hlow := (le_halfspaceDepth_threeSliceSet_iff _ _ _).mp hy'_depth H' hH' hy'H'
  have hfinA : ∀ i : Fin 3, volume (A i : Set Plane) ≠ ⊤ :=
    fun i ↦ (A i).isCompact.measure_lt_top.ne
  have hfib_eq : ∀ i : Fin 3,
      (A i : Set Plane) ∩ sliceFiber H' (i : ℝ) =
        r • sliceFiber (C ∩ {p : Space | ⟪w, p⟫ ≤ c}) ((z₀ : ℝ) + (i : ℝ)) := fun i ↦ by
    rw [sliceFiber_inter]; ext p; constructor
    · rintro ⟨⟨x, hxF, rfl⟩, hpH'⟩; refine ⟨x, ⟨hxF, ?_⟩, rfl⟩
      rw [mem_sliceFiber_iff] at hpH' ⊢
      change ⟪w', sliceEmbed (i : ℝ) (r • x)⟫ ≤ c' at hpH'
      change ⟪w, sliceEmbed ((z₀ : ℝ) + (i : ℝ)) x⟫ ≤ c
      rw [inner_sliceEmbed, real_inner_smul_left, real_inner_smul_right,
        inv_mul_cancel_left₀ hr_pos.ne'] at hpH'
      rw [← hw_eq, inner_sliceEmbed]; linarith
    · rintro ⟨x, ⟨hxF, hxH⟩, rfl⟩; refine ⟨⟨x, hxF, rfl⟩, ?_⟩
      rw [mem_sliceFiber_iff] at hxH ⊢
      change ⟪w, sliceEmbed ((z₀ : ℝ) + (i : ℝ)) x⟫ ≤ c at hxH
      change ⟪w', sliceEmbed (i : ℝ) (r • x)⟫ ≤ c'
      rw [← hw_eq, inner_sliceEmbed] at hxH
      rw [inner_sliceEmbed, real_inner_smul_left, real_inner_smul_right,
        inv_mul_cancel_left₀ hr_pos.ne']
      linarith
  have hCH_sub : ∀ z : ℝ,
      sliceFiber (C ∩ {p : Space | ⟪w, p⟫ ≤ c}) z ⊆ sliceFiber C z := fun z ↦ by
    rw [sliceFiber_inter]; exact inter_subset_left
  have hCH_eq : mixedIntVolume (C ∩ {p : Space | ⟪w, p⟫ ≤ c}) =
      ∑ i : Fin 3, volume.real (sliceFiber (C ∩ {p : Space | ⟪w, p⟫ ≤ c})
        ((z₀ : ℝ) + (i : ℝ))) := by
    rw [mixedIntVolume_eq_sum_finset _ s
      (fun z hz ↦ measure_mono_null (hCH_sub (z : ℝ)) (hzero_out z hz))
      (fun z _ ↦ ne_top_of_le_ne_top (isCompact_sliceFiber hC_comp (z : ℝ)).measure_lt_top.ne
        (measure_mono (hCH_sub (z : ℝ)))),
      hs_sum, Fin.sum_univ_three]
    nth_rw 1 [show ((z₀ : ℤ) : ℝ) = (z₀ : ℝ) + ((0 : Fin 3) : ℝ) by norm_num]
    rw [show ((z₀ + 1 : ℤ) : ℝ) = (z₀ : ℝ) + ((1 : Fin 3) : ℝ) by push_cast; norm_num,
      show ((z₀ + 2 : ℤ) : ℝ) = (z₀ : ℝ) + ((2 : Fin 3) : ℝ) by push_cast; norm_num]
  have hmass_H' : sliceMass (fun i ↦ (A i : Set Plane)) H' =
      M⁻¹ * mixedIntVolume (C ∩ {p : Space | ⟪w, p⟫ ≤ c}) := by
    rw [sliceMass_eq_sum _ hfinA H', hCH_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hfib_eq i]
    change (volume (r • sliceFiber (C ∩ {p : Space | ⟪w, p⟫ ≤ c})
      ((z₀ : ℝ) + (i : ℝ)))).toReal = _
    rw [Measure.addHaar_smul_of_nonneg volume hr_pos.le, finrank_euclideanSpace_fin,
      hr_sq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hM_pos.le)]; rfl
  rw [hmass_H'] at hlow
  have hmul := mul_le_mul_of_nonneg_left hlow hM_pos.le
  rw [mul_inv_cancel_left₀ hM_pos.ne'] at hmul; linarith

/-! ### Joint non-vacuity and tightness witness -/

/-- Joint non-vacuity and tightness witness at `ε = 1 / 6` instantiating both
`threeSlice_centerpoint` and `threeSlice_mixedInt_centerpoint` on the homothetic-triangle family
of `threeSlice_sharpness` and `threeSlice_mixedInt_sharpness`, exhibiting genuine three-slice
planar convex bodies and a compact convex 3D body whose optimal centerpoint depths lie in
`[2 / 9, 19 / 54]`. -/
theorem threeSlice_witness :
    (∃ (A : Fin 3 → ConvexBody (EuclideanSpace ℝ (Fin 2)))
        (y : EuclideanSpace ℝ (Fin 3)),
      (∑ i : Fin 3, volume.real (A i : Set (EuclideanSpace ℝ (Fin 2)))) = 1 ∧
      (1 / 2 : ℝ) • ((A 0 : Set (EuclideanSpace ℝ (Fin 2))) +
        (A 2 : Set (EuclideanSpace ℝ (Fin 2)))) ⊆ (A 1 : Set (EuclideanSpace ℝ (Fin 2))) ∧
      y ∈ threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      2 / 9 ≤ halfspaceDepth (threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2))))) y ∧
      halfspaceDepth (threeSliceSet (fun i ↦ (A i : Set (EuclideanSpace ℝ (Fin 2))))) y ≤
        19 / 54) ∧
    (∃ (C : Set (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)),
      IsCompact C ∧ Convex ℝ C ∧
      {z : ℤ | 0 < volume.real (sliceFiber C (z : ℝ))}.ncard = 3 ∧
      mixedIntVolume C = 1 ∧
      y ∈ C ∧ (∃ z : ℤ, y 0 = (z : ℝ)) ∧
      (∀ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H → y ∈ H →
        2 / 9 ≤ mixedIntVolume (C ∩ H)) ∧
      (∃ H : Set (EuclideanSpace ℝ (Fin 3)), IsClosedHalfspace H ∧ y ∈ H ∧
        mixedIntVolume (C ∩ H) ≤ 19 / 54)) := by
  constructor
  · obtain ⟨A, hsum, hmid, _, hub⟩ :=
      threeSlice_sharpness (ε := 1 / 6) (by norm_num) (by norm_num)
    obtain ⟨y, hyS, hlb⟩ := threeSlice_centerpoint A hsum hmid
    exact ⟨A, y, hsum, hmid, hyS, hlb, by have h := hub y hyS; linarith⟩
  · obtain ⟨C, hcomp, hconv, hthree, hvol1, hub⟩ :=
      threeSlice_mixedInt_sharpness (ε := 1 / 6) (by norm_num) (by norm_num)
    obtain ⟨y, hyC, hz, hlb⟩ := threeSlice_mixedInt_centerpoint hcomp hconv hthree
    obtain ⟨H₀, hH₀, hyH₀, hCH₀⟩ := hub y hyC hz
    refine ⟨C, y, hcomp, hconv, hthree, hvol1, hyC, hz, fun H hH hyH ↦ ?_,
      ⟨H₀, hH₀, hyH₀, by rw [hvol1] at hCH₀; linarith⟩⟩
    have h := hlb H hH hyH; rw [hvol1, mul_one] at h; exact h

end Papers.arxiv_2609_32953
