module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo D. Viñambres, Miguel Yermo, Silvia R.
   Alcaraz, Oscar G. Lorenzo, Francisco F. Rivera, José C. Cabaleiro, "Efficient Neighbourhood
   Search in 3D Point Clouds Through Space-Filling Curves and Linear Octrees", arXiv:2603.06771,
   https://arxiv.org/abs/2603.06771. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06771.HilbertCurve
public import Papers.arxiv_2603_06771.LocalityHistogram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Degenerate Intended-Domain Witnesses

This module constructs concrete, non-degenerate 3D point clouds in `[0, 8]³` at octree level `L = 2`
(64 grid cells, 8 distinct points across 6 octants, branching capacity `nMax = 2`) and proves
unconditional joint-hypothesis non-vacuity for every main definition, structure, predicate, and
headline theorem in `Papers.«arxiv-2603.06771»`.

## Main definitions

* `Papers.«arxiv-2603.06771».witnessBox` — the 3D bounding cube `[0, 8]³`.
* `Papers.«arxiv-2603.06771».witnessCellCenter` — centre point `(2g_x+1, 2g_y+1, 2g_z+1)` of a
  level-2 grid cell `g ∈ S₂`.
* `Papers.«arxiv-2603.06771».witnessCloudMorton` and
  `Papers.«arxiv-2603.06771».witnessCloudHilbert` — 8-point injective 3D clouds sorted by 3D
  Morton and 3D Hilbert codes respectively.

## Main results

* `Papers.«arxiv-2603.06771».nonvacuity_box_clamping_and_kernels` — non-degenerate boundary
  clamping, `boxDist = Metric.infDist = 2`, strict sub-octant containment, and strict pruning.
* `Papers.«arxiv-2603.06771».nonvacuity_morton_hilbert_sfc` — joint separation of 3D Morton
  (recursive, discontinuous at `l = 2`) and 3D Hilbert (recursive, continuous at `l = 2`), plus
  reverse-SFC discontinuity at `l = 2`.
* `Papers.«arxiv-2603.06771».nonvacuity_morton_octree_and_queries` — branched Morton linear octree
  (`≥ 9` nodes) where `neighboursLin`, `neighboursPrune`, and `neighboursStruct` all recover a
  non-empty proper subset of the cloud for all four kernels (`sphere`, `circle`, `cube`, `square`).
* `Papers.«arxiv-2603.06771».nonvacuity_hilbert_octree_knn_and_histogram` — branched Hilbert
  linear octree (`≥ 9` nodes) with exact `k = 3` kNN search and a non-degenerate locality
  histogram satisfying `H₃(0) = 8`, `∑ H₃(d) = 24`, and `0 < σ²` (so `0 < σ` for `G₁`).
-/

namespace Papers.arxiv_2603_06771

public section

/-- Concrete 3D bounding cube `[0, 8]³`. -/
def witnessBox : BoxIntegral.Box (Fin 3) where
  lower := fun _ ↦ 0
  upper := fun _ ↦ 8
  lower_lt_upper := fun _ ↦ by norm_num

/-- Centre point `(2g_x + 1, 2g_y + 1, 2g_z + 1)` of a level-2 grid cell `g ∈ S₂` inside
`witnessBox = [0, 8]³`. -/
def witnessCellCenter (g : Grid3D 2) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i ↦ (2 * (g i).val + 1 : ℝ))

/-- Every level-2 cell centre lies strictly inside `halfOpenBox witnessBox`. -/
theorem witnessCellCenter_mem_halfOpenBox (g : Grid3D 2) :
    witnessCellCenter g ∈ halfOpenBox witnessBox := by
  rw [mem_halfOpenBox_iff]
  intro i
  have hlt : (g i).val < 4 := (g i).isLt
  have hltR : ((g i).val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hlt
  have hgeR : (0 : ℝ) ≤ ((g i).val : ℝ) := Nat.cast_nonneg _
  change (0 : ℝ) ≤ 2 * ((g i).val : ℝ) + 1 ∧ 2 * ((g i).val : ℝ) + 1 < 8
  constructor <;> linarith

/-- Discretising `witnessCellCenter g` in `witnessBox` at level `2` recovers `g` exactly. -/
theorem discretizePoint_witnessCellCenter (g : Grid3D 2) :
    discretizePoint witnessBox 2 (witnessCellCenter g)
      (witnessCellCenter_mem_halfOpenBox g) = g := by
  funext i
  ext
  rw [discretizePoint_apply_val]
  have hval : (2 ^ 2 : ℝ) * (witnessCellCenter g i - witnessBox.lower i) /
      (witnessBox.upper i - witnessBox.lower i) = ((g i).val : ℝ) + 1 / 2 := by
    change (2 ^ 2 : ℝ) * ((2 * ((g i).val : ℝ) + 1) - 0) / (8 - 0) = ((g i).val : ℝ) + 1 / 2
    ring
  rw [hval]
  have hlo : ((g i).val : ℝ) ≤ ((g i).val : ℝ) + 1 / 2 := by linarith
  have hhi : ((g i).val : ℝ) + 1 / 2 < ((g i).val : ℝ) + 1 := by linarith
  exact (Nat.floor_eq_iff (by positivity)).mpr ⟨hlo, hhi⟩

/-- Distinct level-2 grid cells map to distinct 3D points under `witnessCellCenter`. -/
theorem witnessCellCenter_injective : Function.Injective witnessCellCenter := by
  intro g₁ g₂ h
  have hd := congrArg (fun p : {q // q ∈ halfOpenBox witnessBox} ↦
      discretizePoint witnessBox 2 p.1 p.2)
    (Subtype.ext h : (⟨witnessCellCenter g₁, witnessCellCenter_mem_halfOpenBox g₁⟩ :
      {q // q ∈ halfOpenBox witnessBox}) =
      ⟨witnessCellCenter g₂, witnessCellCenter_mem_halfOpenBox g₂⟩)
  simpa only [discretizePoint_witnessCellCenter] using hd

/-- Eight strictly increasing level-2 SFC codes in `Fin 64`, spanning six octants with three
codes `{0, 1, 2}` clustered in octant `0`. -/
def witnessCodes : Fin 8 → Fin (2 ^ (3 * 2)) :=
  ![⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨10, by decide⟩,
    ⟨20, by decide⟩, ⟨35, by decide⟩, ⟨48, by decide⟩, ⟨60, by decide⟩]

/-- Strictly increasing property of `witnessCodes`. -/
private theorem witnessCodes_strictMono : StrictMono (fun j : Fin 8 ↦ (witnessCodes j).val) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [witnessCodes]

/-- Concrete 8-point 3D cloud ordered by 3D Morton codes at level `L = 2`. -/
def witnessCloudMorton (j : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  witnessCellCenter ((mortonEquiv 2).symm (witnessCodes j))

/-- Concrete 8-point 3D cloud ordered by 3D Hilbert codes at level `L = 2`. -/
def witnessCloudHilbert (j : Fin 8) : EuclideanSpace ℝ (Fin 3) :=
  witnessCellCenter ((hilbertEquiv 2).symm (witnessCodes j))

/-- Every point of `witnessCloudMorton` lies in `halfOpenBox witnessBox`. -/
theorem witnessCloudMorton_mem (j : Fin 8) :
    witnessCloudMorton j ∈ halfOpenBox witnessBox :=
  witnessCellCenter_mem_halfOpenBox _

/-- Every point of `witnessCloudHilbert` lies in `halfOpenBox witnessBox`. -/
theorem witnessCloudHilbert_mem (j : Fin 8) :
    witnessCloudHilbert j ∈ halfOpenBox witnessBox :=
  witnessCellCenter_mem_halfOpenBox _

/-- `witnessCloudMorton` consists of 8 distinct 3D points. -/
theorem witnessCloudMorton_injective : Function.Injective witnessCloudMorton := by
  intro a b hab
  have h1 := (mortonEquiv 2).symm.injective (witnessCellCenter_injective hab)
  exact witnessCodes_strictMono.injective (congrArg Fin.val h1)

/-- `witnessCloudHilbert` consists of 8 distinct 3D points. -/
theorem witnessCloudHilbert_injective : Function.Injective witnessCloudHilbert := by
  intro a b hab
  have h1 := (hilbertEquiv 2).symm.injective (witnessCellCenter_injective hab)
  exact witnessCodes_strictMono.injective (congrArg Fin.val h1)

/-- `witnessCloudMorton` is sorted in non-decreasing 3D Morton order. -/
theorem witnessCloudMorton_sorted :
    Monotone fun j ↦
      (mortonEncode 2 (discretizePoint witnessBox 2 (witnessCloudMorton j)
        (witnessCloudMorton_mem j))).val := by
  intro a b hab
  dsimp only
  have hval : ∀ j, (mortonEncode 2 (discretizePoint witnessBox 2 (witnessCloudMorton j)
      (witnessCloudMorton_mem j))).val = (witnessCodes j).val := by
    intro j
    have hdisc : discretizePoint witnessBox 2 (witnessCloudMorton j)
        (witnessCloudMorton_mem j) = (mortonEquiv 2).symm (witnessCodes j) :=
      discretizePoint_witnessCellCenter _
    rw [hdisc, ← mortonEquiv_apply, (mortonEquiv 2).apply_symm_apply]
  rw [hval a, hval b]
  exact witnessCodes_strictMono.monotone hab

/-- `witnessCloudHilbert` is sorted in non-decreasing 3D Hilbert order. -/
theorem witnessCloudHilbert_sorted :
    Monotone fun j ↦
      (hilbertEncode 2 (discretizePoint witnessBox 2 (witnessCloudHilbert j)
        (witnessCloudHilbert_mem j))).val := by
  intro a b hab
  dsimp only
  have hval : ∀ j, (hilbertEncode 2 (discretizePoint witnessBox 2 (witnessCloudHilbert j)
      (witnessCloudHilbert_mem j))).val = (witnessCodes j).val := by
    intro j
    have hdisc : discretizePoint witnessBox 2 (witnessCloudHilbert j)
        (witnessCloudHilbert_mem j) = (hilbertEquiv 2).symm (witnessCodes j) :=
      discretizePoint_witnessCellCenter _
    rw [hdisc, ← hilbertEquiv_apply, (hilbertEquiv 2).apply_symm_apply]
  rw [hval a, hval b]
  exact witnessCodes_strictMono.monotone hab

/-- Non-vacuity witness for box clamping, `boxDist = Metric.infDist`, boundary minimizer,
strict sub-octant containment, and strict sub-octant pruning (`GeometryKernels.lean`). -/
theorem nonvacuity_box_clamping_and_kernels :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 4, 4]
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 2]
    p ∉ openBox witnessBox ∧
    clampToBox witnessBox p = WithLp.toLp 2 ![8, 4, 4] ∧
    boxDist witnessBox p = 2 ∧
    Metric.infDist p (closedBox witnessBox) = 2 ∧
    clampToBox witnessBox p ∈ frontier (closedBox witnessBox) ∧
    boxContainedInKernel .sphere (subOctant witnessBox 0) c 4 ∧
    ¬ boxIntersectsKernel .sphere (subOctant witnessBox 7) c 1 := by
  dsimp only
  set p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![10, 4, 4]
  set c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 2, 2]
  have hp_not_open : p ∉ openBox witnessBox := by
    rw [mem_openBox_iff]
    intro h
    have h0 := (h 0).2
    change (10 : ℝ) < 8 at h0
    linarith
  have hclamp : clampToBox witnessBox p = WithLp.toLp 2 ![8, 4, 4] := by
    ext i
    rw [clampToBox_apply]
    fin_cases i
    · change min (max (10 : ℝ) 0) 8 = 8; norm_num
    · change min (max (4 : ℝ) 0) 8 = 4; norm_num
    · change min (max (4 : ℝ) 0) 8 = 4; norm_num
  have hsq : boxSqDist witnessBox p = 4 := by
    rw [boxSqDist_eq_sum, Fin.sum_univ_three]
    simp only [hclamp]
    change ((10 : ℝ) - 8) ^ 2 + (4 - 4) ^ 2 + (4 - 4) ^ 2 = 4
    norm_num
  have hdist : boxDist witnessBox p = 2 := by
    have hnn : 0 ≤ boxDist witnessBox p := boxDist_nonneg witnessBox p
    have hsq' : boxDist witnessBox p ^ 2 = 2 ^ 2 := by
      rw [← boxSqDist_eq_sq, hsq]; norm_num
    nlinarith
  have hinf : Metric.infDist p (closedBox witnessBox) = 2 := by
    rw [← boxDist_eq_infDist, hdist]
  have hfront : clampToBox witnessBox p ∈ frontier (closedBox witnessBox) :=
    clampToBox_mem_frontier_of_not_mem_openBox hp_not_open
  have hcont : boxContainedInKernel .sphere (subOctant witnessBox 0) c 4 := by
    rw [boxContainedInKernel_iff]
    intro q hq
    rw [mem_closedBox_iff] at hq
    rw [mem_kernelRegion_iff, kernelPredicate_sphere]
    have hlo : ∀ i : Fin 3, (subOctant witnessBox 0).lower i = 0 := by
      intro i
      rw [subOctant_lower]
      fin_cases i <;> simp [witnessBox]
    have hhi : ∀ i : Fin 3, (subOctant witnessBox 0).upper i = 4 := by
      intro i
      rw [subOctant_upper]
      fin_cases i <;> simp [witnessBox] <;> norm_num
    have hcoord : ∀ i : Fin 3, (q i - c i) ^ 2 ≤ 4 := by
      intro i
      have hb := hq i
      rw [hlo i, hhi i] at hb
      have hci : c i = 2 := by fin_cases i <;> rfl
      rw [hci]
      nlinarith
    have hsq_q : ‖q - c‖ ^ 2 < 4 ^ 2 := by
      rw [norm_sq_three]
      simp only [PiLp.sub_apply]
      linarith [hcoord 0, hcoord 1, hcoord 2]
    nlinarith [norm_nonneg (q - c)]
  have hprune : ¬ boxIntersectsKernel .sphere (subOctant witnessBox 7) c 1 := by
    rw [not_boxIntersectsKernel_iff_disjoint, Set.disjoint_left]
    intro q hq hker
    rw [mem_closedBox_iff] at hq
    rw [mem_kernelRegion_iff, kernelPredicate_sphere] at hker
    have hlo0 : (subOctant witnessBox 7).lower 0 = 4 := by
      rw [subOctant_lower, octCoordBit_zero]
      simp [witnessBox]
      norm_num
    have hq0 : 4 ≤ q 0 := hlo0 ▸ (hq 0).1
    have hc0 : c 0 = 2 := rfl
    have hsq_q : 4 ≤ ‖q - c‖ ^ 2 := by
      rw [norm_sq_three]
      simp only [PiLp.sub_apply, hc0]
      nlinarith [sq_nonneg (q 1 - c 1), sq_nonneg (q 2 - c 2)]
    nlinarith [norm_nonneg (q - c)]
  exact ⟨hp_not_open, hclamp, hdist, hinf, hfront, hcont, hprune⟩

/-- Non-vacuity witness separating 3D Morton (`¬ IsContinuousSFC`) and 3D Hilbert
(`IsContinuousSFC`) at `l = 2`, together with the reverse-SFC discontinuity at `l = 2`. -/
theorem nonvacuity_morton_hilbert_sfc :
    IsRecursiveSFC 2 (mortonEncode 2) ∧
    ¬ IsContinuousSFC (mortonEquiv 2) ∧
    IsRecursiveSFC 2 (hilbertEncode 2) ∧
    IsContinuousSFC (hilbertEquiv 2) ∧
    ∃ u v : Grid3D 2, gridL1Dist u v = 1 ∧
      2 ≤ Nat.dist (hilbertEncode 2 u).val (hilbertEncode 2 v).val := by
  refine ⟨isRecursiveSFC_morton 2, not_isContinuousSFC_morton (l := 2) (by decide),
    isRecursiveSFC_hilbert 2, isContinuousSFC_hilbert 2, ?_⟩
  obtain ⟨u, v, hdist, hgap⟩ := no_unit_step_reverse_sfc (l := 2) (by decide) (hilbertEquiv 2)
  exact ⟨u, v, hdist, by simpa only [hilbertEquiv_apply] using hgap⟩

/-- Non-vacuity witness for `buildLinearOctree` (Morton), fixed-radius queries (`neighboursLin`,
`neighboursPrune`, `neighboursStruct`), and non-empty proper kernel membership across all four
kernels (`sphere`, `circle`, `cube`, `square`). -/
theorem nonvacuity_morton_octree_and_queries :
    let t := buildLinearOctree witnessBox 2 2 (mortonEncode 2) (isRecursiveSFC_morton 2)
      witnessCloudMorton witnessCloudMorton_mem
    let c := witnessCloudMorton 0
    let P := Finset.univ.image witnessCloudMorton
    ValidLinearOctree witnessCloudMorton t ∧
    9 ≤ t.nodeCount ∧
    ∀ kind : KernelKind,
      (neighboursLin kind witnessCloudMorton c 3 t).toFinset.image witnessCloudMorton =
        searchKernel kind P c 3 ∧
      (neighboursPrune kind witnessCloudMorton c 3 t).toFinset.image witnessCloudMorton =
        searchKernel kind P c 3 ∧
      (flattenRanges 8 (neighboursStruct kind witnessCloudMorton c 3 t)).toFinset.image
          witnessCloudMorton =
        searchKernel kind P c 3 ∧
      c ∈ searchKernel kind P c 3 ∧
      witnessCloudMorton 7 ∉ searchKernel kind P c 3 := by
  dsimp only
  set t := buildLinearOctree witnessBox 2 2 (mortonEncode 2) (isRecursiveSFC_morton 2)
    witnessCloudMorton witnessCloudMorton_mem
  set c := witnessCloudMorton 0
  set P := Finset.univ.image witnessCloudMorton
  obtain ⟨hval, _, hrg⟩ := buildLinearOctree_valid witnessBox 2 2 (mortonEncode 2)
    (isRecursiveSFC_morton 2) witnessCloudMorton witnessCloudMorton_mem witnessCloudMorton_sorted
  have hnodes : 9 ≤ t.nodeCount :=
    buildLinearOctree_nine_le_nodeCount witnessBox 2 2 (by decide) (by decide) (mortonEncode 2)
      (isRecursiveSFC_morton 2) witnessCloudMorton witnessCloudMorton_mem
  refine ⟨hval, hnodes, fun kind ↦ ?_⟩
  have hc0 : c 0 = 1 := by
    have hg0 : (((mortonEquiv 2).symm (witnessCodes 0)) 0).val = 0 := by
      rw [mortonEquiv_symm_apply, mortonDecode_apply_zero]
      have hcode : (witnessCodes 0).val = 0 := rfl
      rw [hcode, mortonDecodeX_zero]
    change (2 * ((((mortonEquiv 2).symm (witnessCodes 0)) 0).val : ℝ) + 1) = 1
    rw [hg0]
    norm_num
  have h7x : 5 ≤ witnessCloudMorton 7 0 := by
    have hg7 : (((mortonEquiv 2).symm (witnessCodes 7)) 0).val = 3 := by
      rw [mortonEquiv_symm_apply, mortonDecode_apply_zero]
      have hcode : (witnessCodes 7).val = 60 := rfl
      rw [hcode, mortonDecodeX_eq 60, show 60 / 8 = 7 from rfl,
        mortonDecodeX_eq 7, show 7 / 8 = 0 from rfl, mortonDecodeX_zero]
    change (5 : ℝ) ≤ 2 * ((((mortonEquiv 2).symm (witnessCodes 7)) 0).val : ℝ) + 1
    rw [hg7]
    norm_num
  have hcin : c ∈ searchKernel kind P c 3 := by
    rw [mem_searchKernel_iff]
    refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, ?_⟩
    cases kind with
    | sphere => rw [kernelPredicate_sphere, sub_self, norm_zero]; norm_num
    | circle => rw [kernelPredicate_circle, sub_self, xyProj_zero, norm_zero]; norm_num
    | cube =>
      rw [kernelPredicate_cube, sub_self]
      change ‖(0 : Fin 3 → ℝ)‖ < 3
      rw [norm_zero]; norm_num
    | square =>
      rw [kernelPredicate_square, sub_self, xyProj_zero]
      change ‖(0 : Fin 3 → ℝ)‖ < 3
      rw [norm_zero]; norm_num
  have h7out : witnessCloudMorton 7 ∉ searchKernel kind P c 3 := by
    rw [mem_searchKernel_iff]
    intro ⟨_, hpred⟩
    have hdiff : 4 ≤ |witnessCloudMorton 7 0 - c 0| := by
      rw [hc0, abs_of_nonneg (by linarith)]
      linarith
    cases kind with
    | sphere =>
      rw [kernelPredicate_sphere] at hpred
      have hsq : (witnessCloudMorton 7 0 - c 0) ^ 2 ≤ ‖witnessCloudMorton 7 - c‖ ^ 2 := by
        rw [norm_sq_three]
        simp only [PiLp.sub_apply]
        nlinarith [sq_nonneg (witnessCloudMorton 7 1 - c 1),
          sq_nonneg (witnessCloudMorton 7 2 - c 2)]
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (witnessCloudMorton 7 0 - c 0), norm_nonneg (witnessCloudMorton 7 - c)]
    | circle =>
      rw [kernelPredicate_circle] at hpred
      have hsq : (witnessCloudMorton 7 0 - c 0) ^ 2 ≤ ‖xyProj (witnessCloudMorton 7 - c)‖ ^ 2 := by
        rw [norm_xyProj_sq]
        simp only [PiLp.sub_apply]
        nlinarith [sq_nonneg (witnessCloudMorton 7 1 - c 1)]
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (witnessCloudMorton 7 0 - c 0),
        norm_nonneg (xyProj (witnessCloudMorton 7 - c))]
    | cube =>
      rw [kernelPredicate_cube, norm_ofLp_lt_iff] at hpred
      have h0 := hpred.2 0
      simp only [PiLp.sub_apply] at h0
      linarith
    | square =>
      rw [kernelPredicate_square, norm_ofLp_lt_iff] at hpred
      have h0 := hpred.2 0
      rw [xyProj_apply_zero, PiLp.sub_apply] at h0
      linarith
  exact ⟨neighboursLin_image_eq_searchKernel kind c 3 hval hrg,
    neighboursPrune_image_eq_searchKernel kind c 3 hval hrg,
    neighboursStruct_image_eq_searchKernel kind c 3 hval hrg,
    hcin, h7out⟩

/-- Non-vacuity witness for the Hilbert linear octree (`≥ 9` nodes), exact `k = 3` best-first
kNN search (`linOctKNN`), and non-degenerate kNN locality histogram with `H₃(0) = 8`,
`∑ H₃(d) = 24`, and strictly positive variance and standard deviation (`0 < σ²`, `0 < σ`) for
Fisher-Pearson skewness `G₁`. -/
theorem nonvacuity_hilbert_octree_knn_and_histogram :
    let t := buildLinearOctree witnessBox 2 2 (hilbertEncode 2) (isRecursiveSFC_hilbert 2)
      witnessCloudHilbert witnessCloudHilbert_mem
    let nbrs : Fin 8 → Finset (Fin 8) :=
      fun i ↦ (linOctKNN witnessCloudHilbert t (witnessCloudHilbert i) 3).toFinset
    ValidLinearOctree witnessCloudHilbert t ∧
    9 ≤ t.nodeCount ∧
    (linOctKNN witnessCloudHilbert t (witnessCloudHilbert 0) 3).length = 3 ∧
    IsKNNSet witnessCloudHilbert (witnessCloudHilbert 0) 3 (nbrs 0) ∧
    knnLocalityHistogram nbrs 0 = 8 ∧
    ∑ d ∈ Finset.range 8, knnLocalityHistogram nbrs d = 24 ∧
    0 < histVar 8 (knnLocalityHistogram nbrs) ∧
    0 < histStd 8 (knnLocalityHistogram nbrs) := by
  dsimp only
  set t := buildLinearOctree witnessBox 2 2 (hilbertEncode 2) (isRecursiveSFC_hilbert 2)
    witnessCloudHilbert witnessCloudHilbert_mem
  set nbrs : Fin 8 → Finset (Fin 8) :=
    fun i ↦ (linOctKNN witnessCloudHilbert t (witnessCloudHilbert i) 3).toFinset
  obtain ⟨hval, _, hrg⟩ := buildLinearOctree_valid witnessBox 2 2 (hilbertEncode 2)
    (isRecursiveSFC_hilbert 2) witnessCloudHilbert witnessCloudHilbert_mem
    witnessCloudHilbert_sorted
  have hnodes : 9 ≤ t.nodeCount :=
    buildLinearOctree_nine_le_nodeCount witnessBox 2 2 (by decide) (by decide) (hilbertEncode 2)
      (isRecursiveSFC_hilbert 2) witnessCloudHilbert witnessCloudHilbert_mem
  obtain ⟨hlen0, _, _, _⟩ := linOctKNN_correct hval hrg (witnessCloudHilbert 0) 3
  have hknn0 : IsKNNSet witnessCloudHilbert (witnessCloudHilbert 0) 3 (nbrs 0) :=
    linOctKNN_toFinset_isKNNSet hval hrg (witnessCloudHilbert 0) 3
  obtain ⟨hH0, hHsum, _⟩ := knnLocalityHistogram_linOctKNN_properties (k := 3)
    witnessCloudHilbert_injective hval hrg (by decide) (by decide)
  have hself : ∀ i : Fin 8, i ∈ nbrs i := fun i ↦
    self_mem_of_isKNNSet witnessCloudHilbert_injective (by decide)
      (linOctKNN_toFinset_isKNNSet hval hrg (witnessCloudHilbert i) 3)
  have hcard : ∀ i : Fin 8, (nbrs i).card = 3 := fun i ↦ by
    have hc := (isKNNSet_iff.mp (linOctKNN_toFinset_isKNNSet hval hrg (witnessCloudHilbert i) 3)).1
    simpa using hc
  obtain ⟨hvar, hstd⟩ := histVar_pos_of_knnLocalityHistogram (k := 3) (by decide) (by decide)
    hself hcard
  exact ⟨hval, hnodes, by simpa using hlen0, hknn0, hH0, hHsum, hvar, hstd⟩

end

end Papers.arxiv_2603_06771
