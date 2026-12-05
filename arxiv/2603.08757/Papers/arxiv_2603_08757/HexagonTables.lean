module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna B. Romanowska, Jonathan D. H. Smith,
   Anna Zamojska-Dzienio, "On the intrinsic geometry of polyhedra: Convex polygon coordinates",
   arXiv:2603.08757, https://arxiv.org/abs/2603.08757v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/
public import Papers.arxiv_2603_08757.ArealFunctions
public import Papers.arxiv_2603_08757.RegionIdentification
public import Papers.arxiv_2603_08757.DihedralDecompositions
public import Papers.arxiv_2603_08757.ChordalCoordinates
public import Papers.arxiv_2603_08757.CartographicCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Quadrilateral and Hexagon Carriers, Vertex/Chord Tables, and Parsing Trees

Concrete planar quadrilateral and hexagon carriers, vertex/chord and triangle/chord sign tables,
the coproduct parsing tree of the $2^3$ hexagon decomposition, and exact chordal and cartographic
coordinates for the worked examples of Romanowska, Smith, and Zamojska-Dzienio
(`arXiv:2603.08757v1`).

## Main declarations

* `Papers.arxiv_2603_08757.quadPoly`, `Papers.arxiv_2603_08757.isStrictlyPosConvex_quadPoly`,
  `Papers.arxiv_2603_08757.quadPointA`, `Papers.arxiv_2603_08757.regions_quadDecompDiag02`,
  `Papers.arxiv_2603_08757.regions_quadDecompDiag13`,
  `Papers.arxiv_2603_08757.coe_chordalCoord_quadPointA_diag02`,
  `Papers.arxiv_2603_08757.coe_chordalCoord_quadPointA_diag13`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_quadPointA`.
* `Papers.arxiv_2603_08757.hexPoly`, `Papers.arxiv_2603_08757.isStrictlyPosConvex_hexPoly`,
  `Papers.arxiv_2603_08757.vertexChordSign_hexPoly_fan`,
  `Papers.arxiv_2603_08757.vertexChordSign_hexPoly_zigzag`,
  `Papers.arxiv_2603_08757.vertexChordSign_hexPoly_central`.
* `Papers.arxiv_2603_08757.toBinaryTree_hexDecompCentral`,
  `Papers.arxiv_2603_08757.hexCentralTriangleCode`,
  `Papers.arxiv_2603_08757.hexCentral_triangleChordTable`.
* `Papers.arxiv_2603_08757.hexPointA`, `Papers.arxiv_2603_08757.hexPointB`,
  `Papers.arxiv_2603_08757.hexPointC`,
  `Papers.arxiv_2603_08757.hexCentralHasCode_hexPointA_iff`,
  `Papers.arxiv_2603_08757.hexCentralHasCode_hexPointB_iff`,
  `Papers.arxiv_2603_08757.hexCentralHasCode_hexPointC_iff`,
  `Papers.arxiv_2603_08757.coe_chordalCoord_hexPointA_central`,
  `Papers.arxiv_2603_08757.coe_chordalCoord_hexPointB_central`,
  `Papers.arxiv_2603_08757.coe_chordalCoord_hexPointC_central`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_hexPointA_central`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_hexPointB_central`,
  `Papers.arxiv_2603_08757.coe_cartographicCoord_hexPointC_central`.

## Source correspondence

* `arXiv:2603.08757v1` (`BACPCem_4.tex`):
  - `\label{X:ChordFun}`, `\label{X:CartoCDS}`: `quadPoly`, `quadPointA`,
    `coe_chordalCoord_quadPointA_diag02`, `coe_chordalCoord_quadPointA_diag13`,
    `coe_cartographicCoord_quadPointA`.
  - `\label{F:HexDcomp}`, `\label{T:vertchrd}`: `hexPoly`, `vertexChordSign_hexPoly_fan`,
    `vertexChordSign_hexPoly_zigzag`, `vertexChordSign_hexPoly_central`.
  - `\label{23PrsTre}`, `\label{T:VerChTab}`:
    `toBinaryTree_hexDecompCentral`, `hexCentral_rootSplit_arealSigns`,
    `hexCentral_leftSplit_arealSigns_04`, `hexCentral_leftSplit_arealSigns_24`,
    `hexCentral_triangleChordTable`.
  - `\label{SSS:SoSamCom}`, `\label{E:averaged}`:
    `hexPointA`, `hexPointB`, `hexPointC`, `two_mul_arealFun_hexPoly_*_det3`,
    `hexCentralHasCode_hexPoint*_iff`, `coe_chordalCoord_hexPoint*`,
    `coe_cartographicCoord_hexPoint*_central`.

## Formalization Notes

None.
-/
public section
namespace Papers.arxiv_2603_08757
open EuclideanGeometry Finset Set
open scoped EuclideanGeometry
private lemma plane_ext' {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma mem_tri_hull {n : ℕ} (poly : Polygon Plane n) (τ : OrientedRegion n) (a b c : ℝ)
    {x : Plane} (hx : x = a • poly τ.1.1 + b • poly τ.1.2.1 + c • poly τ.1.2.2)
    (hw : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 := by norm_num) : x ∈ τ.hull poly := by
  rw [hx, OrientedRegion.hull_def, show a • poly τ.1.1 + b • poly τ.1.2.1 + c • poly τ.1.2.2 =
    univ.centerMass ![a, b, c] (τ.triVerts poly) from by rw [centerMass_eq_of_sum_1 _ _
      (by rw [Fin.sum_univ_three]; exact hw.2.2.2), Fin.sum_univ_three]; simp [add_assoc]]
  exact (convex_convexHull ℝ _).centerMass_mem (fun i _ ↦ by fin_cases i <;> simp [hw.1, hw.2.1,
    hw.2.2.1]) (by rw [Fin.sum_univ_three]; simp; linarith [hw.2.2.2]) fun i _ ↦
    subset_convexHull ℝ _ ⟨i, rfl⟩
private lemma chordal_tri_eval {n : ℕ} {poly : Polygon Plane n}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (δ : ChordalDecomposition n)
    (τ0 τ1 τ2 : Fin n) {h01 : τ0 < τ1} {h12 : τ1 < τ2}
    (hτ : OrientedRegion.mk' τ0 τ1 τ2 h01 h12 ∈ δ.regions) (a : poly.hull ℝ) (w0 w1 w2 : ℝ)
    (tgt : Fin n → ℝ) (v : Fin n) (hw : a.1 = w0 • poly τ0 + w1 • poly τ1 + w2 • poly τ2)
    (htgt : ∀ u, (if u = τ0 then w0 else if u = τ1 then w1 else if u = τ2 then w2 else 0) =
      tgt u := by intro u; fin_cases u <;> simp)
    (hb : 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧ w0 + w1 + w2 = 1 := by norm_num) :
    (chordalCoord poly hpoly δ v a : ℝ) = tgt v := by
  let τ := OrientedRegion.mk' τ0 τ1 τ2 h01 h12; have hpos := τ.signedArea_pos hpoly
  have hw' : a.1 = w0 • poly τ.1.1 + w1 • poly τ.1.2.1 + w2 • poly τ.1.2.2 := by simpa [τ] using hw
  rw [coe_chordalCoord_eq_regionCoordReal poly hpoly δ hτ ((τ.mem_subHull_iff poly).mpr
    (mem_tri_hull poly τ w0 w1 w2 hw' hb)) v, regionCoordReal_def]
  have hwsum : ∑ j : Fin 3, ![w0, w1, w2] j = 1 := by rw [Fin.sum_univ_three]; exact hb.2.2.2
  have hc (i : Fin 3) : triangleArealCoord (τ.triVerts poly) i a.1 = ![w0, w1, w2] i := by
    rw [triangleArealCoord_eq_affineBasis_coord hpos, show a.1 = univ.affineCombination ℝ
      (triangleAffineBasis hpos) ![w0, w1, w2] from by rw [
        univ.affineCombination_eq_linear_combination _ _ hwsum, Fin.sum_univ_three, hw']; simp [τ,
        add_assoc]]
    exact (triangleAffineBasis hpos).coord_apply_combination_of_mem (mem_univ i) hwsum
  simpa [τ, hc 0, hc 1, hc 2] using htgt v
private lemma isConvex_of_dec {n : ℕ} (poly : Polygon Plane n) (h3 : 3 ≤ n)
    (h : ∀ i k : Fin n, k ≠ i → k ≠ finRotate n i →
      0 < stdPlaneOrientation.areaForm (poly (finRotate n i) - poly i) (poly k - poly i)) :
    poly.IsStrictlyPosConvex stdPlaneOrientation := ⟨h3, fun i k h1 h2 ↦ by
  simpa [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, vsub_eq_sub] using h i k h1 h2⟩
private lemma mem_reg_of_adj {n : ℕ} (δ : ChordalDecomposition n) (a b c : Fin n)
    (hab : a < b := by decide) (hbc : b < c := by decide)
    (hadj : ((SimpleGraph.cycleGraph n).Adj a b ∨ s(a, b) ∈ δ.chords) ∧
      ((SimpleGraph.cycleGraph n).Adj b c ∨ s(b, c) ∈ δ.chords) ∧
      ((SimpleGraph.cycleGraph n).Adj a c ∨ s(a, c) ∈ δ.chords) := by
        refine ⟨?_, ?_, ?_⟩ <;> first | exact .inl (by decide) | exact .inr (by simp)) :
    OrientedRegion.mk' a b c hab hbc ∈ δ.regions := by
  simp [δ.mem_regions_iff, hadj.1, hadj.2.1, hadj.2.2]
/-! ### Concrete Quadrilateral Carrier and Region Sets -/
/-- Quad `(0,0),(1,0),(0,1),(-1,1/2)`. -/ noncomputable def quadPoly : Polygon Plane 4 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[-1, 2⁻¹]]⟩
/-- `quadPoly` def. -/ theorem quadPoly_def : quadPoly =
    ⟨![!₂[0, 0], !₂[1, 0], !₂[0, 1], !₂[-1, 2⁻¹]]⟩ := by rfl
@[simp] theorem quadPoly_zero : quadPoly 0 = !₂[0, 0] := by rfl
@[simp] theorem quadPoly_one : quadPoly 1 = !₂[1, 0] := by rfl
@[simp] theorem quadPoly_two : quadPoly 2 = !₂[0, 1] := by rfl
@[simp] theorem quadPoly_three : quadPoly 3 = !₂[-1, 2⁻¹] := by rfl
/-- Affine relation on `quadPoly`. -/ theorem quadPoly_zero_eq_affine_comb : quadPoly 0 =
    (2 / 3 : ℝ) • quadPoly 1 - (1 / 3 : ℝ) • quadPoly 2 + (2 / 3 : ℝ) • quadPoly 3 :=
  plane_ext' (by simp) (by simp; norm_num)
/-- `quadPoly` convex. -/ theorem isStrictlyPosConvex_quadPoly :
    quadPoly.IsStrictlyPosConvex stdPlaneOrientation :=
  isConvex_of_dec quadPoly (by decide) fun i k h1 h2 ↦ by
    rw [stdPlaneOrientation_areaForm_apply]; fin_cases i <;> fin_cases k <;>
      first | exact (h1 (by decide)).elim | exact (h2 (by decide)).elim | norm_num
/-- Extremes of `quadPoly`. -/ theorem extremePoints_hull_quadPoly :
    (quadPoly.hull ℝ).extremePoints ℝ = quadPoly.vertexSet :=
  isStrictlyPosConvex_quadPoly.extremePoints_hull
/-- Sample `(0,3/8)`. -/ noncomputable def quadPointAVec : Plane := !₂[0, 3 / 8]
/-- `quadPointAVec` def. -/ theorem quadPointAVec_def : quadPointAVec = !₂[0, 3 / 8] := by rfl
/-- Barycenter `a`. -/ theorem quadPointAVec_eq_barycenter : quadPointAVec = ∑ i : Fin 4,
    (4⁻¹ : ℝ) • quadPoly i := plane_ext' (by rw [Fin.sum_univ_four]; simp [quadPointAVec])
  (by rw [Fin.sum_univ_four]; simp [quadPointAVec]; norm_num)
/-- `a ∈ quadPoly.hull ℝ`. -/ theorem quadPointAVec_mem_hull : quadPointAVec ∈ quadPoly.hull ℝ :=
  OrientedRegion.hull_subset_polygon_hull _ quadPoly (mem_tri_hull quadPoly
    (OrientedRegion.mk' 0 1 2 (by decide) (by decide)) (5/8) 0 (3/8)
    (plane_ext' (by simp [quadPointAVec]) (by simp [quadPointAVec])))
/-- Bundled `a`. -/ noncomputable def quadPointA : quadPoly.hull ℝ := ⟨_, quadPointAVec_mem_hull⟩
@[simp] theorem coe_quadPointA : (quadPointA : Plane) = quadPointAVec := by rfl
private lemma rp4 (δ : ChordalDecomposition 4) {a b : OrientedRegion 4} (ha : a ∈ δ.regions)
    (hb : b ∈ δ.regions) (hne : a.1 ≠ b.1 := by simp) : δ.regions = {a, b} :=
  (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb]) (by
    rw [ChordalDecomposition.card_regions (by decide) δ,
      card_pair fun e ↦ hne (congrArg Subtype.val e)])).symm
/-- Regions `diag02`. -/ theorem regions_quadDecompDiag02 :
    quadDecompDiag02.regions = {OrientedRegion.mk' 0 1 2 (by decide) (by decide),
      OrientedRegion.mk' 0 2 3 (by decide) (by decide)} :=
  rp4 quadDecompDiag02 (mem_reg_of_adj _ 0 1 2) (mem_reg_of_adj _ 0 2 3)
/-- Regions `diag13`. -/ theorem regions_quadDecompDiag13 :
    quadDecompDiag13.regions = {OrientedRegion.mk' 0 1 3 (by decide) (by decide),
      OrientedRegion.mk' 1 2 3 (by decide) (by decide)} :=
  rp4 quadDecompDiag13 (mem_reg_of_adj _ 0 1 3) (mem_reg_of_adj _ 1 2 3)
/-- `0 2` at `a`. -/ theorem arealFun_quadPoly_02_quadPointA :
    arealFun quadPoly 0 2 quadPointA = 0 := by
  have h := two_mul_arealFun_eq_coord quadPoly 0 2 quadPointA; simp [quadPointAVec] at h; linarith
/-- `1 3` at `a`. -/ theorem arealFun_quadPoly_13_quadPointA :
    arealFun quadPoly 1 3 quadPointA = -(1 / 8) := by
  have h := two_mul_arealFun_eq_coord quadPoly 1 3 quadPointA; simp [quadPointAVec] at h; linarith
/-- Comb `diag02`. -/ theorem quadPointAVec_eq_comb_diag02 : quadPointAVec =
    (5 / 8 : ℝ) • quadPoly 0 + (3 / 8 : ℝ) • quadPoly 2 :=
  plane_ext' (by simp [quadPointAVec]) (by simp [quadPointAVec])
/-- Comb `diag13`. -/ theorem quadPointAVec_eq_comb_diag13 : quadPointAVec =
    (5 / 12 : ℝ) • quadPoly 1 + (2 / 12 : ℝ) • quadPoly 2 + (5 / 12 : ℝ) • quadPoly 3 :=
  plane_ext' (by simp [quadPointAVec]) (by simp [quadPointAVec]; norm_num)
/-- `a ∈ diag02 inter`. -/ theorem quadPointAVec_mem_diag02_inter :
    quadPointAVec ∈ (OrientedRegion.mk' (0 : Fin 4) 1 2 (by decide) (by decide)).hull quadPoly ∩
      (OrientedRegion.mk' (0 : Fin 4) 2 3 (by decide) (by decide)).hull quadPoly :=
  ⟨mem_tri_hull quadPoly _ (5/8) 0 (3/8) (by simp [quadPointAVec_eq_comb_diag02]),
    mem_tri_hull quadPoly _ (5/8) (3/8) 0 (by simp [quadPointAVec_eq_comb_diag02])⟩
/-- `a ∈ diag13 diff`. -/ theorem quadPointAVec_mem_diag13_diff :
    quadPointAVec ∈ (OrientedRegion.mk' (1 : Fin 4) 2 3 (by decide) (by decide)).hull quadPoly \
      (OrientedRegion.mk' (0 : Fin 4) 1 3 (by decide) (by decide)).hull quadPoly := by
  refine ⟨mem_tri_hull quadPoly _ (5/12) (2/12) (5/12) (by simp [quadPointAVec_eq_comb_diag13]),
    fun hm ↦ ?_⟩; let τ := OrientedRegion.mk' (0 : Fin 4) 1 3 (by decide) (by decide)
  have hp := τ.signedArea_pos isStrictlyPosConvex_quadPoly
  have h0 := (mem_convexHull_range_iff_triangleArealCoord_nonneg hp quadPointAVec).mp
    (OrientedRegion.hull_def τ quadPoly ▸ hm) 0
  rw [triangleArealCoord_def, show (0 - 1 : Fin 3) = 2 from rfl, show (0 + 1 : Fin 3) = 1 from rfl,
    show signedArea3 (τ.triVerts quadPoly 2) quadPointAVec (τ.triVerts quadPoly 1) = -(1 / 8)
      from by rw [← arealFun_quadPoly_13_quadPointA, arealFun_def, coe_quadPointA,
        ← signedArea3_rotate]; simp [τ]] at h0
  linarith [div_neg_of_neg_of_pos (show (-(1 / 8) : ℝ) < 0 by norm_num) hp]
/-- Chordal `diag02`. -/ theorem coe_chordalCoord_quadPointA_diag02 (v : Fin 4) :
    (chordalCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 v quadPointA : ℝ) =
      ![5 / 8, 0, 3 / 8, 0] v := chordal_tri_eval _ _ 0 1 2 (mem_reg_of_adj _ 0 1 2)
  quadPointA (5/8) 0 (3/8) _ v (by simp [quadPointAVec_eq_comb_diag02])
/-- Chordal `diag13`. -/ theorem coe_chordalCoord_quadPointA_diag13 (v : Fin 4) :
    (chordalCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag13 v quadPointA : ℝ) =
      ![0, 5 / 12, 2 / 12, 5 / 12] v := chordal_tri_eval _ _ 1 2 3 (mem_reg_of_adj _ 1 2 3)
  quadPointA (5/12) (2/12) (5/12) _ v quadPointAVec_eq_comb_diag13
/-- Cartographic `a`. -/ theorem coe_cartographicCoord_quadPointA (v : Fin 4) :
    (cartographicCoord quadPoly isStrictlyPosConvex_quadPoly quadDecompDiag02 v quadPointA : ℝ) =
      ![15 / 48, 10 / 48, 13 / 48, 10 / 48] v := by
  rw [coe_cartographicCoord_quadDecompDiag02, coe_chordalCoord_quadPointA_diag02,
    coe_chordalCoord_quadPointA_diag13]; fin_cases v <;> norm_num
/-! ### Concrete Hexagon Carrier, Vertex/Chord Table 2, and Convexity Helpers -/
private lemma avs6 {poly : Polygon Plane 6} (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    {j k : Fin 6} (hjk : j < k) (i : Fin 6) :
    SignType.sign (arealFun poly j k ⟨poly i, poly.apply_mem_hull ℝ i⟩) =
      if i = j ∨ i = k then 0 else if j < i ∧ i < k then -1 else 1 := by
  by_cases heq : i = j ∨ i = k
  · rcases heq with rfl | rfl <;> simp
  · push Not at heq; simp only [heq.1, heq.2, or_self, ↓reduceIte, arealFun_def]; split_ifs with hm
    · apply sign_neg; rw [← signedArea3_rotate (poly i) (poly j) (poly k), signedArea3_swap_12]
      linarith [signedArea3_pos_of_lt hpoly hm.1 hm.2]
    · apply sign_pos; rcases lt_or_gt_of_ne heq.1 with hlt | hgt
      · exact signedArea3_pos_of_lt hpoly hlt hjk
      · rw [signedArea3_rotate_twice]; exact signedArea3_pos_of_lt hpoly hjk
          (lt_of_le_of_ne (not_lt.mp fun h ↦ hm ⟨hgt, h⟩) heq.2.symm)
private lemma arealFun_bit_of_finset {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {j k : Fin 6} {S : Finset (Fin 6)}
    (b : Bool) (hjk : j < k := by decide)
    (hS : ∀ i ∈ S, if b then ¬ (j < i ∧ i < k) else j ≤ i ∧ i ≤ k := by decide)
    {x : poly.hull ℝ} (hx : x.1 ∈ convexHull ℝ (poly '' (S : Set (Fin 6)))) :
    if b then 0 ≤ arealFun poly j k x else arealFun poly j k x ≤ 0 := by
  have hs : x.1 ∈ {z : Plane | 0 ≤ (if b then (1 : ℝ) else -1) *
      signedArea3 z (poly j) (poly k)} := convexHull_min (by
    rintro _ ⟨i, hi, rfl⟩; have hg := avs6 hpoly hjk i; have hi' := hS i (mem_coe.mp hi)
    change 0 ≤ (if b then (1 : ℝ) else -1) * signedArea3 (poly i) (poly j) (poly k)
    rw [← arealFun_def poly j k ⟨poly i, poly.apply_mem_hull ℝ i⟩]
    by_cases h1 : i = j ∨ i = k
    · simp only [h1, ↓reduceIte] at hg; rw [sign_eq_zero_iff.mp hg]; simp
    · cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi' ⊢
      · have hm : j < i ∧ i < k := ⟨lt_of_le_of_ne hi'.1 (fun h ↦ h1 (.inl h.symm)),
          lt_of_le_of_ne hi'.2 (fun h ↦ h1 (.inr h))⟩
        simp only [h1, hm, ↓reduceIte] at hg; linarith [(sign_eq_neg_one_iff.mp hg).le]
      · simp only [h1, hi', ↓reduceIte] at hg; linarith [(sign_eq_one_iff.mp hg).le])
    (fun u hu v hv a b' _ _ hab ↦ by simp only [mem_ofPred_eq] at hu hv ⊢; rw [show a = 1 - b' by
      linarith, signedArea3_affine_first, show 1 - b' = a by linarith]; nlinarith) hx
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true, mem_ofPred_eq, arealFun_def] at hs ⊢ <;>
    linarith
/-- Hex `(2,1),(2,2),(1,2),(0,1),(0,0),(1,0)`. -/ noncomputable def hexPoly : Polygon Plane 6 :=
  ⟨![!₂[2, 1], !₂[2, 2], !₂[1, 2], !₂[0, 1], !₂[0, 0], !₂[1, 0]]⟩
/-- `hexPoly` def. -/ theorem hexPoly_def : hexPoly =
    ⟨![!₂[2, 1], !₂[2, 2], !₂[1, 2], !₂[0, 1], !₂[0, 0], !₂[1, 0]]⟩ := by rfl
@[simp] theorem hexPoly_zero : hexPoly 0 = !₂[2, 1] := by rfl
@[simp] theorem hexPoly_one : hexPoly 1 = !₂[2, 2] := by rfl
@[simp] theorem hexPoly_two : hexPoly 2 = !₂[1, 2] := by rfl
@[simp] theorem hexPoly_three : hexPoly 3 = !₂[0, 1] := by rfl
@[simp] theorem hexPoly_four : hexPoly 4 = !₂[0, 0] := by rfl
@[simp] theorem hexPoly_five : hexPoly 5 = !₂[1, 0] := by rfl
/-- `hexPoly` convex. -/ theorem isStrictlyPosConvex_hexPoly :
    hexPoly.IsStrictlyPosConvex stdPlaneOrientation :=
  isConvex_of_dec hexPoly (by decide) fun i k h1 h2 ↦ by
    rw [stdPlaneOrientation_areaForm_apply]; fin_cases i <;> fin_cases k <;>
      first | exact (h1 (by decide)).elim | exact (h2 (by decide)).elim | norm_num
private lemma sp6 (j k : Fin 6) (h1 : j < k := by decide)
    (h2 : ¬(j = 0 ∧ k = ⟨6 - 1, by decide⟩) := by decide) : StdPair j k := stdPair_of_lt h1 h2
/-- `0 2` StdPair. -/ theorem stdPair_hex_02 : StdPair (0 : Fin 6) 2 := sp6 0 2
/-- `0 3` StdPair. -/ theorem stdPair_hex_03 : StdPair (0 : Fin 6) 3 := sp6 0 3
/-- `0 4` StdPair. -/ theorem stdPair_hex_04 : StdPair (0 : Fin 6) 4 := sp6 0 4
/-- `2 5` StdPair. -/ theorem stdPair_hex_25 : StdPair (2 : Fin 6) 5 := sp6 2 5
/-- `3 5` StdPair. -/ theorem stdPair_hex_35 : StdPair (3 : Fin 6) 5 := sp6 3 5
/-- `2 4` StdPair. -/ theorem stdPair_hex_24 : StdPair (2 : Fin 6) 4 := sp6 2 4
private def vcsf (i a b : Fin 6) : SignType :=
  if i = a ∨ i = b then 0 else if a < i ∧ i < b then -1 else 1
private lemma vcs_triple {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (j₁ k₁ j₂ k₂ j₃ k₃ : Fin 6)
    (t : Fin 6 → SignType × SignType × SignType) (h1 : j₁ < k₁ := by decide)
    (h2 : j₂ < k₂ := by decide) (h3 : j₃ < k₃ := by decide)
    (ht : ∀ i : Fin 6, (vcsf i j₁ k₁, vcsf i j₂ k₂, vcsf i j₃ k₃) = t i := by decide)
    (i : Fin 6) : (SignType.sign (arealFun poly j₁ k₁ ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly j₂ k₂ ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly j₃ k₃ ⟨poly i, poly.apply_mem_hull ℝ i⟩)) = t i := by
  rw [avs6 hpoly h1, avs6 hpoly h2, avs6 hpoly h3]; exact ht i
/-- Fan table. -/ theorem vertexChordSign_hexDecompFan_of_convex {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 6) :
    (SignType.sign (arealFun poly 0 2 ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly 0 3 ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly 0 4 ⟨poly i, poly.apply_mem_hull ℝ i⟩)) = ![(0, 0, 0),
      (-1, -1, -1), (0, -1, -1), (1, 0, -1), (1, 1, 0), (1, 1, 1)] i :=
  vcs_triple hpoly 0 2 0 3 0 4 _ (i := i)
/-- Zigzag table. -/ theorem vertexChordSign_hexDecompZigzag_of_convex {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 6) :
    (SignType.sign (arealFun poly 0 2 ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly 2 5 ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly 3 5 ⟨poly i, poly.apply_mem_hull ℝ i⟩)) = ![(0, 1, 1),
      (-1, 1, 1), (0, 0, 1), (1, -1, 0), (1, -1, -1), (1, 0, 0)] i :=
  vcs_triple hpoly 0 2 2 5 3 5 _ (i := i)
/-- Central table. -/ theorem vertexChordSign_hexDecompCentral_of_convex {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (i : Fin 6) :
    (SignType.sign (arealFun poly 0 2 ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly 0 4 ⟨poly i, poly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun poly 2 4 ⟨poly i, poly.apply_mem_hull ℝ i⟩)) = ![(0, 0, 1),
      (-1, -1, 1), (0, -1, 0), (1, -1, -1), (1, 0, 0), (1, 1, 1)] i :=
  vcs_triple hpoly 0 2 0 4 2 4 _ (i := i)
/-- Fan on `hexPoly`. -/ theorem vertexChordSign_hexPoly_fan (i : Fin 6) :
    (SignType.sign (arealFun hexPoly 0 2 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun hexPoly 0 3 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun hexPoly 0 4 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩)) = ![(0, 0, 0),
      (-1, -1, -1), (0, -1, -1), (1, 0, -1), (1, 1, 0), (1, 1, 1)] i :=
  vertexChordSign_hexDecompFan_of_convex isStrictlyPosConvex_hexPoly i
/-- Zigzag on `hexPoly`. -/ theorem vertexChordSign_hexPoly_zigzag (i : Fin 6) :
    (SignType.sign (arealFun hexPoly 0 2 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun hexPoly 2 5 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun hexPoly 3 5 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩)) = ![(0, 1, 1),
      (-1, 1, 1), (0, 0, 1), (1, -1, 0), (1, -1, -1), (1, 0, 0)] i :=
  vertexChordSign_hexDecompZigzag_of_convex isStrictlyPosConvex_hexPoly i
/-- Central on `hexPoly`. -/ theorem vertexChordSign_hexPoly_central (i : Fin 6) :
    (SignType.sign (arealFun hexPoly 0 2 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun hexPoly 0 4 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩),
      SignType.sign (arealFun hexPoly 2 4 ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩)) = ![(0, 0, 1),
      (-1, -1, 1), (0, -1, 0), (1, -1, -1), (1, 0, 0), (1, 1, 1)] i :=
  vertexChordSign_hexDecompCentral_of_convex isStrictlyPosConvex_hexPoly i
private lemma hve (j k i : Fin 6) (tgt : Fin 6 → ℝ) (ht : ∀ u : Fin 6, 2⁻¹ *
    ((hexPoly j 0 - hexPoly u 0) * (hexPoly k 1 - hexPoly u 1) - (hexPoly j 1 - hexPoly u 1) *
    (hexPoly k 0 - hexPoly u 0)) = tgt u := by intro u; fin_cases u <;> (dsimp [hexPoly]; norm_num))
    : arealFun hexPoly j k ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = tgt i :=
  (arealFun_def _ _ _ _).trans ((signedArea3_eq_coord _ _ _).trans (ht i))
/-- `0 2` on `hexPoly`. -/ theorem arealFun_hexPoly_02_vertices (i : Fin 6) : arealFun hexPoly 0 2
    ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = ![0, -(1 / 2), 0, 1, 3 / 2, 1] i := hve 0 2 i _
/-- `0 3` on `hexPoly`. -/ theorem arealFun_hexPoly_03_vertices (i : Fin 6) : arealFun hexPoly 0 3
    ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = ![0, -1, -1, 0, 1, 1] i := hve 0 3 i _
/-- `0 4` on `hexPoly`. -/ theorem arealFun_hexPoly_04_vertices (i : Fin 6) : arealFun hexPoly 0 4
    ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = ![0, -1, -(3 / 2), -1, 0, 1 / 2] i := hve 0 4 i _
/-- `2 5` on `hexPoly`. -/ theorem arealFun_hexPoly_25_vertices (i : Fin 6) : arealFun hexPoly 2 5
    ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = ![1, 1, 0, -1, -1, 0] i := hve 2 5 i _
/-- `3 5` on `hexPoly`. -/ theorem arealFun_hexPoly_35_vertices (i : Fin 6) : arealFun hexPoly 3 5
    ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = ![1, 3 / 2, 1, 0, -(1 / 2), 0] i := hve 3 5 i _
/-- `2 4` on `hexPoly`. -/ theorem arealFun_hexPoly_24_vertices (i : Fin 6) : arealFun hexPoly 2 4
    ⟨hexPoly i, hexPoly.apply_mem_hull ℝ i⟩ = ![3 / 2, 1, 0, -(1 / 2), 0, 1] i := hve 2 4 i _
/-- Zigzag row `⟨4|`. -/ theorem hexPoly_three_zigzag_lines : LiesLeftOfLine hexPoly 0 2 (hexPoly 3)
    ∧ LiesRightOfLine hexPoly 2 5 (hexPoly 3) ∧ hexPoly 3 ∈ directedLine hexPoly 3 5 :=
  ⟨(liesLeftOfLine_iff_arealFun_pos hexPoly 0 2 ⟨hexPoly 3, hexPoly.apply_mem_hull ℝ 3⟩).mpr
      (by rw [arealFun_hexPoly_02_vertices 3]; norm_num),
    (liesRightOfLine_iff_arealFun_neg hexPoly 2 5 ⟨hexPoly 3, hexPoly.apply_mem_hull ℝ 3⟩).mpr
      (by rw [arealFun_hexPoly_25_vertices 3]; norm_num),
    by rw [directedLine_def]; exact subset_affineSpan ℝ _ (Or.inl rfl)⟩
/-! ### Coproduct Parsing Tree, Recursive Areal Splits, and Triangle/Chord Table 3 -/
private lemma r4_eq (δ : ChordalDecomposition 6) {a b c d : OrientedRegion 6}
    (ha : a ∈ δ.regions) (hb : b ∈ δ.regions) (hc : c ∈ δ.regions) (hd : d ∈ δ.regions)
    (hne : a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ a.1 ≠ d.1 ∧ b.1 ≠ c.1 ∧ b.1 ≠ d.1 ∧ c.1 ≠ d.1 := by simp) :
    δ.regions = {a, b, c, d} := by
  have n {x y : OrientedRegion 6} (h : x.1 ≠ y.1) : x ≠ y := fun e ↦ h (congrArg Subtype.val e)
  have hc4 : ({a, b, c, d} : Finset (OrientedRegion 6)).card = 4 := by rw [card_insert_of_notMem
    (by simp [n hne.1, n hne.2.1, n hne.2.2.1]), card_insert_of_notMem (by simp [n hne.2.2.2.1,
    n hne.2.2.2.2.1]), card_pair (n hne.2.2.2.2.2)]
  exact (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb, hc, hd])
    (by rw [ChordalDecomposition.card_regions (by decide) δ, hc4])).symm
/-- Regions `hexDecompCentral`. -/ theorem regions_hexDecompCentral :
    hexDecompCentral.regions = {OrientedRegion.mk' 0 1 2 (by decide) (by decide),
      OrientedRegion.mk' 0 2 4 (by decide) (by decide),
      OrientedRegion.mk' 0 4 5 (by decide) (by decide),
      OrientedRegion.mk' 2 3 4 (by decide) (by decide)} :=
  r4_eq hexDecompCentral (mem_reg_of_adj _ 0 1 2) (mem_reg_of_adj _ 0 2 4)
    (mem_reg_of_adj _ 0 4 5) (mem_reg_of_adj _ 2 3 4)
/-- Regions `hexDecompCentralAlt`. -/ theorem regions_hexDecompCentralAlt :
    hexDecompCentralAlt.regions = {OrientedRegion.mk' 0 1 5 (by decide) (by decide),
      OrientedRegion.mk' 1 2 3 (by decide) (by decide),
      OrientedRegion.mk' 1 3 5 (by decide) (by decide),
      OrientedRegion.mk' 3 4 5 (by decide) (by decide)} :=
  r4_eq hexDecompCentralAlt (mem_reg_of_adj _ 0 1 5) (mem_reg_of_adj _ 1 2 3)
    (mem_reg_of_adj _ 1 3 5) (mem_reg_of_adj _ 3 4 5)
/-- `(0,2,4)` no external side. -/ theorem no_external_side_central_region :
    ∀ e ∈ (OrientedRegion.mk' (0 : Fin 6) 2 4 (by decide) (by decide)).sides,
      e ∉ (SimpleGraph.cycleGraph 6).edgeSet := fun e he hm ↦ by
  simp only [OrientedRegion.mem_sides_iff, OrientedRegion.val_mk'] at he
  rcases he with rfl | rfl | rfl <;> rw [SimpleGraph.mem_edgeSet] at hm <;> revert hm <;> decide
private lemma base3 (δ : ChordalDecomposition 3) : δ.baseApex = 2 := Fin.ext <| by
  change δ.baseApex.val = 2
  rcases δ.baseApex_cases with ⟨_, h⟩ | ⟨_, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ <;> omega
private lemma tree3 (δ : ChordalDecomposition 3) : δ.toBinaryTree 3 = .node () .nil .nil := by
  have h2 : δ.baseApex.val = 2 := congrArg Fin.val (base3 δ)
  rw [ChordalDecomposition.toBinaryTree_add_three, ← ChordalDecomposition.toBinaryTree_castCongr
    (show 0 + 4 - δ.baseApex.val = 2 by omega), ← ChordalDecomposition.toBinaryTree_castCongr h2,
    ChordalDecomposition.toBinaryTree_two, ChordalDecomposition.toBinaryTree_two]
private lemma castTree {a b : ℕ} (h : a = b) (δ : ChordalDecomposition a) :
    (h ▸ δ).toBinaryTree b = δ.toBinaryTree a := by subst h; rfl
private lemma baseC : hexDecompCentral.baseApex = 2 := by
  symm; rw [ChordalDecomposition.eq_baseApex_iff]; exact ⟨by decide,
    (ChordalDecomposition.fullGraph_adj_zero_iff _ (by decide)).mpr (by simp),
    (ChordalDecomposition.fullGraph_adj_one_iff _ (by decide)).mpr (by simp)⟩
private lemma h5C : 3 + 4 - hexDecompCentral.baseApex.val = 5 := congrArg Fin.val baseC ▸ rfl
private noncomputable def hCL : ChordalDecomposition 5 := h5C ▸ hexDecompCentral.leftDecomp
private lemma lSubC (a : Fin 5) : ChordalDecomposition.leftSubVert hexDecompCentral.baseApex
    (Fin.cast h5C.symm a) = ![0, 2, 3, 4, 5] a := by
  have hb : hexDecompCentral.baseApex.val = 2 := congrArg Fin.val baseC
  ext; fin_cases a <;> simp [ChordalDecomposition.val_leftSubVert, hb]
private lemma baseCL : hCL.baseApex = 3 := by
  have hm : ∀ {k : ℕ} (hk : k = 5) (δ : ChordalDecomposition k) (e : Sym2 (Fin 5)),
      e ∈ (hk ▸ δ).chords ↔ e.map (Fin.cast hk.symm) ∈ δ.chords := by rintro _ rfl _; simp
  have hch (a : Fin 5) (ha : a = 0 ∨ a = 1) : s(a, 3) ∈ hCL.chords := by
    rw [hCL, hm, ChordalDecomposition.mem_chords_leftDecomp, Sym2.map_map, Sym2.map_mk, mem_erase,
      Function.comp_apply, Function.comp_apply, lSubC, lSubC, baseC]
    rcases ha with rfl | rfl <;> simp [chords_hexDecompCentral]
  symm; rw [ChordalDecomposition.eq_baseApex_iff]; exact ⟨by decide,
    (ChordalDecomposition.fullGraph_adj_zero_iff _ (by decide)).mpr (.inr (hch 0 (.inl rfl))),
    (ChordalDecomposition.fullGraph_adj_one_iff _ (by decide)).mpr (.inr (hch 1 (.inr rfl)))⟩
/-- Coproduct tree (`2^3`). -/ theorem toBinaryTree_hexDecompCentral : hexDecompCentral.toBinaryTree
    6 = .node () (.node () (.node () .nil .nil) (.node () .nil .nil)) .nil := by
  have h0 : hexDecompCentral.baseApex.val = 2 := congrArg Fin.val baseC
  have hL : hCL.baseApex.val = 3 := congrArg Fin.val baseCL
  rw [ChordalDecomposition.toBinaryTree_add_three]; congr 1
  · rw [← castTree h5C]; change hCL.toBinaryTree 5 = _
    rw [ChordalDecomposition.toBinaryTree_add_three]; congr 1 <;>
      rw [← ChordalDecomposition.toBinaryTree_castCongr (by rw [hL])] <;> exact tree3 _
  · rw [← ChordalDecomposition.toBinaryTree_castCongr h0, ChordalDecomposition.toBinaryTree_two]
/-- Valid words (`2^3`). -/ theorem parseTreeWords_hexDecompCentral : parseTreeWords
    (hexDecompCentral.toBinaryTree 6) = {[], [.left], [.left, .left], [.left, .right]} := by
  rw [toBinaryTree_hexDecompCentral]; ext w; rw [mem_parseTreeWords]
  rcases w with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> simp
private lemma liftL {m nL : ℕ} (δ : ChordalDecomposition (m + 3)) (hL : m + 4 - δ.baseApex.val =
    nL) (w : List ParseDir) (hw : ParseTreeValidWord (δ.toBinaryTree (m + 3)) (.left :: w))
    (hw' : ParseTreeValidWord ((hL ▸ δ.leftDecomp).toBinaryTree nL) w) :
    (δ.regionAt (.left :: w) hw).sides = ((hL ▸ δ.leftDecomp).regionAt w hw').sides.image
      (Sym2.map fun i : Fin nL ↦ ChordalDecomposition.leftSubVert δ.baseApex (Fin.cast hL.symm i))
    := by subst hL; simp [ChordalDecomposition.regionAt_cons_left,
      ChordalDecomposition.liftLeftRegion_sides]
private lemma liftR {m nR : ℕ} (δ : ChordalDecomposition (m + 3)) (hR : δ.baseApex.val = nR)
    (w : List ParseDir) (hw : ParseTreeValidWord (δ.toBinaryTree (m + 3)) (.right :: w))
    (hw' : ParseTreeValidWord ((hR ▸ δ.rightDecomp).toBinaryTree nR) w) :
    (δ.regionAt (.right :: w) hw).sides = ((hR ▸ δ.rightDecomp).regionAt w hw').sides.image
      (Sym2.map fun i : Fin nR ↦ ChordalDecomposition.rightSubVert δ.baseApex (Fin.cast hR.symm i))
    := by subst hR; simp [ChordalDecomposition.regionAt_cons_right,
      ChordalDecomposition.liftRightRegion_sides]
private def inTri (u v a b c : Fin 6) : Prop := (u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)
private lemma eqOfSides {w : List ParseDir} (hw : ParseTreeValidWord
    (hexDecompCentral.toBinaryTree 6) w) (τ0 τ1 τ2 : Fin 6) {h01 : τ0 < τ1} {h12 : τ1 < τ2}
    (u₁ v₁ u₂ v₂ : Fin 6) (hs₁ : s(u₁, v₁) ∈ (hexDecompCentral.regionAt w hw).sides)
    (hs₂ : s(u₂, v₂) ∈ (hexDecompCentral.regionAt w hw).sides)
    (hc : (inTri u₁ v₁ 0 1 2 → inTri u₂ v₂ 0 1 2 → (0, 1, 2) = (τ0, τ1, τ2)) ∧
      (inTri u₁ v₁ 0 2 4 → inTri u₂ v₂ 0 2 4 → (0, 2, 4) = (τ0, τ1, τ2)) ∧
      (inTri u₁ v₁ 0 4 5 → inTri u₂ v₂ 0 4 5 → (0, 4, 5) = (τ0, τ1, τ2)) ∧
      (inTri u₁ v₁ 2 3 4 → inTri u₂ v₂ 2 3 4 → (2, 3, 4) = (τ0, τ1, τ2)) := by simp [inTri]) :
    hexDecompCentral.regionAt w hw = OrientedRegion.mk' τ0 τ1 τ2 h01 h12 := by
  have mt {τ : OrientedRegion 6} {u v : Fin 6} (hs : s(u, v) ∈ τ.sides) : inTri u v τ.1.1
      τ.1.2.1 τ.1.2.2 := by simp only [OrientedRegion.mem_sides_iff, Sym2.eq_iff] at hs; rcases hs
    with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [inTri]
  have hσ := ChordalDecomposition.regionAt_mem_regions hexDecompCentral w hw
  rw [regions_hexDecompCentral] at hσ; simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
  have hm₁ := mt hs₁; have hm₂ := mt hs₂; rcases hσ with h | h | h | h
  · rw [h] at hm₁ hm₂ ⊢; simp only [OrientedRegion.val_mk'] at hm₁ hm₂
    exact Subtype.ext (by simpa using hc.1 hm₁ hm₂)
  · rw [h] at hm₁ hm₂ ⊢; simp only [OrientedRegion.val_mk'] at hm₁ hm₂
    exact Subtype.ext (by simpa using hc.2.1 hm₁ hm₂)
  · rw [h] at hm₁ hm₂ ⊢; simp only [OrientedRegion.val_mk'] at hm₁ hm₂
    exact Subtype.ext (by simpa using hc.2.2.1 hm₁ hm₂)
  · rw [h] at hm₁ hm₂ ⊢; simp only [OrientedRegion.val_mk'] at hm₁ hm₂
    exact Subtype.ext (by simpa using hc.2.2.2 hm₁ hm₂)
private lemma subC (w : List ParseDir) (a b : Fin 5)
    (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) (.left :: w)) (u v : Fin 6)
    (hu : ![0, 2, 3, 4, 5] a = u := by decide) (hv : ![0, 2, 3, 4, 5] b = v := by decide)
    (hab : ∀ hwL : ParseTreeValidWord (hCL.toBinaryTree 5) w, s(a, b) ∈ (hCL.regionAt w hwL).sides)
    : s(u, v) ∈ (hexDecompCentral.regionAt (.left :: w) hw).sides := by
  subst hu; subst hv
  have hwL : ParseTreeValidWord (hCL.toBinaryTree 5) w := by
    rw [hCL, castTree]; simpa [toBinaryTree_hexDecompCentral] using hw
  rw [liftL hexDecompCentral h5C w hw hwL, Finset.mem_image]
  exact ⟨s(a, b), by simpa [hCL] using hab hwL, by rw [Sym2.map_mk, lSubC, lSubC]⟩
private lemma baseSide {nL : ℕ} (h : nL = 3) (δ : ChordalDecomposition nL) (f : Fin nL → Fin 5)
    (u v : Fin 5) (hu : f (Fin.cast h.symm 1) = u) (hv : f (Fin.cast h.symm 2) = v) :
    s(u, v) ∈ ((h ▸ δ).regionAt [] (by rw [tree3]; simp)).sides.image
      (Sym2.map fun i ↦ f (Fin.cast h.symm i)) := by
  subst h; rw [ChordalDecomposition.regionAt_nil, Finset.mem_image]
  exact ⟨s(1, 2), by simp [ChordalDecomposition.val_baseRegion, base3], by rw [Sym2.map_mk, hu, hv]⟩
/-- `regionAt [] = (0,1,2)`. -/ theorem regionAt_hexDecompCentral_nil
    (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) []) :
    hexDecompCentral.regionAt [] hw = OrientedRegion.mk' 0 1 2 (by decide) (by decide) :=
  Subtype.ext (by simp [ChordalDecomposition.regionAt_nil, baseC])
/-- `regionAt [.left] = (0,2,4)`. -/ theorem regionAt_hexDecompCentral_left
    (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) [.left]) :
    hexDecompCentral.regionAt [.left] hw = OrientedRegion.mk' 0 2 4 (by decide) (by decide) :=
  eqOfSides hw 0 2 4 0 4 2 4 (subC [] 0 3 hw 0 4 (hab := fun _ ↦ by
      rw [ChordalDecomposition.regionAt_nil]; simp [baseCL]))
    (subC [] 1 3 hw 2 4 (hab := fun _ ↦ by rw [ChordalDecomposition.regionAt_nil]; simp [baseCL]))
/-- `regionAt [.left, .left] = (0,4,5)`. -/ theorem regionAt_hexDecompCentral_left_left
    (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) [.left, .left]) :
    hexDecompCentral.regionAt [.left, .left] hw =
      OrientedRegion.mk' 0 4 5 (by decide) (by decide) := by
  have hbL : hCL.baseApex.val = 3 := congrArg Fin.val baseCL
  have hL : 2 + 4 - hCL.baseApex.val = 3 := by rw [hbL]
  have hs := subC [.left] 3 4 hw 4 5 (hab := fun hwL ↦ by
    rw [liftL hCL hL [] hwL (by rw [tree3]; simp)]
    exact baseSide hL _ _ 3 4 (Fin.ext (by simp [ChordalDecomposition.val_leftSubVert, hbL]))
      (Fin.ext (by simp [ChordalDecomposition.val_leftSubVert, hbL])))
  exact eqOfSides hw 0 4 5 4 5 4 5 hs hs
/-- `regionAt [.left, .right] = (2,3,4)`. -/ theorem regionAt_hexDecompCentral_left_right
    (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) [.left, .right]) :
    hexDecompCentral.regionAt [.left, .right] hw =
      OrientedRegion.mk' 2 3 4 (by decide) (by decide) := by
  have hR : hCL.baseApex.val = 3 := congrArg Fin.val baseCL
  have hs := subC [.right] 1 2 hw 2 3 (hab := fun hwL ↦ by
    rw [liftR hCL hR [] hwL (by rw [tree3]; simp)]
    exact baseSide hR _ _ 1 2 (Fin.ext (by simp [ChordalDecomposition.val_rightSubVert]))
      (Fin.ext (by simp [ChordalDecomposition.val_rightSubVert])))
  exact eqOfSides hw 2 3 4 2 3 2 3 hs hs
private lemma seg0 {poly : Polygon Plane 6} (j k : Fin 6) {x : poly.hull ℝ}
    (h : x.1 ∈ segment ℝ (poly j) (poly k)) : arealFun poly j k x = 0 :=
  arealFun_eq_zero_of_mem_directedLine (directedLine_def poly j k ▸ affineSegment_subset_affineSpan
    ℝ (poly j) (poly k) ((affineSegment_eq_segment ℝ (poly j) (poly k)).symm ▸ h))
private lemma seg_bit {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {j k : Fin 6} (b : Bool) (u v : Fin 6)
    (hjk : j < k := by decide) (huv : ∀ i ∈ ({u, v} : Finset (Fin 6)), if b then
      ¬ (j < i ∧ i < k) else j ≤ i ∧ i ≤ k := by decide)
    {x : poly.hull ℝ} (hx : x.1 ∈ segment ℝ (poly u) (poly v)) :
    if b then 0 ≤ arealFun poly j k x else arealFun poly j k x ≤ 0 :=
  arealFun_bit_of_finset hpoly b hjk huv (by simpa [convexHull_pair] using hx)
/-- Root-split signs at `τ^∅`. -/ theorem hexCentral_rootSplit_arealSigns {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) (x : poly.hull ℝ) :
    (x.1 ∈ convexHull ℝ (poly '' (({0, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6))) →
      0 ≤ arealFun poly 0 2 x) ∧ (x.1 ∈ segment ℝ (poly 0) (poly 2) → arealFun poly 0 2 x = 0) ∧
    (x.1 ∈ convexHull ℝ (poly '' (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))) →
      arealFun poly 0 2 x ≤ 0) ∧ (x.1 ∈ segment ℝ (poly 1) (poly 2) → arealFun poly 0 2 x ≤ 0) :=
  ⟨arealFun_bit_of_finset hpoly true, seg0 0 2, arealFun_bit_of_finset hpoly false,
    seg_bit hpoly false 1 2⟩
/-- Left-split signs for `|1∧5⟩`. -/ theorem hexCentral_leftSplit_arealSigns_04
    {poly : Polygon Plane 6} (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (x : poly.hull ℝ) :
    (x.1 ∈ convexHull ℝ (poly '' (({0, 4, 5} : Finset (Fin 6)) : Set (Fin 6))) →
      0 ≤ arealFun poly 0 4 x) ∧ (x.1 ∈ segment ℝ (poly 0) (poly 4) → arealFun poly 0 4 x = 0) ∧
    (x.1 ∈ convexHull ℝ (poly '' (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6))) →
      arealFun poly 0 4 x ≤ 0) ∧ (x.1 ∈ segment ℝ (poly 2) (poly 4) → arealFun poly 0 4 x ≤ 0) ∧
    (x.1 ∈ convexHull ℝ (poly '' (({2, 3, 4} : Finset (Fin 6)) : Set (Fin 6))) →
      arealFun poly 0 4 x ≤ 0) := ⟨arealFun_bit_of_finset hpoly true, seg0 0 4,
  arealFun_bit_of_finset hpoly false, seg_bit hpoly false 2 4, arealFun_bit_of_finset hpoly false⟩
/-- Left-split signs for `|3∧5⟩`. -/ theorem hexCentral_leftSplit_arealSigns_24
    {poly : Polygon Plane 6} (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (x : poly.hull ℝ) :
    (x.1 ∈ convexHull ℝ (poly '' (({0, 4, 5} : Finset (Fin 6)) : Set (Fin 6))) →
      0 ≤ arealFun poly 2 4 x) ∧ (x.1 ∈ segment ℝ (poly 0) (poly 4) → 0 ≤ arealFun poly 2 4 x) ∧
    (x.1 ∈ convexHull ℝ (poly '' (({0, 2, 4} : Finset (Fin 6)) : Set (Fin 6))) →
      0 ≤ arealFun poly 2 4 x) ∧ (x.1 ∈ segment ℝ (poly 2) (poly 4) → arealFun poly 2 4 x = 0) ∧
    (x.1 ∈ convexHull ℝ (poly '' (({2, 3, 4} : Finset (Fin 6)) : Set (Fin 6))) →
      arealFun poly 2 4 x ≤ 0) := ⟨arealFun_bit_of_finset hpoly true, seg_bit hpoly true 0 4,
  arealFun_bit_of_finset hpoly true, seg0 2 4, arealFun_bit_of_finset hpoly false⟩
/-- Code `(b₁₃, b₁₅, b₃₅)`. -/ def hexCentralTriangleCode : List ParseDir → Bool × Bool × Bool
  | [] => (false, false, true) | [.left] => (true, false, true)
  | [.left, .left] => (true, true, true) | _ => (true, false, false)
@[simp] theorem hexCentralTriangleCode_nil :
    hexCentralTriangleCode [] = (false, false, true) := by rfl
@[simp] theorem hexCentralTriangleCode_left :
    hexCentralTriangleCode [.left] = (true, false, true) := by rfl
@[simp] theorem hexCentralTriangleCode_left_left :
    hexCentralTriangleCode [.left, .left] = (true, true, true) := by rfl
@[simp] theorem hexCentralTriangleCode_left_right :
    hexCentralTriangleCode [.left, .right] = (true, false, false) := by rfl
private lemma valid_central_word {w : List ParseDir}
    (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) w) :
    w = [] ∨ w = [.left] ∨ w = [.left, .left] ∨ w = [.left, .right] := by
  have h := mem_parseTreeWords.mpr hw; rw [parseTreeWords_hexDecompCentral] at h; simpa using h
/-- Injectivity of `hexCentralTriangleCode`. -/ theorem hexCentralTriangleCode_injOn :
    Set.InjOn hexCentralTriangleCode {w | ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) w} :=
  fun _ hw₁ _ hw₂ heq ↦ by rcases valid_central_word hw₁ with rfl | rfl | rfl | rfl <;>
    rcases valid_central_word hw₂ with rfl | rfl | rfl | rfl <;> first | rfl | (simp at heq)
/-- `x` admits code `c`. -/ def HexCentralHasCode (poly : Polygon Plane 6) (x : poly.hull ℝ)
    (c : Bool × Bool × Bool) : Prop :=
  (if c.1 then 0 ≤ arealFun poly 0 2 x else arealFun poly 0 2 x ≤ 0) ∧
  (if c.2.1 then 0 ≤ arealFun poly 0 4 x else arealFun poly 0 4 x ≤ 0) ∧
  (if c.2.2 then 0 ≤ arealFun poly 2 4 x else arealFun poly 2 4 x ≤ 0)
/-- `HexCentralHasCode` def. -/ theorem hexCentralHasCode_def (poly : Polygon Plane 6)
    (x : poly.hull ℝ) (c : Bool × Bool × Bool) : HexCentralHasCode poly x c =
      ((if c.1 then 0 ≤ arealFun poly 0 2 x else arealFun poly 0 2 x ≤ 0) ∧
        (if c.2.1 then 0 ≤ arealFun poly 0 4 x else arealFun poly 0 4 x ≤ 0) ∧
        (if c.2.2 then 0 ≤ arealFun poly 2 4 x else arealFun poly 2 4 x ≤ 0)) := by rfl
private lemma hasCode_of_finset {poly : Polygon Plane 6}
    (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation) {x : poly.hull ℝ} {S : Finset (Fin 6)}
    (c : Bool × Bool × Bool) (hx : x.1 ∈ convexHull ℝ (poly '' (S : Set (Fin 6))))
    (h : (∀ i ∈ S, if c.1 then ¬ ((0 : Fin 6) < i ∧ i < 2) else (0 : Fin 6) ≤ i ∧ i ≤ 2) ∧
      (∀ i ∈ S, if c.2.1 then ¬ ((0 : Fin 6) < i ∧ i < 4) else (0 : Fin 6) ≤ i ∧ i ≤ 4) ∧
      (∀ i ∈ S, if c.2.2 then ¬ ((2 : Fin 6) < i ∧ i < 4) else (2 : Fin 6) ≤ i ∧ i ≤ 4) := by
      decide) : HexCentralHasCode poly x c := ⟨arealFun_bit_of_finset hpoly c.1 (by decide) h.1 hx,
  arealFun_bit_of_finset hpoly c.2.1 (by decide) h.2.1 hx,
  arealFun_bit_of_finset hpoly c.2.2 (by decide) h.2.2 hx⟩
/-- Every point `x` in the triangular region selected by a valid parsing-tree word `w` of the
central hexagon decomposition `hexDecompCentral` satisfies the triangle/chord sign code
`hexCentralTriangleCode w` across chords `(0, 2)`, `(0, 4)`, and `(2, 4)`. -/
theorem hexCentral_triangleChordTable
    {poly : Polygon Plane 6} (hpoly : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (w : List ParseDir) (hw : ParseTreeValidWord (hexDecompCentral.toBinaryTree 6) w)
    {x : poly.hull ℝ} (hx : x.1 ∈ convexHull ℝ
      (poly '' ((hexDecompCentral.regionAt w hw).vertFinset : Set (Fin 6)))) :
    HexCentralHasCode poly x (hexCentralTriangleCode w) := by
  have vf (a b c : Fin 6) (hab : a < b) (hbc : b < c) :
      (OrientedRegion.mk' a b c hab hbc).vertFinset = {a, b, c} := by ext; simp
  rcases valid_central_word hw with rfl | rfl | rfl | rfl <;>
    simp only [regionAt_hexDecompCentral_nil, regionAt_hexDecompCentral_left,
      regionAt_hexDecompCentral_left_left, regionAt_hexDecompCentral_left_right, vf] at hx <;>
    exact hasCode_of_finset hpoly _ hx
/-! ### Sample Points, Determinant Formulas, Point Codes, and Hexagon Coordinates -/
/-- Sample `(7/4,3/2)`. -/ noncomputable def hexPointAVec : Plane := !₂[7 / 4, 3 / 2]
/-- Sample `(3/2,3/2)`. -/ noncomputable def hexPointBVec : Plane := !₂[3 / 2, 3 / 2]
/-- Sample `(1,1)`. -/ noncomputable def hexPointCVec : Plane := !₂[1, 1]
/-- Comb `a`. -/ theorem hexPointAVec_eq_comb : hexPointAVec = (2⁻¹ : ℝ) • hexPoly 0 +
    (4⁻¹ : ℝ) • hexPoly 1 + (4⁻¹ : ℝ) • hexPoly 2 :=
  plane_ext' (by simp [hexPointAVec]; norm_num) (by simp [hexPointAVec]; norm_num)
/-- Comb `b`. -/ theorem hexPointBVec_eq_comb : hexPointBVec = (2⁻¹ : ℝ) • hexPoly 0 +
    (2⁻¹ : ℝ) • hexPoly 2 := by refine plane_ext' ?_ ?_ <;> (simp [hexPointBVec]; norm_num)
/-- Centroid `c`. -/ theorem hexPointCVec_eq_barycenter : hexPointCVec = ∑ i : Fin 6,
    (6⁻¹ : ℝ) • hexPoly i := by
  refine plane_ext' ?_ ?_ <;> (rw [Fin.sum_univ_six]; simp [hexPointCVec]; norm_num)
/-- Central comb `c`. -/ theorem hexPointCVec_eq_central_comb : hexPointCVec =
    (3⁻¹ : ℝ) • hexPoly 0 + (3⁻¹ : ℝ) • hexPoly 2 + (3⁻¹ : ℝ) • hexPoly 4 := by
  refine plane_ext' ?_ ?_ <;> (simp [hexPointCVec]; norm_num)
/-- `a ∈ hull (0,1,2)`. -/ theorem hexPointAVec_mem_region_nil :
    hexPointAVec ∈ (OrientedRegion.mk' (0 : Fin 6) 1 2 (by decide) (by decide)).hull hexPoly :=
  mem_tri_hull hexPoly _ 2⁻¹ 4⁻¹ 4⁻¹ (by simpa using hexPointAVec_eq_comb)
/-- `b ∈ hull (0,1,2) ∩ hull (0,2,4)`. -/ theorem hexPointBVec_mem_region_nil_inter_left :
    hexPointBVec ∈ (OrientedRegion.mk' (0 : Fin 6) 1 2 (by decide) (by decide)).hull hexPoly ∩
      (OrientedRegion.mk' (0 : Fin 6) 2 4 (by decide) (by decide)).hull hexPoly :=
  ⟨mem_tri_hull hexPoly _ 2⁻¹ 0 2⁻¹ (by simp [hexPointBVec_eq_comb]),
    mem_tri_hull hexPoly _ 2⁻¹ 2⁻¹ 0 (by simp [hexPointBVec_eq_comb])⟩
/-- `c ∈ hull (0,2,4)`. -/ theorem hexPointCVec_mem_region_left :
    hexPointCVec ∈ (OrientedRegion.mk' (0 : Fin 6) 2 4 (by decide) (by decide)).hull hexPoly :=
  mem_tri_hull hexPoly _ 3⁻¹ 3⁻¹ 3⁻¹ (by simpa using hexPointCVec_eq_central_comb)
/-- `a ∈ hexPoly.hull ℝ`. -/ theorem hexPointAVec_mem_hull : hexPointAVec ∈ hexPoly.hull ℝ :=
  OrientedRegion.hull_subset_polygon_hull _ hexPoly hexPointAVec_mem_region_nil
/-- `b ∈ hexPoly.hull ℝ`. -/ theorem hexPointBVec_mem_hull : hexPointBVec ∈ hexPoly.hull ℝ :=
  OrientedRegion.hull_subset_polygon_hull _ hexPoly hexPointBVec_mem_region_nil_inter_left.1
/-- `c ∈ hexPoly.hull ℝ`. -/ theorem hexPointCVec_mem_hull : hexPointCVec ∈ hexPoly.hull ℝ :=
  OrientedRegion.hull_subset_polygon_hull _ hexPoly hexPointCVec_mem_region_left
/-- Bundled `a`. -/ noncomputable def hexPointA : hexPoly.hull ℝ := ⟨_, hexPointAVec_mem_hull⟩
/-- Bundled `b`. -/ noncomputable def hexPointB : hexPoly.hull ℝ := ⟨_, hexPointBVec_mem_hull⟩
/-- Bundled `c`. -/ noncomputable def hexPointC : hexPoly.hull ℝ := ⟨_, hexPointCVec_mem_hull⟩
@[simp] theorem coe_hexPointA : (hexPointA : Plane) = hexPointAVec := by rfl
@[simp] theorem coe_hexPointB : (hexPointB : Plane) = hexPointBVec := by rfl
@[simp] theorem coe_hexPointC : (hexPointC : Plane) = hexPointCVec := by rfl
private lemma two_mul_det3 (j k : Fin 6) (x : hexPoly.hull ℝ) : 2 * arealFun hexPoly j k x =
    (Matrix.of fun i m : Fin 3 ↦ (match m with
      | 0 => 1 | 1 => ![x.1, hexPoly j, hexPoly k] i 0
      | 2 => ![x.1, hexPoly j, hexPoly k] i 1)).det := by
  rw [arealFun_def, signedArea3_eq_det3, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]; rfl
/-- Det `0 2`. -/ theorem two_mul_arealFun_hexPoly_02_det3 (x : hexPoly.hull ℝ) :
    2 * arealFun hexPoly 0 2 x = (Matrix.of fun i j : Fin 3 ↦ match j with
      | 0 => 1 | 1 => ![x.1, !₂[2, 1], !₂[1, 2]] i 0 | 2 => ![x.1, !₂[2, 1], !₂[1, 2]] i 1).det :=
  by rw [two_mul_det3, hexPoly_zero, hexPoly_two]; rfl
/-- `2 * arealFun 0 2`. -/ theorem two_mul_arealFun_hexPoly_02 (x : hexPoly.hull ℝ) :
    2 * arealFun hexPoly 0 2 x = 3 - x.1 0 - x.1 1 := by
  rw [two_mul_arealFun_eq_coord, hexPoly_zero, hexPoly_two]; simp; ring
/-- Det `0 4`. -/ theorem two_mul_arealFun_hexPoly_04_det3 (x : hexPoly.hull ℝ) :
    2 * arealFun hexPoly 0 4 x = (Matrix.of fun i j : Fin 3 ↦ match j with
      | 0 => 1 | 1 => ![x.1, !₂[2, 1], !₂[0, 0]] i 0 | 2 => ![x.1, !₂[2, 1], !₂[0, 0]] i 1).det :=
  by rw [two_mul_det3, hexPoly_zero, hexPoly_four]; rfl
/-- `2 * arealFun 0 4`. -/ theorem two_mul_arealFun_hexPoly_04 (x : hexPoly.hull ℝ) :
    2 * arealFun hexPoly 0 4 x = x.1 0 - 2 * x.1 1 := by
  rw [two_mul_arealFun_eq_coord, hexPoly_zero, hexPoly_four]; simp; ring
/-- Det `2 4`. -/ theorem two_mul_arealFun_hexPoly_24_det3 (x : hexPoly.hull ℝ) :
    2 * arealFun hexPoly 2 4 x = (Matrix.of fun i j : Fin 3 ↦ match j with
      | 0 => 1 | 1 => ![x.1, !₂[1, 2], !₂[0, 0]] i 0 | 2 => ![x.1, !₂[1, 2], !₂[0, 0]] i 1).det :=
  by rw [two_mul_det3, hexPoly_two, hexPoly_four]; rfl
/-- `2 * arealFun 2 4`. -/ theorem two_mul_arealFun_hexPoly_24 (x : hexPoly.hull ℝ) :
    2 * arealFun hexPoly 2 4 x = 2 * x.1 0 - x.1 1 := by
  rw [two_mul_arealFun_eq_coord, hexPoly_two, hexPoly_four]; simp; ring
private lemma m2 {r s : ℝ} (h : 2 * r = s) : (s < 0 → r < 0) ∧ (0 < s → 0 < r) ∧ (s = 0 → r = 0) :=
  ⟨fun hs ↦ by linarith, fun hs ↦ by linarith, fun hs ↦ by linarith⟩
private lemma hc_iff {x : hexPoly.hull ℝ} (c : Bool × Bool × Bool) (b02 b04 b24 : Bool)
    (h02 : if b02 then 0 < arealFun hexPoly 0 2 x else arealFun hexPoly 0 2 x < 0)
    (h04 : if b04 then 0 < arealFun hexPoly 0 4 x else arealFun hexPoly 0 4 x < 0)
    (h24 : if b24 then 0 < arealFun hexPoly 2 4 x else arealFun hexPoly 2 4 x < 0) :
    HexCentralHasCode hexPoly x c ↔ c = (b02, b04, b24) := by
  have bs {b : Bool} {r : ℝ} (hr : if b then 0 < r else r < 0) {d : Bool} :
      (if d then 0 ≤ r else r ≤ 0) ↔ d = b := by cases b <;> cases d <;> simp at hr ⊢ <;> linarith
  rcases c with ⟨_, _, _⟩; rw [hexCentralHasCode_def, bs h02, bs h04, bs h24]; simp [Prod.ext_iff]
/-- `0 2 < 0` at `a`. -/ theorem arealFun_hexPoly_02_hexPointA_neg :
    arealFun hexPoly 0 2 hexPointA < 0 :=
  (m2 (two_mul_arealFun_hexPoly_02 hexPointA)).1 (by simp [hexPointAVec]; norm_num)
/-- `0 4 < 0` at `a`. -/ theorem arealFun_hexPoly_04_hexPointA_neg :
    arealFun hexPoly 0 4 hexPointA < 0 :=
  (m2 (two_mul_arealFun_hexPoly_04 hexPointA)).1 (by simp [hexPointAVec]; norm_num)
/-- `0 < 2 4` at `a`. -/ theorem arealFun_hexPoly_24_hexPointA_pos :
    0 < arealFun hexPoly 2 4 hexPointA :=
  (m2 (two_mul_arealFun_hexPoly_24 hexPointA)).2.1 (by simp [hexPointAVec]; norm_num)
/-- Code `001` at `a`. -/ theorem hexCentralHasCode_hexPointA_iff (c : Bool × Bool × Bool) :
    HexCentralHasCode hexPoly hexPointA c ↔ c = (false, false, true) := hc_iff c false false true
  arealFun_hexPoly_02_hexPointA_neg arealFun_hexPoly_04_hexPointA_neg
  arealFun_hexPoly_24_hexPointA_pos
/-- `0 2 = 0` at `b`. -/ theorem arealFun_hexPoly_02_hexPointB :
    arealFun hexPoly 0 2 hexPointB = 0 :=
  (m2 (two_mul_arealFun_hexPoly_02 hexPointB)).2.2 (by simp [hexPointBVec]; norm_num)
/-- `0 4 < 0` at `b`. -/ theorem arealFun_hexPoly_04_hexPointB_neg :
    arealFun hexPoly 0 4 hexPointB < 0 :=
  (m2 (two_mul_arealFun_hexPoly_04 hexPointB)).1 (by simp [hexPointBVec])
/-- `0 < 2 4` at `b`. -/ theorem arealFun_hexPoly_24_hexPointB_pos :
    0 < arealFun hexPoly 2 4 hexPointB :=
  (m2 (two_mul_arealFun_hexPoly_24 hexPointB)).2.1 (by simp [hexPointBVec])
/-- Codes `001, 101` at `b`. -/ theorem hexCentralHasCode_hexPointB_iff (c : Bool × Bool × Bool) :
    HexCentralHasCode hexPoly hexPointB c ↔ c = (false, false, true) ∨ c = (true, false, true) := by
  have h4 := arealFun_hexPoly_04_hexPointB_neg; have h24 := arealFun_hexPoly_24_hexPointB_pos
  rcases c with ⟨b1, b2, b3⟩; rw [hexCentralHasCode_def, arealFun_hexPoly_02_hexPointB]
  cases b1 <;> cases b2 <;> cases b3 <;> simp [Prod.ext_iff, h4.le, h4.not_ge, h24.le, h24.not_ge]
/-- `0 < 0 2` at `c`. -/ theorem arealFun_hexPoly_02_hexPointC_pos :
    0 < arealFun hexPoly 0 2 hexPointC :=
  (m2 (two_mul_arealFun_hexPoly_02 hexPointC)).2.1 (by simp [hexPointCVec]; norm_num)
/-- `0 4 < 0` at `c`. -/ theorem arealFun_hexPoly_04_hexPointC_neg :
    arealFun hexPoly 0 4 hexPointC < 0 :=
  (m2 (two_mul_arealFun_hexPoly_04 hexPointC)).1 (by simp [hexPointCVec])
/-- `0 < 2 4` at `c`. -/ theorem arealFun_hexPoly_24_hexPointC_pos :
    0 < arealFun hexPoly 2 4 hexPointC :=
  (m2 (two_mul_arealFun_hexPoly_24 hexPointC)).2.1 (by simp [hexPointCVec])
/-- Code `101` at `c`. -/ theorem hexCentralHasCode_hexPointC_iff (c : Bool × Bool × Bool) :
    HexCentralHasCode hexPoly hexPointC c ↔ c = (true, false, true) := hc_iff c true false true
  arealFun_hexPoly_02_hexPointC_pos arealFun_hexPoly_04_hexPointC_neg
  arealFun_hexPoly_24_hexPointC_pos
private lemma tae (τ : Fin 3 → Plane) (x : Plane) (tgt : Fin 3 → ℝ) (i : Fin 3)
    (ht : ∀ u : Fin 3, signedArea3 (τ (u - 1)) x (τ (u + 1)) / signedArea3 (τ 0) (τ 1) (τ 2) =
      tgt u := by
        intro u; fin_cases u <;> simp [signedArea3_eq_coord, hexPointAVec, hexPointBVec,
          hexPointCVec] <;> norm_num) : triangleArealCoord τ i x = tgt i :=
  (triangleArealCoord_def τ i x).trans (ht i)
/-- Simplicial `a`. -/ theorem triangleArealCoord_hexPointAVec (i : Fin 3) :
    triangleArealCoord ![hexPoly 0, hexPoly 1, hexPoly 2] i hexPointAVec =
      ![1 / 2, 1 / 4, 1 / 4] i := tae _ _ _ i
/-- Simplicial `b`. -/ theorem triangleArealCoord_hexPointBVec (i : Fin 3) :
    triangleArealCoord ![hexPoly 0, hexPoly 1, hexPoly 2] i hexPointBVec =
      ![1 / 2, 0, 1 / 2] i := tae _ _ _ i
/-- Simplicial `c`. -/ theorem triangleArealCoord_hexPointCVec (i : Fin 3) :
    triangleArealCoord ![hexPoly 0, hexPoly 2, hexPoly 4] i hexPointCVec =
      ![1 / 3, 1 / 3, 1 / 3] i := tae _ _ _ i
private lemma chh (δ : ChordalDecomposition 6) (τ0 τ1 τ2 : Fin 6) (a : hexPoly.hull ℝ)
    (w0 w1 w2 : ℝ) (tgt : Fin 6 → ℝ) (v : Fin 6) {h01 : τ0 < τ1} {h12 : τ1 < τ2}
    (hτ : OrientedRegion.mk' τ0 τ1 τ2 h01 h12 ∈ δ.regions)
    (hw : a.1 = w0 • hexPoly τ0 + w1 • hexPoly τ1 + w2 • hexPoly τ2 := by
      refine plane_ext' ?_ ?_ <;> (simp [hexPointAVec, hexPointBVec, hexPointCVec]; norm_num))
    (htgt : ∀ u, (if u = τ0 then w0 else if u = τ1 then w1 else if u = τ2 then w2 else 0) =
      tgt u := by intro u; fin_cases u <;> simp) (hb : 0 ≤ w0 ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧
      w0 + w1 + w2 = 1 := by norm_num) : (chordalCoord hexPoly isStrictlyPosConvex_hexPoly δ v a :
      ℝ) = tgt v := chordal_tri_eval _ _ τ0 τ1 τ2 hτ a w0 w1 w2 tgt v hw htgt hb
/-- Chordal `a` (`2^3`). -/ theorem coe_chordalCoord_hexPointA_central (v : Fin 6) :
    (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v hexPointA : ℝ) =
      ![2⁻¹, 4⁻¹, 4⁻¹, 0, 0, 0] v := chh _ 0 1 2 hexPointA 2⁻¹ 4⁻¹ 4⁻¹ _ v (mem_reg_of_adj _ 0 1 2)
/-- Chordal `b` (`2^3`). -/ theorem coe_chordalCoord_hexPointB_central (v : Fin 6) :
    (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v hexPointB : ℝ) =
      ![2⁻¹, 0, 2⁻¹, 0, 0, 0] v := chh _ 0 1 2 hexPointB 2⁻¹ 0 2⁻¹ _ v (mem_reg_of_adj _ 0 1 2)
/-- Chordal `c` (`2^3`). -/ theorem coe_chordalCoord_hexPointC_central (v : Fin 6) :
    (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v hexPointC : ℝ) =
      ![3⁻¹, 0, 3⁻¹, 0, 3⁻¹, 0] v := chh _ 0 2 4 hexPointC 3⁻¹ 3⁻¹ 3⁻¹ _ v (mem_reg_of_adj _ 0 2 4)
/-- Chordal `a` (alt). -/ theorem coe_chordalCoord_hexPointA_centralAlt (v : Fin 6) :
    (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentralAlt v hexPointA : ℝ) =
      ![0, 3 / 4, 0, 0, 0, 1 / 4] v :=
  chh _ 0 1 5 hexPointA 0 (3/4) (1/4) _ v (mem_reg_of_adj _ 0 1 5)
/-- Chordal `b` (alt). -/ theorem coe_chordalCoord_hexPointB_centralAlt (v : Fin 6) :
    (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentralAlt v hexPointB : ℝ) =
      ![0, 2 / 3, 0, 1 / 6, 0, 1 / 6] v :=
  chh _ 1 3 5 hexPointB (2/3) (1/6) (1/6) _ v (mem_reg_of_adj _ 1 3 5)
/-- Chordal `c` (alt). -/ theorem coe_chordalCoord_hexPointC_centralAlt (v : Fin 6) :
    (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentralAlt v hexPointC : ℝ) =
      ![0, 3⁻¹, 0, 3⁻¹, 0, 3⁻¹] v :=
  chh _ 1 3 5 hexPointC 3⁻¹ 3⁻¹ 3⁻¹ _ v (mem_reg_of_adj _ 1 3 5)
private lemma ce {x : hexPoly.hull ℝ} {v : Fin 6} {c1 c2 : Fin 6 → ℝ} (tgt : Fin 6 → ℝ)
    (h1 : (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v x : ℝ) = c1 v)
    (h2 : (chordalCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentralAlt v x : ℝ) = c2 v)
    (ht : ∀ u : Fin 6, 2⁻¹ * (c1 u + c2 u) = tgt u := by intro u; fin_cases u <;> norm_num) :
    (cartographicCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v x : ℝ) = tgt v := by
  rw [coe_cartographicCoord_hexDecompCentral, h1, h2]; exact ht v
/-- Cartographic `a`. -/ theorem coe_cartographicCoord_hexPointA_central (v : Fin 6) :
    (cartographicCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v hexPointA : ℝ) =
      ![1 / 4, 1 / 2, 1 / 8, 0, 0, 1 / 8] v :=
  ce _ (coe_chordalCoord_hexPointA_central v) (coe_chordalCoord_hexPointA_centralAlt v)
/-- Cartographic `b`. -/ theorem coe_cartographicCoord_hexPointB_central (v : Fin 6) :
    (cartographicCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v hexPointB : ℝ) =
      ![1 / 4, 1 / 3, 1 / 4, 1 / 12, 0, 1 / 12] v :=
  ce _ (coe_chordalCoord_hexPointB_central v) (coe_chordalCoord_hexPointB_centralAlt v)
/-- Cartographic `c`. -/ theorem coe_cartographicCoord_hexPointC_central (v : Fin 6) :
    (cartographicCoord hexPoly isStrictlyPosConvex_hexPoly hexDecompCentral v hexPointC : ℝ) =
      (6⁻¹ : ℝ) :=
  ce (fun _ ↦ 6⁻¹) (coe_chordalCoord_hexPointC_central v) (coe_chordalCoord_hexPointC_centralAlt v)
end Papers.arxiv_2603_08757
end
