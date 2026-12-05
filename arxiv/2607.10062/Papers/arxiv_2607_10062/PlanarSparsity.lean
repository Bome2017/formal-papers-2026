module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theodore Fung, Csaba D. Tóth, "Bichromatic
   Geometric Spanners", arXiv:2607.10062 (v2), https://arxiv.org/abs/2607.10062v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max
public import Papers.arxiv_2607_10062.Basic
public import Papers.arxiv_2607_10062.Tiling
public import Papers.arxiv_2607_10062.PlanarSpanner
public import Papers.arxiv_2607_10062.PlanarStretch

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Edge Set, Angle Bound, and Type-1 Sparsity for Planar `(3 + ε)`-Spanners

This module formalizes edge finiteness, the angular discretization bound, and the Type-1 sparsity
analysis from "Bichromatic Geometric Spanners" (`arXiv:2607.10062v2`, Section 2.4):

* **Finite edge superset & `Fintype`**: `scaleRange2D`, `tileColRange`, `tileRowRange`,
  `tileCoordsFor`, `bichromaticSpannerEdgeFinset`, and `fintypeEdgeSetBichromaticSpanner` prove
  that `(bichromaticSpanner R B ε).edgeSet` is finite for every `0 < ε`.
* **Angle set bound**: `card_angleSet_le` establishes `(angleSet ε 11).card ≤ C_phi * √(1 / ε)`
  for `0 < ε < 1`.
* **Type-1 sparsity (`lem:type1-pre`, `lem:type1`)**: `isType1PointScale2D`, `type1PairEdges`,
  `type2PairEdges`, `pairEdges_eq_type1_union_type2`, `planar_type1_scale_gap` (`p' < p + 33` for
  `μ = 11`, corresponding to `26` for `μ = 9`), and `planar_type1_edges_card_le`.

## Main declarations

* `Papers.arxiv_2607_10062.scaleRange2D`, `Papers.arxiv_2607_10062.tileColRange`,
  `Papers.arxiv_2607_10062.tileRowRange`, `Papers.arxiv_2607_10062.tileCoordsFor`
* `Papers.arxiv_2607_10062.bichromaticSpannerEdgeFinset`,
  `Papers.arxiv_2607_10062.fintypeEdgeSetBichromaticSpanner`,
  `Papers.arxiv_2607_10062.card_bichromaticSpanner_edgeFinset_le`
* `Papers.arxiv_2607_10062.card_angleSet_le`
* `Papers.arxiv_2607_10062.isType1PointScale2D`, `Papers.arxiv_2607_10062.isType2Pair2D`,
  `Papers.arxiv_2607_10062.type1PairEdges`, `Papers.arxiv_2607_10062.type2PairEdges`,
  `Papers.arxiv_2607_10062.pairEdges_eq_type1_union_type2`
* `Papers.arxiv_2607_10062.planar_type1_scale_gap`,
  `Papers.arxiv_2607_10062.planar_type1_edges_card_le`

## Source correspondence

* Section 2.1–2.2 (`def:tiling`, `subsec:construct`): `card_angleSet_le`,
  `bichromaticSpannerEdgeFinset`, `fintypeEdgeSetBichromaticSpanner`.
* Section 2.4 (`lem:type1-pre`, `lem:type1`): `planar_type1_scale_gap`,
  `planar_type1_edges_card_le`.

## Formalization notes

In Section 2.4 (`lem:type1-pre`), switching from `μ = 9` (`γ = 3^{1/11}`) to `μ = 11`
(`γ = 3^{1/13}`) increases the Type-1 scale gap from `p' < p + 26` to `p' < p + 33` (since
`3^33 > 15^13`).
-/

public section

namespace Papers.arxiv_2607_10062

section FiniteSpannerAndAngles

/-- Explicit finite scale exponent range `pLo ≤ p ≤ pHi` covering all active planar tile pairs
for point union `U` and parameter `ε > 0`. -/
noncomputable def scaleRange2D (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) : Finset ℤ := by
  classical
  let dists := ((U ×ˢ U).filter (fun q ↦ q.1 ≠ q.2)).image (fun q ↦ dist q.1 q.2)
  exact if h : dists.Nonempty then
    let dMin := dists.min' h
    let dMax := dists.max' h
    let pLo : ℤ := Int.floor
      (Real.log (dMin / (13 + delta ε)) / Real.log (scaleBase 11))
    let pHi : ℤ := Int.ceil
      (Real.log (dMax / 10) / Real.log (scaleBase 11))
    Finset.Icc pLo pHi
  else ∅

theorem scaleRange2D_def (U : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    scaleRange2D U ε = by
      classical
      let dists := ((U ×ˢ U).filter (fun q ↦ q.1 ≠ q.2)).image (fun q ↦ dist q.1 q.2)
      exact if h : dists.Nonempty then
        let dMin := dists.min' h
        let dMax := dists.max' h
        let pLo : ℤ := Int.floor
          (Real.log (dMin / (13 + delta ε)) / Real.log (scaleBase 11))
        let pHi : ℤ := Int.ceil
          (Real.log (dMax / 10) / Real.log (scaleBase 11))
        Finset.Icc pLo pHi
      else ∅ := by
  rfl

/-- Explicit `2`-element integer interval containing all tile column indices `i` for which
`x ∈ genTile shift ε θ lam i j`. -/
noncomputable def tileColRange (θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : Finset ℤ :=
  let a := Int.floor ((rotCW θ x) 0 / lam)
  Finset.Icc a (a + 1)

theorem tileColRange_def (θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tileColRange θ lam x =
      Finset.Icc (Int.floor ((rotCW θ x) 0 / lam)) (Int.floor ((rotCW θ x) 0 / lam) + 1) := by
  rfl

/-- Explicit `2`-element integer interval containing all tile row indices `j` for which
`x ∈ genTile shift ε θ lam i j`. -/
noncomputable def tileRowRange (shift : Bool) (ε θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Finset ℤ :=
  let y := (rotCW θ x) 1 / (delta ε * lam)
  if shift then Finset.Icc (Int.floor (y + 1 / 2) - 1) (Int.floor (y + 1 / 2))
  else Finset.Icc (Int.floor y) (Int.floor y + 1)

theorem tileRowRange_def (shift : Bool) (ε θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    tileRowRange shift ε θ lam x =
      (let y := (rotCW θ x) 1 / (delta ε * lam)
      if shift then Finset.Icc (Int.floor (y + 1 / 2) - 1) (Int.floor (y + 1 / 2))
      else Finset.Icc (Int.floor y) (Int.floor y + 1)) := by
  rfl

/-- Finite set of tile coordinates `(i, j)` at scale `scaleFactor 11 p` covering at least one
point of `U`. -/
noncomputable def tileCoordsFor (U : Finset (EuclideanSpace ℝ (Fin 2))) (shift : Bool)
    (ε θ : ℝ) (p : ℤ) : Finset (ℤ × ℤ) :=
  U.biUnion fun x ↦
    tileColRange θ (scaleFactor 11 p) x ×ˢ tileRowRange shift ε θ (scaleFactor 11 p) x

theorem tileCoordsFor_def (U : Finset (EuclideanSpace ℝ (Fin 2))) (shift : Bool)
    (ε θ : ℝ) (p : ℤ) :
    tileCoordsFor U shift ε θ p =
      U.biUnion fun x ↦
        tileColRange θ (scaleFactor 11 p) x ×ˢ tileRowRange shift ε θ (scaleFactor 11 p) x := by
  rfl

private theorem card_tileColRange_le (θ lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (tileColRange θ lam x).card ≤ 2 := by
  rw [tileColRange_def, Int.card_Icc]
  omega

private theorem card_tileRowRange_le (shift : Bool) (ε θ lam : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (tileRowRange shift ε θ lam x).card ≤ 2 := by
  rw [tileRowRange_def]
  split_ifs <;> rw [Int.card_Icc] <;> omega

private theorem mem_tileCoords_of_mem_genTile {shift : Bool} {ε θ lam : ℝ} (hε : 0 < ε)
    (hlam : 0 < lam) {i j : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ genTile shift ε θ lam i j) :
    i ∈ tileColRange θ lam x ∧ j ∈ tileRowRange shift ε θ lam x := by
  rw [mem_genTile_iff hlam] at hx
  rw [tileColRange_def, tileRowRange_def, Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hle : (Int.floor ((rotCW θ x) 0 / lam) : ℝ) < (i : ℝ) + 1 :=
      lt_of_le_of_lt (Int.floor_le _) (by linarith [(div_le_iff₀ hlam).mpr hx.2.1])
    have hleZ : Int.floor ((rotCW θ x) 0 / lam) < i + 1 := by exact_mod_cast hle
    omega
  · have hlt : (i - 1 : ℝ) < (Int.floor ((rotCW θ x) 0 / lam) : ℝ) + 1 :=
      lt_of_le_of_lt ((le_div_iff₀ hlam).mpr hx.1) (Int.lt_floor_add_one _)
    have hltZ : i - 1 < Int.floor ((rotCW θ x) 0 / lam) + 1 := by exact_mod_cast hlt
    omega
  · have hδlam : 0 < delta ε * lam := mul_pos (delta_pos hε) hlam
    cases shift
    · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_Icc] at hx ⊢
      have hy1 : (j - 1 : ℝ) * (delta ε * lam) ≤ (rotCW θ x) 1 := by linarith [hx.2.2.1]
      have hy2 : (rotCW θ x) 1 ≤ (j : ℝ) * (delta ε * lam) := by linarith [hx.2.2.2]
      refine ⟨?_, ?_⟩
      · have hle : (Int.floor ((rotCW θ x) 1 / (delta ε * lam)) : ℝ) < (j : ℝ) + 1 :=
          lt_of_le_of_lt (Int.floor_le _) (by linarith [(div_le_iff₀ hδlam).mpr hy2])
        have hleZ : Int.floor ((rotCW θ x) 1 / (delta ε * lam)) < j + 1 := by exact_mod_cast hle
        omega
      · have hlt : (j - 1 : ℝ) < (Int.floor ((rotCW θ x) 1 / (delta ε * lam)) : ℝ) + 1 :=
          lt_of_le_of_lt ((le_div_iff₀ hδlam).mpr hy1) (Int.lt_floor_add_one _)
        have hltZ : j - 1 < Int.floor ((rotCW θ x) 1 / (delta ε * lam)) + 1 := by exact_mod_cast hlt
        omega
    · simp only [↓reduceIte, Finset.mem_Icc] at hx ⊢
      have hy1 : ((j : ℝ) - 1 / 2) * (delta ε * lam) ≤ (rotCW θ x) 1 := by linarith [hx.2.2.1]
      have hy2 : (rotCW θ x) 1 ≤ ((j : ℝ) + 1 / 2) * (delta ε * lam) := by linarith [hx.2.2.2]
      have hy1' : (j : ℝ) - 1 / 2 ≤ (rotCW θ x) 1 / (delta ε * lam) := (le_div_iff₀ hδlam).mpr hy1
      have hy2' : (rotCW θ x) 1 / (delta ε * lam) ≤ (j : ℝ) + 1 / 2 := (div_le_iff₀ hδlam).mpr hy2
      have hfl1 : (Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) : ℝ) < (j : ℝ) + 2 :=
        lt_of_le_of_lt (Int.floor_le _) (by linarith)
      have hfl1Z : Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) < j + 2 := by
        exact_mod_cast hfl1
      have hfl2 : (j : ℝ) < (Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) : ℝ) + 1 :=
        lt_of_le_of_lt (by linarith) (Int.lt_floor_add_one _)
      have hfl2Z : j < Int.floor ((rotCW θ x) 1 / (delta ε * lam) + 1 / 2) + 1 := by
        exact_mod_cast hfl2
      omega

private theorem mem_tileCoordsFor_of_mem_genTile {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {shift : Bool} {ε θ : ℝ} (hε : 0 < ε) {p i j : ℤ} {x : EuclideanSpace ℝ (Fin 2)}
    (hxU : x ∈ U) (hx : x ∈ genTile shift ε θ (scaleFactor 11 p) i j) :
    (i, j) ∈ tileCoordsFor U shift ε θ p := by
  rw [tileCoordsFor_def, Finset.mem_biUnion]
  exact ⟨x, hxU, Finset.mem_product.mpr
    (mem_tileCoords_of_mem_genTile hε (scaleFactor_pos 11 p) hx)⟩

private theorem dist_sq_eq_rotCW (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = ((rotCW θ x) 0 - (rotCW θ y) 0) ^ 2 +
      ((rotCW θ x) 1 - (rotCW θ y) 1) ^ 2 := by
  rw [← dist_rotCW θ x y, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  exact Real.sq_sqrt (by positivity)

private theorem dist_le_add_of_sep {shift : Bool} {ε θ lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    {i j : ℤ} {s : ℕ} (hs : s ∈ ({11, 12} : Finset ℕ))
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ genTile shift ε θ lam i j)
    (hy : y ∈ genTile shift ε θ lam (i + s) j) :
    dist x y ≤ (13 + delta ε) * lam := by
  rw [mem_genTile_iff hlam] at hx hy
  have hs_le : (11 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 12 := by
    rcases (by simpa using hs : s = 11 ∨ s = 12) with rfl | rfl <;> norm_num
  have hdx : |(rotCW θ x) 0 - (rotCW θ y) 0| ≤ 13 * lam := by
    have hy0 : (i + (s : ℝ) - 1) * lam ≤ (rotCW θ y) 0 := by push_cast at hy; exact hy.1
    have hy1 : (rotCW θ y) 0 ≤ (i + (s : ℝ)) * lam := by push_cast at hy; exact hy.2.1
    have hmul1 : (i + 10 : ℝ) * lam ≤ (i + (s : ℝ) - 1) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    have hmul2 : (i + (s : ℝ)) * lam ≤ (i + 12 : ℝ) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2.1]
  have hdy : |(rotCW θ x) 1 - (rotCW θ y) 1| ≤ delta ε * lam := by
    cases shift
    · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
      rw [abs_le]
      constructor <;> linarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
    · simp only [↓reduceIte] at hx hy
      rw [abs_le]
      constructor <;> linarith [hx.2.2.1, hx.2.2.2, hy.2.2.1, hy.2.2.2]
  have hsq : dist x y ^ 2 ≤ ((13 + delta ε) * lam) ^ 2 := by
    rw [dist_sq_eq_rotCW θ x y]
    have hdx2 : ((rotCW θ x) 0 - (rotCW θ y) 0) ^ 2 ≤ (13 * lam) ^ 2 := by
      simpa [sq_abs] using sq_le_sq'
        (by linarith [abs_nonneg ((rotCW θ x) 0 - (rotCW θ y) 0)]) hdx
    have hdy2 : ((rotCW θ x) 1 - (rotCW θ y) 1) ^ 2 ≤ (delta ε * lam) ^ 2 := by
      simpa [sq_abs] using sq_le_sq'
        (by linarith [abs_nonneg ((rotCW θ x) 1 - (rotCW θ y) 1)]) hdy
    have hprod : 0 ≤ 26 * delta ε * lam ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (delta_nonneg ε)) (sq_nonneg lam)
    linarith [show (13 * lam) ^ 2 + (delta ε * lam) ^ 2 + 26 * delta ε * lam ^ 2 =
      ((13 + delta ε) * lam) ^ 2 by ring]
  have hrhs_nn : 0 ≤ (13 + delta ε) * lam :=
    mul_nonneg (by linarith [delta_pos hε]) hlam.le
  exact (abs_le_of_sq_le_sq' hsq hrhs_nn).2

/-- Any scale `p` with an active pair `(i, j)` and `(i + s, j)` (`s ∈ {11, 12}`) belongs to
`scaleRange2D U ε`. -/
theorem mem_scaleRange2D_of_active
    {U : Finset (EuclideanSpace ℝ (Fin 2))}
    {shift : Bool} {ε θ : ℝ} (hε : 0 < ε) {p i j : ℤ} {s : ℕ}
    (hs : s ∈ ({11, 12} : Finset ℕ))
    (hx : (filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) i j)).Nonempty)
    (hy : (filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty) :
    p ∈ scaleRange2D U ε := by
  classical
  obtain ⟨x, hxF⟩ := hx
  obtain ⟨y, hyF⟩ := hy
  obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hxF
  obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hyF
  let lam := scaleFactor 11 p
  have hlam : 0 < lam := scaleFactor_pos 11 p
  have hdist_lo : 10 * lam ≤ dist x y := le_dist_genTile_sep hlam hs hxT hyT
  have hdist_hi : dist x y ≤ (13 + delta ε) * lam := dist_le_add_of_sep hε hlam hs hxT hyT
  have hxy : x ≠ y := fun h ↦ by subst h; simp at hdist_lo; linarith
  let offDiag := (U ×ˢ U).filter (fun q ↦ q.1 ≠ q.2)
  let dists := offDiag.image (fun q ↦ dist q.1 q.2)
  have hmem_d : dist x y ∈ dists :=
    Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxU, hyU⟩, hxy⟩, rfl⟩
  have hd_ne : dists.Nonempty := ⟨dist x y, hmem_d⟩
  rw [scaleRange2D_def]
  dsimp only
  rw [dite_eq_left hd_ne, Finset.mem_Icc]
  have hdMin_mem := Finset.mem_image.mp (Finset.min'_mem dists hd_ne)
  obtain ⟨qMin, hqMin_mem, hqMin_eq⟩ := hdMin_mem
  have hdMin_pos : 0 < dists.min' hd_ne := by
    rw [← hqMin_eq]
    exact dist_pos.mpr (Finset.mem_filter.mp hqMin_mem).2
  have hdMin_le : dists.min' hd_ne ≤ dist x y := Finset.min'_le dists _ hmem_d
  have hdMax_ge : dist x y ≤ dists.max' hd_ne := Finset.le_max' dists _ hmem_d
  have hlogγ : 0 < Real.log (scaleBase 11) := Real.log_pos (scaleBase_gt_one 11)
  have hlam_exp : lam = Real.exp ((p : ℝ) * Real.log (scaleBase 11)) := by
    dsimp [lam]
    rw [scaleFactor_zpow, ← Real.rpow_intCast, Real.rpow_def_of_pos (scaleBase_pos 11), mul_comm]
  have h13δ : 0 < 13 + delta ε := by linarith [delta_pos hε]
  constructor
  · have hle : Real.log (dists.min' hd_ne / (13 + delta ε)) / Real.log (scaleBase 11) ≤
        (p : ℝ) := by
      rw [div_le_iff₀ hlogγ, ← Real.exp_le_exp, ← hlam_exp,
        Real.exp_log (div_pos hdMin_pos h13δ)]
      exact (div_le_iff₀ h13δ).mpr (by linarith)
    have hfl := Int.floor_le
      (Real.log (dists.min' hd_ne / (13 + delta ε)) / Real.log (scaleBase 11))
    rw [← Int.cast_le (R := ℝ)]
    linarith
  · have hle : (p : ℝ) ≤ Real.log (dists.max' hd_ne / 10) / Real.log (scaleBase 11) := by
      rw [le_div_iff₀ hlogγ, ← Real.exp_le_exp, ← hlam_exp,
        Real.exp_log (div_pos (by linarith) (by norm_num))]
      exact (le_div_iff₀ (by norm_num)).mpr (by linarith)
    have hceil := Int.le_ceil (Real.log (dists.max' hd_ne / 10) / Real.log (scaleBase 11))
    rw [← Int.cast_le (R := ℝ)]
    linarith

/-- Finite edge superset of `bichromaticSpanner R B ε` for `0 < ε`. -/
noncomputable def bichromaticSpannerEdgeFinset
    (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) : Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if 0 < ε then
    (angleSet ε 11).biUnion fun θ ↦
      ({false, true} : Finset Bool).biUnion fun shift ↦
        (scaleRange2D (R ∪ B) ε).biUnion fun p ↦
          (tileCoordsFor (R ∪ B) shift ε θ p).biUnion fun c ↦
            ({11, 12} : Finset ℕ).biUnion fun s ↦
              pairEdges R B ε shift θ p c.1 c.2 s
  else ∅

theorem bichromaticSpannerEdgeFinset_def
    (R B : Finset (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    bichromaticSpannerEdgeFinset R B ε = by
      classical
      exact if 0 < ε then
        (angleSet ε 11).biUnion fun θ ↦
          ({false, true} : Finset Bool).biUnion fun shift ↦
            (scaleRange2D (R ∪ B) ε).biUnion fun p ↦
              (tileCoordsFor (R ∪ B) shift ε θ p).biUnion fun c ↦
                ({11, 12} : Finset ℕ).biUnion fun s ↦
                  pairEdges R B ε shift θ p c.1 c.2 s
      else ∅ := by
  rfl

private theorem mem_bichromaticSpannerEdgeFinset_of_adj
    {R B : Finset (EuclideanSpace ℝ (Fin 2))} {ε : ℝ} (hε : 0 < ε)
    {u v : EuclideanSpace ℝ (Fin 2)} (huv : (bichromaticSpanner R B ε).Adj u v) :
    s(u, v) ∈ bichromaticSpannerEdgeFinset R B ε := by
  classical
  rw [bichromaticSpanner_adj_iff] at huv
  obtain ⟨_, θ, hθ, shift, p, i, j, s, hs, he⟩ := huv
  have hact : (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 11 p) i j)).Nonempty ∧
      (filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j)).Nonempty := by
    by_contra hnot
    rw [pairEdges_def, tilePairEdges_empty_of_inactive hnot] at he
    simp at he
  have hp : p ∈ scaleRange2D (R ∪ B) ε :=
    mem_scaleRange2D_of_active hε hs hact.1 hact.2
  obtain ⟨x, hx⟩ := hact.1
  obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
  have hij : (i, j) ∈ tileCoordsFor (R ∪ B) shift ε θ p :=
    mem_tileCoordsFor_of_mem_genTile hε hxU hxT
  rw [bichromaticSpannerEdgeFinset_def]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hε h)]
  refine Finset.mem_biUnion.mpr ⟨θ, hθ, Finset.mem_biUnion.mpr ⟨shift, by cases shift <;> simp, ?_⟩⟩
  exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨(i, j), hij,
    Finset.mem_biUnion.mpr ⟨s, hs, he⟩⟩⟩

/-- Finite edge-set witness for `bichromaticSpanner R B ε` whenever `0 < ε`. -/
@[instance_reducible]
noncomputable def fintypeEdgeSetBichromaticSpanner (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε : 0 < ε) : Fintype (bichromaticSpanner R B ε).edgeSet := by
  classical
  refine (((bichromaticSpannerEdgeFinset R B ε).finite_toSet).subset ?_).fintype
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet] at he
    exact mem_bichromaticSpannerEdgeFinset_of_adj hε he

theorem card_bichromaticSpanner_edgeFinset_le
    (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε : 0 < ε) [Fintype (bichromaticSpanner R B ε).edgeSet] :
    (bichromaticSpanner R B ε).edgeFinset.card ≤ (bichromaticSpannerEdgeFinset R B ε).card := by
  refine Finset.card_le_card fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    exact mem_bichromaticSpannerEdgeFinset_of_adj hε he

private theorem half_le_arctan_of_mem_Icc {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  have hx0 : 0 ≤ t / 2 := by linarith
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx_pi4 : t / 2 ≤ Real.pi / 4 := by linarith
  have hx_pi2 : t / 2 < Real.pi / 2 := by linarith
  have hcos : (1 : ℝ) / 2 ≤ Real.cos (t / 2) := by
    have h1 := Real.cos_le_cos_of_nonneg_of_le_pi hx0 (by linarith) hx_pi4
    rw [Real.cos_pi_div_four] at h1
    have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hcos_pos : 0 < Real.cos (t / 2) := by linarith
  have hsin : Real.sin (t / 2) ≤ t / 2 := Real.sin_le hx0
  have htan : Real.tan (t / 2) ≤ t := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
    nlinarith
  have hcomp := (Real.arctan_le_arctan_iff).mpr htan
  rwa [Real.arctan_tan (by linarith [Real.pi_pos]) hx_pi2] at hcomp

/-- Angle set upper bound (`|Φ| ≤ C_phi * √(1 / ε)`) for `0 < ε < 1`. -/
theorem card_angleSet_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ((angleSet ε 11).card : ℝ) ≤ (52 * Real.pi * Real.sqrt 7 + 1) * Real.sqrt (1 / ε) := by
  have hcard : (angleSet ε 11).card ≤ numAngles ε 11 := by
    rw [angleSet_def]
    exact Finset.card_image_le.trans_eq (Finset.card_range _)
  have hcardR : ((angleSet ε 11).card : ℝ) ≤ (numAngles ε 11 : ℝ) := by exact_mod_cast hcard
  have hδ_pos : 0 < delta ε := delta_pos hε0
  have hδ_lt : delta ε < 1 := delta_lt_one hε1
  let t : ℝ := delta ε / 26
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hphi_lb : t / 2 ≤ phiStep ε 11 := by
    have h := half_le_arctan_of_mem_Icc ht0.le ht1
    have heq : (2 : ℝ) * (11 : ℕ) + 4 = 26 := by norm_num
    rw [phiStep_def, heq]
    exact h
  have hphi_pos : 0 < phiStep ε 11 := by linarith
  have hceil : (numAngles ε 11 : ℝ) < Real.pi / phiStep ε 11 + 1 := by
    rw [numAngles_def]
    exact Nat.ceil_lt_add_one (div_nonneg Real.pi_pos.le hphi_pos.le)
  have hdiv : Real.pi / phiStep ε 11 ≤ Real.pi / (delta ε / 52) := by
    refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
    dsimp [t] at hphi_lb
    linarith
  have hsqrt_eq : 1 / delta ε = Real.sqrt 7 * Real.sqrt (1 / ε) := by
    rw [delta_def, one_div, ← Real.sqrt_inv, inv_div,
      show 7 / ε = 7 * (1 / ε) by ring, Real.sqrt_mul (by norm_num)]
  have hpi_eq : Real.pi / (delta ε / 52) = 52 * Real.pi * Real.sqrt 7 * Real.sqrt (1 / ε) := by
    calc Real.pi / (delta ε / 52) = 52 * Real.pi * (1 / delta ε) := by ring
      _ = 52 * Real.pi * (Real.sqrt 7 * Real.sqrt (1 / ε)) := by rw [hsqrt_eq]
      _ = 52 * Real.pi * Real.sqrt 7 * Real.sqrt (1 / ε) := by ring
  have h1_le : (1 : ℝ) ≤ Real.sqrt (1 / ε) := by
    have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).mpr hε1.le
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 / ε) := Real.sqrt_le_sqrt h1
  linarith

end FiniteSpannerAndAngles

section Type1Sparsity

/-- A point `x ∈ R ∪ B` has a Type-1 active scale `p` at `(shift, θ)` if `x` lies in some tile
`(i, j)` at scale `scaleFactor 11 p` whose `3 × 3` neighborhood is monochromatic on `R ∪ B` while
an `s`-horizontally offset neighborhood (`s ∈ {11, 12}`) contains a point of `R ∪ B` of the
opposite color. -/
def isType1PointScale2D (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) : Prop :=
  let lam := scaleFactor 11 p
  ∃ (i j : ℤ) (s : ℕ), s ∈ ({11, 12} : Finset ℕ) ∧
    x ∈ genTile shift ε θ lam i j ∧
    (¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty ∨
      ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty) ∧
    ∃ y ∈ R ∪ B,
      (y ∈ genTileNeighborhood shift ε θ lam (i + s) j ∨
        y ∈ genTileNeighborhood shift ε θ lam (i - s) j) ∧
      ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R))

theorem isType1PointScale2D_def (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) :
    isType1PointScale2D R B ε shift θ x p =
      (let lam := scaleFactor 11 p
      ∃ (i j : ℤ) (s : ℕ), s ∈ ({11, 12} : Finset ℕ) ∧
        x ∈ genTile shift ε θ lam i j ∧
        (¬ (filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty ∨
          ¬ (filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)).Nonempty) ∧
        ∃ y ∈ R ∪ B,
          (y ∈ genTileNeighborhood shift ε θ lam (i + s) j ∨
            y ∈ genTileNeighborhood shift ε θ lam (i - s) j) ∧
          ((x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R))) := by
  rfl

private theorem mem_genTileNeighborhood_of_diff_le {shift : Bool} {ε θ lam : ℝ}
    (hε : 0 < ε) (hlam : 0 < lam) {i j : ℤ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ genTile shift ε θ lam i j)
    (hdx : |(rotCW θ y) 0 - (rotCW θ x) 0| ≤ lam)
    (hdy : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ delta ε * lam) :
    y ∈ genTileNeighborhood shift ε θ lam i j := by
  rw [mem_genTile_iff hlam] at hx
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  let di : ℤ :=
    if (rotCW θ y) 0 ≤ (i - 1 : ℝ) * lam then -1
    else if (rotCW θ y) 0 ≤ (i : ℝ) * lam then 0
    else 1
  have hdi_mem : di ∈ ({-1, 0, 1} : Finset ℤ) := by
    dsimp [di]
    split_ifs <;> simp
  have hx_i : ((i + di : ℤ) - 1 : ℝ) * lam ≤ (rotCW θ y) 0 ∧
      (rotCW θ y) 0 ≤ ((i + di : ℤ) : ℝ) * lam := by
    dsimp [di]
    split_ifs with h1 h2
    · push_cast
      constructor <;> linarith [hx.1]
    · push_cast
      constructor <;> linarith
    · push_cast
      constructor <;> linarith [hx.2.1]
  have hδlam : 0 < delta ε * lam := mul_pos (delta_pos hε) hlam
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at hx
    let dj : ℤ :=
      if (rotCW θ y) 1 ≤ (j - 1 : ℝ) * delta ε * lam then -1
      else if (rotCW θ y) 1 ≤ (j : ℝ) * delta ε * lam then 0
      else 1
    have hdj_mem : dj ∈ ({-1, 0, 1} : Finset ℤ) := by
      dsimp [dj]
      split_ifs <;> simp
    refine mem_genTileNeighborhood_iff.mpr ⟨di, hdi_mem, dj, hdj_mem, ?_⟩
    rw [mem_genTile_iff hlam]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hx_i.1, hx_i.2, ?_, ?_⟩ <;>
      · dsimp [dj]
        split_ifs <;> push_cast <;> linarith [hx.2.2.1, hx.2.2.2]
  · simp only [↓reduceIte] at hx
    let dj : ℤ :=
      if (rotCW θ y) 1 ≤ ((j : ℝ) - 1 / 2) * delta ε * lam then -1
      else if (rotCW θ y) 1 ≤ ((j : ℝ) + 1 / 2) * delta ε * lam then 0
      else 1
    have hdj_mem : dj ∈ ({-1, 0, 1} : Finset ℤ) := by
      dsimp [dj]
      split_ifs <;> simp
    refine mem_genTileNeighborhood_iff.mpr ⟨di, hdi_mem, dj, hdj_mem, ?_⟩
    rw [mem_genTile_iff hlam]
    simp only [↓reduceIte]
    refine ⟨hx_i.1, hx_i.2, ?_, ?_⟩ <;>
      · dsimp [dj]
        split_ifs <;> push_cast <;> linarith [hx.2.2.1, hx.2.2.2]

/-- Type-1 scale gap lemma (`lem:type1-pre`): for `μ = 11` (`γ = 3^{1/13}`), if `p < p'` are both
Type-1 active scales for `x ∈ R ∪ B` at `(shift, θ)`, then `p' < p + 33` (matching `26` for
`μ = 9`). -/
theorem planar_type1_scale_gap {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} (hε0 : 0 < ε) {shift : Bool} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {p p' : ℤ}
    (hp : isType1PointScale2D R B ε shift θ x p)
    (hp' : isType1PointScale2D R B ε shift θ x p') : p' < p + 33 := by
  by_contra hge
  push Not at hge
  let lam := scaleFactor 11 p
  let lam' := scaleFactor 11 p'
  have hlam : 0 < lam := scaleFactor_pos 11 p
  have hlam' : 0 < lam' := scaleFactor_pos 11 p'
  have hratio : 15 * lam ≤ lam' := by
    have h15 : (15 : ℝ) ≤ scaleBase 11 ^ 33 := by
      have hsb : 0 ≤ scaleBase 11 := (scaleBase_pos 11).le
      refine le_of_pow_le_pow_left₀ (by norm_num : 13 ≠ 0) (pow_nonneg hsb 33) ?_
      have hpow : (scaleBase 11 ^ 33) ^ 13 = (3 : ℝ) ^ 33 := by
        rw [← pow_mul, show 33 * 13 = 13 * 33 by ring, pow_mul, scaleBase_pow_add_two 11]
      rw [hpow]
      norm_num
    have h33 : scaleFactor 11 33 ≤ scaleFactor 11 (p' - p) := scaleFactor_mono (by omega)
    have h33_eq : scaleFactor 11 33 = scaleBase 11 ^ 33 := by
      rw [scaleFactor_zpow]
      norm_cast
    rw [h33_eq, scaleFactor_sub] at h33
    have hdiv := le_trans h15 h33
    exact (le_div_iff₀ hlam).mp hdiv
  rw [isType1PointScale2D_def] at hp hp'
  obtain ⟨i, j, s, hs, hxT, _, y, hyU, hyN, hcol⟩ := hp
  obtain ⟨i', j', _, _, hxT', hmono', _, _, _, _⟩ := hp'
  have hs_le : (11 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ 12 := by
    rcases (by simpa using hs : s = 11 ∨ s = 12) with rfl | rfl <;> norm_num
  have hxc := (mem_genTile_iff hlam).mp hxT
  have hdx : |(rotCW θ y) 0 - (rotCW θ x) 0| ≤ 14 * lam := by
    rcases hyN with hyN_pos | hyN_neg
    · have hyc := mem_genTileNeighborhood_coords hlam hyN_pos
      have h1 : (i + 9 : ℝ) * lam ≤ ((i + (s : ℕ) : ℤ) - 2 : ℝ) * lam :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le
      have h2 : (((i + (s : ℕ) : ℤ) + 1 : ℝ) * lam) ≤ (i + 13 : ℝ) * lam :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le
      rw [abs_le]
      constructor <;> linarith [hxc.1, hxc.2.1, hyc.1, hyc.2.1]
    · have hyc := mem_genTileNeighborhood_coords hlam hyN_neg
      have h1 : (i - 14 : ℝ) * lam ≤ ((i - (s : ℕ) : ℤ) - 2 : ℝ) * lam :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le
      have h2 : (((i - (s : ℕ) : ℤ) + 1 : ℝ) * lam) ≤ (i - 10 : ℝ) * lam :=
        mul_le_mul_of_nonneg_right (by push_cast; linarith) hlam.le
      rw [abs_le]
      constructor <;> linarith [hxc.1, hxc.2.1, hyc.1, hyc.2.1]
  have hdy : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ 2 * delta ε * lam := by
    rcases hyN with hyN_pos | hyN_neg <;>
      · have hyc := mem_genTileNeighborhood_coords hlam (by assumption)
        cases shift
        · simp only [Bool.false_eq_true, ↓reduceIte] at hxc hyc
          rw [abs_le]
          constructor <;> linarith [hxc.2.2.1, hxc.2.2.2, hyc.2.2.1, hyc.2.2.2]
        · simp only [↓reduceIte] at hxc hyc
          rw [abs_le]
          constructor <;> linarith [hxc.2.2.1, hxc.2.2.2, hyc.2.2.1, hyc.2.2.2]
  have hdx' : |(rotCW θ y) 0 - (rotCW θ x) 0| ≤ lam' := by linarith
  have hdy' : |(rotCW θ y) 1 - (rotCW θ x) 1| ≤ delta ε * lam' := by
    have hδ := (delta_pos hε0).le
    nlinarith
  have hyN' : y ∈ genTileNeighborhood shift ε θ lam' i' j' :=
    mem_genTileNeighborhood_of_diff_le hε0 hlam' hxT' hdx' hdy'
  have hxN' : x ∈ genTileNeighborhood shift ε θ lam' i' j' :=
    subset_genTileNeighborhood shift ε θ lam' i' j' hxT'
  rcases hcol with ⟨hxR, hyB⟩ | ⟨hxB, hyR⟩
  · rcases hmono' with hnoR | hnoB
    · exact hnoR ⟨x, mem_filterMem.mpr ⟨hxR, hxN'⟩⟩
    · exact hnoB ⟨y, mem_filterMem.mpr ⟨hyB, hyN'⟩⟩
  · rcases hmono' with hnoR | hnoB
    · exact hnoR ⟨y, mem_filterMem.mpr ⟨hyR, hyN'⟩⟩
    · exact hnoB ⟨x, mem_filterMem.mpr ⟨hxB, hxN'⟩⟩

/-- Every point `x ∈ U` lies in at most `4` closed tiles of `tileCoordsFor U shift ε θ p` at a
fixed `(θ, shift, p)`. -/
theorem card_closed_tiles_containing_le (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (shift : Bool) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (p : ℤ) (x : EuclideanSpace ℝ (Fin 2))
    [DecidablePred (fun c : ℤ × ℤ ↦ x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2)] :
    ((tileCoordsFor U shift ε θ p).filter
      (fun c : ℤ × ℤ ↦ x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2)).card ≤ 4 := by
  let box := tileColRange θ (scaleFactor 11 p) x ×ˢ tileRowRange shift ε θ (scaleFactor 11 p) x
  have hsub : (tileCoordsFor U shift ε θ p).filter
      (fun c : ℤ × ℤ ↦ x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2) ⊆ box := by
    intro c hc
    have hxT := (Finset.mem_filter.mp hc).2
    exact Finset.mem_product.mpr
      (mem_tileCoords_of_mem_genTile hε (scaleFactor_pos 11 p) hxT)
  calc ((tileCoordsFor U shift ε θ p).filter
          (fun c : ℤ × ℤ ↦ x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2)).card
      ≤ box.card := Finset.card_le_card hsub
    _ = (tileColRange θ (scaleFactor 11 p) x).card *
          (tileRowRange shift ε θ (scaleFactor 11 p) x).card := Finset.card_product _ _
    _ ≤ 2 * 2 := Nat.mul_le_mul (card_tileColRange_le _ _ _)
          (card_tileRowRange_le _ _ _ _ _)
    _ = 4 := by norm_num

/-- Predicate identifying Type-2 tile pairs (both `3 × 3` neighborhoods bichromatic). -/
def isType2Pair2D (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) : Prop :=
  let lam := scaleFactor 11 p
  let N₁ := genTileNeighborhood shift ε θ lam i j
  let N₂ := genTileNeighborhood shift ε θ lam (i + s) j
  (filterMem R (· ∈ N₁)).Nonempty ∧ (filterMem B (· ∈ N₁)).Nonempty ∧
    (filterMem R (· ∈ N₂)).Nonempty ∧ (filterMem B (· ∈ N₂)).Nonempty

theorem isType2Pair2D_def (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    isType2Pair2D R B ε shift θ p i j s =
      (let lam := scaleFactor 11 p
      let N₁ := genTileNeighborhood shift ε θ lam i j
      let N₂ := genTileNeighborhood shift ε θ lam (i + s) j
      (filterMem R (· ∈ N₁)).Nonempty ∧ (filterMem B (· ∈ N₁)).Nonempty ∧
        (filterMem R (· ∈ N₂)).Nonempty ∧ (filterMem B (· ∈ N₂)).Nonempty) := by
  rfl

/-- Type-1 edges generated by tile pair `(i, j)` and `(i + s, j)` (Cases 1 and 2). -/
noncomputable def type1PairEdges (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if isType2Pair2D R B ε shift θ p i j s then ∅ else pairEdges R B ε shift θ p i j s

theorem type1PairEdges_eq_empty_of_isType2 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (h : isType2Pair2D R B ε shift θ p i j s) :
    type1PairEdges R B ε shift θ p i j s = ∅ := by
  classical
  dsimp [type1PairEdges]
  exact ite_eq_left h

theorem type1PairEdges_eq_pairEdges_of_not_isType2 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (h : ¬ isType2Pair2D R B ε shift θ p i j s) :
    type1PairEdges R B ε shift θ p i j s = pairEdges R B ε shift θ p i j s := by
  classical
  dsimp [type1PairEdges]
  exact ite_eq_right h

/-- Type-2 edges generated by tile pair `(i, j)` and `(i + s, j)` (Case 3). -/
noncomputable def type2PairEdges (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    Finset (Sym2 (EuclideanSpace ℝ (Fin 2))) := by
  classical
  exact if isType2Pair2D R B ε shift θ p i j s then pairEdges R B ε shift θ p i j s else ∅

theorem type2PairEdges_eq_pairEdges_of_isType2 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (h : isType2Pair2D R B ε shift θ p i j s) :
    type2PairEdges R B ε shift θ p i j s = pairEdges R B ε shift θ p i j s := by
  classical
  dsimp [type2PairEdges]
  exact ite_eq_left h

theorem type2PairEdges_eq_empty_of_not_isType2 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ)
    (h : ¬ isType2Pair2D R B ε shift θ p i j s) :
    type2PairEdges R B ε shift θ p i j s = ∅ := by
  classical
  dsimp [type2PairEdges]
  exact ite_eq_right h

theorem pairEdges_eq_type1_union_type2 (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) (s : ℕ) :
    pairEdges R B ε shift θ p i j s =
      type1PairEdges R B ε shift θ p i j s ∪ type2PairEdges R B ε shift θ p i j s := by
  classical
  by_cases h : isType2Pair2D R B ε shift θ p i j s
  · rw [type1PairEdges_eq_empty_of_isType2 (h := h),
      type2PairEdges_eq_pairEdges_of_isType2 (h := h), Finset.empty_union]
  · rw [type1PairEdges_eq_pairEdges_of_not_isType2 (h := h),
      type2PairEdges_eq_empty_of_not_isType2 (h := h), Finset.union_empty]

private noncomputable def type1PtWeight (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (p : ℤ) : ℕ := by
  classical
  exact if isType1PointScale2D R B ε shift θ x p then 2 else 0

private theorem type1PtWeight_eq_two {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ}
    (h : isType1PointScale2D R B ε shift θ x p) :
    type1PtWeight R B ε shift θ x p = 2 := by
  classical
  dsimp [type1PtWeight]
  exact ite_eq_left h

private theorem type1PtWeight_eq_zero {R B : Finset (EuclideanSpace ℝ (Fin 2))}
    {ε : ℝ} {shift : Bool} {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} {p : ℤ}
    (h : ¬ isType1PointScale2D R B ε shift θ x p) :
    type1PtWeight R B ε shift θ x p = 0 := by
  classical
  dsimp [type1PtWeight]
  exact ite_eq_right h

private theorem type1PairEdges_card_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    (ε : ℝ) (shift : Bool) (θ : ℝ) (p i j : ℤ) {s : ℕ}
    (hs : s ∈ ({11, 12} : Finset ℕ)) :
    (type1PairEdges R B ε shift θ p i j s).card ≤
      (∑ x ∈ filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 11 p) i j),
        type1PtWeight R B ε shift θ x p) +
      (∑ y ∈ filterMem (R ∪ B) (· ∈ genTile shift ε θ (scaleFactor 11 p) (i + s) j),
        type1PtWeight R B ε shift θ y p) := by
  classical
  by_cases ht2 : isType2Pair2D R B ε shift θ p i j s
  · simp [type1PairEdges_eq_empty_of_isType2 (h := ht2)]
  · rw [type1PairEdges_eq_pairEdges_of_not_isType2 (h := ht2)]
    let lam := scaleFactor 11 p
    let S₁ := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam i j)
    let S₂ := filterMem (R ∪ B) (· ∈ genTile shift ε θ lam (i + s) j)
    by_cases hAct : S₁.Nonempty ∧ S₂.Nonempty
    · let N₁R := filterMem R (· ∈ genTileNeighborhood shift ε θ lam i j)
      let N₁B := filterMem B (· ∈ genTileNeighborhood shift ε θ lam i j)
      let N₂R := filterMem R (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)
      let N₂B := filterMem B (· ∈ genTileNeighborhood shift ε θ lam (i + s) j)
      have hBack : ((i + (s : ℕ) : ℤ) - (s : ℕ) : ℤ) = i := by omega
      have hT1_type : (¬ N₁R.Nonempty ∨ ¬ N₁B.Nonempty) →
          (∃ y ∈ R ∪ B, y ∈ genTileNeighborhood shift ε θ lam (i + s) j ∧
            ∀ x ∈ S₁, (x ∈ R ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ R)) →
          ∀ x ∈ S₁, isType1PointScale2D R B ε shift θ x p := by
        intro hmono1 ⟨y, hyU, hyN, hopp⟩ x hx
        exact ⟨i, j, s, hs, (mem_filterMem.mp hx).2, hmono1, y, hyU, Or.inl hyN, hopp x hx⟩
      have hT2_type : (¬ N₂R.Nonempty ∨ ¬ N₂B.Nonempty) →
          (∃ x ∈ R ∪ B, x ∈ genTileNeighborhood shift ε θ lam i j ∧
            ∀ y ∈ S₂, (y ∈ R ∧ x ∈ B) ∨ (y ∈ B ∧ x ∈ R)) →
          ∀ y ∈ S₂, isType1PointScale2D R B ε shift θ y p := by
        intro hmono2 ⟨x, hxU, hxN, hopp⟩ y hy
        refine ⟨i + s, j, s, hs, (mem_filterMem.mp hy).2, hmono2, x, hxU, Or.inr ?_, hopp y hy⟩
        rwa [hBack]
      by_cases h1R : N₁R.Nonempty <;> by_cases h1B : N₁B.Nonempty <;>
        by_cases h2R : N₂R.Nonempty <;> by_cases h2B : N₂B.Nonempty
      · exact absurd ⟨h1R, h1B, h2R, h2B⟩ ht2
      · rw [pairEdges_def, tilePairEdges_case2_rightR_eq hAct h1R h1B h2R h2B]
        have ⟨x₀, hx₀⟩ := h1B
        have ⟨hx₀B, hx₀N⟩ := mem_filterMem.mp hx₀
        have hT2 : ∀ y ∈ S₂, isType1PointScale2D R B ε shift θ y p := by
          refine hT2_type (Or.inr h2B) ⟨x₀, Finset.mem_union_right R hx₀B, hx₀N, fun y hy ↦ ?_⟩
          obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hy
          rcases Finset.mem_union.mp hyU with hyR | hyB
          · exact Or.inl ⟨hyR, hx₀B⟩
          · exact absurd ⟨y, mem_filterMem.mpr ⟨hyB,
              subset_genTileNeighborhood shift ε θ lam (i + s) j hyT⟩⟩ h2B
        have hsum2 : (∑ y ∈ S₂, type1PtWeight R B ε shift θ y p) = 2 * S₂.card := by
          rw [Finset.sum_congr rfl fun y hy ↦ type1PtWeight_eq_two (hT2 y hy),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum2]
        calc ((filterMem R (· ∈ genTile shift ε θ lam (i + s) j)).image _).card
            ≤ (filterMem R (· ∈ genTile shift ε θ lam (i + s) j)).card := Finset.card_image_le
          _ ≤ S₂.card := Finset.card_le_card fun z hz ↦ by
              obtain ⟨hzR, hzT⟩ := mem_filterMem.mp hz
              exact mem_filterMem.mpr ⟨Finset.mem_union_left B hzR, hzT⟩
          _ ≤ _ := by omega
      · rw [pairEdges_def, tilePairEdges_case2_rightB_eq hAct h1R h1B h2R h2B]
        have ⟨x₀, hx₀⟩ := h1R
        have ⟨hx₀R, hx₀N⟩ := mem_filterMem.mp hx₀
        have hT2 : ∀ y ∈ S₂, isType1PointScale2D R B ε shift θ y p := by
          refine hT2_type (Or.inl h2R) ⟨x₀, Finset.mem_union_left B hx₀R, hx₀N, fun y hy ↦ ?_⟩
          obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hy
          rcases Finset.mem_union.mp hyU with hyR | hyB
          · exact absurd ⟨y, mem_filterMem.mpr ⟨hyR,
              subset_genTileNeighborhood shift ε θ lam (i + s) j hyT⟩⟩ h2R
          · exact Or.inr ⟨hyB, hx₀R⟩
        have hsum2 : (∑ y ∈ S₂, type1PtWeight R B ε shift θ y p) = 2 * S₂.card := by
          rw [Finset.sum_congr rfl fun y hy ↦ type1PtWeight_eq_two (hT2 y hy),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum2]
        calc ((filterMem B (· ∈ genTile shift ε θ lam (i + s) j)).image _).card
            ≤ (filterMem B (· ∈ genTile shift ε θ lam (i + s) j)).card := Finset.card_image_le
          _ ≤ S₂.card := Finset.card_le_card fun z hz ↦ by
              obtain ⟨hzB, hzT⟩ := mem_filterMem.mp hz
              exact mem_filterMem.mpr ⟨Finset.mem_union_right R hzB, hzT⟩
          _ ≤ _ := by omega
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_case2_leftR_eq hAct h1R h1B h2R h2B]
        have ⟨y₀, hy₀⟩ := h2B
        have ⟨hy₀B, hy₀N⟩ := mem_filterMem.mp hy₀
        have hT1 : ∀ x ∈ S₁, isType1PointScale2D R B ε shift θ x p := by
          refine hT1_type (Or.inr h1B) ⟨y₀, Finset.mem_union_right R hy₀B, hy₀N, fun x hx ↦ ?_⟩
          obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
          rcases Finset.mem_union.mp hxU with hxR | hxB
          · exact Or.inl ⟨hxR, hy₀B⟩
          · exact absurd ⟨x, mem_filterMem.mpr ⟨hxB,
              subset_genTileNeighborhood shift ε θ lam i j hxT⟩⟩ h1B
        have hsum1 : (∑ x ∈ S₁, type1PtWeight R B ε shift θ x p) = 2 * S₁.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ type1PtWeight_eq_two (hT1 x hx),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum1]
        calc ((filterMem R (· ∈ genTile shift ε θ lam i j)).image _).card
            ≤ (filterMem R (· ∈ genTile shift ε θ lam i j)).card := Finset.card_image_le
          _ ≤ S₁.card := Finset.card_le_card fun z hz ↦ by
              obtain ⟨hzR, hzT⟩ := mem_filterMem.mp hz
              exact mem_filterMem.mpr ⟨Finset.mem_union_left B hzR, hzT⟩
          _ ≤ _ := by omega
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_case1_RB_eq hAct h1R h1B h2R h2B]
        have ⟨y₀, hy₀⟩ := h2B
        have ⟨hy₀B, hy₀N⟩ := mem_filterMem.mp hy₀
        have ⟨x₀, hx₀⟩ := h1R
        have ⟨hx₀R, hx₀N⟩ := mem_filterMem.mp hx₀
        have hT1 : ∀ x ∈ S₁, isType1PointScale2D R B ε shift θ x p := by
          refine hT1_type (Or.inr h1B) ⟨y₀, Finset.mem_union_right R hy₀B, hy₀N, fun x hx ↦ ?_⟩
          obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
          rcases Finset.mem_union.mp hxU with hxR | hxB
          · exact Or.inl ⟨hxR, hy₀B⟩
          · exact absurd ⟨x, mem_filterMem.mpr ⟨hxB,
              subset_genTileNeighborhood shift ε θ lam i j hxT⟩⟩ h1B
        have hT2 : ∀ y ∈ S₂, isType1PointScale2D R B ε shift θ y p := by
          refine hT2_type (Or.inl h2R) ⟨x₀, Finset.mem_union_left B hx₀R, hx₀N, fun y hy ↦ ?_⟩
          obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hy
          rcases Finset.mem_union.mp hyU with hyR | hyB
          · exact absurd ⟨y, mem_filterMem.mpr ⟨hyR,
              subset_genTileNeighborhood shift ε θ lam (i + s) j hyT⟩⟩ h2R
          · exact Or.inr ⟨hyB, hx₀R⟩
        have hS1_pos : 1 ≤ S₁.card := Finset.Nonempty.card_pos hAct.1
        have hsum1 : (∑ x ∈ S₁, type1PtWeight R B ε shift θ x p) = 2 * S₁.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ type1PtWeight_eq_two (hT1 x hx),
            Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum2 : (∑ y ∈ S₂, type1PtWeight R B ε shift θ y p) = 2 * S₂.card := by
          rw [Finset.sum_congr rfl fun y hy ↦ type1PtWeight_eq_two (hT2 y hy),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum1, hsum2]
        refine (Finset.card_union_le _ _).trans ?_
        refine (add_le_add (Finset.card_union_le _ _) le_rfl).trans ?_
        refine (add_le_add (add_le_add (Finset.card_singleton _).le
          (Finset.card_image_le.trans (Finset.card_le_card (t := S₂) fun z hz ↦ by
            obtain ⟨hzB, hzT⟩ := mem_filterMem.mp hz
            exact mem_filterMem.mpr ⟨Finset.mem_union_right R hzB, hzT⟩)))
          (Finset.card_image_le.trans (Finset.card_le_card (t := S₁) fun z hz ↦ by
            obtain ⟨hzR, hzT⟩ := mem_filterMem.mp hz
            exact mem_filterMem.mpr ⟨Finset.mem_union_left B hzR, hzT⟩))).trans (by omega)
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_case2_leftB_eq hAct h1R h1B h2R h2B]
        have ⟨y₀, hy₀⟩ := h2R
        have ⟨hy₀R, hy₀N⟩ := mem_filterMem.mp hy₀
        have hT1 : ∀ x ∈ S₁, isType1PointScale2D R B ε shift θ x p := by
          refine hT1_type (Or.inl h1R) ⟨y₀, Finset.mem_union_left B hy₀R, hy₀N, fun x hx ↦ ?_⟩
          obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
          rcases Finset.mem_union.mp hxU with hxR | hxB
          · exact absurd ⟨x, mem_filterMem.mpr ⟨hxR,
              subset_genTileNeighborhood shift ε θ lam i j hxT⟩⟩ h1R
          · exact Or.inr ⟨hxB, hy₀R⟩
        have hsum1 : (∑ x ∈ S₁, type1PtWeight R B ε shift θ x p) = 2 * S₁.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ type1PtWeight_eq_two (hT1 x hx),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum1]
        calc ((filterMem B (· ∈ genTile shift ε θ lam i j)).image _).card
            ≤ (filterMem B (· ∈ genTile shift ε θ lam i j)).card := Finset.card_image_le
          _ ≤ S₁.card := Finset.card_le_card fun z hz ↦ by
              obtain ⟨hzB, hzT⟩ := mem_filterMem.mp hz
              exact mem_filterMem.mpr ⟨Finset.mem_union_right R hzB, hzT⟩
          _ ≤ _ := by omega
      · rw [pairEdges_def, tilePairEdges_case1_BR_eq hAct h1R h1B h2R h2B]
        have ⟨y₀, hy₀⟩ := h2R
        have ⟨hy₀R, hy₀N⟩ := mem_filterMem.mp hy₀
        have ⟨x₀, hx₀⟩ := h1B
        have ⟨hx₀B, hx₀N⟩ := mem_filterMem.mp hx₀
        have hT1 : ∀ x ∈ S₁, isType1PointScale2D R B ε shift θ x p := by
          refine hT1_type (Or.inl h1R) ⟨y₀, Finset.mem_union_left B hy₀R, hy₀N, fun x hx ↦ ?_⟩
          obtain ⟨hxU, hxT⟩ := mem_filterMem.mp hx
          rcases Finset.mem_union.mp hxU with hxR | hxB
          · exact absurd ⟨x, mem_filterMem.mpr ⟨hxR,
              subset_genTileNeighborhood shift ε θ lam i j hxT⟩⟩ h1R
          · exact Or.inr ⟨hxB, hy₀R⟩
        have hT2 : ∀ y ∈ S₂, isType1PointScale2D R B ε shift θ y p := by
          refine hT2_type (Or.inr h2B) ⟨x₀, Finset.mem_union_right R hx₀B, hx₀N, fun y hy ↦ ?_⟩
          obtain ⟨hyU, hyT⟩ := mem_filterMem.mp hy
          rcases Finset.mem_union.mp hyU with hyR | hyB
          · exact Or.inl ⟨hyR, hx₀B⟩
          · exact absurd ⟨y, mem_filterMem.mpr ⟨hyB,
              subset_genTileNeighborhood shift ε θ lam (i + s) j hyT⟩⟩ h2B
        have hS1_pos : 1 ≤ S₁.card := Finset.Nonempty.card_pos hAct.1
        have hsum1 : (∑ x ∈ S₁, type1PtWeight R B ε shift θ x p) = 2 * S₁.card := by
          rw [Finset.sum_congr rfl fun x hx ↦ type1PtWeight_eq_two (hT1 x hx),
            Finset.sum_const, smul_eq_mul, mul_comm]
        have hsum2 : (∑ y ∈ S₂, type1PtWeight R B ε shift θ y p) = 2 * S₂.card := by
          rw [Finset.sum_congr rfl fun y hy ↦ type1PtWeight_eq_two (hT2 y hy),
            Finset.sum_const, smul_eq_mul, mul_comm]
        rw [hsum1, hsum2]
        refine (Finset.card_union_le _ _).trans ?_
        refine (add_le_add (Finset.card_union_le _ _) le_rfl).trans ?_
        refine (add_le_add (add_le_add (Finset.card_singleton _).le
          (Finset.card_image_le.trans (Finset.card_le_card (t := S₂) fun z hz ↦ by
            obtain ⟨hzR, hzT⟩ := mem_filterMem.mp hz
            exact mem_filterMem.mpr ⟨Finset.mem_union_left B hzR, hzT⟩)))
          (Finset.card_image_le.trans (Finset.card_le_card (t := S₁) fun z hz ↦ by
            obtain ⟨hzB, hzT⟩ := mem_filterMem.mp hz
            exact mem_filterMem.mpr ⟨Finset.mem_union_right R hzB, hzT⟩))).trans (by omega)
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
      · rw [pairEdges_def, tilePairEdges_empty_of_case0 (by tauto) (by tauto)]
        simp
    · rw [pairEdges_def, tilePairEdges_empty_of_inactive hAct]
      simp

private theorem sum_over_tiles_le_four (U : Finset (EuclideanSpace ℝ (Fin 2)))
    (shift : Bool) {ε : ℝ} (hε : 0 < ε) (θ : ℝ) (p : ℤ)
    (C : Finset (ℤ × ℤ)) (w : EuclideanSpace ℝ (Fin 2) → ℕ) :
    (∑ c ∈ C, ∑ x ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2), w x) ≤
      ∑ x ∈ U, 4 * w x := by
  classical
  have hrew : (∑ c ∈ C, ∑ x ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2), w x) =
      ∑ c ∈ C, ∑ x ∈ U, if x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2 then w x else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext x
    simp [mem_filterMem]
  rw [hrew, Finset.sum_comm]
  refine Finset.sum_le_sum fun x hxU ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcard : (C.filter (fun c : ℤ × ℤ ↦
      x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2)).card ≤ 4 := by
    refine le_trans (Finset.card_le_card
        (t := (tileCoordsFor U shift ε θ p).filter
          (fun c : ℤ × ℤ ↦ x ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2))
        fun c hc ↦ ?_)
      (card_closed_tiles_containing_le U shift hε θ p x)
    obtain ⟨_, hxT⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨mem_tileCoordsFor_of_mem_genTile hε hxU hxT, hxT⟩
  exact Nat.mul_le_mul_right (w x) hcard

/-- Type-1 sparsity lemma (`lem:type1`): for fixed `(shift, θ)`, the total number of Type-1 edges
across all scales and tile pairs is at most `1056 * (R ∪ B).card`. -/
theorem planar_type1_edges_card_le (R B : Finset (EuclideanSpace ℝ (Fin 2)))
    {ε : ℝ} (hε0 : 0 < ε) (shift : Bool) (θ : ℝ) :
    (∑ p ∈ scaleRange2D (R ∪ B) ε,
      ∑ c ∈ tileCoordsFor (R ∪ B) shift ε θ p,
        ∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card) ≤
      1056 * (R ∪ B).card := by
  classical
  let U := R ∪ B
  have hper_scale : ∀ p ∈ scaleRange2D U ε,
      (∑ c ∈ tileCoordsFor U shift ε θ p,
        ∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card) ≤
      ∑ x ∈ U, if isType1PointScale2D R B ε shift θ x p then 32 else 0 := by
    intro p _
    let w : EuclideanSpace ℝ (Fin 2) → ℕ := fun x ↦ type1PtWeight R B ε shift θ x p
    have hsum_s : ∀ s ∈ ({11, 12} : Finset ℕ),
        (∑ c ∈ tileCoordsFor U shift ε θ p, (type1PairEdges R B ε shift θ p c.1 c.2 s).card) ≤
          ∑ x ∈ U, 8 * w x := by
      intro s hs
      calc ∑ c ∈ tileCoordsFor U shift ε θ p, (type1PairEdges R B ε shift θ p c.1 c.2 s).card
          ≤ ∑ c ∈ tileCoordsFor U shift ε θ p,
              ((∑ x ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2), w x) +
               (∑ y ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) (c.1 + s) c.2), w y)) :=
            Finset.sum_le_sum fun c _ ↦ type1PairEdges_card_le R B ε shift θ p c.1 c.2 hs
        _ = (∑ c ∈ tileCoordsFor U shift ε θ p,
              ∑ x ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) c.1 c.2), w x) +
            (∑ c ∈ tileCoordsFor U shift ε θ p,
              ∑ y ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) (c.1 + s) c.2), w y) :=
            Finset.sum_add_distrib
        _ ≤ (∑ x ∈ U, 4 * w x) + (∑ y ∈ U, 4 * w y) := by
            refine add_le_add (sum_over_tiles_le_four U shift hε0 θ p _ w) ?_
            have hinj : Function.Injective (fun c : ℤ × ℤ ↦ (c.1 + (s : ℤ), c.2)) := by
              intro c₁ c₂ h
              ext
              · have h1 : (c₁.1 + (s : ℤ), c₁.2).1 = (c₂.1 + (s : ℤ), c₂.2).1 := congrArg Prod.fst h
                dsimp at h1; omega
              · have h2 : (c₁.1 + (s : ℤ), c₁.2).2 = (c₂.1 + (s : ℤ), c₂.2).2 := congrArg Prod.snd h
                exact h2
            have himg : (∑ c ∈ tileCoordsFor U shift ε θ p,
                  ∑ y ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) (c.1 + s) c.2), w y) =
                ∑ d ∈ (tileCoordsFor U shift ε θ p).image (fun c : ℤ × ℤ ↦ (c.1 + (s : ℤ), c.2)),
                  ∑ y ∈ filterMem U (· ∈ genTile shift ε θ (scaleFactor 11 p) d.1 d.2), w y := by
              rw [Finset.sum_image (fun c₁ _ c₂ _ h ↦ hinj h)]
            rw [himg]
            exact sum_over_tiles_le_four U shift hε0 θ p _ w
        _ = ∑ x ∈ U, 8 * w x := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ by omega
    calc ∑ c ∈ tileCoordsFor U shift ε θ p,
            ∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card
        = ∑ s ∈ ({11, 12} : Finset ℕ),
            ∑ c ∈ tileCoordsFor U shift ε θ p, (type1PairEdges R B ε shift θ p c.1 c.2 s).card :=
          Finset.sum_comm
      _ ≤ ∑ _ ∈ ({11, 12} : Finset ℕ), ∑ x ∈ U, 8 * w x := Finset.sum_le_sum hsum_s
      _ = ∑ x ∈ U, if isType1PointScale2D R B ε shift θ x p then 32 else 0 := by
          have hc2 : ({11, 12} : Finset ℕ).card = 2 := by decide
          rw [Finset.sum_const, hc2, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : isType1PointScale2D R B ε shift θ x p
          · dsimp [w]; rw [type1PtWeight_eq_two hx, ite_eq_left hx]; norm_num
          · dsimp [w]; rw [type1PtWeight_eq_zero hx, ite_eq_right hx]; norm_num
  calc (∑ p ∈ scaleRange2D U ε, ∑ c ∈ tileCoordsFor U shift ε θ p,
          ∑ s ∈ ({11, 12} : Finset ℕ), (type1PairEdges R B ε shift θ p c.1 c.2 s).card)
      ≤ ∑ p ∈ scaleRange2D U ε,
          ∑ x ∈ U, if isType1PointScale2D R B ε shift θ x p then 32 else 0 :=
        Finset.sum_le_sum hper_scale
    _ = ∑ x ∈ U, ∑ p ∈ scaleRange2D U ε,
          if isType1PointScale2D R B ε shift θ x p then 32 else 0 :=
        Finset.sum_comm
    _ ≤ ∑ _ ∈ U, 1056 := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        set S := (scaleRange2D U ε).filter (fun p ↦ isType1PointScale2D R B ε shift θ x p)
        have hScard : S.card ≤ 33 := by
          by_cases hS : S.Nonempty
          · have hsub : S ⊆ Finset.Ico (S.min' hS) (S.min' hS + 33) := by
              intro p hp
              rw [Finset.mem_Ico]
              refine ⟨Finset.min'_le S p hp, planar_type1_scale_gap hε0
                (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
                (Finset.mem_filter.mp hp).2⟩
            exact (Finset.card_le_card hsub).trans_eq (by simp)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp
        omega
    _ = 1056 * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end Type1Sparsity

end Papers.arxiv_2607_10062

end
