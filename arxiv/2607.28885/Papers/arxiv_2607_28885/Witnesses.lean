module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.MainTheorem

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Concrete Non-Degenerate Joint Non-Vacuity Witnesses

This module constructs explicit, non-degenerate polytopes in canonical form:
- the 2D square `quarterSquare = [-1/4, 1/4]² ⊆ ℝ²` with `4` halfspaces (`γ = 1/2`, `ε = 1/8`), and
- the 1D interval `quarterInterval = [-1/4, 1/4] ⊆ ℝ¹` with `2` halfspaces (`γ = 1/2`),

and jointly instantiates all main theorems (`exists_maximalDeloneSet`, `packing_covering`,
`delone_size_bound`, `apm_overlap_bound`, `apm_finger_search`, `apm_query_time`, `apm_space_bound`,
`apm_construction`, `main_theorem`, and `main_theorem_dim_one`) on concrete interior and exterior
query points, witnessing full joint satisfiability and non-trivial query behavior (`answer = true`
on distinct interior points and `answer = false` outside `K`).

## Main definitions

* `Papers.arxiv_2607_28885.quarterSquareHalfspaces`
* `Papers.arxiv_2607_28885.quarterSquare`
* `Papers.arxiv_2607_28885.quarterSquareInteriorPt`
* `Papers.arxiv_2607_28885.quarterSquareExteriorPt`
* `Papers.arxiv_2607_28885.quarterIntervalHalfspaces`
* `Papers.arxiv_2607_28885.quarterInterval`

## Main results

* `Papers.arxiv_2607_28885.isCanonicalForm_quarterSquare`
* `Papers.arxiv_2607_28885.coe_quarterSquare_eq_polytope`
* `Papers.arxiv_2607_28885.witness_delone_and_apm_quarterSquare`
* `Papers.arxiv_2607_28885.witness_apm_construction_quarterSquare`
* `Papers.arxiv_2607_28885.witness_main_theorem_quarterSquare`
* `Papers.arxiv_2607_28885.witness_main_theorem_dim_one_quarterInterval`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology

/-! ### 2D Concrete Witness: `[-1/4, 1/4]²` with 4 Halfspaces -/

/-- The four axis-aligned halfspaces cutting out the 2D square `[-1/4, 1/4]²`. -/
noncomputable def quarterSquareHalfspaces : List (Halfspace 2) :=
  [ ⟨EuclideanSpace.single 0 1, 1 / 4⟩,
    ⟨-EuclideanSpace.single 0 1, 1 / 4⟩,
    ⟨EuclideanSpace.single 1 1, 1 / 4⟩,
    ⟨-EuclideanSpace.single 1 1, 1 / 4⟩ ]

private theorem inner_single_two (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) x = x.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  fin_cases i <;> simp [EuclideanSpace.single, star_trivial]

private theorem mem_polytopeOfHalfspaces_quarterSquare_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ polytopeOfHalfspaces quarterSquareHalfspaces ↔
      |x.ofLp 0| ≤ 1 / 4 ∧ |x.ofLp 1| ≤ 1 / 4 := by
  rw [mem_polytopeOfHalfspaces_iff]
  simp only [quarterSquareHalfspaces, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, inner_neg_left, inner_single_two, abs_le]
  constructor
  · rintro ⟨h0p, h0m, h1p, h1m⟩
    exact ⟨⟨by linarith, h0p⟩, ⟨by linarith, h1p⟩⟩
  · rintro ⟨⟨h0m, h0p⟩, ⟨h1m, h1p⟩⟩
    exact ⟨h0p, by linarith, h1p, by linarith⟩

private theorem norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 + |x.ofLp 1| ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private theorem quarterSquare_subset_closedBall :
    polytopeOfHalfspaces quarterSquareHalfspaces ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := by
  intro x hx
  rw [mem_polytopeOfHalfspaces_quarterSquare_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [norm_sq_fin2]
    have h0 : |x.ofLp 0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x.ofLp 0)]
    have h1 : |x.ofLp 1| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x.ofLp 1)]
    nlinarith
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by norm_num)] at hrt

/-- The concrete 2D convex body `[-1/4, 1/4]² ⊆ ℝ²`. -/
noncomputable def quarterSquare : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := polytopeOfHalfspaces quarterSquareHalfspaces
  convex' := convex_polytopeOfHalfspaces quarterSquareHalfspaces
  isCompact' :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)).of_isClosed_subset
      (isClosed_polytopeOfHalfspaces quarterSquareHalfspaces)
      quarterSquare_subset_closedBall
  nonempty' := ⟨0, (mem_polytopeOfHalfspaces_quarterSquare_iff 0).2 (by norm_num)⟩

/-- Halfspace representation of `quarterSquare`. -/
theorem coe_quarterSquare_eq_polytope :
    (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) =
      polytopeOfHalfspaces quarterSquareHalfspaces := by rfl

/-- `quarterSquare` is in `(1/2)`-canonical form (`B(0, 1/4) ⊆ [-1/4, 1/4]² ⊆ B(0, 1/2)`). -/
theorem isCanonicalForm_quarterSquare : IsCanonicalForm (1 / 2) quarterSquare where
  γ_pos := by norm_num
  γ_le_one := by norm_num
  closedBall_subset := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [coe_quarterSquare_eq_polytope, mem_polytopeOfHalfspaces_quarterSquare_iff]
    have hsq : |x.ofLp 0| ^ 2 + |x.ofLp 1| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← norm_sq_fin2]
      exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2
    have h0 : |x.ofLp 0| ≤ 1 / 4 := by
      have hrt := Real.sqrt_le_sqrt (show |x.ofLp 0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
    have h1 : |x.ofLp 1| ≤ 1 / 4 := by
      have hrt := Real.sqrt_le_sqrt (show |x.ofLp 1| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 by nlinarith)
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
    exact ⟨h0, h1⟩
  subset_closedBall := quarterSquare_subset_closedBall

/-- Non-zero interior query point `(1/16, 0) ∈ erosion (1/2) (1/8) quarterSquare`. -/
noncomputable def quarterSquareInteriorPt : EuclideanSpace ℝ (Fin 2) :=
  (1 / 16 : ℝ) • EuclideanSpace.single 0 1

/-- Exterior query point `(1, 0) ∉ quarterSquare`. -/
noncomputable def quarterSquareExteriorPt : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

theorem quarterSquareInteriorPt_ne_zero : quarterSquareInteriorPt ≠ 0 := by
  intro h
  have h0 : quarterSquareInteriorPt.ofLp 0 = (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 :=
    congrArg (fun v => v.ofLp 0) h
  simp [quarterSquareInteriorPt, EuclideanSpace.single] at h0

theorem quarterSquareInteriorPt_mem_erosion :
    quarterSquareInteriorPt ∈ erosion (1 / 2) (1 / 8) quarterSquare := by
  refine mem_erosion_iff.2 ⟨(1 / 8 : ℝ) • EuclideanSpace.single 0 1, ?_, ?_⟩
  · rw [coe_quarterSquare_eq_polytope, mem_polytopeOfHalfspaces_quarterSquare_iff]
    simp [EuclideanSpace.single]
    norm_num
  · dsimp [quarterSquareInteriorPt]
    rw [smul_smul]
    norm_num

theorem quarterSquareExteriorPt_notMem :
    quarterSquareExteriorPt ∉ (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_quarterSquare_eq_polytope, mem_polytopeOfHalfspaces_quarterSquare_iff]
  simp [quarterSquareExteriorPt, EuclideanSpace.single]
  norm_num

private theorem norm_single_zero_two :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = 1 := by
    rw [norm_sq_fin2]; simp [EuclideanSpace.single]
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

theorem quarterSquare_zero_far_from_frontier :
    ∀ b ∈ frontier (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))),
      (1 / 8 : ℝ) * Metric.diam (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) < dist 0 b := by
  intro b hb
  have hdiam : Metric.diam (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) ≤ 1 :=
    isCanonicalForm_quarterSquare.diam_le_one
  have hb_norm : 1 / 4 ≤ ‖b‖ := by
    have h := isCanonicalForm_quarterSquare.half_γ_le_norm_of_mem_frontier hb
    linarith
  rw [dist_zero_left]
  linarith

theorem quarterSquareInteriorPt_far_from_frontier :
    ∀ b ∈ frontier (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))),
      (1 / 8 : ℝ) * Metric.diam (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) <
        dist quarterSquareInteriorPt b := by
  intro b hb
  have hdiam : Metric.diam (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) ≤ 1 :=
    isCanonicalForm_quarterSquare.diam_le_one
  have hb_norm : 1 / 4 ≤ ‖b‖ := by
    have h := isCanonicalForm_quarterSquare.half_γ_le_norm_of_mem_frontier hb
    linarith
  have hp_norm : ‖quarterSquareInteriorPt‖ = 1 / 16 := by
    dsimp [quarterSquareInteriorPt]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_single_zero_two, mul_one]
  have htri : ‖b‖ - ‖quarterSquareInteriorPt‖ ≤ dist quarterSquareInteriorPt b := by
    rw [dist_comm, dist_eq_norm]
    linarith [norm_sub_norm_le b quarterSquareInteriorPt]
  linarith

/-! ### Joint Non-Vacuity Witnesses for Delone Sets, APM Graph, Construction & Theorem 1.1 -/

/-- Joint non-vacuity witness instantiating `exists_maximalDeloneSet`, `packing_covering`,
`delone_size_bound`, `apm_overlap_bound`, `apm_finger_search`, `apm_query_time`, and
`apm_space_bound` on `quarterSquare` (`d = 2`, `γ = 1/2`, `ε = 1/8`). -/
theorem witness_delone_and_apm_quarterSquare :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 2))) (C_sz C_f C_q C_sp : ℝ),
      0 < C_sz ∧ 0 < C_f ∧ 0 < C_q ∧ 0 < C_sp ∧
      IsMaximalDeloneSet quarterSquare (1 / 2) (1 / 8) (X : Set _) ∧
      (X.card : ℝ) ≤ C_sz * (1 / (1 / 8 : ℝ)) ^ (((2 : ℝ) - 1) / 2) ∧
      ∃ (root : { x // x ∈ X }),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ macbeathCoveringEllipsoid quarterSquare root.1 ∧
        let _ : DecidableRel (exactAPMGraph quarterSquare X).Adj := Classical.decRel _
        (∀ u, ((exactAPMGraph quarterSquare X).degree u : ℝ) ≤ (24 * (2 : ℝ)) ^ 4) ∧
        (apmStorageSize (exactAPMGraph quarterSquare X) : ℝ) ≤
          C_sp * (1 / (1 / 8 : ℝ)) ^ (((2 : ℝ) - 1) / 2) ∧
        (apmSearchExact quarterSquare X 0 quarterSquareInteriorPt root).answer = true ∧
        (apmSearchExact quarterSquare X 0 quarterSquareExteriorPt root).answer = false ∧
        (((apmSearchExact quarterSquare X 0 quarterSquareInteriorPt root).steps *
            ((exactAPMGraph quarterSquare X).maxDegree + 1) : ℕ) : ℝ) ≤
          C_f * (1 + hilbertDist quarterSquare 0 quarterSquareInteriorPt) ∧
        (((apmSearchExact quarterSquare X 0 quarterSquareInteriorPt root).steps *
            ((exactAPMGraph quarterSquare X).maxDegree + 1) : ℕ) : ℝ) ≤
          C_q * (1 + Real.log (1 / (1 / 8 : ℝ))) := by
  classical
  have hK := isCanonicalForm_quarterSquare
  have hγ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hε0 : (0 : ℝ) < 1 / 8 := by norm_num
  have hε : 2 * (1 / 8 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨X, hX⟩ := exists_maximalDeloneSet (by omega : 1 ≤ 2) hK hε0 hε
  obtain ⟨_, _, hcov, _⟩ := packing_covering (by omega : 1 ≤ 2) hK hε0 hε hX
  have h0_cov : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ⋃ x ∈ (X : Set _), macbeathCoveringEllipsoid quarterSquare x :=
    hcov (zero_mem_erosion hK.zero_mem)
  rcases Set.mem_iUnion₂.1 h0_cov with ⟨r, hrX, h0r⟩
  let root : { x // x ∈ X } := ⟨r, Finset.mem_coe.1 hrX⟩
  obtain ⟨C_sz, hC_sz, hsz⟩ := delone_size_bound (d := 2) (by omega) hγ0 hγ1
  obtain ⟨C_f, hC_f, hf⟩ := apm_finger_search (d := 2) (by omega)
  obtain ⟨C_q, hC_q, hq⟩ := apm_query_time (d := 2) (by omega) hγ0 hγ1
  obtain ⟨C_sp, hC_sp, hsp⟩ := apm_space_bound (d := 2) (by omega) hγ0 hγ1
  have hfinger := hf hK hε0 hε hX (zero_mem_erosion hK.zero_mem) quarterSquareInteriorPt_mem_erosion
    root h0r
  have hqin := hq hK hε0 hε hX root h0r quarterSquareInteriorPt
  have hqout := hq hK hε0 hε hX root h0r quarterSquareExteriorPt
  have hout_false :
      (apmSearchExact quarterSquare X 0 quarterSquareExteriorPt root).answer = false :=
    Bool.eq_false_iff.2 fun ht => quarterSquareExteriorPt_notMem (hqout.2.1 ht)
  refine ⟨X, C_sz, C_f, C_q, C_sp, hC_sz, hC_f, hC_q, hC_sp, hX,
    hsz quarterSquare hK (1 / 8) hε0 hε X hX.toIsPackingEllipsoidSet,
    root, h0r,
    fun u => apm_overlap_bound (by omega) hK hε0 hε hX.toIsPackingEllipsoidSet u,
    hsp hK hε0 hε hX.toIsPackingEllipsoidSet,
    hfinger.1, hout_false, hfinger.2.2, hqin.2.2⟩

/-- Joint non-vacuity witness instantiating `apm_construction` (**Lemma 4.5**) on
`quarterSquare` and `quarterSquareHalfspaces` (`d = 2`, `γ = 1/2`, `ε = 1/8`, `n = 4`). -/
theorem witness_apm_construction_quarterSquare :
    ∃ C_space C_query C_finger C_build : ℝ,
      0 < C_space ∧ 0 < C_query ∧ 0 < C_finger ∧ 0 < C_build ∧
      let ds := constructAPM (by omega : 1 ≤ 2) (1 / 2) (1 / 8) quarterSquareHalfspaces
      (ds.constructionOps : ℝ) ≤ C_build * ((4 : ℝ) + (1 / (1 / 8 : ℝ)) ^ 4) ∧
      (ds.spaceWords : ℝ) ≤ C_space * (1 / (1 / 8 : ℝ)) ^ (((2 : ℝ) - 1) / 2) ∧
      (ds.query quarterSquareInteriorPt).answer = true ∧
      (ds.query quarterSquareExteriorPt).answer = false ∧
      ((ds.query quarterSquareInteriorPt).steps * (ds.maxDegree + 1) : ℕ) ≤
        C_query * (1 + Real.log (1 / (1 / 8 : ℝ))) ∧
      ∃ (finger : { x // x ∈ ds.centers }),
        (ds.fingerQuery 0 quarterSquareInteriorPt finger).answer = true ∧
        ((ds.fingerQuery 0 quarterSquareInteriorPt finger).steps * (ds.maxDegree + 1) : ℕ) ≤
          C_finger * (1 + hilbertDist quarterSquare 0 quarterSquareInteriorPt) := by
  obtain ⟨Cs, Cq, Cf, Cb, hCs, hCq, hCf, hCb, hcons⟩ :=
    apm_construction (d := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨hbuild, hspace, _, hquery, hfinger⟩ :=
    hcons isCanonicalForm_quarterSquare coe_quarterSquare_eq_polytope
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  set ds := constructAPM (by omega : 1 ≤ 2) (1 / 2) (1 / 8) quarterSquareHalfspaces
  have hqin := hquery quarterSquareInteriorPt
  have hqout := hquery quarterSquareExteriorPt
  have hout_false : (ds.query quarterSquareExteriorPt).answer = false :=
    Bool.eq_false_iff.2 fun ht => quarterSquareExteriorPt_notMem (hqout.2.1 ht)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ds.covEllipsoid ds.root.1 := by
    have hroot0 : ds.root.1 = 0 := constructAPM_root_val _ _ _ _
    rw [← hroot0]
    exact ds.self_mem_covEllipsoid ds.root.1
  have hf0 := hfinger (zero_mem_erosion isCanonicalForm_quarterSquare.zero_mem)
    quarterSquareInteriorPt_mem_erosion ds.root h0_mem
  have hlen : (quarterSquareHalfspaces.length : ℝ) = 4 := by norm_num [quarterSquareHalfspaces]
  rw [hlen] at hbuild
  exact ⟨Cs, Cq, Cf, Cb, hCs, hCq, hCf, hCb, hbuild, hspace,
    hqin.1 quarterSquareInteriorPt_mem_erosion, hout_false, hqin.2.2,
    ds.root, hf0.1, hf0.2.2⟩

/-- Joint non-vacuity witness instantiating `main_theorem` (**Theorem 1.1**) on
`quarterSquare` and `quarterSquareHalfspaces` (`d = 2`, `γ = 1/2`, `ε = 1/8`, `n = 4`). -/
theorem witness_main_theorem_quarterSquare :
    ∃ C_space C_query C_finger C_build : ℝ,
      0 < C_space ∧ 0 < C_query ∧ 0 < C_finger ∧ 0 < C_build ∧
      let ds := constructAPM (by omega : 1 ≤ 2) (1 / 2) ((1 / 2 : ℝ) ^ 2 * (1 / 8))
        quarterSquareHalfspaces
      (ds.constructionOps : ℝ) ≤ C_build * ((4 : ℝ) + (1 / (1 / 8 : ℝ)) ^ 4) ∧
      (ds.spaceWords : ℝ) ≤ C_space * (1 / (1 / 8 : ℝ)) ^ (((2 : ℝ) - 1) / 2) ∧
      (ds.query quarterSquareInteriorPt).answer = true ∧
      (ds.query quarterSquareExteriorPt).answer = false ∧
      ∃ (finger : { x // x ∈ ds.centers }),
        (ds.fingerQuery 0 quarterSquareInteriorPt finger).answer = true ∧
        ((ds.fingerQuery 0 quarterSquareInteriorPt finger).steps * (ds.maxDegree + 1) : ℕ) ≤
          C_finger * (1 + hilbertDist quarterSquare 0 quarterSquareInteriorPt) := by
  obtain ⟨Cs, Cq, Cf, Cb, hCs, hCq, hCf, hCb, hmain⟩ :=
    main_theorem (d := 2) (by omega) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  obtain ⟨hbuild, hspace, hquery, hfinger⟩ :=
    hmain isCanonicalForm_quarterSquare coe_quarterSquare_eq_polytope
      (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
  set ds := constructAPM (by omega : 1 ≤ 2) (1 / 2) ((1 / 2 : ℝ) ^ 2 * (1 / 8))
    quarterSquareHalfspaces
  have hp_mem : quarterSquareInteriorPt ∈ (quarterSquare : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_quarterSquare_eq_polytope, mem_polytopeOfHalfspaces_quarterSquare_iff]
    simp [quarterSquareInteriorPt, EuclideanSpace.single]
    norm_num
  have hqin := hquery quarterSquareInteriorPt
  have hqout := hquery quarterSquareExteriorPt
  have hout_false : (ds.query quarterSquareExteriorPt).answer = false :=
    Bool.eq_false_iff.2 fun ht => quarterSquareExteriorPt_notMem (hqout.2.1 ht)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ds.covEllipsoid ds.root.1 := by
    have hroot0 : ds.root.1 = 0 := constructAPM_root_val _ _ _ _
    rw [← hroot0]
    exact ds.self_mem_covEllipsoid ds.root.1
  have hf0 := hfinger isCanonicalForm_quarterSquare.zero_mem quarterSquare_zero_far_from_frontier
    hp_mem quarterSquareInteriorPt_far_from_frontier ds.root h0_mem
  have hlen : (quarterSquareHalfspaces.length : ℝ) = 4 := by norm_num [quarterSquareHalfspaces]
  rw [hlen] at hbuild
  exact ⟨Cs, Cq, Cf, Cb, hCs, hCq, hCf, hCb, hbuild, hspace,
    hqin.1 hp_mem quarterSquareInteriorPt_far_from_frontier, hout_false,
    ds.root, hf0.1, hf0.2.2⟩

/-! ### 1D Concrete Witness: `[-1/4, 1/4]` with 2 Halfspaces -/

/-- The two halfspaces cutting out the 1D interval `[-1/4, 1/4]`. -/
noncomputable def quarterIntervalHalfspaces : List (Halfspace 1) :=
  [ ⟨EuclideanSpace.single 0 1, 1 / 4⟩,
    ⟨-EuclideanSpace.single 0 1, 1 / 4⟩ ]

private theorem inner_single_one (x : EuclideanSpace ℝ (Fin 1)) :
    inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) x = x.ofLp 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp [EuclideanSpace.single, star_trivial]

private theorem mem_polytopeOfHalfspaces_quarterInterval_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ polytopeOfHalfspaces quarterIntervalHalfspaces ↔ |x.ofLp 0| ≤ 1 / 4 := by
  rw [mem_polytopeOfHalfspaces_iff]
  simp only [quarterIntervalHalfspaces, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, inner_neg_left, inner_single_one, abs_le]
  constructor
  · rintro ⟨hp, hm⟩; exact ⟨by linarith, hp⟩
  · rintro ⟨hm, hp⟩; exact ⟨hp, by linarith⟩

private theorem quarterInterval_subset_closedBall :
    polytopeOfHalfspaces quarterIntervalHalfspaces ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := by
  intro x hx
  rw [mem_polytopeOfHalfspaces_quarterInterval_iff] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
    nlinarith [abs_nonneg (x.ofLp 0)]
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq (by norm_num)] at hrt

/-- The concrete 1D convex body `[-1/4, 1/4] ⊆ ℝ¹`. -/
noncomputable def quarterInterval : ConvexBody (EuclideanSpace ℝ (Fin 1)) where
  carrier := polytopeOfHalfspaces quarterIntervalHalfspaces
  convex' := convex_polytopeOfHalfspaces quarterIntervalHalfspaces
  isCompact' :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)).of_isClosed_subset
      (isClosed_polytopeOfHalfspaces quarterIntervalHalfspaces)
      quarterInterval_subset_closedBall
  nonempty' := ⟨0, (mem_polytopeOfHalfspaces_quarterInterval_iff 0).2 (by norm_num)⟩

theorem isCanonicalForm_quarterInterval : IsCanonicalForm (1 / 2) quarterInterval where
  γ_pos := by norm_num
  γ_le_one := by norm_num
  closedBall_subset := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change x ∈ polytopeOfHalfspaces quarterIntervalHalfspaces
    rw [mem_polytopeOfHalfspaces_quarterInterval_iff]
    have hsq : |x.ofLp 0| ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have hn : ‖x‖ ^ 2 = |x.ofLp 0| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
      rw [← hn]
      exact pow_le_pow_left₀ (norm_nonneg x) (by linarith) 2
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (by norm_num)] at hrt
  subset_closedBall := quarterInterval_subset_closedBall

/-- Joint non-vacuity witness instantiating `main_theorem_dim_one` on `quarterInterval`. -/
theorem witness_main_theorem_dim_one_quarterInterval :
    let iv := extractInterval1D quarterIntervalHalfspaces
    iv.1 ≤ -(1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ iv.2 ∧
      (iv.1 ≤ (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 ∧
        (0 : EuclideanSpace ℝ (Fin 1)).ofLp 0 ≤ iv.2) ∧
      ¬ (iv.1 ≤ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 ∧
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 ≤ iv.2) := by
  obtain ⟨hlo, hhi, hiff⟩ :=
    main_theorem_dim_one (γ := 1 / 2) (by norm_num) isCanonicalForm_quarterInterval (by rfl)
  refine ⟨by linarith, by linarith, (hiff 0).1 isCanonicalForm_quarterInterval.zero_mem, ?_⟩
  intro hmem
  have h1 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
      polytopeOfHalfspaces quarterIntervalHalfspaces := (hiff _).2 hmem
  rw [mem_polytopeOfHalfspaces_quarterInterval_iff] at h1
  simp [EuclideanSpace.single] at h1
  norm_num at h1

end Papers.arxiv_2607_28885
