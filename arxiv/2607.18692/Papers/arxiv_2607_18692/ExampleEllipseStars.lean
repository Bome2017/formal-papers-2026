module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_18692.SpectralExampleHelpers

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fixed Ellipse Rips Complex Under Different Hodge Stars

Formalization of the second experimental validation example ("Fixed complex, different Hodge
stars") in Section 6 of Chen and Wilcox (*Geometry-Induced Hodge Stars on Rips and Dowker--Rips
Complexes*, `arXiv:2607.18692`).

## Main declarations

- **Ellipse point cloud and pairwise squared distances**: `ellipsePts`, `ellipsePts_zero`,
  `ellipsePts_one`, `ellipsePts_two`, `ellipsePts_three`, `ellipsePts_four`, `ellipsePts_five`,
  `dist_sq_ellipsePts`.
- **Vietoris--Rips complex, simplex enumerations, and Betti numbers**: `ellipseRips`,
  `ellipseCellZeroEquiv`, `ellipseCellOneEquiv`, `ellipseCellTwoEquiv`,
  `isEmpty_ellipseRips_three`, `faceCount_ellipseRips`, `bettiNumber_ellipseRips_zero`,
  `bettiNumber_ellipseRips_one`, `bettiNumber_ellipseRips_two`.
- **Symmetry block-diagonalization of the degree-zero Hodge Laplacian**:
  `IsKleinianSymmetricWeight`, `charpoly_ellipseRips_zero_of_kleinian`.
- **Certified spectra and comparison across identity, volume, and soft-witness stars**:
  `laplacianEigenvalues_ellipseRips_identity`, `firstNonzeroEigenvalue_ellipseRips_identity`,
  `laplacianEigenvalues_ellipseRips_volume_bounds`,
  `laplacianEigenvalues_ellipseRips_softWitness_bounds`,
  `ellipseRips_kernel_and_firstNonzero_comparison`.

## Source correspondence

- `paper_hodge_star.tex`, Section 6 (`\label{sec:experiments}`), second example ("Fixed complex,
  different Hodge stars").
-/

public section

noncomputable section

open Polynomial Matrix
open scoped RealInnerProductSpace

namespace Papers.arxiv_2607_18692.Examples

/-! ### 1. Six-point ellipse cloud and exact algebraic distances -/

/-- Six-point ellipse sample `x_j = ((3/2) cos(2πj/6), (7/10) sin(2πj/6))` in `ℝ²`. -/
def ellipsePts (j : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  r2Pt ((3 / 2 : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 6))
    ((7 / 10 : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) / 6))

theorem ellipsePts_def (j : Fin 6) :
    ellipsePts j = r2Pt ((3 / 2 : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 6))
      ((7 / 10 : ℝ) * Real.sin (2 * Real.pi * (j : ℝ) / 6)) := by
  rfl

@[simp]
theorem ellipsePts_zero : ellipsePts 0 = r2Pt (3 / 2) 0 := by
  rw [ellipsePts_def]
  congr 1 <;> simp

@[simp]
theorem ellipsePts_one : ellipsePts 1 = r2Pt (3 / 4) (7 * Real.sqrt 3 / 20) := by
  rw [ellipsePts_def, show 2 * Real.pi * (((1 : Fin 6) : ℕ) : ℝ) / 6 = Real.pi / 3 by
    norm_num; ring, Real.cos_pi_div_three, Real.sin_pi_div_three]; congr 1 <;> ring

@[simp]
theorem ellipsePts_two : ellipsePts 2 = r2Pt (-3 / 4) (7 * Real.sqrt 3 / 20) := by
  rw [ellipsePts_def, show 2 * Real.pi * (((2 : Fin 6) : ℕ) : ℝ) / 6 = Real.pi - Real.pi / 3 by
    norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]; congr 1 <;> ring

@[simp]
theorem ellipsePts_three : ellipsePts 3 = r2Pt (-3 / 2) 0 := by
  rw [ellipsePts_def, show 2 * Real.pi * (((3 : Fin 6) : ℕ) : ℝ) / 6 = Real.pi by norm_num; ring,
    Real.cos_pi, Real.sin_pi]; congr 1 <;> ring

@[simp]
theorem ellipsePts_four : ellipsePts 4 = r2Pt (-3 / 4) (-7 * Real.sqrt 3 / 20) := by
  rw [ellipsePts_def, show 2 * Real.pi * (((4 : Fin 6) : ℕ) : ℝ) / 6 = Real.pi / 3 + Real.pi by
    norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
    Real.sin_pi_div_three]; congr 1 <;> ring

@[simp]
theorem ellipsePts_five : ellipsePts 5 = r2Pt (3 / 4) (-7 * Real.sqrt 3 / 20) := by
  rw [ellipsePts_def, show 2 * Real.pi * (((5 : Fin 6) : ℕ) : ℝ) / 6 = 2 * Real.pi - Real.pi / 3 by
    norm_num; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three,
    Real.sin_pi_div_three]; congr 1 <;> ring

/-- Exact rational matrix of pairwise squared Euclidean distances on `ellipsePts`. -/
def ellipseDistSqVal : Fin 6 → Fin 6 → ℝ
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 0
  | 0, 1 | 1, 0 | 0, 5 | 5, 0 | 2, 3 | 3, 2 | 3, 4 | 4, 3 => 93 / 100
  | 1, 2 | 2, 1 | 4, 5 | 5, 4 => 9 / 4
  | 1, 5 | 5, 1 | 2, 4 | 4, 2 => 147 / 100
  | 1, 4 | 4, 1 | 2, 5 | 5, 2 => 372 / 100
  | 0, 2 | 2, 0 | 0, 4 | 4, 0 | 1, 3 | 3, 1 | 3, 5 | 5, 3 => 543 / 100
  | 0, 3 | 3, 0 => 9

/-- Every pairwise squared Euclidean distance between points of `ellipsePts` equals the exact
rational value `ellipseDistSqVal i j`. -/
theorem dist_sq_ellipsePts (i j : Fin 6) :
    dist (ellipsePts i) (ellipsePts j) ^ 2 = ellipseDistSqVal i j := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [dist_sq_r2Pt]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ellipsePts_zero, ellipsePts_one,
      ellipsePts_two, ellipsePts_three, ellipsePts_four, ellipsePts_five,
      r2Pt_zero, r2Pt_one, ellipseDistSqVal] <;> ring_nf <;> simp only [hs3] <;> norm_num

/-- Pairwise distance threshold characterization at scale `17 / 10` on `ellipsePts`. -/
theorem dist_ellipsePts_le_iff (i j : Fin 6) :
    dist (ellipsePts i) (ellipsePts j) ≤ 17 / 10 ↔
      i = j ∨ ({i, j} : Finset (Fin 6)) ∈
        ({{0, 1}, {0, 5}, {2, 3}, {3, 4}, {1, 2}, {4, 5}, {1, 5}, {2, 4}} :
          Finset (Finset (Fin 6))) := by
  rw [(sq_le_sq₀ dist_nonneg (by norm_num)).symm, dist_sq_ellipsePts]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ellipseDistSqVal] <;> norm_num <;> decide

/-! ### 2. Closed Vietoris--Rips complex, simplex enumerations, and Betti numbers -/

/-- Closed Vietoris--Rips complex on `ellipsePts` at Rips scale `17 / 10`. -/
def ellipseRips : AbstractSimplicialComplex (Fin 6) :=
  closedVietorisRips ellipsePts (17 / 10)

theorem ellipseRips_def : ellipseRips = closedVietorisRips ellipsePts (17 / 10) := by rfl

private lemma mem_ellipseRips_iff {σ : Finset (Fin 6)} :
    σ ∈ ellipseRips ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, dist (ellipsePts u) (ellipsePts v) ≤ 17 / 10 := by
  rw [ellipseRips_def, mem_closedVietorisRips_iff (by norm_num)]

/-- Explicit list of the `8` edges of `ellipseRips` grouped into types `A`, `B`, and `C`. -/
def ellipseEdgeSet : Fin 8 → Finset (Fin 6)
  | 0 => {0, 1} | 1 => {0, 5} | 2 => {2, 3} | 3 => {3, 4}
  | 4 => {1, 2} | 5 => {4, 5} | 6 => {1, 5} | 7 => {2, 4}

/-- Explicit list of the `2` triangles of `ellipseRips`. -/
def ellipseTriSet : Fin 2 → Finset (Fin 6)
  | 0 => {0, 1, 5}
  | 1 => {2, 3, 4}

private lemma ellipseEdgeSet_mem (m : Fin 8) : ellipseEdgeSet m ∈ ellipseRips := by
  rw [mem_ellipseRips_iff]
  refine ⟨by fin_cases m <;> decide, fun u hu v hv ↦ ?_⟩
  rw [dist_ellipsePts_le_iff]
  fin_cases m <;> fin_cases u <;> fin_cases v <;>
    first | (exfalso; revert hu; decide) | (exfalso; revert hv; decide) | decide

private lemma ellipseTriSet_mem (t : Fin 2) : ellipseTriSet t ∈ ellipseRips := by
  rw [mem_ellipseRips_iff]
  refine ⟨by fin_cases t <;> decide, fun u hu v hv ↦ ?_⟩
  rw [dist_ellipsePts_le_iff]
  fin_cases t <;> fin_cases u <;> fin_cases v <;>
    first | (exfalso; revert hu; decide) | (exfalso; revert hv; decide) | decide

/-- Exact `Fin 6` enumeration of the `0`-simplices (vertices) of `ellipseRips`. -/
def ellipseCellZeroEquiv : Fin 6 ≃ ellipseRips.RealizationCell 0 where
  toFun j := AbstractSimplicialComplex.RealizationCell.vertex ellipseRips j
  invFun c := c.vertexEmbedding 0
  left_inv j := AbstractSimplicialComplex.RealizationCell.vertexEmbedding_vertex j 0
  right_inv c := c.eq_vertex.symm

@[simp]
theorem ellipseCellZeroEquiv_apply (j : Fin 6) :
    ellipseCellZeroEquiv j = AbstractSimplicialComplex.RealizationCell.vertex ellipseRips j := by
  rfl

/-- `Fintype` instance on `ellipseRips.RealizationCell 0` induced by `ellipseCellZeroEquiv`. -/
instance instFintypeEllipseCell0 : Fintype (ellipseRips.RealizationCell 0) :=
  Fintype.ofEquiv (Fin 6) ellipseCellZeroEquiv

/-- `DecidableEq` instance on `ellipseRips.RealizationCell 0` from `ellipseCellZeroEquiv`. -/
instance instDecidableEqEllipseCell0 : DecidableEq (ellipseRips.RealizationCell 0) :=
  ellipseCellZeroEquiv.symm.decidableEq

private lemma cell_eq_image {k : ℕ} (c : ellipseRips.RealizationCell k) :
    c.1.1 = Finset.univ.image c.vertexEmbedding := c.image_vertexEmbedding.symm

private lemma mem_ellipseEdgeSet_of_cell (c : ellipseRips.RealizationCell 1) :
    ∃ m : Fin 8, c.1.1 = ellipseEdgeSet m := by
  let u := c.vertexEmbedding 0; let v := c.vertexEmbedding 1
  have huv : u < v := c.strictMono_vertexEmbedding (by decide)
  have hpair : c.1.1 = {u, v} := by
    rw [cell_eq_image c]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by fin_cases a <;> simp [← ha, u, v],
      fun h ↦ by rcases h with rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  have hd := (dist_ellipsePts_le_iff u v).mp
    ((mem_ellipseRips_iff.mp c.1.2).2 u (c.vertexEmbedding_mem 0) v (c.vertexEmbedding_mem 1))
  rcases hd with heq | hmem
  · exact absurd heq huv.ne
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h
    exacts [⟨0, hpair.trans h⟩, ⟨1, hpair.trans h⟩, ⟨2, hpair.trans h⟩, ⟨3, hpair.trans h⟩,
      ⟨4, hpair.trans h⟩, ⟨5, hpair.trans h⟩, ⟨6, hpair.trans h⟩, ⟨7, hpair.trans h⟩]

/-- Exact `Fin 8` enumeration of the `1`-simplices (edges) of `ellipseRips`. -/
def ellipseCellOneEquiv : Fin 8 ≃ ellipseRips.RealizationCell 1 :=
  Equiv.ofBijective
    (fun m ↦ mkCell ellipseRips 1 (ellipseEdgeSet m) (ellipseEdgeSet_mem m)
      (by fin_cases m <;> decide))
    ⟨fun i j h ↦ by
        have hv := congrArg (fun c ↦ c.1.1) h
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by decide),
      fun c ↦ let ⟨m, hm⟩ := mem_ellipseEdgeSet_of_cell c
        ⟨m, AbstractSimplicialComplex.RealizationCell.ext hm.symm⟩⟩

@[simp]
theorem ellipseCellOneEquiv_val (m : Fin 8) :
    (ellipseCellOneEquiv m).1.1 = ellipseEdgeSet m := by rfl

private lemma mem_ellipseTriSet_of_cell (c : ellipseRips.RealizationCell 2) :
    ∃ t : Fin 2, c.1.1 = ellipseTriSet t := by
  let u := c.vertexEmbedding 0; let v := c.vertexEmbedding 1; let w := c.vertexEmbedding 2
  have huv : u < v := c.strictMono_vertexEmbedding (by decide)
  have hvw : v < w := c.strictMono_vertexEmbedding (by decide)
  have htri : c.1.1 = {u, v, w} := by
    rw [cell_eq_image c]; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ by fin_cases a <;> simp [← ha, u, v, w],
      fun h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  have hduv := (dist_ellipsePts_le_iff u v).mp
    ((mem_ellipseRips_iff.mp c.1.2).2 u (c.vertexEmbedding_mem 0) v (c.vertexEmbedding_mem 1))
  have hdvw := (dist_ellipsePts_le_iff v w).mp
    ((mem_ellipseRips_iff.mp c.1.2).2 v (c.vertexEmbedding_mem 1) w (c.vertexEmbedding_mem 2))
  have hduw := (dist_ellipsePts_le_iff u w).mp
    ((mem_ellipseRips_iff.mp c.1.2).2 u (c.vertexEmbedding_mem 0) w (c.vertexEmbedding_mem 2))
  have hcase : ({u, v, w} : Finset (Fin 6)) = ellipseTriSet 0 ∨
      ({u, v, w} : Finset (Fin 6)) = ellipseTriSet 1 := by
    revert huv hvw hduv hdvw hduw; generalize u = a; generalize v = b; generalize w = d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
  rcases hcase with h0 | h1; exacts [⟨0, htri.trans h0⟩, ⟨1, htri.trans h1⟩]

/-- Exact `Fin 2` enumeration of the `2`-simplices (triangles) of `ellipseRips`. -/
def ellipseCellTwoEquiv : Fin 2 ≃ ellipseRips.RealizationCell 2 :=
  Equiv.ofBijective
    (fun t ↦ mkCell ellipseRips 2 (ellipseTriSet t) (ellipseTriSet_mem t)
      (by fin_cases t <;> decide))
    ⟨fun i j h ↦ by
        have hv := congrArg (fun c ↦ c.1.1) h
        fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by decide),
      fun c ↦ let ⟨t, ht⟩ := mem_ellipseTriSet_of_cell c
        ⟨t, AbstractSimplicialComplex.RealizationCell.ext ht.symm⟩⟩

@[simp]
theorem ellipseCellTwoEquiv_val (t : Fin 2) :
    (ellipseCellTwoEquiv t).1.1 = ellipseTriSet t := by rfl

/-- Every simplex of `ellipseRips` has cardinality at most `3` (maximal dimension `2`). -/
theorem card_le_three_of_mem_ellipseRips {σ : Finset (Fin 6)} (hσ : σ ∈ ellipseRips) :
    σ.card ≤ 3 := by
  have hpair (u v : Fin 6) (hnot : ¬ dist (ellipsePts u) (ellipsePts v) ≤ 17 / 10) :
      (σ ∩ ({u, v} : Finset (Fin 6))).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha.2 with rfl | rfl <;> rcases hb.2 with rfl | rfl
    · rfl
    · exact absurd ((mem_ellipseRips_iff.mp hσ).2 _ ha.1 _ hb.1) hnot
    · exact absurd ((mem_ellipseRips_iff.mp hσ).2 _ ha.1 _ hb.1)
        (fun h ↦ hnot (dist_comm (ellipsePts a) (ellipsePts b) ▸ h))
    · rfl
  have h03 := hpair 0 3 (by rw [dist_ellipsePts_le_iff]; decide)
  have h14 := hpair 1 4 (by rw [dist_ellipsePts_le_iff]; decide)
  have h25 := hpair 2 5 (by rw [dist_ellipsePts_le_iff]; decide)
  have hsub : σ ⊆ (σ ∩ {0, 3}) ∪ (σ ∩ {1, 4}) ∪ (σ ∩ {2, 5}) := fun x hx ↦ by
    fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] <;> tauto
  have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

/-- `ellipseRips` has no `3`-simplices (tetrahedra). -/
theorem isEmpty_ellipseRips_three : IsEmpty (ellipseRips.RealizationCell 3) :=
  ⟨fun c ↦ by have h := card_le_three_of_mem_ellipseRips c.1.2; have hc := c.2; omega⟩

/-- Exact face counts of `ellipseRips`: `6` vertices, `8` edges, `2` triangles, and `0` higher
simplices (for `16` total simplices). -/
theorem faceCount_ellipseRips :
    ellipseRips.faceCount 0 = 6 ∧ ellipseRips.faceCount 1 = 8 ∧ ellipseRips.faceCount 2 = 2 ∧
      ellipseRips.faceCount 3 = 0 ∧
      ellipseRips.faceCount 0 + ellipseRips.faceCount 1 + ellipseRips.faceCount 2 = 16 := by
  have h0 := faceCount_eq_card_equiv ellipseRips ellipseCellZeroEquiv
  have h1 := faceCount_eq_card_equiv ellipseRips ellipseCellOneEquiv
  have h2 := faceCount_eq_card_equiv ellipseRips ellipseCellTwoEquiv
  have h3 : ellipseRips.faceCount 3 = 0 :=
    have := isEmpty_ellipseRips_three
    faceCount_eq_card_equiv ellipseRips (Equiv.equivOfIsEmpty (Fin 0) _)
  exact ⟨h0, h1, h2, h3, by omega⟩

/-- `ellipseRips` is connected: `β₀(ellipseRips; ℝ) = 1`. -/
theorem bettiNumber_ellipseRips_zero : ellipseRips.bettiNumber ℝ 0 = 1 := by
  apply bettiNumber_zero_eq_one_of_spans_sub 0
  let vtx := AbstractSimplicialComplex.RealizationCell.vertex ellipseRips
  let R := LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := ellipseRips) ℝ 0)
  have hadj : ∀ {a b : Fin 6} {m : Fin 8}, a < b → ellipseEdgeSet m = {a, b} →
      Finsupp.single (vtx b) (1 : ℝ) - Finsupp.single (vtx a) 1 ∈ R :=
    fun {a b m} hab hm ↦ vertex_sub_mem_range_boundary_zero hab.ne'
      (Finset.pair_comm a b ▸ hm ▸ ellipseEdgeSet_mem m)
  have h01 := hadj (m := 0) (by decide) rfl
  have h05 := hadj (m := 1) (by decide) rfl
  have h02 : Finsupp.single (vtx 2) (1 : ℝ) - Finsupp.single (vtx 0) 1 ∈ R := by
    simpa [sub_add_sub_cancel] using Submodule.add_mem R (hadj (m := 4) (by decide) rfl) h01
  have h03 : Finsupp.single (vtx 3) (1 : ℝ) - Finsupp.single (vtx 0) 1 ∈ R := by
    simpa [sub_add_sub_cancel] using Submodule.add_mem R (hadj (m := 2) (by decide) rfl) h02
  have h04 : Finsupp.single (vtx 4) (1 : ℝ) - Finsupp.single (vtx 0) 1 ∈ R := by
    simpa [sub_add_sub_cancel] using Submodule.add_mem R (hadj (m := 3) (by decide) rfl) h03
  intro w; fin_cases w; exacts [by simp, h01, h02, h03, h04, h05]

/-- `ellipseRips` has vanishing second Betti number: `β₂(ellipseRips; ℝ) = 0`. -/
theorem bettiNumber_ellipseRips_two : ellipseRips.bettiNumber ℝ 2 = 0 := by
  have hker : LinearMap.ker (ellipseRips.orderedOutBoundary ℝ 2) = ⊥ := by
    rw [eq_bot_iff]; intro z hz
    have hbd : TauCeti.OrderedSimplicialChain.boundary (K := ellipseRips) ℝ 1 z = 0 := hz
    have hz_decomp : z = z (ellipseCellTwoEquiv 0) • Finsupp.single (ellipseCellTwoEquiv 0) 1 +
        z (ellipseCellTwoEquiv 1) • Finsupp.single (ellipseCellTwoEquiv 1) 1 := by
      ext c; obtain ⟨t, rfl⟩ := ellipseCellTwoEquiv.surjective c
      fin_cases t <;> simp [ellipseCellTwoEquiv.injective.eq_iff]
    rw [hz_decomp, map_add, map_smul, map_smul, TauCeti.OrderedSimplicialChain.boundary_single,
      TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_three,
      Fin.sum_univ_three] at hbd
    have hf0 := face_triple_val (a := (0 : Fin 6)) (b := 1) (c := 5) (by decide) (by decide)
      (ellipseCellTwoEquiv 0) rfl
    have hf1 := face_triple_val (a := (2 : Fin 6)) (b := 3) (c := 4) (by decide) (by decide)
      (ellipseCellTwoEquiv 1) rfl
    have heq : ∀ {c : ellipseRips.RealizationCell 1} {m : Fin 8},
        c.1.1 = ellipseEdgeSet m → c = ellipseCellOneEquiv m := fun {c m} h ↦
      AbstractSimplicialComplex.RealizationCell.ext (h.trans (ellipseCellOneEquiv_val m).symm)
    have hne : ∀ {c : ellipseRips.RealizationCell 1} {m : Fin 8},
        c.1.1 ≠ ellipseEdgeSet m → c ≠ ellipseCellOneEquiv m := fun hne h ↦
      hne (by rw [h, ellipseCellOneEquiv_val])
    have he0 := congrArg (fun f ↦ f (ellipseCellOneEquiv 0)) hbd
    have he2 := congrArg (fun f ↦ f (ellipseCellOneEquiv 2)) hbd
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply,
      Finsupp.single_apply, heq (m := 0) hf0.2.2,
      hne (m := 0) (by rw [hf0.1]; decide), hne (m := 0) (by rw [hf0.2.1]; decide),
      hne (m := 0) (by rw [hf1.1]; decide), hne (m := 0) (by rw [hf1.2.1]; decide),
      hne (m := 0) (by rw [hf1.2.2]; decide), ↓reduceIte] at he0
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply,
      Finsupp.single_apply, heq (m := 2) hf1.2.2,
      hne (m := 2) (by rw [hf0.1]; decide), hne (m := 2) (by rw [hf0.2.1]; decide),
      hne (m := 2) (by rw [hf0.2.2]; decide), hne (m := 2) (by rw [hf1.1]; decide),
      hne (m := 2) (by rw [hf1.2.1]; decide), ↓reduceIte] at he2
    norm_num [Fin.val_two] at he0 he2
    rw [Submodule.mem_bot, hz_decomp, he0, he2, zero_smul, zero_smul, add_zero]
  have hsub : Subsingleton (ellipseRips.SimplicialHomology ℝ 2) := ⟨fun a b ↦ by
    induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
    have hmem : ∀ u ∈ LinearMap.ker (ellipseRips.orderedOutBoundary ℝ 2), u = 0 := fun u hu ↦ by
      simpa using (hker ▸ hu : u ∈ (⊥ : Submodule ℝ _))
    exact congrArg Quotient.mk'' (Subtype.ext (by rw [hmem x.1 x.2, hmem y.1 y.2]))⟩
  rw [AbstractSimplicialComplex.bettiNumber_def]; exact Module.finrank_zero_of_subsingleton

/-- `ellipseRips` has one independent `1`-cycle: `β₁(ellipseRips; ℝ) = 1`. -/
theorem bettiNumber_ellipseRips_one : ellipseRips.bettiNumber ℝ 1 = 1 := by
  have hep := bettiNumber_one_eq_of_card_le_three
    (K := ellipseRips) (fun _ hσ ↦ card_le_three_of_mem_ellipseRips hσ) (Set.toFinite _)
  obtain ⟨hf0, hf1, hf2, _, _⟩ := faceCount_ellipseRips
  rw [hf0, hf1, hf2, bettiNumber_ellipseRips_zero, bettiNumber_ellipseRips_two] at hep; omega

/-! ### 3. General Kleinian `ℤ/2 × ℤ/2` block-diagonalization of `L₀^W` -/

/-- Symmetry weights for a `ℤ/2 × ℤ/2`-invariant positive weight family on `ellipseRips`,
specified by vertex weights `wU` (on `0, 3`), `wV` (on `1, 2, 4, 5`) and edge weights `wA`,
`wB`, `wC` on types `A`, `B`, `C`. -/
structure IsKleinianSymmetricWeight (w : ∀ m, ellipseRips.RealizationCell m → ℝ)
    (wU wV wA wB wC : ℝ) : Prop where
  wU_pos : 0 < wU
  wV_pos : 0 < wV
  wA_pos : 0 < wA
  wB_pos : 0 < wB
  wC_pos : 0 < wC
  w_0_0 : w 0 (ellipseCellZeroEquiv 0) = wU
  w_0_1 : w 0 (ellipseCellZeroEquiv 1) = wV
  w_0_2 : w 0 (ellipseCellZeroEquiv 2) = wV
  w_0_3 : w 0 (ellipseCellZeroEquiv 3) = wU
  w_0_4 : w 0 (ellipseCellZeroEquiv 4) = wV
  w_0_5 : w 0 (ellipseCellZeroEquiv 5) = wV
  w_1_0 : w 1 (ellipseCellOneEquiv 0) = wA
  w_1_1 : w 1 (ellipseCellOneEquiv 1) = wA
  w_1_2 : w 1 (ellipseCellOneEquiv 2) = wA
  w_1_3 : w 1 (ellipseCellOneEquiv 3) = wA
  w_1_4 : w 1 (ellipseCellOneEquiv 4) = wB
  w_1_5 : w 1 (ellipseCellOneEquiv 5) = wB
  w_1_6 : w 1 (ellipseCellOneEquiv 6) = wC
  w_1_7 : w 1 (ellipseCellOneEquiv 7) = wC

private def kleinianP : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 0, 1, 0, 0, 0; 0, 1, 0, 1, 1, 1; 0, 1, 0, -1, 1, -1;
     1, 0, -1, 0, 0, 0; 0, 1, 0, -1, -1, 1; 0, 1, 0, 1, -1, -1]

private def kleinianQ : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/2, 0, 0, 1/2, 0, 0; 0, 1/4, 1/4, 0, 1/4, 1/4; 1/2, 0, 0, -1/2, 0, 0;
     0, 1/4, -1/4, 0, -1/4, 1/4; 0, 1/4, 1/4, 0, -1/4, -1/4; 0, 1/4, -1/4, 0, 1/4, -1/4]

private lemma kleinianP_mul_Q : kleinianP * kleinianQ = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp [kleinianP, kleinianQ] <;> norm_num

private def kleinianB0 : Matrix (Fin 6) (Fin 8) ℝ :=
  !![-1, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, -1, 0, -1, 0; 0, 0, -1, 0, 1, 0, 0, -1;
     0, 0, 1, -1, 0, 0, 0, 0; 0, 0, 0, 1, 0, -1, 0, 1; 0, 1, 0, 0, 0, 1, 1, 0]

private def kleinianQB : Matrix (Fin 6) (Fin 8) ℝ :=
  !![-1/2, -1/2, 1/2, -1/2, 0, 0, 0, 0; 1/4, 1/4, -1/4, 1/4, 0, 0, 0, 0;
     -1/2, -1/2, -1/2, 1/2, 0, 0, 0, 0; 1/4, 1/4, 1/4, -1/4, -1/2, 1/2, 0, 0;
     1/4, -1/4, -1/4, -1/4, 0, 0, -1/2, -1/2; 1/4, -1/4, 1/4, 1/4, -1/2, -1/2, -1/2, 1/2]

private lemma kleinianQ_mul_B0 : kleinianQ * kleinianB0 = kleinianQB := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;> simp [kleinianQ, kleinianB0, kleinianQB] <;> norm_num

private lemma ellipse_boundary0_submatrix :
    (boundaryMatrix ellipseRips 0).submatrix ellipseCellZeroEquiv ellipseCellOneEquiv =
      kleinianB0 := by
  ext i j; rw [Matrix.submatrix_apply, ellipseCellZeroEquiv_apply]
  have hcol : ∀ {a b : Fin 6}, a < b → (ellipseCellOneEquiv j).1.1 = {a, b} →
      boundaryMatrix ellipseRips 0
        (AbstractSimplicialComplex.RealizationCell.vertex ellipseRips i)
        (ellipseCellOneEquiv j) =
      (if i = b then (1 : ℝ) else 0) - (if i = a then 1 else 0) := fun hab h ↦
    boundaryMatrix_zero_pair_apply hab (ellipseCellOneEquiv j) h
  fin_cases j <;>
    [rw [hcol (a := 0) (b := 1) (by decide) rfl];
     rw [hcol (a := 0) (b := 5) (by decide) rfl];
     rw [hcol (a := 2) (b := 3) (by decide) rfl];
     rw [hcol (a := 3) (b := 4) (by decide) rfl];
     rw [hcol (a := 1) (b := 2) (by decide) rfl];
     rw [hcol (a := 4) (b := 5) (by decide) rfl];
     rw [hcol (a := 1) (b := 5) (by decide) rfl];
     rw [hcol (a := 2) (b := 4) (by decide) rfl]] <;>
    fin_cases i <;> simp [kleinianB0]

private lemma charpoly_fin_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.charpoly = X ^ 2 - C (M 0 0 + M 1 1) * X + C (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue,
    one_ne_zero, zero_ne_one, ↓reduceIte, zero_sub, map_add, map_mul, map_sub]
  ring

/-- Universal characteristic polynomial factorization of `L₀^W` on `ellipseRips` for any
`ℤ/2 × ℤ/2`-invariant positive simplicial weight family. -/
theorem charpoly_ellipseRips_zero_of_kleinian
    {w : ∀ m, ellipseRips.RealizationCell m → ℝ} {wU wV wA wB wC : ℝ}
    (hk : IsKleinianSymmetricWeight w wU wV wA wB wC) :
    let a := wA⁻¹; let b := wB⁻¹; let c := wC⁻¹
    let tr := 2 * a * wU + (a + 2 * b) * wV
    let det := 4 * a * b * wU * wV
    let disc := tr ^ 2 - 4 * det
    let r₁ := (tr - Real.sqrt disc) / 2
    let r₂ := (tr + Real.sqrt disc) / 2
    0 ≤ disc ∧ r₁ ≤ r₂ ∧
      ((chainLaplacianMatrix ellipseRips w 0).submatrix
        ellipseCellZeroEquiv ellipseCellZeroEquiv).charpoly =
        (X - C 0) * (X - C (a * (2 * wU + wV))) * (X - C r₁) * (X - C r₂) *
          (X - C ((a + 2 * c) * wV)) * (X - C ((a + 2 * b + 2 * c) * wV)) := by
  intro a b c tr det disc r₁ r₂
  have hdisc : 0 ≤ disc := by
    rw [show disc = (2 * a * wU - (a + 2 * b) * wV) ^ 2 + 8 * a ^ 2 * wU * wV by
      dsimp [disc, tr, det]; ring]
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) hk.wU_pos.le) hk.wV_pos.le)
  obtain ⟨hr12, hquad⟩ := quadratic_eq_prod_roots hdisc
  refine ⟨hdisc, hr12, ?_⟩
  let M := (chainLaplacianMatrix ellipseRips w 0).submatrix
    ellipseCellZeroEquiv ellipseCellZeroEquiv
  let d0 : Fin 6 → ℝ := ![wU, wV, wV, wU, wV, wV]
  let d1 : Fin 8 → ℝ := ![a, a, a, a, b, b, c, c]
  have hd0 : (fun j ↦ w 0 (ellipseCellZeroEquiv j)) = d0 := by
    ext j; fin_cases j; exacts [hk.w_0_0, hk.w_0_1, hk.w_0_2, hk.w_0_3, hk.w_0_4, hk.w_0_5]
  have hd1 : (fun m ↦ (w 1 (ellipseCellOneEquiv m))⁻¹) = d1 := by
    ext m; fin_cases m
    exacts [congrArg Inv.inv hk.w_1_0, congrArg Inv.inv hk.w_1_1, congrArg Inv.inv hk.w_1_2,
      congrArg Inv.inv hk.w_1_3, congrArg Inv.inv hk.w_1_4, congrArg Inv.inv hk.w_1_5,
      congrArg Inv.inv hk.w_1_6, congrArg Inv.inv hk.w_1_7]
  have hM : M = kleinianB0 * Matrix.diagonal d1 * kleinianB0ᵀ * Matrix.diagonal d0 := by
    dsimp [M]
    rw [chainLaplacianMatrix_zero_submatrix ellipseRips w ellipseCellZeroEquiv ellipseCellOneEquiv,
      ellipse_boundary0_submatrix, hd0, hd1]
  let BDP : Matrix (Fin 8) (Fin 6) ℝ :=
    !![-wU, wV, -wU, wV, wV, wV; -wU, wV, -wU, wV, -wV, -wV;
        wU, -wV, -wU, wV, -wV, wV; -wU, wV, wU, -wV, -wV, wV;
        0, 0, 0, -2 * wV, 0, -2 * wV; 0, 0, 0, 2 * wV, 0, -2 * wV;
        0, 0, 0, 0, -2 * wV, -2 * wV; 0, 0, 0, 0, -2 * wV, 2 * wV]
  have hBDP : kleinianB0ᵀ * (Matrix.diagonal d0 * kleinianP) = BDP := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_six]; simp only [Matrix.transpose_apply,
      Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [kleinianB0, d0, kleinianP, BDP] <;> ring
  let C_mat : Matrix (Fin 6) (Fin 6) ℝ := kleinianQ * M * kleinianP
  have hC : C_mat =
      !![2 * a * wU, -2 * a * wV, 0, 0, 0, 0; -a * wU, a * wV, 0, 0, 0, 0;
         0, 0, 2 * a * wU, -2 * a * wV, 0, 0; 0, 0, -a * wU, (a + 2 * b) * wV, 0, 0;
         0, 0, 0, 0, (a + 2 * c) * wV, 0; 0, 0, 0, 0, 0, (a + 2 * b + 2 * c) * wV] := by
    have hfac : C_mat = kleinianQB * (Matrix.diagonal d1 * BDP) := by
      dsimp [C_mat]
      rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hBDP,
        ← Matrix.mul_assoc, kleinianQ_mul_B0]
    rw [hfac]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_eight]
    simp only [Matrix.diagonal_mul]; fin_cases i <;> fin_cases j <;>
      simp [kleinianQB, d1, BDP] <;> ring
  have hcharC : C_mat.charpoly = M.charpoly := charpoly_conj_eq_of_mul_eq_one kleinianP_mul_Q
  let C5 := C_mat.submatrix (Fin.castAdd 1) (Fin.castAdd 1)
  let C4 := C5.submatrix (Fin.castAdd 1) (Fin.castAdd 1)
  have hsplit5 := charpoly_blockDiag_finAdd (m := 5) (n := 1) C_mat
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [hC])
    (fun i j ↦ by fin_cases i; fin_cases j <;> simp [hC])
  have hsplit4 := charpoly_blockDiag_finAdd (m := 4) (n := 1) C5
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C5, hC])
    (fun i j ↦ by fin_cases i; fin_cases j <;> simp [C5, hC])
  have hsplit22 := charpoly_blockDiag_finAdd (m := 2) (n := 2) C4
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C4, C5, hC])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [C4, C5, hC])
  have hp1 : (C4.submatrix (Fin.castAdd 2) (Fin.castAdd 2)).charpoly =
      (X - C 0) * (X - C (a * (2 * wU + wV))) := by
    rw [charpoly_fin_two]; simp [C4, C5, hC]; ring_nf
  have hp2 : (C4.submatrix (Fin.natAdd 2 : Fin 2 → Fin 4) (Fin.natAdd 2)).charpoly =
      (X - C r₁) * (X - C r₂) := by
    rw [charpoly_fin_two, ← hquad]; dsimp [C4, C5, tr, det]
    simp [hC, show (C (4 : ℝ) : ℝ[X]) = C 2 ^ 2 by rw [← map_pow]; norm_num]; ring
  have hp3 : (C5.submatrix (Fin.natAdd 4 : Fin 1 → Fin 5) (Fin.natAdd 4)).charpoly =
      X - C ((a + 2 * c) * wV) := by rw [charpoly_fin_one]; simp [C5, hC]
  have hp4 : (C_mat.submatrix (Fin.natAdd 5 : Fin 1 → Fin 6) (Fin.natAdd 5)).charpoly =
      X - C ((a + 2 * b + 2 * c) * wV) := by rw [charpoly_fin_one]; simp [hC]
  change C_mat.charpoly = _ at hsplit5
  rw [← hcharC, hsplit5, hsplit4, hsplit22, hp1, hp2, hp3, hp4]; ring

/-! ### 4. Spectral ordering and rational interval certification helpers -/

private lemma kleinian_eigenvalues_of_monotone {w : ∀ m, ellipseRips.RealizationCell m → ℝ}
    (hw : ellipseRips.IsPositiveSimplicialWeight w) {wU wV wA wB wC : ℝ}
    (hk : IsKleinianSymmetricWeight w wU wV wA wB wC) (r : Fin 6 → ℝ) (hmono : Monotone r)
    (hperm :
      let a := wA⁻¹; let b := wB⁻¹; let c := wC⁻¹
      let tr := 2 * a * wU + (a + 2 * b) * wV
      let disc := tr ^ 2 - 4 * (4 * a * b * wU * wV)
      ∏ j : Fin 6, (X - C (r j)) =
        (X - C 0) * (X - C (a * (2 * wU + wV))) *
          (X - C ((tr - Real.sqrt disc) / 2)) * (X - C ((tr + Real.sqrt disc) / 2)) *
          (X - C ((a + 2 * c) * wV)) * (X - C ((a + 2 * b + 2 * c) * wV)))
    (i : Fin (Fintype.card (ellipseRips.RealizationCell 0))) :
    laplacianEigenvalues ellipseRips w 0 i =
      r (i.cast (card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv)) :=
  laplacianEigenvalues_eq_of_chain_charpoly ellipseRips hw 0 6 ellipseCellZeroEquiv r hmono
    ((charpoly_ellipseRips_zero_of_kleinian hk).2.2.trans hperm.symm) i

private lemma quadratic_roots_box (m x₁lo x₁hi x₂lo x₂hi : ℝ) {tr det tr_lo tr_hi det_lo det_hi : ℝ}
    (hdisc : 0 ≤ tr ^ 2 - 4 * det) (htr_lo : tr_lo ≤ tr) (htr_hi : tr ≤ tr_hi)
    (hdet_lo : det_lo ≤ det) (hdet_hi : det ≤ det_hi)
    (hm : m ^ 2 - tr_lo * m + det_hi < 0) (hm0 : 0 ≤ m) (hx₁m : x₁lo ≤ m) (hx₁lo0 : 0 ≤ x₁lo)
    (hx₁lo : 0 < x₁lo ^ 2 - tr_hi * x₁lo + det_lo) (hx₁hi0 : 0 ≤ x₁hi)
    (hx₁hi : x₁hi ^ 2 - tr_lo * x₁hi + det_hi < 0) (hx₂lo0 : 0 ≤ x₂lo)
    (hx₂lo : x₂lo ^ 2 - tr_lo * x₂lo + det_hi < 0) (hmx₂ : m ≤ x₂hi) (hx₂hi0 : 0 ≤ x₂hi)
    (hx₂hi : 0 < x₂hi ^ 2 - tr_hi * x₂hi + det_lo) :
    x₁lo < (tr - Real.sqrt (tr ^ 2 - 4 * det)) / 2 ∧
      (tr - Real.sqrt (tr ^ 2 - 4 * det)) / 2 < x₁hi ∧
      x₂lo < (tr + Real.sqrt (tr ^ 2 - 4 * det)) / 2 ∧
      (tr + Real.sqrt (tr ^ 2 - 4 * det)) / 2 < x₂hi := by
  have hm' : m ^ 2 - tr * m + det < 0 := by nlinarith [mul_le_mul_of_nonneg_right htr_lo hm0]
  have h1lo : 0 < x₁lo ^ 2 - tr * x₁lo + det := by
    nlinarith [mul_le_mul_of_nonneg_right htr_hi hx₁lo0]
  have h1hi : x₁hi ^ 2 - tr * x₁hi + det < 0 := by
    nlinarith [mul_le_mul_of_nonneg_right htr_lo hx₁hi0]
  have h2lo : x₂lo ^ 2 - tr * x₂lo + det < 0 := by
    nlinarith [mul_le_mul_of_nonneg_right htr_lo hx₂lo0]
  have h2hi : 0 < x₂hi ^ 2 - tr * x₂hi + det := by
    nlinarith [mul_le_mul_of_nonneg_right htr_hi hx₂hi0]
  exact ⟨lt_quadratic_root_left hdisc hm' hx₁m h1lo, quadratic_root_left_lt hdisc hm' h1hi,
    lt_quadratic_root_right hdisc hm' h2lo, quadratic_root_right_lt hdisc hm' hmx₂ h2hi⟩

private lemma sqrt93_bounds :
    (964365 / 100000 : ℝ) < Real.sqrt 93 ∧ Real.sqrt 93 < 964366 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt147_bounds :
    (1212435 / 100000 : ℝ) < Real.sqrt 147 ∧ Real.sqrt 147 < 1212436 / 100000 :=
  ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma ellipse_simplexVolume_one (m : Fin 8) :
    simplexVolume ellipseRips ellipsePts (ellipseCellOneEquiv m) =
      if m.1 < 4 then Real.sqrt 93 / 10
      else if m.1 < 6 then 3 / 2
      else Real.sqrt 147 / 10 := by
  rw [simplexVolume_one]
  have hv {a b : Fin 6} (hab : a < b) (h : (ellipseCellOneEquiv m).1.1 = {a, b}) :
      dist (ellipsePts ((ellipseCellOneEquiv m).vertexEmbedding 0))
          (ellipsePts ((ellipseCellOneEquiv m).vertexEmbedding 1)) =
        dist (ellipsePts a) (ellipsePts b) := by
    obtain ⟨h0, h1⟩ := vertexEmbedding_pair hab (ellipseCellOneEquiv m) h; rw [h0, h1]
  have hdiv : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt (x / 100) = Real.sqrt x / 10 := fun {x} hx ↦ by
    rw [show x / 100 = x / 10 ^ 2 by norm_num, Real.sqrt_div hx, Real.sqrt_sq (by norm_num)]
  fin_cases m <;>
    first
    | (rw [hv (by decide) rfl, ← Real.sqrt_sq dist_nonneg, dist_sq_ellipsePts]
       simp only [ellipseDistSqVal, Nat.reduceLT, ↓reduceIte]
       rw [hdiv (by norm_num)])
    | (rw [hv (by decide) rfl, ← Real.sqrt_sq dist_nonneg, dist_sq_ellipsePts]
       simp only [ellipseDistSqVal, Nat.reduceLT, ↓reduceIte]
       rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])

/-! ### 5. Exact spectrum of `L₀` under the identity Hodge star -/

/-- Exact ascending `L₀` spectrum `{0, 1, 3, 3, 4, 5}` of `ellipseRips` with `identityStar`. -/
theorem laplacianEigenvalues_ellipseRips_identity
    (i : Fin (Fintype.card (ellipseRips.RealizationCell 0))) :
    laplacianEigenvalues ellipseRips (identityStar ellipseRips) 0 i =
      ![(0 : ℝ), 1, 3, 3, 4, 5]
        (i.cast (card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv)) := by
  have hk : IsKleinianSymmetricWeight (identityStar ellipseRips) 1 1 1 1 1 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hsqrt : Real.sqrt ((2 * (1 : ℝ)⁻¹ * 1 + ((1 : ℝ)⁻¹ + 2 * (1 : ℝ)⁻¹) * 1) ^ 2 -
      4 * (4 * (1 : ℝ)⁻¹ * (1 : ℝ)⁻¹ * 1 * 1)) = 3 := by
    rw [show (2 * (1 : ℝ)⁻¹ * 1 + ((1 : ℝ)⁻¹ + 2 * (1 : ℝ)⁻¹) * 1) ^ 2 -
        4 * (4 * (1 : ℝ)⁻¹ * (1 : ℝ)⁻¹ * 1 * 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine kleinian_eigenvalues_of_monotone (isPositiveSimplicialWeight_identityStar ellipseRips)
    hk ![(0 : ℝ), 1, 3, 3, 4, 5] ?_ ?_ i
  · rw [Fin.monotone_iff_le_succ]; intro j; fin_cases j <;> norm_num
  · dsimp only; rw [Fin.prod_univ_six, hsqrt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inv_one]; ring_nf

/-- Under the identity Hodge star, `firstNonzeroEigenvalue` on `ellipseRips` in degree `0`
equals `1`. -/
theorem firstNonzeroEigenvalue_ellipseRips_identity :
    firstNonzeroEigenvalue ellipseRips (identityStar ellipseRips) 0 = 1 := by
  have hlt : ellipseRips.bettiNumber ℝ 0 < Fintype.card (ellipseRips.RealizationCell 0) := by
    rw [bettiNumber_ellipseRips_zero,
      card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv]; decide
  rw [firstNonzeroEigenvalue_eq ellipseRips (identityStar ellipseRips) 0 hlt,
    laplacianEigenvalues_ellipseRips_identity]
  simp only [bettiNumber_ellipseRips_zero, Fin.cast_mk]; rfl

/-! ### 6. Certified spectrum of `L₀` under the simplex-volume Hodge star -/

/-- Simplex-volume Hodge star `w_k(σ) = |σ|_k + 10⁻⁸` on `ellipseRips`. -/
def ellipseVolumeStar : ∀ m, ellipseRips.RealizationCell m → ℝ :=
  volumeStar ellipseRips ellipsePts (10 ^ (-8 : ℤ))

theorem ellipseVolumeStar_def :
    ellipseVolumeStar = volumeStar ellipseRips ellipsePts (10 ^ (-8 : ℤ)) := by rfl

private lemma isPositiveSimplicialWeight_ellipseVolumeStar :
    ellipseRips.IsPositiveSimplicialWeight ellipseVolumeStar :=
  isPositiveSimplicialWeight_volumeStar ellipseRips ellipsePts (by norm_num)

private lemma ellipseVolumeStar_kleinian :
    IsKleinianSymmetricWeight ellipseVolumeStar (1 + (10 : ℝ) ^ (-8 : ℤ))
      (1 + (10 : ℝ) ^ (-8 : ℤ)) (Real.sqrt 93 / 10 + (10 : ℝ) ^ (-8 : ℤ))
      (3 / 2 + (10 : ℝ) ^ (-8 : ℤ)) (Real.sqrt 147 / 10 + (10 : ℝ) ^ (-8 : ℤ)) := by
  have h0 (j : Fin 6) : ellipseVolumeStar 0 (ellipseCellZeroEquiv j) =
      1 + (10 : ℝ) ^ (-8 : ℤ) := by
    rw [ellipseVolumeStar_def, volumeStar_apply, simplexVolume_zero]
  have h1 (m : Fin 8) : ellipseVolumeStar 1 (ellipseCellOneEquiv m) =
      (if m.1 < 4 then Real.sqrt 93 / 10
       else if m.1 < 6 then 3 / 2 else Real.sqrt 147 / 10) + (10 : ℝ) ^ (-8 : ℤ) := by
    rw [ellipseVolumeStar_def, volumeStar_apply, ellipse_simplexVolume_one]
  refine ⟨by norm_num, by norm_num, by positivity, by norm_num, by positivity,
    h0 0, h0 1, h0 2, h0 3, h0 4, h0 5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [simpa using h1 0; simpa using h1 1; simpa using h1 2; simpa using h1 3;
     simpa using h1 4; simpa using h1 5; simpa using h1 6; simpa using h1 7]

private lemma inv_lt_of_pos_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 1 < y * x) :
    y⁻¹ < x := by
  rw [inv_lt_comm₀ hy hx, inv_eq_one_div]; exact (div_lt_iff₀ hx).mpr (by linarith)

private lemma lt_inv_of_mul_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x * y < 1) :
    x < y⁻¹ := by
  rw [lt_inv_comm₀ hx hy, inv_eq_one_div]; exact (lt_div_iff₀ hx).mpr (by linarith)

private lemma kleinian_bounds_eval {w : ∀ m, ellipseRips.RealizationCell m → ℝ}
    (hw : ellipseRips.IsPositiveSimplicialWeight w) {wU wV wA wB wC : ℝ}
    (hk : IsKleinianSymmetricWeight w wU wV wA wB wC) {r0 r1 r2 r3 r4 r5 : ℝ}
    (h01 : r0 ≤ r1) (h12 : r1 ≤ r2) (h23 : r2 ≤ r3) (h34 : r3 ≤ r4) (h45 : r4 ≤ r5)
    (hperm :
      let a := wA⁻¹; let b := wB⁻¹; let c := wC⁻¹
      let tr := 2 * a * wU + (a + 2 * b) * wV; let disc := tr ^ 2 - 4 * (4 * a * b * wU * wV)
      ∏ j : Fin 6, (X - C (![r0, r1, r2, r3, r4, r5] j)) =
        (X - C 0) * (X - C (a * (2 * wU + wV))) * (X - C ((tr - Real.sqrt disc) / 2)) *
          (X - C ((tr + Real.sqrt disc) / 2)) * (X - C ((a + 2 * c) * wV)) *
          (X - C ((a + 2 * b + 2 * c) * wV))) :
    let h6 : Fintype.card (ellipseRips.RealizationCell 0) = 6 :=
      card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv
    laplacianEigenvalues ellipseRips w 0 ⟨0, by omega⟩ = r0 ∧
      laplacianEigenvalues ellipseRips w 0 ⟨1, by omega⟩ = r1 ∧
      laplacianEigenvalues ellipseRips w 0 ⟨2, by omega⟩ = r2 ∧
      laplacianEigenvalues ellipseRips w 0 ⟨3, by omega⟩ = r3 ∧
      laplacianEigenvalues ellipseRips w 0 ⟨4, by omega⟩ = r4 ∧
      laplacianEigenvalues ellipseRips w 0 ⟨5, by omega⟩ = r5 := by
  intro h6
  have hmono : Monotone ![r0, r1, r2, r3, r4, r5] := by
    rw [Fin.monotone_iff_le_succ]; intro j; fin_cases j <;> assumption
  have he (j : Fin 6) :
      laplacianEigenvalues ellipseRips w 0 ⟨j.1, by omega⟩ = ![r0, r1, r2, r3, r4, r5] j :=
    kleinian_eigenvalues_of_monotone hw hk ![r0, r1, r2, r3, r4, r5] hmono hperm ⟨j.1, by omega⟩
  exact ⟨he 0, he 1, he 2, he 3, he 4, he 5⟩

private lemma kleinian_perm_pm_pp {a b c wU wV tr disc r0 r1 r2 r3 r4 r5 : ℝ}
    (h0 : r0 = 0) (h1 : r1 = (tr - Real.sqrt disc) / 2) (h2 : r2 = (a + 2 * c) * wV)
    (h3 : r3 = a * (2 * wU + wV)) (h4 : r4 = (tr + Real.sqrt disc) / 2)
    (h5 : r5 = (a + 2 * b + 2 * c) * wV) :
    ∏ j : Fin 6, (X - C (![r0, r1, r2, r3, r4, r5] j)) =
      (X - C 0) * (X - C (a * (2 * wU + wV))) * (X - C ((tr - Real.sqrt disc) / 2)) *
        (X - C ((tr + Real.sqrt disc) / 2)) * (X - C ((a + 2 * c) * wV)) *
        (X - C ((a + 2 * b + 2 * c) * wV)) := by
  rw [Fin.prod_univ_six]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h0, h1, h2, h3, h4, h5]; ring

private lemma kleinian_perm_pp_pm {a b c wU wV tr disc r0 r1 r2 r3 r4 r5 : ℝ}
    (h0 : r0 = 0) (h1 : r1 = (tr - Real.sqrt disc) / 2) (h2 : r2 = a * (2 * wU + wV))
    (h3 : r3 = (a + 2 * c) * wV) (h4 : r4 = (tr + Real.sqrt disc) / 2)
    (h5 : r5 = (a + 2 * b + 2 * c) * wV) :
    ∏ j : Fin 6, (X - C (![r0, r1, r2, r3, r4, r5] j)) =
      (X - C 0) * (X - C (a * (2 * wU + wV))) * (X - C ((tr - Real.sqrt disc) / 2)) *
        (X - C ((tr + Real.sqrt disc) / 2)) * (X - C ((a + 2 * c) * wV)) *
        (X - C ((a + 2 * b + 2 * c) * wV)) := by
  rw [Fin.prod_univ_six]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h0, h1, h2, h3, h4, h5]; ring

private lemma ellipseVolumeStar_bounds_aux :
    let η : ℝ := (10 : ℝ) ^ (-8 : ℤ); let wU : ℝ := 1 + η; let wV : ℝ := 1 + η
    let wA : ℝ := Real.sqrt 93 / 10 + η; let wB : ℝ := 3 / 2 + η
    let wC : ℝ := Real.sqrt 147 / 10 + η; let a := wA⁻¹; let b := wB⁻¹; let c := wC⁻¹
    let tr := 2 * a * wU + (a + 2 * b) * wV; let det := 4 * a * b * wU * wV
    let disc := tr ^ 2 - 4 * det
    let r₁ := (tr - Real.sqrt disc) / 2; let r₂ := (tr + Real.sqrt disc) / 2
    (7475 / 10000 < r₁ ∧ r₁ < 7485 / 10000) ∧
      (2686 / 1000 < (a + 2 * c) * wV ∧ (a + 2 * c) * wV < 2687 / 1000) ∧
      (3110 / 1000 < a * (2 * wU + wV) ∧ a * (2 * wU + wV) < 3112 / 1000) ∧
      (3695 / 1000 < r₂ ∧ r₂ < 3697 / 1000) ∧
      (4019 / 1000 < (a + 2 * b + 2 * c) * wV ∧ (a + 2 * b + 2 * c) * wV < 4021 / 1000) := by
  intro η wU wV wA wB wC a b c tr det disc r₁ r₂
  obtain ⟨h93lo, h93hi⟩ := sqrt93_bounds
  obtain ⟨h147lo, h147hi⟩ := sqrt147_bounds
  have hk := ellipseVolumeStar_kleinian
  have hη : η = 1 / 100000000 := by dsimp [η]; norm_num
  have hwU : wU = 1 + 1 / 100000000 := by dsimp [wU]; rw [hη]
  have hwV : wV = 1 + 1 / 100000000 := by dsimp [wV]; rw [hη]
  have hb_eq : b = 100000000 / 150000001 := by dsimp [b, wB]; rw [hη]; norm_num
  have ha_lo : (1036950 / 1000000 : ℝ) < a :=
    lt_inv_of_mul_lt (by norm_num) hk.wA_pos (by dsimp [wA]; rw [hη]; linarith)
  have ha_hi : a < 1036952 / 1000000 :=
    inv_lt_of_pos_mul (by norm_num) hk.wA_pos (by dsimp [wA]; rw [hη]; linarith)
  have hc_lo : (824785 / 1000000 : ℝ) < c :=
    lt_inv_of_mul_lt (by norm_num) hk.wC_pos (by dsimp [wC]; rw [hη]; linarith)
  have hc_hi : c < 824787 / 1000000 :=
    inv_lt_of_pos_mul (by norm_num) hk.wC_pos (by dsimp [wC]; rw [hη]; linarith)
  have htr_lo : (444418 / 100000 : ℝ) ≤ tr := by dsimp [tr]; rw [hwU, hwV, hb_eq]; linarith
  have htr_hi : tr ≤ 444420 / 100000 := by dsimp [tr]; rw [hwU, hwV, hb_eq]; linarith
  have hdet_lo : (276520 / 100000 : ℝ) ≤ det := by
    dsimp [det]; rw [hwU, hwV, hb_eq]; nlinarith [ha_lo]
  have hdet_hi : det ≤ 276522 / 100000 := by
    dsimp [det]; rw [hwU, hwV, hb_eq]; nlinarith [ha_hi]
  have hq := quadratic_roots_box 2 (7475 / 10000) (7485 / 10000) (3695 / 1000) (3697 / 1000)
    (charpoly_ellipseRips_zero_of_kleinian hk).1 htr_lo htr_hi hdet_lo hdet_hi (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨hq.1, hq.2.1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hq.2.2.1, hq.2.2.2⟩, ⟨?_, ?_⟩⟩ <;>
    [rw [hwV]; rw [hwV]; rw [hwU, hwV]; rw [hwU, hwV]; rw [hwV, hb_eq]; rw [hwV, hb_eq]] <;>
    linarith [ha_lo, ha_hi, hc_lo, hc_hi]

/-- Certified ascending `L₀` eigenvalue bounds on `ellipseRips` under the simplex-volume Hodge
star, matching the paper's values `{0, 0.748, 2.687, 3.111, 3.696, 4.020}`. -/
theorem laplacianEigenvalues_ellipseRips_volume_bounds :
    let h6 : Fintype.card (ellipseRips.RealizationCell 0) = 6 :=
      card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv
    let lam := laplacianEigenvalues ellipseRips ellipseVolumeStar 0
    lam ⟨0, by omega⟩ = 0 ∧
      (7475 / 10000 < lam ⟨1, by omega⟩ ∧ lam ⟨1, by omega⟩ < 7485 / 10000) ∧
      (2686 / 1000 < lam ⟨2, by omega⟩ ∧ lam ⟨2, by omega⟩ < 2687 / 1000) ∧
      (3110 / 1000 < lam ⟨3, by omega⟩ ∧ lam ⟨3, by omega⟩ < 3112 / 1000) ∧
      (3695 / 1000 < lam ⟨4, by omega⟩ ∧ lam ⟨4, by omega⟩ < 3697 / 1000) ∧
      (4019 / 1000 < lam ⟨5, by omega⟩ ∧ lam ⟨5, by omega⟩ < 4021 / 1000) := by
  intro h6 lam
  obtain ⟨hr1, hpm, hpp, hr2, hmm⟩ := ellipseVolumeStar_bounds_aux
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := kleinian_bounds_eval
    isPositiveSimplicialWeight_ellipseVolumeStar ellipseVolumeStar_kleinian
    (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 7475 / 10000) hr1.1))
    (le_of_lt (lt_trans hr1.2 (lt_trans (by norm_num) hpm.1)))
    (le_of_lt (lt_trans hpm.2 (lt_trans (by norm_num) hpp.1)))
    (le_of_lt (lt_trans hpp.2 (lt_trans (by norm_num) hr2.1)))
    (le_of_lt (lt_trans hr2.2 (lt_trans (by norm_num) hmm.1)))
    (kleinian_perm_pm_pp rfl rfl rfl rfl rfl rfl)
  rw [show lam = laplacianEigenvalues ellipseRips ellipseVolumeStar 0 from rfl,
    h0, h1, h2, h3, h4, h5]
  exact ⟨rfl, hr1, hpm, hpp, hr2, hmm⟩

/-! ### 7. Certified spectrum of `L₀` under the self-witness soft star & comparison -/

/-- Self-witness soft Hodge star `w_k^{soft}(σ) = (s₁(σ; X) + 10⁻⁸) / (|σ|_k + 10⁻⁶)` on
`ellipseRips`. -/
def ellipseSoftWitnessStar : ∀ m, ellipseRips.RealizationCell m → ℝ :=
  selfSoftWitnessStar ellipseRips ellipsePts 1 (10 ^ (-8 : ℤ)) (10 ^ (-6 : ℤ))

theorem ellipseSoftWitnessStar_def : ellipseSoftWitnessStar =
    selfSoftWitnessStar ellipseRips ellipsePts 1 (10 ^ (-8 : ℤ)) (10 ^ (-6 : ℤ)) := by rfl

private lemma isPositiveSimplicialWeight_ellipseSoftWitnessStar :
    ellipseRips.IsPositiveSimplicialWeight ellipseSoftWitnessStar :=
  isPositiveSimplicialWeight_selfSoftWitnessStar ellipseRips ellipsePts 1 (by norm_num)
    (by norm_num)

private def ellipseSoftVertex0 : ℝ :=
  1 + 2 * Real.exp (-(93 / 100)) + 2 * Real.exp (-(543 / 100)) + Real.exp (-9)

private def ellipseSoftVertex1 : ℝ :=
  1 + Real.exp (-(93 / 100)) + Real.exp (-(147 / 100)) + Real.exp (-(9 / 4)) +
    Real.exp (-(93 / 25)) + Real.exp (-(543 / 100))

private def ellipseSoftEdgeA : ℝ :=
  2 * Real.exp (-(93 / 100)) + Real.exp (-(12 / 5)) + Real.exp (-(192 / 25)) +
    Real.exp (-(183 / 20)) + Real.exp (-(1443 / 100))

private def ellipseSoftEdgeB : ℝ :=
  2 * Real.exp (-(9 / 4)) + 2 * Real.exp (-(519 / 100)) + 2 * Real.exp (-(159 / 25))

private def ellipseSoftEdgeC : ℝ :=
  2 * Real.exp (-(147 / 100)) + Real.exp (-(93 / 50)) + 2 * Real.exp (-(597 / 100)) +
    Real.exp (-(543 / 50))

private lemma softWitnessSupport_ellipse_vertex (j : Fin 6) :
    softWitnessSupport ellipsePts ellipsePts 1 {j} =
      if j = 0 ∨ j = 3 then ellipseSoftVertex0 else ellipseSoftVertex1 := by
  simp only [softWitnessSupport_apply, witnessSqDistSum_apply, Finset.sum_singleton, div_one,
    dist_sq_ellipsePts, Fin.sum_univ_six]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ellipseDistSqVal,
      ellipseSoftVertex0, ellipseSoftVertex1, ↓reduceIte, or_self, or_true, true_or,
      Fin.reduceEq, neg_zero, Real.exp_zero] <;> norm_num <;> ring

private lemma softWitnessSupport_ellipse_edge (m : Fin 8) :
    softWitnessSupport ellipsePts ellipsePts 1 (ellipseCellOneEquiv m).1.1 =
      if m.1 < 4 then ellipseSoftEdgeA
      else if m.1 < 6 then ellipseSoftEdgeB else ellipseSoftEdgeC := by
  have heq {a b : Fin 6} (hab : a ≠ b) (h : (ellipseCellOneEquiv m).1.1 = {a, b}) :
      softWitnessSupport ellipsePts ellipsePts 1 (ellipseCellOneEquiv m).1.1 =
        ∑ k : Fin 6, Real.exp (-(ellipseDistSqVal a k + ellipseDistSqVal b k)) := by
    rw [h, softWitnessSupport_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [witnessSqDistSum_apply, Finset.sum_pair hab, div_one, dist_sq_ellipsePts,
      dist_sq_ellipsePts]
  fin_cases m <;> rw [heq (by decide) rfl, Fin.sum_univ_six] <;> simp [ellipseDistSqVal] <;>
    dsimp [ellipseSoftEdgeA, ellipseSoftEdgeB, ellipseSoftEdgeC] <;> norm_num <;> ring

private lemma ellipseSoftWitnessStar_kleinian :
    let η : ℝ := (10 : ℝ) ^ (-8 : ℤ); let δ : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let wU := (ellipseSoftVertex0 + η) / (1 + δ); let wV := (ellipseSoftVertex1 + η) / (1 + δ)
    let wA := (ellipseSoftEdgeA + η) / (Real.sqrt 93 / 10 + δ)
    let wB := (ellipseSoftEdgeB + η) / (3 / 2 + δ)
    let wC := (ellipseSoftEdgeC + η) / (Real.sqrt 147 / 10 + δ)
    IsKleinianSymmetricWeight ellipseSoftWitnessStar wU wV wA wB wC := by
  intro η δ wU wV wA wB wC
  have hs0 : 0 < ellipseSoftVertex0 := by dsimp [ellipseSoftVertex0]; positivity
  have hs1 : 0 < ellipseSoftVertex1 := by dsimp [ellipseSoftVertex1]; positivity
  have hsA : 0 < ellipseSoftEdgeA := by dsimp [ellipseSoftEdgeA]; positivity
  have hsB : 0 < ellipseSoftEdgeB := by dsimp [ellipseSoftEdgeB]; positivity
  have hsC : 0 < ellipseSoftEdgeC := by dsimp [ellipseSoftEdgeC]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have h0 (j : Fin 6) : ellipseSoftWitnessStar 0 (ellipseCellZeroEquiv j) =
      if j = 0 ∨ j = 3 then wU else wV := by
    rw [ellipseSoftWitnessStar_def, selfSoftWitnessStar_apply, simplexVolume_zero,
      ellipseCellZeroEquiv_apply, AbstractSimplicialComplex.RealizationCell.vertex_val,
      softWitnessSupport_ellipse_vertex]; split_ifs <;> rfl
  have h1 (m : Fin 8) : ellipseSoftWitnessStar 1 (ellipseCellOneEquiv m) =
      if m.1 < 4 then wA else if m.1 < 6 then wB else wC := by
    rw [ellipseSoftWitnessStar_def, selfSoftWitnessStar_apply, ellipse_simplexVolume_one,
      softWitnessSupport_ellipse_edge]; split_ifs <;> rfl
  refine ⟨div_pos (add_pos hs0 hη) (by linarith), div_pos (add_pos hs1 hη) (by linarith),
    div_pos (add_pos hsA hη) (by positivity), div_pos (add_pos hsB hη) (by linarith),
    div_pos (add_pos hsC hη) (by positivity),
    (h0 0).trans (by simp), (h0 1).trans (by simp), (h0 2).trans (by simp),
    (h0 3).trans (by simp), (h0 4).trans (by simp), (h0 5).trans (by simp),
    (h1 0).trans (by simp), (h1 1).trans (by simp), (h1 2).trans (by simp),
    (h1 3).trans (by simp), (h1 4).trans (by simp), (h1 5).trans (by simp),
    (h1 6).trans (by simp), (h1 7).trans (by simp)⟩

private lemma exp7 (r lo hi : ℝ) (k : ℕ) (hr0 : 0 ≤ r := by norm_num) (hk : 1 ≤ k := by omega)
    (hrk : r ≤ k := by norm_num)
    (hlo : lo ≤ (max 0 (∑ m ∈ Finset.range 7, (-(r / k)) ^ m / m.factorial -
      (r / k) ^ 7 * (7 + 1 : ℝ) / ((7 : ℕ).factorial * 7))) ^ k := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num)
    (hhi : (∑ m ∈ Finset.range 7, (-(r / k)) ^ m / m.factorial +
      (r / k) ^ 7 * (7 + 1 : ℝ) / ((7 : ℕ).factorial * 7)) ^ k ≤ hi := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num) :
    lo ≤ Real.exp (-r) ∧ Real.exp (-r) ≤ hi := by
  obtain ⟨hb1, hb2⟩ := exp_neg_div_pow_bounds hr0 k hk hrk 7 (by omega)
  exact ⟨hlo.trans (by simpa using hb1), le_trans (by simpa using hb2) hhi⟩

private lemma bp {x lo hi : ℝ} (lo' hi' : ℝ) (h : lo ≤ x ∧ x ≤ hi) (p : ℕ)
    (h0 : 0 ≤ lo := by norm_num) (hlo : lo' ≤ lo ^ p := by norm_num)
    (hhi : hi ^ p ≤ hi' := by norm_num) : lo' ≤ x ^ p ∧ x ^ p ≤ hi' :=
  ⟨hlo.trans (pow_le_pow_left₀ h0 h.1 p),
    (pow_le_pow_left₀ (h0.trans h.1) h.2 p).trans hhi⟩

private lemma bm {x y xlo xhi ylo yhi : ℝ} (lo' hi' : ℝ) (hx : xlo ≤ x ∧ x ≤ xhi)
    (hy : ylo ≤ y ∧ y ≤ yhi) (hx0 : 0 ≤ xlo := by norm_num) (hy0 : 0 ≤ ylo := by norm_num)
    (hlo : lo' ≤ xlo * ylo := by norm_num) (hhi : xhi * yhi ≤ hi' := by norm_num) :
    lo' ≤ x * y ∧ x * y ≤ hi' :=
  ⟨hlo.trans (mul_le_mul hx.1 hy.1 hy0 (hx0.trans hx.1)),
    (mul_le_mul hx.2 hy.2 (hy0.trans hy.1) (hx0.trans (hx.1.trans hx.2))).trans hhi⟩

private lemma ellipseSoft_support_bounds :
    ((1797993 / 1000000 : ℝ) ≤ ellipseSoftVertex0 ∧ ellipseSoftVertex0 ≤ 1798000 / 1000000) ∧
      ((1758492 / 1000000 : ℝ) ≤ ellipseSoftVertex1 ∧ ellipseSoftVertex1 ≤ 1758500 / 1000000) ∧
      ((880390 / 1000000 : ℝ) ≤ ellipseSoftEdgeA ∧ ellipseSoftEdgeA ≤ 880398 / 1000000) ∧
      ((225398 / 1000000 : ℝ) ≤ ellipseSoftEdgeB ∧ ellipseSoftEdgeB ≤ 225406 / 1000000) ∧
      ((620649 / 1000000 : ℝ) ≤ ellipseSoftEdgeC ∧ ellipseSoftEdgeC ≤ 620657 / 1000000) := by
  have hA := exp7 (93 / 100) (394553 / 1000000) (394554 / 1000000) 4
  have hB := exp7 (9 / 4) (105399 / 1000000) (105400 / 1000000) 6
  have hC := exp7 (147 / 100) (229925 / 1000000) (229926 / 1000000) 4
  set eA := Real.exp (-(93 / 100)); set eB := Real.exp (-(9 / 4)); set eC := Real.exp (-(147 / 100))
  have hm : ∀ (p q : ℕ) (r : ℝ), r = (p : ℝ) * (93 / 100) + (q : ℝ) * (9 / 4) →
      Real.exp (-r) = eA ^ p * eB ^ q := fun p q r hr ↦ by
    dsimp [eA, eB]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_exp]
    linarith
  have hc : ∀ (p : ℕ) (r : ℝ), r = (p : ℝ) * (93 / 100) + (147 / 100) →
      Real.exp (-r) = eA ^ p * eC := fun p r hr ↦ by
    dsimp [eA, eC]; rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_eq_exp]; linarith
  have bA2 := bp (155672 / 1000000) (155673 / 1000000) hA 2
  have bA4 := bp (24233 / 1000000) (24235 / 1000000) hA 4
  have bA5 := bp (9561 / 1000000) (9562 / 1000000) hA 5
  have bB2 := bp (11108 / 1000000) (11110 / 1000000) hB 2
  have bB3 := bp (1170 / 1000000) (1171 / 1000000) hB 3
  have bB4 := bp (123 / 1000000) (124 / 1000000) hB 4
  have bB6 := bp (1 / 1000000) (2 / 1000000) hB 6
  have b543 := (by simpa using hm 1 2 (543 / 100) (by norm_num) :
    Real.exp (-(543 / 100)) = eA * eB ^ 2) ▸ bm (4382 / 1000000) (4384 / 1000000) hA bB2
  have b125 := (by simpa using hc 1 (12 / 5) (by norm_num) :
    Real.exp (-(12 / 5)) = eA * eC) ▸ bm (90717 / 1000000) (90719 / 1000000) hA hC
  have b192 := (by simpa using hm 1 3 (192 / 25) (by norm_num) :
    Real.exp (-(192 / 25)) = eA * eB ^ 3) ▸ bm (461 / 1000000) (463 / 1000000) hA bB3
  have b183 := hm 5 2 (183 / 20) (by norm_num) ▸ bm (106 / 1000000) (107 / 1000000) bA5 bB2
  have b1443 := (by simpa using hm 1 6 (1443 / 100) (by norm_num) :
    Real.exp (-(1443 / 100)) = eA * eB ^ 6) ▸ bm 0 (1 / 1000000) hA bB6
  have b519 := hc 4 (519 / 100) (by norm_num) ▸ bm (5571 / 1000000) (5573 / 1000000) bA4 hC
  have b159 := hm 2 2 (159 / 25) (by norm_num) ▸ bm (1729 / 1000000) (1730 / 1000000) bA2 bB2
  have b597 := (by simpa using hm 4 1 (597 / 100) (by norm_num) :
    Real.exp (-(597 / 100)) = eA ^ 4 * eB) ▸ bm (2554 / 1000000) (2556 / 1000000) bA4 hB
  have b54350 := hm 2 4 (543 / 50) (by norm_num) ▸ bm (19 / 1000000) (20 / 1000000) bA2 bB4
  have h9 : Real.exp (-9) = eB ^ 4 := by simpa using hm 0 4 9 (by norm_num)
  have h9325 : Real.exp (-(93 / 25)) = eA ^ 4 := by simpa using hm 4 0 (93 / 25) (by norm_num)
  have h9350 : Real.exp (-(93 / 50)) = eA ^ 2 := by simpa using hm 2 0 (93 / 50) (by norm_num)
  dsimp only [ellipseSoftVertex0, ellipseSoftVertex1, ellipseSoftEdgeA, ellipseSoftEdgeB,
    ellipseSoftEdgeC]
  refine ⟨⟨by linarith [hA.1, b543.1, bB4.1, h9], by linarith [hA.2, b543.2, bB4.2, h9]⟩,
    ⟨by linarith [hA.1, hC.1, hB.1, bA4.1, h9325, b543.1],
      by linarith [hA.2, hC.2, hB.2, bA4.2, h9325, b543.2]⟩,
    ⟨by linarith [hA.1, b125.1, b192.1, b183.1, b1443.1],
      by linarith [hA.2, b125.2, b192.2, b183.2, b1443.2]⟩,
    ⟨by linarith [hB.1, b519.1, b159.1], by linarith [hB.2, b519.2, b159.2]⟩,
    ⟨by linarith [hC.1, bA2.1, h9350, b597.1, b54350.1],
      by linarith [hC.2, bA2.2, h9350, b597.2, b54350.2]⟩⟩

private lemma inv_div_box {num den lo hi : ℝ} (hpos : 0 < num / den) (hlo0 : 0 < lo)
    (hhi0 : 0 < hi) (hden : 0 < den) (h1 : lo * num < den) (h2 : den < hi * num) :
    lo ≤ (num / den)⁻¹ ∧ (num / den)⁻¹ ≤ hi :=
  ⟨(lt_inv_of_mul_lt hlo0 hpos (by rw [mul_div_assoc', div_lt_iff₀ hden]; linarith)).le,
   (inv_lt_of_pos_mul hhi0 hpos (by rw [div_mul_eq_mul_div, lt_div_iff₀ hden]; linarith)).le⟩

private lemma ellipseSoftStar_bounds_aux :
    let η : ℝ := (10 : ℝ) ^ (-8 : ℤ); let δ : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let wU := (ellipseSoftVertex0 + η) / (1 + δ); let wV := (ellipseSoftVertex1 + η) / (1 + δ)
    let wA := (ellipseSoftEdgeA + η) / (Real.sqrt 93 / 10 + δ)
    let wB := (ellipseSoftEdgeB + η) / (3 / 2 + δ)
    let wC := (ellipseSoftEdgeC + η) / (Real.sqrt 147 / 10 + δ)
    let a := wA⁻¹; let b := wB⁻¹; let c := wC⁻¹
    let tr := 2 * a * wU + (a + 2 * b) * wV; let det := 4 * a * b * wU * wV
    let disc := tr ^ 2 - 4 * det
    let r₁ := (tr - Real.sqrt disc) / 2; let r₂ := (tr + Real.sqrt disc) / 2
    (3589 / 1000 < r₁ ∧ r₁ < 3591 / 1000) ∧
      (5864 / 1000 < a * (2 * wU + wV) ∧ a * (2 * wU + wV) < 5866 / 1000) ∧
      (8796 / 1000 < (a + 2 * c) * wV ∧ (a + 2 * c) * wV < 8798 / 1000) ∧
      (25679 / 1000 < r₂ ∧ r₂ < 25681 / 1000) ∧
      (32200 / 1000 < (a + 2 * b + 2 * c) * wV ∧ (a + 2 * b + 2 * c) * wV < 32203 / 1000) := by
  intro η δ wU wV wA wB wC a b c tr det disc r₁ r₂
  obtain ⟨hs0, hs1, hsA, hsB, hsC⟩ := ellipseSoft_support_bounds
  obtain ⟨h93lo, h93hi⟩ := sqrt93_bounds
  obtain ⟨h147lo, h147hi⟩ := sqrt147_bounds
  have hk := ellipseSoftWitnessStar_kleinian
  have hη : η = 1 / 100000000 := by dsimp [η]; norm_num
  have hδ : δ = 1 / 1000000 := by dsimp [δ]; norm_num
  have hwU : (1797991 / 1000000 : ℝ) ≤ wU ∧ wU ≤ 1797999 / 1000000 := by
    dsimp [wU]; rw [hη, hδ]
    exact ⟨(le_div_iff₀ (by norm_num)).mpr (by linarith [hs0.1]),
      (div_le_iff₀ (by norm_num)).mpr (by linarith [hs0.2])⟩
  have hwV : (1758490 / 1000000 : ℝ) ≤ wV ∧ wV ≤ 1758499 / 1000000 := by
    dsimp [wV]; rw [hη, hδ]
    exact ⟨(le_div_iff₀ (by norm_num)).mpr (by linarith [hs1.1]),
      (div_le_iff₀ (by norm_num)).mpr (by linarith [hs1.2])⟩
  have ha : (1095375 / 1000000 : ℝ) ≤ a ∧ a ≤ 1095387 / 1000000 := by
    have hpos : 0 < wA := hk.wA_pos
    dsimp [a, wA] at hpos ⊢; rw [hη, hδ] at hpos ⊢
    exact inv_div_box hpos (by norm_num) (by norm_num) (by linarith [h93lo])
      (by linarith [hsA.2, h93lo]) (by linarith [hsA.1, h93hi])
  have hb : (665466 / 100000 : ℝ) ≤ b ∧ b ≤ 665490 / 100000 := by
    have hpos : 0 < wB := hk.wB_pos
    dsimp [b, wB] at hpos ⊢; rw [hη, hδ] at hpos ⊢
    exact inv_div_box hpos (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hsB.2]) (by linarith [hsB.1])
  have hc : (195346 / 100000 : ℝ) ≤ c ∧ c ≤ 195351 / 100000 := by
    have hpos : 0 < wC := hk.wC_pos
    dsimp [c, wC] at hpos ⊢; rw [hη, hδ] at hpos ⊢
    exact inv_div_box hpos (by norm_num) (by norm_num) (by linarith [h147lo])
      (by linarith [hsC.2, h147lo]) (by linarith [hsC.1, h147hi])
  have hawU := bm (196947 / 100000) (196951 / 100000) ha hwU
  have hawV := bm (9631 / 5000) (12039 / 6250) ha hwV
  have hbwV := bm (234043 / 20000) (146283 / 12500) hb hwV
  have hcwV := bm (343513 / 100000) (13741 / 4000) hc hwV
  have hab := bm (72893 / 10000) (72897 / 10000) ha hb
  have huv := bm (31617 / 10000) (15809 / 5000) hwU hwV
  have hdet_b := bm (92186 / 1000 / 4) (92195 / 1000 / 4) hab huv
  have htr_eq : tr = 2 * (a * wU) + a * wV + 2 * (b * wV) := by dsimp [tr]; ring
  have hdet_eq : det = 4 * (a * b * (wU * wV)) := by dsimp [det]; ring
  have hq := quadratic_roots_box 10 (3589 / 1000) (3591 / 1000) (25679 / 1000) (25681 / 1000)
    (charpoly_ellipseRips_zero_of_kleinian hk).1
    (show (2926944 / 100000 : ℝ) ≤ tr by rw [htr_eq]; linarith [hawU.1, hawV.1, hbwV.1])
    (show tr ≤ 2927054 / 100000 by rw [htr_eq]; linarith [hawU.2, hawV.2, hbwV.2])
    (show (92186 / 1000 : ℝ) ≤ det by rw [hdet_eq]; linarith [hdet_b.1])
    (show det ≤ 92195 / 1000 by rw [hdet_eq]; linarith [hdet_b.2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨hq.1, hq.2.1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨hq.2.2.1, hq.2.2.2⟩, ⟨?_, ?_⟩⟩
  · rw [show a * (2 * wU + wV) = 2 * (a * wU) + a * wV by ring]; linarith [hawU.1, hawV.1]
  · rw [show a * (2 * wU + wV) = 2 * (a * wU) + a * wV by ring]; linarith [hawU.2, hawV.2]
  · rw [show (a + 2 * c) * wV = a * wV + 2 * (c * wV) by ring]; linarith [hawV.1, hcwV.1]
  · rw [show (a + 2 * c) * wV = a * wV + 2 * (c * wV) by ring]; linarith [hawV.2, hcwV.2]
  · rw [show (a + 2 * b + 2 * c) * wV = a * wV + 2 * (b * wV) + 2 * (c * wV) by ring]
    linarith [hawV.1, hbwV.1, hcwV.1]
  · rw [show (a + 2 * b + 2 * c) * wV = a * wV + 2 * (b * wV) + 2 * (c * wV) by ring]
    linarith [hawV.2, hbwV.2, hcwV.2]

/-- Certified ascending `L₀` eigenvalue bounds on `ellipseRips` under the self-witness soft Hodge
star (`t = 1, η = 10⁻⁸, δ = 10⁻⁶`), matching `{0, 3.590, 5.865, 8.797, 25.680, 32.201}`. -/
theorem laplacianEigenvalues_ellipseRips_softWitness_bounds :
    let h6 : Fintype.card (ellipseRips.RealizationCell 0) = 6 :=
      card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv
    let lam := laplacianEigenvalues ellipseRips ellipseSoftWitnessStar 0
    lam ⟨0, by omega⟩ = 0 ∧
      (3589 / 1000 < lam ⟨1, by omega⟩ ∧ lam ⟨1, by omega⟩ < 3591 / 1000) ∧
      (5864 / 1000 < lam ⟨2, by omega⟩ ∧ lam ⟨2, by omega⟩ < 5866 / 1000) ∧
      (8796 / 1000 < lam ⟨3, by omega⟩ ∧ lam ⟨3, by omega⟩ < 8798 / 1000) ∧
      (25679 / 1000 < lam ⟨4, by omega⟩ ∧ lam ⟨4, by omega⟩ < 25681 / 1000) ∧
      (32200 / 1000 < lam ⟨5, by omega⟩ ∧ lam ⟨5, by omega⟩ < 32203 / 1000) := by
  intro h6 lam
  obtain ⟨hr1, hpp, hpm, hr2, hmm⟩ := ellipseSoftStar_bounds_aux
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := kleinian_bounds_eval
    isPositiveSimplicialWeight_ellipseSoftWitnessStar ellipseSoftWitnessStar_kleinian
    (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 3589 / 1000) hr1.1))
    (le_of_lt (lt_trans hr1.2 (lt_trans (by norm_num) hpp.1)))
    (le_of_lt (lt_trans hpp.2 (lt_trans (by norm_num) hpm.1)))
    (le_of_lt (lt_trans hpm.2 (lt_trans (by norm_num) hr2.1)))
    (le_of_lt (lt_trans hr2.2 (lt_trans (by norm_num) hmm.1)))
    (kleinian_perm_pp_pm rfl rfl rfl rfl rfl rfl)
  rw [show lam = laplacianEigenvalues ellipseRips ellipseSoftWitnessStar 0 from rfl,
    h0, h1, h2, h3, h4, h5]
  exact ⟨rfl, hr1, hpp, hpm, hr2, hmm⟩

/-- Summary comparison of Example 6.2 (*Fixed complex, different Hodge stars*): on the fixed
`16`-simplex complex `ellipseRips`, all three positive stars preserve `dim ker(L₀^W) = β₀ = 1`
(zero-eigenvalue multiplicity `1`), while shifting `λ₁(vol) < λ₁(id) < λ₁(soft)`
(`≈ 0.748 < 1 < 3.590`). -/
theorem ellipseRips_kernel_and_firstNonzero_comparison :
    let wId := identityStar ellipseRips
    let wVol := ellipseVolumeStar
    let wSoft := ellipseSoftWitnessStar
    let _h6 : Fintype.card (ellipseRips.RealizationCell 0) = 6 :=
      card_realizationCell_eq_of_equiv ellipseRips ellipseCellZeroEquiv
    (Finset.univ.filter fun i ↦ laplacianEigenvalues ellipseRips wId 0 i = 0).card = 1 ∧
      (Finset.univ.filter fun i ↦ laplacianEigenvalues ellipseRips wVol 0 i = 0).card = 1 ∧
      (Finset.univ.filter fun i ↦ laplacianEigenvalues ellipseRips wSoft 0 i = 0).card = 1 ∧
      firstNonzeroEigenvalue ellipseRips wVol 0 < firstNonzeroEigenvalue ellipseRips wId 0 ∧
      firstNonzeroEigenvalue ellipseRips wId 0 < firstNonzeroEigenvalue ellipseRips wSoft 0 := by
  intro wId wVol wSoft h6
  have hk_id := (card_filter_laplacianEigenvalues_eq_zero ellipseRips
    (isPositiveSimplicialWeight_identityStar ellipseRips) 0).trans bettiNumber_ellipseRips_zero
  have hk_vol := (card_filter_laplacianEigenvalues_eq_zero ellipseRips
    isPositiveSimplicialWeight_ellipseVolumeStar 0).trans bettiNumber_ellipseRips_zero
  have hk_soft := (card_filter_laplacianEigenvalues_eq_zero ellipseRips
    isPositiveSimplicialWeight_ellipseSoftWitnessStar 0).trans bettiNumber_ellipseRips_zero
  have hlt : ellipseRips.bettiNumber ℝ 0 < Fintype.card (ellipseRips.RealizationCell 0) := by
    rw [bettiNumber_ellipseRips_zero, h6]; decide
  have hf_vol : firstNonzeroEigenvalue ellipseRips wVol 0 =
      laplacianEigenvalues ellipseRips wVol 0 ⟨1, by omega⟩ := by
    rw [firstNonzeroEigenvalue_eq ellipseRips wVol 0 hlt]
    congr 1; ext; simp [bettiNumber_ellipseRips_zero]
  have hf_soft : firstNonzeroEigenvalue ellipseRips wSoft 0 =
      laplacianEigenvalues ellipseRips wSoft 0 ⟨1, by omega⟩ := by
    rw [firstNonzeroEigenvalue_eq ellipseRips wSoft 0 hlt]
    congr 1; ext; simp [bettiNumber_ellipseRips_zero]
  have hb_vol := laplacianEigenvalues_ellipseRips_volume_bounds.2.1.2
  have hb_soft := laplacianEigenvalues_ellipseRips_softWitness_bounds.2.1.1
  rw [hf_vol, hf_soft, firstNonzeroEigenvalue_ellipseRips_identity]
  exact ⟨hk_id, hk_vol, hk_soft, by linarith, by linarith⟩

end Papers.arxiv_2607_18692.Examples
