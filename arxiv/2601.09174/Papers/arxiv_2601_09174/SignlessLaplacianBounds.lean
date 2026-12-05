module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, "Line Multigraphs of
   Hypergraphs" ("Line Multigraphs of General Hypergraphs"), arXiv:2601.09174v2 (2026-07-27),
   https://arxiv.org/abs/2601.09174. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09174.Preliminaries
public import Papers.arxiv_2601_09174.MultigraphAdj
public import Papers.arxiv_2601_09174.MultigraphSpectrum
public import Papers.arxiv_2601_09174.RegularityAndCollars
public import Papers.arxiv_2601_09174.IncidenceMatrix

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius Bounds for the Signless Laplacian via Line Multigraphs

This module formalizes Section 5 of Kauê Cardoso, "Line Multigraphs of General Hypergraphs"
(`arXiv:2601.09174v2`), establishing Perron–Frobenius irreducibility and positivity for
`signlessLaplacian H ℝ`, equality of the real spectral radii of `B * Bᵀ` and `Bᵀ * B`, the
spectral-radius sandwich bounds between `signlessLaplacian H ℝ` and `lineMultigraph H` with their
uniformity equality characterizations, and the edge-degree-sum bounds on
`signlessLapSpectralRadius H` with their joint uniformity and edge-regularity characterizations,
strictly inside `namespace Papers.arxiv_2601_09174` under standard Lean axioms.

## Main declarations

* **Perron–Frobenius and Gram equivalence**: `connected_isIrreducible_signlessLaplacian`,
  `connected_pos_of_signlessLaplacian_mulVec_eq_smul`,
  `connected_eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `connected_exists_pos_unit_eigenvector_signlessLapSpectralRadius`,
  `realSpectralRadius_mul_transpose_eq_transpose_mul`,
  `signlessLapSpectralRadius_eq_transpose_mul`.
* **Line-multigraph bounds and uniformity**: `exists_isUniform_iff_coRank_eq_maxRank`,
  `signlessLapSpectralRadius_sub_le_lineMultigraph`,
  `lineMultigraph_le_signlessLapSpectralRadius_sub`, `isUniform_signlessLapSpectralRadius_eq`,
  `signlessLapSpectralRadius_sub_eq_lineMultigraph_iff_isUniform`,
  `lineMultigraph_eq_signlessLapSpectralRadius_sub_iff_isUniform`,
  `eq_sub_rank_or_coRank_iff_isUniform`.
* **Edge-degree-sum bounds and witnesses**: `minEdgeDegreeSum`, `maxEdgeDegreeSum`,
  `minEdgeDegreeSum_sub_maxRank_le_graphMinDegree`,
  `graphMaxDegree_le_maxEdgeDegreeSum_sub_coRank`,
  `isUniform_graphMinDegree_lineMultigraph_add_eq`,
  `isUniform_graphMaxDegree_lineMultigraph_add_eq`,
  `minEdgeDegreeSum_sub_le_signlessLapSpectralRadius`,
  `signlessLapSpectralRadius_le_maxEdgeDegreeSum_add`,
  `isUniform_isEdgeRegular_signlessLapSpectralRadius_eq`,
  `minEdgeDegreeSum_sub_eq_signlessLapSpectralRadius_iff`,
  `signlessLapSpectralRadius_eq_maxEdgeDegreeSum_add_iff`, `teo_qcotas_equality_iff`,
  `completeGraph_fin_three_toHypergraph_signlessLap_spec`, `exampleFigureOne_signlessLap_spec`.

## Source correspondence

Corresponds to `Line_Arxiv.tex` (`arXiv:2601.09174v2`):
* Section 5,  (lines 535–540),
  (lines 542–561), and  (lines 565–597).

In the equality characterizations of Theorems  and ,
standing connectedness `H.IsConnected` together with `E(H).Nonempty` and `H.HasNonemptyEdges`
(from Section 2, lines 109–111 and 172) are stated explicitly.
-/

public section

namespace Papers.arxiv_2601_09174

open scoped Finset Hypergraph Matrix

/-! ### 1. Perron–Frobenius for `signlessLaplacian` and Gram Spectral Equivalence -/

section PerronFrobeniusAndGram

variable {V : Type*}

private lemma signlessLaplacian_pos_of_primalGraph_induce_adj {H : Hypergraph V} [Fintype E(H)]
    {u v : V(H)} (hadj : (H.primalGraph.induce V(H)).Adj u v) :
    (0 : ℝ) < signlessLaplacian H ℝ u v := by
  obtain ⟨-, e, he, hue, hve⟩ := Hypergraph.primalGraph_adj.mp (H.primalGraph.induce_adj.mp hadj)
  have hfin : {f ∈ E(H) | (u : V) ∈ f ∧ (v : V) ∈ f}.Finite :=
    (Set.toFinite E(H)).subset fun _ hf ↦ hf.1
  rw [signlessLaplacian_apply]
  exact Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr ⟨e, he, hue, hve⟩)

private noncomputable def primalWalkToSignlessQuiverPath {H : Hypergraph V} [Fintype E(H)] :
    ∀ {u v : V(H)}, (H.primalGraph.induce V(H)).Walk u v →
      @Quiver.Path V(H) (signlessLaplacian H ℝ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V(H) (signlessLaplacian H ℝ).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V(H) := (signlessLaplacian H ℝ).toQuiver
    (Quiver.Hom.toPath (PLift.up (signlessLaplacian_pos_of_primalGraph_induce_adj hadj))).comp
      (primalWalkToSignlessQuiverPath w)

private lemma primalWalkToSignlessQuiverPath_length {H : Hypergraph V} [Fintype E(H)] :
    ∀ {u v : V(H)} (w : (H.primalGraph.induce V(H)).Walk u v),
      @Quiver.Path.length V(H) (signlessLaplacian H ℝ).toQuiver _ _
        (primalWalkToSignlessQuiverPath w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V(H) := (signlessLaplacian H ℝ).toQuiver
    dsimp only [primalWalkToSignlessQuiverPath]
    rw [@Quiver.Path.length_comp V(H) (signlessLaplacian H ℝ).toQuiver,
      @Quiver.Path.length_toPath V(H) (signlessLaplacian H ℝ).toQuiver,
      primalWalkToSignlessQuiverPath_length w, SimpleGraph.Walk.length_cons, Nat.add_comm]

/-- For a connected hypergraph on a nontrivial vertex set with finitely many hyperedges,
`signlessLaplacian H ℝ` is an irreducible nonnegative matrix. -/
theorem connected_isIrreducible_signlessLaplacian (H : Hypergraph V) [Fintype E(H)]
    [Nontrivial V(H)] (hconn : H.IsConnected) : (signlessLaplacian H ℝ).IsIrreducible := by
  refine ⟨signlessLaplacian_nonneg H, fun u v ↦ ?_⟩
  have hreach := ((Hypergraph.isConnected_def H).mp hconn).2
  obtain ⟨k, hku⟩ := exists_ne u
  obtain ⟨w₁⟩ := Hypergraph.primalGraph_induce_reachable_iff.mpr (hreach u.2 k.2)
  obtain ⟨w₂⟩ := Hypergraph.primalGraph_induce_reachable_iff.mpr (hreach k.2 v.2)
  have hw₁_pos : 0 < w₁.length := Nat.pos_iff_ne_zero.mpr fun hlen ↦
    hku.symm (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
  refine ⟨primalWalkToSignlessQuiverPath (w₁.append w₂), ?_⟩
  rw [primalWalkToSignlessQuiverPath_length, SimpleGraph.Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- Every nonzero nonnegative eigenvector of `signlessLaplacian H ℝ` on a connected finite
hypergraph has strictly positive entries. -/
theorem connected_pos_of_signlessLaplacian_mulVec_eq_smul (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (hconn : H.IsConnected) {w : V(H) → ℝ} (hw : ∀ u, 0 ≤ w u) (hw0 : w ≠ 0)
    {r : ℝ} (heig : signlessLaplacian H ℝ *ᵥ w = r • w) (u : V(H)) : 0 < w u := by
  rcases subsingleton_or_nontrivial V(H) with hsub | hnt
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hw0
    exact Subsingleton.elim u v ▸ (hw v).lt_of_ne' hv
  · exact (connected_isIrreducible_signlessLaplacian H hconn).pos_of_mulVec_eq_smul hw hw0 heig u

/-- Every nonzero nonnegative eigenvector of `signlessLaplacian H ℝ` on a connected finite
hypergraph has eigenvalue `signlessLapSpectralRadius H`. -/
theorem connected_eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul (H : Hypergraph V)
    [Fintype V(H)] [Fintype E(H)] (hconn : H.IsConnected) {w : V(H) → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hw0 : w ≠ 0) {r : ℝ} (heig : signlessLaplacian H ℝ *ᵥ w = r • w) :
    r = signlessLapSpectralRadius H := by
  have : Nonempty V(H) := Set.nonempty_coe_sort.mpr ((Hypergraph.isConnected_def H).mp hconn).1
  have hw_pos := connected_pos_of_signlessLaplacian_mulVec_eq_smul H hconn hw hw0 heig
  rw [signlessLapSpectralRadius_def]
  exact (realSpectralRadius_eq_of_mulVec_eq_smul (signlessLaplacian_nonneg H)
    hw_pos heig).symm

/-- Every connected finite hypergraph admits a strictly positive unit eigenvector for
`signlessLapSpectralRadius H`. -/
theorem connected_exists_pos_unit_eigenvector_signlessLapSpectralRadius (H : Hypergraph V)
    [Fintype V(H)] [Fintype E(H)] (hconn : H.IsConnected) :
    ∃ v : V(H) → ℝ, (∀ u, 0 < v u) ∧ v ⬝ᵥ v = 1 ∧
      signlessLaplacian H ℝ *ᵥ v = signlessLapSpectralRadius H • v := by
  have : Nonempty V(H) := Set.nonempty_coe_sort.mpr ((Hypergraph.isConnected_def H).mp hconn).1
  obtain ⟨v, hv_nn, hv1, heig⟩ := exists_unit_nonneg_eigenvector_signlessLapSpectralRadius H
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hv1; exact zero_ne_one hv1
  exact ⟨v, connected_pos_of_signlessLaplacian_mulVec_eq_smul H hconn hv_nn hv_ne heig, hv1, heig⟩

private lemma realSpectralRadius_mul_transpose_le {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : realSpectralRadius (B * Bᵀ) ≤ realSpectralRadius (Bᵀ * B) := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [realSpectralRadius_isEmpty]; exact realSpectralRadius_nonneg (Bᵀ * B)
  · classical
    have hM : (B * Bᵀ).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    let hH := Matrix.isHermitian_iff_isSymm.mpr hM
    rw [realSpectralRadius_eq_max_abs_eigenvalues hM]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    let v : m → ℝ := ⇑(hH.eigenvectorBasis i)
    let μ : ℝ := hH.eigenvalues i
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero i)
    have heig : (B * Bᵀ) *ᵥ v = μ • v := hH.mulVec_eigenvectorBasis i
    let w : n → ℝ := Bᵀ *ᵥ v
    by_cases hw : w = 0
    · have hμv : μ • v = 0 := by
        rw [← heig, ← Matrix.mulVec_mulVec, show Bᵀ *ᵥ v = 0 from hw, Matrix.mulVec_zero]
      have hμ : μ = 0 := (smul_eq_zero.mp hμv).resolve_right hv_ne
      change |μ| ≤ _; rw [hμ, abs_zero]; exact realSpectralRadius_nonneg (Bᵀ * B)
    · have heig_w : (Bᵀ * B) *ᵥ w = μ • w := by
        change (Bᵀ * B) *ᵥ (Bᵀ *ᵥ v) = μ • (Bᵀ *ᵥ v)
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, heig,
          Matrix.mulVec_smul]
      exact abs_le_realSpectralRadius_of_mulVec_eq_smul hw heig_w

/-- For any finite real matrix `B`, `B * Bᵀ` and `Bᵀ * B` have equal real spectral radii. -/
theorem realSpectralRadius_mul_transpose_eq_transpose_mul {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) : realSpectralRadius (B * Bᵀ) = realSpectralRadius (Bᵀ * B) := by
  refine le_antisymm (realSpectralRadius_mul_transpose_le B) ?_
  simpa only [Matrix.transpose_transpose] using realSpectralRadius_mul_transpose_le Bᵀ

/-- The signless Laplacian spectral radius equals the real spectral radius of the hyperedge Gram
matrix `B(H)ᵀ * B(H)`. -/
theorem signlessLapSpectralRadius_eq_transpose_mul (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] :
    signlessLapSpectralRadius H =
      realSpectralRadius ((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ) := by
  rw [signlessLapSpectralRadius_def, signlessLaplacian_def,
    realSpectralRadius_mul_transpose_eq_transpose_mul]

end PerronFrobeniusAndGram

/-! ### 2. Spectral Radius Bounds via Line Multigraphs -/

section SpectralRadiusBounds

variable {V : Type*}

/-- A hypergraph with finite vertex set is uniform if and only if its co-rank equals its maximum
rank. -/
theorem exists_isUniform_iff_coRank_eq_maxRank {H : Hypergraph V} (hV : V(H).Finite) :
    (∃ k, H.IsUniform k) ↔ coRank H = H.maxRank := by
  constructor
  · rintro ⟨k, hu⟩
    rcases E(H).eq_empty_or_nonempty with hemp | heE
    · simp [coRank_def, Hypergraph.maxRank_def, hemp]
    · rw [coRank_eq_of_isUniform hu heE, hu.maxRank_eq heE]
  · intro heq
    have hE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hV
    exact ⟨coRank H, (Hypergraph.isUniform_def H (coRank H)).mpr fun e he ↦
      ⟨H.finite_of_mem_edgeSet hV he,
        le_antisymm ((H.le_maxRank_of_mem hE he).trans_eq heq.symm) (coRank_le_ncard he)⟩⟩

private lemma isSymm_transpose_mul_incidenceMatrix (H : Hypergraph V) [Fintype V(H)] :
    ((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma transpose_mul_incidenceMatrix_nonneg (H : Hypergraph V) [Fintype V(H)]
    (e₁ e₂ : E(H)) :
    0 ≤ ((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ) e₁ e₂ := by
  rw [transpose_mul_incidenceMatrix_apply]; exact Nat.cast_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {v : n → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨u, Finset.mem_univ u, mul_self_pos.mpr hu⟩

private lemma exists_unit_nonneg_eigenvector_transpose_mul_incidenceMatrix (H : Hypergraph V)
    [Fintype V(H)] [Fintype E(H)] [Nonempty E(H)] :
    ∃ u : E(H) → ℝ, (∀ e, 0 ≤ u e) ∧ u ⬝ᵥ u = 1 ∧
      ((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ) *ᵥ u =
        signlessLapSpectralRadius H • u := by
  let M := (hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hMw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (transpose_mul_incidenceMatrix_nonneg H)
  have hr_eq : signlessLapSpectralRadius H = r := by
    rw [signlessLapSpectralRadius_eq_transpose_mul, realSpectralRadius_def, hρ,
      ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  refine ⟨s • w, fun e ↦ mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (hw0 e), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hMw, hr_eq, smul_comm]

private lemma transpose_mul_incidenceMatrix_dotProduct_le (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (x : E(H) → ℝ) :
    x ⬝ᵥ (((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ) *ᵥ x) ≤
      signlessLapSpectralRadius H * (x ⬝ᵥ x) := by
  classical
  rcases isEmpty_or_nonempty E(H) with hE | hE
  · simp
  · rw [signlessLapSpectralRadius_eq_transpose_mul,
      realSpectralRadius_eq_maxEigenvalue_of_nonneg (isSymm_transpose_mul_incidenceMatrix H)
        (transpose_mul_incidenceMatrix_nonneg H)]
    exact (isSymm_transpose_mul_incidenceMatrix H).dotProduct_mulVec_le_maxEigenvalue_mul x

private lemma reindex_dotProduct_comp {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m m ℝ)
    (e : m ≃ n) (x : n → ℝ) :
    x ⬝ᵥ (M.reindex e e *ᵥ x) = (x ∘ e) ⬝ᵥ (M *ᵥ (x ∘ e)) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  refine Fintype.sum_equiv e.symm _ _ fun j ↦ ?_
  simp only [Equiv.apply_symm_apply]; congr 1
  exact Fintype.sum_equiv e.symm _ _ fun k ↦ by simp

private lemma dotProduct_comp_equiv {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (x : n → ℝ) : (x ∘ e) ⬝ᵥ (x ∘ e) = x ⬝ᵥ x :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

private lemma reindex_lineMultigraph_dotProduct_le (H : Hypergraph V) [Fintype E(H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))] (x : E(H) → ℝ) :
    x ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ).reindex
        (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) *ᵥ x) ≤
      graphAdjSpectralRadius (lineMultigraph H) * (x ⬝ᵥ x) := by
  let ev := lineMultigraphVertexEquiv H
  rw [reindex_dotProduct_comp _ ev x, ← dotProduct_comp_equiv ev x]
  exact graphAdjSpectralRadius_dotProduct_mulVec_le (lineMultigraph H) (x ∘ ev)

/-- Upper bound on `signlessLapSpectralRadius H - H.maxRank` by the adjacency spectral radius of
`lineMultigraph H`. -/
theorem signlessLapSpectralRadius_sub_le_lineMultigraph (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))] (heE : E(H).Nonempty) :
    signlessLapSpectralRadius H - (H.maxRank : ℝ) ≤
      graphAdjSpectralRadius (lineMultigraph H) := by
  have : Nonempty E(H) := Set.nonempty_coe_sort.mpr heE
  obtain ⟨u, -, hu1, heig⟩ := exists_unit_nonneg_eigenvector_transpose_mul_incidenceMatrix H
  have hquad : signlessLapSpectralRadius H =
      u ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ u) +
        u ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ).reindex
          (lineMultigraphVertexEquiv H) (lineMultigraphVertexEquiv H) *ᵥ u) := by
    calc
      signlessLapSpectralRadius H
          = u ⬝ᵥ (signlessLapSpectralRadius H • u) := by
            rw [dotProduct_smul, smul_eq_mul, hu1, mul_one]
      _ = u ⬝ᵥ (((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ) *ᵥ u) := by
            rw [heig]
      _ = _ := by rw [transpose_mul_incidenceMatrix_eq H ℝ, Matrix.add_mulVec, dotProduct_add]
  have hC := hypergraphCardMatrix_le_maxRank_mul_dotProduct H u
  have hA := reindex_lineMultigraph_dotProduct_le H u
  rw [hu1, mul_one] at hC hA; linarith

/-- Lower bound on `signlessLapSpectralRadius H - coRank H` by the adjacency spectral radius of
`lineMultigraph H`. -/
theorem lineMultigraph_le_signlessLapSpectralRadius_sub (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))] (heE : E(H).Nonempty) :
    graphAdjSpectralRadius (lineMultigraph H) ≤
      signlessLapSpectralRadius H - (coRank H : ℝ) := by
  have hLV : (Graph.vertexSet (lineMultigraph H)).Nonempty := by rwa [lineMultigraph_vertexSet]
  have : Nonempty (Graph.vertexSet (lineMultigraph H)) := Set.nonempty_coe_sort.mpr hLV
  obtain ⟨v₀, -, hv₀1, heig⟩ :=
    exists_unit_nonneg_eigenvector_graphAdjSpectralRadius (lineMultigraph H)
  let ev := lineMultigraphVertexEquiv H
  let v : E(H) → ℝ := v₀ ∘ ev.symm
  have hv_comp : v ∘ ev = v₀ := funext fun x ↦ by simp [v]
  have hv1 : v ⬝ᵥ v = 1 := by rw [← dotProduct_comp_equiv ev v, hv_comp, hv₀1]
  have hvA : v ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ).reindex ev ev *ᵥ v) =
      graphAdjSpectralRadius (lineMultigraph H) := by
    rw [reindex_dotProduct_comp _ ev v, hv_comp, heig, dotProduct_smul, smul_eq_mul, hv₀1,
      mul_one]
  have hM := transpose_mul_incidenceMatrix_dotProduct_le H v
  rw [transpose_mul_incidenceMatrix_eq H ℝ, Matrix.add_mulVec, dotProduct_add, hvA, hv1,
    mul_one] at hM
  have hC := coRank_mul_dotProduct_le_hypergraphCardMatrix H v
  rw [hv1, mul_one] at hC; linarith

/-- For a `k`-uniform finite hypergraph with a nonempty hyperedge set,
`signlessLapSpectralRadius H = graphAdjSpectralRadius (lineMultigraph H) + k`. -/
theorem isUniform_signlessLapSpectralRadius_eq (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))] {k : ℕ} (hu : H.IsUniform k)
    (heE : E(H).Nonempty) :
    signlessLapSpectralRadius H = graphAdjSpectralRadius (lineMultigraph H) + (k : ℝ) := by
  have h1 := signlessLapSpectralRadius_sub_le_lineMultigraph H heE
  have h2 := lineMultigraph_le_signlessLapSpectralRadius_sub H heE
  rw [hu.maxRank_eq heE] at h1; rw [coRank_eq_of_isUniform hu heE] at h2; linarith

private lemma eq_zero_of_sum_mul_sq_eq_zero {ι : Type*} [Fintype ι] {f w : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hw : ∀ i, 0 < w i) (hsum : ∑ i : ι, f i * w i ^ 2 = 0) (i : ι) :
    f i = 0 :=
  (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hf j) (sq_nonneg (w j))).mp hsum i (Finset.mem_univ i))).resolve_right
    (pow_ne_zero 2 (hw i).ne')

/-- On a connected finite hypergraph with nonempty hyperedge set and nonempty hyperedges,
`signlessLapSpectralRadius H - H.maxRank = graphAdjSpectralRadius (lineMultigraph H)` holds if
and only if `H` is uniform. -/
theorem signlessLapSpectralRadius_sub_eq_lineMultigraph_iff_isUniform (H : Hypergraph V)
    [Fintype V(H)] [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    (hconn : H.IsConnected) (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    signlessLapSpectralRadius H - (H.maxRank : ℝ) =
        graphAdjSpectralRadius (lineMultigraph H) ↔ ∃ k, H.IsUniform k := by
  constructor
  · intro heq
    have hVfin : V(H).Finite := Set.toFinite V(H)
    have hEfin : E(H).Finite := Set.toFinite E(H)
    have : Nonempty E(H) := Set.nonempty_coe_sort.mpr heE
    have hL_conn := isConnected_lineMultigraph_of_isConnected hconn heE hne
    have : Nonempty (Graph.vertexSet (lineMultigraph H)) :=
      Set.nonempty_coe_sort.mpr hL_conn.nonempty
    have : Finite (Graph.edgeSet (lineMultigraph H)) :=
      Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hVfin)
    obtain ⟨u, hu_nn, hu1, heig⟩ := exists_unit_nonneg_eigenvector_transpose_mul_incidenceMatrix H
    let ev := lineMultigraphVertexEquiv H
    have hquad : signlessLapSpectralRadius H =
        u ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ u) +
          u ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ).reindex ev ev *ᵥ u) := by
      calc
        signlessLapSpectralRadius H
            = u ⬝ᵥ (signlessLapSpectralRadius H • u) := by
              rw [dotProduct_smul, smul_eq_mul, hu1, mul_one]
        _ = u ⬝ᵥ (((hypergraphIncidenceMatrix H ℝ)ᵀ * hypergraphIncidenceMatrix H ℝ) *ᵥ u) := by
              rw [heig]
        _ = _ := by rw [transpose_mul_incidenceMatrix_eq H ℝ, Matrix.add_mulVec, dotProduct_add]
    have hC_le := hypergraphCardMatrix_le_maxRank_mul_dotProduct H u
    have hA_le := reindex_lineMultigraph_dotProduct_le H u
    rw [hu1, mul_one] at hC_le hA_le
    have hC_eq : u ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ u) = (H.maxRank : ℝ) * (u ⬝ᵥ u) := by
      rw [hu1, mul_one]; linarith
    let u₀ : Graph.vertexSet (lineMultigraph H) → ℝ := u ∘ ev
    have hu₀1 : u₀ ⬝ᵥ u₀ = 1 := (dotProduct_comp_equiv ev u).trans hu1
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hu₀1; exact zero_ne_one hu₀1
    classical
    have hu₀_ray : u₀ ⬝ᵥ (graphAdjMatrix (lineMultigraph H) ℝ *ᵥ u₀) =
        (isSymm_graphAdjMatrix (lineMultigraph H) ℝ).maxEigenvalue * (u₀ ⬝ᵥ u₀) := by
      rw [← reindex_dotProduct_comp _ ev u, show u ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ
        ).reindex ev ev *ᵥ u) = graphAdjSpectralRadius (lineMultigraph H) by linarith,
        ← graphAdjSpectralRadius_eq_maxEigenvalue (lineMultigraph H), hu₀1, mul_one]
    have hu₀_pos := connected_pos_of_graphAdjMatrix_mulVec_eq_smul (lineMultigraph H) hL_conn
      (fun x ↦ hu_nn (ev x)) hu₀_ne
      (mulVec_eq_maxEigenvalue_smul_of_dotProduct (isSymm_graphAdjMatrix (lineMultigraph H) ℝ)
        hu₀_ray)
    have hsum : ∑ e : E(H), ((H.maxRank : ℝ) - ((e : Set V).ncard : ℝ)) * u e ^ 2 = 0 := by
      rw [show (∑ e : E(H), ((H.maxRank : ℝ) - ((e : Set V).ncard : ℝ)) * u e ^ 2) =
        (H.maxRank : ℝ) * (u ⬝ᵥ u) - u ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ u) by
        rw [dotProduct_hypergraphCardMatrix_mulVec]
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, hC_eq, sub_self]
    refine ⟨H.maxRank, (Hypergraph.isUniform_def H H.maxRank).mpr fun e he ↦
      ⟨H.finite_of_mem_edgeSet hVfin he, (Nat.cast_injective (sub_eq_zero.mp
        (eq_zero_of_sum_mul_sq_eq_zero (fun f ↦ sub_nonneg.mpr (Nat.cast_le.mpr
          (H.le_maxRank_of_mem hEfin f.2))) (fun f ↦ by simpa [u₀] using hu₀_pos (ev.symm f))
          hsum ⟨e, he⟩))).symm⟩⟩
  · rintro ⟨k, hu⟩
    rw [isUniform_signlessLapSpectralRadius_eq H hu heE, hu.maxRank_eq heE]; ring

/-- On a connected finite hypergraph with nonempty hyperedge set and nonempty hyperedges,
`graphAdjSpectralRadius (lineMultigraph H) = signlessLapSpectralRadius H - coRank H` holds if and
only if `H` is uniform. -/
theorem lineMultigraph_eq_signlessLapSpectralRadius_sub_iff_isUniform (H : Hypergraph V)
    [Fintype V(H)] [Fintype E(H)] [Fintype (Graph.vertexSet (lineMultigraph H))]
    (hconn : H.IsConnected) (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    graphAdjSpectralRadius (lineMultigraph H) =
        signlessLapSpectralRadius H - (coRank H : ℝ) ↔ ∃ k, H.IsUniform k := by
  constructor
  · intro heq
    have hVfin : V(H).Finite := Set.toFinite V(H)
    have hL_conn := isConnected_lineMultigraph_of_isConnected hconn heE hne
    have : Finite (Graph.edgeSet (lineMultigraph H)) :=
      Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hVfin)
    obtain ⟨v₀, hv₀_pos, hv₀1, heig⟩ :=
      connected_exists_pos_unit_eigenvector_graphAdjSpectralRadius (lineMultigraph H) hL_conn
    let ev := lineMultigraphVertexEquiv H
    let v : E(H) → ℝ := v₀ ∘ ev.symm
    have hv_comp : v ∘ ev = v₀ := funext fun x ↦ by simp [v]
    have hv1 : v ⬝ᵥ v = 1 := by rw [← dotProduct_comp_equiv ev v, hv_comp, hv₀1]
    have hvA : v ⬝ᵥ ((graphAdjMatrix (lineMultigraph H) ℝ).reindex ev ev *ᵥ v) =
        graphAdjSpectralRadius (lineMultigraph H) := by
      rw [reindex_dotProduct_comp _ ev v, hv_comp, heig, dotProduct_smul, smul_eq_mul, hv₀1,
        mul_one]
    have hM := transpose_mul_incidenceMatrix_dotProduct_le H v
    rw [transpose_mul_incidenceMatrix_eq H ℝ, Matrix.add_mulVec, dotProduct_add, hvA, hv1,
      mul_one] at hM
    have hC_le := coRank_mul_dotProduct_le_hypergraphCardMatrix H v
    have hC_eq : v ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ v) = (coRank H : ℝ) * (v ⬝ᵥ v) := by
      rw [hv1, mul_one] at hC_le ⊢; linarith
    have hsum : ∑ e : E(H), (((e : Set V).ncard : ℝ) - (coRank H : ℝ)) * v e ^ 2 = 0 := by
      rw [show (∑ e : E(H), (((e : Set V).ncard : ℝ) - (coRank H : ℝ)) * v e ^ 2) =
        v ⬝ᵥ (hypergraphCardMatrix H ℝ *ᵥ v) - (coRank H : ℝ) * (v ⬝ᵥ v) by
        rw [dotProduct_hypergraphCardMatrix_mulVec]
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring, hC_eq, sub_self]
    refine ⟨coRank H, (Hypergraph.isUniform_def H (coRank H)).mpr fun e he ↦
      ⟨H.finite_of_mem_edgeSet hVfin he, Nat.cast_injective (sub_eq_zero.mp
        (eq_zero_of_sum_mul_sq_eq_zero (fun f ↦ sub_nonneg.mpr (Nat.cast_le.mpr
          (coRank_le_ncard f.2))) (fun f ↦ hv₀_pos (ev.symm f)) hsum ⟨e, he⟩))⟩⟩
  · rintro ⟨k, hu⟩
    rw [isUniform_signlessLapSpectralRadius_eq H hu heE, coRank_eq_of_isUniform hu heE]; ring

/-- On a connected finite hypergraph with nonempty hyperedge set and nonempty hyperedges, either
bound between `signlessLapSpectralRadius H` and `graphAdjSpectralRadius (lineMultigraph H)` holds
with equality if and only if `H` is uniform. -/
theorem eq_sub_rank_or_coRank_iff_isUniform (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)]
    [Fintype (Graph.vertexSet (lineMultigraph H))] (hconn : H.IsConnected)
    (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    (signlessLapSpectralRadius H - (H.maxRank : ℝ) =
          graphAdjSpectralRadius (lineMultigraph H) ∨
        graphAdjSpectralRadius (lineMultigraph H) =
          signlessLapSpectralRadius H - (coRank H : ℝ)) ↔
      ∃ k, H.IsUniform k := by
  rw [signlessLapSpectralRadius_sub_eq_lineMultigraph_iff_isUniform H hconn heE hne,
    lineMultigraph_eq_signlessLapSpectralRadius_sub_iff_isUniform H hconn heE hne, or_self]

end SpectralRadiusBounds

/-! ### 3. Edge-Degree-Sum Bounds and Uniform Edge-Regularity Characterizations -/

section EdgeDegreeSumBounds

variable {V : Type*}

/-- Minimum vertex-degree sum `min_{e ∈ E(H)} ∑_{v ∈ e} d_H(v)` across all hyperedges (`0` when
`E(H) = ∅`). -/
noncomputable def minEdgeDegreeSum (H : Hypergraph V) : ℕ := sInf (edgeDegreeSum H '' E(H))

/-- Maximum vertex-degree sum `max_{e ∈ E(H)} ∑_{v ∈ e} d_H(v)` across all hyperedges (`0` when
`E(H) = ∅` or unbounded). -/
noncomputable def maxEdgeDegreeSum (H : Hypergraph V) : ℕ := sSup (edgeDegreeSum H '' E(H))

/-- Definitional unfolding of `minEdgeDegreeSum`. -/
lemma minEdgeDegreeSum_def (H : Hypergraph V) :
    minEdgeDegreeSum H = sInf (edgeDegreeSum H '' E(H)) := (rfl)

/-- Definitional unfolding of `maxEdgeDegreeSum`. -/
lemma maxEdgeDegreeSum_def (H : Hypergraph V) :
    maxEdgeDegreeSum H = sSup (edgeDegreeSum H '' E(H)) := (rfl)

/-- On the empty hypergraph `⊥`, `minEdgeDegreeSum` is `0`. -/
@[simp]
theorem bot_minEdgeDegreeSum : minEdgeDegreeSum (⊥ : Hypergraph V) = 0 := by
  simp [minEdgeDegreeSum_def]

/-- On the empty hypergraph `⊥`, `maxEdgeDegreeSum` is `0`. -/
@[simp]
theorem bot_maxEdgeDegreeSum : maxEdgeDegreeSum (⊥ : Hypergraph V) = 0 := by
  simp [maxEdgeDegreeSum_def]

/-- Every hyperedge `e ∈ E(H)` satisfies `minEdgeDegreeSum H ≤ edgeDegreeSum H e`. -/
theorem minEdgeDegreeSum_le {H : Hypergraph V} {e : Set V} (he : e ∈ E(H)) :
    minEdgeDegreeSum H ≤ edgeDegreeSum H e :=
  Nat.sInf_le (Set.mem_image_of_mem (edgeDegreeSum H) he)

/-- If `E(H)` is nonempty and every hyperedge has `edgeDegreeSum` at least `k`, then
`k ≤ minEdgeDegreeSum H`. -/
theorem le_minEdgeDegreeSum_of_forall {H : Hypergraph V} (heE : E(H).Nonempty) {k : ℕ}
    (hk : ∀ e ∈ E(H), k ≤ edgeDegreeSum H e) : k ≤ minEdgeDegreeSum H :=
  le_csInf (heE.image (edgeDegreeSum H)) (by rintro _ ⟨e, he, rfl⟩; exact hk e he)

/-- On a hypergraph with finite hyperedge set `E(H)`, every `e ∈ E(H)` satisfies
`edgeDegreeSum H e ≤ maxEdgeDegreeSum H`. -/
theorem le_maxEdgeDegreeSum {H : Hypergraph V} (hE : E(H).Finite) {e : Set V} (he : e ∈ E(H)) :
    edgeDegreeSum H e ≤ maxEdgeDegreeSum H :=
  le_csSup (hE.image (edgeDegreeSum H)).bddAbove (Set.mem_image_of_mem (edgeDegreeSum H) he)

/-- If every hyperedge in `E(H)` has `edgeDegreeSum` at most `k`, then
`maxEdgeDegreeSum H ≤ k`. -/
theorem maxEdgeDegreeSum_le_of_forall {H : Hypergraph V} {k : ℕ}
    (hk : ∀ e ∈ E(H), edgeDegreeSum H e ≤ k) : maxEdgeDegreeSum H ≤ k := by
  rcases E(H).eq_empty_or_nonempty with hemp | heE
  · simp [maxEdgeDegreeSum_def, hemp]
  · exact csSup_le (heE.image (edgeDegreeSum H)) (by rintro _ ⟨e, he, rfl⟩; exact hk e he)

/-- On a hypergraph with finite `E(H)`, `minEdgeDegreeSum H ≤ maxEdgeDegreeSum H`. -/
theorem minEdgeDegreeSum_le_maxEdgeDegreeSum {H : Hypergraph V} (hE : E(H).Finite) :
    minEdgeDegreeSum H ≤ maxEdgeDegreeSum H := by
  rcases E(H).eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · simp [minEdgeDegreeSum_def, maxEdgeDegreeSum_def, hemp]
  · exact (minEdgeDegreeSum_le he).trans (le_maxEdgeDegreeSum hE he)

/-- On a hypergraph with finite `E(H)`, `IsEdgeRegular H` holds if and only if
`minEdgeDegreeSum H = maxEdgeDegreeSum H`. -/
theorem isEdgeRegular_iff_minEdgeDegreeSum_eq_maxEdgeDegreeSum {H : Hypergraph V}
    (hE : E(H).Finite) : IsEdgeRegular H ↔ minEdgeDegreeSum H = maxEdgeDegreeSum H := by
  rw [isEdgeRegular_iff_forall_eq]
  constructor
  · intro h
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · simp [minEdgeDegreeSum_def, maxEdgeDegreeSum_def, hemp]
    · exact le_antisymm (minEdgeDegreeSum_le_maxEdgeDegreeSum hE)
        ((maxEdgeDegreeSum_le_of_forall fun e he ↦ (h e he e₀ he₀).le).trans
          (le_minEdgeDegreeSum_of_forall ⟨e₀, he₀⟩ fun e he ↦ (h e₀ he₀ e he).le))
  · intro heq e₁ he₁ e₂ he₂
    have := minEdgeDegreeSum_le he₁; have := le_maxEdgeDegreeSum hE he₁
    have := minEdgeDegreeSum_le he₂; have := le_maxEdgeDegreeSum hE he₂; omega

/-- In a finite-vertex hypergraph,
`graphDegree (lineMultigraph H) e + e.ncard = edgeDegreeSum H e` for every `e ∈ E(H)`. -/
theorem degree_lineMultigraph_add_ncard_eq_edgeDegreeSum {H : Hypergraph V} (hV : V(H).Finite)
    {e : Set V} (he : e ∈ E(H)) :
    graphDegree (lineMultigraph H) e + e.ncard = edgeDegreeSum H e := by
  rw [degree_lineMultigraph_eq_skewEdgeDegreeSum hV he,
    skewEdgeDegreeSum_add_ncard_eq (H.finite_edgeSet_of_finite_vertexSet hV) he
      (H.finite_of_mem_edgeSet hV he)]

/-- Lower bound relating `minEdgeDegreeSum H`, `H.maxRank`, and
`graphMinDegree (lineMultigraph H)`. -/
theorem minEdgeDegreeSum_sub_maxRank_le_graphMinDegree {H : Hypergraph V} (hV : V(H).Finite)
    (heE : E(H).Nonempty) :
    (minEdgeDegreeSum H : ℝ) - (H.maxRank : ℝ) ≤ (graphMinDegree (lineMultigraph H) : ℝ) := by
  have hLV : (Graph.vertexSet (lineMultigraph H)).Nonempty := by rwa [lineMultigraph_vertexSet]
  obtain ⟨e, heL, hmin⟩ := exists_minimal_degree_vertex hLV
  have he : e ∈ E(H) := by rwa [lineMultigraph_vertexSet] at heL
  have hlo : (minEdgeDegreeSum H : ℝ) ≤ (edgeDegreeSum H e : ℝ) :=
    Nat.cast_le.mpr (minEdgeDegreeSum_le he)
  have hrank : (e.ncard : ℝ) ≤ (H.maxRank : ℝ) :=
    Nat.cast_le.mpr (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he)
  have hcast :
      (graphDegree (lineMultigraph H) e : ℝ) + (e.ncard : ℝ) = (edgeDegreeSum H e : ℝ) := by
    exact_mod_cast degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hV he
  rw [hmin]; linarith

/-- Upper bound relating `graphMaxDegree (lineMultigraph H)`, `maxEdgeDegreeSum H`, and
`coRank H`. -/
theorem graphMaxDegree_le_maxEdgeDegreeSum_sub_coRank {H : Hypergraph V} (hV : V(H).Finite)
    (heE : E(H).Nonempty) :
    (graphMaxDegree (lineMultigraph H) : ℝ) ≤ (maxEdgeDegreeSum H : ℝ) - (coRank H : ℝ) := by
  have hLV : (Graph.vertexSet (lineMultigraph H)).Nonempty := by rwa [lineMultigraph_vertexSet]
  obtain ⟨e, heL, hmax⟩ := exists_maximal_degree_vertex (finite_vertexSet_lineMultigraph hV) hLV
  have he : e ∈ E(H) := by rwa [lineMultigraph_vertexSet] at heL
  have hhi : (edgeDegreeSum H e : ℝ) ≤ (maxEdgeDegreeSum H : ℝ) :=
    Nat.cast_le.mpr (le_maxEdgeDegreeSum (H.finite_edgeSet_of_finite_vertexSet hV) he)
  have hco : (coRank H : ℝ) ≤ (e.ncard : ℝ) := Nat.cast_le.mpr (coRank_le_ncard he)
  have hcast :
      (graphDegree (lineMultigraph H) e : ℝ) + (e.ncard : ℝ) = (edgeDegreeSum H e : ℝ) := by
    exact_mod_cast degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hV he
  rw [hmax]; linarith

/-- On a `k`-uniform hypergraph with finite `V(H)` and nonempty `E(H)`,
`graphMinDegree (lineMultigraph H) + k = minEdgeDegreeSum H`. -/
theorem isUniform_graphMinDegree_lineMultigraph_add_eq {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform k) (heE : E(H).Nonempty) :
    graphMinDegree (lineMultigraph H) + k = minEdgeDegreeSum H := by
  have hlo := minEdgeDegreeSum_sub_maxRank_le_graphMinDegree hV heE
  rw [hu.maxRank_eq heE] at hlo
  have hge : minEdgeDegreeSum H ≤ graphMinDegree (lineMultigraph H) + k := by
    exact_mod_cast (show (minEdgeDegreeSum H : ℝ) ≤
      ((graphMinDegree (lineMultigraph H) + k : ℕ) : ℝ) by push_cast; linarith)
  refine le_antisymm ?_ hge
  refine le_minEdgeDegreeSum_of_forall heE fun e he ↦ ?_
  have heL : e ∈ Graph.vertexSet (lineMultigraph H) := by rwa [lineMultigraph_vertexSet]
  rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hV he, hu.ncard_eq he]
  exact Nat.add_le_add_right (graphMinDegree_le_degree heL) k

/-- On a `k`-uniform hypergraph with finite `V(H)` and nonempty `E(H)`,
`graphMaxDegree (lineMultigraph H) + k = maxEdgeDegreeSum H`. -/
theorem isUniform_graphMaxDegree_lineMultigraph_add_eq {H : Hypergraph V} {k : ℕ}
    (hV : V(H).Finite) (hu : H.IsUniform k) (heE : E(H).Nonempty) :
    graphMaxDegree (lineMultigraph H) + k = maxEdgeDegreeSum H := by
  have hhi := graphMaxDegree_le_maxEdgeDegreeSum_sub_coRank hV heE
  rw [coRank_eq_of_isUniform hu heE] at hhi
  have hle : graphMaxDegree (lineMultigraph H) + k ≤ maxEdgeDegreeSum H := by
    exact_mod_cast (show ((graphMaxDegree (lineMultigraph H) + k : ℕ) : ℝ) ≤
      (maxEdgeDegreeSum H : ℝ) by push_cast; linarith)
  refine le_antisymm hle (maxEdgeDegreeSum_le_of_forall fun e he ↦ ?_)
  have heL : e ∈ Graph.vertexSet (lineMultigraph H) := by rwa [lineMultigraph_vertexSet]
  rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hV he, hu.ncard_eq he]
  exact Nat.add_le_add_right (degree_le_graphMaxDegree (finite_vertexSet_lineMultigraph hV) heL) k

/-- Lower bound on `signlessLapSpectralRadius H` in terms of `minEdgeDegreeSum H` and the
rank-co-rank gap `H.maxRank - coRank H`. -/
theorem minEdgeDegreeSum_sub_le_signlessLapSpectralRadius (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (heE : E(H).Nonempty) :
    (minEdgeDegreeSum H : ℝ) - ((H.maxRank : ℝ) - (coRank H : ℝ)) ≤
      signlessLapSpectralRadius H := by
  have hV : V(H).Finite := Set.toFinite V(H)
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofEquiv E(H) (lineMultigraphVertexEquiv H).symm
  have : Finite (Graph.edgeSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hV)
  linarith [minEdgeDegreeSum_sub_maxRank_le_graphMinDegree hV heE,
    graphMinDegree_le_graphAdjSpectralRadius (lineMultigraph H),
    lineMultigraph_le_signlessLapSpectralRadius_sub H heE]

/-- Upper bound on `signlessLapSpectralRadius H` in terms of `maxEdgeDegreeSum H` and the
rank-co-rank gap `H.maxRank - coRank H`. -/
theorem signlessLapSpectralRadius_le_maxEdgeDegreeSum_add (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (heE : E(H).Nonempty) :
    signlessLapSpectralRadius H ≤
      (maxEdgeDegreeSum H : ℝ) + ((H.maxRank : ℝ) - (coRank H : ℝ)) := by
  have hV : V(H).Finite := Set.toFinite V(H)
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofEquiv E(H) (lineMultigraphVertexEquiv H).symm
  have : Finite (Graph.edgeSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hV)
  linarith [signlessLapSpectralRadius_sub_le_lineMultigraph H heE,
    graphAdjSpectralRadius_le_graphMaxDegree (lineMultigraph H),
    graphMaxDegree_le_maxEdgeDegreeSum_sub_coRank hV heE]

/-- For a uniform and edge-regular finite hypergraph with nonempty hyperedge set,
`signlessLapSpectralRadius H` equals `minEdgeDegreeSum H` and `maxEdgeDegreeSum H`. -/
theorem isUniform_isEdgeRegular_signlessLapSpectralRadius_eq (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] {k : ℕ} (hu : H.IsUniform k) (her : IsEdgeRegular H) (heE : E(H).Nonempty) :
    signlessLapSpectralRadius H = (minEdgeDegreeSum H : ℝ) ∧
      signlessLapSpectralRadius H = (maxEdgeDegreeSum H : ℝ) := by
  have hmin_max : minEdgeDegreeSum H = maxEdgeDegreeSum H :=
    (isEdgeRegular_iff_minEdgeDegreeSum_eq_maxEdgeDegreeSum (Set.toFinite E(H))).mp her
  have hlo := minEdgeDegreeSum_sub_le_signlessLapSpectralRadius H heE
  have hhi := signlessLapSpectralRadius_le_maxEdgeDegreeSum_add H heE
  rw [hu.maxRank_eq heE, coRank_eq_of_isUniform hu heE, sub_self, sub_zero] at hlo
  rw [hu.maxRank_eq heE, coRank_eq_of_isUniform hu heE, sub_self, add_zero, ← hmin_max] at hhi
  exact ⟨le_antisymm hhi hlo, by rw [← hmin_max]; exact le_antisymm hhi hlo⟩

/-- On a connected finite hypergraph with nonempty hyperedge set and nonempty hyperedges, the
lower edge-degree-sum bound attains equality if and only if `H` is both uniform and edge-regular.
-/
theorem minEdgeDegreeSum_sub_eq_signlessLapSpectralRadius_iff (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (hconn : H.IsConnected) (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    (minEdgeDegreeSum H : ℝ) - ((H.maxRank : ℝ) - (coRank H : ℝ)) =
        signlessLapSpectralRadius H ↔
      (∃ k, H.IsUniform k) ∧ IsEdgeRegular H := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have hE : E(H).Finite := Set.toFinite E(H)
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofEquiv E(H) (lineMultigraphVertexEquiv H).symm
  have : Finite (Graph.edgeSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hV)
  constructor
  · intro heq
    have hL_conn := isConnected_lineMultigraph_of_isConnected hconn heE hne
    have h1 := minEdgeDegreeSum_sub_maxRank_le_graphMinDegree hV heE
    have h2 := graphMinDegree_le_graphAdjSpectralRadius (lineMultigraph H)
    have h3 := lineMultigraph_le_signlessLapSpectralRadius_sub H heE
    obtain ⟨k, hu⟩ := (lineMultigraph_eq_signlessLapSpectralRadius_sub_iff_isUniform H
      hconn heE hne).mp (by linarith)
    have hreg := (connected_minDegree_eq_graphAdjSpectralRadius_iff_isRegular (lineMultigraph H)
      hL_conn).mp (by linarith)
    exact ⟨⟨k, hu⟩, (isEdgeRegular_iff_isSkewEdgeRegular_of_isUniform hE hu).mpr
      ((isRegularGraph_lineMultigraph_iff hV).mp hreg)⟩
  · rintro ⟨⟨k, hu⟩, her⟩
    rw [(isUniform_isEdgeRegular_signlessLapSpectralRadius_eq H hu her heE).1,
      hu.maxRank_eq heE, coRank_eq_of_isUniform hu heE, sub_self, sub_zero]

/-- On a connected finite hypergraph with nonempty hyperedge set and nonempty hyperedges, the
upper edge-degree-sum bound attains equality if and only if `H` is both uniform and edge-regular.
-/
theorem signlessLapSpectralRadius_eq_maxEdgeDegreeSum_add_iff (H : Hypergraph V) [Fintype V(H)]
    [Fintype E(H)] (hconn : H.IsConnected) (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    signlessLapSpectralRadius H =
        (maxEdgeDegreeSum H : ℝ) + ((H.maxRank : ℝ) - (coRank H : ℝ)) ↔
      (∃ k, H.IsUniform k) ∧ IsEdgeRegular H := by
  have hV : V(H).Finite := Set.toFinite V(H)
  have hE : E(H).Finite := Set.toFinite E(H)
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofEquiv E(H) (lineMultigraphVertexEquiv H).symm
  have : Finite (Graph.edgeSet (lineMultigraph H)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hV)
  constructor
  · intro heq
    have hL_conn := isConnected_lineMultigraph_of_isConnected hconn heE hne
    have h1 := signlessLapSpectralRadius_sub_le_lineMultigraph H heE
    have h2 := graphAdjSpectralRadius_le_graphMaxDegree (lineMultigraph H)
    have h3 := graphMaxDegree_le_maxEdgeDegreeSum_sub_coRank hV heE
    obtain ⟨k, hu⟩ := (signlessLapSpectralRadius_sub_eq_lineMultigraph_iff_isUniform H
      hconn heE hne).mp (by linarith)
    have hreg := (connected_graphAdjSpectralRadius_eq_maxDegree_iff_isRegular (lineMultigraph H)
      hL_conn).mp (by linarith)
    exact ⟨⟨k, hu⟩, (isEdgeRegular_iff_isSkewEdgeRegular_of_isUniform hE hu).mpr
      ((isRegularGraph_lineMultigraph_iff hV).mp hreg)⟩
  · rintro ⟨⟨k, hu⟩, her⟩
    rw [(isUniform_isEdgeRegular_signlessLapSpectralRadius_eq H hu her heE).2,
      hu.maxRank_eq heE, coRank_eq_of_isUniform hu heE, sub_self, add_zero]

/-- Combined equality characterization for the edge-degree-sum bounds on
`signlessLapSpectralRadius H`: on a connected finite hypergraph with nonempty hyperedge set and
nonempty hyperedges, either bound holds with equality if and only if `H` is both uniform and
edge-regular. -/
theorem teo_qcotas_equality_iff (H : Hypergraph V) [Fintype V(H)] [Fintype E(H)]
    (hconn : H.IsConnected) (heE : E(H).Nonempty) (hne : H.HasNonemptyEdges) :
    ((minEdgeDegreeSum H : ℝ) - ((H.maxRank : ℝ) - (coRank H : ℝ)) =
          signlessLapSpectralRadius H ∨
        signlessLapSpectralRadius H =
          (maxEdgeDegreeSum H : ℝ) + ((H.maxRank : ℝ) - (coRank H : ℝ))) ↔
      (∃ k, H.IsUniform k) ∧ IsEdgeRegular H := by
  rw [minEdgeDegreeSum_sub_eq_signlessLapSpectralRadius_iff H hconn heE hne,
    signlessLapSpectralRadius_eq_maxEdgeDegreeSum_add_iff H hconn heE hne, or_self]

/-! ### 4. Concrete Finite Witnesses -/

/-- Positive equality witness: `(SimpleGraph.completeGraph (Fin 3)).toHypergraph` is `2`-uniform,
edge-regular of sum `4`, and satisfies `signlessLapSpectralRadius = 4` and
`graphAdjSpectralRadius (lineMultigraph _) = 2`. -/
theorem completeGraph_fin_three_toHypergraph_signlessLap_spec :
    let H := (SimpleGraph.completeGraph (Fin 3)).toHypergraph
    let _ : Fintype V(H) := Fintype.ofFinite V(H)
    let _ : Fintype E(H) := Fintype.ofFinite E(H)
    let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
      Fintype.ofFinite (Graph.vertexSet (lineMultigraph H))
    H.IsUniform 2 ∧ IsEdgeRegular H ∧
      minEdgeDegreeSum H = 4 ∧ maxEdgeDegreeSum H = 4 ∧
      signlessLapSpectralRadius H = 4 ∧
      graphAdjSpectralRadius (lineMultigraph H) = 2 := by
  dsimp only
  set K := SimpleGraph.completeGraph (Fin 3)
  set H := K.toHypergraph
  let _ : Fintype V(H) := Fintype.ofFinite V(H)
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  let _ : Fintype (Graph.vertexSet (lineMultigraph H)) :=
    Fintype.ofFinite (Graph.vertexSet (lineMultigraph H))
  have hu2 : H.IsUniform 2 := K.toHypergraph_isUniform
  have h01 : K.Adj 0 1 := by decide
  have he01 : ({0, 1} : Set (Fin 3)) ∈ E(H) :=
    SimpleGraph.pair_mem_toHypergraph_edgeSet_iff.mpr h01
  have heE : E(H).Nonempty := ⟨{0, 1}, he01⟩
  have hdegK : ∀ v : Fin 3, K.degree v = 2 := fun v ↦ by fin_cases v <;> decide
  have her4 : ∀ e ∈ E(H), edgeDegreeSum H e = 4 := by
    rintro _ ⟨u, v, huv, rfl⟩; rw [edgeDegreeSum_toHypergraph_pair huv, hdegK u, hdegK v]
  have her : IsEdgeRegular H := (isEdgeRegular_iff H).mpr ⟨4, her4⟩
  have hmin : minEdgeDegreeSum H = 4 := le_antisymm
    ((minEdgeDegreeSum_le he01).trans_eq (her4 _ he01))
    (le_minEdgeDegreeSum_of_forall heE fun e he ↦ (her4 e he).ge)
  have hmax : maxEdgeDegreeSum H = 4 := by
    rw [← (isEdgeRegular_iff_minEdgeDegreeSum_eq_maxEdgeDegreeSum (Set.toFinite _)).mp her, hmin]
  have hQ : signlessLapSpectralRadius H = 4 := by
    rw [(isUniform_isEdgeRegular_signlessLapSpectralRadius_eq H hu2 her heE).1, hmin]; norm_num
  have hL : graphAdjSpectralRadius (lineMultigraph H) = 2 := by
    have h := isUniform_signlessLapSpectralRadius_eq H hu2 heE
    rw [hQ] at h; push_cast at h; linarith
  exact ⟨hu2, her, hmin, hmax, hQ, hL⟩

/-- Concrete witness on `exampleFigureOne`: the `5`-vertex `3`-uniform simple connected hypergraph
attains equality in the line-multigraph spectral-radius bounds while exhibiting strict
inequalities `5 < signlessLapSpectralRadius exampleFigureOne < 6` in the edge-degree-sum bounds
because it is not edge-regular (`minEdgeDegreeSum = 5`, `maxEdgeDegreeSum = 6`). -/
theorem exampleFigureOne_signlessLap_spec :
    let _ : Fintype V(exampleFigureOne) := Fintype.ofFinite V(exampleFigureOne)
    let _ : Fintype E(exampleFigureOne) := Fintype.ofFinite E(exampleFigureOne)
    let _ : Fintype (Graph.vertexSet (lineMultigraph exampleFigureOne)) :=
      Fintype.ofFinite (Graph.vertexSet (lineMultigraph exampleFigureOne))
    minEdgeDegreeSum exampleFigureOne = 5 ∧
      maxEdgeDegreeSum exampleFigureOne = 6 ∧
      ¬ IsEdgeRegular exampleFigureOne ∧
      signlessLapSpectralRadius exampleFigureOne - 3 =
        graphAdjSpectralRadius (lineMultigraph exampleFigureOne) ∧
      (5 : ℝ) < signlessLapSpectralRadius exampleFigureOne ∧
      signlessLapSpectralRadius exampleFigureOne < 6 := by
  dsimp only
  let _ : Fintype V(exampleFigureOne) := Fintype.ofFinite V(exampleFigureOne)
  let _ : Fintype E(exampleFigureOne) := Fintype.ofFinite E(exampleFigureOne)
  let _ : Fintype (Graph.vertexSet (lineMultigraph exampleFigureOne)) :=
    Fintype.ofFinite (Graph.vertexSet (lineMultigraph exampleFigureOne))
  obtain ⟨hsimp, hconn, -, -, hmaxR, hcoR, hm23, hm12, hm13⟩ := exampleFigureOne_spec
  let e₁ : Set (Fin 5) := {0, 1, 2}
  let e₂ : Set (Fin 5) := {0, 3, 4}
  let e₃ : Set (Fin 5) := {2, 3, 4}
  have heE_eq : E(exampleFigureOne) = {e₁, e₂, e₃} := exampleFigureOne_edgeSet
  have he₁ : e₁ ∈ E(exampleFigureOne) := by simp [heE_eq]
  have he₂ : e₂ ∈ E(exampleFigureOne) := by simp [heE_eq]
  have he₃ : e₃ ∈ E(exampleFigureOne) := by simp [heE_eq]
  have heE : E(exampleFigureOne).Nonempty := ⟨e₁, he₁⟩
  have hne : exampleFigureOne.HasNonemptyEdges := hsimp.hasNonemptyEdges
  have hu3 : exampleFigureOne.IsUniform 3 :=
    (Hypergraph.isUniform_def _ 3).mpr fun e he ↦ ⟨Set.toFinite _, le_antisymm
      ((exampleFigureOne.le_maxRank_of_mem (Set.toFinite _) he).trans_eq hmaxR)
      (hcoR ▸ coRank_le_ncard he)⟩
  have hne12 : e₁ ≠ e₂ := fun h ↦ by have := Set.ext_iff.mp h 1; simp [e₁, e₂] at this
  have hne13 : e₁ ≠ e₃ := fun h ↦ by have := Set.ext_iff.mp h 0; simp [e₁, e₃] at this
  have hne23 : e₂ ≠ e₃ := fun h ↦ by have := Set.ext_iff.mp h 0; simp [e₂, e₃] at this
  have hVfin : V(exampleFigureOne).Finite := Set.toFinite _
  let _ : Finite (Graph.edgeSet (lineMultigraph exampleFigureOne)) :=
    Set.finite_coe_iff.mpr (finite_edgeSet_lineMultigraph hVfin)
  let G := lineMultigraph exampleFigureOne
  have hVG : (Finset.univ : Finset (Graph.vertexSet G)) =
      {⟨e₁, he₁⟩, ⟨e₂, he₂⟩, ⟨e₃, he₃⟩} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (by rwa [lineMultigraph_vertexSet, heE_eq, Set.mem_insert_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he : e = e₁ ∨ e = e₂ ∨ e = e₃) with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hdegG : ∀ u : Graph.vertexSet G,
      graphDegree G u.1 = graphEdgeMultiplicity G u.1 e₁ + graphEdgeMultiplicity G u.1 e₂ +
        graphEdgeMultiplicity G u.1 e₃ := fun u ↦ by
    have hnot1 : (⟨e₁, he₁⟩ : Graph.vertexSet G) ∉ ({⟨e₂, he₂⟩, ⟨e₃, he₃⟩} : Finset _) :=
      fun h ↦ (Finset.mem_insert.mp h).elim (fun h1 ↦ hne12 (Subtype.mk.inj h1))
        (fun h2 ↦ hne13 (Subtype.mk.inj (Finset.mem_singleton.mp h2)))
    have hnot2 : (⟨e₂, he₂⟩ : Graph.vertexSet G) ∉ ({⟨e₃, he₃⟩} : Finset _) :=
      fun h ↦ hne23 (Subtype.mk.inj (Finset.mem_singleton.mp h))
    rw [degree_eq_sum_edgeMultiplicity G u, hVG, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      Finset.sum_singleton, add_assoc]
  have hsum1 : edgeDegreeSum exampleFigureOne e₁ = 5 := by
    rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hVfin he₁, hu3.ncard_eq he₁,
      hdegG ⟨e₁, he₁⟩, lineMultigraph_edgeMultiplicity_self, hm12, hm13]
  have hsum2 : edgeDegreeSum exampleFigureOne e₂ = 6 := by
    rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hVfin he₂, hu3.ncard_eq he₂,
      hdegG ⟨e₂, he₂⟩, graphEdgeMultiplicity_symm G e₂ e₁, hm12,
      lineMultigraph_edgeMultiplicity_self, hm23]
  have hsum3 : edgeDegreeSum exampleFigureOne e₃ = 6 := by
    rw [← degree_lineMultigraph_add_ncard_eq_edgeDegreeSum hVfin he₃, hu3.ncard_eq he₃,
      hdegG ⟨e₃, he₃⟩, graphEdgeMultiplicity_symm G e₃ e₁, hm13,
      graphEdgeMultiplicity_symm G e₃ e₂, hm23, lineMultigraph_edgeMultiplicity_self]
  have hmin : minEdgeDegreeSum exampleFigureOne = 5 := le_antisymm
    ((minEdgeDegreeSum_le he₁).trans_eq hsum1) (le_minEdgeDegreeSum_of_forall heE fun e he ↦ by
      rw [heE_eq] at he; rcases he with rfl | rfl | rfl <;> omega)
  have hmax : maxEdgeDegreeSum exampleFigureOne = 6 := le_antisymm
    (maxEdgeDegreeSum_le_of_forall fun e he ↦ by
      rw [heE_eq] at he; rcases he with rfl | rfl | rfl <;> omega)
    (hsum2 ▸ le_maxEdgeDegreeSum (Set.toFinite _) he₂)
  have hnot_er : ¬ IsEdgeRegular exampleFigureOne := by
    rw [isEdgeRegular_iff_minEdgeDegreeSum_eq_maxEdgeDegreeSum (Set.toFinite _), hmin, hmax]
    omega
  have heq_line : signlessLapSpectralRadius exampleFigureOne - 3 =
      graphAdjSpectralRadius (lineMultigraph exampleFigureOne) := by
    have h := isUniform_signlessLapSpectralRadius_eq exampleFigureOne hu3 heE
    push_cast at h; linarith
  have hlo := minEdgeDegreeSum_sub_le_signlessLapSpectralRadius exampleFigureOne heE
  have hhi := signlessLapSpectralRadius_le_maxEdgeDegreeSum_add exampleFigureOne heE
  have hne_lo : (minEdgeDegreeSum exampleFigureOne : ℝ) -
      ((exampleFigureOne.maxRank : ℝ) - (coRank exampleFigureOne : ℝ)) ≠
      signlessLapSpectralRadius exampleFigureOne := fun heq ↦
    hnot_er ((minEdgeDegreeSum_sub_eq_signlessLapSpectralRadius_iff exampleFigureOne
      hconn heE hne).mp heq).2
  have hne_hi : signlessLapSpectralRadius exampleFigureOne ≠
      (maxEdgeDegreeSum exampleFigureOne : ℝ) +
        ((exampleFigureOne.maxRank : ℝ) - (coRank exampleFigureOne : ℝ)) := fun heq ↦
    hnot_er ((signlessLapSpectralRadius_eq_maxEdgeDegreeSum_add_iff exampleFigureOne
      hconn heE hne).mp heq).2
  rw [hmin, hmaxR, hcoR, sub_self, sub_zero] at hlo hne_lo
  rw [hmax, hmaxR, hcoR, sub_self, add_zero] at hhi hne_hi
  exact ⟨hmin, hmax, hnot_er, heq_line,
    lt_of_le_of_ne (by exact_mod_cast hlo) (by exact_mod_cast hne_lo),
    lt_of_le_of_ne (by exact_mod_cast hhi) (by exact_mod_cast hne_hi)⟩

end EdgeDegreeSumBounds

end Papers.arxiv_2601_09174
