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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Papers.arxiv_2601_09174.MultigraphAdj

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Radius, Perron–Frobenius Positivity, and Degree Bounds of Multigraphs

This module develops the real adjacency spectral radius (`graphAdjSpectralRadius`) of finite
multigraphs on `Graph α β`, establishes Perron–Frobenius irreducibility and strict positivity on
connected finite multigraphs, proves the Stevanović degree bounds
`δ(G) ≤ d(G) ≤ ρ(A(G)) ≤ Δ(G)` for finite loopless multigraphs together with their regularity
equality characterizations when `G` is connected, and provides concrete `[Nontrivial]` witnesses on
the `2`-regular banana multigraph and the non-regular path graph `P₃`, all strictly inside
`namespace Papers.arxiv_2601_09174` under standard Lean axioms.

## Main declarations

* **Adjacency spectral radius and Perron–Frobenius theory**: `graphAdjSpectralRadius`,
  `graphAdjSpectralRadius_def`, `graphAdjSpectralRadius_congr`, `graphAdjSpectralRadius_nonneg`,
  `graphAdjSpectralRadius_isEmpty`, `graphAdjSpectralRadius_eq_maxEigenvalue`,
  `graphAdjSpectralRadius_dotProduct_mulVec_le`,
  `le_graphAdjSpectralRadius_of_dotProduct_mulVec`,
  `exists_unit_nonneg_eigenvector_graphAdjSpectralRadius`, `isoGraph_adjSpectralRadius_eq`,
  `connected_isIrreducible_graphAdjMatrix`, `connected_pos_of_graphAdjMatrix_mulVec_eq_smul`,
  `connected_eq_graphAdjSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `connected_exists_pos_unit_eigenvector_graphAdjSpectralRadius`.
* **Degree bounds, equality characterizations, and witnesses**:
  `graphAvgDegree_le_graphAdjSpectralRadius`, `graphMinDegree_le_graphAdjSpectralRadius`,
  `graphAdjSpectralRadius_le_graphMaxDegree`, `isRegularOfDegree_graphAdjSpectralRadius_eq`,
  `connected_minDegree_eq_graphAdjSpectralRadius_iff_isRegular`,
  `connected_graphAdjSpectralRadius_eq_maxDegree_iff_isRegular`,
  `connected_minDegree_eq_or_maxDegree_eq_graphAdjSpectralRadius_iff`,
  `banana_fin_two_regular_adjSpectralRadius_eq`,
  `ofSimpleGraph_pathGraph_three_adjSpectralRadius`.

## Source correspondence

Corresponds to `Line_Arxiv.tex` (`arXiv:2601.09174v2`):
* Section 5 (, line 536) and `\eqref{eq:multigraph-refined}`
  (lines 582–596): `graphAdjSpectralRadius`, Perron–Frobenius irreducibility on connected
  multigraphs, degree bounds `δ(G) ≤ d(G) ≤ ρ(A(G)) ≤ Δ(G)`, and connectedness equality
  characterizations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_09174

open Set
open scoped Graph Matrix

/-! ### 1. Adjacency Spectral Radius and Perron–Frobenius Irreducibility -/

section SpectralRadius

variable {α β α' β' : Type*}

/-- The real adjacency spectral radius `ρ(A(G))` of a finite-vertex multigraph `G`. -/
noncomputable def graphAdjSpectralRadius (G : Graph α β) [Fintype V(G)] : ℝ :=
  realSpectralRadius (graphAdjMatrix G ℝ)

/-- Definitional unfolding of `graphAdjSpectralRadius`. -/
lemma graphAdjSpectralRadius_def (G : Graph α β) [Fintype V(G)] :
    graphAdjSpectralRadius G = realSpectralRadius (graphAdjMatrix G ℝ) := (rfl)

/-- `graphAdjSpectralRadius` is independent of the choice of `Fintype V(G)` instance. -/
theorem graphAdjSpectralRadius_congr (G : Graph α β) (f₁ f₂ : Fintype V(G)) :
    @graphAdjSpectralRadius α β G f₁ = @graphAdjSpectralRadius α β G f₂ := by
  have hf : f₁ = f₂ := Subsingleton.elim _ _
  subst hf
  rfl

/-- Nonnegativity of `graphAdjSpectralRadius`. -/
theorem graphAdjSpectralRadius_nonneg (G : Graph α β) [Fintype V(G)] :
    0 ≤ graphAdjSpectralRadius G :=
  realSpectralRadius_nonneg (graphAdjMatrix G ℝ)

/-- On an empty vertex set, the adjacency spectral radius of a multigraph is `0`. -/
@[simp]
theorem graphAdjSpectralRadius_isEmpty (G : Graph α β) [Fintype V(G)] [IsEmpty V(G)] :
    graphAdjSpectralRadius G = 0 :=
  realSpectralRadius_isEmpty (graphAdjMatrix G ℝ)

/-- On a nonempty finite multigraph, `graphAdjSpectralRadius G` equals the largest eigenvalue of
`graphAdjMatrix G ℝ`. -/
theorem graphAdjSpectralRadius_eq_maxEigenvalue (G : Graph α β) [Fintype V(G)]
    [Nonempty V(G)] :
    graphAdjSpectralRadius G = (isSymm_graphAdjMatrix G ℝ).maxEigenvalue :=
  realSpectralRadius_eq_maxEigenvalue_of_nonneg (isSymm_graphAdjMatrix G ℝ)
    (graphAdjMatrix_nonneg G)

/-- Rayleigh upper bound for `graphAdjSpectralRadius`:
`c ⬝ᵥ (graphAdjMatrix G ℝ *ᵥ c) ≤ graphAdjSpectralRadius G * (c ⬝ᵥ c)` for every
`c : V(G) → ℝ`. -/
theorem graphAdjSpectralRadius_dotProduct_mulVec_le (G : Graph α β) [Fintype V(G)]
    (c : V(G) → ℝ) :
    c ⬝ᵥ (graphAdjMatrix G ℝ *ᵥ c) ≤ graphAdjSpectralRadius G * (c ⬝ᵥ c) := by
  rcases isEmpty_or_nonempty V(G) with hV | hV
  · simp
  · rw [graphAdjSpectralRadius_eq_maxEigenvalue]
    exact (isSymm_graphAdjMatrix G ℝ).dotProduct_mulVec_le_maxEigenvalue_mul c

private lemma dotProduct_self_pos_of_ne_zero {n : Type*} [Fintype n] {v : n → ℝ}
    (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
    ⟨u, Finset.mem_univ u, mul_self_pos.mpr hu⟩

/-- Rayleigh lower bound for `graphAdjSpectralRadius`: if `c ≠ 0` and
`r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (graphAdjMatrix G ℝ *ᵥ c)`, then `r ≤ graphAdjSpectralRadius G`. -/
theorem le_graphAdjSpectralRadius_of_dotProduct_mulVec (G : Graph α β) [Fintype V(G)]
    {c : V(G) → ℝ} (hc : c ≠ 0) {r : ℝ}
    (hrc : r * (c ⬝ᵥ c) ≤ c ⬝ᵥ (graphAdjMatrix G ℝ *ᵥ c)) :
    r ≤ graphAdjSpectralRadius G := by
  have hc_pos : 0 < c ⬝ᵥ c := dotProduct_self_pos_of_ne_zero hc
  exact le_of_mul_le_mul_right (hrc.trans (graphAdjSpectralRadius_dotProduct_mulVec_le G c)) hc_pos

/-- Every nonempty finite multigraph admits a nonnegative unit eigenvector for
`graphAdjSpectralRadius G`. -/
theorem exists_unit_nonneg_eigenvector_graphAdjSpectralRadius (G : Graph α β) [Fintype V(G)]
    [Nonempty V(G)] :
    ∃ v : V(G) → ℝ, (∀ u, 0 ≤ v u) ∧ v ⬝ᵥ v = 1 ∧
      graphAdjMatrix G ℝ *ᵥ v = graphAdjSpectralRadius G • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (graphAdjMatrix_nonneg G)
  have hr_eq : graphAdjSpectralRadius G = r := by
    rw [graphAdjSpectralRadius_def, realSpectralRadius_def, hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne_zero hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_nonneg : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨s • w, fun u ↦ mul_nonneg hs_nonneg (hw0 u), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]

private theorem isoGraph_adjSpectralRadius_le {G : Graph α β} {H : Graph α' β'}
    [Fintype V(G)] [Fintype V(H)] (Φ : G.Iso H) :
    graphAdjSpectralRadius G ≤ graphAdjSpectralRadius H := by
  rcases isEmpty_or_nonempty V(G) with hV | hV
  · rw [graphAdjSpectralRadius_isEmpty]
    exact graphAdjSpectralRadius_nonneg H
  · obtain ⟨v, -, hv1, heig⟩ := exists_unit_nonneg_eigenvector_graphAdjSpectralRadius G
    let w : V(H) → ℝ := fun y ↦ v (Φ.vertexEquiv.symm y)
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hv0 : v = 0 := funext fun x ↦ by
        simpa [w] using congrFun hw0 (Φ.vertexEquiv x)
      simp [hv0] at hv1
    have hHw : graphAdjMatrix H ℝ *ᵥ w = graphAdjSpectralRadius G • w := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, w]
      calc
        ∑ z : V(H), graphAdjMatrix H ℝ y z * v (Φ.vertexEquiv.symm z)
            = ∑ x : V(G), graphAdjMatrix H ℝ (Φ.vertexEquiv (Φ.vertexEquiv.symm y))
                (Φ.vertexEquiv x) * v x :=
          Fintype.sum_equiv Φ.vertexEquiv.symm _ _ fun z ↦ by simp
        _ = ∑ x : V(G), graphAdjMatrix G ℝ (Φ.vertexEquiv.symm y) x * v x := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have h := congrFun (congrFun (isoGraph_adjMatrix_reindex Φ ℝ) (Φ.vertexEquiv.symm y)) x
          simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm] at h
          rw [h]
        _ = (graphAdjMatrix G ℝ *ᵥ v) (Φ.vertexEquiv.symm y) := rfl
        _ = graphAdjSpectralRadius G * v (Φ.vertexEquiv.symm y) := by
          rw [heig, Pi.smul_apply, smul_eq_mul]
    exact (le_abs_self (graphAdjSpectralRadius G)).trans
      (abs_le_realSpectralRadius_of_mulVec_eq_smul hw_ne hHw)

/-- Isomorphic finite multigraphs have equal adjacency spectral radii. -/
theorem isoGraph_adjSpectralRadius_eq (G : Graph α β) (H : Graph α' β')
    [Fintype V(G)] [Fintype V(H)] (Φ : G.Iso H) :
    graphAdjSpectralRadius G = graphAdjSpectralRadius H :=
  le_antisymm (isoGraph_adjSpectralRadius_le Φ) (isoGraph_adjSpectralRadius_le Φ.symm)

private theorem graphAdjMatrix_pos_of_toSimpleGraph_adj {G : Graph α β} [Finite E(G)]
    {u v : V(G)} (hadj : G.toSimpleGraph.Adj u v) :
    (0 : ℝ) < graphAdjMatrix G ℝ u v := by
  have hne : u ≠ v := G.toSimpleGraph.ne_of_adj hadj
  obtain ⟨e, he⟩ := (G.toSimpleGraph_adj u v).mp hadj |>.2
  have hfin : (graphLinkEdgeSet G u.1 v.1).Finite :=
    finite_graphLinkEdgeSet G u.1 v.1
  have hpos : 0 < graphEdgeMultiplicity G u.1 v.1 := by
    rw [graphEdgeMultiplicity_def, Set.ncard_pos hfin]
    exact ⟨e, mem_graphLinkEdgeSet_iff.mpr he⟩
  rw [graphAdjMatrix_apply_of_ne G ℝ hne]
  exact Nat.cast_pos.mpr hpos

private noncomputable def simpleWalkToAdjQuiverPath {G : Graph α β} [Finite E(G)] :
    ∀ {u v : V(G)},
      G.toSimpleGraph.Walk u v → @Quiver.Path V(G) (graphAdjMatrix G ℝ).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V(G) (graphAdjMatrix G ℝ).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V(G) := (graphAdjMatrix G ℝ).toQuiver
    have hpos : (0 : ℝ) < graphAdjMatrix G ℝ _ _ :=
      graphAdjMatrix_pos_of_toSimpleGraph_adj hadj
    (Quiver.Hom.toPath (PLift.up hpos)).comp (simpleWalkToAdjQuiverPath w)

private lemma simpleWalkToAdjQuiverPath_length {G : Graph α β} [Finite E(G)] :
    ∀ {u v : V(G)} (w : G.toSimpleGraph.Walk u v),
      @Quiver.Path.length V(G) (graphAdjMatrix G ℝ).toQuiver _ _
        (simpleWalkToAdjQuiverPath w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V(G) := (graphAdjMatrix G ℝ).toQuiver
    dsimp only [simpleWalkToAdjQuiverPath]
    rw [@Quiver.Path.length_comp V(G) (graphAdjMatrix G ℝ).toQuiver,
      @Quiver.Path.length_toPath V(G) (graphAdjMatrix G ℝ).toQuiver,
      simpleWalkToAdjQuiverPath_length w, SimpleGraph.Walk.length_cons, Nat.add_comm]

/-- For a connected multigraph on a nontrivial vertex type with finitely many edges,
`graphAdjMatrix G ℝ` is an irreducible nonnegative matrix. -/
theorem connected_isIrreducible_graphAdjMatrix {G : Graph α β} [Nontrivial V(G)] [Finite E(G)]
    (hG : G.Connected) : (graphAdjMatrix G ℝ).IsIrreducible := by
  refine ⟨graphAdjMatrix_nonneg G, fun u v ↦ ?_⟩
  have hSG : G.toSimpleGraph.Connected := Graph.connected_iff_toSimpleGraph_connected.mp hG
  obtain ⟨k, hku⟩ := exists_ne u
  obtain ⟨w₁⟩ := hSG u k
  obtain ⟨w₂⟩ := hSG k v
  have hw₁_pos : 0 < w₁.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hlen
    exact hku.symm (SimpleGraph.Walk.eq_of_length_eq_zero hlen)
  let w : G.toSimpleGraph.Walk u v := w₁.append w₂
  refine ⟨simpleWalkToAdjQuiverPath w, ?_⟩
  rw [simpleWalkToAdjQuiverPath_length w, SimpleGraph.Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- Every nonzero nonnegative eigenvector of the adjacency matrix of a connected finite multigraph
has strictly positive entries. -/
theorem connected_pos_of_graphAdjMatrix_mulVec_eq_smul (G : Graph α β) [Fintype V(G)] [Finite E(G)]
    (hG : G.Connected) {w : V(G) → ℝ} (hw : ∀ u, 0 ≤ w u) (hw0 : w ≠ 0) {r : ℝ}
    (heig : graphAdjMatrix G ℝ *ᵥ w = r • w) (u : V(G)) : 0 < w u := by
  rcases subsingleton_or_nontrivial V(G) with hsub | hnt
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hw0
    have hwv : 0 < w v := (hw v).lt_of_ne' hv
    exact Subsingleton.elim u v ▸ hwv
  · exact (connected_isIrreducible_graphAdjMatrix hG).pos_of_mulVec_eq_smul hw hw0 heig u

/-- Every nonzero nonnegative eigenvector of the adjacency matrix of a connected finite multigraph
corresponds to the eigenvalue `graphAdjSpectralRadius G`. -/
theorem connected_eq_graphAdjSpectralRadius_of_nonneg_mulVec_eq_smul (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hG : G.Connected) {w : V(G) → ℝ} (hw : ∀ u, 0 ≤ w u)
    (hw0 : w ≠ 0) {r : ℝ} (heig : graphAdjMatrix G ℝ *ᵥ w = r • w) :
    r = graphAdjSpectralRadius G := by
  have : Nonempty V(G) := Set.nonempty_coe_sort.mpr hG.nonempty
  have hw_pos : ∀ u, 0 < w u := connected_pos_of_graphAdjMatrix_mulVec_eq_smul G hG hw hw0 heig
  exact (realSpectralRadius_eq_of_mulVec_eq_smul (graphAdjMatrix_nonneg G)
    hw_pos heig).symm

/-- Every connected finite multigraph admits a strictly positive unit eigenvector for
`graphAdjSpectralRadius G`. -/
theorem connected_exists_pos_unit_eigenvector_graphAdjSpectralRadius (G : Graph α β)
    [Fintype V(G)] [Finite E(G)] (hG : G.Connected) :
    ∃ v : V(G) → ℝ, (∀ u, 0 < v u) ∧ v ⬝ᵥ v = 1 ∧
      graphAdjMatrix G ℝ *ᵥ v = graphAdjSpectralRadius G • v := by
  have : Nonempty V(G) := Set.nonempty_coe_sort.mpr hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := exists_unit_nonneg_eigenvector_graphAdjSpectralRadius G
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  exact ⟨v, connected_pos_of_graphAdjMatrix_mulVec_eq_smul G hG hv_nn hv_ne heig, hv1, heig⟩

end SpectralRadius

/-! ### 2. Stevanović Degree Bounds and Connected Equality Characterizations -/

section DegreeBounds

variable {α β : Type*}

/-- **Average-degree lower bound** on the adjacency spectral radius of a finite loopless multigraph:
`graphAvgDegree G ≤ graphAdjSpectralRadius G`. -/
theorem graphAvgDegree_le_graphAdjSpectralRadius (G : Graph α β) [Fintype V(G)] [G.Loopless]
    [Finite E(G)] : graphAvgDegree G ≤ graphAdjSpectralRadius G := by
  rcases isEmpty_or_nonempty V(G) with hV | hV
  · have hemp : V(G) = ∅ := Set.isEmpty_coe_sort.mp hV
    simp [graphAvgDegree_def, hemp]
  · let ones : V(G) → ℝ := fun _ ↦ 1
    obtain ⟨u₀⟩ := hV
    have hne : ones ≠ 0 := Function.ne_iff.mpr ⟨u₀, one_ne_zero⟩
    refine le_graphAdjSpectralRadius_of_dotProduct_mulVec G hne ?_
    have hdot : ones ⬝ᵥ ones = (Fintype.card V(G) : ℝ) := by
      simp [ones, dotProduct]
    have hray : ones ⬝ᵥ (graphAdjMatrix G ℝ *ᵥ ones) = ∑ u : V(G), (graphDegree G u.1 : ℝ) := by
      simp only [dotProduct, ones, one_mul]
      exact Finset.sum_congr rfl fun u _ ↦ graphAdjMatrix_mulVec_one_apply G ℝ u
    rw [hdot, hray, mul_comm, card_mul_graphAvgDegree_eq_sum G]

/-- **Minimum-degree lower bound** on the adjacency spectral radius of a finite loopless multigraph:
`graphMinDegree G ≤ graphAdjSpectralRadius G`. -/
theorem graphMinDegree_le_graphAdjSpectralRadius (G : Graph α β) [Fintype V(G)] [G.Loopless]
    [Finite E(G)] : (graphMinDegree G : ℝ) ≤ graphAdjSpectralRadius G :=
  (graphMinDegree_le_graphAvgDegree (Set.toFinite V(G))).trans
    (graphAvgDegree_le_graphAdjSpectralRadius G)

/-- **Maximum-degree upper bound** on the adjacency spectral radius of a finite loopless multigraph:
`graphAdjSpectralRadius G ≤ graphMaxDegree G`. -/
theorem graphAdjSpectralRadius_le_graphMaxDegree (G : Graph α β) [Fintype V(G)] [G.Loopless]
    [Finite E(G)] : graphAdjSpectralRadius G ≤ (graphMaxDegree G : ℝ) := by
  rcases isEmpty_or_nonempty V(G) with hV | hV
  · rw [graphAdjSpectralRadius_isEmpty]; exact Nat.cast_nonneg _
  · obtain ⟨v, hv_nn, hv1, heig⟩ := exists_unit_nonneg_eigenvector_graphAdjSpectralRadius G
    obtain ⟨u₀, -, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hu₀_pos : 0 < v u₀ := by
      by_contra hle; push Not at hle
      have hv0 : v = 0 := funext fun w ↦
        le_antisymm ((hmax w (Finset.mem_univ w)).trans hle) (hv_nn w)
      simp [hv0] at hv1
    have hrow := congrFun heig u₀
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
    have hbound : graphAdjSpectralRadius G * v u₀ ≤ (graphMaxDegree G : ℝ) * v u₀ := by
      calc
        graphAdjSpectralRadius G * v u₀
            = ∑ w : V(G), graphAdjMatrix G ℝ u₀ w * v w := hrow.symm
        _ ≤ ∑ w : V(G), graphAdjMatrix G ℝ u₀ w * v u₀ :=
          Finset.sum_le_sum fun w _ ↦
            mul_le_mul_of_nonneg_left (hmax w (Finset.mem_univ w)) (graphAdjMatrix_nonneg G u₀ w)
        _ = (∑ w : V(G), graphAdjMatrix G ℝ u₀ w) * v u₀ := (Finset.sum_mul _ _ _).symm
        _ = (graphDegree G u₀.1 : ℝ) * v u₀ := by
          have h1 := graphAdjMatrix_mulVec_one_apply G ℝ u₀
          simp only [Matrix.mulVec, dotProduct, mul_one] at h1
          rw [h1]
        _ ≤ (graphMaxDegree G : ℝ) * v u₀ :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (degree_le_graphMaxDegree (Set.toFinite V(G)) u₀.2)) hu₀_pos.le
    exact le_of_mul_le_mul_right hbound hu₀_pos

/-- A `d`-regular finite loopless multigraph on a nonempty vertex set has adjacency spectral
radius `d`. -/
theorem isRegularOfDegree_graphAdjSpectralRadius_eq (G : Graph α β) [Fintype V(G)]
    [Nonempty V(G)] [G.Loopless] [Finite E(G)] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    graphAdjSpectralRadius G = d := by
  have hV : V(G).Finite := Set.toFinite V(G)
  have hE : E(G).Finite := Set.finite_coe_iff.mp inferInstance
  have hne : V(G).Nonempty := Set.nonempty_coe_sort.mp inferInstance
  have h1 := graphMinDegree_le_graphAdjSpectralRadius G
  have h2 := graphAdjSpectralRadius_le_graphMaxDegree G
  rw [isRegularOfDegree_minDegree_eq hE hne hreg] at h1
  rw [isRegularOfDegree_maxDegree_eq hV hE hne hreg] at h2
  linarith

/-- For a connected finite loopless multigraph, `graphMinDegree G = graphAdjSpectralRadius G` if
and only if `IsRegularGraph G`. -/
theorem connected_minDegree_eq_graphAdjSpectralRadius_iff_isRegular (G : Graph α β)
    [Fintype V(G)] [G.Loopless] [Finite E(G)] (hG : G.Connected) :
    (graphMinDegree G : ℝ) = graphAdjSpectralRadius G ↔ IsRegularGraph G := by
  have hV : V(G).Finite := Set.toFinite V(G)
  have hE : E(G).Finite := Set.finite_coe_iff.mp inferInstance
  have : Nonempty V(G) := Set.nonempty_coe_sort.mpr hG.nonempty
  rw [isRegularGraph_iff]
  constructor
  · intro heq
    have havg : graphAvgDegree G = (graphMinDegree G : ℝ) :=
      le_antisymm (heq ▸ graphAvgDegree_le_graphAdjSpectralRadius G)
        (graphMinDegree_le_graphAvgDegree hV)
    have hsum : ∑ u : V(G), ((graphDegree G u.1 : ℝ) - (graphMinDegree G : ℝ)) = 0 := by
      rw [Finset.sum_sub_distrib, ← card_mul_graphAvgDegree_eq_sum G, havg, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, sub_self]
    have hzero : ∀ u ∈ (Finset.univ : Finset V(G)),
        (graphDegree G u.1 : ℝ) - (graphMinDegree G : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        sub_nonneg.mpr (Nat.cast_le.mpr (graphMinDegree_le_degree u.2))).mp hsum
    refine ⟨graphMinDegree G,
      (isRegularOfDegree_iff_forall_degree_eq hE (graphMinDegree G)).mpr fun u hu ↦ ?_⟩
    have hu' := hzero ⟨u, hu⟩ (Finset.mem_univ _)
    exact Nat.cast_injective (sub_eq_zero.mp hu')
  · rintro ⟨d, hd⟩
    rw [isRegularOfDegree_minDegree_eq hE hG.nonempty hd,
      isRegularOfDegree_graphAdjSpectralRadius_eq G hd]

/-- For a connected finite loopless multigraph, `graphAdjSpectralRadius G = graphMaxDegree G` if
and only if `IsRegularGraph G`. -/
theorem connected_graphAdjSpectralRadius_eq_maxDegree_iff_isRegular (G : Graph α β)
    [Fintype V(G)] [G.Loopless] [Finite E(G)] (hG : G.Connected) :
    graphAdjSpectralRadius G = (graphMaxDegree G : ℝ) ↔ IsRegularGraph G := by
  have hV : V(G).Finite := Set.toFinite V(G)
  have hE : E(G).Finite := Set.finite_coe_iff.mp inferInstance
  have : Nonempty V(G) := Set.nonempty_coe_sort.mpr hG.nonempty
  rw [isRegularGraph_iff]
  constructor
  · intro heq
    obtain ⟨v, hv_pos, -, heig⟩ := connected_exists_pos_unit_eigenvector_graphAdjSpectralRadius G hG
    rw [heq] at heig
    let ones : V(G) → ℝ := fun _ ↦ 1
    have hdot : ∑ u : V(G), v u * ((graphMaxDegree G : ℝ) - (graphDegree G u.1 : ℝ)) = 0 := by
      have hsub : v ⬝ᵥ ((graphMaxDegree G : ℝ) • ones - graphAdjMatrix G ℝ *ᵥ ones) =
          ∑ u : V(G), v u * ((graphMaxDegree G : ℝ) - (graphDegree G u.1 : ℝ)) := by
        simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ones, mul_one]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [graphAdjMatrix_mulVec_one_apply G ℝ u]
      rw [← hsub, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        (isSymm_graphAdjMatrix G ℝ).dotProduct_mulVec_comm, heig, dotProduct_smul, smul_eq_mul,
        dotProduct_comm ones v, sub_self]
    have hzero : ∀ u ∈ (Finset.univ : Finset V(G)),
        v u * ((graphMaxDegree G : ℝ) - (graphDegree G u.1 : ℝ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦ mul_nonneg (hv_pos u).le
        (sub_nonneg.mpr (Nat.cast_le.mpr (degree_le_graphMaxDegree hV u.2)))).mp hdot
    refine ⟨graphMaxDegree G,
      (isRegularOfDegree_iff_forall_degree_eq hE (graphMaxDegree G)).mpr fun u hu ↦ ?_⟩
    have hu' := (mul_eq_zero.mp (hzero ⟨u, hu⟩ (Finset.mem_univ _))).resolve_left
      (hv_pos ⟨u, hu⟩).ne'
    exact (Nat.cast_injective (sub_eq_zero.mp hu')).symm
  · rintro ⟨d, hd⟩
    rw [isRegularOfDegree_graphAdjSpectralRadius_eq G hd,
      isRegularOfDegree_maxDegree_eq hV hE hG.nonempty hd]

/-- For a connected finite loopless multigraph, either `graphMinDegree G = graphAdjSpectralRadius G`
or `graphAdjSpectralRadius G = graphMaxDegree G` holds if and only if `IsRegularGraph G`. -/
theorem connected_minDegree_eq_or_maxDegree_eq_graphAdjSpectralRadius_iff (G : Graph α β)
    [Fintype V(G)] [G.Loopless] [Finite E(G)] (hG : G.Connected) :
    ((graphMinDegree G : ℝ) = graphAdjSpectralRadius G ∨
        graphAdjSpectralRadius G = (graphMaxDegree G : ℝ)) ↔
      IsRegularGraph G := by
  rw [connected_minDegree_eq_graphAdjSpectralRadius_iff_isRegular G hG,
    connected_graphAdjSpectralRadius_eq_maxDegree_iff_isRegular G hG, or_self]

end DegreeBounds

/-! ### 3. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private theorem graphAdjMatrix_ofSimpleGraph {α : Type*} (H : SimpleGraph α) (R : Type*)
    [Semiring R] [DecidableRel H.Adj] (u v : V(Graph.ofSimpleGraph H)) :
    graphAdjMatrix (Graph.ofSimpleGraph H) R u v = if H.Adj u.1 v.1 then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp
  · rw [graphAdjMatrix_apply_of_ne _ R huv]
    by_cases hadj : H.Adj u.1 v.1
    · have hlink : graphLinkEdgeSet (Graph.ofSimpleGraph H) u.1 v.1 = {s(u.1, v.1)} := by
        ext e
        simp only [mem_graphLinkEdgeSet_iff, Graph.ofSimpleGraph_isLink, mem_singleton_iff]
        exact ⟨fun ⟨he, _⟩ ↦ he, fun he ↦ ⟨he, by simpa [he] using hadj⟩⟩
      rw [graphEdgeMultiplicity_def, hlink, Set.ncard_singleton, Nat.cast_one]
      simp [hadj]
    · have hlink : graphLinkEdgeSet (Graph.ofSimpleGraph H) u.1 v.1 = ∅ := by
        ext e
        simp only [mem_graphLinkEdgeSet_iff, Graph.ofSimpleGraph_isLink, mem_empty_iff_false,
          iff_false, not_and]
        intro he hmem
        exact hadj (by simpa [he] using hmem)
      rw [graphEdgeMultiplicity_def, hlink, Set.ncard_empty, Nat.cast_zero]
      simp [hadj]

/-- Positive `[Nontrivial]` witness: the `2`-edge banana multigraph on `Fin 2` is connected,
loopless, `2`-regular, and satisfies
`graphMinDegree = graphMaxDegree = graphAvgDegree = graphAdjSpectralRadius = 2`. -/
theorem banana_fin_two_regular_adjSpectralRadius_eq :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    Nontrivial V(G) ∧ G.Connected ∧ G.Loopless ∧ G.IsRegularOfDegree 2 ∧ IsRegularGraph G ∧
      graphMinDegree G = 2 ∧ graphMaxDegree G = 2 ∧ graphAvgDegree G = 2 ∧
      graphAdjSpectralRadius G = 2 := by
  dsimp only
  set G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 2))
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hnt : Nontrivial V(G) :=
    ⟨⟨⟨0, by simp [G]⟩, ⟨1, by simp [G]⟩, fun h ↦ h01 (congrArg Subtype.val h)⟩⟩
  have hconn : G.Connected := by
    rw [← Graph.componentCount_eq_one_iff]
    exact Graph.componentCount_banana Set.univ_nonempty
  have hloop : G.Loopless := ⟨fun e x hx ↦ by
    simp only [G, Graph.banana_isLoopAt] at hx
    exact h01 hx.2.2⟩
  have hE : E(G).Finite := Set.toFinite _
  have hcard : (Set.univ : Set (Fin 2)).ncard = 2 := by simp
  have hdeg0 : graphDegree G 0 = 2 := by
    dsimp only [G]
    rw [graphDegree_banana_left h01 Set.finite_univ, hcard]
  have hdeg1 : graphDegree G 1 = 2 := by
    dsimp only [G]
    rw [graphDegree_banana_right h01 Set.finite_univ, hcard]
  have hreg2 : G.IsRegularOfDegree 2 := by
    rw [isRegularOfDegree_iff_forall_degree_eq hE]
    intro v hv
    simp only [G, Graph.vertexSet_banana, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  have hVfin : V(G).Finite := Set.toFinite _
  have hne : V(G).Nonempty := hconn.nonempty
  exact ⟨hnt, hconn, hloop, hreg2, (isRegularGraph_iff G).mpr ⟨2, hreg2⟩,
    isRegularOfDegree_minDegree_eq hE hne hreg2,
    isRegularOfDegree_maxDegree_eq hVfin hE hne hreg2,
    isRegularOfDegree_avgDegree_eq hVfin hE hne hreg2,
    isRegularOfDegree_graphAdjSpectralRadius_eq G hreg2⟩

/-- Non-regular `[Nontrivial]` witness: on `P₃` (`Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)`),
the Stevanović inequalities are strict:
`graphMinDegree = 1 < graphAvgDegree = 4 / 3 < graphAdjSpectralRadius = √2 < graphMaxDegree = 2`
and `¬ IsRegularGraph`. -/
theorem ofSimpleGraph_pathGraph_three_adjSpectralRadius :
    let G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
    let _ : Fintype V(G) := Fintype.ofFinite V(G)
    Nontrivial V(G) ∧ G.Connected ∧ ¬ IsRegularGraph G ∧
      graphMinDegree G = 1 ∧ graphMaxDegree G = 2 ∧ graphAvgDegree G = 4 / 3 ∧
      graphAdjSpectralRadius G = √2 ∧
      (graphMinDegree G : ℝ) < graphAvgDegree G ∧ graphAvgDegree G < graphAdjSpectralRadius G ∧
      graphAdjSpectralRadius G < (graphMaxDegree G : ℝ) := by
  dsimp only
  set G := Graph.ofSimpleGraph (SimpleGraph.pathGraph 3)
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hnt : Nontrivial V(G) :=
    ⟨⟨⟨0, Set.mem_univ _⟩, ⟨1, Set.mem_univ _⟩, fun h ↦ by cases congrArg Subtype.val h⟩⟩
  have hconn : G.Connected := by
    rw [Graph.connected_iff_toSimpleGraph_connected]
    exact (Graph.toSimpleGraphOfSimpleGraphIso _).connected_iff.mpr
      (SimpleGraph.connected_pathGraph_add_one 2)
  have hE : E(G).Finite := Set.toFinite _
  have hV : V(G).Finite := Set.toFinite _
  have hdeg : ∀ i : Fin 3, graphDegree G i = (SimpleGraph.pathGraph 3).degree i := fun i ↦
    graphDegree_ofSimpleGraph (SimpleGraph.pathGraph 3) i
  have hdeg0 : graphDegree G 0 = 1 := by rw [hdeg]; decide
  have hdeg1 : graphDegree G 1 = 2 := by rw [hdeg]; decide
  have hdeg2 : graphDegree G 2 = 1 := by rw [hdeg]; decide
  have hnreg : ¬ IsRegularGraph G := by
    rw [isRegularGraph_iff_forall_degree_eq hE]
    intro h
    have heq := h 0 (Set.mem_univ _) 1 (Set.mem_univ _)
    omega
  have hmin : graphMinDegree G = 1 := by
    apply le_antisymm
    · rw [← hdeg0]; exact graphMinDegree_le_degree (Set.mem_univ _)
    · refine le_graphMinDegree_of_forall_le_degree hconn.nonempty fun i _ ↦ ?_
      rw [hdeg]
      fin_cases i <;> decide
  have hmax : graphMaxDegree G = 2 := by
    apply le_antisymm
    · refine graphMaxDegree_le_of_forall_degree_le fun i _ ↦ ?_
      rw [hdeg]
      fin_cases i <;> decide
    · rw [← hdeg1]; exact degree_le_graphMaxDegree hV (Set.mem_univ _)
  let eV : V(G) ≃ Fin 3 :=
    { toFun := fun v ↦ v.1
      invFun := fun i ↦ ⟨i, Set.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have havg : graphAvgDegree G = 4 / 3 := by
    rw [graphAvgDegree_eq_sum_div]
    have hsum : ∑ v : V(G), (graphDegree G v.1 : ℝ) = 4 := by
      have heq : ∑ v : V(G), (graphDegree G v.1 : ℝ) = ∑ i : Fin 3, (graphDegree G i : ℝ) :=
        Fintype.sum_equiv eV _ _ fun _ ↦ rfl
      rw [heq, Fin.sum_univ_three, hdeg0, hdeg1, hdeg2]
      norm_num
    have hcard : (Fintype.card V(G) : ℝ) = 3 := by simp [G]
    rw [hsum, hcard]
  have hrad : graphAdjSpectralRadius G = √2 := by
    let w : V(G) → ℝ := fun u ↦ if u.1 = 1 then √2 else 1
    have hw_nn : ∀ u, 0 ≤ w u := fun u ↦ by
      dsimp only [w]; split_ifs <;> positivity
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h0 := congrFun hw0 ⟨0, Set.mem_univ _⟩
      simp [w] at h0
    have heig : graphAdjMatrix G ℝ *ᵥ w = √2 • w := by
      ext ⟨u, _⟩
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ v : V(G), graphAdjMatrix G ℝ ⟨u, Set.mem_univ _⟩ v * w v =
          ∑ j : Fin 3,
            (if (SimpleGraph.pathGraph 3).Adj u j then (1 : ℝ) else 0) *
              (if j = 1 then √2 else 1) := by
        refine Fintype.sum_equiv eV _ _ fun v ↦ ?_
        rw [graphAdjMatrix_ofSimpleGraph]
        rfl
      rw [hsum, Fin.sum_univ_three]
      fin_cases u
      · simp [w, SimpleGraph.pathGraph_adj]
      · simp [w, SimpleGraph.pathGraph_adj]; norm_num
      · simp [w, SimpleGraph.pathGraph_adj]
    exact (connected_eq_graphAdjSpectralRadius_of_nonneg_mulVec_eq_smul G hconn hw_nn hw_ne
      heig).symm
  have hlt1 : (graphMinDegree G : ℝ) < graphAvgDegree G := by rw [hmin, havg]; norm_num
  have hlt2 : graphAvgDegree G < graphAdjSpectralRadius G := by
    rw [havg, hrad]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hlt3 : graphAdjSpectralRadius G < (graphMaxDegree G : ℝ) := by
    rw [hrad, hmax, Nat.cast_ofNat]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨hnt, hconn, hnreg, hmin, hmax, havg, hrad, hlt1, hlt2, hlt3⟩

end Witnesses

end Papers.arxiv_2601_09174
