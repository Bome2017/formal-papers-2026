/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, "The size of the
   spanning-tree spectrum of simple graphs", arXiv:2605.25088 (v1),
   https://arxiv.org/abs/2605.25088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25088.Continuants
public import Papers.arxiv_2605_25088.MatrixTreePrelims

/-!
# Twin-Anchor Simple Graph Family and Determinant Factorization (`arXiv:2605.25088`)

Formalizes Section 4 (`\label{sec:graph-family}` and `\label{sec:determinant}`) of Vishesh Jain's
*The Size of the Spanning-Tree Spectrum of Simple Graphs*
(`main.tex`, lines 706–984):

1. **Leaf-padding invariance (`SimpleGraph`)**:
   Reusable leaf-padding operator `SimpleGraph.padLeaves` adjoining `ℓ` pendant leaves at an anchor
   vertex `a₀`, preserving connectivity (`SimpleGraph.connected_padLeaves`) and leaving the number
   of spanning trees unchanged (`SimpleGraph.spanningTreeCount_padLeaves`).
2. **Path endpoint degrees (`SpanningTreeSpectrum`)**:
   `pathEndpointDeg` (`\delta_i^{(r)}`), endpoint and internal vertex degree evaluations, the lower
   bound `1 ≤ pathEndpointDeg r i` for `2 ≤ r` and `i < r`, and the `SimpleGraph.pathGraph` degree
   bridge `degree_pathGraph_eq_pathEndpointDeg`.
3. **Twin-anchor simple graph family and padded family (`SpanningTreeSpectrum`)**:
   Genuine vertex type `TwinAnchorVertex m q` of cardinality
   `twinAnchorVertexCount m q = 4 * m + q - 1` (for `1 ≤ m`), the simple graph
   `twinAnchorGraph q w` (`G_{\boldsymbol w}`) with explicit `DecidableRel`, entrywise `@[simp]`
   adjacency characterizations, connectivity `connected_twinAnchorGraph` for `3 ≤ m`, `1 ≤ q`, and
   `∀ i, 2 ≤ w i`, plus the padded graph `paddedTwinAnchorGraph` (`G_{\boldsymbol w}^{(n)}`)
   satisfying `\eqref{eq:padding-preserves-tau}` (`spanningTreeCount_paddedTwinAnchorGraph`) and
   `spanningTreeCount_twinAnchorGraph_mem_spectrum`.
4. **Twin-copy cofactor factorization and `\label{prop:simple-graph-determinant-factor}`**:
   Explicit cofactor blocks `twinAnchorPathMatrixA` (`A_{\boldsymbol w}`),
   `twinAnchorPathMatrixB` (`B_{\boldsymbol w}`), `twinAnchorCouplingP` (`P_{\boldsymbol w}`),
   `twinAnchorCouplingQ` (`Q_{\boldsymbol w}`), `twinAnchorAnchorMatrix` (`F_{\boldsymbol w}`),
   `twinAnchorCofactorMatrix` (`M_{\boldsymbol w}`, `\eqref{eq:reduced-laplacian-block}`),
   `twinAnchorFirstPeelMatrix`, and `twinAnchorRemainderMatrix` (`R_{\boldsymbol w}`), proving
   `\eqref{eq:after-first-peel}`, `\eqref{eq:det-factorization}`,
   `spanningTreeCount_twinAnchorGraph_eq_mul_det`, and
   `continuantDivisor_dvd_spanningTreeCount` (`D_{\boldsymbol w} \mid \tau(G_{\boldsymbol w})`).
5. **Intended-domain non-vacuity witness**:
   Concrete instantiation at `m = 3`, `q = 2`, `w = ![2, 3, 2]` (`N_{3,2} = 13`, `n = 15`),
   verifying connectivity, positivity, `continuantDivisor ![2, 3, 2] = 40`,
   `40 ∣ τ(G_{![2, 3, 2]})`, and `τ(G_{![2, 3, 2]}) ∈ SimpleGraph.spanningTreeSpectrum 15`.

## Main declarations

- **Leaf padding (`SimpleGraph`)**:
  `SimpleGraph.padLeavesAdj`, `SimpleGraph.padLeaves`, `SimpleGraph.padLeaves_def`,
  `SimpleGraph.padLeaves_adj_inl_inl`, `SimpleGraph.padLeaves_adj_inl_inr`,
  `SimpleGraph.padLeaves_adj_inr_inl`, `SimpleGraph.padLeaves_adj_inr_inr`,
  `SimpleGraph.connected_padLeaves`, `SimpleGraph.spanningTreeCount_padLeaves`.
- **Path degrees (`SpanningTreeSpectrum`)**:
  `pathEndpointDeg`, `pathEndpointDeg_def`, `pathEndpointDeg_le_two`, `pathEndpointDeg_zero`,
  `pathEndpointDeg_sub_one`, `pathEndpointDeg_of_pos_of_add_one_lt`, `one_le_pathEndpointDeg`,
  `degree_pathGraph_eq_pathEndpointDeg`.
- **Twin-anchor graph & padded family (`SpanningTreeSpectrum`)**:
  `TwinAnchorVertex`, `twinAnchorVertexEquiv`, `twinAnchorVertexCount`,
  `twinAnchorVertexCount_def`, `card_twinAnchorVertex`, `twinAnchorAdj`, `twinAnchorGraph`,
  `twinAnchorGraph_def`, `connected_twinAnchorGraph`, `paddedTwinAnchorGraph`,
  `paddedTwinAnchorGraph_def`, `card_paddedTwinAnchorGraph`, `connected_paddedTwinAnchorGraph`,
  `spanningTreeCount_paddedTwinAnchorGraph`, `spanningTreeCount_twinAnchorGraph_mem_spectrum`.
- **Determinant factorization (`SpanningTreeSpectrum`)**:
  `continuantDivisor`, `continuantDivisor_def`, `continuantDivisor_pos`,
  `continuantDivisor_le_pow_two_mul_sub_one`, `continuantDivisor_le_pow_two_mul`,
  `twinAnchorPathMatrixA`, `twinAnchorPathMatrixA_def`, `det_twinAnchorPathMatrixA`,
  `twinAnchorPathMatrixB`, `twinAnchorPathMatrixB_def`, `det_twinAnchorPathMatrixB`,
  `twinAnchorCouplingP`, `twinAnchorCouplingP_def`, `twinAnchorCouplingP_apply`,
  `twinAnchorCouplingQ`, `twinAnchorCouplingQ_def`, `twinAnchorCouplingQ_apply`,
  `twinAnchorAnchorMatrix`, `twinAnchorAnchorMatrix_def`, `twinAnchorAnchorMatrix_apply`,
  `TwinAnchorNonRootIdx`, `twinAnchorNonRootEquiv`, `twinAnchorCofactorMatrix`,
  `twinAnchorCofactorMatrix_def`, `twinAnchorFirstPeelMatrix`, `twinAnchorFirstPeelMatrix_def`,
  `twinAnchorRemainderMatrix`, `twinAnchorRemainderMatrix_def`,
  `submatrix_reducedLapMatrix_twinAnchorGraph`,
  `det_twinAnchorCofactorMatrix_eq_after_first_peel`, `det_twinAnchorCofactorMatrix`,
  `spanningTreeCount_twinAnchorGraph_eq_mul_det`, `continuantDivisor_dvd_spanningTreeCount`,
  `natAbs_continuantDivisor_dvd_spanningTreeCount`.
- **Witness (`SpanningTreeSpectrum`)**:
  `witness_twinAnchorGraph_fin_three`.

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{sec:graph-family}`, lines 706–847):
    - `G_{\boldsymbol w}`, `N_{m,q} = 4m + q - 1`, `\delta_i^{(r)}`, `h_i`, `h'_i` (lines 717–763):
      `pathEndpointDeg*`, `TwinAnchorVertex`, `twinAnchorVertexCount`, `card_twinAnchorVertex`,
      `twinAnchorGraph*`, `connected_twinAnchorGraph`.
    - `G_{\boldsymbol w}^{(n)}` and `\eqref{eq:padding-preserves-tau}` (lines 826–846):
      `SimpleGraph.padLeaves*`, `SimpleGraph.spanningTreeCount_padLeaves`,
      `paddedTwinAnchorGraph*`, `spanningTreeCount_paddedTwinAnchorGraph`,
      `spanningTreeCount_twinAnchorGraph_mem_spectrum`.
  - Subsection 4.1 (`\label{sec:determinant}`, lines 848–984):
    - `\label{prop:simple-graph-determinant-factor}` (lines 863–872):
      `continuantDivisor*`, `continuantDivisor_dvd_spanningTreeCount`,
      `natAbs_continuantDivisor_dvd_spanningTreeCount`.
    - `\eqref{eq:reduced-laplacian-block}`, `\eqref{eq:after-first-peel}`,
      `\eqref{eq:det-factorization}` (lines 874–983):
      `submatrix_reducedLapMatrix_twinAnchorGraph`,
      `det_twinAnchorCofactorMatrix_eq_after_first_peel`,
      `det_twinAnchorCofactorMatrix`, `spanningTreeCount_twinAnchorGraph_eq_mul_det`.

-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2605_25088

/-! ### 1. Leaf-Padding Invariance on `SimpleGraph` -/

section PadLeaves

/-- Adjacency relation for `padLeaves`: preserves edges of `G` on `V` and joins each
new leaf `Sum.inr j` (`j : Fin ℓ`) solely to `Sum.inl a₀`. -/
def padLeavesAdj {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ) :
    (V ⊕ Fin ℓ) → (V ⊕ Fin ℓ) → Prop
  | Sum.inl x, Sum.inl y => G.Adj x y
  | Sum.inl x, Sum.inr _ => x = a₀
  | Sum.inr _, Sum.inl y => y = a₀
  | Sum.inr _, Sum.inr _ => False

/-- Adjoin `ℓ` pendant leaf vertices `Sum.inr j` (`j : Fin ℓ`) to `G : SimpleGraph V`, each
connected solely to a designated anchor vertex `Sum.inl a₀`. -/
def padLeaves {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ) : SimpleGraph (V ⊕ Fin ℓ) where
  Adj := padLeavesAdj G a₀ ℓ
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> first | exact G.loopless.irrefl _ h | exact h⟩

/-- Definitional characterization of adjacency in `padLeaves`. -/
theorem padLeaves_def {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ) (u v : V ⊕ Fin ℓ) :
    (padLeaves G a₀ ℓ).Adj u v ↔ padLeavesAdj G a₀ ℓ u v := Iff.rfl

/-- Decidability of adjacency in `padLeaves`. -/
instance instDecidableRelPadLeavesAdj {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (a₀ : V) (ℓ : ℕ) : DecidableRel (padLeaves G a₀ ℓ).Adj := fun u v ↦
  match u, v with
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (G.Adj x y))
  | Sum.inl x, Sum.inr _ => inferInstanceAs (Decidable (x = a₀))
  | Sum.inr _, Sum.inl y => inferInstanceAs (Decidable (y = a₀))
  | Sum.inr _, Sum.inr _ => isFalse not_false

@[simp, grind =]
theorem padLeaves_adj_inl_inl {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ) (x y : V) :
    (padLeaves G a₀ ℓ).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := Iff.rfl

@[simp, grind =]
theorem padLeaves_adj_inl_inr {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ)
    (x : V) (j : Fin ℓ) :
    (padLeaves G a₀ ℓ).Adj (Sum.inl x) (Sum.inr j) ↔ x = a₀ := Iff.rfl

@[simp, grind =]
theorem padLeaves_adj_inr_inl {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ)
    (j : Fin ℓ) (y : V) :
    (padLeaves G a₀ ℓ).Adj (Sum.inr j) (Sum.inl y) ↔ y = a₀ := Iff.rfl

@[simp]
theorem padLeaves_adj_inr_inr {V : Type*} (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ)
    (i j : Fin ℓ) :
    ¬ (padLeaves G a₀ ℓ).Adj (Sum.inr i) (Sum.inr j) := id

/-- Attaching `ℓ` pendant leaves at `a₀` preserves connectivity of `G`. -/
theorem connected_padLeaves {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (a₀ : V) (ℓ : ℕ) :
    (padLeaves G a₀ ℓ).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable (padLeaves G a₀ ℓ)).mpr
    ⟨Sum.inl a₀, fun v ↦ ?_⟩
  rcases v with x | j
  · obtain ⟨p⟩ := hG a₀ x
    exact ⟨p.map ⟨Sum.inl, fun h ↦ h⟩⟩
  · exact SimpleGraph.Adj.reachable ((padLeaves_adj_inl_inr G a₀ ℓ a₀ j).mpr rfl)

private def padLeavesNonAnchorEquiv {V : Type*} (a₀ : V) (ℓ : ℕ) :
    ({x : V // x ≠ a₀} ⊕ Fin ℓ) ≃ {u : V ⊕ Fin ℓ // u ≠ Sum.inl a₀} where
  toFun
    | Sum.inl x => ⟨Sum.inl x.1, fun h ↦ x.2 (Sum.inl.inj h)⟩
    | Sum.inr j => ⟨Sum.inr j, Sum.inr_ne_inl⟩
  invFun
    | ⟨Sum.inl x, hx⟩ => Sum.inl ⟨x, fun h ↦ hx (congrArg Sum.inl h)⟩
    | ⟨Sum.inr j, _⟩ => Sum.inr j
  left_inv s := by rcases s with x | j <;> rfl
  right_inv u := by rcases u with ⟨x | j, _⟩ <;> rfl

@[simp]
private lemma padLeavesNonAnchorEquiv_inl_val {V : Type*} (a₀ : V) (ℓ : ℕ)
    (x : {x : V // x ≠ a₀}) :
    (padLeavesNonAnchorEquiv a₀ ℓ (Sum.inl x)).1 = Sum.inl x.1 := rfl

@[simp]
private lemma padLeavesNonAnchorEquiv_inr_val {V : Type*} (a₀ : V) (ℓ : ℕ) (j : Fin ℓ) :
    (padLeavesNonAnchorEquiv a₀ ℓ (Sum.inr j)).1 = Sum.inr j := rfl

/-- **Leaf-padding spanning-tree invariance**: attaching `ℓ` pendant leaves to any finite simple
graph `G` at `a₀` leaves `spanningTreeCount` unchanged. -/
theorem spanningTreeCount_padLeaves {V : Type*} [Finite V] (G : SimpleGraph V) (a₀ : V) (ℓ : ℕ) :
    spanningTreeCount (padLeaves G a₀ ℓ) = spanningTreeCount G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let φ := padLeavesNonAnchorEquiv a₀ ℓ
  have hsub :
      (reducedLapMatrix (padLeaves G a₀ ℓ) (fun _ _ ↦ (1 : ℤ)) (Sum.inl a₀)).submatrix φ φ =
        Matrix.fromBlocks (reducedLapMatrix G (fun _ _ ↦ (1 : ℤ)) a₀) 0 0
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℤ) := by
    ext i j
    rcases i with ⟨x, hx⟩ | i <;> rcases j with ⟨y, hy⟩ | j
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, reducedLapMatrix_apply, φ,
        padLeavesNonAnchorEquiv_inl_val]
      by_cases hxy : x = y
      · subst hxy
        rw [SimpleGraph.weightedLapMatrix_apply_same, SimpleGraph.weightedLapMatrix_apply_same,
          Fintype.sum_sum_type]
        simp [hx]
      · have hne : (Sum.inl x : V ⊕ Fin ℓ) ≠ Sum.inl y := fun h ↦ hxy (Sum.inl.inj h)
        rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hne,
          SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hxy]
        rfl
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
        reducedLapMatrix_apply, φ, padLeavesNonAnchorEquiv_inl_val, padLeavesNonAnchorEquiv_inr_val]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ Sum.inl_ne_inr]
      simp [hx]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
        reducedLapMatrix_apply, φ, padLeavesNonAnchorEquiv_inl_val, padLeavesNonAnchorEquiv_inr_val]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ Sum.inr_ne_inl]
      simp [hy]
    · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.one_apply,
        reducedLapMatrix_apply, φ, padLeavesNonAnchorEquiv_inr_val]
      by_cases hij : i = j
      · subst hij
        rw [SimpleGraph.weightedLapMatrix_apply_same, Fintype.sum_sum_type]
        simp
      · have hne : (Sum.inr i : V ⊕ Fin ℓ) ≠ Sum.inr j := fun h ↦ hij (Sum.inr.inj h)
        rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hne]
        simp [hij]
  have hdet : (spanningTreeCount (padLeaves G a₀ ℓ) : ℤ) = (spanningTreeCount G : ℤ) := by
    rw [← det_reducedLapMatrix_one_int (padLeaves G a₀ ℓ) (Sum.inl a₀),
      ← det_reducedLapMatrix_one_int G a₀,
      ← Matrix.det_submatrix_equiv_self φ, hsub, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
      mul_one]
  exact_mod_cast hdet

end PadLeaves

/-! ### 2. Path Endpoint Degrees and Anchor Multiplicities -/

section PathDegrees

/-- Degree of vertex `i` inside the `r`-vertex path `0 - 1 - ⋯ - (r - 1)`. -/
def pathEndpointDeg (r i : ℕ) : ℕ :=
  (if 0 < i then 1 else 0) + (if i + 1 < r then 1 else 0)

/-- Definitional expansion of `SpanningTreeSpectrum.pathEndpointDeg`. -/
theorem pathEndpointDeg_def (r i : ℕ) :
    pathEndpointDeg r i = (if 0 < i then 1 else 0) + (if i + 1 < r then 1 else 0) := rfl

/-- Every vertex in a path has path degree at most `2`. -/
theorem pathEndpointDeg_le_two (r i : ℕ) : pathEndpointDeg r i ≤ 2 := by
  rw [pathEndpointDeg_def]
  split_ifs <;> omega

/-- For `2 ≤ r`, the left endpoint `0` has path degree `1`. -/
@[simp, grind =]
theorem pathEndpointDeg_zero {r : ℕ} (hr : 2 ≤ r) : pathEndpointDeg r 0 = 1 := by
  rw [pathEndpointDeg_def]
  split_ifs <;> omega

/-- For `2 ≤ r`, the right endpoint `r - 1` has path degree `1`. -/
@[simp, grind =]
theorem pathEndpointDeg_sub_one {r : ℕ} (hr : 2 ≤ r) : pathEndpointDeg r (r - 1) = 1 := by
  rw [pathEndpointDeg_def]
  split_ifs <;> omega

/-- Any internal vertex `0 < i` with `i + 1 < r` has path degree `2`. -/
theorem pathEndpointDeg_of_pos_of_add_one_lt {r i : ℕ} (hi : 0 < i) (hir : i + 1 < r) :
    pathEndpointDeg r i = 2 := by
  rw [pathEndpointDeg_def, ite_eq_left hi, ite_eq_left hir]

/-- When `2 ≤ r`, every vertex `i < r` has path degree at least `1`. -/
theorem one_le_pathEndpointDeg {r i : ℕ} (hr : 2 ≤ r) (hi : i < r) :
    1 ≤ pathEndpointDeg r i := by
  rw [pathEndpointDeg_def]
  split_ifs <;> omega

/-- Bridge to Mathlib's `SimpleGraph.pathGraph`: the degree of `i : Fin r` in `pathGraph r` equals
`pathEndpointDeg r i.1`. -/
theorem degree_pathGraph_eq_pathEndpointDeg {r : ℕ} (i : Fin r) :
    (SimpleGraph.pathGraph r).degree i = pathEndpointDeg r i.1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  have hset : (SimpleGraph.pathGraph r).neighborSet i =
      (if h1 : 0 < i.1 then {⟨i.1 - 1, by omega⟩} else ∅) ∪
        (if h2 : i.1 + 1 < r then {⟨i.1 + 1, h2⟩} else ∅) := by
    ext j
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.pathGraph_adj, Set.mem_union]
    constructor
    · rintro (h | h)
      · exact Or.inr (by
          rw [dite_eq_left (h ▸ j.isLt)]
          exact Set.mem_singleton_iff.mpr (Fin.ext h.symm))
      · exact Or.inl (by
          rw [dite_eq_left (by omega : 0 < i.1)]
          exact Set.mem_singleton_iff.mpr (Fin.ext (by dsimp; omega)))
    · rintro (h | h)
      · split_ifs at h with h1
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact Or.inr (by dsimp; omega)
        · exact False.elim h
      · split_ifs at h with h2
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact Or.inl rfl
        · exact False.elim h
  rw [← Set.ncard_eq_toFinset_card', hset, pathEndpointDeg_def]
  split_ifs with h1 h2
  · rw [Set.ncard_union_eq]
    · simp
    · rw [Set.disjoint_singleton]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega
  · simp
  · simp
  · simp

private lemma card_anchors_lt_eq {q : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hkq : k ≤ q) :
    ((Finset.univ : Finset (Fin q)).filter (fun t : Fin q ↦ (t.1 : ℤ) < k)).card = k := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have hnq : n ≤ q := by exact_mod_cast hkq
  have himg : (Finset.univ : Finset (Fin q)).filter (fun t : Fin q ↦ (t.1 : ℤ) < (n : ℤ)) =
      (Finset.univ : Finset (Fin n)).map ⟨Fin.castLE hnq, Fin.castLE_injective hnq⟩ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_lt, Finset.mem_map]
    refine ⟨fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩, ?_⟩
    rintro ⟨s, rfl⟩
    exact s.isLt
  rw [himg, Finset.card_map, Finset.card_fin]

end PathDegrees

/-! ### 3. Twin-Anchor Simple Graph Family `twinAnchorGraph` and Padding -/

section TwinAnchorGraph

/-- Vertex type of the twin-anchor simple graph on parameters `m` and `q`: a root `root`, `q`
anchors `anchor t`, two `m`-vertex paths `pathU` and `pathV`, and two `(m - 1)`-vertex paths
`pathU'` and `pathV'`. -/
inductive TwinAnchorVertex (m q : ℕ) : Type
  | root : TwinAnchorVertex m q
  | anchor : Fin q → TwinAnchorVertex m q
  | pathU : Fin m → TwinAnchorVertex m q
  | pathV : Fin m → TwinAnchorVertex m q
  | pathU' : Fin (m - 1) → TwinAnchorVertex m q
  | pathV' : Fin (m - 1) → TwinAnchorVertex m q
  deriving DecidableEq

/-- Explicit equivalence between `TwinAnchorVertex m q` and a sum of standard finite types. -/
def twinAnchorVertexEquiv (m q : ℕ) :
    TwinAnchorVertex m q ≃
      Unit ⊕ Fin q ⊕ (Fin m ⊕ Fin m) ⊕ (Fin (m - 1) ⊕ Fin (m - 1)) where
  toFun
    | .root => Sum.inl ()
    | .anchor t => Sum.inr (Sum.inl t)
    | .pathU i => Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))
    | .pathV i => Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))
    | .pathU' i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .pathV' i => Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl t) => .anchor t
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) => .pathU i
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) => .pathV i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .pathU' i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => .pathV' i
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with ⟨⟩ | t | (i | i) | (i | i) <;> rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_root (m q : ℕ) :
    twinAnchorVertexEquiv m q .root = Sum.inl () := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_anchor (m q : ℕ) (t : Fin q) :
    twinAnchorVertexEquiv m q (.anchor t) = Sum.inr (Sum.inl t) := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_pathU (m q : ℕ) (i : Fin m) :
    twinAnchorVertexEquiv m q (.pathU i) = Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_pathV (m q : ℕ) (i : Fin m) :
    twinAnchorVertexEquiv m q (.pathV i) = Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_pathU' (m q : ℕ) (i : Fin (m - 1)) :
    twinAnchorVertexEquiv m q (.pathU' i) = Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_pathV' (m q : ℕ) (i : Fin (m - 1)) :
    twinAnchorVertexEquiv m q (.pathV' i) = Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_symm_inl (m q : ℕ) (u : Unit) :
    (twinAnchorVertexEquiv m q).symm (Sum.inl u) = .root := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_symm_inr_inl (m q : ℕ) (t : Fin q) :
    (twinAnchorVertexEquiv m q).symm (Sum.inr (Sum.inl t)) = .anchor t := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_symm_inr_inr_inl_inl (m q : ℕ) (i : Fin m) :
    (twinAnchorVertexEquiv m q).symm (Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))) = .pathU i := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_symm_inr_inr_inl_inr (m q : ℕ) (i : Fin m) :
    (twinAnchorVertexEquiv m q).symm (Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))) = .pathV i := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_symm_inr_inr_inr_inl (m q : ℕ) (i : Fin (m - 1)) :
    (twinAnchorVertexEquiv m q).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) = .pathU' i := rfl

@[simp, grind =]
theorem twinAnchorVertexEquiv_symm_inr_inr_inr_inr (m q : ℕ) (i : Fin (m - 1)) :
    (twinAnchorVertexEquiv m q).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) = .pathV' i := rfl

/-- Finite vertex type instance for `TwinAnchorVertex m q`. -/
instance instFintypeTwinAnchorVertex (m q : ℕ) : Fintype (TwinAnchorVertex m q) :=
  Fintype.ofEquiv _ (twinAnchorVertexEquiv m q).symm

/-- Total vertex count `4 * m + q - 1` of `twinAnchorGraph` when `1 ≤ m`. -/
def twinAnchorVertexCount (m q : ℕ) : ℕ :=
  4 * m + q - 1

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorVertexCount`. -/
theorem twinAnchorVertexCount_def (m q : ℕ) :
    twinAnchorVertexCount m q = 4 * m + q - 1 := rfl

/-- When `1 ≤ m`, `TwinAnchorVertex m q` has `4 * m + q - 1` vertices. -/
theorem card_twinAnchorVertex {m q : ℕ} (hm : 1 ≤ m) :
    Fintype.card (TwinAnchorVertex m q) = twinAnchorVertexCount m q := by
  rw [Fintype.card_congr (twinAnchorVertexEquiv m q)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, twinAnchorVertexCount_def]
  omega

/-- Adjacency predicate for `twinAnchorGraph q w` on `TwinAnchorVertex m q`. -/
def twinAnchorAdj {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    TwinAnchorVertex m q → TwinAnchorVertex m q → Prop
  | .root, .anchor _ => True
  | .anchor _, .root => True
  | .pathU i, .pathU j => (SimpleGraph.pathGraph m).Adj i j
  | .pathV i, .pathV j => (SimpleGraph.pathGraph m).Adj i j
  | .pathU' i, .pathU' j => (SimpleGraph.pathGraph (m - 1)).Adj i j
  | .pathV' i, .pathV' j => (SimpleGraph.pathGraph (m - 1)).Adj i j
  | .pathU i, .anchor t => (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)
  | .anchor t, .pathU i => (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)
  | .pathV i, .anchor t => (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)
  | .anchor t, .pathV i => (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)
  | .pathU' i, .anchor t =>
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)
  | .anchor t, .pathU' i =>
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)
  | .pathV' i, .anchor t =>
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)
  | .anchor t, .pathV' i =>
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)
  | _, _ => False

/-- Decidability of `twinAnchorAdj q w`. -/
instance instDecidableRelTwinAnchorAdj {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    DecidableRel (twinAnchorAdj q w) := fun u v ↦
  match u, v with
  | .root, .anchor _ => isTrue trivial
  | .anchor _, .root => isTrue trivial
  | .pathU i, .pathU j => inferInstanceAs (Decidable ((SimpleGraph.pathGraph m).Adj i j))
  | .pathV i, .pathV j => inferInstanceAs (Decidable ((SimpleGraph.pathGraph m).Adj i j))
  | .pathU' i, .pathU' j => inferInstanceAs (Decidable ((SimpleGraph.pathGraph (m - 1)).Adj i j))
  | .pathV' i, .pathV' j => inferInstanceAs (Decidable ((SimpleGraph.pathGraph (m - 1)).Adj i j))
  | .pathU i, .anchor t =>
      inferInstanceAs (Decidable ((t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)))
  | .anchor t, .pathU i =>
      inferInstanceAs (Decidable ((t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)))
  | .pathV i, .anchor t =>
      inferInstanceAs (Decidable ((t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)))
  | .anchor t, .pathV i =>
      inferInstanceAs (Decidable ((t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ)))
  | .pathU' i, .anchor t =>
      inferInstanceAs (Decidable
        ((t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)))
  | .anchor t, .pathU' i =>
      inferInstanceAs (Decidable
        ((t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)))
  | .pathV' i, .anchor t =>
      inferInstanceAs (Decidable
        ((t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)))
  | .anchor t, .pathV' i =>
      inferInstanceAs (Decidable
        ((t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ)))
  | .root, .root | .root, .pathU _ | .root, .pathV _ | .root, .pathU' _ | .root, .pathV' _
  | .anchor _, .anchor _
  | .pathU _, .root | .pathU _, .pathV _ | .pathU _, .pathU' _ | .pathU _, .pathV' _
  | .pathV _, .root | .pathV _, .pathU _ | .pathV _, .pathU' _ | .pathV _, .pathV' _
  | .pathU' _, .root | .pathU' _, .pathU _ | .pathU' _, .pathV _ | .pathU' _, .pathV' _
  | .pathV' _, .root | .pathV' _, .pathU _ | .pathV' _, .pathV _ | .pathV' _, .pathU' _ =>
      isFalse not_false

/-- The twin-anchor simple graph associated to anchor count `q` and weight vector `w : Fin m → ℤ`,
joining `root` to all `q` anchors and connecting the four disjoint paths `pathU`, `pathV`,
`pathU'`, `pathV'` to initial segments of anchors determined by `w` minus path degrees. -/
def twinAnchorGraph {m : ℕ} (q : ℕ) (w : Fin m → ℤ) : SimpleGraph (TwinAnchorVertex m q) where
  Adj := twinAnchorAdj q w
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u <;> first | exact h | exact (SimpleGraph.pathGraph _).loopless.irrefl _ h⟩

/-- Definitional characterization of adjacency in `twinAnchorGraph q w`. -/
theorem twinAnchorGraph_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (u v : TwinAnchorVertex m q) :
    (twinAnchorGraph q w).Adj u v ↔ twinAnchorAdj q w u v := Iff.rfl

/-- Decidability of adjacency in `twinAnchorGraph q w`. -/
instance instDecidableRelTwinAnchorGraphAdj {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    DecidableRel (twinAnchorGraph q w).Adj :=
  instDecidableRelTwinAnchorAdj q w

@[simp]
theorem twinAnchorGraph_adj_root_anchor {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (t : Fin q) :
    (twinAnchorGraph q w).Adj .root (.anchor t) := trivial

@[simp]
theorem twinAnchorGraph_adj_anchor_root {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (t : Fin q) :
    (twinAnchorGraph q w).Adj (.anchor t) .root := trivial

@[simp, grind =]
theorem twinAnchorGraph_adj_pathU_pathU {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i j : Fin m) :
    (twinAnchorGraph q w).Adj (.pathU i) (.pathU j) ↔ (SimpleGraph.pathGraph m).Adj i j := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathV_pathV {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i j : Fin m) :
    (twinAnchorGraph q w).Adj (.pathV i) (.pathV j) ↔ (SimpleGraph.pathGraph m).Adj i j := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathU'_pathU' {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i j : Fin (m - 1)) :
    (twinAnchorGraph q w).Adj (.pathU' i) (.pathU' j) ↔
      (SimpleGraph.pathGraph (m - 1)).Adj i j := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathV'_pathV' {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i j : Fin (m - 1)) :
    (twinAnchorGraph q w).Adj (.pathV' i) (.pathV' j) ↔
      (SimpleGraph.pathGraph (m - 1)).Adj i j := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathU_anchor {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i : Fin m) (t : Fin q) :
    (twinAnchorGraph q w).Adj (.pathU i) (.anchor t) ↔
      (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_anchor_pathU {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (t : Fin q) (i : Fin m) :
    (twinAnchorGraph q w).Adj (.anchor t) (.pathU i) ↔
      (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathV_anchor {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i : Fin m) (t : Fin q) :
    (twinAnchorGraph q w).Adj (.pathV i) (.anchor t) ↔
      (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_anchor_pathV {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (t : Fin q) (i : Fin m) :
    (twinAnchorGraph q w).Adj (.anchor t) (.pathV i) ↔
      (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathU'_anchor {m : ℕ} (q : ℕ) (w : Fin m → ℤ)
    (i : Fin (m - 1)) (t : Fin q) :
    (twinAnchorGraph q w).Adj (.pathU' i) (.anchor t) ↔
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_anchor_pathU' {m : ℕ} (q : ℕ) (w : Fin m → ℤ)
    (t : Fin q) (i : Fin (m - 1)) :
    (twinAnchorGraph q w).Adj (.anchor t) (.pathU' i) ↔
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_pathV'_anchor {m : ℕ} (q : ℕ) (w : Fin m → ℤ)
    (i : Fin (m - 1)) (t : Fin q) :
    (twinAnchorGraph q w).Adj (.pathV' i) (.anchor t) ↔
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) := Iff.rfl

@[simp, grind =]
theorem twinAnchorGraph_adj_anchor_pathV' {m : ℕ} (q : ℕ) (w : Fin m → ℤ)
    (t : Fin q) (i : Fin (m - 1)) :
    (twinAnchorGraph q w).Adj (.anchor t) (.pathV' i) ↔
      (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) := Iff.rfl

/-- Connectivity of `twinAnchorGraph q w` for `3 ≤ m`, `1 ≤ q`, and `∀ i, 2 ≤ w i`: every path
endpoint `0` has path degree `1`, attaching all four paths to the first anchor `anchor ⟨0, hq⟩`,
which is adjacent to `root`. -/
theorem connected_twinAnchorGraph {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m) (hq : 1 ≤ q)
    (hw : ∀ i, 2 ≤ w i) : (twinAnchorGraph q w).Connected := by
  let a₀ : Fin q := ⟨0, hq⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin (m - 1) := ⟨0, by omega⟩
  have hroot_a₀ : (twinAnchorGraph q w).Reachable .root (.anchor a₀) :=
    SimpleGraph.Adj.reachable (twinAnchorGraph_adj_root_anchor q w a₀)
  have hdeg_m : pathEndpointDeg m 0 = 1 := pathEndpointDeg_zero (by omega)
  have hdeg_m1 : pathEndpointDeg (m - 1) 0 = 1 := pathEndpointDeg_zero (by omega)
  have hw0 : 2 ≤ w i₀ := hw i₀
  have ha₀_u₀ : (twinAnchorGraph q w).Adj (.anchor a₀) (.pathU i₀) := by
    rw [twinAnchorGraph_adj_anchor_pathU]
    change (0 : ℤ) < w i₀ - (pathEndpointDeg m 0 : ℤ)
    rw [hdeg_m]; omega
  have ha₀_v₀ : (twinAnchorGraph q w).Adj (.anchor a₀) (.pathV i₀) := by
    rw [twinAnchorGraph_adj_anchor_pathV]
    change (0 : ℤ) < w i₀ - (pathEndpointDeg m 0 : ℤ)
    rw [hdeg_m]; omega
  have ha₀_u'₀ : (twinAnchorGraph q w).Adj (.anchor a₀) (.pathU' j₀) := by
    rw [twinAnchorGraph_adj_anchor_pathU']
    change (0 : ℤ) < w i₀ - (pathEndpointDeg (m - 1) 0 : ℤ)
    rw [hdeg_m1]; omega
  have ha₀_v'₀ : (twinAnchorGraph q w).Adj (.anchor a₀) (.pathV' j₀) := by
    rw [twinAnchorGraph_adj_anchor_pathV']
    change (0 : ℤ) < w i₀ - (pathEndpointDeg (m - 1) 0 : ℤ)
    rw [hdeg_m1]; omega
  refine (SimpleGraph.connected_iff_exists_forall_reachable (twinAnchorGraph q w)).mpr
    ⟨.root, fun v ↦ ?_⟩
  rcases v with _ | t | i | i | j | j
  · exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (twinAnchorGraph_adj_root_anchor q w t)
  · obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph m i₀ i
    exact hroot_a₀.trans (ha₀_u₀.reachable.trans ⟨p.map ⟨TwinAnchorVertex.pathU, fun h ↦ h⟩⟩)
  · obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph m i₀ i
    exact hroot_a₀.trans (ha₀_v₀.reachable.trans ⟨p.map ⟨TwinAnchorVertex.pathV, fun h ↦ h⟩⟩)
  · obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph (m - 1) j₀ j
    exact hroot_a₀.trans (ha₀_u'₀.reachable.trans ⟨p.map ⟨TwinAnchorVertex.pathU', fun h ↦ h⟩⟩)
  · obtain ⟨p⟩ := SimpleGraph.preconnected_pathGraph (m - 1) j₀ j
    exact hroot_a₀.trans (ha₀_v'₀.reachable.trans ⟨p.map ⟨TwinAnchorVertex.pathV', fun h ↦ h⟩⟩)

/-- The padded simple graph obtained from `twinAnchorGraph q w` by adjoining
`n - twinAnchorVertexCount m q` pendant leaves to the first anchor `anchor ⟨0, hq⟩`. -/
def paddedTwinAnchorGraph {m q : ℕ} (hq : 1 ≤ q) (w : Fin m → ℤ) (n : ℕ) :
    SimpleGraph (TwinAnchorVertex m q ⊕ Fin (n - twinAnchorVertexCount m q)) :=
  padLeaves (twinAnchorGraph q w) (.anchor ⟨0, hq⟩) (n - twinAnchorVertexCount m q)

/-- Definitional expansion of `paddedTwinAnchorGraph`. -/
theorem paddedTwinAnchorGraph_def {m q : ℕ} (hq : 1 ≤ q) (w : Fin m → ℤ) (n : ℕ) :
    paddedTwinAnchorGraph hq w n =
      padLeaves (twinAnchorGraph q w) (.anchor ⟨0, hq⟩) (n - twinAnchorVertexCount m q) := rfl

/-- When `1 ≤ m` and `twinAnchorVertexCount m q ≤ n`, the vertex type of `paddedTwinAnchorGraph`
has cardinality `n`. -/
theorem card_paddedTwinAnchorGraph {m q n : ℕ} (hm : 1 ≤ m) (hn : twinAnchorVertexCount m q ≤ n) :
    Fintype.card (TwinAnchorVertex m q ⊕ Fin (n - twinAnchorVertexCount m q)) = n := by
  rw [Fintype.card_sum, card_twinAnchorVertex hm, Fintype.card_fin]
  omega

/-- Connectivity of `paddedTwinAnchorGraph hq w n` for `3 ≤ m` and `∀ i, 2 ≤ w i`. -/
theorem connected_paddedTwinAnchorGraph {m q : ℕ} (hm : 3 ≤ m) (hq : 1 ≤ q) {w : Fin m → ℤ}
    (hw : ∀ i, 2 ≤ w i) (n : ℕ) : (paddedTwinAnchorGraph hq w n).Connected :=
  connected_padLeaves (connected_twinAnchorGraph hm hq hw) (.anchor ⟨0, hq⟩) _

/-- **Padding spanning-tree invariance**: `paddedTwinAnchorGraph hq w n` has the same number of
spanning trees as `twinAnchorGraph q w`. -/
theorem spanningTreeCount_paddedTwinAnchorGraph {m q : ℕ} (hq : 1 ≤ q) (w : Fin m → ℤ) (n : ℕ) :
    spanningTreeCount (paddedTwinAnchorGraph hq w n) =
      spanningTreeCount (twinAnchorGraph q w) :=
  spanningTreeCount_padLeaves (twinAnchorGraph q w) (.anchor ⟨0, hq⟩) _

/-- Whenever `1 ≤ m`, `1 ≤ q`, and `twinAnchorVertexCount m q ≤ n`, the spanning-tree count of
`twinAnchorGraph q w` belongs to `spanningTreeSpectrum n`. -/
theorem spanningTreeCount_twinAnchorGraph_mem_spectrum {m q n : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q)
    (w : Fin m → ℤ) (hn : twinAnchorVertexCount m q ≤ n) :
    spanningTreeCount (twinAnchorGraph q w) ∈ spanningTreeSpectrum n := by
  rw [← spanningTreeCount_paddedTwinAnchorGraph hq w n]
  exact mem_spanningTreeSpectrum_of_card_eq (card_paddedTwinAnchorGraph hm hn)

end TwinAnchorGraph

/-! ### 4. Cofactor Block Matrices and Determinant Factorization -/

section DeterminantFactor

/-- The continuant product `continuantVec w * continuantPrefix w (m - 1)` associated to a weight
vector `w : Fin m → ℤ`. -/
def continuantDivisor {m : ℕ} (w : Fin m → ℤ) : ℤ :=
  continuantVec w * continuantPrefix w (m - 1)

/-- Definitional expansion of `SpanningTreeSpectrum.continuantDivisor`. -/
theorem continuantDivisor_def {m : ℕ} (w : Fin m → ℤ) :
    continuantDivisor w = continuantVec w * continuantPrefix w (m - 1) := rfl

/-- Positivity of `continuantDivisor w` when `∀ i, 2 ≤ w i`. -/
theorem continuantDivisor_pos {m : ℕ} {w : Fin m → ℤ} (hw : ∀ i, 2 ≤ w i) :
    0 < continuantDivisor w :=
  mul_pos (continuantVec_pos hw) (continuantPrefix_pos (Nat.sub_le m 1) hw)

/-- Upper bound `continuantDivisor w ≤ (q + 1) ^ (2 * m - 1)` for words `w` with entries in
`[2, q + 1]`. -/
theorem continuantDivisor_le_pow_two_mul_sub_one {m q : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) :
    continuantDivisor w ≤ ((q : ℤ) + 1) ^ (2 * m - 1) := by
  have hw2 : ∀ i, 2 ≤ w i := fun i ↦ (hw i).1
  have h1 := (continuantVec_one_le_and_le_prod hw2).2
  have h2 := (continuantPrefix_one_le_and_le_prod (Nat.sub_le m 1) hw2).2
  have hp1 : ∏ i : Fin m, w i ≤ ((q : ℤ) + 1) ^ m := by
    calc
      ∏ i : Fin m, w i ≤ ∏ _i : Fin m, ((q : ℤ) + 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ by have := (hw i).1; omega) (fun i _ ↦ (hw i).2)
      _ = ((q : ℤ) + 1) ^ m := by simp
  have hp2 : ∏ i : Fin (m - 1), w (Fin.castLE (Nat.sub_le m 1) i) ≤ ((q : ℤ) + 1) ^ (m - 1) := by
    calc
      ∏ i : Fin (m - 1), w (Fin.castLE (Nat.sub_le m 1) i) ≤ ∏ _i : Fin (m - 1), ((q : ℤ) + 1) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ by have := (hw (Fin.castLE (Nat.sub_le m 1) i)).1; omega)
          (fun i _ ↦ (hw (Fin.castLE (Nat.sub_le m 1) i)).2)
      _ = ((q : ℤ) + 1) ^ (m - 1) := by simp
  have hmul : continuantDivisor w ≤ ((q : ℤ) + 1) ^ m * ((q : ℤ) + 1) ^ (m - 1) := by
    rw [continuantDivisor_def]
    exact mul_le_mul (h1.trans hp1) (h2.trans hp2)
      (by have := continuantPrefix_pos (Nat.sub_le m 1) hw2; omega)
      (pow_nonneg (by positivity) m)
  rw [← pow_add] at hmul
  have hexp : m + (m - 1) ≤ 2 * m - 1 := by omega
  exact hmul.trans (pow_le_pow_right₀ (by omega : 1 ≤ (q : ℤ) + 1) hexp)

/-- Upper bound `continuantDivisor w ≤ (q + 1) ^ (2 * m)` for words `w` with entries in
`[2, q + 1]`. -/
theorem continuantDivisor_le_pow_two_mul {m q : ℕ} {w : Fin m → ℤ}
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) :
    continuantDivisor w ≤ ((q : ℤ) + 1) ^ (2 * m) :=
  (continuantDivisor_le_pow_two_mul_sub_one hw).trans
    (pow_le_pow_right₀ (by omega : 1 ≤ (q : ℤ) + 1) (Nat.sub_le (2 * m) 1))

/-- The `m × m` tridiagonal path block associated to `w : Fin m → ℤ`. -/
def twinAnchorPathMatrixA {m : ℕ} (w : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) m

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorPathMatrixA`. -/
theorem twinAnchorPathMatrixA_def {m : ℕ} (w : Fin m → ℤ) :
    twinAnchorPathMatrixA w =
      tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) m := rfl

/-- The `(m - 1) × (m - 1)` tridiagonal path block associated to the `(m - 1)`-prefix of `w`. -/
def twinAnchorPathMatrixB {m : ℕ} (w : Fin m → ℤ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℤ :=
  tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) (m - 1)

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorPathMatrixB`. -/
theorem twinAnchorPathMatrixB_def {m : ℕ} (w : Fin m → ℤ) :
    twinAnchorPathMatrixB w =
      tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) (m - 1) := rfl

@[simp, grind =]
theorem det_twinAnchorPathMatrixA {m : ℕ} (w : Fin m → ℤ) :
    (twinAnchorPathMatrixA w).det = continuantVec w := by
  rw [twinAnchorPathMatrixA_def, det_tridiagContinuant, continuantVec_def]

@[simp, grind =]
theorem det_twinAnchorPathMatrixB {m : ℕ} (w : Fin m → ℤ) :
    (twinAnchorPathMatrixB w).det = continuantPrefix w (m - 1) := by
  rw [twinAnchorPathMatrixB_def, det_tridiagContinuant, continuantPrefix_def]

/-- Path-to-anchor coupling block of size `m × q` for the `m`-vertex paths. -/
def twinAnchorCouplingP {m : ℕ} (q : ℕ) (w : Fin m → ℤ) : Matrix (Fin m) (Fin q) ℤ :=
  Matrix.of fun i t ↦ if (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) then -1 else 0

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorCouplingP`. -/
theorem twinAnchorCouplingP_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    twinAnchorCouplingP q w =
      Matrix.of fun i t ↦ if (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) then -1 else 0 := rfl

@[simp, grind =]
theorem twinAnchorCouplingP_apply {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (i : Fin m) (t : Fin q) :
    twinAnchorCouplingP q w i t =
      if (t.1 : ℤ) < w i - (pathEndpointDeg m i.1 : ℤ) then -1 else 0 := rfl

/-- Path-to-anchor coupling block of size `(m - 1) × q` for the `(m - 1)`-vertex paths. -/
def twinAnchorCouplingQ {m : ℕ} (q : ℕ) (w : Fin m → ℤ) : Matrix (Fin (m - 1)) (Fin q) ℤ :=
  Matrix.of fun i t ↦
    if (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) then -1
    else 0

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorCouplingQ`. -/
theorem twinAnchorCouplingQ_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    twinAnchorCouplingQ q w =
      Matrix.of fun i t ↦
        if (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) then
          -1
        else 0 := rfl

@[simp, grind =]
theorem twinAnchorCouplingQ_apply {m : ℕ} (q : ℕ) (w : Fin m → ℤ)
    (i : Fin (m - 1)) (t : Fin q) :
    twinAnchorCouplingQ q w i t =
      if (t.1 : ℤ) < w (Fin.castLE (Nat.sub_le m 1) i) - (pathEndpointDeg (m - 1) i.1 : ℤ) then -1
      else 0 := rfl

/-- Anchor diagonal Laplacian block of size `q × q`. -/
noncomputable def twinAnchorAnchorMatrix {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    Matrix (Fin q) (Fin q) ℤ :=
  Matrix.diagonal fun t ↦
    SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
      (.anchor t) (.anchor t)

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorAnchorMatrix`. -/
theorem twinAnchorAnchorMatrix_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    twinAnchorAnchorMatrix q w =
      Matrix.diagonal fun t ↦
        SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
          (.anchor t) (.anchor t) := rfl

@[simp, grind =]
theorem twinAnchorAnchorMatrix_apply {m : ℕ} (q : ℕ) (w : Fin m → ℤ) (t t' : Fin q) :
    twinAnchorAnchorMatrix q w t t' =
      if t = t' then
        SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
          (.anchor t) (.anchor t)
      else 0 := by
  rw [twinAnchorAnchorMatrix_def, Matrix.diagonal_apply]

/-- Index type for the ordered non-root vertices grouping the two `m`-paths, the two
`(m - 1)`-paths, and the `q` anchors. -/
abbrev TwinAnchorNonRootIdx (m q : ℕ) : Type :=
  (Fin m ⊕ Fin m) ⊕ ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q)

/-- Equivalence between `TwinAnchorNonRootIdx m q` and `{v : TwinAnchorVertex m q // v ≠ .root}`. -/
def twinAnchorNonRootEquiv (m q : ℕ) :
    TwinAnchorNonRootIdx m q ≃ {v : TwinAnchorVertex m q // v ≠ .root} where
  toFun
    | Sum.inl (Sum.inl i) => ⟨.pathU i, by rintro ⟨⟩⟩
    | Sum.inl (Sum.inr i) => ⟨.pathV i, by rintro ⟨⟩⟩
    | Sum.inr (Sum.inl (Sum.inl j)) => ⟨.pathU' j, by rintro ⟨⟩⟩
    | Sum.inr (Sum.inl (Sum.inr j)) => ⟨.pathV' j, by rintro ⟨⟩⟩
    | Sum.inr (Sum.inr t) => ⟨.anchor t, by rintro ⟨⟩⟩
  invFun
    | ⟨.root, h⟩ => False.elim (h rfl)
    | ⟨.pathU i, _⟩ => Sum.inl (Sum.inl i)
    | ⟨.pathV i, _⟩ => Sum.inl (Sum.inr i)
    | ⟨.pathU' j, _⟩ => Sum.inr (Sum.inl (Sum.inl j))
    | ⟨.pathV' j, _⟩ => Sum.inr (Sum.inl (Sum.inr j))
    | ⟨.anchor t, _⟩ => Sum.inr (Sum.inr t)
  left_inv x := by rcases x with (i | i) | ((j | j) | t) <;> rfl
  right_inv y := by
    rcases y with ⟨_ | t | i | i | j | j, h⟩
    · exact False.elim (h rfl)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_inl_inl (m q : ℕ) (i : Fin m) :
    twinAnchorNonRootEquiv m q (Sum.inl (Sum.inl i)) =
      ⟨.pathU i, by rintro ⟨⟩⟩ := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_inl_inr (m q : ℕ) (i : Fin m) :
    twinAnchorNonRootEquiv m q (Sum.inl (Sum.inr i)) =
      ⟨.pathV i, by rintro ⟨⟩⟩ := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_inr_inl_inl (m q : ℕ) (j : Fin (m - 1)) :
    twinAnchorNonRootEquiv m q (Sum.inr (Sum.inl (Sum.inl j))) =
      ⟨.pathU' j, by rintro ⟨⟩⟩ := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_inr_inl_inr (m q : ℕ) (j : Fin (m - 1)) :
    twinAnchorNonRootEquiv m q (Sum.inr (Sum.inl (Sum.inr j))) =
      ⟨.pathV' j, by rintro ⟨⟩⟩ := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_inr_inr (m q : ℕ) (t : Fin q) :
    twinAnchorNonRootEquiv m q (Sum.inr (Sum.inr t)) =
      ⟨.anchor t, by rintro ⟨⟩⟩ := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_symm_pathU (m q : ℕ) (i : Fin m)
    (h : (TwinAnchorVertex.pathU i : TwinAnchorVertex m q) ≠ .root) :
    (twinAnchorNonRootEquiv m q).symm ⟨.pathU i, h⟩ = Sum.inl (Sum.inl i) := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_symm_pathV (m q : ℕ) (i : Fin m)
    (h : (TwinAnchorVertex.pathV i : TwinAnchorVertex m q) ≠ .root) :
    (twinAnchorNonRootEquiv m q).symm ⟨.pathV i, h⟩ = Sum.inl (Sum.inr i) := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_symm_pathU' (m q : ℕ) (j : Fin (m - 1))
    (h : (TwinAnchorVertex.pathU' j : TwinAnchorVertex m q) ≠ .root) :
    (twinAnchorNonRootEquiv m q).symm ⟨.pathU' j, h⟩ = Sum.inr (Sum.inl (Sum.inl j)) := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_symm_pathV' (m q : ℕ) (j : Fin (m - 1))
    (h : (TwinAnchorVertex.pathV' j : TwinAnchorVertex m q) ≠ .root) :
    (twinAnchorNonRootEquiv m q).symm ⟨.pathV' j, h⟩ = Sum.inr (Sum.inl (Sum.inr j)) := rfl

@[simp, grind =]
theorem twinAnchorNonRootEquiv_symm_anchor (m q : ℕ) (t : Fin q)
    (h : (TwinAnchorVertex.anchor t : TwinAnchorVertex m q) ≠ .root) :
    (twinAnchorNonRootEquiv m q).symm ⟨.anchor t, h⟩ = Sum.inr (Sum.inr t) := rfl

/-- Explicit `5 × 5` block cofactor matrix of `twinAnchorGraph q w` after deleting `root`,
expressed as a `Matrix.twoCopyBlockMatrix` on the two `twinAnchorPathMatrixA w` blocks. -/
noncomputable def twinAnchorCofactorMatrix {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    Matrix (TwinAnchorNonRootIdx m q) (TwinAnchorNonRootIdx m q) ℤ :=
  let E₁ : Matrix (Fin m) ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q) ℤ :=
    Matrix.of fun i ↦ Sum.elim 0 (twinAnchorCouplingP q w i)
  let H₁ : Matrix ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q)
      ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q) ℤ :=
    twoCopyBlockMatrix (twinAnchorPathMatrixB w) (twinAnchorCouplingQ q w)
      (twinAnchorCouplingQ q w)ᵀ (twinAnchorAnchorMatrix q w)
  twoCopyBlockMatrix (twinAnchorPathMatrixA w) E₁ E₁ᵀ H₁

/-- Definitional expansion of `twinAnchorCofactorMatrix`. -/
theorem twinAnchorCofactorMatrix_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    twinAnchorCofactorMatrix q w =
      twoCopyBlockMatrix (twinAnchorPathMatrixA w)
        (Matrix.of fun i ↦ Sum.elim (0 : Fin (m - 1) ⊕ Fin (m - 1) → ℤ)
          (twinAnchorCouplingP q w i))
        (Matrix.of fun i ↦ Sum.elim (0 : Fin (m - 1) ⊕ Fin (m - 1) → ℤ)
          (twinAnchorCouplingP q w i))ᵀ
        (twoCopyBlockMatrix (twinAnchorPathMatrixB w) (twinAnchorCouplingQ q w)
          (twinAnchorCouplingQ q w)ᵀ (twinAnchorAnchorMatrix q w)) := rfl

/-- The `4 × 4` block matrix obtained after peeling off the first `(twinAnchorPathMatrixA w).det`
factor from `twinAnchorCofactorMatrix q w`. -/
noncomputable def twinAnchorFirstPeelMatrix {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    Matrix (Fin m ⊕ ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q))
      (Fin m ⊕ ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q)) ℤ :=
  let E₁ : Matrix (Fin m) ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q) ℤ :=
    Matrix.of fun i ↦ Sum.elim 0 (twinAnchorCouplingP q w i)
  let H₁ : Matrix ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q)
      ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q) ℤ :=
    twoCopyBlockMatrix (twinAnchorPathMatrixB w) (twinAnchorCouplingQ q w)
      (twinAnchorCouplingQ q w)ᵀ (twinAnchorAnchorMatrix q w)
  Matrix.fromBlocks (twinAnchorPathMatrixA w) E₁ ((2 : ℤ) • E₁ᵀ) H₁

/-- Definitional expansion of `twinAnchorFirstPeelMatrix`. -/
theorem twinAnchorFirstPeelMatrix_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    twinAnchorFirstPeelMatrix q w =
      Matrix.fromBlocks (twinAnchorPathMatrixA w)
        (Matrix.of fun i ↦ Sum.elim (0 : Fin (m - 1) ⊕ Fin (m - 1) → ℤ)
          (twinAnchorCouplingP q w i))
        ((2 : ℤ) • (Matrix.of fun i ↦ Sum.elim (0 : Fin (m - 1) ⊕ Fin (m - 1) → ℤ)
          (twinAnchorCouplingP q w i))ᵀ)
        (twoCopyBlockMatrix (twinAnchorPathMatrixB w) (twinAnchorCouplingQ q w)
          (twinAnchorCouplingQ q w)ᵀ (twinAnchorAnchorMatrix q w)) := rfl

/-- The `3 × 3` integer remainder block matrix obtained after peeling off both
`(twinAnchorPathMatrixA w).det` and `(twinAnchorPathMatrixB w).det`. -/
noncomputable def twinAnchorRemainderMatrix {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    Matrix (Fin (m - 1) ⊕ (Fin m ⊕ Fin q)) (Fin (m - 1) ⊕ (Fin m ⊕ Fin q)) ℤ :=
  let E₂ : Matrix (Fin (m - 1)) (Fin m ⊕ Fin q) ℤ :=
    Matrix.of fun j ↦ Sum.elim 0 (twinAnchorCouplingQ q w j)
  let H₂ : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℤ :=
    Matrix.fromBlocks (twinAnchorPathMatrixA w) (twinAnchorCouplingP q w)
      ((2 : ℤ) • (twinAnchorCouplingP q w)ᵀ) (twinAnchorAnchorMatrix q w)
  Matrix.fromBlocks (twinAnchorPathMatrixB w) E₂ ((2 : ℤ) • E₂ᵀ) H₂

/-- Definitional expansion of `SpanningTreeSpectrum.twinAnchorRemainderMatrix`. -/
theorem twinAnchorRemainderMatrix_def {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    twinAnchorRemainderMatrix q w =
      Matrix.fromBlocks (twinAnchorPathMatrixB w)
        (Matrix.of fun j ↦ Sum.elim (0 : Fin m → ℤ) (twinAnchorCouplingQ q w j))
        ((2 : ℤ) • (Matrix.of fun j ↦ Sum.elim (0 : Fin m → ℤ) (twinAnchorCouplingQ q w j))ᵀ)
        (Matrix.fromBlocks (twinAnchorPathMatrixA w) (twinAnchorCouplingP q w)
          ((2 : ℤ) • (twinAnchorCouplingP q w)ᵀ) (twinAnchorAnchorMatrix q w)) := rfl

private lemma sum_pathGraph_ones {r : ℕ} (i : Fin r) :
    (∑ k : Fin r, if (SimpleGraph.pathGraph r).Adj k i then (1 : ℤ) else 0) =
      (pathEndpointDeg r i.1 : ℤ) := by
  have hdeg := degree_pathGraph_eq_pathEndpointDeg i
  rw [SimpleGraph.degree] at hdeg
  have hcard : (∑ k : Fin r, if (SimpleGraph.pathGraph r).Adj k i then (1 : ℤ) else 0) =
      (((SimpleGraph.pathGraph r).neighborFinset i).card : ℤ) := by
    rw [Finset.sum_boole]
    congr 2
    ext k
    simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
  rw [hcard, hdeg]

private lemma sum_anchors_ones {q : ℕ} {k : ℤ} (hk0 : 0 ≤ k) (hkq : k ≤ q) :
    (∑ t : Fin q, if (t.1 : ℤ) < k then (1 : ℤ) else 0) = k := by
  rw [Finset.sum_boole]
  exact card_anchors_lt_eq hk0 hkq

private lemma weightedLapMatrix_diag_eq {m q : ℕ} (w : Fin m → ℤ) (v : TwinAnchorVertex m q) :
    SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ)) v v =
      (if (twinAnchorGraph q w).Adj .root v then 1 else 0) +
      ((∑ t : Fin q, if (twinAnchorGraph q w).Adj (.anchor t) v then 1 else 0) +
        (((∑ k : Fin m, if (twinAnchorGraph q w).Adj (.pathU k) v then 1 else 0) +
          (∑ k : Fin m, if (twinAnchorGraph q w).Adj (.pathV k) v then 1 else 0)) +
          ((∑ k : Fin (m - 1), if (twinAnchorGraph q w).Adj (.pathU' k) v then 1 else 0) +
            (∑ k : Fin (m - 1), if (twinAnchorGraph q w).Adj (.pathV' k) v then 1 else 0)))) := by
  rw [SimpleGraph.weightedLapMatrix_apply_same,
    ← Equiv.sum_comp (twinAnchorVertexEquiv m q).symm]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, twinAnchorVertexEquiv_symm_inl,
    twinAnchorVertexEquiv_symm_inr_inl, twinAnchorVertexEquiv_symm_inr_inr_inl_inl,
    twinAnchorVertexEquiv_symm_inr_inr_inl_inr, twinAnchorVertexEquiv_symm_inr_inr_inr_inl,
    twinAnchorVertexEquiv_symm_inr_inr_inr_inr]
  rfl

private lemma weightedLapMatrix_diag_pathU {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) (i : Fin m) :
    SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
        (.pathU i) (.pathU i) = w i := by
  rw [weightedLapMatrix_diag_eq]
  have hdeg_le : pathEndpointDeg m i.1 ≤ 2 := pathEndpointDeg_le_two m i.1
  have hdeg_ge : 1 ≤ pathEndpointDeg m i.1 := one_le_pathEndpointDeg (by omega) i.isLt
  have hwi := hw i
  have hroot : (if (twinAnchorGraph q w).Adj .root (.pathU i) then (1 : ℤ) else 0) = 0 := rfl
  have hpV : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathV k) (.pathU i) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpU' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathU' k) (.pathU i) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpV' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathV' k) (.pathU i) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hanch : (∑ t : Fin q,
      if (twinAnchorGraph q w).Adj (.anchor t) (.pathU i) then (1 : ℤ) else 0) =
        w i - (pathEndpointDeg m i.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_anchor_pathU]
    exact sum_anchors_ones (by omega) (by omega)
  have hpU : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathU k) (.pathU i) then (1 : ℤ) else 0) =
        (pathEndpointDeg m i.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_pathU_pathU]
    exact sum_pathGraph_ones i
  rw [hroot, hanch, hpU, hpV, hpU', hpV']
  ring

private lemma weightedLapMatrix_diag_pathV {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) (i : Fin m) :
    SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
        (.pathV i) (.pathV i) = w i := by
  rw [weightedLapMatrix_diag_eq]
  have hdeg_le : pathEndpointDeg m i.1 ≤ 2 := pathEndpointDeg_le_two m i.1
  have hdeg_ge : 1 ≤ pathEndpointDeg m i.1 := one_le_pathEndpointDeg (by omega) i.isLt
  have hwi := hw i
  have hroot : (if (twinAnchorGraph q w).Adj .root (.pathV i) then (1 : ℤ) else 0) = 0 := rfl
  have hpU : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathU k) (.pathV i) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpU' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathU' k) (.pathV i) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpV' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathV' k) (.pathV i) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hanch : (∑ t : Fin q,
      if (twinAnchorGraph q w).Adj (.anchor t) (.pathV i) then (1 : ℤ) else 0) =
        w i - (pathEndpointDeg m i.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_anchor_pathV]
    exact sum_anchors_ones (by omega) (by omega)
  have hpV : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathV k) (.pathV i) then (1 : ℤ) else 0) =
        (pathEndpointDeg m i.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_pathV_pathV]
    exact sum_pathGraph_ones i
  rw [hroot, hanch, hpU, hpV, hpU', hpV']
  ring

private lemma weightedLapMatrix_diag_pathU' {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) (j : Fin (m - 1)) :
    SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
        (.pathU' j) (.pathU' j) = w (Fin.castLE (Nat.sub_le m 1) j) := by
  rw [weightedLapMatrix_diag_eq]
  have hdeg_le : pathEndpointDeg (m - 1) j.1 ≤ 2 := pathEndpointDeg_le_two (m - 1) j.1
  have hdeg_ge : 1 ≤ pathEndpointDeg (m - 1) j.1 := one_le_pathEndpointDeg (by omega) j.isLt
  have hwj := hw (Fin.castLE (Nat.sub_le m 1) j)
  have hroot : (if (twinAnchorGraph q w).Adj .root (.pathU' j) then (1 : ℤ) else 0) = 0 := rfl
  have hpU : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathU k) (.pathU' j) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpV : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathV k) (.pathU' j) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpV' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathV' k) (.pathU' j) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hanch : (∑ t : Fin q,
      if (twinAnchorGraph q w).Adj (.anchor t) (.pathU' j) then (1 : ℤ) else 0) =
        w (Fin.castLE (Nat.sub_le m 1) j) - (pathEndpointDeg (m - 1) j.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_anchor_pathU']
    exact sum_anchors_ones (by omega) (by omega)
  have hpU' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathU' k) (.pathU' j) then (1 : ℤ) else 0) =
        (pathEndpointDeg (m - 1) j.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_pathU'_pathU']
    exact sum_pathGraph_ones j
  rw [hroot, hanch, hpU, hpV, hpU', hpV']
  ring

private lemma weightedLapMatrix_diag_pathV' {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) (j : Fin (m - 1)) :
    SimpleGraph.weightedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ))
        (.pathV' j) (.pathV' j) = w (Fin.castLE (Nat.sub_le m 1) j) := by
  rw [weightedLapMatrix_diag_eq]
  have hdeg_le : pathEndpointDeg (m - 1) j.1 ≤ 2 := pathEndpointDeg_le_two (m - 1) j.1
  have hdeg_ge : 1 ≤ pathEndpointDeg (m - 1) j.1 := one_le_pathEndpointDeg (by omega) j.isLt
  have hwj := hw (Fin.castLE (Nat.sub_le m 1) j)
  have hroot : (if (twinAnchorGraph q w).Adj .root (.pathV' j) then (1 : ℤ) else 0) = 0 := rfl
  have hpU : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathU k) (.pathV' j) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpV : (∑ k : Fin m,
      if (twinAnchorGraph q w).Adj (.pathV k) (.pathV' j) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hpU' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathU' k) (.pathV' j) then (1 : ℤ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ rfl
  have hanch : (∑ t : Fin q,
      if (twinAnchorGraph q w).Adj (.anchor t) (.pathV' j) then (1 : ℤ) else 0) =
        w (Fin.castLE (Nat.sub_le m 1) j) - (pathEndpointDeg (m - 1) j.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_anchor_pathV']
    exact sum_anchors_ones (by omega) (by omega)
  have hpV' : (∑ k : Fin (m - 1),
      if (twinAnchorGraph q w).Adj (.pathV' k) (.pathV' j) then (1 : ℤ) else 0) =
        (pathEndpointDeg (m - 1) j.1 : ℤ) := by
    simp only [twinAnchorGraph_adj_pathV'_pathV']
    exact sum_pathGraph_ones j
  rw [hroot, hanch, hpU, hpV, hpU', hpV']
  ring

private lemma pathBlock_entry_eq {r m : ℕ} (w : Fin m → ℤ) (i j : Fin r) (hij : i ≠ j) :
    (if (SimpleGraph.pathGraph r).Adj i j then (-1 : ℤ) else 0) =
      tridiagContinuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) r i j := by
  have hval_ne : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
  rw [tridiagContinuant_apply, ite_eq_right hval_ne]
  simp only [SimpleGraph.pathGraph_adj]
  by_cases h1 : (i : ℕ) + 1 = j
  · simp [h1]
  · by_cases h2 : (j : ℕ) + 1 = i
    · simp [h2.symm]
    · have h2' : ¬ (i : ℕ) = (j : ℕ) + 1 := fun h ↦ h2 h.symm
      simp [h1, h2, h2']

private lemma reducedLapMatrix_pathA_entry {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) (u u' : Fin m ⊕ Fin m) :
    (reducedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ)) .root)
        (twinAnchorNonRootEquiv m q (Sum.inl u))
        (twinAnchorNonRootEquiv m q (Sum.inl u')) =
      Matrix.fromBlocks (twinAnchorPathMatrixA w) 0 0 (twinAnchorPathMatrixA w) u u' := by
  rcases u with i | i <;> rcases u' with i' | i'
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inl,
      Matrix.fromBlocks_apply₁₁]
    by_cases h : i = i'
    · subst h
      rw [weightedLapMatrix_diag_pathU hm hw i, twinAnchorPathMatrixA_def, tridiagContinuant_apply,
        ite_eq_left rfl, dite_eq_left i.isLt]
    · have hne : (TwinAnchorVertex.pathU i : TwinAnchorVertex m q) ≠ .pathU i' :=
        fun heq ↦ h (TwinAnchorVertex.pathU.inj heq)
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hne, twinAnchorPathMatrixA_def,
        ← pathBlock_entry_eq w i i' h]
      simp only [twinAnchorGraph_adj_pathU_pathU]
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inl,
      twinAnchorNonRootEquiv_inl_inr, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inr,
      twinAnchorNonRootEquiv_inl_inl, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inr,
      Matrix.fromBlocks_apply₂₂]
    by_cases h : i = i'
    · subst h
      rw [weightedLapMatrix_diag_pathV hm hw i, twinAnchorPathMatrixA_def, tridiagContinuant_apply,
        ite_eq_left rfl, dite_eq_left i.isLt]
    · have hne : (TwinAnchorVertex.pathV i : TwinAnchorVertex m q) ≠ .pathV i' :=
        fun heq ↦ h (TwinAnchorVertex.pathV.inj heq)
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hne, twinAnchorPathMatrixA_def,
        ← pathBlock_entry_eq w i i' h]
      simp only [twinAnchorGraph_adj_pathV_pathV]

private lemma reducedLapMatrix_inner_entry {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1)
    (b b' : (Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q) :
    (reducedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ)) .root)
        (twinAnchorNonRootEquiv m q (Sum.inr b))
        (twinAnchorNonRootEquiv m q (Sum.inr b')) =
      twoCopyBlockMatrix (twinAnchorPathMatrixB w) (twinAnchorCouplingQ q w)
        (twinAnchorCouplingQ q w)ᵀ (twinAnchorAnchorMatrix q w) b b' := by
  rcases b with (j | j) | t <;> rcases b' with (j' | j') | t'
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inl,
      twoCopyBlockMatrix_apply_inl_inl_inl_inl]
    by_cases h : j = j'
    · subst h
      rw [weightedLapMatrix_diag_pathU' hm hw j, twinAnchorPathMatrixB_def, tridiagContinuant_apply,
        ite_eq_left rfl, dite_eq_left (by omega)]
      rfl
    · have hne : (TwinAnchorVertex.pathU' j : TwinAnchorVertex m q) ≠ .pathU' j' :=
        fun heq ↦ h (TwinAnchorVertex.pathU'.inj heq)
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hne, twinAnchorPathMatrixB_def,
        ← pathBlock_entry_eq w j j' h]
      simp only [twinAnchorGraph_adj_pathU'_pathU']
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inl,
      twinAnchorNonRootEquiv_inr_inl_inr, twoCopyBlockMatrix_apply_inl_inl_inl_inr]
    exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inl,
      twinAnchorNonRootEquiv_inr_inr, twoCopyBlockMatrix_apply_inl_inl_inr,
      twinAnchorCouplingQ_apply]
    rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
    simp only [twinAnchorGraph_adj_pathU'_anchor]
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inr,
      twinAnchorNonRootEquiv_inr_inl_inl, twoCopyBlockMatrix_apply_inl_inr_inl_inl]
    exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inr,
      twoCopyBlockMatrix_apply_inl_inr_inl_inr]
    by_cases h : j = j'
    · subst h
      rw [weightedLapMatrix_diag_pathV' hm hw j, twinAnchorPathMatrixB_def, tridiagContinuant_apply,
        ite_eq_left rfl, dite_eq_left (by omega)]
      rfl
    · have hne : (TwinAnchorVertex.pathV' j : TwinAnchorVertex m q) ≠ .pathV' j' :=
        fun heq ↦ h (TwinAnchorVertex.pathV'.inj heq)
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ hne, twinAnchorPathMatrixB_def,
        ← pathBlock_entry_eq w j j' h]
      simp only [twinAnchorGraph_adj_pathV'_pathV']
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inr,
      twinAnchorNonRootEquiv_inr_inr, twoCopyBlockMatrix_apply_inl_inr_inr,
      twinAnchorCouplingQ_apply]
    rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
    simp only [twinAnchorGraph_adj_pathV'_anchor]
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inr,
      twinAnchorNonRootEquiv_inr_inl_inl, twoCopyBlockMatrix_apply_inr_inl_inl,
      Matrix.transpose_apply, twinAnchorCouplingQ_apply]
    rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
    simp only [twinAnchorGraph_adj_anchor_pathU']
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inr,
      twinAnchorNonRootEquiv_inr_inl_inr, twoCopyBlockMatrix_apply_inr_inl_inr,
      Matrix.transpose_apply, twinAnchorCouplingQ_apply]
    rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
    simp only [twinAnchorGraph_adj_anchor_pathV']
  · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inr,
      twoCopyBlockMatrix_apply_inr_inr, twinAnchorAnchorMatrix_apply]
    by_cases h : t = t'
    · subst h; simp
    · have hne : (TwinAnchorVertex.anchor t : TwinAnchorVertex m q) ≠ .anchor t' :=
        fun heq ↦ h (TwinAnchorVertex.anchor.inj heq)
      rw [ite_eq_right h]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ hne id

/-- **Block decomposition of the root-deleted Laplacian**: for `3 ≤ m` and `w` with entries in
`[2, q + 1]`, reindexing the reduced Laplacian of `twinAnchorGraph q w` at `root` along
`twinAnchorNonRootEquiv m q` yields `twinAnchorCofactorMatrix q w`. -/
theorem submatrix_reducedLapMatrix_twinAnchorGraph {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) :
    (reducedLapMatrix (twinAnchorGraph q w) (fun _ _ ↦ (1 : ℤ)) .root).submatrix
        (twinAnchorNonRootEquiv m q) (twinAnchorNonRootEquiv m q) =
      twinAnchorCofactorMatrix q w := by
  ext r c
  rw [Matrix.submatrix_apply, twinAnchorCofactorMatrix_def]
  rcases r with u | b <;> rcases c with u' | b'
  · rw [reducedLapMatrix_pathA_entry hm hw u u']
    rcases u with i | i <;> rcases u' with i' | i' <;> rfl
  · rcases u with i | i <;> rcases b' with (j' | j') | t'
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inl,
        twinAnchorNonRootEquiv_inr_inl_inl, twoCopyBlockMatrix_apply_inl_inl_inr,
        Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inl,
        twinAnchorNonRootEquiv_inr_inl_inr, twoCopyBlockMatrix_apply_inl_inl_inr,
        Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inl,
        twinAnchorNonRootEquiv_inr_inr, twoCopyBlockMatrix_apply_inl_inl_inr,
        Matrix.of_apply, Sum.elim_inr, twinAnchorCouplingP_apply]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
      simp only [twinAnchorGraph_adj_pathU_anchor]
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inr,
        twinAnchorNonRootEquiv_inr_inl_inl, twoCopyBlockMatrix_apply_inl_inr_inr,
        Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inr,
        twinAnchorNonRootEquiv_inr_inl_inr, twoCopyBlockMatrix_apply_inl_inr_inr,
        Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inl_inr,
        twinAnchorNonRootEquiv_inr_inr, twoCopyBlockMatrix_apply_inl_inr_inr,
        Matrix.of_apply, Sum.elim_inr, twinAnchorCouplingP_apply]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
      simp only [twinAnchorGraph_adj_pathV_anchor]
  · rcases b with (j | j) | t <;> rcases u' with i' | i'
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inl,
        twinAnchorNonRootEquiv_inl_inl, twoCopyBlockMatrix_apply_inr_inl_inl,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inl,
        twinAnchorNonRootEquiv_inl_inr, twoCopyBlockMatrix_apply_inr_inl_inr,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inr,
        twinAnchorNonRootEquiv_inl_inl, twoCopyBlockMatrix_apply_inr_inl_inl,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inl_inr,
        twinAnchorNonRootEquiv_inl_inr, twoCopyBlockMatrix_apply_inr_inl_inr,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inl, Pi.zero_apply]
      exact SimpleGraph.weightedLapMatrix_apply_of_not_adj _ _ (by rintro ⟨⟩) id
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inr,
        twinAnchorNonRootEquiv_inl_inl, twoCopyBlockMatrix_apply_inr_inl_inl,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr, twinAnchorCouplingP_apply]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
      simp only [twinAnchorGraph_adj_anchor_pathU]
    · simp only [reducedLapMatrix_apply, twinAnchorNonRootEquiv_inr_inr,
        twinAnchorNonRootEquiv_inl_inr, twoCopyBlockMatrix_apply_inr_inl_inr,
        Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr, twinAnchorCouplingP_apply]
      rw [SimpleGraph.weightedLapMatrix_apply_of_ne _ _ (by rintro ⟨⟩)]
      simp only [twinAnchorGraph_adj_anchor_pathV]
  · rw [twoCopyBlockMatrix_apply_inr_inr]
    exact reducedLapMatrix_inner_entry hm hw b b'

/-- **First twin-copy determinant peel**: `(twinAnchorCofactorMatrix q w).det` factors into
`(twinAnchorPathMatrixA w).det * (twinAnchorFirstPeelMatrix q w).det`. -/
theorem det_twinAnchorCofactorMatrix_eq_after_first_peel {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    (twinAnchorCofactorMatrix q w).det =
      (twinAnchorPathMatrixA w).det * (twinAnchorFirstPeelMatrix q w).det :=
  det_twoCopyBlockMatrix _ _ _ _

private def firstPeelPermEquiv (m q : ℕ) :
    ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ (Fin m ⊕ Fin q)) ≃
      (Fin m ⊕ ((Fin (m - 1) ⊕ Fin (m - 1)) ⊕ Fin q)) where
  toFun
    | Sum.inl jj => Sum.inr (Sum.inl jj)
    | Sum.inr (Sum.inl i) => Sum.inl i
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t)
  invFun
    | Sum.inl i => Sum.inr (Sum.inl i)
    | Sum.inr (Sum.inl jj) => Sum.inl jj
    | Sum.inr (Sum.inr t) => Sum.inr (Sum.inr t)
  left_inv x := by rcases x with jj | (i | t) <;> rfl
  right_inv y := by rcases y with i | (jj | t) <;> rfl

@[simp]
private lemma firstPeelPermEquiv_inl (m q : ℕ) (jj : Fin (m - 1) ⊕ Fin (m - 1)) :
    firstPeelPermEquiv m q (Sum.inl jj) = Sum.inr (Sum.inl jj) := rfl

@[simp]
private lemma firstPeelPermEquiv_inr_inl (m q : ℕ) (i : Fin m) :
    firstPeelPermEquiv m q (Sum.inr (Sum.inl i)) = Sum.inl i := rfl

@[simp]
private lemma firstPeelPermEquiv_inr_inr (m q : ℕ) (t : Fin q) :
    firstPeelPermEquiv m q (Sum.inr (Sum.inr t)) = Sum.inr (Sum.inr t) := rfl

/-- **Full twin-copy determinant factorization**: `(twinAnchorCofactorMatrix q w).det` equals
`(twinAnchorPathMatrixA w).det * (twinAnchorPathMatrixB w).det *
  (twinAnchorRemainderMatrix q w).det`. -/
theorem det_twinAnchorCofactorMatrix {m : ℕ} (q : ℕ) (w : Fin m → ℤ) :
    (twinAnchorCofactorMatrix q w).det =
      (twinAnchorPathMatrixA w).det * (twinAnchorPathMatrixB w).det *
        (twinAnchorRemainderMatrix q w).det := by
  rw [det_twinAnchorCofactorMatrix_eq_after_first_peel]
  let σ := firstPeelPermEquiv m q
  let E₂ : Matrix (Fin (m - 1)) (Fin m ⊕ Fin q) ℤ :=
    Matrix.of fun j ↦ Sum.elim 0 (twinAnchorCouplingQ q w j)
  let H₂ : Matrix (Fin m ⊕ Fin q) (Fin m ⊕ Fin q) ℤ :=
    Matrix.fromBlocks (twinAnchorPathMatrixA w) (twinAnchorCouplingP q w)
      ((2 : ℤ) • (twinAnchorCouplingP q w)ᵀ) (twinAnchorAnchorMatrix q w)
  have hperm : (twinAnchorFirstPeelMatrix q w).submatrix σ σ =
      twoCopyBlockMatrix (twinAnchorPathMatrixB w) E₂ E₂ᵀ H₂ := by
    ext r c
    rcases r with (j | j) | (i | t) <;> rcases c with (j' | j') | (i' | t') <;>
      simp [twinAnchorFirstPeelMatrix_def, σ, E₂, H₂, Function.swap]
  have hsecond : (twinAnchorFirstPeelMatrix q w).det =
      (twinAnchorPathMatrixB w).det * (twinAnchorRemainderMatrix q w).det := by
    rw [← Matrix.det_submatrix_equiv_self σ (twinAnchorFirstPeelMatrix q w), hperm,
      det_twoCopyBlockMatrix, twinAnchorRemainderMatrix_def]
  rw [hsecond, mul_assoc]

/-- Exact integer factorization of the spanning-tree count of `twinAnchorGraph q w` into
`continuantDivisor w * (twinAnchorRemainderMatrix q w).det`. -/
theorem spanningTreeCount_twinAnchorGraph_eq_mul_det {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) :
    (spanningTreeCount (twinAnchorGraph q w) : ℤ) =
      continuantDivisor w * (twinAnchorRemainderMatrix q w).det := by
  rw [← det_reducedLapMatrix_one_int (twinAnchorGraph q w) .root,
    ← Matrix.det_submatrix_equiv_self (twinAnchorNonRootEquiv m q),
    submatrix_reducedLapMatrix_twinAnchorGraph hm hw, det_twinAnchorCofactorMatrix,
    det_twinAnchorPathMatrixA, det_twinAnchorPathMatrixB, ← continuantDivisor_def]

/-- **Continuant divisibility of spanning-tree counts**: for `3 ≤ m` and every `w` with entries in
`[2, q + 1]`, the continuant product `continuantDivisor w` divides
`(spanningTreeCount (twinAnchorGraph q w) : ℤ)`. -/
theorem continuantDivisor_dvd_spanningTreeCount {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) :
    continuantDivisor w ∣ (spanningTreeCount (twinAnchorGraph q w) : ℤ) :=
  ⟨(twinAnchorRemainderMatrix q w).det, spanningTreeCount_twinAnchorGraph_eq_mul_det hm hw⟩

/-- Natural-number divisibility form of `continuantDivisor_dvd_spanningTreeCount`:
`(continuantDivisor w).natAbs ∣ spanningTreeCount (twinAnchorGraph q w)`. -/
theorem natAbs_continuantDivisor_dvd_spanningTreeCount {m q : ℕ} {w : Fin m → ℤ} (hm : 3 ≤ m)
    (hw : ∀ i, 2 ≤ w i ∧ w i ≤ (q : ℤ) + 1) :
    (continuantDivisor w).natAbs ∣ spanningTreeCount (twinAnchorGraph q w) :=
  Int.natAbs_dvd_natAbs.mpr (continuantDivisor_dvd_spanningTreeCount hm hw)

end DeterminantFactor

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness at `m = 3`, `q = 2`, `w = ![2, 3, 2]` (`13` vertices, padded
to `n = 15`): verifies connectivity, positive spanning-tree count,
`continuantDivisor ![2, 3, 2] = 40`, `40 ∣ τ(G_{![2, 3, 2]})`, and membership in
`spanningTreeSpectrum 15`. -/
theorem witness_twinAnchorGraph_fin_three :
    let w : Fin 3 → ℤ := ![2, 3, 2]
    Fintype.card (TwinAnchorVertex 3 2) = 13 ∧
      (twinAnchorGraph 2 w).Connected ∧
      0 < spanningTreeCount (twinAnchorGraph 2 w) ∧
      continuantDivisor w = 40 ∧
      (40 : ℤ) ∣ (spanningTreeCount (twinAnchorGraph 2 w) : ℤ) ∧
      spanningTreeCount (twinAnchorGraph 2 w) ∈ spanningTreeSpectrum 15 := by
  intro w
  have hw : ∀ i : Fin 3, 2 ≤ w i ∧ w i ≤ (2 : ℤ) + 1 := by
    intro i
    fin_cases i <;> dsimp only [w] <;> decide
  have hconn : (twinAnchorGraph 2 w).Connected :=
    connected_twinAnchorGraph (by decide) (by decide) (fun i ↦ (hw i).1)
  have hpos : 0 < spanningTreeCount (twinAnchorGraph 2 w) :=
    spanningTreeCount_pos hconn
  have hK2 : continuantPrefix w 2 = 5 := by
    rw [continuantPrefix_add_two w (by decide : 0 + 1 < 3),
      continuantPrefix_one w (by decide : 0 < 3), continuantPrefix_zero]
    dsimp only [w]
    decide
  have hK3 : continuantVec w = 8 := by
    rw [← continuantPrefix_eq_continuantVec_self,
      continuantPrefix_add_two w (by decide : 1 + 1 < 3), hK2,
      continuantPrefix_one w (by decide : 0 < 3)]
    dsimp only [w]
    decide
  have hD : continuantDivisor w = 40 := by
    rw [continuantDivisor_def, hK3, hK2]
    rfl
  have hdvd : (40 : ℤ) ∣ (spanningTreeCount (twinAnchorGraph 2 w) : ℤ) := by
    rw [← hD]
    exact continuantDivisor_dvd_spanningTreeCount (by decide) hw
  have hmem : spanningTreeCount (twinAnchorGraph 2 w) ∈ spanningTreeSpectrum 15 :=
    spanningTreeCount_twinAnchorGraph_mem_spectrum (by decide) (by decide) w (by decide)
  exact ⟨card_twinAnchorVertex (by decide), hconn, hpos, hD, hdvd, hmem⟩

end Witness

end Papers.arxiv_2605_25088
