module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik, Xian'an Jin, "Two
   conjectures on graphs and their edge-path matrices", arXiv:2608.15992,
   https://arxiv.org/abs/2608.15992. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15992.CirculantCactus

/-!
# Cone-Graph Lifting and Super $q$-Wheels

This module develops the cut-vertex, block, and edge-path matrix theory of graph cones
`SimpleGraph.coneGraph H` (`H ∨ K_1`) and specializes it to `superWheel m S`, circulant
wheels, and super $q$-wheels `Q_{m+1}^q` in Section 2 of Metrose Metsidik and Xian'an Jin,
"Two conjectures on graphs and their edge-path matrices" (`arXiv:2608.15992`).

## Main declarations

- **Cone-graph cut-vertex and block theorems**: `not_isCutVertex_coneGraph`,
  `isBlock_univ_coneGraph`, `blockCount_coneGraph`.
- **Cone-graph degree and edge-path matrix lifting**: `degree_coneGraph_some`,
  `edgePathMatrix_coneGraph_of_isRegularOfDegree`,
  `isKCactus_and_blockCount_eq_one_of_coneGraph`, and the regularity sharpness witness
  `sharpness_regularity_coneGraph_pathGraph_three`.
- **Specialization to `superWheel` and `IsSuperWheel`**:
  `edgePathMatrix_superWheel_of_coprime`,
  `isKCactus_and_blockCount_eq_one_of_superWheel_of_coprime`,
  `IsSuperWheel.isKCactus_and_blockCount_eq_one`, `IsSuperWheel.edgePathMatrix_eq`.
- **Non-complete positive witness**: `isSuperWheel_superWheel_six_witness` on
  `superWheel 6 {1, 3, 5}`.

## Source correspondence

Corresponds to the construction and structural properties of super $q$-wheels `Q_n^q` in
`arXiv:2608.15992` (Section 2).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_15992

open Finset Matrix SimpleGraph

section ConeGraphBlocks

/-- If `H` is connected, then no vertex of `SimpleGraph.coneGraph H` is a cut vertex. -/
theorem not_isCutVertex_coneGraph {W : Type*} {H : SimpleGraph W} (hH : H.Connected)
    (x : Option W) : ¬(SimpleGraph.coneGraph H).IsCutVertex x := by
  refine SimpleGraph.not_isCutVertex_of_preconnected_induce_compl ?_
  cases x with
  | none =>
    let φ : H →g (SimpleGraph.coneGraph H).induce ({(none : Option W)}ᶜ : Set (Option W)) :=
      { toFun := fun y ↦ ⟨some y, by simp⟩
        map_rel' := fun {a b} hab ↦ (SimpleGraph.coneGraph_adj_some_some H a b).mpr hab }
    refine hH.preconnected.map φ ?_
    rintro ⟨u, hu⟩
    cases u with
    | none => exact absurd rfl hu
    | some y => exact ⟨y, rfl⟩
  | some a =>
    let G' := (SimpleGraph.coneGraph H).induce ({some a}ᶜ : Set (Option W))
    let v₀ : ({some a}ᶜ : Set (Option W)) := ⟨none, by simp⟩
    have hreach : ∀ u : ({some a}ᶜ : Set (Option W)), G'.Reachable v₀ u := by
      rintro ⟨u, hu⟩
      cases u with
      | none => exact Reachable.rfl
      | some y => exact SimpleGraph.Adj.reachable (SimpleGraph.coneGraph_adj_none_some H y)
    intro u w
    exact (hreach u).symm.trans (hreach w)

/-- If `H` is connected, then `Set.univ` is a block of `SimpleGraph.coneGraph H`. -/
theorem isBlock_univ_coneGraph {W : Type*} {H : SimpleGraph W} (hH : H.Connected) :
    (SimpleGraph.coneGraph H).IsBlock Set.univ :=
  SimpleGraph.isBlock_univ_of_forall_not_isCutVertex (SimpleGraph.connected_coneGraph H)
    (not_isCutVertex_coneGraph hH)

/-- If `H` is connected, then `SimpleGraph.coneGraph H` consists of a single block. -/
theorem blockCount_coneGraph {W : Type*} {H : SimpleGraph W} (hH : H.Connected) :
    (SimpleGraph.coneGraph H).blockCount = 1 :=
  SimpleGraph.blockCount_eq_one_of_forall_not_isCutVertex (SimpleGraph.connected_coneGraph H)
    (not_isCutVertex_coneGraph hH)

end ConeGraphBlocks

section ConeGraphEdgePath

/-- In `SimpleGraph.coneGraph H`, every base vertex `some x` has degree `H.degree x + 1`. -/
theorem degree_coneGraph_some {W : Type*} {H : SimpleGraph W} (x : W)
    [Fintype (H.neighborSet x)] [Fintype ((SimpleGraph.coneGraph H).neighborSet (some x))] :
    (SimpleGraph.coneGraph H).degree (some x) = H.degree x + 1 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← Fintype.card_option]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun y ↦
        match y with
        | ⟨none, _⟩ => none
        | ⟨some z, hz⟩ => some ⟨z, (coneGraph_adj_some_some H x z).mp hz⟩
      invFun := fun z ↦
        match z with
        | none => ⟨none, coneGraph_adj_some_none H x⟩
        | some w => ⟨some w.1, (coneGraph_adj_some_some H x w.1).mpr w.2⟩
      left_inv := fun ⟨y, _⟩ ↦ by cases y <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }

private lemma isEdgeReachable_coneGraph_none_some {W : Type*} [Finite W] {H : SimpleGraph W}
    [H.LocallyFinite] {k : ℕ} (hreg : H.IsRegularOfDegree k) (x : W) :
    (SimpleGraph.coneGraph H).IsEdgeReachable (k + 1) none (some x) := by
  have := Fintype.ofFinite W
  classical
  intro F hF
  let S : Option {y : W // y ∈ H.neighborFinset x} → Finset (Sym2 (Option W))
    | none => {s(none, some x)}
    | some y => {s(none, some y.1), s(some y.1, some x)}
  have hdisj : Pairwise fun a b ↦ Disjoint (S a : Set (Sym2 (Option W))) (S b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro e hea heb
    simp only [Finset.mem_coe] at hea heb
    rcases a with _ | ⟨y₁, hy₁⟩ <;> rcases b with _ | ⟨y₂, hy₂⟩
    · exact hab rfl
    · simp only [S, Finset.mem_singleton, Finset.mem_insert] at hea heb
      rw [mem_neighborFinset] at hy₂
      rcases heb with rfl | rfl
      · exact hy₂.ne.symm (by simpa using hea)
      · simp at hea
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hea heb
      rw [mem_neighborFinset] at hy₁
      rcases hea with rfl | rfl
      · exact hy₁.ne.symm (by simpa using heb)
      · simp at heb
    · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hea heb
      rw [mem_neighborFinset] at hy₁ hy₂
      have hne : y₁ ≠ y₂ := fun heq ↦ hab (congrArg some (Subtype.ext heq))
      rcases hea with rfl | rfl <;> rcases heb with heq | heq
      · simp [hne] at heq
      · simp at heq
      · simp at heq
      · simp [hne, hy₁.ne.symm] at heq
  have hex : ∃ a, Disjoint (S a : Set (Sym2 (Option W))) F := by
    by_contra hall
    push Not at hall
    have hmem : ∀ a, ∃ e ∈ (S a : Set (Sym2 (Option W))), e ∈ F :=
      fun a ↦ Set.not_disjoint_iff.mp (hall a)
    choose f hfS hfF using hmem
    have hinj : Function.Injective f := fun a b hfab ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hfS a) (hfab ▸ hfS b)
    have hle : ENat.card (Option {y : W // y ∈ H.neighborFinset x}) ≤ F.encard := by
      rw [← hinj.encard_range]
      exact Set.encard_le_encard (Set.range_subset_iff.2 hfF)
    have hcard : ENat.card (Option {y : W // y ∈ H.neighborFinset x}) = ((k + 1 : ℕ) : ℕ∞) := by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_coe,
        H.card_neighborFinset_eq_degree, show H.degree x = k from by convert hreg.degree_eq x]
    rw [hcard] at hle
    exact hF.not_ge hle
  obtain ⟨a, ha⟩ := hex
  rcases a with _ | ⟨y, hy⟩
  · have hnot : s(none, some x) ∉ F := Set.disjoint_left.mp ha (by simp [S])
    exact Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_none_some H x, hnot⟩)
  · rw [mem_neighborFinset] at hy
    have h1 : s(none, some y) ∉ F := Set.disjoint_left.mp ha (by simp [S])
    have h2 : s(some y, some x) ∉ F := Set.disjoint_left.mp ha (by simp [S])
    have hr1 : ((coneGraph H).deleteEdges F).Reachable none (some y) :=
      Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_none_some H y, h1⟩)
    have hr2 : ((coneGraph H).deleteEdges F).Reachable (some y) (some x) :=
      Adj.reachable (deleteEdges_adj.mpr ⟨(coneGraph_adj_some_some H y x).mpr hy.symm, h2⟩)
    exact hr1.trans hr2

private lemma isEdgeReachable_coneGraph_some_some {W : Type*} [Finite W] [DecidableEq W]
    {H : SimpleGraph W} {k : ℕ} (hEP : edgePathMatrix H = k • offDiagOnes W)
    {x y : W} (hxy : x ≠ y) :
    (SimpleGraph.coneGraph H).IsEdgeReachable (k + 1) (some x) (some y) := by
  classical
  intro F hF
  by_cases hnone : s((none : Option W), some x) ∉ F ∧ s((none : Option W), some y) ∉ F
  · have hr1 : ((coneGraph H).deleteEdges F).Reachable (some x) none :=
      Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_some_none H x, by
        simpa [Sym2.eq_swap] using hnone.1⟩)
    have hr2 : ((coneGraph H).deleteEdges F).Reachable none (some y) :=
      Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_none_some H y, hnone.2⟩)
    exact hr1.trans hr2
  · push Not at hnone
    let e_ap : Sym2 (Option W) :=
      if s((none : Option W), some x) ∈ F then s(none, some x) else s(none, some y)
    have heap_F : e_ap ∈ F := by
      by_cases hx : s((none : Option W), some x) ∈ F
      · simp [e_ap, hx]
      · simp [e_ap, hx, hnone hx]
    let F₀ : Set (Sym2 W) := Sym2.map (Option.some : W → Option W) ⁻¹' F
    have heap_not : e_ap ∉ Sym2.map (Option.some : W → Option W) '' F₀ := by
      rintro ⟨e, -, he⟩
      induction e using Sym2.ind with | _ a b =>
        dsimp only [e_ap] at he
        split_ifs at he <;> simp at he
    have hsub : insert e_ap (Sym2.map (Option.some : W → Option W) '' F₀) ⊆ F := by
      intro e he
      rcases Set.mem_insert_iff.mp he with rfl | ⟨e', he', rfl⟩
      · exact heap_F
      · exact he'
    have hF₀_lt : F₀.encard < (k : ℕ∞) := by
      have h1 : F₀.encard + 1 ≤ F.encard := by
        calc F₀.encard + 1
            = (Sym2.map (Option.some : W → Option W) '' F₀).encard + 1 := by
              rw [(Sym2.map.injective (Option.some_injective W)).encard_image F₀]
          _ = (insert e_ap (Sym2.map (Option.some : W → Option W) '' F₀)).encard :=
              (Set.encard_insert_of_notMem heap_not).symm
          _ ≤ F.encard := Set.encard_le_encard hsub
      have hlt : F₀.encard + 1 < (k : ℕ∞) + 1 :=
        lt_of_le_of_lt h1 (by simpa [Nat.cast_add, Nat.cast_one] using hF)
      exact (ENat.add_lt_add_iff_right ENat.one_ne_top).mp hlt
    have hk : H.IsEdgeReachable k x y := by
      rw [← le_edgePathMatrix_iff_isEdgeReachable H hxy k,
        (edgePathMatrix_eq_smul_offDiagOnes_iff H k).mp hEP x y hxy]
    have hreach₀ : (H.deleteEdges F₀).Reachable x y := hk hF₀_lt
    let φ : H.deleteEdges F₀ →g (coneGraph H).deleteEdges F :=
      { toFun := Option.some
        map_rel' := fun {a b} hab ↦ by
          rw [deleteEdges_adj] at hab ⊢
          exact ⟨(coneGraph_adj_some_some H a b).mpr hab.1, hab.2⟩ }
    exact hreach₀.map φ

/-- If `H` is `k`-regular with `edgePathMatrix H = k • offDiagOnes W`, then
`edgePathMatrix (SimpleGraph.coneGraph H) = (k + 1) • offDiagOnes (Option W)`. -/
theorem edgePathMatrix_coneGraph_of_isRegularOfDegree {W : Type*} [Finite W] [DecidableEq W]
    {H : SimpleGraph W} [H.LocallyFinite] {k : ℕ} (hreg : H.IsRegularOfDegree k)
    (hEP : edgePathMatrix H = k • offDiagOnes W) :
    edgePathMatrix (SimpleGraph.coneGraph H) = (k + 1) • offDiagOnes (Option W) := by
  have := Fintype.ofFinite W
  classical
  rw [edgePathMatrix_eq_smul_offDiagOnes_iff]
  intro u v huv
  have hle : edgePathMatrix (coneGraph H) u v ≤ k + 1 := by
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some y =>
        rw [edgePathMatrix_symm]
        have hdeg := edgePathMatrix_le_degree (coneGraph H) (u := some y) none
        rw [degree_coneGraph_some y, show H.degree y = k from by convert hreg.degree_eq y] at hdeg
        exact hdeg
    | some x =>
      have hdeg := edgePathMatrix_le_degree (coneGraph H) (u := some x) v
      rw [degree_coneGraph_some x, show H.degree x = k from by convert hreg.degree_eq x] at hdeg
      exact hdeg
  have hge : k + 1 ≤ edgePathMatrix (coneGraph H) u v := by
    rw [le_edgePathMatrix_iff_isEdgeReachable (coneGraph H) huv (k + 1)]
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some y => exact isEdgeReachable_coneGraph_none_some hreg y
    | some x =>
      cases v with
      | none => exact (isEdgeReachable_coneGraph_none_some hreg x).symm
      | some y =>
        have hxy : x ≠ y := fun heq ↦ huv (congrArg some heq)
        exact isEdgeReachable_coneGraph_some_some hEP hxy
  omega

/-- If `H` is connected and `k`-regular with `edgePathMatrix H = k • offDiagOnes W`, then
`SimpleGraph.coneGraph H` is a `(k + 1)`-cactus consisting of a single block. -/
theorem isKCactus_and_blockCount_eq_one_of_coneGraph {W : Type*} [Finite W] {H : SimpleGraph W}
    [H.LocallyFinite] {k : ℕ} (hconn : H.Connected) (hreg : H.IsRegularOfDegree k)
    (hEP : by classical exact edgePathMatrix H = k • offDiagOnes W) :
    IsKCactus (SimpleGraph.coneGraph H) (k + 1) ∧ (SimpleGraph.coneGraph H).blockCount = 1 := by
  classical
  refine ⟨edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus (SimpleGraph.connected_coneGraph H) ?_,
    blockCount_coneGraph hconn⟩
  exact edgePathMatrix_coneGraph_of_isRegularOfDegree hreg hEP

/-- Sharpness witness for the regularity hypothesis in
`edgePathMatrix_coneGraph_of_isRegularOfDegree`: `pathGraph 3` is a connected `1`-cactus with
`edgePathMatrix (pathGraph 3) = 1 • offDiagOnes (Fin 3)`, yet `¬ (pathGraph 3).IsRegularOfDegree 1`
and `edgePathMatrix (SimpleGraph.coneGraph (pathGraph 3))` is not `2 • offDiagOnes (Option (Fin 3))`
(nor any scalar multiple `q • offDiagOnes (Option (Fin 3))`). -/
theorem sharpness_regularity_coneGraph_pathGraph_three :
    IsKCactus (pathGraph 3) 1 ∧ (pathGraph 3).Connected ∧
      edgePathMatrix (pathGraph 3) = 1 • offDiagOnes (Fin 3) ∧
      ¬(pathGraph 3).IsRegularOfDegree 1 ∧
      edgePathMatrix (SimpleGraph.coneGraph (pathGraph 3)) ≠ 2 • offDiagOnes (Option (Fin 3)) ∧
      ∀ q : ℕ, edgePathMatrix (SimpleGraph.coneGraph (pathGraph 3)) ≠
        q • offDiagOnes (Option (Fin 3)) := by
  have hEP : edgePathMatrix (pathGraph 3) = 1 • offDiagOnes (Fin 3) := by
    rw [one_smul]
    exact (isTree_iff_edgePathMatrix_eq_offDiagOnes (pathGraph 3)).mp (isTree_pathGraph_add_one 2)
  have hKC : IsKCactus (pathGraph 3) 1 :=
    edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus connected_pathGraph_three hEP
  have hnotreg : ¬(pathGraph 3).IsRegularOfDegree 1 := by
    intro hreg
    have hdeg : (pathGraph 3).degree 1 = 1 := hreg 1
    have hdeg2 : (pathGraph 3).degree 1 = 2 := by decide
    omega
  have h3_le : 3 ≤ edgePathMatrix (coneGraph (pathGraph 3)) none (some 1) := by
    rw [le_edgePathMatrix_iff_isEdgeReachable (coneGraph (pathGraph 3)) (by simp) 3]
    intro F hF
    let S : Fin 3 → Finset (Sym2 (Option (Fin 3)))
      | 0 => {s(none, some 1)}
      | 1 => {s(none, some 0), s(some 0, some 1)}
      | 2 => {s(none, some 2), s(some 2, some 1)}
    have hdisj : Pairwise fun i j ↦ Disjoint (S i : Set (Sym2 (Option (Fin 3)))) (S j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro e hei hej
      fin_cases i <;> fin_cases j <;>
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hei hej
      · exact absurd rfl hij
      · rcases hej with h | h <;> rw [hei] at h <;> simp at h
      · rcases hej with h | h <;> rw [hei] at h <;> simp at h
      · rcases hei with h | h <;> rw [hej] at h <;> simp at h
      · exact absurd rfl hij
      · rcases hei with rfl | rfl <;> rcases hej with h | h <;> simp at h
      · rcases hei with h | h <;> rw [hej] at h <;> simp at h
      · rcases hei with rfl | rfl <;> rcases hej with h | h <;> simp at h
      · exact absurd rfl hij
    have hex : ∃ i, Disjoint (S i : Set (Sym2 (Option (Fin 3)))) F := by
      by_contra hall
      push Not at hall
      have hmem : ∀ i, ∃ e ∈ (S i : Set (Sym2 (Option (Fin 3)))), e ∈ F :=
        fun i ↦ Set.not_disjoint_iff.mp (hall i)
      choose f hfS hfF using hmem
      have hinj : Function.Injective f := fun i j hfij ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (hfS i) (hfij ▸ hfS j)
      have hle : (3 : ℕ∞) ≤ F.encard := by
        calc (3 : ℕ∞) = ENat.card (Fin 3) := by simp
          _ = (Set.range f).encard := hinj.encard_range.symm
          _ ≤ F.encard := Set.encard_le_encard (Set.range_subset_iff.2 hfF)
      exact hF.not_ge hle
    obtain ⟨i, hi⟩ := hex
    fin_cases i
    · have h0 : s((none : Option (Fin 3)), some 1) ∉ F :=
        Set.disjoint_left.mp hi (by simp [S])
      exact Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_none_some _ 1, h0⟩)
    · have h1a : s((none : Option (Fin 3)), some 0) ∉ F :=
        Set.disjoint_left.mp hi (by simp [S])
      have h1b : s(some (0 : Fin 3), some 1) ∉ F :=
        Set.disjoint_left.mp hi (by simp [S])
      have r1 : ((coneGraph (pathGraph 3)).deleteEdges F).Reachable none (some 0) :=
        Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_none_some _ 0, h1a⟩)
      have r2 : ((coneGraph (pathGraph 3)).deleteEdges F).Reachable (some 0) (some 1) :=
        Adj.reachable (deleteEdges_adj.mpr
          ⟨(coneGraph_adj_some_some _ 0 1).mpr (by decide), h1b⟩)
      exact r1.trans r2
    · have h2a : s((none : Option (Fin 3)), some 2) ∉ F :=
        Set.disjoint_left.mp hi (by simp [S])
      have h2b : s(some (2 : Fin 3), some 1) ∉ F :=
        Set.disjoint_left.mp hi (by simp [S])
      have r1 : ((coneGraph (pathGraph 3)).deleteEdges F).Reachable none (some 2) :=
        Adj.reachable (deleteEdges_adj.mpr ⟨coneGraph_adj_none_some _ 2, h2a⟩)
      have r2 : ((coneGraph (pathGraph 3)).deleteEdges F).Reachable (some 2) (some 1) :=
        Adj.reachable (deleteEdges_adj.mpr
          ⟨(coneGraph_adj_some_some _ 2 1).mpr (by decide), h2b⟩)
      exact r1.trans r2
  have hle_2 : edgePathMatrix (coneGraph (pathGraph 3)) (some 0) (some 2) ≤ 2 := by
    have hdeg := edgePathMatrix_le_degree (coneGraph (pathGraph 3)) (u := some 0) (some 2)
    have hdeg0 : (pathGraph 3).degree 0 = 1 := by decide
    rwa [degree_coneGraph_some 0, hdeg0] at hdeg
  have hnot_q : ∀ q : ℕ,
      edgePathMatrix (coneGraph (pathGraph 3)) ≠ q • offDiagOnes (Option (Fin 3)) := by
    intro q hq
    have h1 := (edgePathMatrix_eq_smul_offDiagOnes_iff _ q).mp hq none (some 1) (by simp)
    have h2 := (edgePathMatrix_eq_smul_offDiagOnes_iff _ q).mp hq (some 0) (some 2) (by decide)
    omega
  exact ⟨hKC, connected_pathGraph_three, hEP, hnotreg, hnot_q 2, hnot_q⟩

end ConeGraphEdgePath

section SuperWheelSpecialization

/-- If `2 ≤ m`, `S` is a valid connection set, and `S` contains `i` coprime to `m`, then
`edgePathMatrix (superWheel m S) = (S.card + 1) • offDiagOnes (Option (ZMod m))`. -/
theorem edgePathMatrix_superWheel_of_coprime {m i : ℕ} (hm : 2 ≤ m)
    (hi : Nat.Coprime i m) {S : Finset (ZMod m)} (hS : IsValidConnectionSet m S)
    (hiS : (i : ZMod m) ∈ S) :
    edgePathMatrix (superWheel m S) = (S.card + 1) • offDiagOnes (Option (ZMod m)) := by
  have : NeZero m := ⟨by omega⟩
  rw [superWheel_def]
  exact edgePathMatrix_coneGraph_of_isRegularOfDegree
    (isRegularOfDegree_circulantGraphFin m hS)
    (edgePathMatrix_circulantGraphFin_of_coprime hm hi hS hiS)

/-- If `2 ≤ m`, `S` is a valid connection set, and `S` contains `i` coprime to `m`, then
`superWheel m S` is an `(S.card + 1)`-cactus consisting of a single block. -/
theorem isKCactus_and_blockCount_eq_one_of_superWheel_of_coprime {m i : ℕ}
    (hm : 2 ≤ m) (hi : Nat.Coprime i m) {S : Finset (ZMod m)} (hS : IsValidConnectionSet m S)
    (hiS : (i : ZMod m) ∈ S) :
    IsKCactus (superWheel m S) (S.card + 1) ∧ (superWheel m S).blockCount = 1 := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨edgePathMatrix_eq_smul_offDiagOnes_imp_isKCactus (connected_superWheel m S)
    (edgePathMatrix_superWheel_of_coprime hm hi hS hiS), ?_⟩
  rw [superWheel_def]
  exact blockCount_coneGraph (connected_circulantGraphFin_of_coprime hm hi hiS)

/-- Every circulant wheel is connected. -/
theorem IsCirculantWheel.connected {W : Type*} {G : SimpleGraph W} {q : ℕ}
    (h : IsCirculantWheel G q) : G.Connected := by
  obtain ⟨m, S, -, -, -, ⟨e⟩⟩ := h
  exact e.connected_iff.mpr (connected_superWheel m S)

/-- Every super `$q$-wheel` is a single-block `$q$-cactus`. -/
theorem IsSuperWheel.isKCactus_and_blockCount_eq_one {W : Type*}
    {G : SimpleGraph W} {q : ℕ} (h : IsSuperWheel G q) :
    IsKCactus G q ∧ G.blockCount = 1 := by
  obtain ⟨m, S, hm3, hS, hcard, hl, -, ⟨e⟩⟩ := h
  have ⟨hKC, hbc⟩ := isKCactus_and_blockCount_eq_one_of_superWheel_of_coprime
    (by omega) (coprime_circulantParamL hm3) hS hl
  rw [hcard] at hKC
  exact ⟨(IsKCactus.iso e q).mpr hKC, e.blockCount_eq.symm.trans hbc⟩

/-- Every super `$q$-wheel` has edge-path matrix `q • offDiagOnes W`. -/
theorem IsSuperWheel.edgePathMatrix_eq {W : Type*} [Finite W] [DecidableEq W]
    {G : SimpleGraph W} {q : ℕ} (h : IsSuperWheel G q) :
    edgePathMatrix G = q • offDiagOnes W :=
  h.isKCactus_and_blockCount_eq_one.1.edgePathMatrix_eq

/-- Non-complete positive witness: `superWheel 6 {1, 3, 5}` is a `7`-vertex non-complete
super `$4$-wheel`, a single-block `$4$-cactus`, and attains `2 * |E(G)| = (4 + 1) * (n - 1)`. -/
theorem isSuperWheel_superWheel_six_witness :
    IsSuperWheel (superWheel 6 {1, 3, 5}) 4 ∧
      IsKCactus (superWheel 6 {1, 3, 5}) 4 ∧
      (superWheel 6 {1, 3, 5}).blockCount = 1 ∧
      2 * (superWheel 6 {1, 3, 5}).edgeSet.ncard =
        (4 + 1) * (Nat.card (Option (ZMod 6)) - 1) ∧
      ¬(superWheel 6 {1, 3, 5}).Adj (some 0) (some 2) := by
  have hSW : IsSuperWheel (superWheel 6 {1, 3, 5}) 4 := by
    refine ⟨6, {1, 3, 5}, by decide, ⟨by decide, by decide⟩, by decide, ?_, ?_, ⟨Iso.refl⟩⟩
    · simp [circulantParamL_def]
    · intro _
      simp [circulantParamR_def]
  obtain ⟨hKC, hbc⟩ := hSW.isKCactus_and_blockCount_eq_one
  refine ⟨hSW, hKC, hbc, hSW.two_mul_ncard_edgeSet, ?_⟩
  decide

end SuperWheelSpecialization

end Papers.arxiv_2608_15992
