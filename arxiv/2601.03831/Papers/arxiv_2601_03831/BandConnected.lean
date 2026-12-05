module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Zheyu Wu, Shanpu Shen, Bruno
   Clerckx, "Low-Complexity Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory",
   arXiv:2601.03831 (v2), https://arxiv.org/abs/2601.03831. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2601_03831.PlanarConnected

/-!
# Band-Connected BD-RIS Architectures and Table I Summary

Formalizes the remainder of Section III (Proposition 4, Figure 2, and Table I) of *Low-Complexity
Planar Beyond-Diagonal RIS Architecture Design Using Graph Theory* (`arXiv:2601.03831v2`) by
M. Nerini, Z. Wu, S. Shen, and B. Clerckx:

1. **Figure 2 Recursive Planar Map Construction**:
   - Using `SimpleGraph.k3PlanarMap` and `SimpleGraph.TriangleFace.subdivide` from
     `PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSubdivision`, constructs a
     combinatorial `SimpleGraph.PlanarMap` on `example1Graph (n + 3)` with outer triangular face
     `(n, n + 1, n + 2)` for every $n \in \mathbb{N}$ (`example1PlanarMapAndTriangle`).
   - Transfers combinatorial planarity via `SimpleGraph.PlanarMap.isTopologicallyPlanar` to prove
     `(example1Graph N).IsTopologicallyPlanar` for all $N \in \mathbb{N}$
     (`isTopologicallyPlanar_example1Graph`).
2. **Proposition 4 (`\label{pro:band}`, $Q$-Band-Connected RIS)**:
   - For $Q \le 3$, subgraph monotonicity from `example1Graph N` yields planarity for all $N$
     (`isTopologicallyPlanar_bandConnectedGraph_of_le_three`).
   - For $Q \ge 4$ and $N \ge 5$, the first five vertices induce $K_5$
     (`not_isTopologicallyPlanar_bandConnectedGraph_of_four_le`), yielding
     `isPlanarConnectedFamily_bandConnectedGraph_iff`.
3. **Table I Consolidated Classification**:
   - Unified characterization across single-, forest-, tree- ($N \ge 1$), group-, fully-,
     $Q$-stem-, and $Q$-band-connected RIS architectures (`table1_planar_characterization`) together
     with the non-vacuity tree witness `table1_tree_witness`.

## Main declarations

* `Papers.arxiv_2601_03831.example1PlanarMapAndTriangle`
* `Papers.arxiv_2601_03831.isTopologicallyPlanar_example1Graph`
* `Papers.arxiv_2601_03831.isTopologicallyPlanar_bandConnectedGraph_of_le_three`
* `Papers.arxiv_2601_03831.not_isTopologicallyPlanar_bandConnectedGraph_of_four_le`
* `Papers.arxiv_2601_03831.isPlanarConnectedFamily_bandConnectedGraph_iff`
* `Papers.arxiv_2601_03831.table1_planar_characterization`
* `Papers.arxiv_2601_03831.table1_tree_witness`

## Source correspondence

* `main.tex` (`arXiv:2601.03831v2`), Section III:
  Proposition 4, Figure 2, and Table I.
-/

public section

namespace Papers.arxiv_2601_03831

open SimpleGraph

/-! ### 1. Figure 2 (`fig:example1`) Recursive Planar Map and Proposition 4 (`pro:band`) -/

section BandConnected

/-- **Figure 2 Inductive Construction**: for every $n : \mathbb{N}$,
`example1Graph (n + 3)` admits a combinatorial planar map with outer triangular face
`(n, n + 1, n + 2)`. -/
noncomputable def example1PlanarMapAndTriangle (n : ℕ) :
    Σ M : PlanarMap (example1Graph (n + 3)),
      TriangleFace M ⟨n, by omega⟩ ⟨n + 1, by omega⟩ ⟨n + 2, by omega⟩ := by
  induction n with
  | zero =>
    have heq : example1Graph 3 = completeGraph (Fin 3) :=
      example1Graph_eq_completeGraph_of_le_four (by omega)
    let iso : completeGraph (Fin 3) ≃g example1Graph 3 :=
      { toEquiv := Equiv.refl (Fin 3)
        map_rel_iff' := by intro u v; rw [heq]; rfl }
    exact ⟨k3PlanarMap.1.ofIso iso, k3PlanarMap.2.ofIso iso⟩
  | succ n ih =>
    obtain ⟨M_prev, T_prev⟩ := ih
    obtain ⟨G', M', hadj_iff, hfaces⟩ := T_prev.subdivide
    let e : Option (Fin (n + 3)) ≃ Fin (n + 4) := (finSuccEquivLast (n := n + 3)).symm
    let iso : G' ≃g example1Graph (n + 4) :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          rw [hadj_iff]
          rcases x with _ | u <;> rcases y with _ | v
          · simp [e]
          · rw [example1Graph_adj]
            simp only [e, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
              Fin.val_castSucc]
            constructor
            · rintro ⟨_, h1, h2⟩
              have hv : v.val < n + 3 := v.isLt
              rcases (by omega : v.val = n ∨ v.val = n + 1 ∨ v.val = n + 2) with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            · rintro (rfl | rfl | rfl) <;>
                exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega, by dsimp; omega⟩
          · rw [example1Graph_adj]
            simp only [e, finSuccEquivLast_symm_none, finSuccEquivLast_symm_some, Fin.val_last,
              Fin.val_castSucc]
            constructor
            · rintro ⟨_, h1, h2⟩
              have hu : u.val < n + 3 := u.isLt
              rcases (by omega : u.val = n ∨ u.val = n + 1 ∨ u.val = n + 2) with h | h | h
              · exact Or.inl (Fin.ext h)
              · exact Or.inr (Or.inl (Fin.ext h))
              · exact Or.inr (Or.inr (Fin.ext h))
            · rintro (rfl | rfl | rfl) <;>
                exact ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), by dsimp; omega, by dsimp; omega⟩
          · simp only [e, finSuccEquivLast_symm_some, example1Graph_adj, Fin.val_castSucc, ne_eq,
              Fin.castSucc_inj] }
    have htri' : TriangleFace (M'.ofIso iso)
        (iso (some ⟨n + 1, by omega⟩))
        (iso (some ⟨n + 2, by omega⟩))
        (iso none) := hfaces.1.some.ofIso iso
    have h0 : iso (some ⟨n + 1, by omega⟩) = ⟨n + 1, by omega⟩ := Fin.ext (by simp [iso, e])
    have h1 : iso (some ⟨n + 2, by omega⟩) = ⟨n + 2, by omega⟩ := Fin.ext (by simp [iso, e])
    have h2 : iso none = ⟨n + 3, by omega⟩ := Fin.ext (by simp [iso, e])
    refine ⟨M'.ofIso iso, ?_⟩
    rw [h0, h1, h2] at htri'
    exact htri'

private lemma example1Graph_preconnected (n : ℕ) : (example1Graph (n + 3)).Preconnected := by
  intro u v
  suffices h : ∀ k : ℕ, (hk : k < n + 3) → (example1Graph (n + 3)).Reachable 0 ⟨k, hk⟩ from
    (h u.val u.isLt).symm.trans (h v.val v.isLt)
  intro k
  induction k with
  | zero => intro _; exact .refl _
  | succ k ih =>
    intro hk
    refine (ih (Nat.lt_of_succ_lt hk)).trans (Adj.reachable ?_)
    rw [example1Graph_adj]
    refine ⟨Fin.ext_iff.ne.mpr (by dsimp; omega), ?_, ?_⟩ <;> dsimp <;> omega

/-- Every $3$-band-connected BD-RIS graph `example1Graph N` is topologically planar for all
$N \in \mathbb{N}$. -/
theorem isTopologicallyPlanar_example1Graph (N : ℕ) :
    (example1Graph N).IsTopologicallyPlanar := by
  by_cases hN : N ≤ 3
  · rw [example1Graph_eq_completeGraph_of_le_four (by omega)]
    exact isTopologicallyPlanar_of_card_le_four _ (by simpa using by omega)
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 3 := ⟨N - 3, by omega⟩
    exact (example1PlanarMapAndTriangle n).1.isTopologicallyPlanar (example1Graph_preconnected n)

/-- Every $Q$-band-connected BD-RIS graph with $Q \le 3$ is topologically planar for all
$N \in \mathbb{N}$. -/
theorem isTopologicallyPlanar_bandConnectedGraph_of_le_three {Q : ℕ} (hQ : Q ≤ 3) (N : ℕ) :
    (bandConnectedGraph Q N).IsTopologicallyPlanar :=
  (isTopologicallyPlanar_example1Graph N).mono (bandConnectedGraph_mono hQ N)

/-- For $Q \ge 4$ and $N \ge 5$, the first five vertices of `bandConnectedGraph Q N` span a copy of
$K_5$, so `bandConnectedGraph Q N` is not topologically planar. -/
theorem not_isTopologicallyPlanar_bandConnectedGraph_of_four_le {Q N : ℕ}
    (hQ : 4 ≤ Q) (hN : 5 ≤ N) :
    ¬ (bandConnectedGraph Q N).IsTopologicallyPlanar := by
  intro hP
  let emb : Copy (completeGraph (Fin 5)) (bandConnectedGraph Q N) :=
    { toHom :=
        { toFun := Fin.castLE hN
          map_rel' := by
            intro u v huv
            rw [bandConnectedGraph_adj]
            have hu : (Fin.castLE hN u).val < 5 := u.isLt
            have hv : (Fin.castLE hN v).val < 5 := v.isLt
            exact ⟨(Fin.castLE_injective hN).ne huv.ne, by omega, by omega⟩ }
      injective' := Fin.castLE_injective hN }
  exact not_isTopologicallyPlanar_completeGraph_fin5 (emb.isTopologicallyPlanar hP)

/-- **Proposition 4**: a $Q$-band-connected BD-RIS architecture is
planar-connected if and only if $Q \le 3$. -/
theorem isPlanarConnectedFamily_bandConnectedGraph_iff (Q : ℕ) :
    IsPlanarConnectedFamily (bandConnectedGraph Q) ↔ Q ≤ 3 := by
  refine ⟨fun h ↦ ?_, fun h N ↦ isTopologicallyPlanar_bandConnectedGraph_of_le_three h N⟩
  by_contra hlt
  push Not at hlt
  exact not_isTopologicallyPlanar_bandConnectedGraph_of_four_le hlt le_rfl (h 5)

end BandConnected

/-! ### 2. Table I (`tab:planar`) Summary -/

section TableI

/-- **Table I Consolidated Summary**: exact characterization of planar
connectedness for single-, forest-, tree- ($N \ge 1$), group-, fully-, $Q$-stem-, and
$Q$-band-connected BD-RIS architectures. -/
theorem table1_planar_characterization :
    IsPlanarConnectedFamily singleConnectedGraph ∧
      (∀ arch : ∀ N : ℕ, SimpleGraph (Fin N),
        (∀ N, (arch N).IsAcyclic) → IsPlanarConnectedFamily arch) ∧
      (∀ arch : ∀ N : ℕ, SimpleGraph (Fin N),
        (∀ N, 1 ≤ N → (arch N).IsTree) → IsPlanarConnectedFamily arch) ∧
      (∀ N_G : ℕ, IsPlanarConnectedFamily (groupConnectedGraph N_G) ↔ N_G ≤ 4) ∧
      ¬ IsPlanarConnectedFamily fullyConnectedGraph ∧
      (∀ Q : ℕ, IsPlanarConnectedFamily (stemConnectedGraph Q) ↔ Q ≤ 2) ∧
      (∀ Q : ℕ, IsPlanarConnectedFamily (bandConnectedGraph Q) ↔ Q ≤ 3) :=
  ⟨isPlanarConnectedFamily_singleConnectedGraph,
    fun _ h ↦ isPlanarConnectedFamily_of_forall_isAcyclic h,
    fun _ h ↦ isPlanarConnectedFamily_of_forall_isTree h,
    isPlanarConnectedFamily_groupConnectedGraph_iff,
    not_isPlanarConnectedFamily_fullyConnectedGraph,
    isPlanarConnectedFamily_stemConnectedGraph_iff,
    isPlanarConnectedFamily_bandConnectedGraph_iff⟩

/-- Non-vacuity witness for the tree-connected row of Table I (`stemConnectedGraph 1` is a tree
for every $N \ge 1$ and forms a planar-connected architecture family). -/
theorem table1_tree_witness :
    ∃ arch : ∀ N : ℕ, SimpleGraph (Fin N),
      (∀ N, 1 ≤ N → (arch N).IsTree) ∧ IsPlanarConnectedFamily arch :=
  ⟨stemConnectedGraph 1, fun _ hN ↦ isTree_stemConnectedGraph_one hN,
    isPlanarConnectedFamily_stemConnectedGraph_one_of_isTree⟩

end TableI

end Papers.arxiv_2601_03831
