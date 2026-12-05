module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Badih Ghazi, Cristóbal Guzmán, Pritish
   Kamath, Alexander Knop, Ravi Kumar, Pasin Manurangsi, "Fixed-Parameter Tractability of
   Private Synthetic Data Generation", arXiv:2606.11283, https://arxiv.org/abs/2606.11283.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11283.ROBDD
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeDecomposition.Bounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dynamic Programming and Tree Separators (arXiv:2606.11283)

Formalization of Appendix A.3 (`main.tex:1090-1108`) and Section 5 (`sec:dynamic_program_FPT`,
`main.tex:548-700`) of Ghazi, Guzmán, Kamath, Knop, Kumar, and Manurangsi (`arXiv:2606.11283`).
Section 6 (`sec:Gibbs_sampling`) is formalized in `GibbsSampler.lean`.

## Main definitions

* `graphBoundary`: external vertex boundary `∂(A)` (`main.tex:375`).
* `BagState`, `residuals`, `IsConsistent`, `localScore`, `valueFunc`: Section 5 dynamic
  programming objects (`main.tex:578-612`).
* `dpNiceTree`, `dpNiceTreeStateVisits`: literal Algorithm 2 (`alg:dp_nice_td`, `main.tex:625-687`)
  and its per-node state-enumeration work count.

## Main results

* `not_boundary_subset_inter_of_treeDecomp`, `treeDecomp_edge_separation`: Case-1 counterexample
  to the literal boundary wording in `lem:tree_decomposition` (`main.tex:1097`) and proof of the
  repaired edge-separation lemma (Cygan et al. Lemma 7.3).
* `scope_subset_subtreeVerts_of_forgotten`: sound scope containment for forgotten functions.
* `valueFunc_root_eq_semiringObj`: exact root evaluation of `def:value_function` (`main.tex:604`).
* `dpNiceTree_stepCount_bound`: **Theorem (`thm:run_time_dynamic_program`, `main.tex:694-700`)**
  proving the `2^w · O(w · (d + |F|))` state-visit bound via `CslibFrontier`'s
  `TreeDecomposition.exists_niceTreeDecomposition`.
* **Case-2 public refutations** (all on standard Lean axioms, accompanied by standing-hypothesis
  non-vacuity witness `orNiceTD_standing_hypotheses_witness`):
  * `not_scope_bag_function` (`lem:scope_bag_function`, `main.tex:1102-1108`)
  * `not_verify_residuals` (`cor:verify_residuals`, `main.tex:590-592`)
  * `not_dynamic_program_consistent_assignment` (`prop:dynamic_program_consistent_assignment`,
    `main.tex:615-622`)
  * `not_correctness_dyn_prog_sumProduct`, `not_correctness_dyn_prog_maxPlus`
    (`thm:correctness_dyn_prog`, `main.tex:689-691`).
-/

open scoped ENNReal NNReal BigOperators

public section

namespace Papers.arxiv_2606_11283

/-! ### Appendix A.3: Graph Boundary, Edge Separation, and Scope Lemmas -/

/-- External vertex boundary `∂(A) = {v ∈ V \ A : ∃ u ∈ A, {u, v} ∈ E}` (`main.tex:375`). -/
@[expose] def graphBoundary {V : Type*} (G : SimpleGraph V) (A : Set V) : Set V :=
  {v | v ∉ A ∧ ∃ u ∈ A, G.Adj u v}

/-- Case-1 counterexample to the literal statement `∂(A), ∂(B) ⊆ X_a ∩ X_b` in
`lem:tree_decomposition` (`main.tex:1097`) under the paper's definition of `∂(A)`
(`main.tex:375`): on the 3-vertex path `0 - 1 - 2` with bags `X_0 = {0, 1}` and `X_1 = {1, 2}`,
vertex `2` lies in `∂(A) \ (X_0 ∩ X_1)`. -/
theorem not_boundary_subset_inter_of_treeDecomp :
    ∃ (G : SimpleGraph (Fin 3)) (D : TreeDecomposition G (Fin 2)) (a b : Fin 2),
      D.tree.Adj a b ∧
      let Ta : Set (Fin 2) := {t | (D.tree.deleteEdges {s(a, b)}).Reachable t a}
      let A : Set (Fin 3) := {v | ∃ t ∈ Ta, v ∈ D.bag t}
      ∃ v : Fin 3, v ∈ graphBoundary G A ∧ v ∉ (D.bag a ∩ D.bag b : Finset (Fin 3)) := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      symm := ⟨fun u v h ↦ by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩ }
  let K2 : SimpleGraph (Fin 2) := ⊤
  have hK2_tree : K2.IsTree := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun u v ↦ ?_⟩
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable huv
    · intro u p hp
      have hlen := hp.three_le_length
      have hnodup := hp.support_nodup
      have hsub : p.support.tail.length ≤ Fintype.card (Fin 2) := by
        calc p.support.tail.length
            = p.support.tail.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = Fintype.card (Fin 2) := Finset.card_univ
      have hlen_tail : p.support.tail.length = p.length := by
        simp [SimpleGraph.Walk.length_support]
      simp only [Fintype.card_fin] at hsub
      omega
  let bags : Fin 2 → Finset (Fin 3) := fun t ↦ if t = 0 then {0, 1} else {1, 2}
  let D : TreeDecomposition G (Fin 2) :=
    { tree := K2
      isTree := hK2_tree
      bag := bags
      exists_mem_bag := fun v ↦ by
        fin_cases v
        · exact ⟨0, by simp [bags]⟩
        · exact ⟨0, by simp [bags]⟩
        · exact ⟨1, by simp [bags]⟩
      exists_adj_mem_bag := fun u v huv ↦ by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨0, by simp [bags]⟩
        · exact ⟨0, by simp [bags]⟩
        · exact ⟨1, by simp [bags]⟩
        · exact ⟨1, by simp [bags]⟩
      preconnected_bag := fun v ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ by
        by_cases h12 : t₁ = t₂
        · subst h12; exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable h12 }
  refine ⟨G, D, 0, 1, (show K2.Adj 0 1 from by decide), 2, ?_, by simp [D, bags]⟩
  have hTa : {t : Fin 2 | (D.tree.deleteEdges {s(0, 1)}).Reachable t 0} = {0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hreach
      rcases hreach with ⟨p⟩
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ =>
        have hdel : K2.Adj t w ∧ s(t, w) ≠ s(0, 1) := by simpa [D] using hadj
        fin_cases t <;> fin_cases w <;> simp_all [Sym2.eq_swap]
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  refine ⟨?_, 1, ?_, by simp [G]⟩
  · rintro ⟨t, ht, hmem⟩
    rw [hTa, Set.mem_singleton_iff] at ht
    subst ht
    simp [D, bags] at hmem
  · exact ⟨0, by rw [hTa]; rfl, by simp [D, bags]⟩

/-- Repaired **Lemma (`lem:tree_decomposition`, `main.tex:1096-1098`, Cygan et al. Lemma 7.3)**:
removing any tree edge `{a, b}` of a tree decomposition partitions the index tree into `T_a` and
`T_b` whose bag unions `A, B` satisfy `A ∩ B = X_a ∩ X_b`, and `∂(A \ B), ∂(B \ A) ⊆ X_a ∩ X_b`. -/
theorem treeDecomp_edge_separation {V ι : Type*} {G : SimpleGraph V}
    (D : TreeDecomposition G ι) {a b : ι} (hab : D.tree.Adj a b) :
    let Ta : Set ι := {t | (D.tree.deleteEdges {s(a, b)}).Reachable t a}
    let A : Set V := {v | ∃ t ∈ Ta, v ∈ D.bag t}
    let B : Set V := {v | ∃ t, t ∉ Ta ∧ v ∈ D.bag t}
    (a ∈ Ta ∧ b ∉ Ta) ∧
    (∀ v, v ∈ A ∩ B ↔ v ∈ D.bag a ∧ v ∈ D.bag b) ∧
    (graphBoundary G (A \ B) ⊆ {v | v ∈ D.bag a ∧ v ∈ D.bag b}) ∧
    (graphBoundary G (B \ A) ⊆ {v | v ∈ D.bag a ∧ v ∈ D.bag b}) := by
  classical
  intro Ta A B
  have haTa : a ∈ Ta := SimpleGraph.Reachable.refl a
  have hbNotTa : b ∉ Ta := by
    intro hreach
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    let q' : D.tree.Walk b a := q.1.mapLe (D.tree.deleteEdges_le {s(a, b)})
    have hq'_path : q'.IsPath := q.2.mapLe (D.tree.deleteEdges_le {s(a, b)})
    have hnot : s(a, b) ∉ q'.edges := by
      intro hmem
      have hmem' : s(a, b) ∈ q.1.edges := by simpa [q'] using hmem
      have hadj_del := SimpleGraph.Walk.adj_of_mem_edges q.1 hmem'
      simp [SimpleGraph.deleteEdges_adj] at hadj_del
    have hcyc : (SimpleGraph.Walk.cons hab q').IsCycle :=
      (SimpleGraph.Walk.cons_isCycle_iff q' hab).mpr ⟨hq'_path, hnot⟩
    exact D.isTree.isAcyclic _ hcyc
  have hwalk_cross : ∀ {u w : ι} (p : D.tree.Walk u w),
      u ∈ Ta → w ∉ Ta → a ∈ p.support ∧ b ∈ p.support := by
    intro u w p
    induction p with
    | nil => intro hu hnu; exact absurd hu hnu
    | @cons u v w huv p ih =>
      intro hu hnw
      by_cases hv : v ∈ Ta
      · obtain ⟨ha, hb⟩ := ih hv hnw
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩
      · have heq : s(u, v) = s(a, b) := by
          by_contra hne
          have huv_del : (D.tree.deleteEdges {s(a, b)}).Adj u v := by
            simp [SimpleGraph.deleteEdges_adj, huv, hne]
          exact hv (huv_del.symm.reachable.trans hu)
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ p.start_mem_support⟩
        · exact ⟨List.mem_cons_of_mem _ p.start_mem_support, List.mem_cons_self⟩
  have hinter : ∀ v, v ∈ A ∩ B ↔ v ∈ D.bag a ∧ v ∈ D.bag b := by
    intro v
    constructor
    · rintro ⟨⟨t₁, ht₁, hv₁⟩, ⟨t₂, ht₂, hv₂⟩⟩
      obtain ⟨p⟩ := D.preconnected_bag v ⟨t₁, hv₁⟩ ⟨t₂, hv₂⟩
      let q := p.map (SimpleGraph.Embedding.induce {t | v ∈ D.bag t}).toHom
      obtain ⟨ha, hb⟩ := hwalk_cross q ht₁ ht₂
      have hsupp : ∀ x ∈ q.support, v ∈ D.bag x := by
        intro x hx
        rw [SimpleGraph.Walk.support_map, List.mem_map] at hx
        rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
        exact hy
      exact ⟨hsupp a ha, hsupp b hb⟩
    · rintro ⟨hva, hvb⟩
      exact ⟨⟨a, haTa, hva⟩, ⟨b, hbNotTa, hvb⟩⟩
  refine ⟨⟨haTa, hbNotTa⟩, hinter, ?_, ?_⟩
  · intro v ⟨hvNot, u, ⟨huA, huNotB⟩, huv⟩
    obtain ⟨t, hut, hvt⟩ := D.exists_adj_mem_bag huv
    have htTa : t ∈ Ta := by
      by_contra htNot
      exact huNotB ⟨t, htNot, hut⟩
    have hvA : v ∈ A := ⟨t, htTa, hvt⟩
    have hvB : v ∈ B := by
      by_contra hvNotB
      exact hvNot ⟨hvA, hvNotB⟩
    exact (hinter v).mp ⟨hvA, hvB⟩
  · intro v ⟨hvNot, u, ⟨huB, huNotA⟩, huv⟩
    obtain ⟨t, hut, hvt⟩ := D.exists_adj_mem_bag huv
    have htNotTa : t ∉ Ta := by
      intro htTa
      exact huNotA ⟨t, htTa, hut⟩
    have hvB : v ∈ B := ⟨t, htNotTa, hvt⟩
    have hvA : v ∈ A := by
      by_contra hvNotA
      exact hvNot ⟨hvB, hvNotA⟩
    exact (hinter v).mp ⟨hvA, hvB⟩

/-- Subtree relation `IsSubtree S T` on `SimpleGraph.NiceTree V`. -/
inductive IsSubtree {V : Type*} (S : SimpleGraph.NiceTree V) : SimpleGraph.NiceTree V → Prop
  | refl : IsSubtree S S
  | introduce (v : V) {c : SimpleGraph.NiceTree V} : IsSubtree S c → IsSubtree S (.introduce v c)
  | forget (v : V) {c : SimpleGraph.NiceTree V} : IsSubtree S c → IsSubtree S (.forget v c)
  | joinLeft {l r : SimpleGraph.NiceTree V} : IsSubtree S l → IsSubtree S (.join l r)
  | joinRight {l r : SimpleGraph.NiceTree V} : IsSubtree S r → IsSubtree S (.join l r)

private theorem subtreeVerts_mono_of_isSubtree {V : Type*} [DecidableEq V]
    {S T : SimpleGraph.NiceTree V} (hsub : IsSubtree S T) :
    S.subtreeVerts ⊆ T.subtreeVerts := by
  induction hsub with
  | refl => exact Finset.Subset.rfl
  | introduce _ _ ih => exact ih.trans (Finset.subset_insert _ _)
  | forget _ _ ih => exact ih
  | joinLeft _ ih => exact ih.trans Finset.subset_union_left
  | joinRight _ ih => exact ih.trans Finset.subset_union_right

private theorem not_mem_bag_of_forgotten_of_isSubtree {V : Type*} [DecidableEq V]
    {S T : SimpleGraph.NiceTree V} (hsub : IsSubtree S T) (hvalid : T.LocalValid)
    {u : V} (hu_sub : u ∈ S.subtreeVerts) (hu_not : u ∉ S.bag) :
    u ∉ T.bag := by
  induction hsub with
  | refl => exact hu_not
  | @introduce v c hsc ih =>
    have huc : u ∈ c.subtreeVerts := subtreeVerts_mono_of_isSubtree hsc hu_sub
    have huv : u ≠ v := fun h ↦ hvalid.1 (h ▸ huc)
    have hnotc : u ∉ c.bag := ih hvalid.2
    simp [SimpleGraph.NiceTree.bag, huv, hnotc]
  | @forget v c hsc ih =>
    have hnotc : u ∉ c.bag := ih hvalid.2
    exact fun h ↦ hnotc (Finset.mem_of_mem_erase h)
  | @joinLeft l r hsl ih =>
    exact ih hvalid.2.2.1
  | @joinRight l r hsr ih =>
    simp only [SimpleGraph.NiceTree.bag, hvalid.1]
    exact ih hvalid.2.2.2

private theorem subset_subtreeVerts_of_coversFinset_of_forgotten {V : Type*} [DecidableEq V]
    {S T : SimpleGraph.NiceTree V} (hsub : IsSubtree S T) (hvalid : T.LocalValid)
    {u w : V} (hu_sub : u ∈ S.subtreeVerts) (hu_not : u ∉ S.bag)
    (hcov : T.CoversFinset {u, w}) : w ∈ S.subtreeVerts := by
  induction hsub with
  | refl =>
    exact SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hcov (by simp)
  | @introduce v c hsc ih =>
    have hnot : u ∉ (SimpleGraph.NiceTree.introduce v c).bag :=
      not_mem_bag_of_forgotten_of_isSubtree (.introduce v hsc) hvalid hu_sub hu_not
    rcases hcov with hbag | hc
    · exact absurd (hbag (Finset.mem_insert_self u {w})) hnot
    · exact ih hvalid.2 hc
  | @forget v c hsc ih =>
    have hnot : u ∉ (SimpleGraph.NiceTree.forget v c).bag :=
      not_mem_bag_of_forgotten_of_isSubtree (.forget v hsc) hvalid hu_sub hu_not
    rcases hcov with hbag | hc
    · exact absurd (hbag (Finset.mem_insert_self u {w})) hnot
    · exact ih hvalid.2 hc
  | @joinLeft l r hsl ih =>
    have hnotl : u ∉ l.bag := not_mem_bag_of_forgotten_of_isSubtree hsl hvalid.2.2.1 hu_sub hu_not
    have hul : u ∈ l.subtreeVerts := subtreeVerts_mono_of_isSubtree hsl hu_sub
    rcases hcov with hbag | hl | hr
    · exact absurd (hbag (Finset.mem_insert_self u {w})) hnotl
    · exact ih hvalid.2.2.1 hl
    · have hur : u ∈ r.subtreeVerts :=
        SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hr (Finset.mem_insert_self u {w})
      exact absurd hur (Finset.disjoint_left.mp hvalid.2.1 (Finset.mem_sdiff.mpr ⟨hul, hnotl⟩))
  | @joinRight l r hsr ih =>
    have hnotr : u ∉ r.bag := not_mem_bag_of_forgotten_of_isSubtree hsr hvalid.2.2.2 hu_sub hu_not
    have hur : u ∈ r.subtreeVerts := subtreeVerts_mono_of_isSubtree hsr hu_sub
    rcases hcov with hbag | hl | hr
    · exact absurd (hvalid.1 ▸ hbag (Finset.mem_insert_self u {w})) hnotr
    · have hul : u ∈ l.subtreeVerts :=
        SimpleGraph.NiceTree.coversFinset_subset_subtreeVerts hl (Finset.mem_insert_self u {w})
      have hdisjR := SimpleGraph.NiceTree.disjoint_join_right hvalid.1 hvalid.2.1
      exact absurd hul (Finset.disjoint_left.mp hdisjR (Finset.mem_sdiff.mpr ⟨hur, hnotr⟩))
    · exact ih hvalid.2.2.2 hr

/-- **Sound partial version of `lem:scope_bag_function`**: if a function `q` has already been
forgotten inside subtree `S` of a valid nice tree decomposition `N` (i.e. `inr q ∈ S.subtreeVerts`
and `inr q ∉ S.bag`), then every feature `i ∈ scope (F q)` lies in `S.subtreeVerts`. -/
theorem scope_subset_subtreeVerts_of_forgotten {ι : Type*} [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (N : NiceTreeDecomposition (incidenceGraph F))
    {S : SimpleGraph.NiceTree (Fin d ⊕ ι)} (hsub : IsSubtree S N.tree)
    {q : ι} (hq_sub : Sum.inr q ∈ S.subtreeVerts) (hq_not : Sum.inr q ∉ S.bag)
    {i : Fin d} (hi : i ∈ scope (F q)) :
    Sum.inl i ∈ S.subtreeVerts := by
  have hadj : (incidenceGraph F).Adj (Sum.inr q) (Sum.inl i) :=
    (incidenceGraph_adj_inr_inl F q i).mpr hi
  exact subset_subtreeVerts_of_coversFinset_of_forgotten hsub N.localValid hq_sub hq_not
    (N.exists_adj_mem_bag hadj)

/-! ### Section 5: Residuals, Consistency, Value Function, and Algorithm 2 -/

/-- A bag state `σ ∈ {0, 1}^{X_t}` at a node `T` of a nice tree decomposition (`main.tex:580`). -/
abbrev BagState {ι : Type*} [DecidableEq ι] {d : ℕ}
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) : Type _ :=
  {v : Fin d ⊕ ι // v ∈ T.bag} → Bool

/-- Features present in `T.bag` (`I_t = X_t ∩ [d]`, `main.tex:578`). -/
def bagFeatures {ι : Type*} [DecidableEq ι] {d : ℕ}
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ Sum.inl i ∈ T.bag

/-- Features present in `T.subtreeVerts` (`I_t^↓ = X_t^↓ ∩ [d]`, `main.tex:578`). -/
def subtreeFeatures {ι : Type*} [DecidableEq ι] {d : ℕ}
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ Sum.inl i ∈ T.subtreeVerts

/-- Functions present in `T.bag` (`F_t = X_t ∩ F`, `main.tex:578`). -/
def bagFuncs {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) : Finset ι :=
  Finset.univ.filter fun q ↦ Sum.inr q ∈ T.bag

/-- Functions forgotten strictly below `T` (`F ∩ forget_t^↓`, `main.tex:596,600`). -/
@[expose] def forgottenFuncs {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) : Finset ι :=
  Finset.univ.filter fun q ↦ Sum.inr q ∈ T.subtreeVerts ∧ Sum.inr q ∉ T.bag

/-- Residual set `R_f(t, x) = {f(y) : ∃ y ∈ {0, 1}^d, y|_{I_t} = x}` (`main.tex:586`). -/
@[expose] def residuals {ι : Type*} [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (T : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σ : BagState T) (q : ι) : Set Bool :=
  {b | ∃ y : Domain d, (∀ (i : Fin d) (hi : Sum.inl i ∈ T.bag), y i = σ ⟨Sum.inl i, hi⟩) ∧
    F q y = b}

/-- Consistency of a bag state `σ = (x, u)` at node `T` (`main.tex:587`):
`∀ f ∈ F_t, u_f ∈ R_f(t, x)`. -/
@[expose] def IsConsistent {ι : Type*} [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (T : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σ : BagState T) : Prop :=
  ∀ (q : ι) (hq : Sum.inr q ∈ T.bag), σ ⟨Sum.inr q, hq⟩ ∈ residuals F T σ q

/-- Local score `local(s → t, σ^s) = ⨂_{f ∈ F ∩ (X_s \ X_t)} ψ(z_f · u_f^s)`
(Definition, `main.tex:606-612`). -/
def localScore (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (z : ι → ℝ) (ψ : ℝ → K) (child parent : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σc : BagState child) : K :=
  ∏ q ∈ (Finset.univ.filter fun q : ι ↦ Sum.inr q ∈ child.bag ∧ Sum.inr q ∉ parent.bag),
    if hq : Sum.inr q ∈ child.bag then ψ (z q * boolToReal (σc ⟨Sum.inr q, hq⟩)) else 1

theorem localScore_eq_prod (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (z : ι → ℝ) (ψ : ℝ → K) (child parent : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σc : BagState child) :
    localScore K z ψ child parent σc =
      ∏ q ∈ (Finset.univ.filter fun q : ι ↦ Sum.inr q ∈ child.bag ∧ Sum.inr q ∉ parent.bag),
        if hq : Sum.inr q ∈ child.bag then ψ (z q * boolToReal (σc ⟨Sum.inr q, hq⟩)) else 1 := by
  rfl

/-- Value function `val[t, σ]` (`def:value_function`, `eqn:potential_dynamic_program`,
`main.tex:595-603`): sums over partial assignments `y ∈ {0, 1}^{I_t^↓}` extending `σ|_{I_t}` of
`⨂_{f ∈ F ∩ forget_t^↓} ψ(z_f · f(y))` if `σ` is consistent, and `0` otherwise. -/
noncomputable def valueFunc (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K)
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState T) : K := by
  classical
  exact if IsConsistent F T σ then
    ∑ y ∈ Finset.univ.filter (fun y : {i : Fin d // Sum.inl i ∈ T.subtreeVerts} → Bool ↦
      ∀ (i : Fin d) (hi : Sum.inl i ∈ T.bag),
        y ⟨i, T.bag_subset_subtreeVerts hi⟩ = σ ⟨Sum.inl i, hi⟩),
      ∏ q ∈ forgottenFuncs T,
        ψ (z q * boolToReal (F q fun i ↦
          if hi : Sum.inl i ∈ T.subtreeVerts then y ⟨i, hi⟩ else false))
  else 0

theorem valueFunc_of_isConsistent (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K)
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState T) (hc : IsConsistent F T σ) :
    valueFunc K F z ψ T σ =
      ∑ y ∈ Finset.univ.filter (fun y : {i : Fin d // Sum.inl i ∈ T.subtreeVerts} → Bool ↦
        ∀ (i : Fin d) (hi : Sum.inl i ∈ T.bag),
          y ⟨i, T.bag_subset_subtreeVerts hi⟩ = σ ⟨Sum.inl i, hi⟩),
        ∏ q ∈ forgottenFuncs T,
          ψ (z q * boolToReal (F q fun i ↦
            if hi : Sum.inl i ∈ T.subtreeVerts then y ⟨i, hi⟩ else false)) := by
  unfold valueFunc
  rw [ite_eq_left hc]

theorem valueFunc_of_not_isConsistent (K : Type*) [CommSemiring K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K)
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState T) (hnc : ¬ IsConsistent F T σ) :
    valueFunc K F z ψ T σ = 0 := by
  unfold valueFunc
  rw [ite_eq_right hnc]

/-- Exact root evaluation (`main.tex:604`): at the empty-bag root of any valid nice tree
decomposition `N` of `G(F)`, `valueFunc` equals `semiringObj F z ψ`. -/
theorem valueFunc_root_eq_semiringObj (K : Type*) [CommSemiring K]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K)
    (N : NiceTreeDecomposition (incidenceGraph F)) (σ₀ : BagState N.tree) :
    valueFunc K F z ψ N.tree σ₀ = semiringObj F z ψ := by
  have hcons : IsConsistent F N.tree σ₀ := by
    intro q hq
    rw [N.bag_root] at hq
    exact absurd hq (Finset.notMem_empty _)
  have hforg : forgottenFuncs N.tree = Finset.univ := by
    ext q
    simp [forgottenFuncs, N.bag_root, N.exists_mem_bag]
  rw [valueFunc_of_isConsistent K F z ψ N.tree σ₀ hcons, hforg, semiringObj_eq_sum_prod]
  have hfilt : Finset.univ.filter
      (fun y : {i : Fin d // Sum.inl i ∈ N.tree.subtreeVerts} → Bool ↦
        ∀ (i : Fin d) (hi : Sum.inl i ∈ N.tree.bag),
          y ⟨i, N.tree.bag_subset_subtreeVerts hi⟩ = σ₀ ⟨Sum.inl i, hi⟩) = Finset.univ := by
    ext y
    simp [N.bag_root]
  rw [hfilt]
  let e : ({i : Fin d // Sum.inl i ∈ N.tree.subtreeVerts} → Bool) ≃ Domain d :=
    { toFun := fun y i ↦ y ⟨i, N.exists_mem_bag (Sum.inl i)⟩
      invFun := fun x i ↦ x i.1
      left_inv := fun y ↦ by ext ⟨i, hi⟩; rfl
      right_inv := fun x ↦ by ext i; rfl }
  refine Fintype.sum_equiv e _ _ fun y ↦ ?_
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have harg : (fun i : Fin d ↦
      if hi : Sum.inl i ∈ N.tree.subtreeVerts then y ⟨i, hi⟩ else false) = e y := by
    ext i
    simp [e, N.exists_mem_bag (Sum.inl i)]
  rw [harg]

/-- Restrict a bag state from `insert v child.bag` to `child.bag`. -/
@[expose] def restrictBagState {ι : Type*} [DecidableEq ι] {d : ℕ}
    (v : Fin d ⊕ ι) (child : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σ : BagState (.introduce v child)) : BagState child :=
  fun u ↦ σ ⟨u.1, Finset.mem_insert_of_mem u.2⟩

/-- Extend a bag state on `child.bag.erase v` to `child.bag` by assigning `v ↦ b`. -/
@[expose] def extendBagState {ι : Type*} [DecidableEq ι] {d : ℕ}
    (v : Fin d ⊕ ι) (child : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σ : BagState (.forget v child)) (b : Bool) : BagState child :=
  fun u ↦ if h : u.1 = v then b else σ ⟨u.1, Finset.mem_erase.mpr ⟨h, u.2⟩⟩

theorem extendBagState_apply_self {ι : Type*} [DecidableEq ι] {d : ℕ}
    (v : Fin d ⊕ ι) (child : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σ : BagState (.forget v child)) (b : Bool) (hv : v ∈ child.bag) :
    extendBagState v child σ b ⟨v, hv⟩ = b := by
  simp [extendBagState]

theorem extendBagState_apply_ne {ι : Type*} [DecidableEq ι] {d : ℕ}
    (v u : Fin d ⊕ ι) (child : SimpleGraph.NiceTree (Fin d ⊕ ι))
    (σ : BagState (.forget v child)) (b : Bool) (hu : u ∈ child.bag) (hne : u ≠ v) :
    extendBagState v child σ b ⟨u, hu⟩ = σ ⟨u, Finset.mem_erase.mpr ⟨hne, hu⟩⟩ := by
  simp [extendBagState, hne]

/-- **Literal Algorithm 2 (`alg:dp_nice_td`, `main.tex:625-687`)** computing the dynamic programming
table over a `SimpleGraph.NiceTree (Fin d ⊕ ι)` in any commutative semiring `K`. -/
noncomputable def dpNiceTree (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) :
    (T : SimpleGraph.NiceTree (Fin d ⊕ ι)) → BagState T → K
  | .leaf, _ => 1
  | .introduce v child, σ => by
      classical
      exact if IsConsistent F (.introduce v child) σ then
        dpNiceTree K F z ψ child (restrictBagState v child σ)
      else 0
  | .forget (Sum.inl i) child, σ => by
      classical
      exact if IsConsistent F (.forget (Sum.inl i) child) σ then
        dpNiceTree K F z ψ child (extendBagState (Sum.inl i) child σ false) +
        dpNiceTree K F z ψ child (extendBagState (Sum.inl i) child σ true)
      else 0
  | .forget (Sum.inr q) child, σ => by
      classical
      exact if IsConsistent F (.forget (Sum.inr q) child) σ then
        ψ (z q * boolToReal false) *
          dpNiceTree K F z ψ child (extendBagState (Sum.inr q) child σ false) +
        ψ (z q * boolToReal true) *
          dpNiceTree K F z ψ child (extendBagState (Sum.inr q) child σ true)
      else 0
  | .join left right, σ => by
      classical
      exact if hbag : left.bag = right.bag then
        if IsConsistent F (.join left right) σ then
          dpNiceTree K F z ψ left σ *
          dpNiceTree K F z ψ right (fun u ↦ σ ⟨u.1, hbag.symm.subset u.2⟩)
        else 0
      else 0

theorem dpNiceTree_leaf (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι] {d : ℕ}
    (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (σ : BagState .leaf) :
    dpNiceTree K F z ψ .leaf σ = 1 := by rfl

theorem dpNiceTree_introduce_of_consistent (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (v : Fin d ⊕ ι)
    (child : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState (.introduce v child))
    (hc : IsConsistent F (.introduce v child) σ) :
    dpNiceTree K F z ψ (.introduce v child) σ =
      dpNiceTree K F z ψ child (restrictBagState v child σ) := by
  simp [dpNiceTree, hc]

theorem dpNiceTree_introduce_of_not_consistent (K : Type*) [CommSemiring K] {ι : Type*}
    [DecidableEq ι] {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (v : Fin d ⊕ ι)
    (child : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState (.introduce v child))
    (hnc : ¬ IsConsistent F (.introduce v child) σ) :
    dpNiceTree K F z ψ (.introduce v child) σ = 0 := by
  simp [dpNiceTree, hnc]

theorem dpNiceTree_forget_inl_of_consistent (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (i : Fin d)
    (child : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState (.forget (Sum.inl i) child))
    (hc : IsConsistent F (.forget (Sum.inl i) child) σ) :
    dpNiceTree K F z ψ (.forget (Sum.inl i) child) σ =
      dpNiceTree K F z ψ child (extendBagState (Sum.inl i) child σ false) +
      dpNiceTree K F z ψ child (extendBagState (Sum.inl i) child σ true) := by
  simp [dpNiceTree, hc]

theorem dpNiceTree_forget_inl_of_not_consistent (K : Type*) [CommSemiring K] {ι : Type*}
    [DecidableEq ι] {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (i : Fin d)
    (child : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState (.forget (Sum.inl i) child))
    (hnc : ¬ IsConsistent F (.forget (Sum.inl i) child) σ) :
    dpNiceTree K F z ψ (.forget (Sum.inl i) child) σ = 0 := by
  simp [dpNiceTree, hnc]

theorem dpNiceTree_forget_inr_of_consistent (K : Type*) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (q : ι)
    (child : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState (.forget (Sum.inr q) child))
    (hc : IsConsistent F (.forget (Sum.inr q) child) σ) :
    dpNiceTree K F z ψ (.forget (Sum.inr q) child) σ =
      ψ (z q * boolToReal false) *
        dpNiceTree K F z ψ child (extendBagState (Sum.inr q) child σ false) +
      ψ (z q * boolToReal true) *
        dpNiceTree K F z ψ child (extendBagState (Sum.inr q) child σ true) := by
  simp [dpNiceTree, hc]

theorem dpNiceTree_forget_inr_of_not_consistent (K : Type*) [CommSemiring K] {ι : Type*}
    [DecidableEq ι] {d : ℕ} (F : ι → BoolQuery d) (z : ι → ℝ) (ψ : ℝ → K) (q : ι)
    (child : SimpleGraph.NiceTree (Fin d ⊕ ι)) (σ : BagState (.forget (Sum.inr q) child))
    (hnc : ¬ IsConsistent F (.forget (Sum.inr q) child) σ) :
    dpNiceTree K F z ψ (.forget (Sum.inr q) child) σ = 0 := by
  simp [dpNiceTree, hnc]

/-- Total number of bag states visited by Algorithm 2 (`alg:dp_nice_td`) across all nodes of `T`. -/
def dpNiceTreeStateVisits {V : Type*} [DecidableEq V] : SimpleGraph.NiceTree V → ℕ
  | .leaf => 1
  | .introduce v child => 2 ^ (insert v child.bag).card + dpNiceTreeStateVisits child
  | .forget v child => 2 ^ (child.bag.erase v).card + dpNiceTreeStateVisits child
  | .join left right => 2 ^ left.bag.card + dpNiceTreeStateVisits left + dpNiceTreeStateVisits right

theorem dpNiceTreeStateVisits_le {V : Type*} [DecidableEq V] (T : SimpleGraph.NiceTree V) :
    dpNiceTreeStateVisits T ≤ T.size * 2 ^ (T.width + 1) := by
  have haux : ∀ (S : SimpleGraph.NiceTree V) (k : ℕ), S.maxBagCard ≤ k →
      dpNiceTreeStateVisits S ≤ S.size * 2 ^ k := by
    intro S
    induction S with
    | leaf =>
      intro k _
      simp only [dpNiceTreeStateVisits, SimpleGraph.NiceTree.size_leaf, one_mul]
      exact Nat.one_le_two_pow
    | introduce v child ih =>
      intro k hk
      simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hk
      have h1 : 2 ^ (insert v child.bag).card ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk.1
      have h2 := ih k hk.2
      simp only [dpNiceTreeStateVisits, SimpleGraph.NiceTree.size_introduce, add_mul, one_mul]
      omega
    | forget v child ih =>
      intro k hk
      simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hk
      have h1 : 2 ^ (child.bag.erase v).card ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk.1
      have h2 := ih k hk.2
      simp only [dpNiceTreeStateVisits, SimpleGraph.NiceTree.size_forget, add_mul, one_mul]
      omega
    | join left right ihL ihR =>
      intro k hk
      simp only [SimpleGraph.NiceTree.maxBagCard, max_le_iff] at hk
      have h1 : 2 ^ left.bag.card ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk.1
      have hL := ihL k hk.2.1
      have hR := ihR k hk.2.2
      simp only [dpNiceTreeStateVisits, SimpleGraph.NiceTree.size_join, add_mul, one_mul]
      omega
  exact haux T (T.width + 1) (by unfold SimpleGraph.NiceTree.width; omega)

/-- **Theorem (`thm:run_time_dynamic_program`, `main.tex:694-700`)**: given any tree decomposition
`D` of `G(F)` of width `w`, there exists a nice tree decomposition `N` of width `≤ w` on which
Algorithm 2 (`alg:dp_nice_td`) visits at most `(3w + 5)(d + |F| + 1) · 2^{w + 1}` bag states. -/
theorem dpNiceTree_stepCount_bound {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] {d : ℕ}
    (F : ι → BoolQuery d) (D : TreeDecomposition (incidenceGraph F) τ) :
    ∃ N : NiceTreeDecomposition (incidenceGraph F),
      N.width ≤ D.width ∧
      N.size ≤ (3 * D.width + 5) * (d + Fintype.card ι + 1) ∧
      dpNiceTreeStateVisits N.tree ≤
        (3 * D.width + 5) * (d + Fintype.card ι + 1) * 2 ^ (D.width + 1) := by
  obtain ⟨N, hW, hS⟩ := D.exists_niceTreeDecomposition
  have hcard : Fintype.card (Fin d ⊕ ι) = d + Fintype.card ι := by simp
  rw [hcard] at hS
  refine ⟨N, hW, hS, ?_⟩
  calc dpNiceTreeStateVisits N.tree
      ≤ N.size * 2 ^ (N.width + 1) := dpNiceTreeStateVisits_le N.tree
    _ ≤ ((3 * D.width + 5) * (d + Fintype.card ι + 1)) * 2 ^ (D.width + 1) :=
        Nat.mul_le_mul hS (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hW 1))

/-! ### Case-2 Refutation 1: `lem:scope_bag_function` & `cor:verify_residuals` -/

/-- One-variable identity query `f(x_0) = x_0`. -/
@[expose] def id1Query : Fin 1 → BoolQuery 1 := fun _ x ↦ x 0

/-- Valid width-1 nice tree decomposition for `id1Query`:
`∅ → {f} → {0, f} → {0} → ∅`. -/
@[expose] def id1NiceTree : SimpleGraph.NiceTree (Fin 1 ⊕ Fin 1) :=
  .forget (Sum.inl 0)
    (.forget (Sum.inr 0)
      (.introduce (Sum.inl 0)
        (.introduce (Sum.inr 0) .leaf)))

theorem scope_id1Query : scope (id1Query 0) = {0} := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [mem_scope, Finset.mem_singleton, iff_true]
  exact ⟨fun _ ↦ false, by simp [id1Query]⟩

/-- Bundled `NiceTreeDecomposition` of `incidenceGraph id1Query` of optimal width `1`. -/
def id1NiceTD : NiceTreeDecomposition (incidenceGraph id1Query) where
  tree := id1NiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag v := by rcases v with i | q <;> [fin_cases i; fin_cases q] <;> decide
  exists_adj_mem_bag u v huv := by
    rcases u with i | q <;> rcases v with j | r
    · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
    · have hi : i = 0 := Subsingleton.elim i 0
      have hr : r = 0 := Subsingleton.elim r 0
      subst hi; subst hr
      exact Or.inr (Or.inr (Or.inl (by decide)))
    · have hq : q = 0 := Subsingleton.elim q 0
      have hj : j = 0 := Subsingleton.elim j 0
      subst hq; subst hj
      exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)

/-- **Case-2 Public Refutation of `lem:scope_bag_function` (`main.tex:1102-1108`)**:
on `d = 1`, `F = {x ↦ x_0}` and the valid width-1 nice tree decomposition `id1NiceTD`, at the
subtree node `t = introduce (inr 0) leaf` (with bag `X_t = {f}`), we have `f ∈ X_t`,
`0 ∈ scope[f]`, and `0 ∈ B = ⋃_{s ∉ T_t} X_s`, yet `0 ∉ X_t`. -/
theorem not_scope_bag_function :
    let t : SimpleGraph.NiceTree (Fin 1 ⊕ Fin 1) := .introduce (Sum.inr 0) .leaf
    let B : Finset (Fin 1 ⊕ Fin 1) := id1NiceTD.tree.subtreeVerts \ t.subtreeVerts
    IsSubtree t id1NiceTD.tree ∧
    id1NiceTD.width = 1 ∧
    Sum.inr (0 : Fin 1) ∈ t.bag ∧
    (0 : Fin 1) ∈ scope (id1Query 0) ∧
    Sum.inl (0 : Fin 1) ∈ B ∧
    Sum.inl (0 : Fin 1) ∉ t.bag := by
  refine ⟨.forget _ (.forget _ (.introduce _ .refl)), by decide, by decide, ?_, by decide,
    by decide⟩
  rw [scope_id1Query]
  simp

/-- **Case-2 Public Refutation of `cor:verify_residuals` (`main.tex:590-592`)**:
at node `t = introduce (inr 0) leaf` of `id1NiceTD`, `I_t = I_t^↓ = ∅`, so `0 ∈ scope (id1Query 0)`
lies outside `I_t^↓` and for ANY fixed completion `ext : ({i // i ∈ I_t^↓} → Bool) → Domain 1`,
the downward-only set `{f (ext y) | y ∈ {0, 1}^{I_t^↓}}` is a singleton and strictly misses one
value of the true residual set `R_f(t, x) = {false, true}`. -/
theorem not_verify_residuals :
    let t : SimpleGraph.NiceTree (Fin 1 ⊕ Fin 1) := .introduce (Sum.inr 0) .leaf
    IsSubtree t id1NiceTD.tree ∧
    subtreeFeatures t = ∅ ∧
    ∀ (σ : BagState t) (ext : ({i : Fin 1 // i ∈ subtreeFeatures t} → Bool) → Domain 1),
      residuals id1Query t σ 0 ≠ {b | ∃ y, id1Query 0 (ext y) = b} := by
  intro t
  have hsub : subtreeFeatures t = ∅ := by decide
  refine ⟨.forget _ (.forget _ (.introduce _ .refl)), hsub, fun σ ext heq ↦ ?_⟩
  have htrue : true ∈ residuals id1Query t σ 0 :=
    ⟨fun _ ↦ true, fun i hi ↦ by fin_cases i; simp [t, SimpleGraph.NiceTree.bag] at hi, rfl⟩
  have hfalse : false ∈ residuals id1Query t σ 0 :=
    ⟨fun _ ↦ false, fun i hi ↦ by fin_cases i; simp [t, SimpleGraph.NiceTree.bag] at hi, rfl⟩
  rw [heq] at htrue hfalse
  rcases htrue with ⟨y1, hy1⟩
  rcases hfalse with ⟨y2, hy2⟩
  have hy12 : y1 = y2 := by
    ext ⟨i, hi⟩
    rw [hsub] at hi
    exact absurd hi (Finset.notMem_empty _)
  rw [hy12] at hy1
  exact Bool.false_ne_true (hy2.symm.trans hy1)

/-! ### Case-2 Refutations 2–3: Section 5 on `f(x_0, x_1) = x_0 ∨ x_1` -/

/-- Two-variable monotone disjunction `f(x_0, x_1) = x_0 ∨ x_1` (the paper's Appendix A.2 class). -/
@[expose] def or2Query : Fin 1 → BoolQuery 2 := fun _ x ↦ x 0 || x 1

theorem or2Query_apply (q : Fin 1) (x : Domain 2) : or2Query q x = (x 0 || x 1) := by rfl

theorem scope_or2Query : scope (or2Query 0) = {0, 1} := by
  ext i
  rw [mem_scope]
  have hmem : i ∈ ({0, 1} : Finset (Fin 2)) := by fin_cases i <;> decide
  simp only [hmem, iff_true]
  fin_cases i
  · exact ⟨fun _ ↦ false, by simp [or2Query]⟩
  · exact ⟨fun _ ↦ false, by simp [or2Query]⟩

/-- Optimal width-1 nice tree decomposition for `or2Query`:
`∅ → {f} → {x_0, f} → {f} → {x_1, f} → {f} → ∅`. -/
@[expose] def or2ChildTree : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) :=
  .forget (Sum.inl 1)
    (.introduce (Sum.inl 1)
      (.forget (Sum.inl 0)
        (.introduce (Sum.inl 0)
          (.introduce (Sum.inr 0) .leaf))))

theorem or2ChildTree_bag : or2ChildTree.bag = {Sum.inr 0} := by decide

/-- Root node of the optimal width-1 nice tree decomposition for `or2Query`, obtained by
forgetting the query vertex `Sum.inr 0` above `or2ChildTree`. -/
@[expose] def or2NiceTree : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) :=
  .forget (Sum.inr 0) or2ChildTree

/-- Bundled `NiceTreeDecomposition` of `incidenceGraph or2Query` of optimal width `1`. -/
def orNiceTD : NiceTreeDecomposition (incidenceGraph or2Query) where
  tree := or2NiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag v := by rcases v with i | q <;> [fin_cases i; fin_cases q] <;> decide
  exists_adj_mem_bag u v huv := by
    rcases u with i | q <;> rcases v with j | r
    · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
    · have hr : r = 0 := Subsingleton.elim r 0
      subst hr
      fin_cases i
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
    · have hq : q = 0 := Subsingleton.elim q 0
      subst hq
      fin_cases j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
      · exact Or.inr (Or.inr (Or.inl (by decide)))
    · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)

theorem orNiceTD_tree : orNiceTD.tree = or2NiceTree := by rfl

/-- **Standing-hypothesis non-vacuity witness** for the Sections 5 & 6 counterexample family
`or2Query` (`f(x_0, x_1) = x_0 ∨ x_1`) and nice tree decomposition `orNiceTD`:
* `or2Query 0` is a monotone disjunction with an explicit reduced OBDD of size `≤ 4`;
* `orNiceTD` is a valid nice tree decomposition of `incidenceGraph or2Query` with empty root bag;
* `orNiceTD.width = 1 = familyTreewidth or2Query` (optimal treewidth!). -/
theorem orNiceTD_standing_hypotheses_witness :
    (∃ B : OBDD 2, B.IsReduced ∧ B.eval = or2Query 0 ∧ B.size ≤ 4) ∧
    orNiceTD.tree.LocalValid ∧
    orNiceTD.tree.bag = ∅ ∧
    orNiceTD.width = 1 ∧
    familyTreewidth or2Query = 1 := by
  have hor_eq : or2Query 0 = monotoneDisj (Finset.univ : Finset (Fin 2)) := by
    ext x
    apply Bool.eq_iff_iff.mpr
    rw [monotoneDisj_eq_true_iff]
    simp only [or2Query, Finset.mem_univ, true_and, Bool.or_eq_true]
    constructor
    · rintro (h0 | h1)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
  have hrobdd : ∃ B : OBDD 2, B.IsReduced ∧ B.eval = or2Query 0 ∧ B.size ≤ 4 := by
    obtain ⟨B, hred, hsize, heval⟩ := exists_robdd_monotoneDisj (Finset.univ : Finset (Fin 2))
    refine ⟨B, hred, (funext heval).trans hor_eq.symm, ?_⟩
    have hc : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
    omega
  have hwidth1 : orNiceTD.width = 1 := by decide
  have htw_le : familyTreewidth or2Query ≤ 1 := by
    let R := orNiceTD.toRootedTreeDecomposition
    have hR : R.width ≤ 1 := by
      dsimp [R]
      rw [orNiceTD.toRootedTreeDecomposition_width, hwidth1]
    exact (SimpleGraph.treewidth_le_width R.toTreeDecomposition).trans
      (by simpa [SimpleGraph.RootedTreeDecomposition.width_toTreeDecomposition] using hR)
  have htw_ge : 1 ≤ familyTreewidth or2Query := by
    by_contra hlt
    have h0 : familyTreewidth or2Query = 0 := by omega
    have hbot := SimpleGraph.treewidth_eq_zero_iff.mp h0
    have hadj : (incidenceGraph or2Query).Adj (Sum.inl 0) (Sum.inr 0) := by
      rw [incidenceGraph_adj_inl_inr, scope_or2Query]; simp
    rw [hbot] at hadj
    exact hadj
  exact ⟨hrobdd, orNiceTD.localValid, orNiceTD.bag_root, hwidth1, le_antisymm htw_le htw_ge⟩

private theorem or2_semiringObj_sumProduct (z : Fin 1 → ℝ) :
    semiringObj or2Query z (fun r ↦ Real.toNNReal (Real.exp r)) =
      1 + 3 * Real.toNNReal (Real.exp (z 0)) := by
  rw [semiringObj_eq_sum_prod]
  let e : Domain 2 ≃ Bool × Bool :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.sum_equiv e _
    (fun p : Bool × Bool ↦ Real.toNNReal (Real.exp (z 0 * boolToReal (p.1 || p.2))))
    (fun x ↦ by simp [e, or2Query])]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Bool.true_or, Bool.false_or, boolToReal_true, boolToReal_false,
    mul_one, mul_zero, Real.exp_zero, Real.toNNReal_one]
  ring

/-- Value of `valueFunc` at the child `or2ChildTree` of `orNiceTD.tree`: equals `4` for both
bag states because `forgottenFuncs or2ChildTree = ∅` and all 4 assignments on `{x_0, x_1}` are
summed unconditionally. -/
theorem or2_valueFunc_child (z : Fin 1 → ℝ) (σ : BagState or2ChildTree) :
    valueFunc ℝ≥0 or2Query z (fun r ↦ Real.toNNReal (Real.exp r)) or2ChildTree σ = 4 := by
  have hcons : IsConsistent or2Query or2ChildTree σ := by
    intro q hq
    have hq0 : q = 0 := Subsingleton.elim q 0
    subst hq0
    cases hb : σ ⟨Sum.inr 0, hq⟩
    · refine ⟨fun _ ↦ false, fun i hi ↦ ?_, rfl⟩
      fin_cases i <;> simp [or2ChildTree, SimpleGraph.NiceTree.bag] at hi
    · refine ⟨fun _ ↦ true, fun i hi ↦ ?_, rfl⟩
      fin_cases i <;> simp [or2ChildTree, SimpleGraph.NiceTree.bag] at hi
  have hforg : forgottenFuncs or2ChildTree = ∅ := by decide
  rw [valueFunc_of_isConsistent ℝ≥0 or2Query z _ or2ChildTree σ hcons, hforg]
  simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : Finset.univ.filter
      (fun y : {i : Fin 2 // Sum.inl i ∈ or2ChildTree.subtreeVerts} → Bool ↦
        ∀ (i : Fin 2) (hi : Sum.inl i ∈ or2ChildTree.bag),
          y ⟨i, or2ChildTree.bag_subset_subtreeVerts hi⟩ = σ ⟨Sum.inl i, hi⟩) = Finset.univ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i hi
    fin_cases i <;> simp [or2ChildTree, SimpleGraph.NiceTree.bag] at hi
  rw [hfilt, Finset.card_univ]
  have hcard : Fintype.card ({i : Fin 2 // Sum.inl i ∈ or2ChildTree.subtreeVerts} → Bool) = 4 := by
    decide
  rw [hcard]
  norm_num

/-- **Case-2 Public Refutation of `prop:dynamic_program_consistent_assignment`**
(`main.tex:615-622`): on `or2Query` (`f(x_0, x_1) = x_0 ∨ x_1`) and its optimal width-1 nice tree
`orNiceTD`, in the sum-product semiring `(ℝ≥0, +, ·, 0, 1)` for EVERY weight vector
`z : Fin 1 → ℝ`, the true root `valueFunc` equals `1 + 3 e^{z_0}` whereas the RHS of
`eqn:dyn_prog_rec` equals `4 + 4 e^{z_0} ≠ 1 + 3 e^{z_0}`. -/
theorem not_dynamic_program_consistent_assignment (z : Fin 1 → ℝ) (σ₀ : BagState orNiceTD.tree) :
    let ψ : ℝ → ℝ≥0 := fun r ↦ Real.toNNReal (Real.exp r)
    valueFunc ℝ≥0 or2Query z ψ orNiceTD.tree σ₀ ≠
      ∑ σc : BagState or2ChildTree,
        localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree σc *
          valueFunc ℝ≥0 or2Query z ψ or2ChildTree σc := by
  intro ψ
  rw [valueFunc_root_eq_semiringObj, or2_semiringObj_sumProduct]
  have hRHS :
      ∑ σc : BagState or2ChildTree,
        localScore ℝ≥0 z ψ or2ChildTree orNiceTD.tree σc *
          valueFunc ℝ≥0 or2Query z ψ or2ChildTree σc =
      4 + 4 * Real.toNNReal (Real.exp (z 0)) := by
    dsimp only [ψ]
    simp_rw [or2_valueFunc_child]
    let e : BagState or2ChildTree ≃ Bool :=
      { toFun := fun σ ↦ σ ⟨Sum.inr 0, by decide⟩
        invFun := fun b _ ↦ b
        left_inv := fun σ ↦ by
          ext ⟨v, hv⟩
          have hv0 : v = Sum.inr 0 := by
            rcases v with i | q <;> [fin_cases i; fin_cases q] <;>
              simp [or2ChildTree, SimpleGraph.NiceTree.bag] at hv ⊢
          subst hv0; rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _
      (fun b ↦ Real.toNNReal (Real.exp (z 0 * boolToReal b)) * 4) fun σ ↦ by
      congr 1
      rw [localScore_eq_prod]
      have hset : (Finset.univ.filter fun q : Fin 1 ↦
          Sum.inr q ∈ or2ChildTree.bag ∧ Sum.inr q ∉ orNiceTD.tree.bag) = {0} := by decide
      rw [hset, Finset.prod_singleton]
      have hmem : Sum.inr (0 : Fin 1) ∈ or2ChildTree.bag := by decide
      rw [dite_eq_left hmem]
      rfl]
    simp only [Fintype.sum_bool, boolToReal_true, boolToReal_false, mul_one, mul_zero,
      Real.exp_zero, Real.toNNReal_one]
    ring
  rw [hRHS]
  intro heq
  have hreal := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) heq
  push_cast at hreal
  have hpos : 0 < ((Real.toNNReal (Real.exp (z 0)) : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]; exact Real.exp_pos _
  linarith

/-- Explicit evaluation of Algorithm 2 (`dpNiceTree`) on `orNiceTD` in the sum-product semiring:
for EVERY `z : Fin 1 → ℝ`, Algorithm 2 outputs `1 + 4 e^{z_0}` instead of `1 + 3 e^{z_0}`. -/
theorem dpNiceTree_or2_eval (z : Fin 1 → ℝ) :
    let ψ : ℝ → ℝ≥0 := fun r ↦ Real.toNNReal (Real.exp r)
    let t1 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inr 0) .leaf
    let t2 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inl 0) t1
    let t3 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .forget (Sum.inl 0) t2
    let t4 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 1) := .introduce (Sum.inl 1) t3
    (∀ σ : BagState t1, dpNiceTree ℝ≥0 or2Query z ψ t1 σ = 1) ∧
    (∀ σ : BagState t2, dpNiceTree ℝ≥0 or2Query z ψ t2 σ =
      if σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false then 0 else 1) ∧
    (∀ σ : BagState t3, dpNiceTree ℝ≥0 or2Query z ψ t3 σ =
      if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 2) ∧
    (∀ σ : BagState t4, dpNiceTree ℝ≥0 or2Query z ψ t4 σ =
      if σ ⟨Sum.inr 0, by decide⟩ = false then
        (if σ ⟨Sum.inl 1, by decide⟩ = true then 0 else 1)
      else 2) ∧
    (∀ σ : BagState or2ChildTree, dpNiceTree ℝ≥0 or2Query z ψ or2ChildTree σ =
      if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 4) ∧
    (∀ σ₀ : BagState orNiceTD.tree, dpNiceTree ℝ≥0 or2Query z ψ orNiceTD.tree σ₀ =
      1 + 4 * Real.toNNReal (Real.exp (z 0))) := by
  intro ψ t1 t2 t3 t4
  have ht1 : ∀ σ : BagState t1, dpNiceTree ℝ≥0 or2Query z ψ t1 σ = 1 := by
    intro σ
    have hcons : IsConsistent or2Query t1 σ := by
      intro q hq
      have hq0 : q = 0 := Subsingleton.elim q 0
      subst hq0
      cases hb : σ ⟨Sum.inr 0, hq⟩
      · exact ⟨fun _ ↦ false, fun i hi ↦ by
          fin_cases i <;> simp [t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      · exact ⟨fun _ ↦ true, fun i hi ↦ by
          fin_cases i <;> simp [t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
    exact dpNiceTree_introduce_of_consistent ℝ≥0 or2Query z ψ (Sum.inr 0) .leaf σ hcons
  have ht2 : ∀ σ : BagState t2, dpNiceTree ℝ≥0 or2Query z ψ t2 σ =
      if σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false then 0 else 1 := by
    intro σ
    by_cases hbad : σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent or2Query t2 σ := by
        intro hc
        rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy0 : y 0 = true := (hy 0 (by decide)).trans hbad.1
        simp [or2Query, hy0, hbad.2] at hfy
      rw [dpNiceTree_introduce_of_not_consistent ℝ≥0 or2Query z ψ (Sum.inl 0) t1 σ hnot,
        ite_eq_left hbad]
    · have hcons : IsConsistent or2Query t2 σ := by
        intro q hq
        have hq0 : q = 0 := Subsingleton.elim q 0
        subst hq0
        cases hx0 : σ ⟨Sum.inl 0, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then false else true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact absurd ⟨hx0, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      rw [dpNiceTree_introduce_of_consistent ℝ≥0 or2Query z ψ (Sum.inl 0) t1 σ hcons, ht1,
        ite_eq_right hbad]
  have ht3 : ∀ σ : BagState t3, dpNiceTree ℝ≥0 or2Query z ψ t3 σ =
      if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 2 := by
    intro σ
    have hcons : IsConsistent or2Query t3 σ := by
      intro q hq
      have hq0 : q = 0 := Subsingleton.elim q 0
      subst hq0
      cases hb : σ ⟨Sum.inr 0, hq⟩
      · exact ⟨fun _ ↦ false, fun i hi ↦ by
          fin_cases i <;> simp [t3, t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      · exact ⟨fun _ ↦ true, fun i hi ↦ by
          fin_cases i <;> simp [t3, t2, t1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
    rw [dpNiceTree_forget_inl_of_consistent ℝ≥0 or2Query z ψ 0 t2 σ hcons, ht2, ht2]
    simp only [extendBagState]
    cases hb : σ ⟨Sum.inr 0, by decide⟩ <;> simp [hb]; norm_num
  have ht4 : ∀ σ : BagState t4, dpNiceTree ℝ≥0 or2Query z ψ t4 σ =
      if σ ⟨Sum.inr 0, by decide⟩ = false then
        (if σ ⟨Sum.inl 1, by decide⟩ = true then 0 else 1)
      else 2 := by
    intro σ
    by_cases hbad : σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent or2Query t4 σ := by
        intro hc
        rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy1 : y 1 = true := (hy 1 (by decide)).trans hbad.1
        simp [or2Query, hy1, hbad.2] at hfy
      rw [dpNiceTree_introduce_of_not_consistent ℝ≥0 or2Query z ψ (Sum.inl 1) t3 σ hnot,
        ite_eq_left hbad.2, ite_eq_left hbad.1]
    · have hcons : IsConsistent or2Query t4 σ := by
        intro q hq
        have hq0 : q = 0 := Subsingleton.elim q 0
        subst hq0
        cases hx1 : σ ⟨Sum.inl 1, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then true else false, fun i hi ↦ by
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact absurd ⟨hx1, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · simp [t4, t3, t2, t1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
      rw [dpNiceTree_introduce_of_consistent ℝ≥0 or2Query z ψ (Sum.inl 1) t3 σ hcons, ht3]
      simp only [restrictBagState]
      by_cases huf : σ ⟨Sum.inr 0, by decide⟩ = false
      · by_cases hx1 : σ ⟨Sum.inl 1, by decide⟩ = true
        · exact absurd ⟨hx1, huf⟩ hbad
        · simp [huf, hx1]
      · simp [huf]
  have ht5 : ∀ σ : BagState or2ChildTree, dpNiceTree ℝ≥0 or2Query z ψ or2ChildTree σ =
      if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 4 := by
    intro σ
    have hcons : IsConsistent or2Query or2ChildTree σ := by
      intro q hq
      have hq0 : q = 0 := Subsingleton.elim q 0
      subst hq0
      cases hb : σ ⟨Sum.inr 0, hq⟩
      · exact ⟨fun _ ↦ false, fun i hi ↦ by
          fin_cases i <;> simp [or2ChildTree, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      · exact ⟨fun _ ↦ true, fun i hi ↦ by
          fin_cases i <;> simp [or2ChildTree, SimpleGraph.NiceTree.bag] at hi, rfl⟩
    have hcons' : IsConsistent or2Query (.forget (Sum.inl 1) t4) σ := hcons
    change dpNiceTree ℝ≥0 or2Query z ψ (.forget (Sum.inl 1) t4) σ = _
    rw [dpNiceTree_forget_inl_of_consistent ℝ≥0 or2Query z ψ 1 t4 σ hcons', ht4, ht4]
    simp only [extendBagState]
    change (if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 2) +
        (if σ ⟨Sum.inr 0, by decide⟩ = false then 0 else 2) =
      if σ ⟨Sum.inr 0, by decide⟩ = false then 1 else 4
    cases σ ⟨Sum.inr 0, by decide⟩ <;> norm_num
  have hroot : ∀ σ₀ : BagState orNiceTD.tree,
      dpNiceTree ℝ≥0 or2Query z ψ orNiceTD.tree σ₀ = 1 + 4 * Real.toNNReal (Real.exp (z 0)) := by
    intro σ₀
    have hcons : IsConsistent or2Query orNiceTD.tree σ₀ := by
      intro q hq; rw [orNiceTD.bag_root] at hq; exact absurd hq (Finset.notMem_empty _)
    have hcons' : IsConsistent or2Query (.forget (Sum.inr 0) or2ChildTree) σ₀ := hcons
    change dpNiceTree ℝ≥0 or2Query z ψ (.forget (Sum.inr 0) or2ChildTree) σ₀ = _
    rw [dpNiceTree_forget_inr_of_consistent ℝ≥0 or2Query z ψ 0 or2ChildTree σ₀ hcons', ht5, ht5]
    simp only [extendBagState, ↓reduceDIte, ↓reduceIte, Bool.true_eq_false, boolToReal_false,
      boolToReal_true, mul_zero, mul_one, ψ, Real.exp_zero, Real.toNNReal_one]
    ring
  exact ⟨ht1, ht2, ht3, ht4, ht5, hroot⟩

/-- **Case-2 Public Refutation of `thm:correctness_dyn_prog` (Sum-Product, `main.tex:689-691`)**:
on `or2Query` (`f(x_0, x_1) = x_0 ∨ x_1`) and its optimal width-1 nice tree decomposition
`orNiceTD`, for EVERY real weight vector `z : Fin 1 → ℝ`, Algorithm 2 (`alg:dp_nice_td`) outputs
`1 + 4 e^{z_0}` instead of the true partition function `valueFunc = 1 + 3 e^{z_0}`. -/
theorem not_correctness_dyn_prog_sumProduct (z : Fin 1 → ℝ) (σ₀ : BagState orNiceTD.tree) :
    let ψ : ℝ → ℝ≥0 := fun r ↦ Real.toNNReal (Real.exp r)
    dpNiceTree ℝ≥0 or2Query z ψ orNiceTD.tree σ₀ ≠
      valueFunc ℝ≥0 or2Query z ψ orNiceTD.tree σ₀ := by
  intro ψ
  rw [(dpNiceTree_or2_eval z).2.2.2.2.2 σ₀, valueFunc_root_eq_semiringObj,
    or2_semiringObj_sumProduct]
  intro heq
  have hreal := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) heq
  push_cast at hreal
  have hpos : 0 < ((Real.toNNReal (Real.exp (z 0)) : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]; exact Real.exp_pos _
  linarith

/-! ### Case-2 Refutation of `thm:correctness_dyn_prog` (Max-Plus Optimization Case) -/

/-- Three-query family `{x_0 ∨ x_1, x_0, x_1}` on `{0, 1}^2` refuting Algorithm 2 in max-plus. -/
@[expose] def maxPlusOrQuery : Fin 3 → BoolQuery 2 := fun q x ↦
  match q with
  | 0 => x 0 || x 1
  | 1 => x 0
  | 2 => x 1

/-- Valid width-2 nice tree decomposition for `maxPlusOrQuery`. -/
@[expose] def maxPlusOrTree : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) :=
  .forget (Sum.inr 0)
    (.forget (Sum.inl 1)
      (.forget (Sum.inr 2)
        (.introduce (Sum.inr 2)
          (.introduce (Sum.inl 1)
            (.forget (Sum.inl 0)
              (.forget (Sum.inr 1)
                (.introduce (Sum.inr 1)
                  (.introduce (Sum.inl 0)
                    (.introduce (Sum.inr 0) .leaf)))))))))

/-- Bundled `NiceTreeDecomposition` of `incidenceGraph maxPlusOrQuery` (width `2`). -/
def maxPlusOrNiceTD : NiceTreeDecomposition (incidenceGraph maxPlusOrQuery) where
  tree := maxPlusOrTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag v := by rcases v with i | q <;> [fin_cases i; fin_cases q] <;> decide
  exists_adj_mem_bag u v huv := by
    have hs1 : (1 : Fin 2) ∉ scope (maxPlusOrQuery 1) := by
      rw [mem_scope]; push Not; intro x; simp [maxPlusOrQuery]
    have hs2 : (0 : Fin 2) ∉ scope (maxPlusOrQuery 2) := by
      rw [mem_scope]; push Not; intro x; simp [maxPlusOrQuery]
    rcases u with i | q <;> rcases v with j | r
    · exact absurd huv (incidenceGraph_adj_inl_inl _ _ _)
    · rw [incidenceGraph_adj_inl_inr] at huv
      fin_cases r <;> fin_cases i
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))))
      · exact absurd huv hs1
      · exact absurd huv hs2
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    · rw [incidenceGraph_adj_inr_inl] at huv
      fin_cases q <;> fin_cases j
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))))))
      · exact absurd huv hs1
      · exact absurd huv hs2
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by decide))))
    · exact absurd huv (incidenceGraph_adj_inr_inr _ _ _)

/-- **Case-2 Public Refutation of `thm:correctness_dyn_prog` (Max-Plus, `main.tex:689-691`)**:
on `maxPlusOrQuery = {x_0 ∨ x_1, x_0, x_1}` with weights `z = (1, -10, -10)` and valid nice tree
decomposition `maxPlusOrNiceTD`, the true max-plus objective is `0` (attained at `(0, 0)`),
whereas Algorithm 2 (`alg:dp_nice_td`) returns `+1 ≠ 0`. -/
theorem not_correctness_dyn_prog_maxPlus (σ₀ : BagState maxPlusOrNiceTD.tree) :
    let z : Fin 3 → ℝ := fun q ↦ match q with | 0 => 1 | 1 => -10 | 2 => -10
    valueFunc MaxPlus maxPlusOrQuery z toMaxPlus maxPlusOrNiceTD.tree σ₀ = toMaxPlus 0 ∧
    dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus maxPlusOrNiceTD.tree σ₀ = toMaxPlus 1 ∧
    dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus maxPlusOrNiceTD.tree σ₀ ≠
      valueFunc MaxPlus maxPlusOrQuery z toMaxPlus maxPlusOrNiceTD.tree σ₀ := by
  intro z
  have hval : valueFunc MaxPlus maxPlusOrQuery z toMaxPlus maxPlusOrNiceTD.tree σ₀ =
      toMaxPlus 0 := by
    rw [valueFunc_root_eq_semiringObj, semiringObj_maxPlus]
    congr 1
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro x _
      simp only [Fin.sum_univ_three, maxPlusOrQuery, z]
      cases x 0 <;> cases x 1 <;> norm_num [boolToReal_true, boolToReal_false]
    · calc (0 : ℝ)
          = ∑ q : Fin 3, z q * boolToReal (maxPlusOrQuery q (fun _ ↦ false)) := by
              simp [Fin.sum_univ_three, maxPlusOrQuery, z]
        _ ≤ Finset.univ.sup' Finset.univ_nonempty
              (fun x : Domain 2 ↦ ∑ q : Fin 3, z q * boolToReal (maxPlusOrQuery q x)) :=
            Finset.le_sup' (f := fun x : Domain 2 ↦
              ∑ q : Fin 3, z q * boolToReal (maxPlusOrQuery q x)) (Finset.mem_univ _)
  set s1 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .introduce (Sum.inr 0) .leaf
  set s2 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .introduce (Sum.inl 0) s1
  set s3 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .introduce (Sum.inr 1) s2
  set s4 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .forget (Sum.inr 1) s3
  set s5 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .forget (Sum.inl 0) s4
  set s6 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .introduce (Sum.inl 1) s5
  set s7 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .introduce (Sum.inr 2) s6
  set s8 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .forget (Sum.inr 2) s7
  set s9 : SimpleGraph.NiceTree (Fin 2 ⊕ Fin 3) := .forget (Sum.inl 1) s8
  have hs1 : ∀ σ : BagState s1,
      dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s1 σ = toMaxPlus 0 := by
    intro σ
    have hc : IsConsistent maxPlusOrQuery s1 σ := by
      intro q hq
      have hq0 : q = 0 := by fin_cases q <;> simp [s1, SimpleGraph.NiceTree.bag] at hq ⊢
      subst hq0
      cases hb : σ ⟨Sum.inr 0, hq⟩
      · exact ⟨fun _ ↦ false, fun i hi ↦ by
          fin_cases i <;> simp [s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      · exact ⟨fun _ ↦ true, fun i hi ↦ by
          fin_cases i <;> simp [s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
    rw [dpNiceTree_introduce_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inr 0) .leaf σ
      hc, dpNiceTree_leaf, toMaxPlus_zero_eq_one]
  have hs2 : ∀ σ : BagState s2, dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s2 σ =
      if σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
      then 0 else toMaxPlus 0 := by
    intro σ
    by_cases hbad : σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent maxPlusOrQuery s2 σ := by
        intro hc
        rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy0 := (hy 0 (by decide)).trans hbad.1
        simp [maxPlusOrQuery, hy0, hbad.2] at hfy
      rw [dpNiceTree_introduce_of_not_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inl 0) s1 σ
        hnot, ite_eq_left hbad]
    · have hc : IsConsistent maxPlusOrQuery s2 σ := by
        intro q hq
        have hq0 : q = 0 := by fin_cases q <;> simp [s2, s1, SimpleGraph.NiceTree.bag] at hq ⊢
        subst hq0
        cases hx0 : σ ⟨Sum.inl 0, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then false else true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact absurd ⟨hx0, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      rw [dpNiceTree_introduce_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inl 0) s1 σ hc,
        hs1, ite_eq_right hbad]
  have hs3 : ∀ σ : BagState s3, dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s3 σ =
      if σ ⟨Sum.inr 1, by decide⟩ = σ ⟨Sum.inl 0, by decide⟩ ∧
          ¬(σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false)
      then toMaxPlus 0 else 0 := by
    intro σ
    by_cases hok : σ ⟨Sum.inr 1, by decide⟩ = σ ⟨Sum.inl 0, by decide⟩ ∧
        ¬(σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false)
    · have hc : IsConsistent maxPlusOrQuery s3 σ := by
        intro q hq
        fin_cases q
        · dsimp only at hq ⊢
          rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inl 0, by decide⟩) with hx0 | hx0 <;>
            rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inr 0, hq⟩) with huf | huf
          · exact ⟨fun _ ↦ true, fun i hi ↦ by
              fin_cases i
              · exact hx0.symm
              · simp [s3, s2, s1, SimpleGraph.NiceTree.bag] at hi,
              by simp [maxPlusOrQuery, huf]⟩
          · exact absurd ⟨hx0, huf⟩ hok.2
          · exact ⟨fun i ↦ if i = 0 then false else true, fun i hi ↦ by
              fin_cases i
              · exact hx0.symm
              · simp [s3, s2, s1, SimpleGraph.NiceTree.bag] at hi,
              by simp [maxPlusOrQuery, huf]⟩
          · exact ⟨fun _ ↦ false, fun i hi ↦ by
              fin_cases i
              · exact hx0.symm
              · simp [s3, s2, s1, SimpleGraph.NiceTree.bag] at hi,
              by simp [maxPlusOrQuery, huf]⟩
        · dsimp only at hq ⊢
          exact ⟨fun _ ↦ σ ⟨Sum.inl 0, by decide⟩, fun i hi ↦ by
            fin_cases i
            · rfl
            · simp [s3, s2, s1, SimpleGraph.NiceTree.bag] at hi,
            by simpa [maxPlusOrQuery] using hok.1.symm⟩
        · simp [s3, s2, s1, SimpleGraph.NiceTree.bag] at hq
      rw [dpNiceTree_introduce_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inr 1) s2 σ hc,
        hs2, ite_eq_left hok]
      simp [restrictBagState, hok.2]
    · have hnot : ¬ IsConsistent maxPlusOrQuery s3 σ := by
        intro hc
        by_cases h1 : σ ⟨Sum.inr 1, by decide⟩ = σ ⟨Sum.inl 0, by decide⟩
        · have hbad : σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false := by
            by_contra h2; exact hok ⟨h1, h2⟩
          rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
          have hy0 := (hy 0 (by decide)).trans hbad.1
          simp [maxPlusOrQuery, hy0, hbad.2] at hfy
        · rcases hc 1 (by decide) with ⟨y, hy, hfy⟩
          have hy0 := hy 0 (by decide)
          simp [maxPlusOrQuery, hy0] at hfy
          exact h1 hfy.symm
      rw [dpNiceTree_introduce_of_not_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inr 1) s2 σ
        hnot, ite_eq_right hok]
  have hs4 : ∀ σ : BagState s4, dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s4 σ =
      if σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false then 0
      else if σ ⟨Sum.inl 0, by decide⟩ = false then toMaxPlus 0 else toMaxPlus (-10) := by
    intro σ
    by_cases hbad : σ ⟨Sum.inl 0, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent maxPlusOrQuery s4 σ := by
        intro hc
        rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy0 := (hy 0 (by decide)).trans hbad.1
        simp [maxPlusOrQuery, hy0, hbad.2] at hfy
      rw [dpNiceTree_forget_inr_of_not_consistent MaxPlus maxPlusOrQuery z toMaxPlus 1 s3 σ hnot,
        ite_eq_left hbad]
    · have hc : IsConsistent maxPlusOrQuery s4 σ := by
        intro q hq
        have hq0 : q = 0 := by
          fin_cases q <;> simp [s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hq ⊢
        subst hq0
        cases hx0 : σ ⟨Sum.inl 0, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then false else true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
        · exact absurd ⟨hx0, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · exact hx0.symm
            · simp [s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      rw [dpNiceTree_forget_inr_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus 1 s3 σ hc, hs3,
        hs3]
      simp only [extendBagState, z]
      rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inl 0, by decide⟩) with hx0 | hx0 <;>
        rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inr 0, by decide⟩) with huf | huf
      · simp [hx0, huf]
      · exact absurd ⟨hx0, huf⟩ hbad
      · simp [hx0, huf]
      · simp [hx0, huf]
  have hs5 : ∀ σ : BagState s5,
      dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s5 σ = toMaxPlus 0 := by
    intro σ
    have hc : IsConsistent maxPlusOrQuery s5 σ := by
      intro q hq
      have hq0 : q = 0 := by
        fin_cases q <;> simp [s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hq ⊢
      subst hq0
      cases hb : σ ⟨Sum.inr 0, hq⟩
      · exact ⟨fun _ ↦ false, fun i hi ↦ by
          fin_cases i <;> simp [s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
      · exact ⟨fun _ ↦ true, fun i hi ↦ by
          fin_cases i <;> simp [s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi, rfl⟩
    rw [dpNiceTree_forget_inl_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus 0 s4 σ hc, hs4, hs4]
    simp only [extendBagState]
    rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inr 0, by decide⟩) with hb | hb
    · simp only [hb, reduceCtorEq, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false, false_and,
        true_and, ↓reduceIte, toMaxPlus_add_eq_max]
      congr 1; norm_num
    · simp [hb]
  have hs6 : ∀ σ : BagState s6, dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s6 σ =
      if σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
      then 0 else toMaxPlus 0 := by
    intro σ
    by_cases hbad : σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent maxPlusOrQuery s6 σ := by
        intro hc
        rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy1 := (hy 1 (by decide)).trans hbad.1
        simp [maxPlusOrQuery, hy1, hbad.2] at hfy
      rw [dpNiceTree_introduce_of_not_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inl 1) s5 σ
        hnot, ite_eq_left hbad]
    · have hc : IsConsistent maxPlusOrQuery s6 σ := by
        intro q hq
        have hq0 : q = 0 := by
          fin_cases q <;> simp [s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hq ⊢
        subst hq0
        cases hx1 : σ ⟨Sum.inl 1, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · simp [s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then true else false, fun i hi ↦ by
            fin_cases i
            · simp [s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact absurd ⟨hx1, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · simp [s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
      rw [dpNiceTree_introduce_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inl 1) s5 σ hc,
        hs5, ite_eq_right hbad]
  have hs7 : ∀ σ : BagState s7, dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s7 σ =
      if σ ⟨Sum.inr 2, by decide⟩ = σ ⟨Sum.inl 1, by decide⟩ ∧
          ¬(σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false)
      then toMaxPlus 0 else 0 := by
    intro σ
    by_cases hok : σ ⟨Sum.inr 2, by decide⟩ = σ ⟨Sum.inl 1, by decide⟩ ∧
        ¬(σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false)
    · have hc : IsConsistent maxPlusOrQuery s7 σ := by
        intro q hq
        fin_cases q
        · dsimp only at hq ⊢
          rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inl 1, by decide⟩) with hx1 | hx1 <;>
            rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inr 0, hq⟩) with huf | huf
          · exact ⟨fun _ ↦ true, fun i hi ↦ by
              fin_cases i
              · simp [s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
              · exact hx1.symm, by simp [maxPlusOrQuery, huf]⟩
          · exact absurd ⟨hx1, huf⟩ hok.2
          · exact ⟨fun i ↦ if i = 0 then true else false, fun i hi ↦ by
              fin_cases i
              · simp [s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
              · exact hx1.symm, by simp [maxPlusOrQuery, huf]⟩
          · exact ⟨fun _ ↦ false, fun i hi ↦ by
              fin_cases i
              · simp [s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
              · exact hx1.symm, by simp [maxPlusOrQuery, huf]⟩
        · simp [s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hq
        · dsimp only at hq ⊢
          exact ⟨fun _ ↦ σ ⟨Sum.inl 1, by decide⟩, fun i hi ↦ by
            fin_cases i
            · simp [s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · rfl,
            by simpa [maxPlusOrQuery] using hok.1.symm⟩
      rw [dpNiceTree_introduce_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inr 2) s6 σ hc,
        hs6, ite_eq_left hok]
      simp [restrictBagState, hok.2]
    · have hnot : ¬ IsConsistent maxPlusOrQuery s7 σ := by
        intro hc
        by_cases h2 : σ ⟨Sum.inr 2, by decide⟩ = σ ⟨Sum.inl 1, by decide⟩
        · have hbad : σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false := by
            by_contra h3; exact hok ⟨h2, h3⟩
          rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
          have hy1 := (hy 1 (by decide)).trans hbad.1
          simp [maxPlusOrQuery, hy1, hbad.2] at hfy
        · rcases hc 2 (by decide) with ⟨y, hy, hfy⟩
          have hy1 := hy 1 (by decide)
          simp [maxPlusOrQuery, hy1] at hfy
          exact h2 hfy.symm
      rw [dpNiceTree_introduce_of_not_consistent MaxPlus maxPlusOrQuery z toMaxPlus (Sum.inr 2) s6 σ
        hnot, ite_eq_right hok]
  have hs8 : ∀ σ : BagState s8, dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s8 σ =
      if σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false then 0
      else if σ ⟨Sum.inl 1, by decide⟩ = false then toMaxPlus 0 else toMaxPlus (-10) := by
    intro σ
    by_cases hbad : σ ⟨Sum.inl 1, by decide⟩ = true ∧ σ ⟨Sum.inr 0, by decide⟩ = false
    · have hnot : ¬ IsConsistent maxPlusOrQuery s8 σ := by
        intro hc
        rcases hc 0 (by decide) with ⟨y, hy, hfy⟩
        have hy1 := (hy 1 (by decide)).trans hbad.1
        simp [maxPlusOrQuery, hy1, hbad.2] at hfy
      rw [dpNiceTree_forget_inr_of_not_consistent MaxPlus maxPlusOrQuery z toMaxPlus 2 s7 σ hnot,
        ite_eq_left hbad]
    · have hc : IsConsistent maxPlusOrQuery s8 σ := by
        intro q hq
        have hq0 : q = 0 := by
          fin_cases q <;> simp [s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hq ⊢
        subst hq0
        cases hx1 : σ ⟨Sum.inl 1, by decide⟩ <;> cases huf : σ ⟨Sum.inr 0, hq⟩
        · exact ⟨fun _ ↦ false, fun i hi ↦ by
            fin_cases i
            · simp [s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact ⟨fun i ↦ if i = 0 then true else false, fun i hi ↦ by
            fin_cases i
            · simp [s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
        · exact absurd ⟨hx1, huf⟩ hbad
        · exact ⟨fun _ ↦ true, fun i hi ↦ by
            fin_cases i
            · simp [s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi
            · exact hx1.symm, rfl⟩
      rw [dpNiceTree_forget_inr_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus 2 s7 σ hc, hs7,
        hs7]
      simp only [extendBagState, z]
      rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inl 1, by decide⟩) with hx1 | hx1 <;>
        rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inr 0, by decide⟩) with huf | huf
      · simp [hx1, huf]
      · exact absurd ⟨hx1, huf⟩ hbad
      · simp [hx1, huf]
      · simp [hx1, huf]
  have hs9 : ∀ σ : BagState s9,
      dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus s9 σ = toMaxPlus 0 := by
    intro σ
    have hc : IsConsistent maxPlusOrQuery s9 σ := by
      intro q hq
      have hq0 : q = 0 := by
        fin_cases q <;> simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hq ⊢
      subst hq0
      cases hb : σ ⟨Sum.inr 0, hq⟩
      · exact ⟨fun _ ↦ false, fun i hi ↦ by
          fin_cases i <;> simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi,
          rfl⟩
      · exact ⟨fun _ ↦ true, fun i hi ↦ by
          fin_cases i <;> simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, SimpleGraph.NiceTree.bag] at hi,
          rfl⟩
    rw [dpNiceTree_forget_inl_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus 1 s8 σ hc, hs8, hs8]
    simp only [extendBagState]
    rcases Bool.eq_false_or_eq_true (σ ⟨Sum.inr 0, by decide⟩) with hb | hb
    · simp only [hb, reduceCtorEq, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false, false_and,
        true_and, ↓reduceIte, toMaxPlus_add_eq_max]
      congr 1; norm_num
    · simp [hb]
  have hdp : dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus maxPlusOrNiceTD.tree σ₀ =
      toMaxPlus 1 := by
    have hc : IsConsistent maxPlusOrQuery maxPlusOrNiceTD.tree σ₀ := by
      intro q hq; rw [maxPlusOrNiceTD.bag_root] at hq; exact absurd hq (Finset.notMem_empty _)
    have hc' : IsConsistent maxPlusOrQuery (.forget (Sum.inr 0) s9) σ₀ := hc
    change dpNiceTree MaxPlus maxPlusOrQuery z toMaxPlus (.forget (Sum.inr 0) s9) σ₀ = _
    rw [dpNiceTree_forget_inr_of_consistent MaxPlus maxPlusOrQuery z toMaxPlus 0 s9 σ₀ hc', hs9,
      hs9]
    simp only [boolToReal_false, boolToReal_true, mul_zero, mul_one, z, toMaxPlus_mul_eq_add,
      toMaxPlus_add_eq_max]
    congr 1; norm_num
  refine ⟨hval, hdp, ?_⟩
  rw [hval, hdp]
  intro h
  have h10 := toMaxPlus_injective h
  norm_num at h10

end Papers.arxiv_2606_11283
