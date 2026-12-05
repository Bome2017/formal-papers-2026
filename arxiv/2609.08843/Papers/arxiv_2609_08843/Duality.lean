module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Pujol, "Graph-based automata",
   arXiv:2609.08843 (v1), https://arxiv.org/abs/2609.08843. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Computability.DFA
public import Papers.arxiv_2609_08843.BasicProperties
public import Papers.arxiv_2609_08843.TreeAutomata

/-!
# Homomorphism Duality and Homomorphism-Minimal Graph Automata

Formalizes Section 4 ("Homomorphism duality", lines 662–747) and Proposition 23
(`prop:path-to-tree`, lines 655–660) of Cyril Pujol, *Graph-based automata*
(`arXiv:2609.08843v1`):

- **Theorem 25 (`thm:duality-regular`)**: For any bottom-up decorated tree automaton
  `A : BottomUpTreeAutomaton C Q`, construction of the dual decorated graph `A.dualGraph` on
  `A.DualVertex` (finite whenever `C` and `Q` are finite) satisfying
  $\mathrm{Disjoint}(L(A), L^{\mathrm{tree}}(G)) \iff \mathrm{Nonempty}(G \to \mathcal{G}_A)$
  (`BottomUpTreeAutomaton.disjoint_language_treeLanguage_iff_nonempty_hom_dualGraph`).
- **Theorem 24 (`thm:duality-single-tree`)**: For any rooted decorated tree `T : RootedTree C`,
  construction of the finite subformula closure `T.subformulaClosure` and finite dual graph
  `T.dualGraph` on `T.DualVertex` satisfying $T \notin L^{\mathrm{tree}}(G) \iff
  \mathrm{Nonempty}(G \to \mathcal{G}_T)$
  (`RootedTree.not_mem_treeLanguage_iff_nonempty_hom_dualGraph`,
  `RootedTree.isEmpty_hom_iff_nonempty_hom_dualGraph`).
- **Corollary 26 (`cor:tree-hom-minimal`)**: For any decorated graph `H`, construction of the
  complement bottom-up tree automaton `H.complementTreeAutomaton` recognizing
  $(L^{\mathrm{tree}}(H))^c$ and the homomorphism-minimal decorated graph `H.treeHomMinimalGraph`
  ($\mathcal{C}^{\mathrm{tree}}_L$) satisfying $L^{\mathrm{tree}}(\mathcal{C}^{\mathrm{tree}}_L) =
  L^{\mathrm{tree}}(H)$ and $L^{\mathrm{tree}}(G) \subseteq L^{\mathrm{tree}}(H) \iff
  \mathrm{Nonempty}(G \to \mathcal{C}^{\mathrm{tree}}_L)$.
- **Proposition 28 (`prop:NFA-hom-minimal`, Carrez 1970), Corollary 27 (`cor:hom-minimal`), and
  Proposition 23 (`prop:path-to-tree`)**: NFA homomorphisms (`NFA.Hom`), trim NFAs (`NFA.IsTrim`),
  the Carrez universal NFA (`carrezDFA_NFA`, `accepts_le_iff_nonempty_nfa_hom`), the Carrez
  homomorphism-minimal decorated graph (`carrezGraph`, `DecoratedGraph.pathHomMinimalGraph`,
  `exists_homMinimalGraph_of_graphBasedLanguage`), and the regularity of the union of all
  graph-based tree languages whose path language is $L$
  (`pathToTree_lift_eq_treeLanguage_pathHomMinimalGraph`, `pathToTree_lift_isRegularTreeLanguage`).
-/

@[expose] public section

namespace Papers.arxiv_2609_08843

universe u v

/-! ### Theorem 25: Homomorphism Duality for Regular Tree Languages -/

namespace BottomUpTreeAutomaton

variable {C Q V : Type*}

/-- Vertex type of the dual decorated graph $\mathcal{G}_A$ of a bottom-up tree automaton `A`:
pairs $(W_1, W_2) \in \mathcal{P}(Q) \times \mathcal{P}(\mathrm{DirArrow}(C) \times Q)$ closed
under the transition rules of `A` and disjoint from `A.accept` (lines 690–708). -/
def DualVertex (A : BottomUpTreeAutomaton C Q) : Type _ :=
  {w : Set Q × Set (DirArrow C × Q) //
    (∀ r ∈ A.rules, (∀ s ∈ r.1, s ∈ w.2) → r.2 ∈ w.1) ∧ Disjoint w.1 A.accept}

instance instFiniteDualVertex (A : BottomUpTreeAutomaton C Q) [Finite C] [Finite Q] :
    Finite A.DualVertex := Subtype.finite

/-- The dual decorated graph $\mathcal{G}_A$ of a bottom-up tree automaton `A` (Theorem 25,
lines 690–708). -/
def dualGraph (A : BottomUpTreeAutomaton C Q) : DecoratedGraph A.DualVertex C where
  adj w₁ w₂ c :=
    (∀ q ∈ w₂.1.1, (.fwd c, q) ∈ w₁.1.2) ∧ (∀ q ∈ w₁.1.1, (.bwd c, q) ∈ w₂.1.2)

theorem dualGraph_step_mem (A : BottomUpTreeAutomaton C Q) {w₁ w₂ : A.DualVertex}
    {a : DirArrow C} (hstep : w₂ ∈ A.dualGraph.toNFA.step w₁ a) {q : Q} (hq : q ∈ w₂.1.1) :
    (a, q) ∈ w₁.1.2 := by
  cases a with | fwd c => exact hstep.1 q hq | bwd c => exact hstep.2 q hq

/-- If `A` accepts `T` at state `q` and `A.dualGraph` accepts `T` at dual vertex `w`, then
`q ∈ w.1.1`. -/
theorem mem_dualVertex_of_acceptsAt_of_dualGraph_acceptsRootedTreeAt
    (A : BottomUpTreeAutomaton C Q) {T : RootedTree C} {q : Q} {w : A.DualVertex}
    (hA : A.AcceptsAt T q) (hG : A.dualGraph.AcceptsRootedTreeAt T w) : q ∈ w.1.1 := by
  induction hA generalizing w with
  | node branches q_child p hrule _ ih =>
    apply w.2.1 _ hrule; intro s hs; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    rw [DecoratedGraph.acceptsRootedTreeAt_node] at hG
    obtain ⟨w', hstep, hw'⟩ := hG (branches.get i) (List.get_mem branches i)
    exact A.dualGraph_step_mem hstep (ih i hw')

/-- `A.dualGraph` accepts no tree in `A.language` (line 722). -/
theorem disjoint_language_dualGraph_treeLanguage (A : BottomUpTreeAutomaton C Q) :
    Disjoint A.language A.dualGraph.treeLanguage := by
  rw [Set.disjoint_left]; rintro T ⟨q, hq_acc, hAq⟩ ⟨w, hw⟩
  exact Set.disjoint_left.mp w.2.2
    (A.mem_dualVertex_of_acceptsAt_of_dualGraph_acceptsRootedTreeAt hAq hw) hq_acc

/-- **Theorem 25 (`thm:duality-regular`)**: For any bottom-up decorated tree automaton `A` and
decorated graph `G`, $L(A) \cap L^{\mathrm{tree}}(G) = \emptyset$ if and only if there exists a
decorated graph homomorphism $G \to \mathcal{G}_A$. -/
theorem disjoint_language_treeLanguage_iff_nonempty_hom_dualGraph
    (A : BottomUpTreeAutomaton C Q) (G : DecoratedGraph V C) :
    Disjoint A.language G.treeLanguage ↔ Nonempty (G →dg A.dualGraph) := by
  refine ⟨fun hdisj ↦ ?_, fun ⟨f⟩ ↦
    A.disjoint_language_dualGraph_treeLanguage.mono_right f.treeLanguage_subset⟩
  let w₁ : V → Set Q := fun u ↦
    {q : Q | ∃ T : RootedTree C, A.AcceptsAt T q ∧ G.AcceptsRootedTreeAt T u}
  let w₂ : V → Set (DirArrow C × Q) := fun u ↦
    {s : DirArrow C × Q | ∃ v ∈ G.toNFA.step u s.1, s.2 ∈ w₁ v}
  have hclosed : ∀ (u : V), ∀ r ∈ A.rules, (∀ s ∈ r.1, s ∈ w₂ u) → r.2 ∈ w₁ u := by
    rintro u ⟨star, p⟩ hrule hstar
    have hex : ∀ i : Fin star.length,
        ∃ T : RootedTree C, A.AcceptsAt T (star.get i).2 ∧
          ∃ v ∈ G.toNFA.step u (star.get i).1, G.AcceptsRootedTreeAt T v := fun i ↦ by
      obtain ⟨v, hv, T, hAT, hGT⟩ := hstar (star.get i) (List.get_mem star i)
      exact ⟨T, hAT, v, hv, hGT⟩
    choose T_child hA_child hG_child using hex
    let branches : List (DirArrow C × RootedTree C) :=
      List.ofFn (fun i : Fin star.length ↦ ((star.get i).1, T_child i))
    refine ⟨.node branches, ?_, ?_⟩
    · have hlen : branches.length = star.length := List.length_ofFn
      let q_fn : Fin branches.length → Q := fun i ↦ (star.get (i.cast hlen)).2
      refine AcceptsAt.node branches q_fn p ?_ fun i ↦ ?_
      · have hEq : List.ofFn (fun i : Fin branches.length ↦ ((branches.get i).1, q_fn i)) =
            star := List.ext_getElem (by simp [branches]) (fun n _ _ ↦ by simp [branches, q_fn])
        rwa [hEq]
      · simp only [branches, q_fn, List.get_eq_getElem, List.getElem_ofFn]
        exact hA_child (i.cast hlen)
    · rw [DecoratedGraph.acceptsRootedTreeAt_node]
      intro b hb; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb; exact hG_child i
  have hdisj_u : ∀ u : V, Disjoint (w₁ u) A.accept := fun u ↦ by
    rw [Set.disjoint_left]; rintro q ⟨T, hAT, hGT⟩ hq_acc
    exact Set.disjoint_left.mp hdisj ⟨q, hq_acc, hAT⟩ ⟨u, hGT⟩
  exact ⟨{
    toFun := fun u ↦ ⟨(w₁ u, w₂ u), hclosed u, hdisj_u u⟩
    map_adj' := fun {u v c} hadj ↦
      ⟨fun q hqv ↦ ⟨v, hadj, hqv⟩, fun q hqu ↦ ⟨u, hadj, hqu⟩⟩ }⟩

end BottomUpTreeAutomaton

/-! ### Theorem 24: Homomorphism Duality for a Single Decorated Tree -/

namespace RootedTree

variable {C V : Type*}

/-- Finite list of subformula trees of `T` closed under `.node []` and splitting
`.node ((a, S) :: rest)` into `S` and `.node rest`. -/
def subformulaList : RootedTree C → List (RootedTree C)
  | .node branches => .node branches :: go branches
where
  /-- Auxiliary recursion collecting subformula trees across a branch list. -/
  go : List (DirArrow C × RootedTree C) → List (RootedTree C)
    | [] => [.node []]
    | (a, S) :: rest => .node ((a, S) :: rest) :: (subformulaList S ++ go rest)

/-- The finite subformula closure $\mathrm{Cl}(T)$ of a rooted tree `T` (Theorem 24). -/
def subformulaClosure (T : RootedTree C) : Set (RootedTree C) :=
  {S | S ∈ T.subformulaList}

@[simp] theorem mem_subformulaClosure {T S : RootedTree C} :
    S ∈ T.subformulaClosure ↔ S ∈ T.subformulaList := Iff.rfl

theorem finite_subformulaClosure (T : RootedTree C) : T.subformulaClosure.Finite :=
  List.finite_toSet T.subformulaList

instance instFiniteSubformulaClosure (T : RootedTree C) : Finite T.subformulaClosure :=
  T.finite_subformulaClosure.to_subtype

theorem self_mem_subformulaClosure (T : RootedTree C) : T ∈ T.subformulaClosure := by
  cases T; exact List.mem_cons_self

private theorem node_mem_subformulaList_go (b : List (DirArrow C × RootedTree C)) :
    RootedTree.node b ∈ subformulaList.go b := by
  cases b with
  | nil => exact List.mem_singleton_self _
  | cons p rest => rcases p with ⟨a, S⟩; exact List.mem_cons_self

private theorem single_mem_subformulaList_go (b : List (DirArrow C × RootedTree C)) :
    RootedTree.single C ∈ subformulaList.go b := by
  induction b with
  | nil => exact List.mem_singleton_self _
  | cons p rest ih =>
    rcases p with ⟨a, S⟩; exact List.mem_cons_of_mem _ (List.mem_append_right _ ih)

theorem single_mem_subformulaClosure (T : RootedTree C) :
    RootedTree.single C ∈ T.subformulaClosure := by
  cases T with | node b => exact List.mem_cons_of_mem _ (single_mem_subformulaList_go b)

private theorem subformulaList_subset_of_mem :
    ∀ {T S : RootedTree C}, S ∈ T.subformulaList → S.subformulaList ⊆ T.subformulaList := by
  intro T; induction T using cons_ind with
  | nil =>
    intro S hS
    simp only [subformulaList, subformulaList.go, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at hS
    subst hS; exact List.Subset.refl _
  | cons a₀ S₀ rest ihS₀ ihrest =>
    intro S hS
    have hrest_sub : (RootedTree.node rest).subformulaList ⊆
        (RootedTree.node ((a₀, S₀) :: rest)).subformulaList := by
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX'
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (node_mem_subformulaList_go rest)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hX'))
    rcases List.mem_cons.mp hS with rfl | hS_go
    · exact List.Subset.refl _
    · rcases List.mem_cons.mp hS_go with rfl | hS_app
      · exact List.Subset.refl _
      · rcases List.mem_append.mp hS_app with hS_in_S₀ | hS_in_rest
        · intro X hX
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_append_left _ (ihS₀ hS_in_S₀ hX)))
        · intro X hX
          exact hrest_sub (ihrest (List.mem_cons_of_mem _ hS_in_rest) hX)

theorem child_mem_subformulaClosure {T : RootedTree C} {a : DirArrow C} {S : RootedTree C}
    {rest : List (DirArrow C × RootedTree C)}
    (h : RootedTree.node ((a, S) :: rest) ∈ T.subformulaClosure) :
    S ∈ T.subformulaClosure :=
  subformulaList_subset_of_mem h
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ S.self_mem_subformulaClosure)))

theorem rest_mem_subformulaClosure {T : RootedTree C} {a : DirArrow C} {S : RootedTree C}
    {rest : List (DirArrow C × RootedTree C)}
    (h : RootedTree.node ((a, S) :: rest) ∈ T.subformulaClosure) :
    RootedTree.node rest ∈ T.subformulaClosure :=
  subformulaList_subset_of_mem h
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (node_mem_subformulaList_go rest))))

/-- Vertex type of the finite dual decorated graph $\mathcal{G}_T$ of a single rooted tree `T`:
subsets $X \subseteq \mathrm{Cl}(T)$ containing the 1-vertex tree `.single C` and omitting `T`. -/
def DualVertex (T : RootedTree C) : Type _ :=
  {X : Set T.subformulaClosure //
    (⟨T, T.self_mem_subformulaClosure⟩ ∉ X) ∧
    (∀ h : RootedTree.single C ∈ T.subformulaClosure, ⟨RootedTree.single C, h⟩ ∈ X)}

instance instFiniteDualVertex (T : RootedTree C) : Finite T.DualVertex :=
  Subtype.finite

/-- The finite dual decorated graph $\mathcal{G}_T$ of a rooted tree `T` (Theorem 24,
lines 668–674). -/
def dualGraph (T : RootedTree C) : DecoratedGraph T.DualVertex C where
  adj X₁ X₂ c :=
    (∀ (S : RootedTree C) (rest : List (DirArrow C × RootedTree C))
      (hR : RootedTree.node ((.fwd c, S) :: rest) ∈ T.subformulaClosure),
      ⟨S, child_mem_subformulaClosure hR⟩ ∈ X₂.1 →
      ⟨.node rest, rest_mem_subformulaClosure hR⟩ ∈ X₁.1 →
      ⟨.node ((.fwd c, S) :: rest), hR⟩ ∈ X₁.1) ∧
    (∀ (S : RootedTree C) (rest : List (DirArrow C × RootedTree C))
      (hR : RootedTree.node ((.bwd c, S) :: rest) ∈ T.subformulaClosure),
      ⟨S, child_mem_subformulaClosure hR⟩ ∈ X₁.1 →
      ⟨.node rest, rest_mem_subformulaClosure hR⟩ ∈ X₂.1 →
      ⟨.node ((.bwd c, S) :: rest), hR⟩ ∈ X₂.1)

private theorem dualGraph_accepts_subformula (T : RootedTree C) {G : DecoratedGraph V C}
    (f : G →dg T.dualGraph) :
    ∀ (R : RootedTree C) (hR : R ∈ T.subformulaClosure) (u : V),
      G.AcceptsRootedTreeAt R u → ⟨R, hR⟩ ∈ (f u).1 := by
  intro R; induction R using cons_ind with
  | nil => intro hR u _; exact (f u).2.2 hR
  | cons a S rest ihS ihrest =>
    intro hR u ⟨⟨v, hstep, hSv⟩, hrest_u⟩
    have hS_in : ⟨S, child_mem_subformulaClosure hR⟩ ∈ (f v).1 :=
      ihS (child_mem_subformulaClosure hR) v hSv
    have hrest_in : ⟨.node rest, rest_mem_subformulaClosure hR⟩ ∈ (f u).1 :=
      ihrest (rest_mem_subformulaClosure hR) u hrest_u
    cases a with
    | fwd c => exact (f.map_adj hstep).1 S rest hR hS_in hrest_in
    | bwd c => exact (f.map_adj hstep).2 S rest hR hS_in hrest_in

/-- **Theorem 24 (`thm:duality-single-tree`, language form)**: For any rooted tree `T` and
decorated graph `G`, $T \notin L^{\mathrm{tree}}(G) \iff \mathrm{Nonempty}(G \to \mathcal{G}_T)$. -/
theorem not_mem_treeLanguage_iff_nonempty_hom_dualGraph (T : RootedTree C)
    (G : DecoratedGraph V C) :
    T ∉ G.treeLanguage ↔ Nonempty (G →dg T.dualGraph) := by
  refine ⟨fun hnot ↦ ?_, fun ⟨f⟩ ⟨u, hu⟩ ↦
    (f u).2.1 (T.dualGraph_accepts_subformula f T T.self_mem_subformulaClosure u hu)⟩
  refine ⟨{
    toFun := fun u ↦ ⟨{S : T.subformulaClosure | G.AcceptsRootedTreeAt S.1 u},
      fun hTu ↦ hnot ⟨u, hTu⟩, fun _ ↦ trivial⟩
    map_adj' := fun {u v c} hadj ↦
      ⟨fun S rest _ hSv hrest_u ↦ ⟨⟨v, hadj, hSv⟩, hrest_u⟩,
       fun S rest _ hSu hrest_v ↦ ⟨⟨u, hadj, hSu⟩, hrest_v⟩⟩ }⟩

/-- **Theorem 24 (`thm:duality-single-tree`, homomorphism form)**: For any rooted tree `T` and
decorated graph `G`, $T \not\to G \iff G \to \mathcal{G}_T$. -/
theorem isEmpty_hom_iff_nonempty_hom_dualGraph (T : RootedTree C)
    (G : DecoratedGraph V C) :
    IsEmpty (T.toDecoratedGraph →dg G) ↔ Nonempty (G →dg T.dualGraph) := by
  rw [← not_nonempty_iff, ← G.mem_treeLanguage_iff_nonempty_hom,
    T.not_mem_treeLanguage_iff_nonempty_hom_dualGraph G]

end RootedTree

/-! ### Corollary 26: Homomorphism-Minimal Decorated Graph for Tree Languages -/

namespace DecoratedGraph

variable {V W C : Type*}

/-- The deterministic bottom-up tree automaton over state set `Set W` computing `H.rootImages T`
and accepting when `H.rootImages T = ∅`, thereby recognizing $(L^{\mathrm{tree}}(H))^c$
(Corollary 26, line 725). -/
def complementTreeAutomaton (H : DecoratedGraph W C) : BottomUpTreeAutomaton C (Set W) where
  rules := {(star, S) | S = {w : W | ∀ p ∈ star, ∃ w' ∈ H.toNFA.step w p.1, w' ∈ p.2}}
  accept := {∅}

@[simp] theorem complementTreeAutomaton_accept (H : DecoratedGraph W C) :
    H.complementTreeAutomaton.accept = {∅} := rfl

/-- `H.complementTreeAutomaton` accepts `T` at state `S` if and only if `S = H.rootImages T`. -/
@[simp] theorem acceptsAt_complementTreeAutomaton_iff (H : DecoratedGraph W C)
    (T : RootedTree C) (S : Set W) :
    H.complementTreeAutomaton.AcceptsAt T S ↔ S = H.rootImages T := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | node branches q S hrule _ ih =>
      subst hrule
      ext w
      rw [mem_rootImages, acceptsRootedTreeAt_node]
      change (∀ p ∈ List.ofFn (fun i : Fin branches.length ↦ ((branches.get i).1, q i)),
          ∃ w' ∈ H.toNFA.step w p.1, w' ∈ p.2) ↔
        ∀ b ∈ branches, ∃ v ∈ H.toNFA.step w b.1, H.AcceptsRootedTreeAt b.2 v
      refine ⟨fun h b hb ↦ ?_, fun h p hp ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
        obtain ⟨w', hstep, hw'⟩ := h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
        rw [ih i] at hw'
        exact ⟨w', hstep, hw'⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        obtain ⟨w', hstep, hw'⟩ := h (branches.get i) (List.get_mem branches i)
        rw [ih i]
        exact ⟨w', hstep, hw'⟩
  · subst h
    induction T using RootedTree.ind with
    | node branches ih =>
      refine BottomUpTreeAutomaton.AcceptsAt.node branches
        (fun i ↦ H.rootImages (branches.get i).2) (H.rootImages (.node branches)) ?_
        (fun i ↦ ih (branches.get i) (List.get_mem branches i))
      ext w
      rw [mem_rootImages, acceptsRootedTreeAt_node]
      change (∀ b ∈ branches, ∃ v ∈ H.toNFA.step w b.1, H.AcceptsRootedTreeAt b.2 v) ↔
        ∀ p ∈ List.ofFn (fun i : Fin branches.length ↦
          ((branches.get i).1, H.rootImages (branches.get i).2)),
          ∃ w' ∈ H.toNFA.step w p.1, w' ∈ p.2
      refine ⟨fun h p hp ↦ ?_, fun h b hb ↦ ?_⟩
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
        exact h (branches.get i) (List.get_mem branches i)
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
        exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- `H.complementTreeAutomaton` recognizes the complement of $L^{\mathrm{tree}}(H)$. -/
@[simp] theorem language_complementTreeAutomaton (H : DecoratedGraph W C) :
    H.complementTreeAutomaton.language = (H.treeLanguage)ᶜ := by
  ext T
  simp [mem_treeLanguage_iff, Set.not_nonempty_iff_eq_empty, eq_comm]

/-- The homomorphism-minimal decorated graph $\mathcal{C}^{\mathrm{tree}}_{L(H)}$ recognizing
$L^{\mathrm{tree}}(H)$ (Corollary 26, line 729). -/
def treeHomMinimalGraph (H : DecoratedGraph W C) :
    DecoratedGraph H.complementTreeAutomaton.DualVertex C :=
  H.complementTreeAutomaton.dualGraph

/-- **Corollary 26 (`cor:tree-hom-minimal`, universal property)**: For any decorated graphs `G` and
`H`, $L^{\mathrm{tree}}(G) \subseteq L^{\mathrm{tree}}(H) \iff
\mathrm{Nonempty}(G \to \mathcal{C}^{\mathrm{tree}}_{L(H)})$. -/
theorem treeLanguage_subset_iff_nonempty_hom_treeHomMinimalGraph
    (H : DecoratedGraph W C) (G : DecoratedGraph V C) :
    G.treeLanguage ⊆ H.treeLanguage ↔ Nonempty (G →dg H.treeHomMinimalGraph) := by
  rw [← Set.disjoint_compl_left_iff_subset, ← H.language_complementTreeAutomaton]
  exact H.complementTreeAutomaton.disjoint_language_treeLanguage_iff_nonempty_hom_dualGraph G

/-- **Corollary 26 (`cor:tree-hom-minimal`, language equality)**: The homomorphism-minimal graph
`H.treeHomMinimalGraph` recognizes $L^{\mathrm{tree}}(H)$. -/
@[simp] theorem treeLanguage_treeHomMinimalGraph (H : DecoratedGraph W C) :
    H.treeHomMinimalGraph.treeLanguage = H.treeLanguage := by
  refine Set.Subset.antisymm ?_ ?_
  · exact (H.treeLanguage_subset_iff_nonempty_hom_treeHomMinimalGraph
      H.treeHomMinimalGraph).mpr ⟨Hom.id _⟩
  · obtain ⟨f⟩ := (H.treeLanguage_subset_iff_nonempty_hom_treeHomMinimalGraph H).mp Set.Subset.rfl
    exact f.treeLanguage_subset

end DecoratedGraph

/-- **Corollary 26 (`cor:tree-hom-minimal`, existential form)**: For every graph-based tree
language $L = L^{\mathrm{tree}}(H)$ of a finite decorated graph `H` over a finite color set `C`,
there exists a finite homomorphism-minimal decorated graph $\mathcal{C}^{\mathrm{tree}}_L$
recognizing $L$ that is universal for all decorated graphs `G`. -/
theorem exists_treeHomMinimalGraph_of_graphBasedTreeLanguage {W C : Type u} [Finite W] [Finite C]
    (H : DecoratedGraph W C) :
    ∃ (U : Type u) (_ : Finite U) (C_L : DecoratedGraph U C),
      C_L.treeLanguage = H.treeLanguage ∧
      ∀ {V : Type v} (G : DecoratedGraph V C),
        G.treeLanguage ⊆ H.treeLanguage ↔ Nonempty (G →dg C_L) :=
  ⟨H.complementTreeAutomaton.DualVertex, inferInstance, H.treeHomMinimalGraph,
    H.treeLanguage_treeHomMinimalGraph, H.treeLanguage_subset_iff_nonempty_hom_treeHomMinimalGraph⟩

/-! ### Proposition 28, Corollary 27, and Proposition 23: Carrez Universal Automaton & Path-to-Tree
Lifting -/

/-- A homomorphism of nondeterministic finite automata `M₁ → M₂` preserving initial states,
accepting states, and transitions (Proposition 28, line 744). -/
@[ext]
structure NFA.Hom {α Q₁ Q₂ : Type*} (M₁ : NFA α Q₁) (M₂ : NFA α Q₂) where
  /-- State map. -/
  toFun : Q₁ → Q₂
  /-- Preservation of initial states. -/
  map_start : ∀ q ∈ M₁.start, toFun q ∈ M₂.start
  /-- Preservation of accepting states. -/
  map_accept : ∀ q ∈ M₁.accept, toFun q ∈ M₂.accept
  /-- Preservation of transition steps. -/
  map_step : ∀ q a q', q' ∈ M₁.step q a → toFun q' ∈ M₂.step (toFun q) a

/-- An NFA `M` is *trim* if every state is accessible from some initial state and co-accessible to
some accepting state (Proposition 28, line 745). -/
def NFA.IsTrim {α Q : Type*} (M : NFA α Q) : Prop :=
  ∀ q : Q, (∃ q₀ ∈ M.start, ∃ w, q ∈ M.evalFrom {q₀} w) ∧
    (∃ w, ∃ q' ∈ M.accept, q' ∈ M.evalFrom {q} w)

theorem NFA.Hom.evalFrom_singleton {α Q₁ Q₂ : Type*} {M₁ : NFA α Q₁} {M₂ : NFA α Q₂}
    (f : NFA.Hom M₁ M₂) {q q' : Q₁} {w : List α} (h : q' ∈ M₁.evalFrom {q} w) :
    f.toFun q' ∈ M₂.evalFrom {f.toFun q} w := by
  induction w generalizing q with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h ⊢
    rw [h]
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at h ⊢
    obtain ⟨q₁, hstep, heval⟩ := h
    exact ⟨f.toFun q₁, f.map_step q a q₁ hstep, ih heval⟩

theorem NFA.Hom.accepts_le {α Q₁ Q₂ : Type*} {M₁ : NFA α Q₁} {M₂ : NFA α Q₂}
    (f : NFA.Hom M₁ M₂) : M₁.accepts ≤ M₂.accepts := by
  intro w (hw : w ∈ M₁.accepts)
  change w ∈ M₂.accepts
  rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton] at hw ⊢
  obtain ⟨q', hacc, _, ⟨q₀, rfl⟩, _, ⟨hq₀, rfl⟩, heval⟩ := hw
  exact ⟨f.toFun q', f.map_accept q' hacc,
    Set.mem_biUnion (f.map_start q₀ hq₀) (f.evalFrom_singleton heval)⟩

/-- The Carrez universal target NFA $\mathcal{C}_D$ associated with a DFA `D` (Proposition 28,
Carrez 1970, line 745). -/
def carrezDFA_NFA {α Q : Type*} (D : DFA α Q) : NFA α {S : Set Q // S.Nonempty} where
  step S a := {S' | ∀ q ∈ S.1, D.step q a ∈ S'.1}
  start := {S | D.start ∈ S.1}
  accept := {S | S.1 ⊆ D.accept}

private theorem carrezDFA_NFA_evalFrom_mem {α Q : Type*} (D : DFA α Q)
    {S S' : {S : Set Q // S.Nonempty}} {w : List α}
    (h : S' ∈ (carrezDFA_NFA D).evalFrom {S} w) :
    ∀ q ∈ S.1, D.evalFrom q w ∈ S'.1 := by
  induction w generalizing S with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h
    subst h; exact fun _ hq ↦ hq
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists] at h
    obtain ⟨S₁, hstep, heval⟩ := h
    exact fun q hq ↦ ih heval (D.step q a) (hstep q hq)

private theorem carrezDFA_NFA_singleton_mem_evalFrom {α Q : Type*} (D : DFA α Q)
    (q : Q) (w : List α) :
    (⟨{D.evalFrom q w}, Set.singleton_nonempty _⟩ : {S : Set Q // S.Nonempty}) ∈
      (carrezDFA_NFA D).evalFrom {⟨{q}, Set.singleton_nonempty _⟩} w := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    exact ⟨⟨{D.step q a}, Set.singleton_nonempty _⟩,
      fun _ hq ↦ by simp [Set.mem_singleton_iff.mp hq],
      ih (D.step q a)⟩

/-- The Carrez universal NFA `carrezDFA_NFA D` recognizes the exact language of `D`. -/
@[simp] theorem carrezDFA_NFA_accepts {α Q : Type*} (D : DFA α Q) :
    (carrezDFA_NFA D).accepts = D.accepts := by
  ext w
  rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton, DFA.mem_accepts]
  refine ⟨fun ⟨S', hacc, _, ⟨S₀, rfl⟩, _, ⟨hstart, rfl⟩, heval⟩ ↦
    hacc (carrezDFA_NFA_evalFrom_mem D heval D.start hstart), fun hw ↦ ?_⟩
  let S₀ : {S : Set Q // S.Nonempty} := ⟨{D.start}, Set.singleton_nonempty _⟩
  let S' : {S : Set Q // S.Nonempty} := ⟨{D.evalFrom D.start w}, Set.singleton_nonempty _⟩
  have hS'_acc : S' ∈ (carrezDFA_NFA D).accept := by
    intro q hq
    rw [Set.mem_singleton_iff.mp hq]
    exact hw
  have hS₀_start : S₀ ∈ (carrezDFA_NFA D).start := Set.mem_singleton D.start
  exact ⟨S', hS'_acc, Set.mem_biUnion hS₀_start
    (carrezDFA_NFA_singleton_mem_evalFrom D D.start w)⟩

/-- **Proposition 28 (`prop:NFA-hom-minimal`, Carrez 1970)**: For any trim NFA `M` and DFA `D`,
$L(M) \subseteq L(D)$ if and only if there exists an NFA homomorphism $M \to \mathcal{C}_D$. -/
theorem accepts_le_iff_nonempty_nfa_hom {α Q₁ Q : Type*} {M : NFA α Q₁}
    (hM : NFA.IsTrim M) (D : DFA α Q) :
    M.accepts ≤ D.accepts ↔ Nonempty (NFA.Hom M (carrezDFA_NFA D)) := by
  refine ⟨fun hle ↦ ?_, fun ⟨f⟩ ↦ carrezDFA_NFA_accepts D ▸ f.accepts_le⟩
  let S : Q₁ → Set Q := fun q₁ ↦
    {q : Q | ∃ q₀ ∈ M.start, ∃ w : List α, q₁ ∈ M.evalFrom {q₀} w ∧ D.evalFrom D.start w = q}
  have hne : ∀ q₁ : Q₁, (S q₁).Nonempty := fun q₁ ↦ by
    obtain ⟨q₀, hq₀, w, hw⟩ := (hM q₁).1
    exact ⟨D.evalFrom D.start w, q₀, hq₀, w, hw, rfl⟩
  refine ⟨{
    toFun := fun q₁ ↦ ⟨S q₁, hne q₁⟩
    map_start := fun q₁ hq₁ ↦ ⟨q₁, hq₁, [], by simp, rfl⟩
    map_accept := fun q₁ hq₁ q hq ↦ by
      obtain ⟨q₀, hq₀, w, hw, rfl⟩ := hq
      apply hle
      change w ∈ M.accepts
      rw [NFA.mem_accepts, NFA.evalFrom_eq_biUnion_singleton]
      exact ⟨q₁, hq₁, Set.mem_biUnion hq₀ hw⟩
    map_step := fun q₁ a q₂ hstep q hq ↦ by
      obtain ⟨q₀, hq₀, w, hw, rfl⟩ := hq
      refine ⟨q₀, hq₀, w ++ [a], ?_, by simp⟩
      rw [NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨q₁, hw, by simpa [NFA.evalFrom_singleton, NFA.stepSet_singleton] using hstep⟩ }⟩

/-- Vertex type of the Carrez homomorphism-minimal decorated graph associated with a DFA `D` over
`DirArrow C`: subsets $S \subseteq Q$ containing `D.start` and contained in `D.accept`
(line 741). -/
def CarrezVertex {C Q : Type*} (D : DFA (DirArrow C) Q) : Type _ :=
  {S : Set Q // D.start ∈ S ∧ S ⊆ D.accept}

instance instFiniteCarrezVertex {C Q : Type*} (D : DFA (DirArrow C) Q) [Finite Q] :
    Finite (CarrezVertex D) :=
  Subtype.finite

/-- The Carrez decorated graph $\mathcal{C}_D$ restricting the Carrez universal automaton to states
that are both initial and accepting and bidirectional transitions (lines 740–741). -/
def carrezGraph {C Q : Type*} (D : DFA (DirArrow C) Q) :
    DecoratedGraph (CarrezVertex D) C where
  adj S₁ S₂ c :=
    (∀ q ∈ S₁.1, D.step q (.fwd c) ∈ S₂.1) ∧
    (∀ q ∈ S₂.1, D.step q (.bwd c) ∈ S₁.1)

private theorem carrezGraph_evalFrom_mem {C Q : Type*} (D : DFA (DirArrow C) Q)
    {S₁ S₂ : CarrezVertex D} {w : List (DirArrow C)}
    (h : S₂ ∈ (carrezGraph D).toNFA.evalFrom {S₁} w) :
    ∀ q ∈ S₁.1, D.evalFrom q w ∈ S₂.1 := by
  induction w generalizing S₁ with
  | nil =>
    simp only [NFA.evalFrom_nil, Set.mem_singleton_iff] at h
    subst h; exact fun _ hq ↦ hq
  | cons a w ih =>
    obtain ⟨S', hstep, heval⟩ := ((carrezGraph D).mem_evalFrom_singleton_cons S₁ S₂ a w).mp h
    refine fun q hq ↦ ih heval (D.step q a) ?_
    cases a with
    | fwd c => exact hstep.1 q hq
    | bwd c => exact hstep.2 q hq

theorem carrezGraph_language_le {C Q : Type*} (D : DFA (DirArrow C) Q) :
    (carrezGraph D).language ≤ D.accepts := by
  intro w hw
  obtain ⟨S₁, S₂, h⟩ := (carrezGraph D).mem_language_iff.mp hw
  exact S₂.2.2 (carrezGraph_evalFrom_mem D h D.start S₁.2.1)

/-- For any decorated graph `G` and DFA `D` over `DirArrow C`, $L(G) \subseteq L(D)$ if and only if
there exists a decorated graph homomorphism $G \to \mathcal{C}_D$. -/
theorem language_le_accepts_iff_nonempty_hom_carrezGraph {V C Q : Type*}
    (G : DecoratedGraph V C) (D : DFA (DirArrow C) Q) :
    G.language ≤ D.accepts ↔ Nonempty (G →dg carrezGraph D) := by
  refine ⟨fun hle ↦ ?_, fun ⟨f⟩ ↦ f.language_subset.trans (carrezGraph_language_le D)⟩
  let S : V → Set Q := fun u ↦
    {q : Q | ∃ u₀ : V, ∃ w : List (DirArrow C),
      u ∈ G.toNFA.evalFrom {u₀} w ∧ D.evalFrom D.start w = q}
  have hstart : ∀ u : V, D.start ∈ S u := fun u ↦ ⟨u, [], by simp, rfl⟩
  have hacc : ∀ u : V, S u ⊆ D.accept := fun u q hq ↦ by
    obtain ⟨u₀, w, hw, rfl⟩ := hq
    exact hle (G.mem_language_iff.mpr ⟨u₀, u, hw⟩)
  have hadj : ∀ {u v : V} {c : C}, G.adj u v c →
      (carrezGraph D).adj ⟨S u, hstart u, hacc u⟩ ⟨S v, hstart v, hacc v⟩ c := by
    intro u v c huv
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨u₀, w, hw, rfl⟩ := hq
      refine ⟨u₀, w ++ [.fwd c], ?_, by simp⟩
      rw [G.mem_evalFrom_singleton_append]
      exact ⟨u, hw, by simpa [NFA.evalFrom_singleton, NFA.stepSet_singleton] using huv⟩
    · obtain ⟨u₀, w, hw, rfl⟩ := hq
      refine ⟨u₀, w ++ [.bwd c], ?_, by simp⟩
      rw [G.mem_evalFrom_singleton_append]
      exact ⟨v, hw, by simpa [NFA.evalFrom_singleton, NFA.stepSet_singleton] using huv⟩
  exact ⟨{ toFun := fun u ↦ ⟨S u, hstart u, hacc u⟩, map_adj' := hadj }⟩

namespace DecoratedGraph

variable {V W C : Type*}

/-- The canonical homomorphism-minimal decorated graph $\mathcal{C}_{L(H)}$ recognizing the path
language $L(H)$ of a decorated graph `H` (Corollary 27, line 736). -/
def pathHomMinimalGraph (H : DecoratedGraph W C) :
    DecoratedGraph (CarrezVertex H.toNFA.toDFA) C :=
  carrezGraph H.toNFA.toDFA

/-- **Corollary 27 (`cor:hom-minimal`, universal property)**: For any decorated graphs `G` and `H`,
$L(G) \subseteq L(H) \iff \mathrm{Nonempty}(G \to \mathcal{C}_{L(H)})$. -/
theorem language_le_iff_nonempty_hom_pathHomMinimalGraph
    (H : DecoratedGraph W C) (G : DecoratedGraph V C) :
    G.language ≤ H.language ↔ Nonempty (G →dg H.pathHomMinimalGraph) := by
  have hDFA : H.toNFA.toDFA.accepts = H.language := NFA.toDFA_correct
  rw [← hDFA]
  exact language_le_accepts_iff_nonempty_hom_carrezGraph G H.toNFA.toDFA

/-- **Corollary 27 (`cor:hom-minimal`, language equality)**: The homomorphism-minimal graph
`H.pathHomMinimalGraph` recognizes $L(H)$. -/
@[simp] theorem language_pathHomMinimalGraph (H : DecoratedGraph W C) :
    H.pathHomMinimalGraph.language = H.language := by
  refine le_antisymm ?_ ?_
  · exact (H.language_le_iff_nonempty_hom_pathHomMinimalGraph H.pathHomMinimalGraph).mpr
      ⟨Hom.id _⟩
  · obtain ⟨f⟩ := (H.language_le_iff_nonempty_hom_pathHomMinimalGraph H).mp le_rfl
    exact f.language_subset

end DecoratedGraph

/-- **Corollary 27 (`cor:hom-minimal`, existential form)**: For every graph-based path language
$L = L(H)$ of a finite decorated graph `H`, there exists a finite homomorphism-minimal decorated
graph $\mathcal{C}_L$ recognizing $L$ that is universal for all decorated graphs `G`. -/
theorem exists_homMinimalGraph_of_graphBasedLanguage {W : Type u} {C : Type*} [Finite W]
    (H : DecoratedGraph W C) :
    ∃ (U : Type u) (_ : Finite U) (C_L : DecoratedGraph U C),
      C_L.language = H.language ∧
      ∀ {V : Type v} (G : DecoratedGraph V C), G.language ≤ H.language ↔ Nonempty (G →dg C_L) :=
  ⟨CarrezVertex H.toNFA.toDFA, inferInstance, H.pathHomMinimalGraph,
    H.language_pathHomMinimalGraph, H.language_le_iff_nonempty_hom_pathHomMinimalGraph⟩

/-- Embed a path word `w : List (DirArrow C)` as a linear rooted tree `RootedTree.pathTree w`. -/
def RootedTree.pathTree {C : Type*} : List (DirArrow C) → RootedTree C
  | [] => .single C
  | a :: rest => .branchTree a (RootedTree.pathTree rest)

@[simp] theorem DecoratedGraph.acceptsRootedTreeAt_pathTree {V C : Type*}
    (G : DecoratedGraph V C) (w : List (DirArrow C)) (u : V) :
    G.AcceptsRootedTreeAt (RootedTree.pathTree w) u ↔
      ∃ v : V, v ∈ G.toNFA.evalFrom {u} w := by
  induction w generalizing u with
  | nil => simp [RootedTree.pathTree]
  | cons a rest ih =>
    simp only [RootedTree.pathTree, acceptsRootedTreeAt_branchTree, ih,
      G.mem_evalFrom_singleton_cons]
    exact ⟨fun ⟨x, hx, v, hv⟩ ↦ ⟨v, x, hx, hv⟩, fun ⟨v, x, hx, hv⟩ ↦ ⟨x, hx, v, hv⟩⟩

/-- Restricting `G.treeLanguage` to linear path trees `RootedTree.pathTree w` recovers `G.language`
exactly (Proposition 23, line 656). -/
@[simp] theorem DecoratedGraph.pathTree_mem_treeLanguage_iff {V C : Type*}
    (G : DecoratedGraph V C) (w : List (DirArrow C)) :
    RootedTree.pathTree w ∈ G.treeLanguage ↔ w ∈ G.language := by
  simp [DecoratedGraph.mem_treeLanguage_iff, Set.Nonempty, DecoratedGraph.mem_language_iff]

/-- If $L(G) \subseteq L(H)$, then $L^{\mathrm{tree}}(G) \subseteq
L^{\mathrm{tree}}(\mathcal{C}_{L(H)})$. -/
theorem treeLanguage_subset_pathHomMinimalGraph_of_language_le {V W C : Type*}
    {G : DecoratedGraph V C} {H : DecoratedGraph W C} (h : G.language ≤ H.language) :
    G.treeLanguage ⊆ H.pathHomMinimalGraph.treeLanguage := by
  obtain ⟨f⟩ := (H.language_le_iff_nonempty_hom_pathHomMinimalGraph G).mp h
  exact f.treeLanguage_subset

/-- **Proposition 23 (`prop:path-to-tree`, part 1a)**: For any finite decorated graph
`H : DecoratedGraph W C`, the union of $L^{\mathrm{tree}}(G)$ over all finite decorated graphs `G`
whose path language equals $L(H)$ is exactly $L^{\mathrm{tree}}(\mathcal{C}_{L(H)})$. -/
theorem pathToTree_lift_finite_eq_treeLanguage_pathHomMinimalGraph {W : Type u}
    {C : Type*} [Finite W] (H : DecoratedGraph W C) :
    (⋃ (V : Type u) (_ : Finite V) (G : DecoratedGraph V C) (_ : G.language = H.language),
      G.treeLanguage) = H.pathHomMinimalGraph.treeLanguage := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro T ⟨_, ⟨V, rfl⟩, _, ⟨_, rfl⟩, _, ⟨G, rfl⟩, _, ⟨hEq, rfl⟩, hT⟩
    exact treeLanguage_subset_pathHomMinimalGraph_of_language_le hEq.le hT
  · intro T hT
    exact Set.mem_iUnion.mpr ⟨CarrezVertex H.toNFA.toDFA,
      Set.mem_iUnion.mpr ⟨inferInstance,
        Set.mem_iUnion.mpr ⟨H.pathHomMinimalGraph,
          Set.mem_iUnion.mpr ⟨H.language_pathHomMinimalGraph, hT⟩⟩⟩⟩

/-- **Proposition 23 (`prop:path-to-tree`, part 1b)**: For any decorated graph
`H : DecoratedGraph W C`, the union of $L^{\mathrm{tree}}(G)$ over all decorated graphs `G` on any
vertex type in the same universe whose path language equals $L(H)$ is also
$L^{\mathrm{tree}}(\mathcal{C}_{L(H)})$. -/
theorem pathToTree_lift_eq_treeLanguage_pathHomMinimalGraph {W : Type u}
    {C : Type*} (H : DecoratedGraph W C) :
    (⋃ (V : Type u) (G : DecoratedGraph V C) (_ : G.language = H.language), G.treeLanguage) =
      H.pathHomMinimalGraph.treeLanguage := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro T ⟨_, ⟨V, rfl⟩, _, ⟨G, rfl⟩, _, ⟨hEq, rfl⟩, hT⟩
    exact treeLanguage_subset_pathHomMinimalGraph_of_language_le hEq.le hT
  · intro T hT
    exact Set.mem_iUnion.mpr ⟨CarrezVertex H.toNFA.toDFA,
      Set.mem_iUnion.mpr ⟨H.pathHomMinimalGraph,
        Set.mem_iUnion.mpr ⟨H.language_pathHomMinimalGraph, hT⟩⟩⟩

/-- **Proposition 23 (`prop:path-to-tree`, part 2)**: For any finite decorated graph `H`, the
lifted tree language $L^{\mathrm{tree}}(\mathcal{C}_{L(H)})$ (the union of all graph-based tree
languages whose restriction to paths is $L(H)$) is a regular graph-based tree language. -/
theorem pathToTree_lift_isRegularTreeLanguage {W C : Type*} [Finite W]
    (H : DecoratedGraph W C) :
    IsRegularTreeLanguage H.pathHomMinimalGraph.treeLanguage :=
  H.pathHomMinimalGraph.isRegularTreeLanguage_treeLanguage

end Papers.arxiv_2609_08843
