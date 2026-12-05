module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Eugenio Orlandelli, "Nested
   Sequents for Horn-Characterizable Quantified Modal Logics with Equality via Reachability
   Rules", arXiv:2604.18403 (v1), https://arxiv.org/abs/2604.18403v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18403.SequentSplit

/-!
# Child Lookup Invariants and Target-Node Merging (`mergeInto`)

Auxiliary tree-lookup invariants (`mem_edges_iff_findNode?`, `findNode?_child_of_mem_edges`,
`NodeEqv.findNode?`) and target-node merging (`mergeInto`) supporting `removeChild`, `shiftChild`
(`shift`), and `mergeChild` (`ec`) (`arXiv:2604.18403v1`, Section 4).

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.mem_edges_iff_findNode?`,
  `NestedSequent.findNode?_child_of_mem_edges`, `NodeEqv.findNode?`: edge and child lookup laws.
- `Papers.arxiv_2604_18403.NestedSequent.mergeInto`: merge signature, formulas, and children
  into node `v`, with invariants for names, well-namedness, edges, vertices, free variables,
  substitution, renaming, and `NodeEqv`.

## Source correspondence

- `body-proof-prop2.tex:58-137` (`fig:admiss-rules`): building blocks for `ec` and `shift`.

## Formalization Notes

None in tree lookup and merging helpers.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section FindAndNodupHelpers

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem findNode?_self [DecidableEq Name] (H : NestedSequent Name Var Con Rel) :
    H.findNode? H.name = some (H.sig, H.forms, H.children) := by
  cases H; simp

private theorem findNodeList?_eq_of_mem_nodup [DecidableEq Name] {z : Name} :
    ∀ {cs : List (NestedSequent Name Var Con Rel)},
      (cs.flatMap NestedSequent.names).Nodup →
      ∀ {K : NestedSequent Name Var Con Rel}, K ∈ cs → z ∈ K.names →
      NestedSequent.findNodeList? z cs = K.findNode? z
  | [], _, _, hK, _ => by simp at hK
  | A :: rest, hnd, K, hK, hzK => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [NestedSequent.findNodeList?_cons]
    rcases List.mem_cons.mp hK with rfl | hKr
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp
        ((K.findNode?_isSome_iff_mem_names z).mpr hzK)
      simp [hp]
    · have hzA : z ∉ A.names := fun hzA ↦
        hnd.2.2 z hzA z (List.mem_flatMap.mpr ⟨K, hKr, hzK⟩) rfl
      rw [(A.findNode?_eq_none_iff_notMem z).mpr hzA]
      exact findNodeList?_eq_of_mem_nodup hnd.2.1 hKr hzK

private theorem findNode?_eq_child_findNode? [DecidableEq Name] {u z : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {cs : List (NestedSequent Name Var Con Rel)}
    (hwn : (NestedSequent.node u sg fs cs).WellNamed)
    {K : NestedSequent Name Var Con Rel} (hK : K ∈ cs) (hz : z ∈ K.names) :
    (NestedSequent.node u sg fs cs).findNode? z = K.findNode? z := by
  rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn
  have huz : u ≠ z := fun heq ↦ hwn.1 (heq ▸ List.mem_flatMap.mpr ⟨K, hK, hz⟩)
  rw [NestedSequent.findNode?_node_ne huz]
  exact findNodeList?_eq_of_mem_nodup hwn.2 hK hz

public section

theorem NestedSequent.WellNamed.child_eq_of_mem_names
    {cs : List (NestedSequent Name Var Con Rel)}
    (hnd : (cs.flatMap NestedSequent.names).Nodup) {K₁ K₂ : NestedSequent Name Var Con Rel}
    (h₁ : K₁ ∈ cs) (h₂ : K₂ ∈ cs) {z : Name} (hz₁ : z ∈ K₁.names) (hz₂ : z ∈ K₂.names) :
    K₁ = K₂ := by
  induction cs with
  | nil => simp at h₁
  | cons A rest ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁r
    · rcases List.mem_cons.mp h₂ with rfl | h₂r
      · rfl
      · exact absurd rfl (hnd.2.2 z hz₁ z (List.mem_flatMap.mpr ⟨K₂, h₂r, hz₂⟩))
    · rcases List.mem_cons.mp h₂ with rfl | h₂r
      · exact absurd rfl (hnd.2.2 z hz₂ z (List.mem_flatMap.mpr ⟨K₁, h₁r, hz₁⟩))
      · exact ih hnd.2.1 h₁r h₂r

theorem NestedSequent.WellNamed.child_notMem_names_of_ne
    {cs : List (NestedSequent Name Var Con Rel)}
    (hnd : (cs.flatMap NestedSequent.names).Nodup) {K₁ K₂ : NestedSequent Name Var Con Rel}
    (h₁ : K₁ ∈ cs) (h₂ : K₂ ∈ cs) (hne : K₁ ≠ K₂) {z : Name} (hz₁ : z ∈ K₁.names) :
    z ∉ K₂.names :=
  fun hz₂ ↦ hne (child_eq_of_mem_names hnd h₁ h₂ hz₁ hz₂)

theorem NestedSequent.findNodeList?_eq_some_mem [DecidableEq Name] {w : Name}
    {p : List (Term Var Con) × List (Formula Var Con Rel 0) ×
      List (NestedSequent Name Var Con Rel)} :
    ∀ {cs : List (NestedSequent Name Var Con Rel)},
      NestedSequent.findNodeList? w cs = some p → ∃ K ∈ cs, K.findNode? w = some p
  | [], h => by simp at h
  | A :: rest, h => by
    rw [NestedSequent.findNodeList?_cons] at h
    cases hA : A.findNode? w with
    | some q =>
      rw [hA, Option.some.injEq] at h
      subst h
      exact ⟨A, List.mem_cons_self, hA⟩
    | none =>
      rw [hA] at h
      obtain ⟨K, hK, hKw⟩ := findNodeList?_eq_some_mem h
      exact ⟨K, List.mem_cons_of_mem A hK, hKw⟩

theorem NestedSequent.findNode?_mem_children_names_subset [DecidableEq Name] {w : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? w = some (sg, fs, cs) → ∀ H ∈ cs, ∀ z ∈ H.names, z ∈ G.names
  | .node u sg₀ fs₀ cs₀, sg, fs, cs, hfind, H, hH, z, hz => by
    by_cases huw : u = w
    · subst huw
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨H, hH, hz⟩)
    · rw [NestedSequent.findNode?_node_ne huw] at hfind
      obtain ⟨K, hK, hKw⟩ := findNodeList?_eq_some_mem hfind
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem u
        (List.mem_flatMap.mpr ⟨K, hK, findNode?_mem_children_names_subset hKw H hH z hz⟩)

private theorem findNode?_of_mem_findNode?_children [DecidableEq Name] {w : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs}, G.WellNamed →
      G.findNode? w = some (sg, fs, cs) →
      ∀ {H}, H ∈ cs → G.findNode? H.name = some (H.sig, H.forms, H.children)
  | .node u sg₀ fs₀ cs₀, sg, fs, cs, hwn, hfind, H, hH => by
    by_cases huw : u = w
    · subst huw
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      rw [findNode?_eq_child_findNode? hwn hH H.name_mem_names, findNode?_self]
    · rw [NestedSequent.findNode?_node_ne huw] at hfind
      obtain ⟨K, hK, hKw⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      have hH_in_K : H.name ∈ K.names :=
        NestedSequent.findNode?_mem_children_names_subset hKw H hH _ H.name_mem_names
      rw [findNode?_eq_child_findNode? hwn hK hH_in_K]
      exact findNode?_of_mem_findNode?_children (hwn.children K hK) hKw hH

/-- In a well-named sequent, `(w, u₁) ∈ G.edges` iff node `w` has a direct child named `u₁`. -/
theorem NestedSequent.mem_edges_iff_findNode? [DecidableEq Name] {w u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ((w, u₁) ∈ G.edges ↔
        ∃ sg fs cs H, G.findNode? w = some (sg, fs, cs) ∧ H ∈ cs ∧ H.name = u₁)
  | .node u sg₀ fs₀ cs₀, hwn => by
    have ih : ∀ K ∈ cs₀, K.WellNamed →
        ((w, u₁) ∈ K.edges ↔
          ∃ sg fs cs H, K.findNode? w = some (sg, fs, cs) ∧ H ∈ cs ∧ H.name = u₁) :=
      fun K _ ↦ mem_edges_iff_findNode?
    constructor
    · intro hmem
      rw [mem_edges_node] at hmem
      rcases hmem with ⟨rfl, H, hH, rfl⟩ | ⟨K, hK, hKw⟩
      · exact ⟨sg₀, fs₀, cs₀, H, by simp, hH, rfl⟩
      · obtain ⟨sg, fs, cs, H, hfindK, hH, rfl⟩ := (ih K hK (hwn.children K hK)).mp hKw
        have hwK : w ∈ K.names := fst_mem_names_of_mem_vertices (K.findNode?_mem_vertices hfindK)
        exact ⟨sg, fs, cs, H, by rwa [findNode?_eq_child_findNode? hwn hK hwK], hH, rfl⟩
    · rintro ⟨sg, fs, cs, H, hfind, hH, rfl⟩
      exact NestedSequent.findNode?_children_mem_edges hfind H hH

/-- In a well-named sequent, if `(w, u₁) ∈ G.edges`, then `G.findNode? u₁` finds that child. -/
theorem NestedSequent.findNode?_child_of_mem_edges [DecidableEq Name] {w u₁ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) (hedge : (w, u₁) ∈ G.edges) :
    ∃ sg fs cs H, G.findNode? w = some (sg, fs, cs) ∧ H ∈ cs ∧ H.name = u₁ ∧
      G.findNode? u₁ = some (H.sig, H.forms, H.children) := by
  obtain ⟨sg, fs, cs, H, hfind, hH, rfl⟩ := (mem_edges_iff_findNode? hwn).mp hedge
  exact ⟨sg, fs, cs, H, hfind, hH, rfl, findNode?_of_mem_findNode?_children hwn hfind hH⟩

/-- If `G₁.WellNamed` and `NodeEqv G₁ G₂`, then `G₁.findNode? u` and `G₂.findNode? u` agree up to
signature/formula permutation and child-list `Forall₂ NodeEqv` + `Perm`. -/
theorem NodeEqv.findNode? [DecidableEq Name] (u : Name) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel}, G₁.WellNamed → NodeEqv G₁ G₂ →
      (G₁.findNode? u = none ∧ G₂.findNode? u = none) ∨
      ∃ sg₁ fs₁ cs₁ sg₂ fs₂ cs₂ cs₁',
        G₁.findNode? u = some (sg₁, fs₁, cs₁) ∧ G₂.findNode? u = some (sg₂, fs₂, cs₂) ∧
        sg₁.Perm sg₂ ∧ fs₁.Perm fs₂ ∧ List.Forall₂ NodeEqv cs₁ cs₁' ∧ cs₁'.Perm cs₂
  | .node w sg₁ fs₁ cs₁, .node _ sg₂ fs₂ cs₂, hwn, .node _ hsg hfs hcs hperm => by
    have ih : ∀ K₁ ∈ cs₁, K₁.WellNamed → ∀ K₂, NodeEqv K₁ K₂ →
        (K₁.findNode? u = none ∧ K₂.findNode? u = none) ∨
        ∃ s₁ f₁ c₁ s₂ f₂ c₂ c₁',
          K₁.findNode? u = some (s₁, f₁, c₁) ∧ K₂.findNode? u = some (s₂, f₂, c₂) ∧
          s₁.Perm s₂ ∧ f₁.Perm f₂ ∧ List.Forall₂ NodeEqv c₁ c₁' ∧ c₁'.Perm c₂ :=
      fun K₁ _ hK _ ↦ NodeEqv.findNode? u hK
    by_cases hwu : w = u
    · subst hwu
      exact Or.inr ⟨sg₁, fs₁, cs₁, sg₂, fs₂, cs₂, _, by simp, by simp, hsg, hfs, hcs, hperm⟩
    · by_cases hu_mem : u ∈ (NestedSequent.node w sg₁ fs₁ cs₁).names
      · have hu_cs₁ : u ∈ cs₁.flatMap NestedSequent.names := by
          rw [NestedSequent.names_node, List.mem_cons] at hu_mem
          exact hu_mem.resolve_left (Ne.symm hwu)
        obtain ⟨K₁, hK₁, huK₁⟩ := List.mem_flatMap.mp hu_cs₁
        have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
            List.Forall₂ NodeEqv l₁ l₂ → K₁ ∈ l₁ → ∃ K₂ ∈ l₂, NodeEqv K₁ K₂ := by
          intro l₁ l₂ hf hmem
          induction hf with
          | nil => simp at hmem
          | @cons a b r₁ r₂ hab _ ih_f =>
            rcases List.mem_cons.mp hmem with rfl | hr
            · exact ⟨b, List.mem_cons_self, hab⟩
            · obtain ⟨K₂, hK₂, hEq⟩ := ih_f hr
              exact ⟨K₂, List.mem_cons_of_mem b hK₂, hEq⟩
        obtain ⟨K₂, hK₂', hK₁₂⟩ := aux hcs hK₁
        have hK₂ : K₂ ∈ cs₂ := hperm.mem_iff.mp hK₂'
        have huK₂ : u ∈ K₂.names := hK₁₂.names_perm.mem_iff.mp huK₁
        have hwn₂ : (NestedSequent.node w sg₂ fs₂ cs₂).WellNamed :=
          (NodeEqv.node w hsg hfs hcs hperm).wellNamed_iff.mp hwn
        rw [findNode?_eq_child_findNode? hwn hK₁ huK₁, findNode?_eq_child_findNode? hwn₂ hK₂ huK₂]
        rcases ih K₁ hK₁ (hwn.children K₁ hK₁) K₂ hK₁₂ with ⟨h1, _⟩ | hsome
        · exact absurd h1 ((K₁.findNode?_eq_none_iff_notMem u).not.mpr (by simp [huK₁]))
        · exact Or.inr hsome
      · have hu_mem₂ : u ∉ (NestedSequent.node w sg₂ fs₂ cs₂).names :=
          fun hm ↦ hu_mem ((NodeEqv.node w hsg hfs hcs hperm).names_perm.mem_iff.mpr hm)
        exact Or.inl ⟨(NestedSequent.findNode?_eq_none_iff_notMem u _).mpr hu_mem,
          (NestedSequent.findNode?_eq_none_iff_notMem u _).mpr hu_mem₂⟩

end

end FindAndNodupHelpers

section MergeIntoSection

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Merge local signature `sg'`, formulas `fs'`, and children `cs'` into node `v` of `G`. -/
def NestedSequent.mergeInto [DecidableEq Name] (v : Name) (sg' : List (Term Var Con))
    (fs' : List (Formula Var Con Rel 0)) (cs' : List (NestedSequent Name Var Con Rel))
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.mapNode v (fun sg fs cs ↦ (sg ++ sg', fs ++ fs', cs ++ cs'))

theorem NestedSequent.mergeInto_def [DecidableEq Name] (v : Name) (sg' : List (Term Var Con))
    (fs' : List (Formula Var Con Rel 0)) (cs' : List (NestedSequent Name Var Con Rel))
    (G : NestedSequent Name Var Con Rel) :
    G.mergeInto v sg' fs' cs' =
      G.mapNode v (fun sg fs cs ↦ (sg ++ sg', fs ++ fs', cs ++ cs')) := by
  conv_lhs => unfold NestedSequent.mergeInto

@[simp] theorem NestedSequent.name_mergeInto [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) (G : NestedSequent Name Var Con Rel) :
    (G.mergeInto v sg' fs' cs').name = G.name := by
  rw [mergeInto_def, name_mapNode]

theorem NestedSequent.mergeInto_eq_self_of_notMem [DecidableEq Name] {v : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel))
    {G : NestedSequent Name Var Con Rel} (hv : v ∉ G.names) :
    G.mergeInto v sg' fs' cs' = G := by
  rw [mergeInto_def]; exact mapNode_eq_self_of_notMem _ hv

theorem NestedSequent.mem_names_mergeInto [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ (G : NestedSequent Name Var Con Rel) {z : Name},
      z ∈ (G.mergeInto v sg' fs' cs').names ↔
        z ∈ G.names ∨ (v ∈ G.names ∧ ∃ H ∈ cs', z ∈ H.names)
  | .node u sg fs cs, z => by
    have ih : ∀ K ∈ cs, ∀ {y},
        y ∈ (K.mergeInto v sg' fs' cs').names ↔
          y ∈ K.names ∨ (v ∈ K.names ∧ ∃ H ∈ cs', y ∈ H.names) :=
      fun K _ ↦ mem_names_mergeInto v sg' fs' cs' K
    by_cases huv : u = v
    · subst huv
      rw [mergeInto_def, mapNode_node_self]
      simp only [names_node, List.flatMap_append, List.mem_cons, List.mem_append, List.mem_flatMap,
        true_or, true_and]
      exact or_assoc.symm
    · rw [mergeInto_def, mapNode_node_ne huv]
      simp only [names_node, List.mem_cons, List.mem_flatMap, List.mem_map]
      constructor
      · rintro (rfl | ⟨_, ⟨K, hK, rfl⟩, hz⟩)
        · exact Or.inl (Or.inl rfl)
        · rw [← mergeInto_def, ih K hK] at hz
          rcases hz with hzK | ⟨hvK, H, hH, hzH⟩
          · exact Or.inl (Or.inr ⟨K, hK, hzK⟩)
          · exact Or.inr ⟨Or.inr ⟨K, hK, hvK⟩, H, hH, hzH⟩
      · rintro ((rfl | ⟨K, hK, hzK⟩) | ⟨rfl | ⟨K, hK, hvK⟩, H, hH, hzH⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨K.mergeInto v sg' fs' cs', ⟨K, hK, rfl⟩,
            by rw [ih K hK]; exact Or.inl hzK⟩
        · exact absurd rfl huv
        · exact Or.inr ⟨K.mergeInto v sg' fs' cs', ⟨K, hK, rfl⟩,
            by rw [ih K hK]; exact Or.inr ⟨hvK, H, hH, hzH⟩⟩

theorem NestedSequent.WellNamed.mergeInto [DecidableEq Name] {v : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    {cs' : List (NestedSequent Name Var Con Rel)} :
    ∀ {G : NestedSequent Name Var Con Rel},
      G.WellNamed → (cs'.flatMap names).Nodup →
      (∀ z ∈ cs'.flatMap names, z ∉ G.names) →
      (G.mergeInto v sg' fs' cs').WellNamed
  | .node u sg fs cs, hG, hcs', hdisj => by
    have ih : ∀ K ∈ cs, K.WellNamed → (cs'.flatMap names).Nodup →
        (∀ z ∈ cs'.flatMap names, z ∉ K.names) →
        (K.mergeInto v sg' fs' cs').WellNamed :=
      fun K _ ↦ WellNamed.mergeInto sg' fs'
    by_cases huv : u = v
    · subst huv
      rw [mergeInto_def, mapNode_node_self, wellNamed_iff, names_node, List.nodup_cons,
        List.flatMap_append, List.nodup_append]
      rw [wellNamed_iff, names_node, List.nodup_cons] at hG
      refine ⟨?_, hG.2, hcs', ?_⟩
      · intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hG.1 hm1
        · exact hdisj u hm2 (by simp)
      · intro a ha b hb heq
        subst heq
        exact hdisj a hb (by rw [names_node]; exact List.mem_cons_of_mem u ha)
    · rw [mergeInto_def, mapNode_node_ne huv, wellNamed_iff, names_node, List.nodup_cons]
      have hG' := hG
      rw [wellNamed_iff, names_node, List.nodup_cons] at hG'
      refine ⟨?_, ?_⟩
      · intro hm
        rw [List.mem_flatMap] at hm
        obtain ⟨K', hK', huK'⟩ := hm
        rw [List.mem_map] at hK'
        obtain ⟨K, hK, rfl⟩ := hK'
        rw [← mergeInto_def, mem_names_mergeInto] at huK'
        rcases huK' with huK | ⟨_, H, hH, huH⟩
        · exact hG'.1 (List.mem_flatMap.mpr ⟨K, hK, huK⟩)
        · exact hdisj u (List.mem_flatMap.mpr ⟨H, hH, huH⟩) (by simp)
      · have hnd := hG'.2
        have hdisjK : ∀ K ∈ cs, ∀ z ∈ cs'.flatMap names, z ∉ K.names := fun K hK z hz hzK ↦
          hdisj z hz (by
            rw [names_node]
            exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hzK⟩))
        have ihK : ∀ K ∈ cs, (K.mergeInto v sg' fs' cs').names.Nodup := fun K hK ↦
          (wellNamed_iff _).mp (ih K hK (hG.children K hK) hcs' (hdisjK K hK))
        clear hG hG' ih hcs' hdisj
        induction cs with
        | nil => simp
        | cons A rest ih_cs =>
          rw [List.map_cons, List.flatMap_cons, List.nodup_append]
          rw [List.flatMap_cons, List.nodup_append] at hnd
          refine ⟨ihK A List.mem_cons_self, ih_cs hnd.2.1
            (fun K hK ↦ hdisjK K (List.mem_cons_of_mem A hK))
            (fun K hK ↦ ihK K (List.mem_cons_of_mem A hK)), ?_⟩
          intro a ha b hb heq
          subst heq
          rw [← mergeInto_def, mem_names_mergeInto] at ha
          rw [List.mem_flatMap] at hb
          obtain ⟨B', hB', haB'⟩ := hb
          rw [List.mem_map] at hB'
          obtain ⟨B, hB, rfl⟩ := hB'
          rw [← mergeInto_def, mem_names_mergeInto] at haB'
          rcases ha with haA | ⟨hvA, H, hH, haH⟩
          · rcases haB' with haB | ⟨_, H, hH, haH⟩
            · exact hnd.2.2 a haA a (List.mem_flatMap.mpr ⟨B, hB, haB⟩) rfl
            · exact hdisjK A List.mem_cons_self a (List.mem_flatMap.mpr ⟨H, hH, haH⟩) haA
          · rcases haB' with haB | ⟨hvB, _⟩
            · exact hdisjK B (List.mem_cons_of_mem A hB) a
                (List.mem_flatMap.mpr ⟨H, hH, haH⟩) haB
            · exact hnd.2.2 v hvA v (List.mem_flatMap.mpr ⟨B, hB, hvB⟩) rfl

theorem NestedSequent.edges_mergeInto [DecidableEq Name] {v : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ {G : NestedSequent Name Var Con Rel}, v ∈ G.names →
      ∀ p, p ∈ (G.mergeInto v sg' fs' cs').edges ↔
        p ∈ G.edges ∨ ∃ H ∈ cs', p = (v, H.name) ∨ p ∈ H.edges
  | .node u sg fs cs, hv, ⟨a, b⟩ => by
    have ih : ∀ K ∈ cs, v ∈ K.names →
        ∀ p, p ∈ (K.mergeInto v sg' fs' cs').edges ↔
          p ∈ K.edges ∨ ∃ H ∈ cs', p = (v, H.name) ∨ p ∈ H.edges :=
      fun K _ ↦ edges_mergeInto sg' fs' cs'
    by_cases huv : u = v
    · subst huv
      rw [mergeInto_def, mapNode_node_self]
      simp only [mem_edges_node, List.mem_append, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, K, hK | hK, rfl⟩ | ⟨K, hK | hK, hab⟩)
        · exact Or.inl (Or.inl ⟨rfl, K, hK, rfl⟩)
        · exact Or.inr ⟨K, hK, Or.inl ⟨rfl, rfl⟩⟩
        · exact Or.inl (Or.inr ⟨K, hK, hab⟩)
        · exact Or.inr ⟨K, hK, Or.inr hab⟩
      · rintro ((⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hab⟩) | ⟨H, hH, ⟨rfl, rfl⟩ | hab⟩)
        · exact Or.inl ⟨rfl, K, Or.inl hK, rfl⟩
        · exact Or.inr ⟨K, Or.inl hK, hab⟩
        · exact Or.inl ⟨rfl, H, Or.inr hH, rfl⟩
        · exact Or.inr ⟨H, Or.inr hH, hab⟩
    · rw [mergeInto_def, mapNode_node_ne huv]
      rw [names_node, List.mem_cons] at hv
      obtain ⟨K₀, hK₀, hvK₀⟩ := List.mem_flatMap.mp (hv.resolve_left (Ne.symm huv))
      simp only [mem_edges_node, List.mem_map]
      constructor
      · rintro (⟨rfl, _, ⟨K, hK, rfl⟩, rfl⟩ | ⟨_, ⟨K, hK, rfl⟩, hab⟩)
        · exact Or.inl (Or.inl ⟨rfl, K, hK, by simp⟩)
        · rw [← mergeInto_def] at hab
          by_cases hvK : v ∈ K.names
          · rw [ih K hK hvK] at hab
            rcases hab with hab | hcs'
            · exact Or.inl (Or.inr ⟨K, hK, hab⟩)
            · exact Or.inr hcs'
          · rw [mergeInto_eq_self_of_notMem _ _ _ hvK] at hab
            exact Or.inl (Or.inr ⟨K, hK, hab⟩)
      · rintro ((⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hab⟩) | hcs')
        · exact Or.inl ⟨rfl, K.mapNode v _, ⟨K, hK, rfl⟩, by simp⟩
        · refine Or.inr ⟨K.mapNode v _, ⟨K, hK, rfl⟩, ?_⟩
          rw [← mergeInto_def]
          by_cases hvK : v ∈ K.names
          · rw [ih K hK hvK]; exact Or.inl hab
          · rw [mergeInto_eq_self_of_notMem _ _ _ hvK]; exact hab
        · refine Or.inr ⟨K₀.mapNode v _, ⟨K₀, hK₀, rfl⟩, ?_⟩
          rw [← mergeInto_def, ih K₀ hK₀ hvK₀]
          exact Or.inr hcs'

theorem NestedSequent.mem_vertices_mergeInto [DecidableEq Name] {v : Name}
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ {G : NestedSequent Name Var Con Rel}, G.WellNamed →
      ∀ {u sg fs},
        (u, sg, fs) ∈ (G.mergeInto v sg' fs' cs').vertices ↔
          (u ≠ v ∧ (u, sg, fs) ∈ G.vertices) ∨
          (u = v ∧ ∃ sg₀ fs₀, (v, sg₀, fs₀) ∈ G.vertices ∧ sg = sg₀ ++ sg' ∧ fs = fs₀ ++ fs') ∨
          (v ∈ G.names ∧ ∃ H ∈ cs', (u, sg, fs) ∈ H.vertices)
  | .node a sg₀ fs₀ cs, hwn, u, sg, fs => by
    have ih : ∀ K ∈ cs, K.WellNamed → ∀ {u sg fs},
        (u, sg, fs) ∈ (K.mergeInto v sg' fs' cs').vertices ↔
          (u ≠ v ∧ (u, sg, fs) ∈ K.vertices) ∨
          (u = v ∧ ∃ sg₁ fs₁, (v, sg₁, fs₁) ∈ K.vertices ∧ sg = sg₁ ++ sg' ∧ fs = fs₁ ++ fs') ∨
          (v ∈ K.names ∧ ∃ H ∈ cs', (u, sg, fs) ∈ H.vertices) :=
      fun K _ ↦ mem_vertices_mergeInto sg' fs' cs'
    by_cases hav : a = v
    · subst hav
      rw [mergeInto_def, mapNode_node_self]
      have hnd := hwn
      rw [wellNamed_iff, names_node, List.nodup_cons] at hnd
      have hnot : ∀ K ∈ cs, ∀ {sg₁ fs₁}, (a, sg₁, fs₁) ∉ K.vertices :=
        fun K hK _ _ hv ↦ hnd.1 (List.mem_flatMap.mpr ⟨K, hK, fst_mem_names_of_mem_vertices hv⟩)
      simp only [mem_vertices_node, List.mem_append, Prod.mk.injEq, names_node, List.mem_cons,
        true_or, true_and]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨K, hK | hK, hvK⟩)
        · exact Or.inr (Or.inl ⟨rfl, sg₀, fs₀, Or.inl ⟨rfl, rfl⟩, rfl, rfl⟩)
        · by_cases hua : u = a
          · subst hua; exact absurd hvK (hnot K hK)
          · exact Or.inl ⟨hua, Or.inr ⟨K, hK, hvK⟩⟩
        · exact Or.inr (Or.inr ⟨K, hK, hvK⟩)
      · rintro (⟨hne, ⟨rfl, _⟩ | ⟨K, hK, hvK⟩⟩ |
          ⟨rfl, sg₁, fs₁, ⟨rfl, rfl⟩ | ⟨K, hK, hvK⟩, rfl, rfl⟩ | ⟨H, hH, hvH⟩)
        · exact absurd rfl hne
        · exact Or.inr ⟨K, Or.inl hK, hvK⟩
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · exact absurd hvK (hnot K hK)
        · exact Or.inr ⟨H, Or.inr hH, hvH⟩
    · rw [mergeInto_def, mapNode_node_ne hav]
      simp only [mem_vertices_node, List.mem_map, Prod.mk.injEq, names_node, List.mem_cons,
        List.mem_flatMap]
      constructor
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, ⟨K, hK, rfl⟩, hv⟩)
        · exact Or.inl ⟨hav, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · rw [← mergeInto_def, ih K hK (hwn.children K hK)] at hv
          rcases hv with ⟨hne, hvK⟩ | ⟨rfl, sg₁, fs₁, hvK, rfl, rfl⟩ | ⟨hvK, H, hH, hvH⟩
          · exact Or.inl ⟨hne, Or.inr ⟨K, hK, hvK⟩⟩
          · exact Or.inr (Or.inl ⟨rfl, sg₁, fs₁, Or.inr ⟨K, hK, hvK⟩, rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨Or.inr ⟨K, hK, hvK⟩, H, hH, hvH⟩)
      · rintro (⟨hne, ⟨rfl, rfl, rfl⟩ | ⟨K, hK, hvK⟩⟩ |
          ⟨rfl, sg₁, fs₁, ⟨rfl, _⟩ | ⟨K, hK, hvK⟩, rfl, rfl⟩ |
          ⟨rfl | ⟨K, hK, hvK⟩, H, hH, hvH⟩)
        · exact Or.inl ⟨rfl, rfl, rfl⟩
        · refine Or.inr ⟨K.mapNode v _, ⟨K, hK, rfl⟩, ?_⟩
          rw [← mergeInto_def, ih K hK (hwn.children K hK)]
          exact Or.inl ⟨hne, hvK⟩
        · exact absurd rfl hav
        · refine Or.inr ⟨K.mapNode u _, ⟨K, hK, rfl⟩, ?_⟩
          rw [← mergeInto_def, ih K hK (hwn.children K hK)]
          exact Or.inr (Or.inl ⟨rfl, sg₁, fs₁, hvK, rfl, rfl⟩)
        · exact absurd rfl hav
        · refine Or.inr ⟨K.mapNode v _, ⟨K, hK, rfl⟩, ?_⟩
          rw [← mergeInto_def, ih K hK (hwn.children K hK)]
          exact Or.inr (Or.inr ⟨hvK, H, hH, hvH⟩)

theorem NestedSequent.freeVars_mergeInto_subset [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mergeInto v sg' fs' cs').freeVars ⊆
        G.freeVars ∪ (⋃ t ∈ sg', t.freeVars) ∪
          (⋃ φ ∈ fs', φ.freeVars) ∪ (⋃ H ∈ cs', H.freeVars)
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.mergeInto v sg' fs' cs').freeVars ⊆
        K.freeVars ∪ (⋃ t ∈ sg', t.freeVars) ∪
          (⋃ φ ∈ fs', φ.freeVars) ∪ (⋃ H ∈ cs', H.freeVars) :=
      fun K _ ↦ freeVars_mergeInto_subset v sg' fs' cs' K
    by_cases huv : u = v
    · subst huv
      rw [mergeInto_def, mapNode_node_self, freeVars_node, freeVars_node]
      intro x hx
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_append] at hx ⊢
      rcases hx with (⟨t, ht | ht, hxt⟩ | ⟨φ, hφ | hφ, hxφ⟩) | ⟨H, hH | hH, hxH⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ht, hxt⟩))))
      · exact Or.inl (Or.inl (Or.inr ⟨t, ht, hxt⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨φ, hφ, hxφ⟩))))
      · exact Or.inl (Or.inr ⟨φ, hφ, hxφ⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨H, hH, hxH⟩)))
      · exact Or.inr ⟨H, hH, hxH⟩
    · rw [mergeInto_def, mapNode_node_ne huv, freeVars_node, freeVars_node]
      intro x hx
      simp only [Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_map] at hx ⊢
      rcases hx with (⟨t, ht, hxt⟩ | ⟨φ, hφ, hxφ⟩) | ⟨_, ⟨K, hK, rfl⟩, hxK⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ht, hxt⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨φ, hφ, hxφ⟩))))
      · rw [← mergeInto_def] at hxK
        have hK' := ih K hK hxK
        simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hK'
        rcases hK' with ((hx1 | hx2) | hx3) | hx4
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨K, hK, hx1⟩)))
        · exact Or.inl (Or.inl (Or.inr hx2))
        · exact Or.inl (Or.inr hx3)
        · exact Or.inr hx4

theorem NestedSequent.subst_mergeInto [DecidableEq Name] (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) (x : Var) (t : Term Var Con) :
    ∀ G : NestedSequent Name Var Con Rel,
      (G.mergeInto v sg' fs' cs').subst x t =
        (G.subst x t).mergeInto v (sg'.map (fun r ↦ r.subst x t)) (fs'.map (Formula.subst x t))
          (cs'.map (NestedSequent.subst x t))
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, (K.mergeInto v sg' fs' cs').subst x t =
        (K.subst x t).mergeInto v (sg'.map (fun r ↦ r.subst x t)) (fs'.map (Formula.subst x t))
          (cs'.map (NestedSequent.subst x t)) :=
      fun K _ ↦ subst_mergeInto v sg' fs' cs' x t K
    by_cases huv : u = v
    · subst huv
      simp [mergeInto_def, mapNode_node_self, List.map_append]
    · rw [mergeInto_def, mapNode_node_ne huv, subst_node, subst_node, mergeInto_def,
        mapNode_node_ne huv, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun K hK ↦ ih K hK

theorem NestedSequent.renameName_mergeInto [DecidableEq Name] (g : Name → Name) (v : Name)
    (sg' : List (Term Var Con)) (fs' : List (Formula Var Con Rel 0))
    (cs' : List (NestedSequent Name Var Con Rel)) :
    ∀ {G : NestedSequent Name Var Con Rel},
      Set.InjOn g {z | z ∈ G.names} → v ∈ G.names →
      (G.mergeInto v sg' fs' cs').renameName g =
        (G.renameName g).mergeInto (g v) sg' fs' (cs'.map (NestedSequent.renameName g))
  | .node u sg fs cs, hinj, hv => by
    have ih : ∀ K ∈ cs, Set.InjOn g {z | z ∈ K.names} → v ∈ K.names →
        (K.mergeInto v sg' fs' cs').renameName g =
          (K.renameName g).mergeInto (g v) sg' fs' (cs'.map (NestedSequent.renameName g)) :=
      fun K _ ↦ renameName_mergeInto g v sg' fs' cs'
    by_cases huv : u = v
    · subst huv
      simp [mergeInto_def, mapNode_node_self, List.map_append]
    · have hguv : g u ≠ g v := fun heq ↦ huv (hinj (by simp) hv heq)
      rw [mergeInto_def, mapNode_node_ne huv, renameName_node, renameName_node, mergeInto_def,
        mapNode_node_ne hguv, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      by_cases hvK : v ∈ K.names
      · have hinjK : Set.InjOn g {z | z ∈ K.names} := hinj.mono fun z hz ↦ by
          simp only [Set.mem_ofPred_eq] at hz ⊢
          rw [names_node]
          exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
        exact ih K hK hinjK hvK
      · have hnot : g v ∉ (K.renameName g).names := by
          rw [names_renameName, List.mem_map]
          rintro ⟨z, hz, hgz⟩
          have hzG : z ∈ (NestedSequent.node u sg fs cs).names := by
            rw [names_node]
            exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨K, hK, hz⟩)
          exact hvK (hinj hzG hv hgz ▸ hz)
        rw [mapNode_eq_self_of_notMem _ hvK, mapNode_eq_self_of_notMem _ hnot]

private theorem forall₂_append_ops {α : Type*} {R : α → α → Prop} :
    ∀ {l₁ l₂ m₁ m₂ : List α},
      List.Forall₂ R l₁ l₂ → List.Forall₂ R m₁ m₂ → List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂)
  | [], [], _, _, .nil, hm => hm
  | _ :: _, _ :: _, _, _, .cons ha hr, hm => .cons ha (forall₂_append_ops hr hm)

theorem NodeEqv.mergeInto [DecidableEq Name] (v : Name) :
    ∀ {G₁ G₂ : NestedSequent Name Var Con Rel} {sg₁ sg₂ fs₁ fs₂ cs₁ cs₁' cs₂},
      NodeEqv G₁ G₂ → sg₁.Perm sg₂ → fs₁.Perm fs₂ →
      List.Forall₂ NodeEqv cs₁ cs₁' → cs₁'.Perm cs₂ →
      NodeEqv (G₁.mergeInto v sg₁ fs₁ cs₁) (G₂.mergeInto v sg₂ fs₂ cs₂)
  | .node u sa fa ca, .node _ sb fb cb, sg₁, sg₂, fs₁, fs₂, cs₁, cs₁', cs₂,
      .node _ hsg hfs hca hperm, hsg', hfs', hcs₁', hcs₂ => by
    have ih : ∀ K₁ ∈ ca, ∀ K₂, NodeEqv K₁ K₂ →
        NodeEqv (K₁.mergeInto v sg₁ fs₁ cs₁) (K₂.mergeInto v sg₂ fs₂ cs₂) :=
      fun K₁ _ _ h ↦ NodeEqv.mergeInto v h hsg' hfs' hcs₁' hcs₂
    by_cases huv : u = v
    · subst huv
      simp only [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self]
      exact NodeEqv.node u (hsg.append hsg') (hfs.append hfs')
        (forall₂_append_ops hca hcs₁') (hperm.append hcs₂)
    · simp only [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne huv]
      have aux : ∀ {l₁ l₂ : List (NestedSequent Name Var Con Rel)},
          (∀ K₁ ∈ l₁, ∀ K₂, NodeEqv K₁ K₂ →
            NodeEqv (K₁.mergeInto v sg₁ fs₁ cs₁) (K₂.mergeInto v sg₂ fs₂ cs₂)) →
          List.Forall₂ NodeEqv l₁ l₂ →
          List.Forall₂ NodeEqv (l₁.map fun K ↦ K.mergeInto v sg₁ fs₁ cs₁)
            (l₂.map fun K ↦ K.mergeInto v sg₂ fs₂ cs₂) := by
        intro l₁ l₂ ih' hf
        induction hf with
        | nil => exact .nil
        | @cons a b r₁ r₂ hab _ ih_f =>
          exact .cons (ih' a List.mem_cons_self b hab)
            (ih_f fun K hK ↦ ih' K (List.mem_cons_of_mem a hK))
      have aux' := aux ih hca
      simp only [NestedSequent.mergeInto_def] at aux'
      exact NodeEqv.node u hsg hfs aux' (hperm.map _)

end

end MergeIntoSection

end Papers.arxiv_2604_18403
