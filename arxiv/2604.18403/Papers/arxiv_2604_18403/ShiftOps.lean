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

public import Papers.arxiv_2604_18403.DetachOps

/-!
# Necessitation, Child Shifting (`shift`), and Sibling Merging (`ec`)

Tree-level structural operations `nec` (root wrapping), `shiftChild` (`shift`), and `mergeChild`
(`ec`) on `NestedSequent` trees, with preservation of names, well-namedness, free variables,
substitution, name renaming, `NodeEqv` congruences, vertex/edge mapping, box-child reduction, and
`mergeChild` path lifting (`arXiv:2604.18403v1`, Section 4).

## Main declarations

- `Papers.arxiv_2604_18403.NestedSequent.nec`: root wrapping `[G]_u` for `nec`.
- `Papers.arxiv_2604_18403.NestedSequent.shiftChild`, `NestedSequent.mergeChild`: subtree shift
  (`shift`) and sibling external contraction (`ec`).
- `Papers.arxiv_2604_18403.NestedSequent.mem_vertices_shiftChild_map`,
  `NestedSequent.nodeEqv_shiftChild_addChild_node`: vertex preservation and box-child shifting.
- `Papers.arxiv_2604_18403.NestedSequent.mem_edges_shiftChild_of_ne`,
  `NestedSequent.propPath_mergeChild`, `dpSideCond_mergeChild`: edge preservation and `ec` path
  lifting.

## Source correspondence

- `body-proof-prop2.tex:58-137` (`fig:admiss-rules`): `nec`, `mergeChild` (`ec`), `shiftChild`
  (`shift`).

## Formalization Notes

None in tree structural operations; edge preservation here supports the Erratum 3a repair in
`ShiftPaths.lean` and `ShiftAndEBR.lean`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section NecOp

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Root wrapping `[G]_u` for the necessitation rule `nec` (`fig:admiss-rules`). -/
def NestedSequent.nec (u : Name) (G : NestedSequent Name Var Con Rel) :
    NestedSequent Name Var Con Rel :=
  .node u [] [] [G]

theorem NestedSequent.nec_def (u : Name) (G : NestedSequent Name Var Con Rel) :
    G.nec u = .node u [] [] [G] := by
  conv_lhs => unfold NestedSequent.nec

@[simp] theorem NestedSequent.name_nec (u : Name) (G : NestedSequent Name Var Con Rel) :
    (G.nec u).name = u := by
  rw [nec_def, name_node]

@[simp] theorem NestedSequent.names_nec (u : Name) (G : NestedSequent Name Var Con Rel) :
    (G.nec u).names = u :: G.names := by
  rw [nec_def, names_node]; simp

theorem NestedSequent.WellNamed.nec {u : Name} {G : NestedSequent Name Var Con Rel}
    (hu : u ∉ G.names) (hG : G.WellNamed) : (G.nec u).WellNamed := by
  rw [wellNamed_iff, names_nec, List.nodup_cons]
  exact ⟨hu, (wellNamed_iff G).mp hG⟩

@[simp] theorem NestedSequent.freeVars_nec (u : Name) (G : NestedSequent Name Var Con Rel) :
    (G.nec u).freeVars = G.freeVars := by
  rw [nec_def, freeVars_node]; simp

theorem NestedSequent.edges_nec (u : Name) (G : NestedSequent Name Var Con Rel) :
    (G.nec u).edges = insert (u, G.name) G.edges := by
  rw [nec_def]; ext ⟨a, b⟩; simp [mem_edges_node, eq_comm]

theorem NestedSequent.mem_vertices_nec (u : Name) (G : NestedSequent Name Var Con Rel)
    {v : Name × List (Term Var Con) × List (Formula Var Con Rel 0)} :
    v ∈ (G.nec u).vertices ↔ v = (u, [], []) ∨ v ∈ G.vertices := by
  rw [nec_def, mem_vertices_node]; simp

@[simp] theorem NestedSequent.subst_nec (u : Name) (x : Var) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    (G.nec u).subst x t = (G.subst x t).nec u := by
  simp [nec_def]

@[simp] theorem NestedSequent.renameName_nec (g : Name → Name) (u : Name)
    (G : NestedSequent Name Var Con Rel) :
    (G.nec u).renameName g = (G.renameName g).nec (g u) := by
  simp [nec_def]

theorem NodeEqv.nec (u : Name) {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) :
    NodeEqv (G₁.nec u) (G₂.nec u) := by
  rw [NestedSequent.nec_def, NestedSequent.nec_def]
  exact NodeEqv.node u List.Perm.rfl List.Perm.rfl (List.Forall₂.cons h .nil) List.Perm.rfl

theorem NestedSequent.propPath_nec (u : Name) {G : NestedSequent Name Var Con Rel}
    {a b : Name} {s : SetRel.PathWord} (hp : G.PropPath a s b) :
    (G.nec u).PropPath a s b := by
  refine propPath_mono (fun z hz ↦ by simp [hz]) ?_ hp
  rw [edges_nec]; exact Set.subset_insert _ _

theorem NestedSequent.propPathLang_nec (u : Name) {G : NestedSequent Name Var Con Rel}
    {a b : Name} {L : Set SetRel.PathWord} (hp : G.PropPathLang a L b) :
    (G.nec u).PropPathLang a L b := by
  rw [propPathLang_def] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  exact ⟨s, hs, propPath_nec u hps⟩

theorem dpSideCond_nec {C : Set FrameCond} {mode : DpMode} (u : Name)
    {G : NestedSequent Name Var Con Rel} {a b : Name} (h : dpSideCond C mode G a b) :
    dpSideCond C mode (G.nec u) a b :=
  dpSideCond_mono_env (fun z hz ↦ by simp [hz])
    (by rw [NestedSequent.edges_nec]; exact Set.subset_insert _ _) h

theorem NestedSequent.addForm_nec [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.nec u).addForm w φ = (G.addForm w φ).nec u := by
  rw [nec_def, nec_def, addForm_def, addForm_def, mapLocal_node_ne hne]; simp

theorem NestedSequent.addTerm_nec [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.nec u).addTerm w t = (G.addTerm w t).nec u := by
  rw [nec_def, nec_def, addTerm_def, addTerm_def, mapLocal_node_ne hne]; simp

theorem NestedSequent.addChild_nec [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (H G : NestedSequent Name Var Con Rel) :
    (G.nec u).addChild w H = (G.addChild w H).nec u := by
  rw [nec_def, nec_def, addChild_node_ne hne]; simp

end

end NecOp

section ShiftChildSection

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem eq_node_self (H : NestedSequent Name Var Con Rel) :
    H = .node H.name H.sig H.forms H.children := by
  cases H; simp

private theorem findNode?_children_freeVars_subset [DecidableEq Name] {u : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? u = some (sg, fs, cs) → ∀ K ∈ cs, K.freeVars ⊆ G.freeVars
  | .node a sg₀ fs₀ cs₀, sg, fs, cs, hfind, K, hK => by
    by_cases hau : a = u
    · subst hau
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      exact fun x hx ↦ by
        rw [NestedSequent.freeVars_node]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨K, hK, hx⟩)
    · rw [NestedSequent.findNode?_node_ne hau] at hfind
      obtain ⟨M, hM, hMu⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      exact (findNode?_children_freeVars_subset hMu K hK).trans fun x hx ↦ by
        rw [NestedSequent.freeVars_node]; exact Or.inr (Set.mem_iUnion₂.mpr ⟨M, hM, hx⟩)

private theorem names_removeChild_subset [DecidableEq Name] (w u₁ : Name) :
    ∀ {G : NestedSequent Name Var Con Rel} {z : Name},
      z ∈ (G.removeChild w u₁).names → z ∈ G.names
  | .node u sg fs cs, z, hz => by
    by_cases huw : u = w
    · subst huw
      rw [NestedSequent.removeChild_def, NestedSequent.mapNode_node_self,
        NestedSequent.names_node, List.mem_cons, List.mem_flatMap] at hz
      rw [NestedSequent.names_node, List.mem_cons, List.mem_flatMap]
      rcases hz with rfl | ⟨K, hK, hzK⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨K, List.mem_of_mem_filter hK, hzK⟩
    · rw [NestedSequent.removeChild_def, NestedSequent.mapNode_node_ne huw,
        NestedSequent.names_node, List.mem_cons, List.mem_flatMap] at hz
      rw [NestedSequent.names_node, List.mem_cons, List.mem_flatMap]
      rcases hz with rfl | ⟨K', hK', hzK⟩
      · exact Or.inl rfl
      · rw [List.mem_map] at hK'
        obtain ⟨K₀, hK₀, rfl⟩ := hK'
        rw [← NestedSequent.removeChild_def] at hzK
        exact Or.inr ⟨K₀, hK₀, names_removeChild_subset w u₁ hzK⟩

private theorem mem_vertices_of_findNode?_child [DecidableEq Name] {u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.findNode? u₁ = some (sg, fs, cs) →
      ∀ {k sgk fsk}, (k, sgk, fsk) ∈ (NestedSequent.node u₁ sg fs cs).vertices →
      (k, sgk, fsk) ∈ G.vertices
  | .node a sg₀ fs₀ cs₀, sg, fs, cs, hfind, k, sgk, fsk, hv => by
    by_cases hau : a = u₁
    · subst hau
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      exact hv
    · rw [NestedSequent.findNode?_node_ne hau] at hfind
      obtain ⟨K, hK, hKu⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      rw [NestedSequent.mem_vertices_node]
      exact Or.inr ⟨K, hK, mem_vertices_of_findNode?_child hKu hv⟩

public section

/-- Well-namedness of a subtree returned by `findNode?`. -/
theorem NestedSequent.wellNamed_of_findNode? [DecidableEq Name] {u : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg fs cs},
      G.WellNamed → G.findNode? u = some (sg, fs, cs) →
      (NestedSequent.node u sg fs cs).WellNamed
  | .node a sg₀ fs₀ cs₀, sg, fs, cs, hwn, hfind => by
    by_cases hau : a = u
    · subst hau
      simp only [findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      exact hwn
    · rw [findNode?_node_ne hau] at hfind
      obtain ⟨K, hK, hKu⟩ := findNodeList?_eq_some_mem hfind
      exact wellNamed_of_findNode? (hwn.children K hK) hKu

/-- In a well-named sequent, `findNode? u₁` locates the direct child `H` of `w` named `u₁`. -/
theorem NestedSequent.findNode?_child_unique [DecidableEq Name] {w u₁ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg fs cs H} (hfind : G.findNode? w = some (sg, fs, cs)) (hH : H ∈ cs) (hHu : H.name = u₁) :
    G.findNode? u₁ = some (H.sig, H.forms, H.children) := by
  have hedge : (w, u₁) ∈ G.edges :=
    (G.mem_edges_iff_findNode? hwn).mpr ⟨sg, fs, cs, H, hfind, hH, hHu⟩
  obtain ⟨sg', fs', cs', H', hfind', hH', hHu', hu₁⟩ := G.findNode?_child_of_mem_edges hwn hedge
  rw [hfind, Option.some.injEq, Prod.mk.injEq] at hfind'
  rcases hfind' with ⟨_, _, rfl⟩
  have hwn_w := wellNamed_of_findNode? hwn hfind
  rw [wellNamed_iff, names_node, List.nodup_cons] at hwn_w
  have heq : H' = H := WellNamed.child_eq_of_mem_names hwn_w.2 hH' hH
    (hHu'.symm ▸ H'.name_mem_names) (hHu.symm ▸ H.name_mem_names)
  subst heq
  exact hu₁

/-- Detach direct child `u₁` from `w` in `G` and merge its signature, formulas, and children into
node `v` (`shift` in `fig:admiss-rules`). -/
def NestedSequent.shiftChild [DecidableEq Name] (w u₁ v : Name)
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  match G.findNode? u₁ with
  | none => G
  | some (sg₁, fs₁, cs₁) => (G.removeChild w u₁).mergeInto v sg₁ fs₁ cs₁

/-- Sibling external contraction `ec` (`fig:admiss-rules`): detach `u₂` from `w` and merge into
sibling `u₁`. -/
def NestedSequent.mergeChild [DecidableEq Name] (w u₁ u₂ : Name)
    (G : NestedSequent Name Var Con Rel) : NestedSequent Name Var Con Rel :=
  G.shiftChild w u₂ u₁

theorem NestedSequent.mergeChild_def [DecidableEq Name] (w u₁ u₂ : Name)
    (G : NestedSequent Name Var Con Rel) : G.mergeChild w u₁ u₂ = G.shiftChild w u₂ u₁ := by
  conv_lhs => unfold NestedSequent.mergeChild

theorem NestedSequent.shiftChild_eq_of_findNode? [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} {sg₁ fs₁ cs₁}
    (hfind : G.findNode? u₁ = some (sg₁, fs₁, cs₁)) :
    G.shiftChild w u₁ v = (G.removeChild w u₁).mergeInto v sg₁ fs₁ cs₁ := by
  unfold shiftChild; rw [hfind]

theorem NestedSequent.shiftChild_eq_of_child [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) :
    G.shiftChild w u₁ v = (G.removeChild w u₁).mergeInto v H.sig H.forms H.children :=
  shiftChild_eq_of_findNode? (findNode?_child_unique hwn hfind hH hHu)

@[simp] theorem NestedSequent.name_shiftChild [DecidableEq Name] (w u₁ v : Name)
    (G : NestedSequent Name Var Con Rel) : (G.shiftChild w u₁ v).name = G.name := by
  unfold shiftChild
  cases G.findNode? u₁ with
  | none => rfl
  | some p => simp

@[simp] theorem NestedSequent.name_mergeChild [DecidableEq Name] (w u₁ u₂ : Name)
    (G : NestedSequent Name Var Con Rel) : (G.mergeChild w u₁ u₂).name = G.name := by
  rw [mergeChild_def, name_shiftChild]

theorem NestedSequent.mem_names_shiftChild_iff [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names) {z : Name} :
    z ∈ (G.shiftChild w u₁ v).names ↔ z ∈ G.names ∧ z ≠ u₁ := by
  rw [shiftChild_eq_of_child hwn hfind hH hHu, mem_names_mergeInto,
    mem_names_removeChild_iff hwn hfind hH hHu, mem_names_removeChild_iff hwn hfind hH hHu]
  have hHwn : H.WellNamed := (wellNamed_of_findNode? hwn hfind).children H hH
  have hHnames : H.names = u₁ :: H.children.flatMap names := by
    conv_lhs => rw [eq_node_self H, hHu, names_node]
  rw [wellNamed_iff, hHnames, List.nodup_cons] at hHwn
  constructor
  · rintro (⟨hzG, hzH⟩ | ⟨_, K, hK, hzK⟩)
    · exact ⟨hzG, fun heq ↦ hzH (heq ▸ hHu ▸ H.name_mem_names)⟩
    · have hzne : z ≠ u₁ := fun heq ↦ hHwn.1 (heq ▸ List.mem_flatMap.mpr ⟨K, hK, hzK⟩)
      exact ⟨findNode?_mem_children_names_subset (findNode?_child_unique hwn hfind hH hHu)
        K hK z hzK, hzne⟩
  · rintro ⟨hzG, hzne⟩
    by_cases hzH : z ∈ H.names
    · rw [hHnames, List.mem_cons] at hzH
      obtain ⟨K, hK, hzK⟩ := List.mem_flatMap.mp (hzH.resolve_left hzne)
      exact Or.inr ⟨⟨hvG, hvH⟩, K, hK, hzK⟩
    · exact Or.inl ⟨hzG, hzH⟩

theorem NestedSequent.WellNamed.shiftChild [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) :
    (G.shiftChild w u₁ v).WellNamed := by
  rw [NestedSequent.shiftChild_eq_of_child hwn hfind hH hHu]
  have hHwn : H.WellNamed := (wellNamed_of_findNode? hwn hfind).children H hH
  have hHnames : H.names = u₁ :: H.children.flatMap NestedSequent.names := by
    conv_lhs => rw [eq_node_self H, hHu, NestedSequent.names_node]
  rw [NestedSequent.wellNamed_iff, hHnames, List.nodup_cons] at hHwn
  refine WellNamed.mergeInto H.sig H.forms (WellNamed.removeChild w u₁ hwn) hHwn.2
    fun z hz hmem ↦ ?_
  rw [NestedSequent.mem_names_removeChild_iff hwn hfind hH hHu] at hmem
  exact hmem.2 (by rw [hHnames]; exact List.mem_cons_of_mem u₁ hz)

theorem NestedSequent.freeVars_shiftChild_subset [DecidableEq Name] (w u₁ v : Name)
    (G : NestedSequent Name Var Con Rel) :
    (G.shiftChild w u₁ v).freeVars ⊆ G.freeVars := by
  unfold shiftChild
  cases hfind : G.findNode? u₁ with
  | none => exact Set.Subset.rfl
  | some p =>
    rcases p with ⟨sg₁, fs₁, cs₁⟩
    refine (freeVars_mergeInto_subset v sg₁ fs₁ cs₁ (G.removeChild w u₁)).trans ?_
    intro x hx
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop] at hx
    rcases hx with ((hxG | ⟨t, ht, hxt⟩) | ⟨φ, hφ, hxφ⟩) | ⟨K, hK, hxK⟩
    · exact freeVars_removeChild_subset w u₁ G hxG
    · exact (findNode?_freeVars_subset hfind).1 t ht hxt
    · exact (findNode?_freeVars_subset hfind).2 φ hφ hxφ
    · exact findNode?_children_freeVars_subset hfind K hK hxK

theorem NestedSequent.subst_shiftChild [DecidableEq Name] (w u₁ v : Name) (x : Var)
    (t : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    (G.shiftChild w u₁ v).subst x t = (G.subst x t).shiftChild w u₁ v := by
  unfold shiftChild
  rw [findNode?_subst x t u₁ G]
  cases hfind : G.findNode? u₁ with
  | none => rfl
  | some p =>
    rcases p with ⟨sg₁, fs₁, cs₁⟩
    simp only [Option.map_some]
    rw [subst_mergeInto, subst_removeChild]

theorem NestedSequent.renameName_shiftChild [DecidableEq Name] (g : Name → Name)
    {w u₁ v : Name} {G : NestedSequent Name Var Con Rel}
    (hinj : Set.InjOn g {z | z ∈ G.names}) (hw : w ∈ G.names) (hu₁ : u₁ ∈ G.names)
    (hv : v ∈ G.names) :
    (G.shiftChild w u₁ v).renameName g = (G.renameName g).shiftChild (g w) (g u₁) (g v) := by
  unfold shiftChild
  rw [findNode?_renameName g hinj hu₁]
  cases hfind : G.findNode? u₁ with
  | none => rfl
  | some p =>
    rcases p with ⟨sg₁, fs₁, cs₁⟩
    simp only [Option.map_some]
    by_cases hv_rem : v ∈ (G.removeChild w u₁).names
    · have hinj' : Set.InjOn g {z | z ∈ (G.removeChild w u₁).names} := hinj.mono fun z hz ↦ by
        simp only [Set.mem_ofPred_eq] at hz ⊢
        exact names_removeChild_subset w u₁ hz
      rw [renameName_mergeInto g v sg₁ fs₁ cs₁ hinj' hv_rem,
        renameName_removeChild g w u₁ hinj hw hu₁]
    · have hgv_not : g v ∉ ((G.removeChild w u₁).renameName g).names := by
        rw [names_renameName, List.mem_map]
        rintro ⟨z, hz, hgz⟩
        exact hv_rem ((hinj (names_removeChild_subset w u₁ hz) hv hgz) ▸ hz)
      rw [renameName_removeChild g w u₁ hinj hw hu₁] at hgv_not
      rw [mergeInto_eq_self_of_notMem _ _ _ hv_rem,
        renameName_removeChild g w u₁ hinj hw hu₁, mergeInto_eq_self_of_notMem _ _ _ hgv_not]

theorem NodeEqv.shiftChild [DecidableEq Name] (w u₁ v : Name)
    {G₁ G₂ : NestedSequent Name Var Con Rel} (hwn : G₁.WellNamed) (h : NodeEqv G₁ G₂) :
    NodeEqv (G₁.shiftChild w u₁ v) (G₂.shiftChild w u₁ v) := by
  rcases NodeEqv.findNode? u₁ hwn h with
    ⟨h1, h2⟩ | ⟨sg₁, fs₁, cs₁, sg₂, fs₂, cs₂, cs₁', h1, h2, hsg, hfs, hcs, hperm⟩
  · rw [NestedSequent.shiftChild, h1, NestedSequent.shiftChild, h2]
    exact h
  · rw [NestedSequent.shiftChild_eq_of_findNode? h1,
      NestedSequent.shiftChild_eq_of_findNode? h2]
    exact NodeEqv.mergeInto v (NodeEqv.removeChild w u₁ h) hsg hfs hcs hperm

/-- Any vertex `(k, sg, fs)` of `G` maps into `(if k = u₁ then v else k, sg', fs')` in
`G.shiftChild w u₁ v` with `sg ⊆ sg'` and `fs ⊆ fs'`. -/
theorem NestedSequent.mem_vertices_shiftChild_map [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    {k : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hv : (k, sg, fs) ∈ G.vertices) :
    ∃ sg' fs', ((if k = u₁ then v else k), sg', fs') ∈ (G.shiftChild w u₁ v).vertices ∧
      (∀ t ∈ sg, t ∈ sg') ∧ (∀ φ ∈ fs, φ ∈ fs') := by
  rw [shiftChild_eq_of_child hwn hfind hH hHu]
  have hwn_rem : (G.removeChild w u₁).WellNamed := WellNamed.removeChild w u₁ hwn
  have hrem_mem : ∀ {a sga fsa}, (a, sga, fsa) ∈ (G.removeChild w u₁).vertices ↔
      (a, sga, fsa) ∈ G.vertices ∧ a ∉ H.names :=
    fun {_ _ _} ↦ mem_vertices_removeChild_iff hwn hfind hH hHu
  have hv_rem : v ∈ (G.removeChild w u₁).names :=
    (mem_names_removeChild_iff hwn hfind hH hHu).mpr ⟨hvG, hvH⟩
  obtain ⟨⟨sgv, fsv, _⟩, hfv⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names v).mpr hvG)
  have hvv : (v, sgv, fsv) ∈ (G.removeChild w u₁).vertices :=
    hrem_mem.mpr ⟨G.findNode?_mem_vertices hfv, hvH⟩
  by_cases hku : k = u₁
  · subst hku
    simp only [ite_true]
    have hfu₁ := findNode?_child_unique hwn hfind hH hHu
    obtain ⟨rfl, rfl⟩ := hwn.vertices_inj hv (G.findNode?_mem_vertices hfu₁)
    refine ⟨sgv ++ H.sig, fsv ++ H.forms, ?_,
      fun t ht ↦ List.mem_append.mpr (Or.inr ht),
      fun φ hφ ↦ List.mem_append.mpr (Or.inr hφ)⟩
    rw [mem_vertices_mergeInto _ _ _ hwn_rem]
    exact Or.inr (Or.inl ⟨rfl, sgv, fsv, hvv, rfl, rfl⟩)
  · simp only [hku, ↓reduceIte]
    by_cases hkv : k = v
    · subst hkv
      obtain ⟨hsg_eq, hfs_eq⟩ := hwn.vertices_inj hv (G.findNode?_mem_vertices hfv)
      subst hsg_eq hfs_eq
      refine ⟨sg ++ H.sig, fs ++ H.forms, ?_,
        fun t ht ↦ List.mem_append.mpr (Or.inl ht),
        fun φ hφ ↦ List.mem_append.mpr (Or.inl hφ)⟩
      rw [mem_vertices_mergeInto _ _ _ hwn_rem]
      exact Or.inr (Or.inl ⟨rfl, sg, fs, hvv, rfl, rfl⟩)
    · refine ⟨sg, fs, ?_, fun _ h ↦ h, fun _ h ↦ h⟩
      rw [mem_vertices_mergeInto _ _ _ hwn_rem]
      by_cases hkH : k ∈ H.names
      · have hfu₁ := findNode?_child_unique hwn hfind hH hHu
        obtain ⟨⟨sgk, fsk, _⟩, hfk⟩ :=
          Option.isSome_iff_exists.mp ((H.findNode?_isSome_iff_mem_names k).mpr hkH)
        have hvk_H : (k, sgk, fsk) ∈ H.vertices := H.findNode?_mem_vertices hfk
        have hvk_G : (k, sgk, fsk) ∈ G.vertices := by
          refine mem_vertices_of_findNode?_child hfu₁ ?_
          have htmp := hvk_H
          rwa [eq_node_self H, hHu] at htmp
        obtain ⟨rfl, rfl⟩ := hwn.vertices_inj hv hvk_G
        have hvk_H' := hvk_H
        rw [eq_node_self H, mem_vertices_node, Prod.mk.injEq] at hvk_H'
        rcases hvk_H' with ⟨hku', _⟩ | ⟨K, hK, hvK⟩
        · exact absurd (hku'.trans hHu) hku
        · exact Or.inr (Or.inr ⟨hv_rem, K, hK, hvK⟩)
      · exact Or.inl ⟨hkv, hrem_mem.mpr ⟨hv, hkH⟩⟩

end

end ShiftChildSection

section BoxChildAndEdgeMap

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem findNode?_addChild_fresh [DecidableEq Name] (w u₁ : Name)
    (sg₁ : List (Term Var Con)) (fs₁ : List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names → u₁ ∉ G.names →
      (G.addChild w (.node u₁ sg₁ fs₁ [])).findNode? u₁ = some (sg₁, fs₁, [])
  | .node a sg fs cs, hw, hu₁ => by
    have ih : ∀ K ∈ cs, w ∈ K.names → u₁ ∉ K.names →
        (K.addChild w (.node u₁ sg₁ fs₁ [])).findNode? u₁ = some (sg₁, fs₁, []) :=
      fun K _ ↦ findNode?_addChild_fresh w u₁ sg₁ fs₁
    by_cases haw : a = w
    · subst haw
      rw [NestedSequent.addChild_node_self, NestedSequent.findNode?_node_ne
        (fun heq ↦ hu₁ (by simp [heq])), NestedSequent.findNodeList?_cons]
      simp
    · rw [NestedSequent.addChild_node_ne haw, NestedSequent.findNode?_node_ne
        (fun heq ↦ hu₁ (by simp [heq]))]
      rw [NestedSequent.names_node, List.mem_cons] at hw
      have hw' : ∃ K ∈ cs, w ∈ K.names := List.mem_flatMap.mp (hw.resolve_left (Ne.symm haw))
      have hu₁' : ∀ K ∈ cs, u₁ ∉ K.names := fun K hK hm ↦ hu₁ (by
        rw [NestedSequent.names_node]
        exact List.mem_cons_of_mem a (List.mem_flatMap.mpr ⟨K, hK, hm⟩))
      clear haw hw hu₁
      induction cs with
      | nil => simp at hw'
      | cons K rest ih_c =>
        rw [List.map_cons, NestedSequent.findNodeList?_cons]
        by_cases hwK : w ∈ K.names
        · rw [ih K List.mem_cons_self hwK (hu₁' K List.mem_cons_self)]
        · rw [NestedSequent.addChild_def, NestedSequent.mapNode_eq_self_of_notMem _ hwK,
            (K.findNode?_eq_none_iff_notMem u₁).mpr (hu₁' K List.mem_cons_self)]
          rcases hw' with ⟨A, hA, hwA⟩
          rcases List.mem_cons.mp hA with rfl | hAr
          · exact absurd hwA hwK
          · exact ih_c (fun B hB ↦ ih B (List.mem_cons_of_mem K hB)) ⟨A, hAr, hwA⟩
              (fun B hB ↦ hu₁' B (List.mem_cons_of_mem K hB))

private theorem removeChild_addChild_fresh [DecidableEq Name] (w u₁ : Name)
    (sg₁ : List (Term Var Con)) (fs₁ : List (Formula Var Con Rel 0)) :
    ∀ {G : NestedSequent Name Var Con Rel}, u₁ ∉ G.names →
      (G.addChild w (.node u₁ sg₁ fs₁ [])).removeChild w u₁ = G
  | .node a sg fs cs, hu₁ => by
    have ih : ∀ K ∈ cs, u₁ ∉ K.names →
        (K.addChild w (.node u₁ sg₁ fs₁ [])).removeChild w u₁ = K :=
      fun K _ ↦ removeChild_addChild_fresh w u₁ sg₁ fs₁
    by_cases haw : a = w
    · subst haw
      rw [NestedSequent.addChild_node_self, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_self, List.filter_cons]
      have hne : decide ((NestedSequent.node u₁ sg₁ fs₁ []).name ≠ u₁) = false := by simp
      have hfilt : cs.filter (fun K ↦ decide (K.name ≠ u₁)) = cs := by
        rw [List.filter_eq_self]
        intro K hK
        simp only [decide_eq_true_eq]
        exact fun hKname ↦ hu₁ (by
          rw [NestedSequent.names_node]
          exact List.mem_cons_of_mem a (List.mem_flatMap.mpr ⟨K, hK, hKname ▸ K.name_mem_names⟩))
      simp only [hne, Bool.false_eq_true, ite_false, hfilt]
    · rw [NestedSequent.addChild_node_ne haw, NestedSequent.removeChild_def,
        NestedSequent.mapNode_node_ne haw]
      congr 1
      rw [show (NestedSequent.mapNode w (fun sg fs cs ↦
          (sg, fs, cs.filter (fun K ↦ decide (K.name ≠ u₁))))) =
          fun K ↦ K.removeChild w u₁ from funext fun K ↦ (K.removeChild_def w u₁).symm,
        List.map_map]
      refine (List.map_congr_left fun K hK ↦ ih K hK fun hm ↦ hu₁ ?_).trans (List.map_id' cs)
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem a (List.mem_flatMap.mpr ⟨K, hK, hm⟩)

private theorem nodeEqv_mergeInto_singleton_form [DecidableEq Name] (v : Name)
    (φ : Formula Var Con Rel 0) :
    ∀ G : NestedSequent Name Var Con Rel,
      NodeEqv (G.mergeInto v [] [φ] []) (G.addForm v φ)
  | .node a sg fs cs => by
    have ih : ∀ K ∈ cs, NodeEqv (K.mergeInto v [] [φ] []) (K.addForm v φ) :=
      fun K _ ↦ nodeEqv_mergeInto_singleton_form v φ K
    by_cases hav : a = v
    · subst hav
      rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_self,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_self,
        List.append_nil, List.append_nil]
      dsimp only
      exact NodeEqv.node a List.Perm.rfl (List.perm_append_singleton φ fs)
        (List.forall₂_same.mpr fun K _ ↦ NodeEqv.refl K) List.Perm.rfl
    · rw [NestedSequent.mergeInto_def, NestedSequent.mapNode_node_ne hav,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hav]
      refine NodeEqv.node a List.Perm.rfl List.Perm.rfl ?_ List.Perm.rfl
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr fun K hK ↦ by
        rw [← NestedSequent.mergeInto_def, ← NestedSequent.addForm_def]
        exact ih K hK

private theorem edges_of_mem_findNode? [DecidableEq Name] {u₁ : Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {sg₁ fs₁ cs₁}, G.WellNamed →
      G.findNode? u₁ = some (sg₁, fs₁, cs₁) →
      ∀ {a b}, a ∈ (NestedSequent.node u₁ sg₁ fs₁ cs₁).names → (a, b) ∈ G.edges →
      (a, b) ∈ (NestedSequent.node u₁ sg₁ fs₁ cs₁).edges
  | .node u sg fs cs, sg₁, fs₁, cs₁, hwn, hfind, a, b, ha, hab => by
    by_cases huu : u = u₁
    · subst huu
      simp only [NestedSequent.findNode?_node_self, Option.some.injEq, Prod.mk.injEq] at hfind
      rcases hfind with ⟨rfl, rfl, rfl⟩
      exact hab
    · rw [NestedSequent.findNode?_node_ne huu] at hfind
      obtain ⟨K₀, hK₀, hK₀u⟩ := NestedSequent.findNodeList?_eq_some_mem hfind
      have haK₀ : a ∈ K₀.names := by
        rw [NestedSequent.names_node, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact NestedSequent.fst_mem_names_of_mem_vertices (K₀.findNode?_mem_vertices hK₀u)
        · obtain ⟨K, hK, haK⟩ := List.mem_flatMap.mp ha
          exact NestedSequent.findNode?_mem_children_names_subset hK₀u K hK a haK
      have hnd := hwn
      rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hnd
      rw [NestedSequent.mem_edges_node] at hab
      rcases hab with ⟨rfl, K, hK, rfl⟩ | ⟨K, hK, hKab⟩
      · exact absurd (List.mem_flatMap.mpr ⟨K₀, hK₀, haK₀⟩) hnd.1
      · have hKK₀ : K = K₀ := NestedSequent.WellNamed.child_eq_of_mem_names hnd.2 hK hK₀
          (K.mem_names_of_mem_edges hKab).1 haK₀
        subst hKK₀
        exact edges_of_mem_findNode? (hwn.children K hK) hK₀u ha hKab

public section

/-- Box-child reduction (`thm:cut-elim` `box` vs. `dia`, `lem:ec-admiss` `box`): shifting a fresh
singleton child `[φ]_{u₁}` from `w` into `v ∈ base.names` yields `base.addForm v φ` up to
`NodeEqv`. -/
theorem NestedSequent.nodeEqv_shiftChild_addChild_node [DecidableEq Name] {w u₁ v : Name}
    {base : NestedSequent Name Var Con Rel} (hu₁ : u₁ ∉ base.names) (hw : w ∈ base.names)
    (φ : Formula Var Con Rel 0) :
    NodeEqv ((base.addChild w (.node u₁ [] [φ] [])).shiftChild w u₁ v) (base.addForm v φ) := by
  rw [shiftChild_eq_of_findNode? (findNode?_addChild_fresh w u₁ [] [φ] hw hu₁),
    removeChild_addChild_fresh w u₁ [] [φ] hu₁]
  exact nodeEqv_mergeInto_singleton_form v φ base

/-- Every name of `G` maps into `(G.shiftChild w u₁ v).names` via `z ↦ if z = u₁ then v else z`.
-/
theorem NestedSequent.mem_names_shiftChild_map [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    {z : Name} (hz : z ∈ G.names) :
    (if z = u₁ then v else z) ∈ (G.shiftChild w u₁ v).names := by
  rw [mem_names_shiftChild_iff hwn hfind hH hHu hvG hvH]
  by_cases hzu : z = u₁
  · subst hzu
    simp only [ite_true]
    exact ⟨hvG, fun heq ↦ hvH (heq ▸ hHu ▸ H.name_mem_names)⟩
  · simp only [hzu, ↓reduceIte]
    exact ⟨hz, hzu⟩

/-- Every edge `(a, b) ∈ G.edges` other than the detached edge `(w, u₁)` maps to
`(if a = u₁ then v else a, if b = u₁ then v else b)` in `(G.shiftChild w u₁ v).edges`. -/
theorem NestedSequent.mem_edges_shiftChild_of_ne [DecidableEq Name] {w u₁ v : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀)) (hH : H ∈ cs₀)
    (hHu : H.name = u₁) (hvG : v ∈ G.names) (hvH : v ∉ H.names)
    {a b : Name} (hab : (a, b) ∈ G.edges) (hne : (a, b) ≠ (w, u₁)) :
    ((if a = u₁ then v else a), (if b = u₁ then v else b)) ∈ (G.shiftChild w u₁ v).edges := by
  have hv_rem : v ∈ (G.removeChild w u₁).names :=
    (mem_names_removeChild_iff hwn hfind hH hHu).mpr ⟨hvG, hvH⟩
  rw [shiftChild_eq_of_child hwn hfind hH hHu, edges_mergeInto _ _ _ hv_rem]
  by_cases haH : a ∈ H.names
  · have hfu₁ := findNode?_child_unique hwn hfind hH hHu
    have heqH : NestedSequent.node u₁ H.sig H.forms H.children = H := by
      cases H; rw [name_node] at hHu; subst hHu; simp
    have ha' : a ∈ (NestedSequent.node u₁ H.sig H.forms H.children).names := by rwa [heqH]
    have habH : (a, b) ∈ H.edges := by
      simpa only [heqH] using edges_of_mem_findNode? hwn hfu₁ ha' hab
    have hHwn : H.WellNamed := (wellNamed_of_findNode? hwn hfind).children H hH
    have hndH : u₁ ∉ H.children.flatMap names := by
      have h' := hHwn
      rw [wellNamed_iff, ← heqH, names_node, List.nodup_cons] at h'
      exact h'.1
    rw [← heqH, mem_edges_node] at habH
    by_cases hau : a = u₁
    · cases hau
      simp only [ite_true]
      rcases habH with ⟨_, K, hK, rfl⟩ | ⟨K, hK, hKb⟩
      · have hbu : K.name ≠ u₁ := fun heq ↦
          hndH (List.mem_flatMap.mpr ⟨K, hK, heq ▸ K.name_mem_names⟩)
        simp only [hbu, ↓reduceIte]
        exact Or.inr ⟨K, hK, Or.inl rfl⟩
      · exact absurd (List.mem_flatMap.mpr ⟨K, hK, (K.mem_names_of_mem_edges hKb).1⟩) hndH
    · rcases habH with ⟨heq, _⟩ | ⟨K, hK, hKab⟩
      · exact absurd heq hau
      · have hau' : a ≠ u₁ := hau
        have hbu' : b ≠ u₁ := fun heq ↦
          hndH (List.mem_flatMap.mpr ⟨K, hK, heq ▸ (K.mem_names_of_mem_edges hKab).2⟩)
        simp only [hau', hbu', ↓reduceIte]
        exact Or.inr ⟨K, hK, Or.inr hKab⟩
  · have hrem : (a, b) ∈ (G.removeChild w u₁).edges :=
      mem_edges_removeChild_of_notMem hwn hfind hH hHu hab haH hne
    have ha_rem : a ∈ (G.removeChild w u₁).names :=
      ((G.removeChild w u₁).mem_names_of_mem_edges hrem).1
    have hb_rem : b ∈ (G.removeChild w u₁).names :=
      ((G.removeChild w u₁).mem_names_of_mem_edges hrem).2
    rw [mem_names_removeChild_iff hwn hfind hH hHu] at ha_rem hb_rem
    have hau : a ≠ u₁ := fun heq ↦ ha_rem.2 (heq ▸ hHu ▸ H.name_mem_names)
    have hbu : b ≠ u₁ := fun heq ↦ hb_rem.2 (heq ▸ hHu ▸ H.name_mem_names)
    simp only [hau, hbu, ↓reduceIte]
    exact Or.inl hrem

private theorem sibling_disjoint [DecidableEq Name] {w u₁ u₂ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H₁ H₂} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀))
    (hH₁ : H₁ ∈ cs₀) (hH₂ : H₂ ∈ cs₀) (hHu₁ : H₁.name = u₁) (hHu₂ : H₂.name = u₂)
    (hne : u₁ ≠ u₂) :
    u₁ ∈ G.names ∧ u₁ ∉ H₂.names ∧ w ∉ cs₀.flatMap NestedSequent.names := by
  have hHne : H₁ ≠ H₂ :=
    fun heq ↦ hne (hHu₁.symm.trans ((congrArg NestedSequent.name heq).trans hHu₂))
  have hwn_w := NestedSequent.wellNamed_of_findNode? hwn hfind
  rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hwn_w
  exact ⟨NestedSequent.findNode?_mem_children_names_subset hfind H₁ hH₁ u₁
      (hHu₁ ▸ H₁.name_mem_names),
    NestedSequent.WellNamed.child_notMem_names_of_ne hwn_w.2 hH₁ hH₂ hHne
      (hHu₁ ▸ H₁.name_mem_names),
    hwn_w.1⟩

/-- Every edge `(a, b) ∈ G.edges` maps to `(if a = u₂ then u₁ else a, if b = u₂ then u₁ else b)`
in `(G.mergeChild w u₁ u₂).edges` when `u₁` and `u₂` are distinct direct children of `w`. -/
theorem NestedSequent.edges_mergeChild_map [DecidableEq Name] {w u₁ u₂ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H₁ H₂} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀))
    (hH₁ : H₁ ∈ cs₀) (hH₂ : H₂ ∈ cs₀) (hHu₁ : H₁.name = u₁) (hHu₂ : H₂.name = u₂)
    (hne : u₁ ≠ u₂) {a b : Name} (hab : (a, b) ∈ G.edges) :
    ((if a = u₂ then u₁ else a), (if b = u₂ then u₁ else b)) ∈ (G.mergeChild w u₁ u₂).edges := by
  obtain ⟨hu₁G, hu₁H₂, hwcs⟩ := sibling_disjoint hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne
  rw [mergeChild_def]
  by_cases hwu : (a, b) = (w, u₂)
  · rcases Prod.mk.inj hwu with ⟨rfl, rfl⟩
    have hwa : a ≠ b := fun heq ↦
      hwcs (List.mem_flatMap.mpr ⟨H₂, hH₂, heq ▸ hHu₂ ▸ H₂.name_mem_names⟩)
    have hwu₁ : (a, u₁) ∈ G.edges :=
      (G.mem_edges_iff_findNode? hwn).mpr ⟨sg₀, fs₀, cs₀, H₁, hfind, hH₁, hHu₁⟩
    have hne' : (a, u₁) ≠ (a, b) := fun heq ↦ hne (Prod.mk.inj heq).2
    simpa [hwa, hne] using mem_edges_shiftChild_of_ne hwn hfind hH₂ hHu₂ hu₁G hu₁H₂ hwu₁ hne'
  · exact mem_edges_shiftChild_of_ne hwn hfind hH₂ hHu₂ hu₁G hu₁H₂ hab hwu

/-- Every propagation path in `G` maps under `z ↦ if z = u₂ then u₁ else z` into
`G.mergeChild w u₁ u₂` with the exact same path word `s`. -/
theorem NestedSequent.propPath_mergeChild [DecidableEq Name] {w u₁ u₂ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H₁ H₂} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀))
    (hH₁ : H₁ ∈ cs₀) (hH₂ : H₂ ∈ cs₀) (hHu₁ : H₁.name = u₁) (hHu₂ : H₂.name = u₂)
    (hne : u₁ ≠ u₂) {a b : Name} {s : SetRel.PathWord} (hp : G.PropPath a s b) :
    (G.mergeChild w u₁ u₂).PropPath
      (if a = u₂ then u₁ else a) s (if b = u₂ then u₁ else b) := by
  obtain ⟨hu₁G, hu₁H₂, _⟩ := sibling_disjoint hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne
  let f : Name → Name := fun z ↦ if z = u₂ then u₁ else z
  have hnames : ∀ {z}, z ∈ G.names → f z ∈ (G.mergeChild w u₁ u₂).names := fun {z} hz ↦ by
    rw [mergeChild_def]; exact mem_names_shiftChild_map hwn hfind hH₂ hHu₂ hu₁G hu₁H₂ hz
  have hword : ∀ s' : SetRel.PathWord, ∀ {x y},
      (x, y) ∈ G.edges.wordRel s' →
      (f x, f y) ∈ (G.mergeChild w u₁ u₂).edges.wordRel s' := by
    intro s'
    induction s' with
    | nil =>
      intro x y hxy; rw [SetRel.wordRel_nil] at hxy ⊢
      exact congrArg f (show x = y from hxy)
    | cons q rest ih =>
      intro x y hxy; rw [SetRel.wordRel_cons] at hxy ⊢
      obtain ⟨mid, hxm, hmy⟩ := hxy
      refine ⟨f mid, ?_, ih hmy⟩
      cases q
      · rw [SetRel.letterRel_fwd] at hxm ⊢
        exact edges_mergeChild_map hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hxm
      · rw [SetRel.letterRel_bwd] at hxm ⊢
        exact edges_mergeChild_map hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hxm
  rw [propPath_def] at hp ⊢
  exact ⟨hnames hp.1, hnames hp.2.1, hword s hp.2.2⟩

/-- Language propagation paths lift through `mergeChild` under `z ↦ if z = u₂ then u₁ else z`. -/
theorem NestedSequent.propPathLang_mergeChild [DecidableEq Name] {w u₁ u₂ : Name}
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H₁ H₂} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀))
    (hH₁ : H₁ ∈ cs₀) (hH₂ : H₂ ∈ cs₀) (hHu₁ : H₁.name = u₁) (hHu₂ : H₂.name = u₂)
    (hne : u₁ ≠ u₂) {a b : Name} {L : Set SetRel.PathWord} (hp : G.PropPathLang a L b) :
    (G.mergeChild w u₁ u₂).PropPathLang
      (if a = u₂ then u₁ else a) L (if b = u₂ then u₁ else b) := by
  rw [propPathLang_def] at hp ⊢
  obtain ⟨s, hs, hps⟩ := hp
  exact ⟨s, hs, propPath_mergeChild hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hps⟩

/-- Domain propagation side condition `dpSideCond` lifts through `mergeChild` for both modes. -/
theorem dpSideCond_mergeChild [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {w u₁ u₂ : Name} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {sg₀ fs₀ cs₀ H₁ H₂} (hfind : G.findNode? w = some (sg₀, fs₀, cs₀))
    (hH₁ : H₁ ∈ cs₀) (hH₂ : H₂ ∈ cs₀) (hHu₁ : H₁.name = u₁) (hHu₂ : H₂.name = u₂)
    (hne : u₁ ≠ u₂) {a b : Name} (h : dpSideCond C mode G a b) :
    dpSideCond C mode (G.mergeChild w u₁ u₂)
      (if a = u₂ then u₁ else a) (if b = u₂ then u₁ else b) := by
  rw [dpSideCond_def] at h ⊢
  rcases h with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · exact Or.inl ⟨hid, hdd,
      NestedSequent.propPathLang_mergeChild hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hp⟩
  · refine Or.inr (Or.inl ⟨hid, hdd, ?_⟩)
    cases mode <;>
      exact NestedSequent.propPathLang_mergeChild hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hp
  · refine Or.inr (Or.inr ⟨hid, hdd, ?_⟩)
    cases mode <;>
      exact NestedSequent.propPathLang_mergeChild hwn hfind hH₁ hH₂ hHu₁ hHu₂ hne hp

end

end BoxChildAndEdgeMap

end Papers.arxiv_2604_18403
