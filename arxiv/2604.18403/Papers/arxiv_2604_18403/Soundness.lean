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

public import Papers.arxiv_2604_18403.Calculus

/-!
# Soundness of `NQ°.K(C)` and Erratum 2 (Literal vs. Repaired `dp`)

Formalization of Section 3.2 (`body-nested-systems2.tex:424-469`) and Appendix A.1
(`app-proofs.tex:1-26`) of `arXiv:2604.18403v1`: Lemma 3.4 (`lem_paths_implies_edge_in_model`),
Lemma 3.5 (`lem_paths_imply_relation`), Kleene-star domain-propagation soundness, Theorem 3.1
(`thm_soundness_repaired`, `provable_repaired_sound`, `validOnFrameClass_of_provable_repaired`),
soundness of `DpMode.literal` on balanced/non-collapsing `C` (`thm_soundness_literal_of_balanced`),
and Erratum 2 refutations of `DpMode.literal` on `{id, gpc 1 1}` and `{dd, gpc 1 1}`.

## Main declarations

- `Papers.arxiv_2604_18403.lem_paths_implies_edge_in_model`, `lem_paths_imply_relation`
- `Papers.arxiv_2604_18403.domain_subset_of_kleeneFwd`, `domain_subset_of_kleeneBwd`,
  `domain_eq_of_isIncreasing_isDecreasing`
- `Papers.arxiv_2604_18403.thm_soundness_repaired`, `provable_repaired_sound`,
  `validOnFrameClass_of_provable_repaired`
- `Papers.arxiv_2604_18403.Derivable.repaired_of_literal`, `thm_soundness_literal_of_balanced`
- `Papers.arxiv_2604_18403.erratum2_literal_unsound_id`, `erratum2_literal_unsound_dd`,
  `exists_nontrivial_frame_id_gpc11`, `exists_nontrivial_frame_dd_gpc11`

## Source correspondence & errata

- `body-nested-systems2.tex:429-469`, `app-proofs.tex:5-26`: soundness lemmas and Theorem 3.1.
- Erratum 2 (`body-nested-systems2.tex:248-252, 468`, `fig:side-conditions`): `DpMode.literal`
  (`L_{S4 ∪ S(G)}`) is unsound when `id ∈ C ↔ dd ∉ C` and `S4 ∪ S(G)` collapses to `S5` (e.g.
  `gpc 1 1 ∈ C`). Refuted under standard Lean axioms and repaired via `kleeneFwd` / `kleeneBwd`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄ w u

section PathReachability

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem wordRel_map_of_edges_map {M : Model.{w, u} Con Rel} {ι : Name → M.W}
    {G : NestedSequent Name Var Con Rel}
    (hedges : ∀ a b : Name, (a, b) ∈ G.edges → (ι a, ι b) ∈ M.R) :
    ∀ {s : SetRel.PathWord} {a b : Name},
      (a, b) ∈ G.edges.wordRel s → (ι a, ι b) ∈ M.R.wordRel s
  | [], _, _, hab => by rw [SetRel.wordRel_nil] at hab ⊢; exact congrArg ι hab
  | q :: _, a, _, hab => by
    rw [SetRel.wordRel_cons] at hab ⊢
    obtain ⟨c, hac, hcb⟩ := hab
    refine ⟨ι c, ?_, wordRel_map_of_edges_map hedges hcb⟩
    cases q with
    | fwd => rw [SetRel.letterRel_fwd] at hac ⊢; exact hedges a c hac
    | bwd => rw [SetRel.letterRel_bwd, SetRel.mem_inv] at hac ⊢; exact hedges c a hac

public section

/-- Lemma 3.4 (`lem:paths-implies-edge-in-model`): if `M` is based on a frame in
`FrameClass.{w, u} C`, `s ∈ (ofGpcSet (gpcSet C)).lang [q]`, and `(w₀, u₀) ∈ M.R.wordRel s`, then
`(w₀, u₀) ∈ M.R.letterRel q`. -/
theorem lem_paths_implies_edge_in_model {C : Set FrameCond} (M : Model.{w, u} Con Rel)
    (hM : M.toFrame ∈ FrameClass.{w, u} C) {q : SetRel.PathLetter} {s : SetRel.PathWord}
    {w₀ u₀ : M.W} (hs : s ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [q])
    (hrel : (w₀, u₀) ∈ M.R.wordRel s) : (w₀, u₀) ∈ M.R.letterRel q := by
  have hsub : M.R.wordRel s ⊆ M.R.wordRel [q] :=
    (Frame.isGpcFrame_gpcSet hM).wordRel_subset_of_derives
      (SetRel.PathGrammar.mem_lang_iff.mp hs)
  simpa [SetRel.wordRel_singleton] using hsub hrel

end

private theorem domain_subset_of_kleene {C : Set FrameCond} (M : Model.{w, u} Con Rel)
    (hM : M.toFrame ∈ FrameClass.{w, u} C) {q : SetRel.PathLetter}
    (hq : ∀ {a b : M.W}, (a, b) ∈ M.R.letterRel q → M.D a ⊆ M.D b) :
    ∀ {ws : List SetRel.PathWord},
      (∀ p ∈ ws, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [q]) →
      ∀ {w₀ u₀ : M.W}, (w₀, u₀) ∈ M.R.wordRel ws.flatten → M.D w₀ ⊆ M.D u₀
  | [], _, _, _, hrel => by
    rw [List.flatten_nil, SetRel.wordRel_nil] at hrel; exact (congrArg M.D hrel).subset
  | p :: _, hws, _, _, hrel => by
    rw [List.flatten_cons, SetRel.wordRel_append] at hrel
    obtain ⟨_, hwv, hvu⟩ := hrel
    exact (hq (lem_paths_implies_edge_in_model M hM (hws p List.mem_cons_self) hwv)).trans
      (domain_subset_of_kleene M hM hq (fun r hr ↦ hws r (List.mem_cons_of_mem p hr)) hvu)

public section

/-- Soundness of Kleene-star forward propagation `kleeneFwd C`: on an increasing-domain model in
`FrameClass.{w, u} C`, `(w₀, u₀) ∈ M.R.wordRel s` with `s ∈ kleeneFwd C` yields
`M.D w₀ ⊆ M.D u₀`. -/
theorem domain_subset_of_kleeneFwd {C : Set FrameCond} (M : Model.{w, u} Con Rel)
    (hM : M.toFrame ∈ FrameClass.{w, u} C) (hid : M.toFrame.IsIncreasing)
    {w₀ u₀ : M.W} {s : SetRel.PathWord} (hs : s ∈ kleeneFwd C)
    (hrel : (w₀, u₀) ∈ M.R.wordRel s) : M.D w₀ ⊆ M.D u₀ := by
  obtain ⟨ws, hws, rfl⟩ := mem_kleeneFwd_iff.mp hs
  exact domain_subset_of_kleene M hM (fun hab ↦ (Frame.isIncreasing_iff M.toFrame).mp hid
    (by simpa [SetRel.letterRel_fwd] using hab)) hws hrel

/-- Soundness of Kleene-star backward propagation `kleeneBwd C`: on a decreasing-domain model in
`FrameClass.{w, u} C`, `(w₀, u₀) ∈ M.R.wordRel s` with `s ∈ kleeneBwd C` yields
`M.D w₀ ⊆ M.D u₀`. -/
theorem domain_subset_of_kleeneBwd {C : Set FrameCond} (M : Model.{w, u} Con Rel)
    (hM : M.toFrame ∈ FrameClass.{w, u} C) (hdd : M.toFrame.IsDecreasing)
    {w₀ u₀ : M.W} {s : SetRel.PathWord} (hs : s ∈ kleeneBwd C)
    (hrel : (w₀, u₀) ∈ M.R.wordRel s) : M.D w₀ ⊆ M.D u₀ := by
  obtain ⟨ws, hws, rfl⟩ := mem_kleeneBwd_iff.mp hs
  exact domain_subset_of_kleene M hM (fun hab ↦ (Frame.isDecreasing_iff M.toFrame).mp hdd
    (by simpa [SetRel.letterRel_bwd, SetRel.mem_inv] using hab)) hws hrel

/-- Under both increasing and decreasing inner domains (`id` and `dd`), inner domains are constant
along every path `(w₀, u₀) ∈ M.R.wordRel s`. -/
theorem domain_eq_of_isIncreasing_isDecreasing (M : Model.{w, u} Con Rel)
    (hid : M.toFrame.IsIncreasing) (hdd : M.toFrame.IsDecreasing) :
    ∀ {s : SetRel.PathWord} {w₀ u₀ : M.W}, (w₀, u₀) ∈ M.R.wordRel s → M.D w₀ = M.D u₀
  | [], w₀, u₀, hrel => by rw [SetRel.wordRel_nil] at hrel; exact congrArg M.D hrel
  | q :: _, w₀, u₀, hrel => by
    rw [SetRel.wordRel_cons] at hrel; obtain ⟨v, hwv, hvu⟩ := hrel
    have hid' : ∀ {a b : M.W}, (a, b) ∈ M.R → M.D a ⊆ M.D b :=
      (Frame.isIncreasing_iff M.toFrame).mp hid
    have hdd' : ∀ {a b : M.W}, (a, b) ∈ M.R → M.D b ⊆ M.D a :=
      (Frame.isDecreasing_iff M.toFrame).mp hdd
    have heq : M.D w₀ = M.D v := by
      cases q with
      | fwd => rw [SetRel.letterRel_fwd] at hwv; exact Set.Subset.antisymm (hid' hwv) (hdd' hwv)
      | bwd =>
        rw [SetRel.letterRel_bwd, SetRel.mem_inv] at hwv
        exact Set.Subset.antisymm (hdd' hwv) (hid' hwv)
    exact heq.trans (domain_eq_of_isIncreasing_isDecreasing M hid hdd hvu)

/-- Lemma 3.5 (`lem:paths-imply-relation`): if `M` is based on a frame in `FrameClass.{w, u} C`,
`¬ M.SeqSatisfies σ ι G`, and `G.PropPathLang w₀ ((ofGpcSet (gpcSet C)).lang [q]) u₀`, then
`(ι w₀, ι u₀) ∈ M.R.letterRel q`. -/
theorem lem_paths_imply_relation {C : Set FrameCond} (M : Model.{w, u} Con Rel)
    (hM : M.toFrame ∈ FrameClass.{w, u} C) (σ : Var → M.U) (ι : Name → M.W)
    {G : NestedSequent Name Var Con Rel} (hn : ¬ M.SeqSatisfies σ ι G)
    {w₀ u₀ : Name} {q : SetRel.PathLetter}
    (hpath : G.PropPathLang w₀ ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [q]) u₀) :
    (ι w₀, ι u₀) ∈ M.R.letterRel q := by
  rw [Model.not_seqSatisfies_iff] at hn
  obtain ⟨s, hs, hps⟩ := (G.propPathLang_def _ _ _).mp hpath
  rw [NestedSequent.propPath_def] at hps
  exact lem_paths_implies_edge_in_model M hM hs (wordRel_map_of_edges_map hn.1 hps.2.2)

end

end PathReachability

section SoundnessHelpers

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem eqvGen_of_edges_map_rel {M : Model.{w, u} Con Rel} {ι : Name → M.W} :
    ∀ {G : NestedSequent Name Var Con Rel},
      (∀ a b, (a, b) ∈ G.edges → (ι a, ι b) ∈ M.R) →
      ∀ z ∈ G.names, Relation.EqvGen (fun x y : M.W ↦ (x, y) ∈ M.R) (ι G.name) (ι z)
  | .node w₀ _ _ cs, hedges, z, hz => by
    rw [NestedSequent.names_node, List.mem_cons] at hz; rw [NestedSequent.name_node]
    rcases hz with rfl | hcs
    · exact Relation.EqvGen.refl _
    · obtain ⟨H, hH, hzH⟩ := List.mem_flatMap.mp hcs
      have hwH := hedges w₀ H.name
        (by rw [NestedSequent.mem_edges_node]; exact Or.inl ⟨rfl, H, hH, rfl⟩)
      have hedgesH : ∀ a b, (a, b) ∈ H.edges → (ι a, ι b) ∈ M.R :=
        fun a b hab ↦ hedges a b (by rw [NestedSequent.mem_edges_node]; exact Or.inr ⟨H, hH, hab⟩)
      exact Relation.EqvGen.trans _ _ _ (.rel _ _ hwH) (eqvGen_of_edges_map_rel hedgesH z hzH)

private theorem evalTerm_eq_of_edges_map_rel {M : Model.{w, u} Con Rel} {ι : Name → M.W}
    {G : NestedSequent Name Var Con Rel} (hedges : ∀ a b, (a, b) ∈ G.edges → (ι a, ι b) ∈ M.R)
    {w₀ u₀ : Name} (hw₀ : w₀ ∈ G.names) (hu₀ : u₀ ∈ G.names)
    (σ : Var → M.U) (t : Term Var Con) : M.evalTerm (ι w₀) σ t = M.evalTerm (ι u₀) σ t :=
  M.evalTerm_eq_of_eqvGen (Relation.EqvGen.trans _ _ _
    (.symm _ _ (eqvGen_of_edges_map_rel hedges w₀ hw₀)) (eqvGen_of_edges_map_rel hedges u₀ hu₀)) σ t

private theorem freeVars_addForm [DecidableEq Name] (w₀ : Name) (φ : Formula Var Con Rel 0) :
    ∀ G : NestedSequent Name Var Con Rel,
      G.freeVars ⊆ (G.addForm w₀ φ).freeVars ∧
        (w₀ ∈ G.names → φ.freeVars ⊆ (G.addForm w₀ φ).freeVars)
  | .node u₀ _ _ cs => by
    have ih : ∀ H ∈ cs, H.freeVars ⊆ (H.addForm w₀ φ).freeVars ∧
        (w₀ ∈ H.names → φ.freeVars ⊆ (H.addForm w₀ φ).freeVars) :=
      fun H _ ↦ freeVars_addForm w₀ φ H
    rw [NestedSequent.addForm_def]
    by_cases h : u₀ = w₀
    · subst h; rw [NestedSequent.mapLocal_node_self, NestedSequent.freeVars_node,
        NestedSequent.freeVars_node]
      simp only [Set.subset_def, Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_cons]
      refine ⟨fun x hx ↦ ?_, fun _ x hx ↦ Or.inl (Or.inr ⟨φ, Or.inl rfl, hx⟩)⟩
      rcases hx with (h1 | ⟨ψ, hψ, hxψ⟩) | h2
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨ψ, Or.inr hψ, hxψ⟩)
      · exact Or.inr h2
    · rw [NestedSequent.mapLocal_node_ne h, NestedSequent.freeVars_node,
        NestedSequent.freeVars_node]
      simp only [Set.subset_def, Set.mem_union, Set.mem_iUnion, exists_prop, List.mem_map]
      refine ⟨fun x hx ↦ ?_, fun hw x hx ↦ ?_⟩
      · rcases hx with hloc | ⟨H, hH, hxH⟩
        · exact Or.inl hloc
        · exact Or.inr ⟨H.addForm w₀ φ, ⟨H, hH, (H.addForm_def w₀ φ).symm⟩, (ih H hH).1 hxH⟩
      · rw [NestedSequent.names_node, List.mem_cons] at hw
        obtain ⟨H, hH, hwH⟩ := List.mem_flatMap.mp (hw.resolve_left (Ne.symm h))
        exact Or.inr ⟨H.addForm w₀ φ, ⟨H, hH, (H.addForm_def w₀ φ).symm⟩, (ih H hH).2 hwH hx⟩

private theorem not_seqSatisfies_mapLocal [DecidableEq Name] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hn : ¬ M.SeqSatisfies σ ι G) (w₀ : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (hf1 : ∀ sg fs t, t ∈ (f sg fs).1 → t ∈ sg ∨ M.evalTerm (ι w₀) σ t ∈ M.D (ι w₀))
    (hf2 : ∀ sg fs ψ, ψ ∈ (f sg fs).2 → ψ ∈ fs ∨ ¬ M.Satisfies (ι w₀) σ ψ) :
    ¬ M.SeqSatisfies σ ι (G.mapLocal w₀ f) := by
  rw [Model.not_seqSatisfies_iff] at hn ⊢
  refine ⟨by simpa using hn.1, ?_, ?_⟩
  · intro u₀ sg fs t hv ht; rw [G.mem_vertices_mapLocal_iff f hwn] at hv
    rcases hv with ⟨_, hv'⟩ | ⟨rfl, sg₀, fs₀, hv', rfl, _⟩
    · exact hn.2.1 u₀ sg fs t hv' ht
    · exact (hf1 sg₀ fs₀ t ht).elim (hn.2.1 u₀ sg₀ fs₀ t hv') id
  · intro u₀ sg fs ψ hv hψ; rw [G.mem_vertices_mapLocal_iff f hwn] at hv
    rcases hv with ⟨_, hv'⟩ | ⟨rfl, sg₀, fs₀, hv', _, rfl⟩
    · exact hn.2.2 u₀ sg fs ψ hv' hψ
    · exact (hf2 sg₀ fs₀ ψ hψ).elim (hn.2.2 u₀ sg₀ fs₀ ψ hv') id

private theorem not_seqSatisfies_addForm [DecidableEq Name] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hn : ¬ M.SeqSatisfies σ ι G) {w₀ : Name} {φ : Formula Var Con Rel 0}
    (hφ : ¬ M.Satisfies (ι w₀) σ φ) : ¬ M.SeqSatisfies σ ι (G.addForm w₀ φ) := by
  rw [NestedSequent.addForm_def]
  exact not_seqSatisfies_mapLocal hwn hn w₀ _ (fun _ _ _ ↦ Or.inl)
    fun _ _ _ h ↦ (List.mem_cons.mp h).elim (fun he ↦ Or.inr (he ▸ hφ)) Or.inl

private theorem not_seqSatisfies_addTerm [DecidableEq Name] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    (hn : ¬ M.SeqSatisfies σ ι G) {w₀ : Name} {t : Term Var Con}
    (ht : M.evalTerm (ι w₀) σ t ∈ M.D (ι w₀)) : ¬ M.SeqSatisfies σ ι (G.addTerm w₀ t) := by
  rw [NestedSequent.addTerm_def]
  exact not_seqSatisfies_mapLocal hwn hn w₀ _
    (fun _ _ _ h ↦ (List.mem_cons.mp h).elim (fun he ↦ Or.inr (he ▸ ht)) Or.inl)
    fun _ _ _ ↦ Or.inl

private theorem not_seqSatisfies_of_addForm [DecidableEq Name] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed)
    {w₀ : Name} (hw : w₀ ∈ G.names) {φ : Formula Var Con Rel 0}
    (hn : ¬ M.SeqSatisfies σ ι (G.addForm w₀ φ)) :
    ¬ M.SeqSatisfies σ ι G ∧ ¬ M.Satisfies (ι w₀) σ φ := by
  rw [Model.not_seqSatisfies_iff] at hn
  obtain ⟨⟨sgw, fsw, _⟩, hfind⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w₀).mpr hw)
  have hmem : ∀ {u₀ sg fs}, (u₀, sg, fs) ∈ G.vertices →
      ∃ fs', (u₀, sg, fs') ∈ (G.addForm w₀ φ).vertices ∧ (u₀ = w₀ → fs' = φ :: fs) ∧
        ∀ ψ ∈ fs, ψ ∈ fs' := by
    intro u₀ sg fs hv; by_cases hu : u₀ = w₀
    · subst hu; refine ⟨φ :: fs, ?_, fun _ ↦ rfl, fun _ h ↦ List.mem_cons_of_mem _ h⟩
      rw [NestedSequent.addForm_def, G.mem_vertices_mapLocal_iff _ hwn]
      exact Or.inr ⟨rfl, sg, fs, hv, rfl, rfl⟩
    · refine ⟨fs, ?_, fun h ↦ absurd h hu, fun _ h ↦ h⟩
      rw [NestedSequent.addForm_def, G.mem_vertices_mapLocal_ne hu]; exact hv
  obtain ⟨fs', hvw', heq', _⟩ := hmem (G.findNode?_mem_vertices hfind)
  refine ⟨(Model.not_seqSatisfies_iff M σ ι G).mpr ⟨by simpa using hn.1, ?_, ?_⟩,
    hn.2.2 w₀ sgw fs' φ hvw' (by rw [heq' rfl]; exact List.mem_cons_self)⟩
  · intro u₀ sg fs t hv ht; obtain ⟨fs', hv', _⟩ := hmem hv; exact hn.2.1 u₀ sg fs' t hv' ht
  · intro u₀ sg fs ψ hv hψ; obtain ⟨fs', hv', _, hsub⟩ := hmem hv
    exact hn.2.2 u₀ sg fs' ψ hv' (hsub ψ hψ)

private theorem not_seqSatisfies_addChild [DecidableEq Name] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G H : NestedSequent Name Var Con Rel}
    {w₀ : Name} (hw : w₀ ∈ G.names) (hn : ¬ M.SeqSatisfies σ ι G)
    (hr : (ι w₀, ι H.name) ∈ M.R) (hnH : ¬ M.SeqSatisfies σ ι H) :
    ¬ M.SeqSatisfies σ ι (G.addChild w₀ H) := by
  rw [Model.not_seqSatisfies_iff] at hn hnH ⊢
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab; rw [NestedSequent.edges_addChild hw, Set.mem_insert_iff, Set.mem_union] at hab
    rcases hab with h | hG | hH
    · rw [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact hr
    · exact hn.1 a b hG
    · exact hnH.1 a b hH
  · intro u₀ sg fs t hv ht; rw [NestedSequent.mem_vertices_addChild] at hv
    exact hv.elim (fun h ↦ hn.2.1 u₀ sg fs t h ht) fun h ↦ hnH.2.1 u₀ sg fs t h.2 ht
  · intro u₀ sg fs ψ hv hψ; rw [NestedSequent.mem_vertices_addChild] at hv
    exact hv.elim (fun h ↦ hn.2.2 u₀ sg fs ψ h hψ) fun h ↦ hnH.2.2 u₀ sg fs ψ h.2 hψ

private theorem not_seqSatisfies_singleton_node {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} (u₀ : Name) (fs₀ : List (Formula Var Con Rel 0))
    (hfs : ∀ φ ∈ fs₀, ¬ M.Satisfies (ι u₀) σ φ) : ¬ M.SeqSatisfies σ ι (.node u₀ [] fs₀ []) := by
  rw [Model.not_seqSatisfies_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab; rw [NestedSequent.mem_edges_node] at hab
    rcases hab with ⟨_, _, hH, _⟩ | ⟨_, hH, _⟩ <;> simp at hH
  · intro a sg fs t hv ht; rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    rcases hv with ⟨_, rfl, _⟩ | ⟨_, hH, _⟩ <;> simp_all
  · intro z sg fs ψ hv hψ; rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨_, hH, _⟩
    · exact hfs ψ hψ
    · simp at hH

private theorem not_seqSatisfies_update_var [DecidableEq Var] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G : NestedSequent Name Var Con Rel} {y : Var} {o : M.U}
    (hy : y ∉ G.freeVars) (hn : ¬ M.SeqSatisfies σ ι G) :
    ¬ M.SeqSatisfies (Function.update σ y o) ι G :=
  mt (M.seqSatisfies_congr_of_notMem ι G fun x hx ↦
    (Function.update_of_ne (β := fun _ ↦ M.U) (fun h : x = y ↦ hy (h ▸ hx)) o σ).symm).mpr hn

private theorem not_seqSatisfies_update_name [DecidableEq Name] {M : Model.{w, u} Con Rel}
    {σ : Var → M.U} {ι : Name → M.W} {G : NestedSequent Name Var Con Rel} {u₀ : Name} {v : M.W}
    (hu : u₀ ∉ G.names) (hn : ¬ M.SeqSatisfies σ ι G) :
    ¬ M.SeqSatisfies σ (Function.update ι u₀ v) G :=
  mt (M.seqSatisfies_congr_name σ G fun z hz ↦
    (Function.update_of_ne (β := fun _ ↦ M.W) (fun h : z = u₀ ↦ hu (h ▸ hz)) v ι).symm).mpr hn

end SoundnessHelpers

section SoundnessTheorems

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem dpSideCond_domain_subset {C : Set FrameCond} (M : Model.{w, u} Con Rel)
    (hM : M.toFrame ∈ FrameClass.{w, u} C) {σ : Var → M.U} {ι : Name → M.W}
    {G : NestedSequent Name Var Con Rel} (hn : ¬ M.SeqSatisfies σ ι G) {w₀ u₀ : Name}
    (hsc : dpSideCond C .repaired G w₀ u₀) : M.D (ι w₀) ⊆ M.D (ι u₀) := by
  rw [Model.not_seqSatisfies_iff] at hn; rw [dpSideCond_def] at hsc
  rcases hsc with ⟨hid, hdd, hp⟩ | ⟨hid, _, hp⟩ | ⟨_, hdd, hp⟩
  · obtain ⟨_, _, hps⟩ := (G.propPathLang_def _ _ _).mp hp; rw [NestedSequent.propPath_def] at hps
    exact (domain_eq_of_isIncreasing_isDecreasing M
      ((Frame.satisfiesCond_id M.toFrame).mp (mem_frameClass_iff.mp hM .id hid))
      ((Frame.satisfiesCond_dd M.toFrame).mp (mem_frameClass_iff.mp hM .dd hdd))
      (wordRel_map_of_edges_map hn.1 hps.2.2)).subset
  · obtain ⟨_, hs, hps⟩ := (G.propPathLang_def _ _ _).mp hp; rw [NestedSequent.propPath_def] at hps
    exact domain_subset_of_kleeneFwd M hM
      ((Frame.satisfiesCond_id M.toFrame).mp (mem_frameClass_iff.mp hM .id hid)) hs
      (wordRel_map_of_edges_map hn.1 hps.2.2)
  · obtain ⟨_, hs, hps⟩ := (G.propPathLang_def _ _ _).mp hp; rw [NestedSequent.propPath_def] at hps
    exact domain_subset_of_kleeneBwd M hM
      ((Frame.satisfiesCond_dd M.toFrame).mp (mem_frameClass_iff.mp hM .dd hdd)) hs
      (wordRel_map_of_edges_map hn.1 hps.2.2)

private theorem flatten_replicate_singleton (q : SetRel.PathLetter) :
    ∀ n : ℕ, (List.replicate n [q]).flatten = List.replicate n q
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, List.flatten_cons, flatten_replicate_singleton q n]; rfl

private theorem s4_union_ofGpcSet_isSymm (C : Set FrameCond) :
    (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).IsSymm := fun r hr ↦
  hr.elim (fun h ↦ Or.inl (s4_isSymm r h))
    (fun h ↦ Or.inr (SetRel.PathGrammar.isSymm_ofGpcSet (gpcSet C) r h))

private theorem s4_union_ofGpcSet_bwd_eq_of_fwd {C : Set FrameCond}
    (hfwd : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] = s4.lang [.fwd]) :
    (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd] = s4.lang [.bwd] := by
  refine Set.Subset.antisymm ?_ (SetRel.PathGrammar.lang_mono Set.subset_union_left [.bwd])
  intro s hs; rw [SetRel.PathGrammar.mem_lang_iff] at hs ⊢
  have hconv : s.converse ∈ (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] := by
    rw [SetRel.PathGrammar.mem_lang_iff]
    simpa [SetRel.PathWord.converse_singleton] using hs.converse (s4_union_ofGpcSet_isSymm C)
  rw [hfwd, SetRel.PathGrammar.mem_lang_iff] at hconv
  simpa [SetRel.PathWord.converse_singleton, SetRel.PathWord.converse_converse] using
    hconv.converse s4_isSymm

private theorem dpSideCond_repaired_of_literal {C : Set FrameCond}
    (hbal : (FrameCond.id ∈ C ↔ FrameCond.dd ∈ C) ∨
      (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] = s4.lang [.fwd])
    {G : NestedSequent Name Var Con Rel} {w₀ u₀ : Name}
    (hsc : dpSideCond C .literal G w₀ u₀) : dpSideCond C .repaired G w₀ u₀ := by
  rw [dpSideCond_def] at hsc ⊢
  rcases hsc with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · exact Or.inl ⟨hid, hdd, hp⟩
  · refine Or.inr (Or.inl ⟨hid, hdd, ?_⟩); dsimp only; rw [NestedSequent.propPathLang_def]
    rcases hbal with hiff | hfwd
    · exact False.elim (hdd (hiff.mp hid))
    · obtain ⟨_, hs, hps⟩ := (G.propPathLang_def _ _ _).mp hp
      obtain ⟨n, rfl⟩ := mem_s4_lang_iff_exists_replicate.mp (hfwd ▸ hs)
      exact ⟨_, mem_kleeneFwd_iff.mpr ⟨List.replicate n [.fwd],
        fun _ h ↦ (List.mem_replicate.mp h).2 ▸ fwd_mem_ofGpcSet_lang C,
        (flatten_replicate_singleton .fwd n).symm⟩, hps⟩
  · refine Or.inr (Or.inr ⟨hid, hdd, ?_⟩); dsimp only; rw [NestedSequent.propPathLang_def]
    rcases hbal with hiff | hfwd
    · exact False.elim (hid (hiff.mpr hdd))
    · obtain ⟨_, hs, hps⟩ := (G.propPathLang_def _ _ _).mp hp
      obtain ⟨n, rfl⟩ :=
        mem_s4_lang_iff_exists_replicate.mp (s4_union_ofGpcSet_bwd_eq_of_fwd hfwd ▸ hs)
      exact ⟨_, mem_kleeneBwd_iff.mpr ⟨List.replicate n [.bwd],
        fun _ h ↦ (List.mem_replicate.mp h).2 ▸ bwd_mem_ofGpcSet_lang C,
        (flatten_replicate_singleton .bwd n).symm⟩, hps⟩

public section

/-- Theorem 3.1 (`thm:soundness-nested`, repaired system): every nested sequent derivable in
`NQ°.K(C)` under `DpMode.repaired` is valid on `FrameClass.{w, u} C`. -/
theorem thm_soundness_repaired [DecidableEq Name] {C : Set FrameCond} {h : ℕ}
    {G : NestedSequent Name Var Con Rel} (d : Derivable C .repaired h G) :
    SeqValid.{u₁, u₂, u₃, u₄, w, u} C G := by
  rw [seqValid_iff]; intro M hM σ ι
  induction d generalizing σ ι with
  | ax w₀ sg fs φ _ hv hφ _ hneg =>
    by_contra hn; rw [Model.not_seqSatisfies_iff] at hn
    exact hn.2.2 w₀ sg fs φ.neg hv hneg ((M.satisfies_neg (ι w₀) σ φ).mpr (hn.2.2 w₀ sg fs φ hv hφ))
  | or w₀ φ ψ base _ hw heqv dprem ih =>
    by_contra hn; rw [M.seqSatisfies_nodeEqv σ ι heqv] at hn
    have hwn : base.WellNamed := by simpa using dprem.wellNamed
    obtain ⟨hbase, hor⟩ := not_seqSatisfies_of_addForm hwn hw hn
    rw [Model.satisfies_def, Model.satisfiesAux_or, ← Model.satisfies_def,
      ← Model.satisfies_def, not_or] at hor
    exact not_seqSatisfies_addForm (by simpa using hwn)
      (not_seqSatisfies_addForm hwn hbase hor.1) hor.2 (ih σ ι)
  | and w₀ φ ψ base _ hw heqv d₁ _ ih₁ ih₂ =>
    by_contra hn; rw [M.seqSatisfies_nodeEqv σ ι heqv] at hn
    have hwn : base.WellNamed := by simpa using d₁.wellNamed
    obtain ⟨hbase, hand⟩ := not_seqSatisfies_of_addForm hwn hw hn
    rw [Model.satisfies_def, Model.satisfiesAux_and, ← Model.satisfies_def,
      ← Model.satisfies_def] at hand
    by_cases hφ : M.Satisfies (ι w₀) σ φ
    · exact not_seqSatisfies_addForm hwn hbase (fun hψ ↦ hand ⟨hφ, hψ⟩) (ih₂ σ ι)
    · exact not_seqSatisfies_addForm hwn hbase hφ (ih₁ σ ι)
  | ex w₀ sg fs t ψ concl hv ht hex dprem ih =>
    by_contra hn; have hn' := (Model.not_seqSatisfies_iff M σ ι concl).mp hn
    have hnex := hn'.2.2 w₀ sg fs ψ.ex hv hex
    rw [Model.satisfies_def, Model.satisfiesAux_ex] at hnex
    have hnopen : ¬ M.Satisfies (ι w₀) σ (ψ.open0 t) := by
      rw [M.satisfies_open0]; exact fun hopen ↦ hnex ⟨_, hn'.2.1 w₀ sg fs t hv ht, hopen⟩
    exact not_seqSatisfies_addForm (by simpa using dprem.wellNamed) hn hnopen (ih σ ι)
  | all w₀ y ψ base concl hw heqv hy dprem ih =>
    classical
    by_contra hn; rw [heqv.freeVars_eq] at hy; rw [M.seqSatisfies_nodeEqv σ ι heqv] at hn
    have hwn : base.WellNamed := by simpa using dprem.wellNamed
    obtain ⟨hbase, hall⟩ := not_seqSatisfies_of_addForm hwn hw hn
    rw [Model.satisfies_def, Model.satisfiesAux_all] at hall
    push Not at hall; obtain ⟨o, ho, hno⟩ := hall
    let τ : Var → M.U := Function.update σ y o
    have hybase : y ∉ base.freeVars := fun h ↦ hy ((freeVars_addForm w₀ ψ.all base).1 h)
    have hyψ : y ∉ ψ.freeVars := by
      have hsub := (freeVars_addForm w₀ ψ.all base).2 hw
      rw [Formula.freeVars_all] at hsub; exact fun h ↦ hy (hsub h)
    have hopenτ : ¬ M.Satisfies (ι w₀) τ (ψ.open0 (.fvar y)) := by
      rw [M.satisfies_open0, M.evalTerm_fvar]; dsimp only [τ]; rw [Function.update_self]
      refine mt (M.satisfiesAux_congr_of_notMem (ι w₀) (Fin.cons o Fin.elim0) ψ fun x hx ↦ ?_).mpr
        hno
      exact (Function.update_of_ne (β := fun _ ↦ M.U) (fun h : x = y ↦ hyψ (h ▸ hx)) o σ).symm
    exact not_seqSatisfies_addForm (by simpa using hwn)
      (not_seqSatisfies_addTerm hwn (not_seqSatisfies_update_var hybase hbase)
        (by simpa [τ] using ho)) hopenτ (ih τ ι)
  | dia w₀ u₀ sg fs φ concl hv hdia _ hpath dprem ih =>
    by_contra hn
    have hrel : (ι w₀, ι u₀) ∈ M.R := by
      simpa [SetRel.letterRel_fwd] using lem_paths_imply_relation M hM σ ι hn hpath
    have hndia := ((Model.not_seqSatisfies_iff M σ ι concl).mp hn).2.2 w₀ sg fs φ.dia hv hdia
    rw [Model.satisfies_def, Model.satisfiesAux_dia] at hndia
    have hnφ : ¬ M.Satisfies (ι u₀) σ φ := by
      rw [Model.satisfies_def]; exact fun hφ ↦ hndia ⟨ι u₀, hrel, hφ⟩
    exact not_seqSatisfies_addForm (by simpa using dprem.wellNamed) hn hnφ (ih σ ι)
  | box w₀ u₀ φ base concl hw heqv hu _ ih =>
    classical
    by_contra hn; rw [M.seqSatisfies_nodeEqv σ ι heqv] at hn
    have hwn : base.WellNamed := (NestedSequent.wellNamed_addForm_iff _ _ _).mp
      (heqv.wellNamed_iff.mp (Derivable.box w₀ u₀ φ base concl hw heqv hu ‹_›).wellNamed)
    obtain ⟨hbase, hbox⟩ := not_seqSatisfies_of_addForm hwn hw hn
    rw [Model.satisfies_def, Model.satisfiesAux_box] at hbox
    push Not at hbox; obtain ⟨v, hwv, hnv⟩ := hbox
    let ι' : Name → M.W := Function.update ι u₀ v
    have hwv' : (ι' w₀, ι' (NestedSequent.node u₀ [] [φ] []).name) ∈ M.R := by
      rw [NestedSequent.name_node]
      simpa [ι', Function.update_of_ne (β := fun _ ↦ M.W) (fun h : w₀ = u₀ ↦ hu (h ▸ hw))] using hwv
    have hnH : ¬ M.SeqSatisfies σ ι' (.node u₀ [] [φ] []) :=
      not_seqSatisfies_singleton_node u₀ [φ] fun ψ hψ ↦ by
        rw [List.mem_singleton] at hψ; subst hψ; simpa [ι', Model.satisfies_def] using hnv
    exact not_seqSatisfies_addChild hw (not_seqSatisfies_update_name hu hbase) hwv' hnH (ih σ ι')
  | nidref _ _ _ _ dprem ih =>
    by_contra hn; exact not_seqSatisfies_addForm (by simpa using dprem.wellNamed)
      hn (by simp [Model.satisfies_def]) (ih σ ι)
  | idrep w₀ sg fs t s N concl hv hneq _ hN dprem ih =>
    by_contra hn; have hn' := (Model.not_seqSatisfies_iff M σ ι concl).mp hn
    have heq : M.evalTerm (ι w₀) σ t = M.evalTerm (ι w₀) σ s := by
      simpa [Model.satisfies_def] using hn'.2.2 w₀ sg fs (.neq (.free t) (.free s)) hv hneq
    have hnNs : ¬ M.Satisfies (ι w₀) σ (N.open0 s) := by
      have hnsat := hn'.2.2 w₀ sg fs (N.open0 t) hv hN
      rwa [M.satisfies_open0, heq, ← M.satisfies_open0] at hnsat
    exact not_seqSatisfies_addForm (by simpa using dprem.wellNamed) hn hnNs (ih σ ι)
  | drep w₀ sg fs t s concl hv ht hneq dprem ih =>
    by_contra hn; have hn' := (Model.not_seqSatisfies_iff M σ ι concl).mp hn
    have heq : M.evalTerm (ι w₀) σ t = M.evalTerm (ι w₀) σ s := by
      simpa [Model.satisfies_def] using hn'.2.2 w₀ sg fs (.neq (.free t) (.free s)) hv hneq
    exact not_seqSatisfies_addTerm (by simpa using dprem.wellNamed)
      hn (heq ▸ hn'.2.1 w₀ sg fs t hv ht) (ih σ ι)
  | idrig w₀ u₀ sg fs s t concl hv hneq hu _ dprem ih =>
    by_contra hn; have hn' := (Model.not_seqSatisfies_iff M σ ι concl).mp hn
    have hw := concl.fst_mem_names_of_mem_vertices hv
    have heqw : M.evalTerm (ι w₀) σ s = M.evalTerm (ι w₀) σ t := by
      simpa [Model.satisfies_def] using hn'.2.2 w₀ sg fs (.neq (.free s) (.free t)) hv hneq
    have hnsat_u : ¬ M.Satisfies (ι u₀) σ (.neq (.free s) (.free t)) := by
      simp [Model.satisfies_def, evalTerm_eq_of_edges_map_rel hn'.1 hu hw σ s,
        evalTerm_eq_of_edges_map_rel hn'.1 hu hw σ t, heqw]
    exact not_seqSatisfies_addForm (by simpa using dprem.wellNamed) hn hnsat_u (ih σ ι)
  | dp w₀ u₀ sg fs t concl _ hv ht hu _ hsc dprem ih =>
    by_contra hn; have hn' := (Model.not_seqSatisfies_iff M σ ι concl).mp hn
    have heqt := evalTerm_eq_of_edges_map_rel hn'.1 hu (concl.fst_mem_names_of_mem_vertices hv) σ t
    exact not_seqSatisfies_addTerm (by simpa using dprem.wellNamed) hn
      (heqt ▸ dpSideCond_domain_subset M hM hn hsc (hn'.2.1 w₀ sg fs t hv ht)) (ih σ ι)
  | d w₀ u₀ concl hser hw hu _ ih =>
    classical
    by_contra hn
    obtain ⟨v, hwv⟩ := ((Frame.satisfiesCond_serial M.toFrame).mp (mem_frameClass_iff.mp hM .serial
      hser)) (ι w₀)
    let ι' : Name → M.W := Function.update ι u₀ v
    have hwv' : (ι' w₀, ι' (NestedSequent.node u₀ [] [] [] : NestedSequent Name Var Con Rel).name) ∈
        M.R := by
      rw [NestedSequent.name_node]
      simpa [ι', Function.update_of_ne (β := fun _ ↦ M.W) (fun h : w₀ = u₀ ↦ hu (h ▸ hw))] using hwv
    exact not_seqSatisfies_addChild hw (not_seqSatisfies_update_name hu hn) hwv'
      (not_seqSatisfies_singleton_node u₀ [] (by simp)) (ih σ ι')
  | ne w₀ y concl hne _ hy dprem ih =>
    classical
    by_contra hn
    obtain ⟨o, ho⟩ := (Frame.isNonEmpty_iff M.toFrame).mp
      ((Frame.satisfiesCond_ne M.toFrame).mp (mem_frameClass_iff.mp hM .ne hne)) (ι w₀)
    let τ : Var → M.U := Function.update σ y o
    exact not_seqSatisfies_addTerm (by simpa using dprem.wellNamed)
      (not_seqSatisfies_update_var hy hn) (by simpa [τ] using ho) (ih τ ι)
  | cd w₀ t _ hcd _ dprem ih =>
    by_contra hn
    have hcl := (Frame.satisfiesCond_cd M.toFrame).mp (mem_frameClass_iff.mp hM .cd hcd)
    have htD : M.evalTerm (ι w₀) σ t ∈ M.D (ι w₀) := by
      rw [(Frame.isClassical_iff M.toFrame).mp hcl (ι w₀)]; exact Set.mem_univ _
    exact not_seqSatisfies_addTerm (by simpa using dprem.wellNamed) hn htD (ih σ ι)

/-- Unbounded soundness for `Provable` in the repaired calculus `DpMode.repaired`. -/
theorem provable_repaired_sound [DecidableEq Name] {C : Set FrameCond}
    {G : NestedSequent Name Var Con Rel} (hp : Provable C .repaired G) :
    SeqValid.{u₁, u₂, u₃, u₄, w, u} C G :=
  let ⟨_, d⟩ := (provable_iff C .repaired G).mp hp
  thm_soundness_repaired d

/-- Formula-level soundness corollary for `Provable C .repaired (.node w₀ [] [φ] [])`. -/
theorem validOnFrameClass_of_provable_repaired [DecidableEq Name] {C : Set FrameCond}
    (w₀ : Name) {φ : Formula Var Con Rel 0}
    (hp : Provable C .repaired (.node w₀ [] [φ] [])) :
    ValidOnFrameClass (FrameClass.{w, u} C) φ := by
  have hwn : (NestedSequent.node w₀ ([] : List (Term Var Con)) [φ] []).WellNamed := by
    rw [NestedSequent.wellNamed_iff]; simp
  have hvalid := (seqValid_iff_valid_fm C hwn).mp (provable_repaired_sound hp)
  have hfm : (NestedSequent.node w₀ ([] : List (Term Var Con)) [φ] []).fm = φ := by
    rw [NestedSequent.fm_node]; simp
  rwa [hfm] at hvalid

/-- Embedding from `DpMode.literal` into `DpMode.repaired` whenever `id ∈ C ↔ dd ∈ C` or
`S4 ∪ S(G)` does not collapse to `S5`. -/
theorem Derivable.repaired_of_literal [DecidableEq Name] {C : Set FrameCond}
    (hbal : (FrameCond.id ∈ C ↔ FrameCond.dd ∈ C) ∨
      (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] = s4.lang [.fwd])
    {h : ℕ} {G : NestedSequent Name Var Con Rel} (d : Derivable C .literal h G) :
    Derivable C .repaired h G := by
  induction d with
  | ax w₀ sg fs φ hwn hv hφ hlit hneg => exact .ax w₀ sg fs φ hwn hv hφ hlit hneg
  | or w₀ φ ψ base concl hw heqv _ ih => exact .or w₀ φ ψ base concl hw heqv ih
  | and w₀ φ ψ base concl hw heqv _ _ ih₁ ih₂ => exact .and w₀ φ ψ base concl hw heqv ih₁ ih₂
  | ex w₀ sg fs t ψ concl hv ht hex _ ih => exact .ex w₀ sg fs t ψ concl hv ht hex ih
  | all w₀ y ψ base concl hw heqv hy _ ih => exact .all w₀ y ψ base concl hw heqv hy ih
  | dia w₀ u₀ sg fs φ concl hv hdia hu hpath _ ih =>
    exact .dia w₀ u₀ sg fs φ concl hv hdia hu hpath ih
  | box w₀ u₀ φ base concl hw heqv hu _ ih => exact .box w₀ u₀ φ base concl hw heqv hu ih
  | nidref w₀ t concl hw _ ih => exact .nidref w₀ t concl hw ih
  | idrep w sg fs t s N G hv h1 h2 h3 _ ih => exact .idrep w sg fs t s N G hv h1 h2 h3 ih
  | drep w₀ sg fs t s concl hv ht hneq _ ih => exact .drep w₀ sg fs t s concl hv ht hneq ih
  | idrig w u sg fs s t G hv h1 hu h2 _ ih => exact .idrig w u sg fs s t G hv h1 hu h2 ih
  | dp w₀ u₀ sg fs t concl hdom hv ht hu hne hsc _ ih =>
    exact .dp w₀ u₀ sg fs t concl hdom hv ht hu hne (dpSideCond_repaired_of_literal hbal hsc) ih
  | d w₀ u₀ concl hser hw hu _ ih => exact .d w₀ u₀ concl hser hw hu ih
  | ne w₀ y concl hne hw hy _ ih => exact .ne w₀ y concl hne hw hy ih
  | cd w₀ t concl hcd hw _ ih => exact .cd w₀ t concl hcd hw ih

/-- Soundness of the literal Figure 4 calculus `DpMode.literal` whenever `id ∈ C ↔ dd ∈ C` or
`S4 ∪ S(G)` does not collapse to `S5`. -/
theorem thm_soundness_literal_of_balanced [DecidableEq Name] {C : Set FrameCond}
    (hbal : (FrameCond.id ∈ C ↔ FrameCond.dd ∈ C) ∨
      (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] = s4.lang [.fwd])
    {h : ℕ} {G : NestedSequent Name Var Con Rel} (d : Derivable C .literal h G) :
    SeqValid.{u₁, u₂, u₃, u₄, w, u} C G :=
  thm_soundness_repaired (d.repaired_of_literal hbal)

end

end SoundnessTheorems

section Erratum2

private abbrev e2c : Term Empty Unit := .con ()
private abbrev e2E : Formula Empty Unit (fun _ ↦ Empty) 0 := .existsPred e2c
private abbrev e2eq : Formula Empty Unit (fun _ ↦ Empty) 0 := .eq (.free e2c) (.free e2c)
private abbrev e2neq : Formula Empty Unit (fun _ ↦ Empty) 0 := .neq (.free e2c) (.free e2c)

private abbrev erratum2Fin2Model (D : Fin 2 → Set (Fin 1)) : Model.{0, 0} Unit (fun _ ↦ Empty) where
  W := Fin 2; w_nonempty := ⟨0⟩; R := {(0, 1), (1, 1)}; U := Fin 1; u_nonempty := ⟨0⟩; D := D
  predInterp _ _ P := Empty.elim P; constInterp _ _ := 0; constInterp_rigid _ _ := rfl

private theorem gpc11_on_fin2_rel :
    ({(0, 1), (1, 1)} : SetRel (Fin 2) (Fin 2)).GpcSatisfied (FrameCond.gpcWord 1 1) := by
  rw [gpcSatisfied_gpcWord_iff]; intro a b c hab hac
  simp only [relPow_succ, relPow_zero, SetRel.comp_id, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq] at hab hac
  rcases hab with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hac with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

private theorem erratum2IdFrame_mem :
    (erratum2Fin2Model fun w₀ ↦ if w₀ = 0 then ∅ else Set.univ).toFrame ∈
      FrameClass {FrameCond.id, FrameCond.gpc 1 1} := by
  rw [mem_frameClass_iff]; rintro c (rfl | rfl)
  · rw [Frame.satisfiesCond_id, Frame.isIncreasing_iff]
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx <;> simp_all
  · rw [Frame.satisfiesCond_gpc]; exact gpc11_on_fin2_rel

private theorem erratum2DdFrame_mem :
    (erratum2Fin2Model fun w₀ ↦ if w₀ = 0 then Set.univ else ∅).toFrame ∈
      FrameClass {FrameCond.dd, FrameCond.gpc 1 1} := by
  rw [mem_frameClass_iff]; rintro c (rfl | rfl)
  · rw [Frame.satisfiesCond_dd, Frame.isDecreasing_iff]
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x hx <;> simp_all
  · rw [Frame.satisfiesCond_gpc]; exact gpc11_on_fin2_rel

private theorem bwd_mem_s4_union_gpc11_fwd {C : Set FrameCond} (h11 : FrameCond.gpc 1 1 ∈ C) :
    [.bwd] ∈ (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] := by
  rw [SetRel.PathGrammar.mem_lang_iff]
  have hs1 : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).Step [.fwd] [.bwd, .fwd] :=
    SetRel.PathGrammar.Step.mono Set.subset_union_right
      (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.bwd, .fwd]⟩)
        (SetRel.PathGrammar.mem_ofGpcSet_iff.mpr ⟨[.bwd, .fwd],
          mem_gpcSet_iff.mpr ⟨1, 1, h11, by rw [FrameCond.gpcWord_def]; rfl⟩, Or.inl rfl⟩))
  exact (Relation.ReflTransGen.single hs1).tail ⟨[.bwd], [], ⟨.fwd, []⟩, Or.inl (by simp), rfl, rfl⟩

private theorem erratum2_ex_nidref_ax (C : Set FrameCond) (w : ℕ)
    {G1 : NestedSequent ℕ Empty Unit (fun _ ↦ Empty)} (hwn : G1.WellNamed)
    (hv : (w, [e2c], [e2E]) ∈ G1.vertices) : Derivable C .literal 2 G1 := by
  let G2 := G1.addForm w e2eq
  have hwn2 : G2.WellNamed := (NestedSequent.wellNamed_addForm_iff _ _ _).mpr hwn
  have hv2 : (w, [e2c], [e2eq, e2E]) ∈ G2.vertices := by
    dsimp only [G2]; rw [NestedSequent.addForm_def, G1.mem_vertices_mapLocal_iff _ hwn]
    exact Or.inr ⟨rfl, [e2c], [e2E], hv, rfl, rfl⟩
  have hv3 : (w, [e2c], [e2neq, e2eq, e2E]) ∈ (G2.addForm w e2neq).vertices := by
    rw [NestedSequent.addForm_def, G2.mem_vertices_mapLocal_iff _ hwn2]
    exact Or.inr ⟨rfl, [e2c], [e2eq, e2E], hv2, rfl, rfl⟩
  have hax : Derivable C .literal 0 (G2.addForm w e2neq) :=
    .ax w [e2c] [e2neq, e2eq, e2E] e2eq ((NestedSequent.wellNamed_addForm_iff _ _ _).mpr hwn2)
      hv3 (by simp) (by simp [e2eq]) (by simp [e2eq, e2neq])
  have hopen : ((Formula.eq (.bvar 0) (.free e2c)).open0 e2c :
      Formula Empty Unit (fun _ ↦ Empty) 0) = e2eq := by simp [Formula.openAt_eq, e2eq]
  have hEx : (Formula.eq (.bvar 0) (.free e2c)).ex = e2E := by
    dsimp only [e2E]; rw [Formula.existsPred_def]
  exact .ex w [e2c] [e2E] e2c (.eq (.bvar 0) (.free e2c)) G1 hv (by simp) (by simp [hEx])
    (hopen ▸ .nidref w e2c G2 (G2.fst_mem_names_of_mem_vertices hv2) hax)

private theorem not_seqSatisfies_erratum2 (D : Fin 2 → Set (Fin 1))
    (sg0 sg1 : List (Term Empty Unit)) (fs0 fs1 : List (Formula Empty Unit (fun _ ↦ Empty) 0))
    (hsg0 : ∀ t ∈ sg0, (0 : Fin 1) ∈ D 0) (hsg1 : ∀ t ∈ sg1, (0 : Fin 1) ∈ D 1)
    (hfs0 : ∀ φ ∈ fs0, ¬ (erratum2Fin2Model D).Satisfies 0 Empty.elim φ)
    (hfs1 : ∀ φ ∈ fs1, ¬ (erratum2Fin2Model D).Satisfies 1 Empty.elim φ) :
    ¬ (erratum2Fin2Model D).SeqSatisfies Empty.elim (fun n : ℕ ↦ if n = 0 then 0 else 1)
      (.node 0 sg0 fs0 [.node 1 sg1 fs1 []]) := by
  have heval : ∀ w (t : Term Empty Unit), (erratum2Fin2Model D).evalTerm w Empty.elim t = 0 := by
    intro w t; cases t with | fvar e => exact Empty.elim e | con _ => simp [erratum2Fin2Model]
  have hv_cases : ∀ {a sg fs},
      (a, sg, fs) ∈ (NestedSequent.node 0 sg0 fs0 [.node 1 sg1 fs1 []]).vertices →
      (a = 0 ∧ sg = sg0 ∧ fs = fs0) ∨ (a = 1 ∧ sg = sg1 ∧ fs = fs1) := by
    intro a sg fs hv; rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hvH⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at hH; subst hH
      rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hvH
      rcases hvH with ⟨rfl, rfl, rfl⟩ | ⟨_, hK, _⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · simp at hK
  rw [Model.not_seqSatisfies_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab; rw [NestedSequent.mem_edges_node] at hab
    rcases hab with ⟨rfl, H, hH, rfl⟩ | ⟨H, hH, habH⟩ <;> rw [List.mem_singleton] at hH <;> subst hH
    · simp [erratum2Fin2Model]
    · simp at habH
  · intro a sg fs t hv ht
    rcases hv_cases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte, heval]; exact hsg0 t ht
    · simp only [one_ne_zero, ↓reduceIte, heval]; exact hsg1 t ht
  · intro a sg fs φ hv hφ
    rcases hv_cases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp only [↓reduceIte]; exact hfs0 φ hφ
    · simp only [one_ne_zero, ↓reduceIte]; exact hfs1 φ hφ

public section

/-- Non-vacuity witness for `{FrameCond.id, FrameCond.gpc 1 1}`: there exists a frame with
nontrivial world carrier satisfying increasing domains (`id`) and Euclideanity (`gpc 1 1`). -/
theorem exists_nontrivial_frame_id_gpc11 :
    ∃ F : Frame.{0, 0}, Nontrivial F.W ∧ F ∈ FrameClass {FrameCond.id, FrameCond.gpc 1 1} :=
  ⟨(erratum2Fin2Model fun w₀ ↦ if w₀ = 0 then ∅ else Set.univ).toFrame, inferInstance,
    erratum2IdFrame_mem⟩

/-- Non-vacuity witness for `{FrameCond.dd, FrameCond.gpc 1 1}`: there exists a frame with
nontrivial world carrier satisfying decreasing domains (`dd`) and Euclideanity (`gpc 1 1`). -/
theorem exists_nontrivial_frame_dd_gpc11 :
    ∃ F : Frame.{0, 0}, Nontrivial F.W ∧ F ∈ FrameClass {FrameCond.dd, FrameCond.gpc 1 1} :=
  ⟨(erratum2Fin2Model fun w₀ ↦ if w₀ = 0 then Set.univ else ∅).toFrame, inferInstance,
    erratum2DdFrame_mem⟩

/-- Erratum 2 (`fig:side-conditions`, `body-nested-systems2.tex:248-252, 468`): in
`NQ°.K({id, gpc 1 1})` under `DpMode.literal`, `[E(a)]₀, [a]₁` is well-named and derivable at
height `3`, yet invalid on `FrameClass {id, gpc 1 1}`. -/
theorem erratum2_literal_unsound_id :
    let C : Set FrameCond := {.id, .gpc 1 1}
    let G : NestedSequent ℕ Empty Unit (fun _ ↦ Empty) :=
      .node 0 [] [.existsPred (.con ())] [.node 1 [.con ()] [] []]
    G.WellNamed ∧ Derivable C .literal 3 G ∧ ¬ SeqValid.{0, 0, 0, 0, 0, 0} C G := by
  intro C G
  have hwn : G.WellNamed := by rw [NestedSequent.wellNamed_iff]; simp [G]
  have hside : dpSideCond C .literal G 1 0 := by
    rw [dpSideCond_id_literal (Or.inl rfl) (by simp [C]), NestedSequent.propPathLang_def]
    refine ⟨[.bwd], bwd_mem_s4_union_gpc11_fwd (Or.inr rfl), ?_⟩
    rw [G.propPath_singleton_iff, SetRel.letterRel_bwd, SetRel.mem_inv,
      NestedSequent.mem_edges_node]
    exact Or.inl ⟨rfl, .node 1 [e2c] [] [], List.mem_cons_self, by rw [NestedSequent.name_node]⟩
  have hdp : Derivable C .literal 3 G :=
    .dp 1 0 [e2c] [] e2c G (Or.inl (Or.inl rfl)) (by simp [G, e2c]) (by simp) (by simp [G])
      (by decide) hside (erratum2_ex_nidref_ax C 0
        ((NestedSequent.wellNamed_addTerm_iff 0 e2c G).mpr hwn) (by
          rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_node_self,
            NestedSequent.mem_vertices_node]; exact Or.inl rfl))
  have hnval : ¬ SeqValid.{0, 0, 0, 0, 0, 0} C G := fun hval ↦
    not_seqSatisfies_erratum2 (fun w₀ ↦ if w₀ = 0 then ∅ else Set.univ) [] [e2c] [e2E] []
      (by simp) (by simp) (by simp [e2E, Model.satisfies_existsPred_iff, erratum2Fin2Model])
      (by simp) ((seqValid_iff C G).mp hval _ erratum2IdFrame_mem Empty.elim _)
  exact ⟨hwn, hdp, hnval⟩

/-- Erratum 2 dual (`fig:side-conditions`, `body-nested-systems2.tex:248-252, 468`): in
`NQ°.K({dd, gpc 1 1})` under `DpMode.literal`, `[a]₀, [E(a)]₁` is well-named and derivable at
height `3`, yet invalid on `FrameClass {dd, gpc 1 1}`. -/
theorem erratum2_literal_unsound_dd :
    let C : Set FrameCond := {.dd, .gpc 1 1}
    let G : NestedSequent ℕ Empty Unit (fun _ ↦ Empty) :=
      .node 0 [.con ()] [] [.node 1 [] [.existsPred (.con ())] []]
    G.WellNamed ∧ Derivable C .literal 3 G ∧ ¬ SeqValid.{0, 0, 0, 0, 0, 0} C G := by
  intro C G
  have hwn : G.WellNamed := by rw [NestedSequent.wellNamed_iff]; simp [G]
  have hside : dpSideCond C .literal G 0 1 := by
    rw [dpSideCond_dd_literal (by simp [C]) (Or.inl rfl), NestedSequent.propPathLang_def]
    refine ⟨[.fwd], ?_, ?_⟩
    · have hcon : SetRel.PathWord.converse [.bwd] = [.fwd] := by
        simp [SetRel.PathWord.converse_def]
      rw [SetRel.PathGrammar.mem_lang_iff]
      simpa [hcon, SetRel.PathWord.converse_singleton] using
        (SetRel.PathGrammar.mem_lang_iff.mp (bwd_mem_s4_union_gpc11_fwd (Or.inr rfl))).converse
          (s4_union_ofGpcSet_isSymm C)
    · rw [G.propPath_singleton_iff, SetRel.letterRel_fwd, NestedSequent.mem_edges_node]
      exact Or.inl ⟨rfl, .node 1 [] [e2E] [], List.mem_cons_self, by rw [NestedSequent.name_node]⟩
  have hdp : Derivable C .literal 3 G :=
    .dp 0 1 [e2c] [] e2c G (Or.inr (Or.inl rfl)) (by simp [G, e2c]) (by simp) (by simp [G])
      (by decide) hside (erratum2_ex_nidref_ax C 1
        ((NestedSequent.wellNamed_addTerm_iff 1 e2c G).mpr hwn) (by
          rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_node_ne (by decide : (0 : ℕ) ≠ 1),
            NestedSequent.mem_vertices_node]
          refine Or.inr ⟨.node 1 [e2c] [e2E] [], List.mem_map.mpr ⟨_, List.mem_cons_self, ?_⟩, ?_⟩
          · rw [NestedSequent.mapLocal_node_self]
          · rw [NestedSequent.mem_vertices_node]; exact Or.inl rfl))
  have hnval : ¬ SeqValid.{0, 0, 0, 0, 0, 0} C G := fun hval ↦
    not_seqSatisfies_erratum2 (fun w₀ ↦ if w₀ = 0 then Set.univ else ∅) [e2c] [] [] [e2E]
      (by simp) (by simp) (by simp)
      (by simp [e2E, Model.satisfies_existsPred_iff, erratum2Fin2Model])
      ((seqValid_iff C G).mp hval _ erratum2DdFrame_mem Empty.elim _)
  exact ⟨hwn, hdp, hnval⟩

end

end Erratum2

end Papers.arxiv_2604_18403
