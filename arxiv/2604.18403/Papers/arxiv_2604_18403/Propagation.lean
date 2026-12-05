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

public import Papers.arxiv_2604_18403.NodeEqv

/-!
# Propagation Graphs and Propagation Paths

Formalization of generalized path condition sets `gpcSet`, sequential Kleene-star path languages
`kleeneFwd` / `kleeneBwd`, propagation graphs `def:propagation-graph`, propagation paths
`def:propagation-path`, `lem:reversing-paths`, and Example 3.1 (`ex:propagation-graph-path`) from
Section 3.1 (`body-nested-systems2.tex:282-326`) of `arXiv:2604.18403v1`.

## Main declarations

- `Papers.arxiv_2604_18403.gpcSet`, `kleeneFwd`, `kleeneBwd`: generalized path condition sets
  and Kleene-star sequential languages used in repaired domain propagation.
- `Papers.arxiv_2604_18403.NestedSequent.PropPath`, `PropPathLang`: propagation paths in
  `PG(G)` (`def:propagation-graph`, `def:propagation-path`).
- `Papers.arxiv_2604_18403.lem_reversing_paths`: Lemma 3.3 path reversal equivalence.
- `Papers.arxiv_2604_18403.ex_propagation_graph_path`: Example 3.1 propagation graph example.

## Source correspondence

- `body-nested-systems2.tex:282-326` (`def:propagation-graph`, `def:propagation-path`,
  `lem:reversing-paths`, `ex:propagation-graph-path`): `PropPath`, `PropPathLang`,
  `lem_reversing_paths`, `ex_propagation_graph_path`.

## Formalization Notes

None in propagation graphs and path reversal; `kleeneFwd` and `kleeneBwd` provide the repaired
domain-propagation languages for Erratum 2.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄ w u

section GpcAndKleeneLanguages

public section

/-- Set of generalized path condition words extracted from a frame condition set `C`. -/
def gpcSet (C : Set FrameCond) : Set SetRel.PathWord :=
  {α | ∃ n k : ℕ, FrameCond.gpc n k ∈ C ∧ α = FrameCond.gpcWord n k}

@[simp] theorem mem_gpcSet_iff {C : Set FrameCond} {α : SetRel.PathWord} :
    α ∈ gpcSet C ↔ ∃ n k : ℕ, FrameCond.gpc n k ∈ C ∧ α = FrameCond.gpcWord n k := by
  conv_lhs => unfold gpcSet
  rfl

/-- Every frame in `FrameClass C` satisfies `SetRel.IsGpcFrame (gpcSet C)`. -/
theorem Frame.isGpcFrame_gpcSet {C : Set FrameCond} {F : Frame.{w, u}}
    (hF : F ∈ FrameClass.{w, u} C) : F.R.IsGpcFrame (gpcSet C) := by
  rw [SetRel.isGpcFrame_iff]
  intro α hα
  obtain ⟨n, k, hnk, rfl⟩ := mem_gpcSet_iff.mp hα
  exact (Frame.satisfiesCond_gpc F n k).mp (mem_frameClass_iff.mp hF (.gpc n k) hnk)

/-- Kleene star of `L_{S(G)}(R)` for repaired increasing-domain propagation. -/
def kleeneFwd (C : Set FrameCond) : Set SetRel.PathWord :=
  {s | ∃ ws : List SetRel.PathWord,
    (∀ p ∈ ws, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) ∧ s = ws.flatten}

/-- Kleene star of `L_{S(G)}(R̄)` for repaired decreasing-domain propagation. -/
def kleeneBwd (C : Set FrameCond) : Set SetRel.PathWord :=
  {s | ∃ ws : List SetRel.PathWord,
    (∀ p ∈ ws, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) ∧ s = ws.flatten}

@[simp] theorem mem_kleeneFwd_iff {C : Set FrameCond} {s : SetRel.PathWord} :
    s ∈ kleeneFwd C ↔ ∃ ws : List SetRel.PathWord,
      (∀ p ∈ ws, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) ∧ s = ws.flatten := by
  conv_lhs => unfold kleeneFwd
  rfl

@[simp] theorem mem_kleeneBwd_iff {C : Set FrameCond} {s : SetRel.PathWord} :
    s ∈ kleeneBwd C ↔ ∃ ws : List SetRel.PathWord,
      (∀ p ∈ ws, p ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) ∧ s = ws.flatten := by
  conv_lhs => unfold kleeneBwd
  rfl

theorem fwd_mem_ofGpcSet_lang (C : Set FrameCond) :
    [.fwd] ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] :=
  SetRel.PathGrammar.self_mem_lang _ _

theorem bwd_mem_ofGpcSet_lang (C : Set FrameCond) :
    [.bwd] ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd] :=
  SetRel.PathGrammar.self_mem_lang _ _

theorem ofGpcSet_lang_fwd_subset_kleeneFwd (C : Set FrameCond) :
    (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] ⊆ kleeneFwd C :=
  fun s hs ↦ ⟨[s], fun p hp ↦ (List.mem_singleton.mp hp) ▸ hs, by simp⟩

theorem ofGpcSet_lang_bwd_subset_kleeneBwd (C : Set FrameCond) :
    (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd] ⊆ kleeneBwd C :=
  fun s hs ↦ ⟨[s], fun p hp ↦ (List.mem_singleton.mp hp) ▸ hs, by simp⟩

theorem kleeneFwd_subset_s4_union_ofGpcSet (C : Set FrameCond) :
    kleeneFwd C ⊆ (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] := by
  rintro s ⟨ws, hws, rfl⟩
  rw [SetRel.PathGrammar.mem_lang_iff]
  induction ws with
  | nil =>
    simpa using (derives_s4_replicate .fwd 0).mono Set.subset_union_left
  | cons p rest ih =>
    have hp : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.fwd] p :=
      (SetRel.PathGrammar.mem_lang_iff.mp (hws p List.mem_cons_self)).mono Set.subset_union_right
    have hrest := ih fun q hq ↦ hws q (List.mem_cons_of_mem p hq)
    have hdup : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.fwd] [.fwd, .fwd] :=
      Relation.ReflTransGen.single (SetRel.PathGrammar.Step.mono Set.subset_union_left
        (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.fwd, .fwd]⟩) (by simp)))
    exact Relation.ReflTransGen.trans hdup (SetRel.PathGrammar.Derives.append hp hrest)

theorem kleeneBwd_subset_s4_union_ofGpcSet (C : Set FrameCond) :
    kleeneBwd C ⊆ (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd] := by
  rintro s ⟨ws, hws, rfl⟩
  rw [SetRel.PathGrammar.mem_lang_iff]
  induction ws with
  | nil =>
    simpa using (derives_s4_replicate .bwd 0).mono Set.subset_union_left
  | cons p rest ih =>
    have hp : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.bwd] p :=
      (SetRel.PathGrammar.mem_lang_iff.mp (hws p List.mem_cons_self)).mono Set.subset_union_right
    have hrest := ih fun q hq ↦ hws q (List.mem_cons_of_mem p hq)
    have hdup : (s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).Derives [.bwd] [.bwd, .bwd] :=
      Relation.ReflTransGen.single (SetRel.PathGrammar.Step.mono Set.subset_union_left
        (SetRel.PathGrammar.step_of_mem (r := ⟨.bwd, [.bwd, .bwd]⟩) (by simp)))
    exact Relation.ReflTransGen.trans hdup (SetRel.PathGrammar.Derives.append hp hrest)

end

end GpcAndKleeneLanguages

section PropagationPaths

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Directed propagation path `PG(G) ⊨ u ~>^s w` along word `s` (`def:propagation-path`). -/
def NestedSequent.PropPath (G : NestedSequent Name Var Con Rel)
    (u : Name) (s : SetRel.PathWord) (w : Name) : Prop :=
  u ∈ G.names ∧ w ∈ G.names ∧ (u, w) ∈ G.edges.wordRel s

/-- Language propagation path `PG(G) ⊨ u ~>^L w` (`def:propagation-path`). -/
def NestedSequent.PropPathLang (G : NestedSequent Name Var Con Rel)
    (u : Name) (L : Set SetRel.PathWord) (w : Name) : Prop :=
  ∃ s ∈ L, G.PropPath u s w

theorem NestedSequent.propPath_def (G : NestedSequent Name Var Con Rel)
    (u : Name) (s : SetRel.PathWord) (w : Name) :
    G.PropPath u s w = (u ∈ G.names ∧ w ∈ G.names ∧ (u, w) ∈ G.edges.wordRel s) := by
  conv_lhs => unfold NestedSequent.PropPath

theorem NestedSequent.propPathLang_def (G : NestedSequent Name Var Con Rel)
    (u : Name) (L : Set SetRel.PathWord) (w : Name) :
    G.PropPathLang u L w = ∃ s ∈ L, G.PropPath u s w := by
  conv_lhs => unfold NestedSequent.PropPathLang

theorem NestedSequent.PropPath.mem_names {G : NestedSequent Name Var Con Rel}
    {u w : Name} {s : SetRel.PathWord} (h : G.PropPath u s w) :
    u ∈ G.names ∧ w ∈ G.names :=
  ⟨h.1, h.2.1⟩

private theorem edges_letterRel_mem_names {G : NestedSequent Name Var Con Rel}
    {u v : Name} {q : SetRel.PathLetter} (h : (u, v) ∈ G.edges.letterRel q) :
    u ∈ G.names ∧ v ∈ G.names := by
  cases q
  · rw [SetRel.letterRel_fwd] at h
    exact G.mem_names_of_mem_edges h
  · rw [SetRel.letterRel_bwd] at h
    exact ⟨(G.mem_names_of_mem_edges h).2, (G.mem_names_of_mem_edges h).1⟩

private theorem edges_wordRel_mem_names {G : NestedSequent Name Var Con Rel} :
    ∀ {s : SetRel.PathWord} {u v : Name},
      (u, v) ∈ G.edges.wordRel s → u ∈ G.names → v ∈ G.names
  | [], u, v, huv, hu => by
    rw [SetRel.wordRel_nil] at huv
    change u = v at huv
    exact huv ▸ hu
  | q :: rest, u, v, huv, _ => by
    rw [SetRel.wordRel_cons] at huv
    obtain ⟨x, hux, hxv⟩ := huv
    exact edges_wordRel_mem_names hxv (edges_letterRel_mem_names hux).2

@[simp] theorem NestedSequent.propPath_nil_iff (G : NestedSequent Name Var Con Rel)
    (u w : Name) : G.PropPath u [] w ↔ u ∈ G.names ∧ u = w := by
  rw [propPath_def, SetRel.wordRel_nil]
  change u ∈ G.names ∧ w ∈ G.names ∧ u = w ↔ u ∈ G.names ∧ u = w
  exact ⟨fun ⟨hu, _, heq⟩ ↦ ⟨hu, heq⟩, fun ⟨hu, heq⟩ ↦ ⟨hu, heq ▸ hu, heq⟩⟩

theorem NestedSequent.propPath_singleton_iff (G : NestedSequent Name Var Con Rel)
    (u w : Name) (q : SetRel.PathLetter) :
    G.PropPath u [q] w ↔ (u, w) ∈ G.edges.letterRel q := by
  rw [propPath_def, SetRel.wordRel_singleton]
  exact ⟨fun h ↦ h.2.2, fun h ↦
    ⟨(edges_letterRel_mem_names h).1, (edges_letterRel_mem_names h).2, h⟩⟩

theorem NestedSequent.propPath_append_iff (G : NestedSequent Name Var Con Rel)
    (u w : Name) (s₁ s₂ : SetRel.PathWord) :
    G.PropPath u (s₁ ++ s₂) w ↔ ∃ v, G.PropPath u s₁ v ∧ G.PropPath v s₂ w := by
  simp only [propPath_def, SetRel.wordRel_append]
  constructor
  · rintro ⟨hu, hw, v, huv, hvw⟩
    exact ⟨v, ⟨hu, edges_wordRel_mem_names huv hu, huv⟩,
      ⟨edges_wordRel_mem_names huv hu, hw, hvw⟩⟩
  · rintro ⟨v, ⟨hu, _, huv⟩, ⟨_, hw, hvw⟩⟩
    exact ⟨hu, hw, v, huv, hvw⟩

theorem NestedSequent.propPath_converse_iff (G : NestedSequent Name Var Con Rel)
    (u w : Name) (s : SetRel.PathWord) :
    G.PropPath u s w ↔ G.PropPath w s.converse u := by
  simp only [propPath_def, SetRel.wordRel_converse]
  exact ⟨fun ⟨hu, hw, h⟩ ↦ ⟨hw, hu, h⟩, fun ⟨hw, hu, h⟩ ↦ ⟨hu, hw, h⟩⟩

theorem NestedSequent.propPath_mono {G₁ G₂ : NestedSequent Name Var Con Rel}
    (hnames : ∀ z ∈ G₁.names, z ∈ G₂.names) (hedges : G₁.edges ⊆ G₂.edges)
    {u w : Name} {s : SetRel.PathWord} (h : G₁.PropPath u s w) : G₂.PropPath u s w :=
  ⟨hnames u h.1, hnames w h.2.1, SetRel.wordRel_mono hedges s h.2.2⟩

theorem NestedSequent.propPathLang_mono {G₁ G₂ : NestedSequent Name Var Con Rel}
    (hnames : ∀ z ∈ G₁.names, z ∈ G₂.names) (hedges : G₁.edges ⊆ G₂.edges)
    {u w : Name} {L : Set SetRel.PathWord} (h : G₁.PropPathLang u L w) :
    G₂.PropPathLang u L w :=
  let ⟨s, hs, hp⟩ := h
  ⟨s, hs, propPath_mono hnames hedges hp⟩

theorem NestedSequent.propPath_nodeEqv {G₁ G₂ : NestedSequent Name Var Con Rel}
    (h : NodeEqv G₁ G₂) (u w : Name) (s : SetRel.PathWord) :
    G₁.PropPath u s w ↔ G₂.PropPath u s w := by
  simp only [propPath_def, h.names_perm.mem_iff, h.edges_eq]

theorem NestedSequent.propPathLang_nodeEqv {G₁ G₂ : NestedSequent Name Var Con Rel}
    (h : NodeEqv G₁ G₂) (u w : Name) (L : Set SetRel.PathWord) :
    G₁.PropPathLang u L w ↔ G₂.PropPathLang u L w :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ propPath_nodeEqv h u w _

theorem NestedSequent.propPath_mapLocal [DecidableEq Name] (v : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) (u w : Name) (s : SetRel.PathWord) :
    (G.mapLocal v f).PropPath u s w ↔ G.PropPath u s w := by
  simp only [propPath_def, names_mapLocal, edges_mapLocal]

theorem NestedSequent.propPathLang_mapLocal [DecidableEq Name] (v : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) (u w : Name) (L : Set SetRel.PathWord) :
    (G.mapLocal v f).PropPathLang u L w ↔ G.PropPathLang u L w :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ propPath_mapLocal v f G u w _

theorem NestedSequent.propPath_subst (x : Var) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) (u w : Name) (s : SetRel.PathWord) :
    (G.subst x t).PropPath u s w ↔ G.PropPath u s w := by
  simp only [propPath_def, names_subst, edges_subst]

theorem NestedSequent.propPathLang_subst (x : Var) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) (u w : Name) (L : Set SetRel.PathWord) :
    (G.subst x t).PropPathLang u L w ↔ G.PropPathLang u L w :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦ propPath_subst x t G u w _

theorem NestedSequent.propPath_addChild [DecidableEq Name] (v : Name)
    {G H : NestedSequent Name Var Con Rel} (hv : v ∈ G.names)
    {u w : Name} {s : SetRel.PathWord} (hp : G.PropPath u s w) :
    (G.addChild v H).PropPath u s w := by
  refine propPath_mono (fun z hz ↦ (NestedSequent.mem_names_addChild v H G).mpr (Or.inl hz))
    ?_ hp
  rw [NestedSequent.edges_addChild hv]
  exact fun _ h ↦ Set.mem_insert_of_mem _ (Or.inl h)

theorem NestedSequent.propPath_renameName (g : Name → Name)
    {G : NestedSequent Name Var Con Rel} {u w : Name} {s : SetRel.PathWord}
    (hp : G.PropPath u s w) : (G.renameName g).PropPath (g u) s (g w) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [G.names_renameName]; exact List.mem_map_of_mem hp.1
  · rw [G.names_renameName]; exact List.mem_map_of_mem hp.2.1
  · have hstep : ∀ q : SetRel.PathLetter,
        ∀ {a b}, (a, b) ∈ G.edges.letterRel q →
          (g a, g b) ∈ (G.renameName g).edges.letterRel q := by
      intro q a b hab
      cases q
      · rw [SetRel.letterRel_fwd] at hab ⊢
        rw [G.edges_renameName]
        exact ⟨(a, b), hab, rfl⟩
      · rw [SetRel.letterRel_bwd] at hab ⊢
        rw [G.edges_renameName]
        exact ⟨(b, a), hab, rfl⟩
    have hword : ∀ s' : SetRel.PathWord, ∀ {a b},
        (a, b) ∈ G.edges.wordRel s' → (g a, g b) ∈ (G.renameName g).edges.wordRel s' := by
      intro s'
      induction s' with
      | nil =>
        intro a b hab
        rw [SetRel.wordRel_nil] at hab ⊢
        change a = b at hab
        change g a = g b
        exact congrArg g hab
      | cons q rest ih =>
        intro a b hab
        rw [SetRel.wordRel_cons] at hab ⊢
        obtain ⟨mid, ham, hmb⟩ := hab
        exact ⟨g mid, hstep q ham, ih hmb⟩
    exact hword s hp.2.2

/-- Lemma 3.3 (`lem:reversing-paths`): reversing propagation paths in `PG(S)`. -/
theorem lem_reversing_paths (G : Set SetRel.PathWord) (S : NestedSequent Name Var Con Rel)
    (q : SetRel.PathLetter) (u w : Name) :
    S.PropPathLang u ((SetRel.PathGrammar.ofGpcSet G).lang [q]) w ↔
      S.PropPathLang w ((SetRel.PathGrammar.ofGpcSet G).lang [q.inv]) u := by
  constructor
  · rintro ⟨s, hs, hpath⟩
    exact ⟨s.converse, (mem_ofGpcSet_lang_converse_iff G q s).mp hs,
      (S.propPath_converse_iff u w s).mp hpath⟩
  · rintro ⟨s, hs, hpath⟩
    refine ⟨s.converse, (mem_ofGpcSet_lang_converse_iff G q s.converse).mpr ?_,
      (S.propPath_converse_iff w u s).mp hpath⟩
    simpa [SetRel.PathWord.converse_converse, SetRel.PathLetter.inv_inv] using hs

/-- Example 3.1 (`ex:propagation-graph-path`, `body-nested-systems2.tex:316-326`):
for `S = x, y, ψ, [∃ x P(x), P(y)]_v, [a, ◇(φ ∨ ψ), φ ∨ ψ]_u`, under Euclideanity
`gpc 1 1 ∈ C`, `PG(S) ⊨ u ~>^{bwd · fwd} u` witnesses `u ~>^{L_{S(G)}(R)} u`. -/
theorem ex_propagation_graph_path {Var Con : Type*} {Rel : ℕ → Type*}
    (x y : Var) (a : Con) (P : Rel 1) (φ ψ : Formula Var Con Rel 0) (C : Set FrameCond)
    (h11 : FrameCond.gpc 1 1 ∈ C) :
    let ex1 : Formula Var Con Rel 0 :=
      .ex (.pred P (fun _ ↦ .bvar 0))
    let py : Formula Var Con Rel 0 :=
      .pred P (fun _ ↦ .free (.fvar y))
    let childV : NestedSequent ℕ Var Con Rel :=
      .node 1 [] [ex1, py] []
    let childU : NestedSequent ℕ Var Con Rel :=
      .node 2 [.con a] [(φ.or ψ).dia, φ.or ψ] []
    let S : NestedSequent ℕ Var Con Rel :=
      .node 0 [.fvar x, .fvar y] [ψ] [childV, childU]
    S.WellNamed ∧ S.PropPath 2 [.bwd, .fwd] 2 ∧
      S.PropPathLang 2 ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) 2 := by
  intro ex1 py childV childU S
  have hwn : S.WellNamed := by
    rw [NestedSequent.wellNamed_iff]
    simp [S, childV, childU]
  have h02 : (0, 2) ∈ S.edges := by
    rw [NestedSequent.mem_edges_node]
    exact Or.inl ⟨rfl, childU, List.mem_cons_of_mem _ List.mem_cons_self, by simp [childU]⟩
  have hpath : S.PropPath 2 [.bwd, .fwd] 2 := by
    rw [S.propPath_def, SetRel.wordRel_cons, SetRel.wordRel_singleton, SetRel.letterRel_bwd,
      SetRel.letterRel_fwd]
    have h2 : 2 ∈ S.names := by simp [S, childU]
    exact ⟨h2, h2, 0, h02, h02⟩
  have hlang : [.bwd, .fwd] ∈ (SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd] := by
    rw [SetRel.PathGrammar.mem_lang_iff]
    refine Relation.ReflTransGen.single
      (SetRel.PathGrammar.step_of_mem (r := ⟨.fwd, [.bwd, .fwd]⟩) ?_)
    rw [SetRel.PathGrammar.mem_ofGpcSet_iff]
    refine ⟨FrameCond.gpcWord 1 1, mem_gpcSet_iff.mpr ⟨1, 1, h11, rfl⟩, ?_⟩
    rw [SetRel.PathGrammar.mem_gpc_iff]
    left
    simp [FrameCond.gpcWord_def]
  exact ⟨hwn, hpath, ⟨[.bwd, .fwd], hlang, hpath⟩⟩

end

end PropagationPaths

end Papers.arxiv_2604_18403
