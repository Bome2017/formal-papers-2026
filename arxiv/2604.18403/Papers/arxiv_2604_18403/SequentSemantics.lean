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

public import Papers.arxiv_2604_18403.Propagation

/-!
# Nested Sequent Semantics, Formula Interpretation, and Erratum 1

Formalization of nested sequent semantics `def:sequent-semantics`, formula interpretation `fm`,
`prop:equiv-model-form-interp`, and the Erratum 1 counterexample and repaired equivalence from
Section 3.1 (`body-nested-systems2.tex:52-76`) of `arXiv:2604.18403v1`.

## Main declarations

- `Papers.arxiv_2604_18403.Model.SeqSatisfies`, `SeqValid`, `NestedSequent.fm`: sequent
  satisfaction, validity, and formula interpretation.
- `Papers.arxiv_2604_18403.Model.not_seqSatisfies_iff`: explicit countermodel characterization.
- `Papers.arxiv_2604_18403.prop_equiv_model_form_interp_bwd`,
  `prop_equiv_model_form_interp_counterexample`, `prop_equiv_model_form_interp_repaired`,
  `seqValid_iff_valid_fm`: Erratum 1 counterexample and repaired equivalence.

## Source correspondence

- `body-nested-systems2.tex:52-76` (`def:sequent-semantics`, `fm`, `prop:equiv-model-form-interp`):
  `Model.SeqSatisfies`, `SeqValid`, `NestedSequent.fm`, Erratum 1 results.

## Formalization Notes

- Erratum 1 (`body-nested-systems2.tex:74-76`, `prop:equiv-model-form-interp`): the literal
  fixed-`ι` equivalence fails in the `→` direction for nested sequents with non-empty children;
  proved in `prop_equiv_model_form_interp_counterexample` and repaired by universally quantifying
  over `ι'` with `ι' G.name = ι G.name` in `prop_equiv_model_form_interp_repaired`.
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄ w u

section SequentSemanticsAndFm

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- An `M`-interpretation `ι : Name → M.W` satisfies nested sequent `G` under assignment `σ`
(`def:sequent-semantics`). -/
def Model.SeqSatisfies (M : Model.{w, u} Con Rel) (σ : Var → M.U) (ι : Name → M.W)
    (G : NestedSequent Name Var Con Rel) : Prop :=
  (∀ u v : Name, (u, v) ∈ G.edges → (ι u, ι v) ∈ M.R) →
    (∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg → M.evalTerm (ι u) σ t ∈ M.D (ι u)) →
    ∃ u sg fs φ, (u, sg, fs) ∈ G.vertices ∧ φ ∈ fs ∧ M.Satisfies (ι u) σ φ

theorem Model.seqSatisfies_def (M : Model.{w, u} Con Rel) (σ : Var → M.U) (ι : Name → M.W)
    (G : NestedSequent Name Var Con Rel) :
    M.SeqSatisfies σ ι G =
      ((∀ u v : Name, (u, v) ∈ G.edges → (ι u, ι v) ∈ M.R) →
        (∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg → M.evalTerm (ι u) σ t ∈ M.D (ι u)) →
        ∃ u sg fs φ, (u, sg, fs) ∈ G.vertices ∧ φ ∈ fs ∧ M.Satisfies (ι u) σ φ) := by
  conv_lhs => unfold Model.SeqSatisfies

theorem Model.not_seqSatisfies_iff (M : Model.{w, u} Con Rel) (σ : Var → M.U) (ι : Name → M.W)
    (G : NestedSequent Name Var Con Rel) :
    ¬ M.SeqSatisfies σ ι G ↔
      (∀ u v : Name, (u, v) ∈ G.edges → (ι u, ι v) ∈ M.R) ∧
      (∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg → M.evalTerm (ι u) σ t ∈ M.D (ι u)) ∧
      (∀ u sg fs φ, (u, sg, fs) ∈ G.vertices → φ ∈ fs → ¬ M.Satisfies (ι u) σ φ) := by
  rw [Model.seqSatisfies_def]
  push Not
  rfl

/-- Validity of a nested sequent `G` with respect to frame class `F(C)`. -/
def SeqValid (C : Set FrameCond) (G : NestedSequent Name Var Con Rel) : Prop :=
  ∀ (M : Model.{w, u} Con Rel), M.toFrame ∈ FrameClass.{w, u} C →
    ∀ (σ : Var → M.U) (ι : Name → M.W), M.SeqSatisfies σ ι G

theorem seqValid_iff (C : Set FrameCond) (G : NestedSequent Name Var Con Rel) :
    SeqValid.{u₁, u₂, u₃, u₄, w, u} C G ↔
      ∀ (M : Model.{w, u} Con Rel), M.toFrame ∈ FrameClass.{w, u} C →
        ∀ (σ : Var → M.U) (ι : Name → M.W), M.SeqSatisfies σ ι G := by
  conv_lhs => unfold SeqValid

/-- Formula interpretation `fm(G)` of a nested sequent (`body-nested-systems2.tex:65-70`). -/
def NestedSequent.fm : NestedSequent Name Var Con Rel → Formula Var Con Rel 0
  | .node _ sg fs cs =>
    Formula.disjList
      (sg.map (fun t ↦ (Formula.existsPred t).neg) ++ fs ++ cs.map (fun H ↦ H.fm.box))

theorem NestedSequent.fm_node (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).fm =
      Formula.disjList
        (sg.map (fun t ↦ (Formula.existsPred t).neg) ++ fs ++ cs.map (fun H ↦ H.fm.box)) := by
  conv_lhs => unfold NestedSequent.fm

theorem Model.satisfies_disjList (M : Model.{w, u} Con Rel) (w₀ : M.W) (σ : Var → M.U) :
    ∀ fs : List (Formula Var Con Rel 0),
      M.Satisfies w₀ σ (Formula.disjList fs) ↔ ∃ φ ∈ fs, M.Satisfies w₀ σ φ
  | [] => by simp
  | [φ] => by simp
  | φ :: ψ :: rest => by
    rw [Formula.disjList_cons_cons, Model.satisfies_def, Model.satisfiesAux_or,
      ← Model.satisfies_def, ← Model.satisfies_def, Model.satisfies_disjList M w₀ σ (ψ :: rest)]
    simp

theorem Model.satisfies_fm_node (M : Model.{w, u} Con Rel) (w₀ : M.W) (σ : Var → M.U)
    (w : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    M.Satisfies w₀ σ (NestedSequent.node w sg fs cs).fm ↔
      (∃ t ∈ sg, M.evalTerm w₀ σ t ∉ M.D w₀) ∨
      (∃ φ ∈ fs, M.Satisfies w₀ σ φ) ∨
      (∃ H ∈ cs, ∀ u : M.W, (w₀, u) ∈ M.R → M.Satisfies u σ H.fm) := by
  rw [NestedSequent.fm_node, M.satisfies_disjList]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro ⟨ξ, (⟨⟨t, ht, rfl⟩ | hfs⟩ | ⟨H, hH, rfl⟩), hξ⟩
    · rw [Model.satisfies_neg, Model.satisfies_existsPred_iff] at hξ
      exact Or.inl ⟨t, ht, hξ⟩
    · exact Or.inr (Or.inl ⟨ξ, hfs, hξ⟩)
    · exact Or.inr (Or.inr ⟨H, hH, by simpa [Model.satisfies_def] using hξ⟩)
  · rintro (⟨t, ht, hnt⟩ | ⟨φ, hφ, hsat⟩ | ⟨H, hH, hbox⟩)
    · exact ⟨_, Or.inl (Or.inl ⟨t, ht, rfl⟩),
        by rw [Model.satisfies_neg, Model.satisfies_existsPred_iff]; exact hnt⟩
    · exact ⟨φ, Or.inl (Or.inr hφ), hsat⟩
    · exact ⟨H.fm.box, Or.inr ⟨H, hH, rfl⟩, by simpa [Model.satisfies_def] using hbox⟩

theorem Model.seqSatisfies_nodeEqv (M : Model.{w, u} Con Rel) (σ : Var → M.U) (ι : Name → M.W)
    {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) :
    M.SeqSatisfies σ ι G₁ ↔ M.SeqSatisfies σ ι G₂ := by
  have fwd : ∀ {A B : NestedSequent Name Var Con Rel},
      NodeEqv A B → M.SeqSatisfies σ ι A → M.SeqSatisfies σ ι B := by
    intro A B hAB hsat hedges hdoms
    rw [← hAB.edges_eq] at hedges
    have hdomA : ∀ u sg fs t, (u, sg, fs) ∈ A.vertices → t ∈ sg →
        M.evalTerm (ι u) σ t ∈ M.D (ι u) := by
      intro u sg fs t hv ht
      obtain ⟨sg', fs', hsg, _, hv'⟩ := hAB.mem_vertices hv
      exact hdoms u sg' fs' t hv' (hsg.mem_iff.mp ht)
    obtain ⟨u, sg, fs, φ, hv, hφ, hms⟩ := hsat hedges hdomA
    obtain ⟨sg', fs', _, hfs, hv'⟩ := hAB.mem_vertices hv
    exact ⟨u, sg', fs', φ, hv', hfs.mem_iff.mp hφ, hms⟩
  exact ⟨fwd h, fwd h.symm⟩

private theorem freeVars_subset_of_mem_vertices :
    ∀ {A : NestedSequent Name Var Con Rel} {u sg fs},
      (u, sg, fs) ∈ A.vertices →
      (∀ t ∈ sg, t.freeVars ⊆ A.freeVars) ∧ (∀ φ ∈ fs, φ.freeVars ⊆ A.freeVars)
  | .node _ sg₀ fs₀ cs, u, sg, fs, hv => by
    have ih : ∀ H ∈ cs, ∀ {u sg fs}, (u, sg, fs) ∈ H.vertices →
        (∀ t ∈ sg, t.freeVars ⊆ H.freeVars) ∧ (∀ φ ∈ fs, φ.freeVars ⊆ H.freeVars) :=
      fun H _ ↦ freeVars_subset_of_mem_vertices
    rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    rcases hv with ⟨_, rfl, rfl⟩ | ⟨H, hH, hvH⟩
    · rw [NestedSequent.freeVars_node]
      exact ⟨fun t ht x hx ↦ Or.inl (Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht, hx⟩)),
        fun φ hφ x hx ↦ Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨φ, hφ, hx⟩))⟩
    · obtain ⟨htH, hφH⟩ := ih H hH hvH
      rw [NestedSequent.freeVars_node]
      exact ⟨fun t ht _ hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨H, hH, htH t ht hx⟩),
        fun φ hφ _ hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨H, hH, hφH φ hφ hx⟩)⟩

theorem Model.seqSatisfies_congr_of_notMem (M : Model.{w, u} Con Rel) {σ τ : Var → M.U}
    (ι : Name → M.W) (G : NestedSequent Name Var Con Rel)
    (h : ∀ x ∈ G.freeVars, σ x = τ x) :
    M.SeqSatisfies σ ι G ↔ M.SeqSatisfies τ ι G := by
  have fwd : ∀ {σ₁ σ₂ : Var → M.U}, (∀ x ∈ G.freeVars, σ₁ x = σ₂ x) →
      M.SeqSatisfies σ₁ ι G → M.SeqSatisfies σ₂ ι G := by
    intro σ₁ σ₂ hfv hsat hedges hdom
    have hfv_v : ∀ {u sg fs}, (u, sg, fs) ∈ G.vertices →
        (∀ t ∈ sg, ∀ x ∈ t.freeVars, σ₁ x = σ₂ x) ∧
        (∀ φ ∈ fs, ∀ x ∈ φ.freeVars, σ₁ x = σ₂ x) := by
      intro u sg fs hv
      obtain ⟨htG, hφG⟩ := freeVars_subset_of_mem_vertices hv
      exact ⟨fun t ht x hx ↦ hfv x (htG t ht hx), fun φ hφ x hx ↦ hfv x (hφG φ hφ hx)⟩
    have hdom₁ : ∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg →
        M.evalTerm (ι u) σ₁ t ∈ M.D (ι u) := by
      intro u sg fs t hv ht
      have heq := M.evalTerm_congr_of_notMem (ι u) t ((hfv_v hv).1 t ht)
      rw [heq]
      exact hdom u sg fs t hv ht
    obtain ⟨u, sg, fs, φ, hv, hφ, hms⟩ := hsat hedges hdom₁
    refine ⟨u, sg, fs, φ, hv, hφ, ?_⟩
    exact (M.satisfies_congr_of_notMem (ι u) φ ((hfv_v hv).2 φ hφ)).mp hms
  exact ⟨fwd h, fwd fun x hx ↦ (h x hx).symm⟩

theorem Model.seqSatisfies_congr_name (M : Model.{w, u} Con Rel) (σ : Var → M.U)
    {ι₁ ι₂ : Name → M.W} (G : NestedSequent Name Var Con Rel)
    (h : ∀ z ∈ G.names, ι₁ z = ι₂ z) :
    M.SeqSatisfies σ ι₁ G ↔ M.SeqSatisfies σ ι₂ G := by
  have fwd : ∀ {j₁ j₂ : Name → M.W}, (∀ z ∈ G.names, j₁ z = j₂ z) →
      M.SeqSatisfies σ j₁ G → M.SeqSatisfies σ j₂ G := by
    intro j₁ j₂ heq hsat hedges hdom
    have hedges₁ : ∀ u v, (u, v) ∈ G.edges → (j₁ u, j₁ v) ∈ M.R := by
      intro u v huv
      have hmem := G.mem_names_of_mem_edges huv
      rw [heq u hmem.1, heq v hmem.2]
      exact hedges u v huv
    have hdom₁ : ∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg →
        M.evalTerm (j₁ u) σ t ∈ M.D (j₁ u) := by
      intro u sg fs t hv ht
      rw [heq u (G.fst_mem_names_of_mem_vertices hv)]
      exact hdom u sg fs t hv ht
    obtain ⟨u, sg, fs, φ, hv, hφ, hms⟩ := hsat hedges₁ hdom₁
    refine ⟨u, sg, fs, φ, hv, hφ, ?_⟩
    rwa [← heq u (G.fst_mem_names_of_mem_vertices hv)]
  exact ⟨fwd h, fwd fun z hz ↦ (h z hz).symm⟩

private theorem mem_vertices_renameName_iff (f : Name → Name) :
    ∀ (A : NestedSequent Name Var Con Rel) {u sg fs},
      (u, sg, fs) ∈ (A.renameName f).vertices ↔
        ∃ u₀, (u₀, sg, fs) ∈ A.vertices ∧ f u₀ = u
  | .node a sg₀ fs₀ cs, u, sg, fs => by
    have ih : ∀ H ∈ cs, ∀ {u sg fs},
        (u, sg, fs) ∈ (H.renameName f).vertices ↔
          ∃ u₀, (u₀, sg, fs) ∈ H.vertices ∧ f u₀ = u :=
      fun H _ ↦ mem_vertices_renameName_iff f H
    rw [NestedSequent.renameName_node, NestedSequent.mem_vertices_node, Prod.mk.injEq]
    simp only [NestedSequent.mem_vertices_node, Prod.mk.injEq, List.mem_map]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, ⟨H, hH, rfl⟩, hv⟩)
      · exact ⟨a, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
      · obtain ⟨u₀, hu₀, rfl⟩ := (ih H hH).mp hv
        exact ⟨u₀, Or.inr ⟨H, hH, hu₀⟩, rfl⟩
    · rintro ⟨u₀, ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hu₀⟩, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨H.renameName f, ⟨H, hH, rfl⟩, (ih H hH).mpr ⟨u₀, hu₀, rfl⟩⟩

theorem Model.seqSatisfies_renameName (M : Model.{w, u} Con Rel) (σ : Var → M.U)
    (ι : Name → M.W) (f : Name → Name) (G : NestedSequent Name Var Con Rel) :
    M.SeqSatisfies σ ι (G.renameName f) ↔ M.SeqSatisfies σ (ι ∘ f) G := by
  simp only [Model.seqSatisfies_def, NestedSequent.edges_renameName]
  constructor
  · intro hsat hedges hdom
    have hedges' : ∀ u v, (u, v) ∈ Prod.map f f '' G.edges → (ι u, ι v) ∈ M.R := by
      rintro u v ⟨⟨a, b⟩, hab, hEq⟩
      rw [Prod.map_apply, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact hedges a b hab
    have hdom' : ∀ u sg fs t, (u, sg, fs) ∈ (G.renameName f).vertices → t ∈ sg →
        M.evalTerm (ι u) σ t ∈ M.D (ι u) := by
      intro u sg fs t hv ht
      obtain ⟨u₀, hu₀, rfl⟩ := (mem_vertices_renameName_iff f G).mp hv
      exact hdom u₀ sg fs t hu₀ ht
    obtain ⟨u, sg, fs, φ, hv, hφ, hms⟩ := hsat hedges' hdom'
    obtain ⟨u₀, hu₀, rfl⟩ := (mem_vertices_renameName_iff f G).mp hv
    exact ⟨u₀, sg, fs, φ, hu₀, hφ, hms⟩
  · intro hsat hedges hdom
    have hedges' : ∀ u v, (u, v) ∈ G.edges → (ι (f u), ι (f v)) ∈ M.R :=
      fun u v huv ↦ hedges (f u) (f v) ⟨(u, v), huv, rfl⟩
    have hdom' : ∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg →
        M.evalTerm (ι (f u)) σ t ∈ M.D (ι (f u)) :=
      fun u sg fs t hv ht ↦
        hdom (f u) sg fs t ((mem_vertices_renameName_iff f G).mpr ⟨u, hv, rfl⟩) ht
    obtain ⟨u₀, sg, fs, φ, hu₀, hφ, hms⟩ := hsat hedges' hdom'
    exact ⟨f u₀, sg, fs, φ, (mem_vertices_renameName_iff f G).mpr ⟨u₀, hu₀, rfl⟩, hφ, hms⟩

private theorem eqvGen_of_edges_map_rel {M : Model.{w, u} Con Rel} {ι : Name → M.W} :
    ∀ {G : NestedSequent Name Var Con Rel},
      (∀ u v, (u, v) ∈ G.edges → (ι u, ι v) ∈ M.R) →
      ∀ z ∈ G.names, Relation.EqvGen (fun a b : M.W ↦ (a, b) ∈ M.R) (ι G.name) (ι z)
  | .node w sg fs cs, hedges, z, hz => by
    rw [NestedSequent.names_node, List.mem_cons] at hz
    rw [NestedSequent.name_node]
    rcases hz with rfl | hcs
    · exact Relation.EqvGen.refl _
    · obtain ⟨H, hH, hzH⟩ := List.mem_flatMap.mp hcs
      have hwH : (ι w, ι H.name) ∈ M.R := by
        refine hedges w H.name ?_
        rw [NestedSequent.mem_edges_node]
        exact Or.inl ⟨rfl, H, hH, rfl⟩
      have hedgesH : ∀ u v, (u, v) ∈ H.edges → (ι u, ι v) ∈ M.R := by
        intro u v huv
        refine hedges u v ?_
        rw [NestedSequent.mem_edges_node]
        exact Or.inr ⟨H, hH, huv⟩
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hwH)
        (eqvGen_of_edges_map_rel hedgesH z hzH)

private theorem mem_vertices_subst_iff (x : Var) (s : Term Var Con) :
    ∀ (A : NestedSequent Name Var Con Rel) {u sg fs},
      (u, sg, fs) ∈ (A.subst x s).vertices ↔
        ∃ sg₀ fs₀, (u, sg₀, fs₀) ∈ A.vertices ∧
          sg = sg₀.map (fun r ↦ r.subst x s) ∧ fs = fs₀.map (Formula.subst x s)
  | .node a sg₀ fs₀ cs, u, sg, fs => by
    have ih : ∀ H ∈ cs, ∀ {u sg fs},
        (u, sg, fs) ∈ (H.subst x s).vertices ↔
          ∃ sg₁ fs₁, (u, sg₁, fs₁) ∈ H.vertices ∧
            sg = sg₁.map (fun r ↦ r.subst x s) ∧ fs = fs₁.map (Formula.subst x s) :=
      fun H _ ↦ mem_vertices_subst_iff x s H
    rw [NestedSequent.subst_node, NestedSequent.mem_vertices_node, Prod.mk.injEq]
    simp only [NestedSequent.mem_vertices_node, Prod.mk.injEq, List.mem_map]
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨_, ⟨H, hH, rfl⟩, hv⟩)
      · exact ⟨sg₀, fs₀, Or.inl ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
      · obtain ⟨sg₁, fs₁, hv₁, h1, h2⟩ := (ih H hH).mp hv
        exact ⟨sg₁, fs₁, Or.inr ⟨H, hH, hv₁⟩, h1, h2⟩
    · rintro ⟨sg₁, fs₁, ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hv₁⟩, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨H.subst x s, ⟨H, hH, rfl⟩, (ih H hH).mpr ⟨sg₁, fs₁, hv₁, rfl, rfl⟩⟩

theorem Model.seqSatisfies_subst (M : Model.{w, u} Con Rel) (σ : Var → M.U) (ι : Name → M.W)
    (x : Var) (s : Term Var Con) (G : NestedSequent Name Var Con Rel) :
    M.SeqSatisfies σ ι (G.subst x s) ↔
      M.SeqSatisfies (by classical exact Function.update σ x (M.evalTerm (ι G.name) σ s)) ι G := by
  classical
  simp only [Model.seqSatisfies_def, NestedSequent.edges_subst]
  constructor
  · intro hsat hedges hdom
    have heqv : ∀ u ∈ G.names, M.evalTerm (ι u) σ s = M.evalTerm (ι G.name) σ s :=
      fun u hu ↦ (M.evalTerm_eq_of_eqvGen (eqvGen_of_edges_map_rel hedges u hu) σ s).symm
    have hdom' : ∀ u sg fs t, (u, sg, fs) ∈ (G.subst x s).vertices → t ∈ sg →
        M.evalTerm (ι u) σ t ∈ M.D (ι u) := by
      intro u sg fs t hv ht
      obtain ⟨sg₀, fs₀, hv₀, rfl, _⟩ := (mem_vertices_subst_iff x s G).mp hv
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
      rw [M.evalTerm_subst, heqv u (G.fst_mem_names_of_mem_vertices hv₀)]
      exact hdom u sg₀ fs₀ r hv₀ hr
    obtain ⟨u, sg, fs, φ, hv, hφ, hms⟩ := hsat hedges hdom'
    obtain ⟨sg₀, fs₀, hv₀, rfl, rfl⟩ := (mem_vertices_subst_iff x s G).mp hv
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
    rw [M.satisfies_subst, heqv u (G.fst_mem_names_of_mem_vertices hv₀)] at hms
    exact ⟨u, sg₀, fs₀, ψ, hv₀, hψ, hms⟩
  · intro hsat hedges hdom
    have heqv : ∀ u ∈ G.names, M.evalTerm (ι u) σ s = M.evalTerm (ι G.name) σ s :=
      fun u hu ↦ (M.evalTerm_eq_of_eqvGen (eqvGen_of_edges_map_rel hedges u hu) σ s).symm
    have hdom' : ∀ u sg fs t, (u, sg, fs) ∈ G.vertices → t ∈ sg →
        M.evalTerm (ι u) (Function.update σ x (M.evalTerm (ι G.name) σ s)) t ∈ M.D (ι u) := by
      intro u sg fs t hv ht
      rw [← heqv u (G.fst_mem_names_of_mem_vertices hv), ← M.evalTerm_subst]
      exact hdom u _ _ (t.subst x s) ((mem_vertices_subst_iff x s G).mpr ⟨sg, fs, hv, rfl, rfl⟩)
        (List.mem_map.mpr ⟨t, ht, rfl⟩)
    obtain ⟨u, sg₀, fs₀, ψ, hv₀, hψ, hms⟩ := hsat hedges hdom'
    refine ⟨u, sg₀.map (fun r ↦ r.subst x s), fs₀.map (Formula.subst x s), ψ.subst x s,
      (mem_vertices_subst_iff x s G).mpr ⟨sg₀, fs₀, hv₀, rfl, rfl⟩,
      List.mem_map.mpr ⟨ψ, hψ, rfl⟩, ?_⟩
    rw [M.satisfies_subst, heqv u (G.fst_mem_names_of_mem_vertices hv₀)]
    exact hms

/-- Erratum 1 (`prop:equiv-model-form-interp`, backward direction): satisfaction of `fm(G)` at
`ι G.name` implies sequent satisfaction `M, σ, ι ⊩ G` (`body-nested-systems2.tex:74-76`). -/
theorem prop_equiv_model_form_interp_bwd (M : Model.{w, u} Con Rel) (σ : Var → M.U)
    (ι : Name → M.W) :
    ∀ G : NestedSequent Name Var Con Rel,
      M.Satisfies (ι G.name) σ G.fm → M.SeqSatisfies σ ι G
  | .node w sg fs cs, hfm, hedges, hdom => by
    have ih : ∀ H ∈ cs, M.Satisfies (ι H.name) σ H.fm → M.SeqSatisfies σ ι H :=
      fun H _ ↦ prop_equiv_model_form_interp_bwd M σ ι H
    rw [NestedSequent.name_node] at hfm
    rw [M.satisfies_fm_node] at hfm
    rcases hfm with ⟨t, ht, hnt⟩ | ⟨φ, hφ, hsat⟩ | ⟨H, hH, hbox⟩
    · exfalso
      exact hnt (hdom w sg fs t (by simp) ht)
    · exact ⟨w, sg, fs, φ, by simp, hφ, hsat⟩
    · have hwH : (ι w, ι H.name) ∈ M.R := by
        refine hedges w H.name ?_
        rw [NestedSequent.mem_edges_node]
        exact Or.inl ⟨rfl, H, hH, rfl⟩
      have hedgesH : ∀ u v, (u, v) ∈ H.edges → (ι u, ι v) ∈ M.R := by
        intro u v huv
        refine hedges u v ?_
        rw [NestedSequent.mem_edges_node]
        exact Or.inr ⟨H, hH, huv⟩
      have hdomH : ∀ u sg' fs' t, (u, sg', fs') ∈ H.vertices → t ∈ sg' →
          M.evalTerm (ι u) σ t ∈ M.D (ι u) :=
        fun u sg' fs' t hv ht ↦ hdom u sg' fs' t
          (by rw [NestedSequent.mem_vertices_node]; exact Or.inr ⟨H, hH, hv⟩) ht
      obtain ⟨u, sg', fs', φ, hv, hφ, hsat⟩ := ih H hH (hbox (ι H.name) hwH) hedgesH hdomH
      exact ⟨u, sg', fs', φ, by rw [NestedSequent.mem_vertices_node]; exact Or.inr ⟨H, hH, hv⟩,
        hφ, hsat⟩

/-- Erratum 1 (`prop:equiv-model-form-interp`, counterexample to `→` with fixed `ι`): for the
3-world model with `R = {(0,1),(0,2)}`, `P` true at `1` and false at `2`, and `G = [P]_1` rooted
at `0`, `M, σ, ι ⊩ G` holds for `ι = fun n ↦ if n = 0 then 0 else 1` while
`M, ι(0), σ ⊮ □ P = fm(G)`. -/
theorem prop_equiv_model_form_interp_counterexample :
    ∃ (M : Model.{0, 0} Empty (fun | 0 => Unit | _ + 1 => Empty))
      (σ : Empty → M.U) (ι : ℕ → M.W)
      (G : NestedSequent ℕ Empty Empty (fun | 0 => Unit | _ + 1 => Empty)),
      G.WellNamed ∧ M.SeqSatisfies σ ι G ∧ ¬ M.Satisfies (ι G.name) σ G.fm := by
  let Rel0 : ℕ → Type := fun | 0 => Unit | _ + 1 => Empty
  let M : Model.{0, 0} Empty Rel0 :=
    { W := Fin 3
      w_nonempty := ⟨0⟩
      R := {(0, 1), (0, 2)}
      U := Fin 1
      u_nonempty := ⟨0⟩
      D := fun _ ↦ Set.univ
      predInterp := fun w _ _ ↦ if w = 1 then Set.univ else ∅
      constInterp := fun _ a ↦ Empty.elim a
      constInterp_rigid := fun a _ ↦ Empty.elim a }
  let P0 : Formula Empty Empty Rel0 0 := .pred (m := 0) () Fin.elim0
  let G : NestedSequent ℕ Empty Empty Rel0 := .node 0 [] [] [.node 1 [] [P0] []]
  let σ : Empty → M.U := Empty.elim
  let ι : ℕ → M.W := fun n ↦ if n = 0 then 0 else 1
  have hwn : G.WellNamed := by rw [NestedSequent.wellNamed_iff]; simp [G]
  have hseq : M.SeqSatisfies σ ι G := by
    intro _ _
    refine ⟨1, [], [P0], P0, ?_, by simp, ?_⟩
    · simp [G]
    · simp [Model.satisfies_def, M, ι, P0]
  have hnfm : ¬ M.Satisfies (ι G.name) σ G.fm := by
    rw [NestedSequent.name_node]
    simp only [ι, ↓reduceIte, G]
    rw [M.satisfies_fm_node]
    rintro (⟨t, ht, _⟩ | ⟨φ, hφ, _⟩ | ⟨H, hH, hbox⟩)
    · simp at ht
    · simp at hφ
    · rw [List.mem_singleton] at hH
      subst hH
      have h2 : M.Satisfies (2 : Fin 3) σ (NestedSequent.node 1 [] [P0] []).fm :=
        hbox 2 (by simp [M])
      rw [M.satisfies_fm_node] at h2
      rcases h2 with ⟨t, ht, _⟩ | ⟨φ, hφ, hsat⟩ | ⟨K, hK, _⟩
      · simp at ht
      · rw [List.mem_singleton] at hφ
        subst hφ
        simp [Model.satisfies_def, M, P0] at hsat
      · simp at hK
  exact ⟨M, σ, ι, G, hwn, hseq, hnfm⟩

private theorem seq_refute_children (M : Model.{w, u} Con Rel)
    (σ : Var → M.U) (w₀ : M.W) :
    ∀ cs : List (NestedSequent Name Var Con Rel),
      (cs.flatMap NestedSequent.names).Nodup →
      (∀ H ∈ cs, ∃ ι_H : Name → M.W, (w₀, ι_H H.name) ∈ M.R ∧ ¬ M.SeqSatisfies σ ι_H H) →
      ∃ ι' : Name → M.W, ∀ H ∈ cs, (w₀, ι' H.name) ∈ M.R ∧ ¬ M.SeqSatisfies σ ι' H
  | [], _, _ => ⟨fun _ ↦ w₀, fun _ h ↦ by simp at h⟩
  | H :: rest, hnd, hcs => by
    classical
    rw [List.flatMap_cons, List.nodup_append] at hnd
    obtain ⟨ι_H, hwH, hsatH⟩ := hcs H List.mem_cons_self
    obtain ⟨ι_rest, hrest⟩ :=
      seq_refute_children M σ w₀ rest hnd.2.1 fun K hK ↦ hcs K (List.mem_cons_of_mem H hK)
    refine ⟨fun z ↦ if z ∈ H.names then ι_H z else ι_rest z, ?_⟩
    intro K hK
    rcases List.mem_cons.mp hK with rfl | hKrest
    · have hcongr : M.SeqSatisfies σ (fun z ↦ if z ∈ K.names then ι_H z else ι_rest z) K ↔
          M.SeqSatisfies σ ι_H K :=
        M.seqSatisfies_congr_name σ K fun z hz ↦ by simp [hz]
      have hnm : (if K.name ∈ K.names then ι_H K.name else ι_rest K.name) = ι_H K.name := by
        simp [K.name_mem_names]
      dsimp only
      rw [hnm, hcongr]
      exact ⟨hwH, hsatH⟩
    · have hdisj : ∀ z ∈ K.names, z ∉ H.names := fun z hzK hzH ↦
        hnd.2.2 z hzH z (List.mem_flatMap.mpr ⟨K, hKrest, hzK⟩) rfl
      have hcongr : M.SeqSatisfies σ (fun z ↦ if z ∈ H.names then ι_H z else ι_rest z) K ↔
          M.SeqSatisfies σ ι_rest K :=
        M.seqSatisfies_congr_name σ K fun z hz ↦ by simp [hdisj z hz]
      have hnm : (if K.name ∈ H.names then ι_H K.name else ι_rest K.name) =
          ι_rest K.name := by
        simp [hdisj K.name K.name_mem_names]
      dsimp only
      rw [hnm, hcongr]
      exact hrest K hKrest

private theorem exists_refuting_interp_of_not_fm (M : Model.{w, u} Con Rel)
    (σ : Var → M.U) :
    ∀ (G : NestedSequent Name Var Con Rel), G.WellNamed →
      ∀ (w₀ : M.W), ¬ M.Satisfies w₀ σ G.fm →
      ∃ ι : Name → M.W, ι G.name = w₀ ∧ ¬ M.SeqSatisfies σ ι G
  | .node w sg fs cs, hwn, w₀, hnfm => by
    classical
    have ih : ∀ H ∈ cs, H.WellNamed → ∀ (u : M.W), ¬ M.Satisfies u σ H.fm →
        ∃ ι_H : Name → M.W, ι_H H.name = u ∧ ¬ M.SeqSatisfies σ ι_H H :=
      fun H _ ↦ exists_refuting_interp_of_not_fm M σ H
    rw [M.satisfies_fm_node] at hnfm
    push Not at hnfm
    rcases hnfm with ⟨hdom_root, hfs_root, hcs_root⟩
    have hnd := hwn
    rw [NestedSequent.wellNamed_iff, NestedSequent.names_node, List.nodup_cons] at hnd
    have hchildren : ∀ H ∈ cs, ∃ ι_H : Name → M.W,
        (w₀, ι_H H.name) ∈ M.R ∧ ¬ M.SeqSatisfies σ ι_H H := by
      intro H hH
      obtain ⟨u, hwu, hu⟩ := hcs_root H hH
      obtain ⟨ι_H, rfl, hsatH⟩ := ih H hH (hwn.children H hH) u hu
      exact ⟨ι_H, hwu, hsatH⟩
    obtain ⟨ι_cs, hι_cs⟩ := seq_refute_children M σ w₀ cs hnd.2 hchildren
    let ι : Name → M.W := fun z ↦ if z = w then w₀ else ι_cs z
    refine ⟨ι, by simp [ι], ?_⟩
    have hnotH : ∀ H ∈ cs, w ∉ H.names := fun H hH hwH ↦
      hnd.1 (List.mem_flatMap.mpr ⟨H, hH, hwH⟩)
    have hsat_cs : ∀ H ∈ cs, (w₀, ι H.name) ∈ M.R ∧ ¬ M.SeqSatisfies σ ι H := by
      intro H hH
      have hne : H.name ≠ w := fun hEq ↦ hnotH H hH (hEq ▸ H.name_mem_names)
      have hcongr : M.SeqSatisfies σ ι H ↔ M.SeqSatisfies σ ι_cs H :=
        M.seqSatisfies_congr_name σ H fun z hz ↦ by
          simp only [ι]
          exact ite_eq_right_iff.mpr fun hzw ↦ absurd (hzw ▸ hz) (hnotH H hH)
      rw [hcongr]
      have hιH : ι H.name = ι_cs H.name := by simp [ι, hne]
      rw [hιH]
      exact hι_cs H hH
    rw [M.not_seqSatisfies_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      rw [NestedSequent.mem_edges_node] at huv
      rcases huv with ⟨rfl, H, hH, rfl⟩ | ⟨H, hH, huvH⟩
      · simpa [ι] using (hsat_cs H hH).1
      · exact ((M.not_seqSatisfies_iff σ ι H).mp (hsat_cs H hH).2).1 u v huvH
    · intro u sg' fs' t hv ht
      rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hvH⟩
      · simpa [ι] using hdom_root t ht
      · exact ((M.not_seqSatisfies_iff σ ι H).mp (hsat_cs H hH).2).2.1 u sg' fs' t hvH ht
    · intro u sg' fs' φ hv hφ
      rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hvH⟩
      · simpa [ι] using hfs_root φ hφ
      · exact ((M.not_seqSatisfies_iff σ ι H).mp (hsat_cs H hH).2).2.2 u sg' fs' φ hvH hφ

/-- Erratum 1 (`prop:equiv-model-form-interp`, sharp repair): for every well-named nested sequent
`G`, `M, ι(G.name), σ ⊩ fm(G)` iff `M, σ, ι' ⊩ G` for all `ι'` with `ι'(G.name) = ι(G.name)`. -/
theorem prop_equiv_model_form_interp_repaired (M : Model.{w, u} Con Rel) (σ : Var → M.U)
    (ι : Name → M.W) {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) :
    M.Satisfies (ι G.name) σ G.fm ↔
      ∀ ι' : Name → M.W, ι' G.name = ι G.name → M.SeqSatisfies σ ι' G := by
  constructor
  · intro hfm ι' hroot
    rw [← hroot] at hfm
    exact prop_equiv_model_form_interp_bwd M σ ι' G hfm
  · intro hforall
    by_contra hnfm
    obtain ⟨ι', hroot, hnseq⟩ := exists_refuting_interp_of_not_fm M σ G hwn (ι G.name) hnfm
    exact hnseq (hforall ι' hroot)

/-- Consequence of Erratum 1 repair: for any well-named nested sequent `G`, sequent validity
`SeqValid C G` is equivalent to frame-class validity of `G.fm`. -/
theorem seqValid_iff_valid_fm (C : Set FrameCond) {G : NestedSequent Name Var Con Rel}
    (hwn : G.WellNamed) :
    SeqValid.{u₁, u₂, u₃, u₄, w, u} C G ↔ ValidOnFrameClass (FrameClass.{w, u} C) G.fm := by
  simp only [seqValid_iff, validOnFrameClass_iff, Model.trueInModel_iff, Model.trueAtWorld_iff]
  constructor
  · intro hvalid M hM w₀ σ
    exact (prop_equiv_model_form_interp_repaired M σ (fun _ ↦ w₀) hwn).mpr
      (fun ι' _ ↦ hvalid M hM σ ι')
  · intro hvalid M hM σ ι
    exact prop_equiv_model_form_interp_bwd M σ ι G (hvalid M hM (ι G.name) σ)

end

end SequentSemanticsAndFm

end Papers.arxiv_2604_18403
