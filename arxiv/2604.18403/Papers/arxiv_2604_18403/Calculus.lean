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

public import Papers.arxiv_2604_18403.SequentSemantics

/-!
# Nested Sequent Calculi `NQ°.K(C)`

Formalization of the nested sequent calculi `NQ°.K(C)` from Section 3 (`body-nested-systems2.tex`)
of `arXiv:2604.18403v1`: the domain-propagation mode parameter `DpMode` (`literal` vs. `repaired`),
the `dp` side condition `dpSideCond`, the height-indexed derivability predicate `Derivable` and
unbounded provability `Provable`, structural closure properties (`weaken_height`, `wellNamed`,
`nodeEqv`, `renameName`, `mono_cond`, `of_repaired`), Example 3.2 (BF and CBF derivations), and
Remark 3.1 (`rmk_all_rule_subsumes_EBR`).

## Main declarations

- `Papers.arxiv_2604_18403.DpMode`, `dpSideCond`: literal `L_{S4 ∪ S(G)}` vs. repaired
  Kleene-star `kleeneFwd` / `kleeneBwd` side condition for the domain-propagation rule `dp`.
- `Papers.arxiv_2604_18403.Derivable`, `Provable`: height-indexed and unbounded provability in
  `NQ°.K(C)`.
- `Papers.arxiv_2604_18403.Derivable.weaken_height`, `Derivable.wellNamed`,
  `Derivable.nodeEqv`, `Derivable.renameName`, `Derivable.mono_cond`, `Derivable.of_repaired`.
- `Papers.arxiv_2604_18403.ex_bf_derivable`, `ex_cbf_derivable`,
  `rmk_all_rule_subsumes_EBR`: Example 3.2 derivations and Remark 3.1 subsumption of `EBR`.

## Source correspondence

- `body-nested-systems2.tex:81-259` (`fig:nested-calculi`, `fig:side-conditions`),
  `body-nested-systems2.tex:329-370` (`def:nested-systems`): `DpMode`, `dpSideCond`,
  `Derivable`, `Provable`.
- `body-nested-systems2.tex:273-274`:
  `rmk_all_rule_subsumes_EBR`.
- `body-nested-systems2.tex:371-415` (Example 3.2): `ex_bf_derivable`, `ex_cbf_derivable`.

## Formalization Notes

- Erratum 2 (`body-nested-systems2.tex:248-252`, `fig:side-conditions`): `DpMode.literal` uses the
  paper's literal `S4 ∪ S(G)` path languages, whereas `DpMode.repaired` uses the sound
  Kleene-star path languages `kleeneFwd C` / `kleeneBwd C`. Every repaired derivation embeds into
  the literal calculus (`Derivable.of_repaired`).
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section SideConditionsAndConnectivity

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- Domain-propagation side-condition mode for `dp`: `literal` faithfully encodes
`L_{S4 ∪ S(G)}` from Figure 4 (`fig:side-conditions`), whereas `repaired` uses the sound
Kleene-star sequential closures `kleeneFwd C` / `kleeneBwd C` (Erratum 2). -/
inductive DpMode : Type
  /-- Literal Figure 4 side condition `L_{S4 ∪ S(G)}`. -/
  | literal : DpMode
  /-- Repaired sound side condition `kleeneFwd` / `kleeneBwd`. -/
  | repaired : DpMode
  deriving DecidableEq, Repr

/-- The language `L_{S5 ∪ S(G)}(fwd)` equals `Set.univ`. -/
theorem s5_union_ofGpcSet_lang_eq_univ (G : Set SetRel.PathWord) :
    (s5 ∪ SetRel.PathGrammar.ofGpcSet G).lang [.fwd] = Set.univ := by
  refine Set.Subset.antisymm (Set.subset_univ _) ?_
  rw [← s5_lang_eq_univ .fwd]
  exact SetRel.PathGrammar.lang_mono Set.subset_union_left [.fwd]

/-- Side condition `†₃(C)` for domain propagation `dp` from `w` to `u` in `G`
(`fig:side-conditions`, `body-nested-systems2.tex:248-252`). -/
def dpSideCond (C : Set FrameCond) (mode : DpMode) (G : NestedSequent Name Var Con Rel)
    (w u : Name) : Prop :=
  (FrameCond.id ∈ C ∧ FrameCond.dd ∈ C ∧
    G.PropPathLang w ((s5 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u) ∨
  (FrameCond.id ∈ C ∧ FrameCond.dd ∉ C ∧
    match mode with
    | .literal =>
      G.PropPathLang w ((s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u
    | .repaired => G.PropPathLang w (kleeneFwd C) u) ∨
  (FrameCond.id ∉ C ∧ FrameCond.dd ∈ C ∧
    match mode with
    | .literal =>
      G.PropPathLang w ((s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) u
    | .repaired => G.PropPathLang w (kleeneBwd C) u)

theorem dpSideCond_def (C : Set FrameCond) (mode : DpMode) (G : NestedSequent Name Var Con Rel)
    (w u : Name) :
    dpSideCond C mode G w u =
      ((FrameCond.id ∈ C ∧ FrameCond.dd ∈ C ∧
        G.PropPathLang w ((s5 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u) ∨
      (FrameCond.id ∈ C ∧ FrameCond.dd ∉ C ∧
        match mode with
        | .literal =>
          G.PropPathLang w ((s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u
        | .repaired => G.PropPathLang w (kleeneFwd C) u) ∨
      (FrameCond.id ∉ C ∧ FrameCond.dd ∈ C ∧
        match mode with
        | .literal =>
          G.PropPathLang w ((s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) u
        | .repaired => G.PropPathLang w (kleeneBwd C) u)) := by
  conv_lhs => unfold dpSideCond
  rfl

theorem dpSideCond_both {C : Set FrameCond} (hid : FrameCond.id ∈ C) (hdd : FrameCond.dd ∈ C)
    (mode : DpMode) (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C mode G w u ↔
      G.PropPathLang w ((s5 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
  simp [dpSideCond_def, hid, hdd]

theorem dpSideCond_id_literal {C : Set FrameCond} (hid : FrameCond.id ∈ C)
    (hdd : FrameCond.dd ∉ C) (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C .literal G w u ↔
      G.PropPathLang w ((s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
  simp [dpSideCond_def, hid, hdd]

theorem dpSideCond_id_repaired {C : Set FrameCond} (hid : FrameCond.id ∈ C)
    (hdd : FrameCond.dd ∉ C) (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C .repaired G w u ↔ G.PropPathLang w (kleeneFwd C) u := by
  simp [dpSideCond_def, hid, hdd]

theorem dpSideCond_dd_literal {C : Set FrameCond} (hid : FrameCond.id ∉ C)
    (hdd : FrameCond.dd ∈ C) (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C .literal G w u ↔
      G.PropPathLang w ((s4 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.bwd]) u := by
  simp [dpSideCond_def, hid, hdd]

theorem dpSideCond_dd_repaired {C : Set FrameCond} (hid : FrameCond.id ∉ C)
    (hdd : FrameCond.dd ∈ C) (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C .repaired G w u ↔ G.PropPathLang w (kleeneBwd C) u := by
  simp [dpSideCond_def, hid, hdd]

theorem dpSideCond_nodeEqv {C : Set FrameCond} {mode : DpMode}
    {G₁ G₂ : NestedSequent Name Var Con Rel} (h : NodeEqv G₁ G₂) (w u : Name) :
    dpSideCond C mode G₁ w u ↔ dpSideCond C mode G₂ w u := by
  rw [dpSideCond_def, dpSideCond_def]
  refine or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      NestedSequent.propPathLang_nodeEqv h w u _)
    (or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        cases mode <;> exact NestedSequent.propPathLang_nodeEqv h w u _)
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        cases mode <;> exact NestedSequent.propPathLang_nodeEqv h w u _))

theorem dpSideCond_mapLocal [DecidableEq Name] {C : Set FrameCond} {mode : DpMode} (v : Name)
    (f : List (Term Var Con) → List (Formula Var Con Rel 0) →
      List (Term Var Con) × List (Formula Var Con Rel 0))
    (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C mode (G.mapLocal v f) w u ↔ dpSideCond C mode G w u := by
  rw [dpSideCond_def, dpSideCond_def]
  refine or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      NestedSequent.propPathLang_mapLocal v f G w u _)
    (or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        cases mode <;> exact NestedSequent.propPathLang_mapLocal v f G w u _)
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        cases mode <;> exact NestedSequent.propPathLang_mapLocal v f G w u _))

theorem dpSideCond_subst {C : Set FrameCond} {mode : DpMode} (x : Var) (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) (w u : Name) :
    dpSideCond C mode (G.subst x t) w u ↔ dpSideCond C mode G w u := by
  rw [dpSideCond_def, dpSideCond_def]
  refine or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦
      NestedSequent.propPathLang_subst x t G w u _)
    (or_congr (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        cases mode <;> exact NestedSequent.propPathLang_subst x t G w u _)
      (and_congr_right fun _ ↦ and_congr_right fun _ ↦ by
        cases mode <;> exact NestedSequent.propPathLang_subst x t G w u _))

theorem dpSideCond_mono_env {C : Set FrameCond} {mode : DpMode}
    {G₁ G₂ : NestedSequent Name Var Con Rel}
    (hnames : ∀ z ∈ G₁.names, z ∈ G₂.names) (hedges : G₁.edges ⊆ G₂.edges)
    {w u : Name} (h : dpSideCond C mode G₁ w u) : dpSideCond C mode G₂ w u := by
  rw [dpSideCond_def] at h ⊢
  rcases h with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · exact Or.inl ⟨hid, hdd, NestedSequent.propPathLang_mono hnames hedges hp⟩
  · refine Or.inr (Or.inl ⟨hid, hdd, ?_⟩)
    cases mode <;> exact NestedSequent.propPathLang_mono hnames hedges hp
  · refine Or.inr (Or.inr ⟨hid, hdd, ?_⟩)
    cases mode <;> exact NestedSequent.propPathLang_mono hnames hedges hp

theorem dpSideCond_renameName {C : Set FrameCond} {mode : DpMode} (g : Name → Name)
    {G : NestedSequent Name Var Con Rel} {w u : Name} (h : dpSideCond C mode G w u) :
    dpSideCond C mode (G.renameName g) (g w) (g u) := by
  rw [dpSideCond_def] at h ⊢
  rcases h with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · rw [NestedSequent.propPathLang_def] at hp ⊢
    obtain ⟨s, hs, hps⟩ := hp
    exact Or.inl ⟨hid, hdd, s, hs, NestedSequent.propPath_renameName g hps⟩
  · refine Or.inr (Or.inl ⟨hid, hdd, ?_⟩)
    cases mode <;>
      · dsimp only at hp ⊢
        rw [NestedSequent.propPathLang_def] at hp ⊢
        obtain ⟨s, hs, hps⟩ := hp
        exact ⟨s, hs, NestedSequent.propPath_renameName g hps⟩
  · refine Or.inr (Or.inr ⟨hid, hdd, ?_⟩)
    cases mode <;>
      · dsimp only at hp ⊢
        rw [NestedSequent.propPathLang_def] at hp ⊢
        obtain ⟨s, hs, hps⟩ := hp
        exact ⟨s, hs, NestedSequent.propPath_renameName g hps⟩

theorem dpSideCond_of_repaired {C : Set FrameCond} {G : NestedSequent Name Var Con Rel}
    {w u : Name} (h : dpSideCond C .repaired G w u) : dpSideCond C .literal G w u := by
  rw [dpSideCond_def] at h ⊢
  rcases h with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · exact Or.inl ⟨hid, hdd, hp⟩
  · refine Or.inr (Or.inl ⟨hid, hdd, ?_⟩)
    dsimp only at hp ⊢
    rw [NestedSequent.propPathLang_def] at hp ⊢
    obtain ⟨s, hs, hps⟩ := hp
    exact ⟨s, kleeneFwd_subset_s4_union_ofGpcSet C hs, hps⟩
  · refine Or.inr (Or.inr ⟨hid, hdd, ?_⟩)
    dsimp only at hp ⊢
    rw [NestedSequent.propPathLang_def] at hp ⊢
    obtain ⟨s, hs, hps⟩ := hp
    exact ⟨s, kleeneBwd_subset_s4_union_ofGpcSet C hs, hps⟩

theorem dpSideCond_mono_cond {C₁ C₂ : Set FrameCond} (hsub : C₁ ⊆ C₂) {mode : DpMode}
    {G : NestedSequent Name Var Con Rel} {w u : Name}
    (h : dpSideCond C₁ mode G w u) : dpSideCond C₂ mode G w u := by
  have exists_propPath : ∀ {a b : Name},
      (∃ s : SetRel.PathWord, G.PropPath a s b) →
      G.PropPathLang a ((s5 ∪ SetRel.PathGrammar.ofGpcSet (gpcSet C₂)).lang [.fwd]) b := by
    rintro a b ⟨s, hp⟩
    rw [NestedSequent.propPathLang_def]
    refine ⟨s, ?_, hp⟩
    rw [s5_union_ofGpcSet_lang_eq_univ]
    trivial
  have hgram : (SetRel.PathGrammar.ofGpcSet (gpcSet C₁)) ⊆
      (SetRel.PathGrammar.ofGpcSet (gpcSet C₂)) :=
    SetRel.PathGrammar.ofGpcSet_mono fun α hα ↦ by
      obtain ⟨n, k, hnk, rfl⟩ := mem_gpcSet_iff.mp hα
      exact mem_gpcSet_iff.mpr ⟨n, k, hsub hnk, rfl⟩
  rw [dpSideCond_def] at h ⊢
  rcases h with ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩ | ⟨hid, hdd, hp⟩
  · rw [NestedSequent.propPathLang_def] at hp
    obtain ⟨s, _, hps⟩ := hp
    exact Or.inl ⟨hsub hid, hsub hdd, exists_propPath ⟨s, hps⟩⟩
  · by_cases hdd₂ : FrameCond.dd ∈ C₂
    · cases mode <;>
        · dsimp only at hp
          rw [NestedSequent.propPathLang_def] at hp
          obtain ⟨s, _, hps⟩ := hp
          exact Or.inl ⟨hsub hid, hdd₂, exists_propPath ⟨s, hps⟩⟩
    · refine Or.inr (Or.inl ⟨hsub hid, hdd₂, ?_⟩)
      cases mode <;> dsimp only at hp ⊢ <;> rw [NestedSequent.propPathLang_def] at hp ⊢
      · obtain ⟨s, hs, hps⟩ := hp
        exact ⟨s, SetRel.PathGrammar.lang_mono (Set.union_subset_union_right _ hgram) [.fwd] hs,
          hps⟩
      · obtain ⟨s, hs, hps⟩ := hp
        simp only [mem_kleeneFwd_iff] at hs ⊢
        obtain ⟨ws, hws, rfl⟩ := hs
        exact ⟨ws.flatten, ⟨ws, fun p hp' ↦
          SetRel.PathGrammar.lang_mono hgram [.fwd] (hws p hp'), rfl⟩, hps⟩
  · by_cases hid₂ : FrameCond.id ∈ C₂
    · cases mode <;>
        · dsimp only at hp
          rw [NestedSequent.propPathLang_def] at hp
          obtain ⟨s, _, hps⟩ := hp
          exact Or.inl ⟨hid₂, hsub hdd, exists_propPath ⟨s, hps⟩⟩
    · refine Or.inr (Or.inr ⟨hid₂, hsub hdd, ?_⟩)
      cases mode <;> dsimp only at hp ⊢ <;> rw [NestedSequent.propPathLang_def] at hp ⊢
      · obtain ⟨s, hs, hps⟩ := hp
        exact ⟨s, SetRel.PathGrammar.lang_mono (Set.union_subset_union_right _ hgram) [.bwd] hs,
          hps⟩
      · obtain ⟨s, hs, hps⟩ := hp
        simp only [mem_kleeneBwd_iff] at hs ⊢
        obtain ⟨ws, hws, rfl⟩ := hs
        exact ⟨ws.flatten, ⟨ws, fun p hp' ↦
          SetRel.PathGrammar.lang_mono hgram [.bwd] (hws p hp'), rfl⟩, hps⟩

/-- Every node in a nested sequent is connected to the root by a forward-only propagation path. -/
theorem NestedSequent.exists_fwd_propPath_from_root :
    ∀ (G : NestedSequent Name Var Con Rel) {u : Name},
      u ∈ G.names → ∃ s : SetRel.PathWord, G.PropPath G.name s u
  | .node w sg fs cs, u, hu => by
    have ih : ∀ H ∈ cs, ∀ {v}, v ∈ H.names → ∃ s : SetRel.PathWord, H.PropPath H.name s v :=
      fun H _ _ hv ↦ exists_fwd_propPath_from_root H hv
    rw [names_node, List.mem_cons] at hu
    rcases hu with rfl | hu
    · refine ⟨[], ?_⟩
      rw [propPath_nil_iff, name_node]
      exact ⟨by simp, rfl⟩
    · rw [List.mem_flatMap] at hu
      obtain ⟨H, hH, huH⟩ := hu
      obtain ⟨s, hs⟩ := ih H hH huH
      have hroot : (NestedSequent.node w sg fs cs).PropPath w [.fwd] H.name := by
        rw [propPath_singleton_iff, SetRel.letterRel_fwd, mem_edges_node]
        exact Or.inl ⟨rfl, H, hH, rfl⟩
      have hs' : (NestedSequent.node w sg fs cs).PropPath H.name s u := by
        refine propPath_mono (fun z hz ↦ ?_) (fun p hp ↦ ?_) hs
        · rw [names_node]; exact List.mem_cons_of_mem w (List.mem_flatMap.mpr ⟨H, hH, hz⟩)
        · rw [mem_edges_node]; exact Or.inr ⟨H, hH, hp⟩
      refine ⟨.fwd :: s, ?_⟩
      rw [name_node, show (.fwd :: s : SetRel.PathWord) = [.fwd] ++ s from rfl, propPath_append_iff]
      exact ⟨H.name, hroot, hs'⟩

/-- Every pair of component names in a nested sequent is connected by a propagation path. -/
theorem NestedSequent.exists_propPath_of_mem_names (G : NestedSequent Name Var Con Rel)
    {w u : Name} (hw : w ∈ G.names) (hu : u ∈ G.names) :
    ∃ s : SetRel.PathWord, G.PropPath w s u := by
  obtain ⟨s₁, hs₁⟩ := G.exists_fwd_propPath_from_root hw
  obtain ⟨s₂, hs₂⟩ := G.exists_fwd_propPath_from_root hu
  refine ⟨s₁.converse ++ s₂, ?_⟩
  rw [G.propPath_append_iff]
  exact ⟨G.name, (G.propPath_converse_iff G.name w s₁).mp hs₁, hs₂⟩

end

end SideConditionsAndConnectivity

section NestedCalculus

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

@[expose] public section

/-- Height-indexed derivability `NQ°.K(C) ⊢_h G` in the nested sequent calculus
(`fig:nested-calculi` and `def:nested-systems`), parameterized by frame conditions `C` and
domain-propagation mode `mode`. Initial axioms (`ax`) hold at any height upper bound `h`, while
unary/binary rules increment the height bound by `1`. -/
inductive Derivable [DecidableEq Name] (C : Set FrameCond) (mode : DpMode) :
    ℕ → NestedSequent Name Var Con Rel → Prop
  /-- Initial rule `ax`: complementary literals `L, ¬̇L` in some component of a well-named
  sequent. -/
  | ax {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (sg : List (Term Var Con))
      (fs : List (Formula Var Con Rel 0)) (φ : Formula Var Con Rel 0) :
      G.WellNamed → (w, sg, fs) ∈ G.vertices → φ ∈ fs → φ.IsLiteral → φ.neg ∈ fs →
      Derivable C mode h G
  /-- Disjunction rule `∨` (removing): derives `concl ≡ base ⊕_w (φ ∨ ψ)` from
  `base ⊕_w φ ⊕_w ψ`. -/
  | or {h : ℕ} (w : Name) (φ ψ : Formula Var Con Rel 0)
      (base concl : NestedSequent Name Var Con Rel) :
      w ∈ base.names → NodeEqv concl (base.addForm w (φ.or ψ)) →
      Derivable C mode h ((base.addForm w φ).addForm w ψ) →
      Derivable C mode (h + 1) concl
  /-- Conjunction rule `∧` (removing): derives `concl ≡ base ⊕_w (φ ∧ ψ)` from
  `base ⊕_w φ` and `base ⊕_w ψ`. -/
  | and {h : ℕ} (w : Name) (φ ψ : Formula Var Con Rel 0)
      (base concl : NestedSequent Name Var Con Rel) :
      w ∈ base.names → NodeEqv concl (base.addForm w (φ.and ψ)) →
      Derivable C mode h (base.addForm w φ) →
      Derivable C mode h (base.addForm w ψ) →
      Derivable C mode (h + 1) concl
  /-- Existential quantifier rule `∃` (cumulative): `∃ x ψ ∈ fs_w` and `t ∈ sg_w` allow bottom-up
  instantiation `ψ(t/x)` at `w`. -/
  | ex {h : ℕ} (w : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
      (t : Term Var Con) (ψ : Formula Var Con Rel 1) (concl : NestedSequent Name Var Con Rel) :
      (w, sg, fs) ∈ concl.vertices → t ∈ sg → ψ.ex ∈ fs →
      Derivable C mode h (concl.addForm w (ψ.open0 t)) →
      Derivable C mode (h + 1) concl
  /-- Universal quantifier rule `∀` (removing, fresh `y ∉ concl.freeVars`): derives
  `concl ≡ base ⊕_w (∀ x ψ)` from `base ⊕_w (y, ψ(y/x))`. -/
  | all {h : ℕ} (w : Name) (y : Var) (ψ : Formula Var Con Rel 1)
      (base concl : NestedSequent Name Var Con Rel) :
      w ∈ base.names → NodeEqv concl (base.addForm w ψ.all) → y ∉ concl.freeVars →
      Derivable C mode h ((base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))) →
      Derivable C mode (h + 1) concl
  /-- Modal possibility reachability rule `◇` (cumulative): propagates `φ` from `w` (containing
  `◇ φ`) to `u` along a path in `L_{S(G)}(R)`. -/
  | dia {h : ℕ} (w u : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
      (φ : Formula Var Con Rel 0) (concl : NestedSequent Name Var Con Rel) :
      (w, sg, fs) ∈ concl.vertices → φ.dia ∈ fs → u ∈ concl.names →
      concl.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u →
      Derivable C mode h (concl.addForm u φ) →
      Derivable C mode (h + 1) concl
  /-- Modal necessity rule `□` (removing, fresh `u ∉ base.names`): derives
  `concl ≡ base ⊕_w (□ φ)` from `base ⊕_w [φ]_u`. -/
  | box {h : ℕ} (w u : Name) (φ : Formula Var Con Rel 0)
      (base concl : NestedSequent Name Var Con Rel) :
      w ∈ base.names → NodeEqv concl (base.addForm w φ.box) → u ∉ base.names →
      Derivable C mode h (base.addChild w (.node u [] [φ] [])) →
      Derivable C mode (h + 1) concl
  /-- Inequality reflexivity rule `ref_≠` (cumulative): introduces `t ≠ t` into component `w`. -/
  | nidref {h : ℕ} (w : Name) (t : Term Var Con) (concl : NestedSequent Name Var Con Rel) :
      w ∈ concl.names →
      Derivable C mode h (concl.addForm w (.neq (.free t) (.free t))) →
      Derivable C mode (h + 1) concl
  /-- Negative-literal replacement rule `rep_≠` (cumulative): `t ≠ s` and `N(t/z)` in component
  `w` allow introducing `N(s/z)` at `w`. -/
  | idrep {h : ℕ} (w : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
      (t s : Term Var Con) (N : Formula Var Con Rel 1)
      (concl : NestedSequent Name Var Con Rel) :
      (w, sg, fs) ∈ concl.vertices → (.neq (.free t) (.free s)) ∈ fs →
      N.IsNegLiteral → N.open0 t ∈ fs →
      Derivable C mode h (concl.addForm w (N.open0 s)) →
      Derivable C mode (h + 1) concl
  /-- Domain replacement rule `rep_d` (cumulative): `t ∈ sg_w` and `t ≠ s ∈ fs_w` allow
  introducing `s` into `sg_w`. -/
  | drep {h : ℕ} (w : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
      (t s : Term Var Con) (concl : NestedSequent Name Var Con Rel) :
      (w, sg, fs) ∈ concl.vertices → t ∈ sg → (.neq (.free t) (.free s)) ∈ fs →
      Derivable C mode h (concl.addTerm w s) →
      Derivable C mode (h + 1) concl
  /-- Global rigidity of inequality `rig_≠` (cumulative): `s ≠ t` at `w` spreads to `u ≠ w`. -/
  | idrig {h : ℕ} (w u : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
      (s t : Term Var Con) (concl : NestedSequent Name Var Con Rel) :
      (w, sg, fs) ∈ concl.vertices → (.neq (.free s) (.free t)) ∈ fs →
      u ∈ concl.names → w ≠ u →
      Derivable C mode h (concl.addForm u (.neq (.free s) (.free t))) →
      Derivable C mode (h + 1) concl
  /-- Domain propagation reachability rule `dp` (cumulative): propagates `t ∈ sg_w` to `u ≠ w`
  when `id ∈ C ∨ dd ∈ C` and `dpSideCond C mode concl w u` holds. -/
  | dp {h : ℕ} (w u : Name) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
      (t : Term Var Con) (concl : NestedSequent Name Var Con Rel) :
      (FrameCond.id ∈ C ∨ FrameCond.dd ∈ C) →
      (w, sg, fs) ∈ concl.vertices → t ∈ sg → u ∈ concl.names → w ≠ u →
      dpSideCond C mode concl w u →
      Derivable C mode h (concl.addTerm u t) →
      Derivable C mode (h + 1) concl
  /-- Seriality rule `d` (cumulative, fresh `u ∉ concl.names`): introduces `[∅]_u` at `w` when
  `.serial ∈ C`. -/
  | d {h : ℕ} (w u : Name) (concl : NestedSequent Name Var Con Rel) :
      FrameCond.serial ∈ C → w ∈ concl.names → u ∉ concl.names →
      Derivable C mode h (concl.addChild w (.node u [] [] [])) →
      Derivable C mode (h + 1) concl
  /-- Non-empty domain rule `ne` (cumulative, fresh `y ∉ concl.freeVars`): introduces variable `y`
  into `sg_w` when `.ne ∈ C`. -/
  | ne {h : ℕ} (w : Name) (y : Var) (concl : NestedSequent Name Var Con Rel) :
      FrameCond.ne ∈ C → w ∈ concl.names → y ∉ concl.freeVars →
      Derivable C mode h (concl.addTerm w (.fvar y)) →
      Derivable C mode (h + 1) concl
  /-- Classical domain rule `cd` (cumulative): introduces any term `t` into `sg_w` when
  `.cd ∈ C`. -/
  | cd {h : ℕ} (w : Name) (t : Term Var Con) (concl : NestedSequent Name Var Con Rel) :
      FrameCond.cd ∈ C → w ∈ concl.names →
      Derivable C mode h (concl.addTerm w t) →
      Derivable C mode (h + 1) concl

/-- Unbounded derivability `NQ°.K(C) ⊢ G` (`body-nested-systems2.tex:363`). -/
def Provable [DecidableEq Name] (C : Set FrameCond) (mode : DpMode)
    (G : NestedSequent Name Var Con Rel) : Prop :=
  ∃ h : ℕ, Derivable C mode h G

theorem provable_iff [DecidableEq Name] (C : Set FrameCond) (mode : DpMode)
    (G : NestedSequent Name Var Con Rel) :
    Provable C mode G ↔ ∃ h : ℕ, Derivable C mode h G := by
  conv_lhs => unfold Provable

end

end NestedCalculus

section StructuralProperties

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem sublist_flatMap_of_forall {α β : Type*} {f : α → List β}
    {l₁ l₂ : List α} (h : List.Forall₂ (fun a b ↦ (f a).Sublist (f b)) l₁ l₂) :
    (l₁.flatMap f).Sublist (l₂.flatMap f) := by
  induction h with
  | nil => simp
  | cons ha _ ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ha.append ih

private theorem names_sublist_addChild [DecidableEq Name] (w : Name)
    (H : NestedSequent Name Var Con Rel) :
    ∀ G : NestedSequent Name Var Con Rel, G.names.Sublist (G.addChild w H).names
  | .node u sg fs cs => by
    have ih : ∀ K ∈ cs, K.names.Sublist (K.addChild w H).names :=
      fun K _ ↦ names_sublist_addChild w H K
    by_cases h : u = w
    · subst h
      rw [NestedSequent.addChild_node_self, NestedSequent.names_node, NestedSequent.names_node,
        List.flatMap_cons]
      exact (List.sublist_append_right _ _).cons_cons u
    · rw [NestedSequent.addChild_node_ne h, NestedSequent.names_node, NestedSequent.names_node]
      refine List.Sublist.cons_cons u (sublist_flatMap_of_forall ?_)
      rw [List.forall₂_map_right_iff]
      exact List.forall₂_same.mpr ih

private theorem wellNamed_of_wellNamed_addChild [DecidableEq Name] {w : Name}
    {H G : NestedSequent Name Var Con Rel} (h : (G.addChild w H).WellNamed) : G.WellNamed := by
  rw [NestedSequent.wellNamed_iff] at h ⊢
  exact h.sublist (names_sublist_addChild w H G)

public section

/-- Every derivable nested sequent is well-named (`body-nested-systems2.tex:22`). -/
theorem Derivable.wellNamed [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} (d : Derivable C mode h G) : G.WellNamed := by
  induction d with
  | ax _ _ _ _ hwn _ _ _ _ => exact hwn
  | or _ _ _ _ _ _ heqv _ ih =>
    simp only [NestedSequent.wellNamed_addForm_iff] at ih
    exact heqv.wellNamed_iff.mpr (by simpa using ih)
  | and _ _ _ _ _ _ heqv _ _ ih₁ _ =>
    simp only [NestedSequent.wellNamed_addForm_iff] at ih₁
    exact heqv.wellNamed_iff.mpr (by simpa using ih₁)
  | ex _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addForm_iff] using ih
  | all _ _ _ _ _ _ heqv _ _ ih =>
    simp only [NestedSequent.wellNamed_addForm_iff, NestedSequent.wellNamed_addTerm_iff] at ih
    exact heqv.wellNamed_iff.mpr (by simpa using ih)
  | dia _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addForm_iff] using ih
  | box _ _ _ _ _ _ heqv _ _ ih =>
    exact heqv.wellNamed_iff.mpr
      ((NestedSequent.wellNamed_addForm_iff _ _ _).mpr (wellNamed_of_wellNamed_addChild ih))
  | nidref _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addForm_iff] using ih
  | idrep _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addForm_iff] using ih
  | drep _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addTerm_iff] using ih
  | idrig _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addForm_iff] using ih
  | dp _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addTerm_iff] using ih
  | d _ _ _ _ _ _ _ ih =>
    exact wellNamed_of_wellNamed_addChild ih
  | ne _ _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addTerm_iff] using ih
  | cd _ _ _ _ _ _ ih =>
    simpa only [NestedSequent.wellNamed_addTerm_iff] using ih

/-- Height monotonicity for nested sequent derivations: any height bound `h' ≥ h` suffices. -/
theorem Derivable.weaken_height [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h h' : ℕ} (hle : h ≤ h') {G : NestedSequent Name Var Con Rel}
    (d : Derivable C mode h G) : Derivable C mode h' G := by
  induction d generalizing h' with
  | ax w sg fs φ hwn hv hφ hlit hneg => exact Derivable.ax w sg fs φ hwn hv hφ hlit hneg
  | or w φ ψ base concl hw heqv _ ih =>
    cases h' with
    | zero => omega
    | succ h'' => exact Derivable.or w φ ψ base concl hw heqv (ih (Nat.le_of_succ_le_succ hle))
  | and w φ ψ base concl hw heqv _ _ ih₁ ih₂ =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.and w φ ψ base concl hw heqv
        (ih₁ (Nat.le_of_succ_le_succ hle)) (ih₂ (Nat.le_of_succ_le_succ hle))
  | ex w sg fs t ψ concl hv ht hex _ ih =>
    cases h' with
    | zero => omega
    | succ h'' => exact Derivable.ex w sg fs t ψ concl hv ht hex (ih (Nat.le_of_succ_le_succ hle))
  | all w y ψ base concl hw heqv hy _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.all w y ψ base concl hw heqv hy (ih (Nat.le_of_succ_le_succ hle))
  | dia w u sg fs φ concl hv hdia hu hpath _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.dia w u sg fs φ concl hv hdia hu hpath (ih (Nat.le_of_succ_le_succ hle))
  | box w u φ base concl hw heqv hu _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.box w u φ base concl hw heqv hu (ih (Nat.le_of_succ_le_succ hle))
  | nidref w t concl hw _ ih =>
    cases h' with
    | zero => omega
    | succ h'' => exact Derivable.nidref w t concl hw (ih (Nat.le_of_succ_le_succ hle))
  | idrep w sg fs t s N concl hv hneq hneg hN _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.idrep w sg fs t s N concl hv hneq hneg hN (ih (Nat.le_of_succ_le_succ hle))
  | drep w sg fs t s concl hv ht hneq _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.drep w sg fs t s concl hv ht hneq (ih (Nat.le_of_succ_le_succ hle))
  | idrig w u sg fs s t concl hv hneq hu hne _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.idrig w u sg fs s t concl hv hneq hu hne (ih (Nat.le_of_succ_le_succ hle))
  | dp w u sg fs t concl hdom hv ht hu hne hsc _ ih =>
    cases h' with
    | zero => omega
    | succ h'' =>
      exact Derivable.dp w u sg fs t concl hdom hv ht hu hne hsc (ih (Nat.le_of_succ_le_succ hle))
  | d w u concl hser hw hu _ ih =>
    cases h' with
    | zero => omega
    | succ h'' => exact Derivable.d w u concl hser hw hu (ih (Nat.le_of_succ_le_succ hle))
  | ne w y concl hne hw hy _ ih =>
    cases h' with
    | zero => omega
    | succ h'' => exact Derivable.ne w y concl hne hw hy (ih (Nat.le_of_succ_le_succ hle))
  | cd w t concl hcd hw _ ih =>
    cases h' with
    | zero => omega
    | succ h'' => exact Derivable.cd w t concl hcd hw (ih (Nat.le_of_succ_le_succ hle))

/-- Derivability is invariant (height-preservingly) under node-wise multiset equivalence
`NodeEqv`. -/
theorem Derivable.nodeEqv [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G₁ G₂ : NestedSequent Name Var Con Rel} (hEqv : NodeEqv G₁ G₂)
    (d : Derivable C mode h G₁) : Derivable C mode h G₂ := by
  induction d generalizing G₂ with
  | ax w sg fs φ hwn hv hφ hlit hneg =>
    obtain ⟨sg₂, fs₂, _, hfs, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.ax w sg₂ fs₂ φ (hEqv.wellNamed_iff.mp hwn) hv₂
      (hfs.mem_iff.mp hφ) hlit (hfs.mem_iff.mp hneg)
  | or w φ ψ base concl hw heqv dprem _ =>
    exact Derivable.or w φ ψ base G₂ hw (hEqv.symm.trans heqv) dprem
  | and w φ ψ base concl hw heqv d₁ d₂ _ _ =>
    exact Derivable.and w φ ψ base G₂ hw (hEqv.symm.trans heqv) d₁ d₂
  | ex w sg fs t ψ concl hv ht hex _ ih =>
    obtain ⟨sg₂, fs₂, hsg, hfs, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.ex w sg₂ fs₂ t ψ G₂ hv₂ (hsg.mem_iff.mp ht) (hfs.mem_iff.mp hex)
      (ih (hEqv.addForm w _))
  | all w y ψ base concl hw heqv hy dprem _ =>
    rw [hEqv.freeVars_eq] at hy
    exact Derivable.all w y ψ base G₂ hw (hEqv.symm.trans heqv) hy dprem
  | dia w u sg fs φ concl hv hdia hu hpath _ ih =>
    obtain ⟨sg₂, fs₂, _, hfs, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.dia w u sg₂ fs₂ φ G₂ hv₂ (hfs.mem_iff.mp hdia)
      (hEqv.names_perm.mem_iff.mp hu)
      ((NestedSequent.propPathLang_nodeEqv hEqv w u _).mp hpath)
      (ih (hEqv.addForm u _))
  | box w u φ base concl hw heqv hu dprem _ =>
    exact Derivable.box w u φ base G₂ hw (hEqv.symm.trans heqv) hu dprem
  | nidref w t concl hw _ ih =>
    exact Derivable.nidref w t G₂ (hEqv.names_perm.mem_iff.mp hw) (ih (hEqv.addForm w _))
  | idrep w sg fs t s N concl hv hneq hneg hN _ ih =>
    obtain ⟨sg₂, fs₂, _, hfs, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.idrep w sg₂ fs₂ t s N G₂ hv₂ (hfs.mem_iff.mp hneq) hneg
      (hfs.mem_iff.mp hN) (ih (hEqv.addForm w _))
  | drep w sg fs t s concl hv ht hneq _ ih =>
    obtain ⟨sg₂, fs₂, hsg, hfs, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.drep w sg₂ fs₂ t s G₂ hv₂ (hsg.mem_iff.mp ht) (hfs.mem_iff.mp hneq)
      (ih (hEqv.addTerm w _))
  | idrig w u sg fs s t concl hv hneq hu hne _ ih =>
    obtain ⟨sg₂, fs₂, _, hfs, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.idrig w u sg₂ fs₂ s t G₂ hv₂ (hfs.mem_iff.mp hneq)
      (hEqv.names_perm.mem_iff.mp hu) hne (ih (hEqv.addForm u _))
  | dp w u sg fs t concl hdom hv ht hu hne hsc _ ih =>
    obtain ⟨sg₂, fs₂, hsg, _, hv₂⟩ := hEqv.mem_vertices hv
    exact Derivable.dp w u sg₂ fs₂ t G₂ hdom hv₂ (hsg.mem_iff.mp ht)
      (hEqv.names_perm.mem_iff.mp hu) hne ((dpSideCond_nodeEqv hEqv w u).mp hsc)
      (ih (hEqv.addTerm u _))
  | d w u concl hser hw hu _ ih =>
    exact Derivable.d w u G₂ hser (hEqv.names_perm.mem_iff.mp hw)
      (mt hEqv.names_perm.mem_iff.mpr hu) (ih (hEqv.addChild w (.refl _)))
  | ne w y concl hne hw hy _ ih =>
    rw [hEqv.freeVars_eq] at hy
    exact Derivable.ne w y G₂ hne (hEqv.names_perm.mem_iff.mp hw) hy (ih (hEqv.addTerm w _))
  | cd w t concl hcd hw _ ih =>
    exact Derivable.cd w t G₂ hcd (hEqv.names_perm.mem_iff.mp hw) (ih (hEqv.addTerm w _))

private theorem renameName_eq_of_eqOn {g₁ g₂ : Name → Name} :
    ∀ {G : NestedSequent Name Var Con Rel},
      (∀ z ∈ G.names, g₁ z = g₂ z) → G.renameName g₁ = G.renameName g₂
  | .node w sg fs cs, h => by
    have ih : ∀ H ∈ cs, (∀ z ∈ H.names, g₁ z = g₂ z) → H.renameName g₁ = H.renameName g₂ :=
      fun H _ ↦ renameName_eq_of_eqOn
    rw [NestedSequent.renameName_node, NestedSequent.renameName_node]
    have hw : g₁ w = g₂ w := h w (by simp)
    rw [hw]
    congr 1
    refine List.map_congr_left fun H hH ↦ ih H hH fun z hz ↦ h z ?_
    rw [NestedSequent.names_node]
    exact List.mem_cons_of_mem w (List.mem_flatMap.mpr ⟨H, hH, hz⟩)

private theorem mem_vertices_renameName {g : Name → Name} :
    ∀ {G : NestedSequent Name Var Con Rel} {w sg fs},
      (w, sg, fs) ∈ G.vertices → (g w, sg, fs) ∈ (G.renameName g).vertices
  | .node u sg₀ fs₀ cs, w, sg, fs, hv => by
    have ih : ∀ H ∈ cs, ∀ {w sg fs},
        (w, sg, fs) ∈ H.vertices → (g w, sg, fs) ∈ (H.renameName g).vertices :=
      fun H _ ↦ mem_vertices_renameName
    rw [NestedSequent.mem_vertices_node, Prod.mk.injEq] at hv
    rw [NestedSequent.renameName_node, NestedSequent.mem_vertices_node]
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hvH⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨H.renameName g, List.mem_map_of_mem hH, ih H hH hvH⟩

private theorem injOn_insert_of_notMem {g : Name → Name} {l : List Name} {u u' : Name}
    [DecidableEq Name] (hinj : Set.InjOn g {z | z ∈ l}) (hu' : u' ∉ l.map g) :
    Set.InjOn (fun z ↦ if z = u then u' else g z) {z | z = u ∨ z ∈ l} := by
  intro a ha b hb heq
  dsimp only at heq
  rcases ha with hau | ha <;> rcases hb with hbu | hb
  · exact hau.trans hbu.symm
  · rw [hau, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at heq
    by_cases hbu' : b = u
    · exact hau.trans hbu'.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hbu' h)] at heq
      exact absurd (heq ▸ List.mem_map_of_mem hb) hu'
  · rw [hbu, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at heq
    by_cases hau' : a = u
    · exact hau'.trans hbu.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hau' h)] at heq
      exact absurd (heq.symm ▸ List.mem_map_of_mem ha) hu'
  · by_cases hau : a = u <;> by_cases hbu : b = u
    · exact hau.trans hbu.symm
    · rw [hau, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hbu h)] at heq
      exact absurd (heq ▸ List.mem_map_of_mem hb) hu'
    · rw [hbu, ite_eq_right_iff.mpr fun h ↦ False.elim (hau h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)] at heq
      exact absurd (heq.symm ▸ List.mem_map_of_mem ha) hu'
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hau h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hbu h)] at heq
      exact hinj ha hb heq

/-- Height-preserving injective renaming of component names in a derivation. -/
theorem Derivable.renameName [DecidableEq Name] [Infinite Name] {C : Set FrameCond}
    {mode : DpMode} :
    ∀ (h : ℕ) {G : NestedSequent Name Var Con Rel} (g : Name → Name),
      Set.InjOn g {z | z ∈ G.names} → Derivable C mode h G → Derivable C mode h (G.renameName g)
  | _, G, g, hinj, der => by
    cases der with
    | ax w sg fs φ hwn hv hφ hlit hneg =>
      exact Derivable.ax (g w) sg fs φ (hwn.renameName hinj) (mem_vertices_renameName hv)
        hφ hlit hneg
    | or w φ ψ base _ hw heqv dprem =>
      have hinj_base : Set.InjOn g {z | z ∈ base.names} := by
        intro a ha b hb hab
        exact hinj (heqv.names_perm.mem_iff.mpr (by simpa using ha))
          (heqv.names_perm.mem_iff.mpr (by simpa using hb)) hab
      have heqv' := NodeEqv.renameName g heqv
      rw [NestedSequent.renameName_addForm g w _ hinj_base hw] at heqv'
      have ih' := Derivable.renameName _ g (by simpa using hinj_base) dprem
      rw [NestedSequent.renameName_addForm g w ψ (by simpa using hinj_base) (by simp [hw]),
        NestedSequent.renameName_addForm g w φ hinj_base hw] at ih'
      exact Derivable.or (g w) φ ψ (base.renameName g) (G.renameName g)
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) heqv' ih'
    | and w φ ψ base _ hw heqv d₁ d₂ =>
      have hinj_base : Set.InjOn g {z | z ∈ base.names} := by
        intro a ha b hb hab
        exact hinj (heqv.names_perm.mem_iff.mpr (by simpa using ha))
          (heqv.names_perm.mem_iff.mpr (by simpa using hb)) hab
      have heqv' := NodeEqv.renameName g heqv
      rw [NestedSequent.renameName_addForm g w _ hinj_base hw] at heqv'
      have ih₁ := Derivable.renameName _ g (by simpa using hinj_base) d₁
      have ih₂ := Derivable.renameName _ g (by simpa using hinj_base) d₂
      rw [NestedSequent.renameName_addForm g w φ hinj_base hw] at ih₁
      rw [NestedSequent.renameName_addForm g w ψ hinj_base hw] at ih₂
      exact Derivable.and (g w) φ ψ (base.renameName g) (G.renameName g)
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) heqv' ih₁ ih₂
    | ex w sg fs t ψ _ hv ht hex dprem =>
      have hw : w ∈ G.names := G.fst_mem_names_of_mem_vertices hv
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addForm g w _ hinj hw] at ih
      exact Derivable.ex (g w) sg fs t ψ (G.renameName g) (mem_vertices_renameName hv) ht hex ih
    | all w y ψ base _ hw heqv hy dprem =>
      have hinj_base : Set.InjOn g {z | z ∈ base.names} := by
        intro a ha b hb hab
        exact hinj (heqv.names_perm.mem_iff.mpr (by simpa using ha))
          (heqv.names_perm.mem_iff.mpr (by simpa using hb)) hab
      have heqv' := NodeEqv.renameName g heqv
      rw [NestedSequent.renameName_addForm g w _ hinj_base hw] at heqv'
      have ih := Derivable.renameName _ g (by simpa using hinj_base) dprem
      rw [NestedSequent.renameName_addForm g w _ (by simpa using hinj_base) (by simp [hw]),
        NestedSequent.renameName_addTerm g w (.fvar y) hinj_base hw] at ih
      have hy' : y ∉ (G.renameName g).freeVars := by
        rwa [G.freeVars_renameName g]
      exact Derivable.all (g w) y ψ (base.renameName g) (G.renameName g)
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) heqv' hy' ih
    | dia w u sg fs φ _ hv hdia hu hpath dprem =>
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addForm g u φ hinj hu] at ih
      have hpath' : (G.renameName g).PropPathLang (g w)
          ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) (g u) := by
        rw [NestedSequent.propPathLang_def] at hpath ⊢
        obtain ⟨s, hs, hp⟩ := hpath
        exact ⟨s, hs, NestedSequent.propPath_renameName g hp⟩
      exact Derivable.dia (g w) (g u) sg fs φ (G.renameName g) (mem_vertices_renameName hv)
        hdia (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hu) hpath' ih
    | box w u φ base _ hw heqv hu dprem =>
      have hinj_base : Set.InjOn g {z | z ∈ base.names} := by
        intro a ha b hb hab
        exact hinj (heqv.names_perm.mem_iff.mpr (by simpa using ha))
          (heqv.names_perm.mem_iff.mpr (by simpa using hb)) hab
      obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset (base.renameName g).names.toFinset
      rw [List.mem_toFinset, NestedSequent.names_renameName] at hu'
      let g' : Name → Name := fun z ↦ if z = u then u' else g z
      have hsub_prem : {z | z ∈ (base.addChild w (.node u [] [φ] [])).names} ⊆
          {z | z = u ∨ z ∈ base.names} := by
        intro z hz
        rw [Set.mem_ofPred_eq, NestedSequent.mem_names_addChild] at hz
        rw [Set.mem_ofPred_eq]
        rcases hz with hz | ⟨_, hz⟩
        · exact Or.inr hz
        · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
          exact Or.inl hz
      have hinj' : Set.InjOn g' {z | z ∈ (base.addChild w (.node u [] [φ] [])).names} :=
        (injOn_insert_of_notMem hinj_base hu').mono hsub_prem
      have ih := Derivable.renameName _ g' hinj' dprem
      have hbase_eq : base.renameName g' = base.renameName g :=
        renameName_eq_of_eqOn fun z hz ↦ by
          simp only [g']
          exact ite_eq_right_iff.mpr fun hzu ↦ False.elim (hu (hzu ▸ hz))
      have hgw : g' w = g w := by
        simp only [g']
        exact ite_eq_right_iff.mpr fun hwu ↦ False.elim (hu (hwu ▸ hw))
      have hchild_eq : ((base.addChild w (.node u [] [φ] [])).renameName g') =
          (base.renameName g).addChild (g w) (.node u' [] [φ] []) := by
        rw [NestedSequent.renameName_addChild g' w (.node u [] [φ] [])
          (hinj_base.congr fun z hz ↦ by
            dsimp only [g']
            split_ifs with hzu
            · exact absurd (hzu ▸ hz) hu
            · rfl)
          hw, hbase_eq, hgw]
        simp [g']
      rw [hchild_eq] at ih
      have heqv' := NodeEqv.renameName g heqv
      rw [NestedSequent.renameName_addForm g w _ hinj_base hw] at heqv'
      have hu'_not : u' ∉ (base.renameName g).names := by
        rwa [NestedSequent.names_renameName]
      exact Derivable.box (g w) u' φ (base.renameName g) (G.renameName g)
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) heqv' hu'_not ih
    | nidref w t _ hw dprem =>
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addForm g w _ hinj hw] at ih
      exact Derivable.nidref (g w) t (G.renameName g)
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) ih
    | idrep w sg fs t s N _ hv hneq hneg hN dprem =>
      have hw : w ∈ G.names := G.fst_mem_names_of_mem_vertices hv
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addForm g w _ hinj hw] at ih
      exact Derivable.idrep (g w) sg fs t s N (G.renameName g) (mem_vertices_renameName hv)
        hneq hneg hN ih
    | drep w sg fs t s _ hv ht hneq dprem =>
      have hw : w ∈ G.names := G.fst_mem_names_of_mem_vertices hv
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addTerm g w _ hinj hw] at ih
      exact Derivable.drep (g w) sg fs t s (G.renameName g) (mem_vertices_renameName hv) ht hneq ih
    | idrig w u sg fs s t _ hv hneq hu hne dprem =>
      have hw : w ∈ G.names := G.fst_mem_names_of_mem_vertices hv
      have hgne : g w ≠ g u := fun hEq ↦ hne (hinj hw hu hEq)
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addForm g u _ hinj hu] at ih
      exact Derivable.idrig (g w) (g u) sg fs s t (G.renameName g) (mem_vertices_renameName hv)
        hneq (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hu) hgne ih
    | dp w u sg fs t _ hdom hv ht hu hne hsc dprem =>
      have hw : w ∈ G.names := G.fst_mem_names_of_mem_vertices hv
      have hgne : g w ≠ g u := fun hEq ↦ hne (hinj hw hu hEq)
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addTerm g u t hinj hu] at ih
      exact Derivable.dp (g w) (g u) sg fs t (G.renameName g) hdom (mem_vertices_renameName hv)
        ht (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hu) hgne
        (dpSideCond_renameName g hsc) ih
    | d w u _ hser hw hu dprem =>
      obtain ⟨u', hu'⟩ := Infinite.exists_notMem_finset (G.renameName g).names.toFinset
      rw [List.mem_toFinset, NestedSequent.names_renameName] at hu'
      let g' : Name → Name := fun z ↦ if z = u then u' else g z
      have hsub_prem : {z | z ∈ (G.addChild w (.node u [] [] [])).names} ⊆
          {z | z = u ∨ z ∈ G.names} := by
        intro z hz
        rw [Set.mem_ofPred_eq, NestedSequent.mem_names_addChild] at hz
        rw [Set.mem_ofPred_eq]
        rcases hz with hz | ⟨_, hz⟩
        · exact Or.inr hz
        · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
          exact Or.inl hz
      have hinj' : Set.InjOn g' {z | z ∈ (G.addChild w (.node u [] [] [])).names} :=
        (injOn_insert_of_notMem hinj hu').mono hsub_prem
      have ih := Derivable.renameName _ g' hinj' dprem
      have hG_eq : G.renameName g' = G.renameName g :=
        renameName_eq_of_eqOn fun z hz ↦ by
          simp only [g']
          exact ite_eq_right_iff.mpr fun hzu ↦ False.elim (hu (hzu ▸ hz))
      have hgw : g' w = g w := by
        simp only [g']
        exact ite_eq_right_iff.mpr fun hwu ↦ False.elim (hu (hwu ▸ hw))
      have hchild_eq : ((G.addChild w (.node u [] [] [])).renameName g') =
          (G.renameName g).addChild (g w) (.node u' [] [] []) := by
        rw [NestedSequent.renameName_addChild g' w (.node u [] [] [])
          (hinj.congr fun z hz ↦ by
            dsimp only [g']
            split_ifs with hzu
            · exact absurd (hzu ▸ hz) hu
            · rfl) hw,
          hG_eq, hgw]
        simp [g']
      rw [hchild_eq] at ih
      have hu'_not : u' ∉ (G.renameName g).names := by
        rwa [NestedSequent.names_renameName]
      exact Derivable.d (g w) u' (G.renameName g) hser
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) hu'_not ih
    | ne w y _ hne hw hy dprem =>
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addTerm g w (.fvar y) hinj hw] at ih
      have hy' : y ∉ (G.renameName g).freeVars := by
        rwa [G.freeVars_renameName g]
      exact Derivable.ne (g w) y (G.renameName g) hne
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) hy' ih
    | cd w t _ hcd hw dprem =>
      have ih := Derivable.renameName _ g (by simpa using hinj) dprem
      rw [NestedSequent.renameName_addTerm g w t hinj hw] at ih
      exact Derivable.cd (g w) t (G.renameName g) hcd
        (by rw [NestedSequent.names_renameName]; exact List.mem_map_of_mem hw) ih

/-- Monotonicity of derivability with respect to frame condition set inclusion `C₁ ⊆ C₂`. -/
theorem Derivable.mono_cond [DecidableEq Name] {C₁ C₂ : Set FrameCond} (hsub : C₁ ⊆ C₂)
    {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (d : Derivable C₁ mode h G) : Derivable C₂ mode h G := by
  have hgram : (SetRel.PathGrammar.ofGpcSet (gpcSet C₁)) ⊆
      (SetRel.PathGrammar.ofGpcSet (gpcSet C₂)) :=
    SetRel.PathGrammar.ofGpcSet_mono fun α hα ↦ by
      obtain ⟨n, k, hnk, rfl⟩ := mem_gpcSet_iff.mp hα
      exact mem_gpcSet_iff.mpr ⟨n, k, hsub hnk, rfl⟩
  induction d with
  | ax w sg fs φ hwn hv hφ hlit hneg => exact Derivable.ax w sg fs φ hwn hv hφ hlit hneg
  | or w φ ψ base concl hw heqv _ ih => exact Derivable.or w φ ψ base concl hw heqv ih
  | and w φ ψ base concl hw heqv _ _ ih₁ ih₂ =>
    exact Derivable.and w φ ψ base concl hw heqv ih₁ ih₂
  | ex w sg fs t ψ concl hv ht hex _ ih => exact Derivable.ex w sg fs t ψ concl hv ht hex ih
  | all w y ψ base concl hw heqv hy _ ih => exact Derivable.all w y ψ base concl hw heqv hy ih
  | dia w u sg fs φ concl hv hdia hu hpath _ ih =>
    rw [NestedSequent.propPathLang_def] at hpath
    obtain ⟨s, hs, hp⟩ := hpath
    refine Derivable.dia w u sg fs φ concl hv hdia hu ?_ ih
    rw [NestedSequent.propPathLang_def]
    exact ⟨s, SetRel.PathGrammar.lang_mono hgram [.fwd] hs, hp⟩
  | box w u φ base concl hw heqv hu _ ih => exact Derivable.box w u φ base concl hw heqv hu ih
  | nidref w t concl hw _ ih => exact Derivable.nidref w t concl hw ih
  | idrep w sg fs t s N concl hv hneq hneg hN _ ih =>
    exact Derivable.idrep w sg fs t s N concl hv hneq hneg hN ih
  | drep w sg fs t s concl hv ht hneq _ ih =>
    exact Derivable.drep w sg fs t s concl hv ht hneq ih
  | idrig w u sg fs s t concl hv hneq hu hne _ ih =>
    exact Derivable.idrig w u sg fs s t concl hv hneq hu hne ih
  | dp w u sg fs t concl hdom hv ht hu hne hsc _ ih =>
    exact Derivable.dp w u sg fs t concl (hdom.imp (fun h ↦ hsub h) (fun h ↦ hsub h))
      hv ht hu hne (dpSideCond_mono_cond hsub hsc) ih
  | d w u concl hser hw hu _ ih => exact Derivable.d w u concl (hsub hser) hw hu ih
  | ne w y concl hne hw hy _ ih => exact Derivable.ne w y concl (hsub hne) hw hy ih
  | cd w t concl hcd hw _ ih => exact Derivable.cd w t concl (hsub hcd) hw ih

/-- Every derivation in the repaired `DpMode.repaired` calculus embeds into `DpMode.literal`. -/
theorem Derivable.of_repaired [DecidableEq Name] {C : Set FrameCond} {h : ℕ}
    {G : NestedSequent Name Var Con Rel} (d : Derivable C .repaired h G) :
    Derivable C .literal h G := by
  induction d with
  | ax w sg fs φ hwn hv hφ hlit hneg => exact Derivable.ax w sg fs φ hwn hv hφ hlit hneg
  | or w φ ψ base concl hw heqv _ ih => exact Derivable.or w φ ψ base concl hw heqv ih
  | and w φ ψ base concl hw heqv _ _ ih₁ ih₂ =>
    exact Derivable.and w φ ψ base concl hw heqv ih₁ ih₂
  | ex w sg fs t ψ concl hv ht hex _ ih => exact Derivable.ex w sg fs t ψ concl hv ht hex ih
  | all w y ψ base concl hw heqv hy _ ih => exact Derivable.all w y ψ base concl hw heqv hy ih
  | dia w u sg fs φ concl hv hdia hu hpath _ ih =>
    exact Derivable.dia w u sg fs φ concl hv hdia hu hpath ih
  | box w u φ base concl hw heqv hu _ ih => exact Derivable.box w u φ base concl hw heqv hu ih
  | nidref w t concl hw _ ih => exact Derivable.nidref w t concl hw ih
  | idrep w sg fs t s N concl hv hneq hneg hN _ ih =>
    exact Derivable.idrep w sg fs t s N concl hv hneq hneg hN ih
  | drep w sg fs t s concl hv ht hneq _ ih =>
    exact Derivable.drep w sg fs t s concl hv ht hneq ih
  | idrig w u sg fs s t concl hv hneq hu hne _ ih =>
    exact Derivable.idrig w u sg fs s t concl hv hneq hu hne ih
  | dp w u sg fs t concl hdom hv ht hu hne hsc _ ih =>
    exact Derivable.dp w u sg fs t concl hdom hv ht hu hne (dpSideCond_of_repaired hsc) ih
  | d w u concl hser hw hu _ ih => exact Derivable.d w u concl hser hw hu ih
  | ne w y concl hne hw hy _ ih => exact Derivable.ne w y concl hne hw hy ih
  | cd w t concl hcd hw _ ih => exact Derivable.cd w t concl hcd hw ih

end

end StructuralProperties

section ExamplesAndRemark

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem term_subst_fvar_self (x : Var) (t : Term Var Con) : t.subst x (.fvar x) = t := by
  cases t with
  | fvar y =>
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  | con _ => simp

private theorem scopedTerm_subst_fvar_self {n : ℕ} (x : Var) (u : ScopedTerm Var Con n) :
    ScopedTerm.subst x (.fvar x) u = u := by
  cases u with
  | inl _ => simp
  | inr t => simp [term_subst_fvar_self]

private theorem formula_subst_fvar_self (x : Var) :
    {n : ℕ} → (φ : Formula Var Con Rel n) → φ.subst x (.fvar x) = φ
  | _, .pred P ts | _, .npred P ts => by
    simp [scopedTerm_subst_fvar_self]
  | _, .eq _ _ | _, .neq _ _ => by
    simp [scopedTerm_subst_fvar_self]
  | _, .or φ ψ | _, .and φ ψ => by
    simp [formula_subst_fvar_self x φ, formula_subst_fvar_self x ψ]
  | _, .ex φ | _, .all φ | _, .dia φ | _, .box φ => by
    simp [formula_subst_fvar_self x φ]

private theorem addForm_node_self [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).addForm w φ = .node w sg (φ :: fs) cs := by
  rw [NestedSequent.addForm_def, NestedSequent.mapLocal_node_self]

private theorem addForm_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (φ : Formula Var Con Rel 0) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).addForm w φ =
      .node u sg fs (cs.map (NestedSequent.addForm w φ)) := by
  rw [NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hne]
  congr 1
  exact List.map_congr_left fun H _ ↦ (H.addForm_def w φ).symm

private theorem addTerm_node_self [DecidableEq Name] (w : Name) (t : Term Var Con)
    (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node w sg fs cs).addTerm w t = .node w (t :: sg) fs cs := by
  rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_node_self]

private theorem addTerm_node_ne [DecidableEq Name] {u w : Name} (hne : u ≠ w)
    (t : Term Var Con) (sg : List (Term Var Con)) (fs : List (Formula Var Con Rel 0))
    (cs : List (NestedSequent Name Var Con Rel)) :
    (NestedSequent.node u sg fs cs).addTerm w t =
      .node u sg fs (cs.map (NestedSequent.addTerm w t)) := by
  rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_node_ne hne]
  congr 1
  exact List.map_congr_left fun H _ ↦ (H.addTerm_def w t).symm

public section

/-- Example 3.2 left (`body-nested-systems2.tex:371-392`): when `FrameCond.dd ∈ C`, the Barcan
Formula instance `(∃ x ◇ (¬ P(x))) ∨ □ ∀ x P(x)` is derivable in `NQ°.K(C)`. -/
theorem ex_bf_derivable (C : Set FrameCond) (mode : DpMode)
    (hdd : FrameCond.dd ∈ C) (P : Rel 1) (y : Var) :
    let exDia : Formula Var Con Rel 0 := .ex (.dia (.npred P (fun _ ↦ .bvar 0)))
    let boxAll : Formula Var Con Rel 0 := .box (.all (.pred P (fun _ ↦ .bvar 0)))
    Derivable C mode 6 (.node (0 : ℕ) [] [exDia.or boxAll] []) := by
  intro exDia boxAll
  let py : Formula Var Con Rel 0 := .pred P (fun _ ↦ .free (.fvar y))
  let npy : Formula Var Con Rel 0 := .npred P (fun _ ↦ .free (.fvar y))
  let allP : Formula Var Con Rel 0 := .all (.pred P (fun _ ↦ .bvar 0))
  let G1 : NestedSequent ℕ Var Con Rel := .node 0 [] [exDia, boxAll] []
  let G2 : NestedSequent ℕ Var Con Rel := .node 0 [] [exDia] [.node 1 [] [allP] []]
  let G3 : NestedSequent ℕ Var Con Rel := .node 0 [] [exDia] [.node 1 [.fvar y] [py] []]
  let G4 : NestedSequent ℕ Var Con Rel :=
    .node 0 [.fvar y] [exDia] [.node 1 [.fvar y] [py] []]
  let G5 : NestedSequent ℕ Var Con Rel :=
    .node 0 [.fvar y] [npy.dia, exDia] [.node 1 [.fvar y] [py] []]
  let G6 : NestedSequent ℕ Var Con Rel :=
    .node 0 [.fvar y] [npy.dia, exDia] [.node 1 [.fvar y] [npy, py] []]
  have hax : Derivable C mode 0 G6 :=
    Derivable.ax 1 [.fvar y] [npy, py] py (by rw [NestedSequent.wellNamed_iff]; simp [G6])
      (by simp [G6]) (by simp) (by simp [py]) (by simp [py, npy])
  have hdia : Derivable C mode 1 G5 := by
    have hpath : G5.PropPathLang 0 ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) 1 := by
      rw [NestedSequent.propPathLang_def]
      refine ⟨[.fwd], SetRel.PathGrammar.self_mem_lang _ _, ?_⟩
      rw [G5.propPath_singleton_iff, SetRel.letterRel_fwd, NestedSequent.mem_edges_node]
      exact Or.inl ⟨rfl, .node 1 [.fvar y] [py] [], List.mem_cons_self, by simp⟩
    have hprem : G5.addForm 1 npy = G6 := by
      simp [G5, G6, addForm_node_ne (by decide : (0 : ℕ) ≠ 1), addForm_node_self]
    exact Derivable.dia 0 1 [.fvar y] [npy.dia, exDia] npy G5 (by simp [G5]) (by simp)
      (by simp [G5]) hpath (hprem ▸ hax)
  have hex : Derivable C mode 2 G4 := by
    have hprem :
        G4.addForm 0 ((Formula.dia (.npred P (fun _ ↦ .bvar 0))).open0 (.fvar y)) = G5 := by
      simp [G4, G5, npy, addForm_node_self]
    exact Derivable.ex 0 [.fvar y] [exDia] (.fvar y) (.dia (.npred P (fun _ ↦ .bvar 0))) G4
      (by simp [G4]) (by simp) (by simp [exDia]) (hprem ▸ hdia)
  have hdp : Derivable C mode 3 G3 := by
    have hside : dpSideCond C mode G3 1 0 := by
      have hp_bwd : G3.PropPath 1 [.bwd] 0 := by
        rw [G3.propPath_singleton_iff, SetRel.letterRel_bwd, SetRel.mem_inv,
          NestedSequent.mem_edges_node]
        exact Or.inl ⟨rfl, .node 1 [.fvar y] [py] [], List.mem_cons_self, by simp⟩
      rw [dpSideCond_def]
      by_cases hid : FrameCond.id ∈ C
      · refine Or.inl ⟨hid, hdd, ?_⟩
        rw [NestedSequent.propPathLang_def]
        exact ⟨[.bwd], by rw [s5_union_ofGpcSet_lang_eq_univ]; trivial, hp_bwd⟩
      · refine Or.inr (Or.inr ⟨hid, hdd, ?_⟩)
        cases mode <;> dsimp only <;> rw [NestedSequent.propPathLang_def]
        · exact ⟨[.bwd], SetRel.PathGrammar.lang_mono Set.subset_union_left [.bwd]
            (SetRel.PathGrammar.self_mem_lang _ _), hp_bwd⟩
        · exact ⟨[.bwd], ofGpcSet_lang_bwd_subset_kleeneBwd C (bwd_mem_ofGpcSet_lang C), hp_bwd⟩
    have hprem : G3.addTerm 0 (.fvar y) = G4 := by simp [G3, G4, addTerm_node_self]
    exact Derivable.dp 1 0 [.fvar y] [py] (.fvar y) G3 (Or.inr hdd) (by simp [G3]) (by simp)
      (by simp [G3]) (by decide) hside (hprem ▸ hex)
  have hall : Derivable C mode 4 G2 := by
    let baseAll : NestedSequent ℕ Var Con Rel := .node 0 [] [exDia] [.node 1 [] [] []]
    have hconcl : NodeEqv G2 (baseAll.addForm 1 allP) := by
      rw [addForm_node_ne (by decide : (0 : ℕ) ≠ 1), List.map_singleton, addForm_node_self]
      exact NodeEqv.refl _
    have hy : y ∉ G2.freeVars := by
      simp [G2, exDia, allP]
    have hprem : (baseAll.addTerm 1 (.fvar y)).addForm 1
        ((Formula.pred P (fun _ ↦ .bvar 0)).open0 (.fvar y)) = G3 := by
      simp [baseAll, G3, py, addTerm_node_ne (by decide : (0 : ℕ) ≠ 1), addTerm_node_self,
        addForm_node_ne (by decide : (0 : ℕ) ≠ 1), addForm_node_self]
    exact Derivable.all 1 y (.pred P (fun _ ↦ .bvar 0)) baseAll G2
      (by simp [baseAll]) hconcl hy (hprem ▸ hdp)
  have hbox : Derivable C mode 5 G1 := by
    let baseBox : NestedSequent ℕ Var Con Rel := .node 0 [] [exDia] []
    have hconcl : NodeEqv G1 (baseBox.addForm 0 boxAll) := by
      rw [addForm_node_self]
      exact NodeEqv.node 0 List.Perm.rfl (List.Perm.swap boxAll exDia []) .nil List.Perm.rfl
    have hprem : baseBox.addChild 0 (.node 1 [] [allP] []) = G2 := by
      simp [baseBox, G2]
    exact Derivable.box 0 1 allP baseBox G1 (by simp [baseBox]) hconcl (by simp [baseBox])
      (hprem ▸ hall)
  have hor : Derivable C mode 6 (.node (0 : ℕ) [] [exDia.or boxAll] []) := by
    let baseOr : NestedSequent ℕ Var Con Rel := .node 0 [] [] []
    have hconcl : NodeEqv (.node (0 : ℕ) [] [exDia.or boxAll] [])
        (baseOr.addForm 0 (exDia.or boxAll)) := by
      rw [addForm_node_self]
      exact NodeEqv.refl _
    have heqvPrem : NodeEqv G1 ((baseOr.addForm 0 exDia).addForm 0 boxAll) := by
      simp only [baseOr, G1, addForm_node_self]
      exact NodeEqv.node 0 List.Perm.rfl (List.Perm.swap boxAll exDia []) .nil List.Perm.rfl
    exact Derivable.or 0 exDia boxAll baseOr (.node 0 [] [exDia.or boxAll] [])
      (by simp [baseOr]) hconcl (hbox.nodeEqv heqvPrem)
  exact hor

/-- Example 3.2 right (`body-nested-systems2.tex:396-411`): when `FrameCond.id ∈ C`, the Converse
Barcan Formula instance `(◇ ∃ x (¬ P(x))) ∨ ∀ x □ P(x)` is derivable in `NQ°.K(C)`. -/
theorem ex_cbf_derivable (C : Set FrameCond) (mode : DpMode)
    (hid : FrameCond.id ∈ C) (P : Rel 1) (y : Var) :
    let diaEx : Formula Var Con Rel 0 := .dia (.ex (.npred P (fun _ ↦ .bvar 0)))
    let allBox : Formula Var Con Rel 0 := .all (.box (.pred P (fun _ ↦ .bvar 0)))
    Derivable C mode 6 (.node (0 : ℕ) [] [diaEx.or allBox] []) := by
  intro diaEx allBox
  let py : Formula Var Con Rel 0 := .pred P (fun _ ↦ .free (.fvar y))
  let npy : Formula Var Con Rel 0 := .npred P (fun _ ↦ .free (.fvar y))
  let exNP : Formula Var Con Rel 0 := .ex (.npred P (fun _ ↦ .bvar 0))
  let G1 : NestedSequent ℕ Var Con Rel := .node 0 [] [diaEx, allBox] []
  let G2 : NestedSequent ℕ Var Con Rel := .node 0 [.fvar y] [diaEx, py.box] []
  let G3 : NestedSequent ℕ Var Con Rel := .node 0 [.fvar y] [diaEx] [.node 1 [] [py] []]
  let G4 : NestedSequent ℕ Var Con Rel := .node 0 [.fvar y] [diaEx] [.node 1 [.fvar y] [py] []]
  let G5 : NestedSequent ℕ Var Con Rel :=
    .node 0 [.fvar y] [diaEx] [.node 1 [.fvar y] [exNP, py] []]
  let G6 : NestedSequent ℕ Var Con Rel :=
    .node 0 [.fvar y] [diaEx] [.node 1 [.fvar y] [npy, exNP, py] []]
  have hax : Derivable C mode 0 G6 :=
    Derivable.ax 1 [.fvar y] [npy, exNP, py] py (by rw [NestedSequent.wellNamed_iff]; simp [G6])
      (by simp [G6]) (by simp) (by simp [py]) (by simp [py, npy])
  have hex : Derivable C mode 1 G5 := by
    have hprem : G5.addForm 1 ((Formula.npred P (fun _ ↦ .bvar 0)).open0 (.fvar y)) = G6 := by
      simp [G5, G6, npy, addForm_node_ne (by decide : (0 : ℕ) ≠ 1), addForm_node_self]
    exact Derivable.ex 1 [.fvar y] [exNP, py] (.fvar y) (.npred P (fun _ ↦ .bvar 0)) G5
      (by simp [G5]) (by simp) (by simp [exNP]) (hprem ▸ hax)
  have hdia : Derivable C mode 2 G4 := by
    have hpath : G4.PropPathLang 0 ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) 1 := by
      rw [NestedSequent.propPathLang_def]
      refine ⟨[.fwd], SetRel.PathGrammar.self_mem_lang _ _, ?_⟩
      rw [G4.propPath_singleton_iff, SetRel.letterRel_fwd, NestedSequent.mem_edges_node]
      exact Or.inl ⟨rfl, .node 1 [.fvar y] [py] [], List.mem_cons_self, by simp⟩
    have hprem : G4.addForm 1 exNP = G5 := by
      simp [G4, G5, addForm_node_ne (by decide : (0 : ℕ) ≠ 1), addForm_node_self]
    exact Derivable.dia 0 1 [.fvar y] [diaEx] exNP G4 (by simp [G4]) (by simp [diaEx, exNP])
      (by simp [G4]) hpath (hprem ▸ hex)
  have hdp : Derivable C mode 3 G3 := by
    have hside : dpSideCond C mode G3 0 1 := by
      have hp_fwd : G3.PropPath 0 [.fwd] 1 := by
        rw [G3.propPath_singleton_iff, SetRel.letterRel_fwd, NestedSequent.mem_edges_node]
        exact Or.inl ⟨rfl, .node 1 [] [py] [], List.mem_cons_self, by simp⟩
      rw [dpSideCond_def]
      by_cases hdd : FrameCond.dd ∈ C
      · refine Or.inl ⟨hid, hdd, ?_⟩
        rw [NestedSequent.propPathLang_def]
        exact ⟨[.fwd], by rw [s5_union_ofGpcSet_lang_eq_univ]; trivial, hp_fwd⟩
      · refine Or.inr (Or.inl ⟨hid, hdd, ?_⟩)
        cases mode <;> dsimp only <;> rw [NestedSequent.propPathLang_def]
        · exact ⟨[.fwd], SetRel.PathGrammar.lang_mono Set.subset_union_left [.fwd]
            (SetRel.PathGrammar.self_mem_lang _ _), hp_fwd⟩
        · exact ⟨[.fwd], ofGpcSet_lang_fwd_subset_kleeneFwd C (fwd_mem_ofGpcSet_lang C), hp_fwd⟩
    have hprem : G3.addTerm 1 (.fvar y) = G4 := by
      simp [G3, G4, addTerm_node_ne (by decide : (0 : ℕ) ≠ 1), addTerm_node_self]
    exact Derivable.dp 0 1 [.fvar y] [diaEx] (.fvar y) G3 (Or.inl hid) (by simp [G3]) (by simp)
      (by simp [G3]) (by decide) hside (hprem ▸ hdia)
  have hbox : Derivable C mode 4 G2 := by
    let baseBox : NestedSequent ℕ Var Con Rel := .node 0 [.fvar y] [diaEx] []
    have hconcl : NodeEqv G2 (baseBox.addForm 0 py.box) := by
      rw [addForm_node_self]
      exact NodeEqv.node 0 List.Perm.rfl (List.Perm.swap py.box diaEx []) .nil List.Perm.rfl
    have hprem : baseBox.addChild 0 (.node 1 [] [py] []) = G3 := by
      simp [baseBox, G3]
    exact Derivable.box 0 1 py baseBox G2 (by simp [baseBox]) hconcl (by simp [baseBox])
      (hprem ▸ hdp)
  have hall : Derivable C mode 5 G1 := by
    let baseAll : NestedSequent ℕ Var Con Rel := .node 0 [] [diaEx] []
    have hconcl : NodeEqv G1 (baseAll.addForm 0 allBox) := by
      rw [addForm_node_self]
      exact NodeEqv.node 0 List.Perm.rfl (List.Perm.swap allBox diaEx []) .nil List.Perm.rfl
    have hy : y ∉ G1.freeVars := by
      simp [G1, diaEx, allBox]
    have heqvPrem : NodeEqv G2 ((baseAll.addTerm 0 (.fvar y)).addForm 0
        ((Formula.box (.pred P (fun _ ↦ .bvar 0))).open0 (.fvar y))) := by
      simp only [baseAll, G2, addTerm_node_self, addForm_node_self, Formula.openAt_box,
        Formula.openAt_pred, ScopedTerm.openAt_inl_self]
      exact NodeEqv.node 0 List.Perm.rfl (List.Perm.swap py.box diaEx []) .nil List.Perm.rfl
    exact Derivable.all 0 y (.box (.pred P (fun _ ↦ .bvar 0))) baseAll G1
      (by simp [baseAll]) hconcl hy (hbox.nodeEqv heqvPrem)
  have hor : Derivable C mode 6 (.node (0 : ℕ) [] [diaEx.or allBox] []) := by
    let baseOr : NestedSequent ℕ Var Con Rel := .node 0 [] [] []
    have hconcl : NodeEqv (.node (0 : ℕ) [] [diaEx.or allBox] [])
        (baseOr.addForm 0 (diaEx.or allBox)) := by
      rw [addForm_node_self]
      exact NodeEqv.refl _
    have heqvPrem : NodeEqv G1 ((baseOr.addForm 0 diaEx).addForm 0 allBox) := by
      simp only [baseOr, G1, addForm_node_self]
      exact NodeEqv.node 0 List.Perm.rfl (List.Perm.swap allBox diaEx []) .nil List.Perm.rfl
    exact Derivable.or 0 diaEx allBox baseOr (.node 0 [] [diaEx.or allBox] [])
      (by simp [baseOr]) hconcl (hall.nodeEqv heqvPrem)
  exact hor

/-- Remark 3.1 (`rmk:all-rule-subsumes-EBR`, `body-nested-systems2.tex:273-274`): when the
premise of `Derivable.all` generalizes the leaf formula `ψ` inside a chain-shaped sequent
`base ⊕_w (y, ψ)` (`y ∉ base.freeVars` and `y ∉ ψ.freeVars \ {x}`), a single `all` step yields
`base ⊕_w ∀ x (ψ.abs0 x)`, subsuming the Extended Barcan Rule `EBR`. -/
theorem rmk_all_rule_subsumes_EBR [DecidableEq Name] (C : Set FrameCond) (mode : DpMode)
    {h : ℕ} (w : Name) (x : Var) (ψ : Formula Var Con Rel 0)
    (base : NestedSequent Name Var Con Rel) (hw : w ∈ base.names)
    (hx : x ∉ base.freeVars)
    (dprem : Derivable C mode h ((base.addTerm w (.fvar x)).addForm w ψ)) :
    Derivable C mode (h + 1) (base.addForm w (ψ.abs0 x).all) := by
  have hx' : x ∉ (base.addForm w (ψ.abs0 x).all).freeVars := by
    intro hmem
    rcases base.freeVars_addForm_subset w (ψ.abs0 x).all hmem with hbase | hψ
    · exact hx hbase
    · simp only [Formula.freeVars_all, Formula.freeVars_absAt, Set.mem_sdiff,
        Set.mem_singleton_iff] at hψ
      exact hψ.2 True.intro
  have hopen : (ψ.abs0 x).open0 (.fvar x) = ψ := by
    simp [formula_subst_fvar_self]
  rw [← hopen] at dprem
  exact Derivable.all w x (ψ.abs0 x) base (base.addForm w (ψ.abs0 x).all) hw (NodeEqv.refl _)
    hx' dprem

end

end ExamplesAndRemark

end Papers.arxiv_2604_18403
