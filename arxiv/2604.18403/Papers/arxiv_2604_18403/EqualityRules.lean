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

public import Papers.arxiv_2604_18403.CutElimination

/-!
# Admissible Equality Rules and Identity Axioms for `NQ°.K(C)`

Formalization of Section 4.2.1 ("Properties of Equality", `body-proof-prop2.tex:726-873`) of
`arXiv:2604.18403v1`:

- `prop:sym` (`prop_sym_derivable`, `prop_sym_provable`, `prop_tra_derivable`, `prop_tra_provable`,
  `prop_sym`): admissibility of the symmetry rule `sym_≠` and transitivity rule `tra_≠` via
  `lem_wk_admiss`, `Derivable.idrep`, and `Derivable.nidref`.
- `prop:id-axs` (`prop_id_axs_eq_refl`, `prop_id_axs_rep`, `prop_id_axs`): provability of the
  equality axioms `G ⊕_w (t = t)` and `G ⊕_w (t ≠ s, φ(t/z), ¬̇φ(s/z))`.
- `prop:admiss-equality-rules` (`prop_admiss_equality_rules`): admissibility of the general
  replacement rule `grp_≠` under `DpMode.repaired` via `prop_id_axs_rep` and `thm_cut_elim`.

## Main declarations

- `Papers.arxiv_2604_18403.prop_sym_derivable`, `prop_sym_provable`,
  `prop_tra_derivable`, `prop_tra_provable`, `prop_sym`: Proposition `prop:sym`.
- `Papers.arxiv_2604_18403.prop_id_axs_eq_refl`, `prop_id_axs_rep`, `prop_id_axs`:
  Proposition `prop:id-axs`.
- `Papers.arxiv_2604_18403.prop_admiss_equality_rules`: Proposition `prop:admiss-equality-rules`.

## Source correspondence

- `body-proof-prop2.tex:731-788`: `prop_sym_derivable`, `prop_sym_provable`,
  `prop_tra_derivable`, `prop_tra_provable`, `prop_sym`.
- `body-proof-prop2.tex:790-841`: `prop_id_axs_eq_refl`,
  `prop_id_axs_rep`, `prop_id_axs`.
- `body-proof-prop2.tex:843-873`:
  `prop_admiss_equality_rules`.

## Formalization Notes

None in Section 4.2.1; `prop_admiss_equality_rules` inherits the sound `DpMode.repaired`
requirement of `thm_cut_elim` (Errata 2 and 3a).
-/

namespace Papers.arxiv_2604_18403

universe u₁ u₂ u₃ u₄

section Helpers

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem exists_fresh_var [Infinite Var] {s : Set Var} (hs : s.Finite) : ∃ y, y ∉ s := by
  classical
  let ⟨y, hy⟩ := Infinite.exists_notMem_finset hs.toFinset
  exact ⟨y, fun h ↦ hy (hs.mem_toFinset.mpr h)⟩

private theorem exists_fresh_name [Infinite Name] (l : List Name) : ∃ u : Name, u ∉ l := by
  classical
  let ⟨u, hu⟩ := Infinite.exists_notMem_finset l.toFinset
  exact ⟨u, fun h ↦ hu (List.mem_toFinset.mpr h)⟩

private theorem addForm_not_mem [DecidableEq Name] {w : Name} (φ : Formula Var Con Rel 0)
    {G : NestedSequent Name Var Con Rel} (hw : w ∉ G.names) : G.addForm w φ = G := by
  rw [NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ hw]

private theorem addForm_addChild_singleton [DecidableEq Name] {w u : Name}
    (φ : Formula Var Con Rel 0) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names → u ∉ G.names →
      (G.addChild w (.node u [] [] [])).addForm u φ = G.addChild w (.node u [] [φ] [])
  | .node a sg fs cs, hw, hu => by
    have ih : ∀ K ∈ cs, w ∈ K.names → u ∉ K.names →
        (K.addChild w (.node u [] [] [])).addForm u φ = K.addChild w (.node u [] [φ] []) :=
      fun K _ ↦ addForm_addChild_singleton φ
    have hua : a ≠ u := fun heq ↦ hu (heq ▸ by simp)
    have hucs : ∀ K ∈ cs, u ∉ K.names := fun K hK hm ↦ hu <| by
      rw [NestedSequent.names_node]
      exact List.mem_cons_of_mem a (List.mem_flatMap.mpr ⟨K, hK, hm⟩)
    by_cases haw : a = w
    · subst haw
      rw [NestedSequent.addChild_node_self, NestedSequent.addChild_node_self,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hua, List.map_cons,
        NestedSequent.mapLocal_node_self]
      congr 1; congr 1
      refine (List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)).trans (List.map_id' cs)
    · rw [NestedSequent.addChild_node_ne haw, NestedSequent.addChild_node_ne haw,
        NestedSequent.addForm_def, NestedSequent.mapLocal_node_ne hua, List.map_map]
      congr 1
      refine List.map_congr_left fun K hK ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← NestedSequent.addForm_def]
      by_cases hwK : w ∈ K.names
      · exact ih K hK hwK (hucs K hK)
      · simp only [NestedSequent.addChild_def, NestedSequent.mapNode_eq_self_of_notMem _ hwK,
          NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)]

private theorem mem_vertices_of_mem_names {w : Name}
    {G : NestedSequent Name Var Con Rel} (hw : w ∈ G.names) :
    ∃ sg fs, (w, sg, fs) ∈ G.vertices := by
  classical
  obtain ⟨⟨sg, fs, _⟩, hfind⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
  exact ⟨sg, fs, NestedSequent.findNode?_mem_vertices hfind⟩

private theorem mem_vertices_addForm_cons [DecidableEq Name] {w : Name}
    (φ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) :
    (w, sg, φ :: fs) ∈ (G.addForm w φ).vertices := by
  obtain ⟨_, hfind⟩ := hwn.findNode?_of_mem_vertices hv
  have h1 := G.findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ :: fs))
  rw [← NestedSequent.addForm_def, hfind, Option.map_some] at h1
  exact NestedSequent.findNode?_mem_vertices h1

private theorem mem_vertices_addTerm_cons [DecidableEq Name] {w : Name}
    (t : Term Var Con) {G : NestedSequent Name Var Con Rel}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) :
    (w, t :: sg, fs) ∈ (G.addTerm w t).vertices := by
  obtain ⟨_, hfind⟩ := hwn.findNode?_of_mem_vertices hv
  have h1 := G.findNode?_mapLocal_self w (fun sg fs ↦ (t :: sg, fs))
  rw [← NestedSequent.addTerm_def, hfind, Option.map_some] at h1
  exact NestedSequent.findNode?_mem_vertices h1

private theorem mem_vertices_addForm_ne [DecidableEq Name] {w u : Name} (hne : w ≠ u)
    (φ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hv : (w, sg, fs) ∈ G.vertices) :
    (w, sg, fs) ∈ (G.addForm u φ).vertices := by
  rw [NestedSequent.addForm_def]
  exact (G.mem_vertices_mapLocal_ne hne _).mpr hv

private theorem addForm_mem_vertices [DecidableEq Name] {w : Name} (φ : Formula Var Con Rel 0)
    {G : NestedSequent Name Var Con Rel} (hw : w ∈ G.names) :
    ∃ sg fs, (w, sg, φ :: fs) ∈ (G.addForm w φ).vertices := by
  obtain ⟨⟨sg, fs, _⟩, hfind⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
  have hfind' := G.findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ :: fs))
  rw [← NestedSequent.addForm_def, hfind, Option.map_some] at hfind'
  exact ⟨sg, fs, NestedSequent.findNode?_mem_vertices hfind'⟩

private theorem addForm_addForm_mem_vertices [DecidableEq Name] {w : Name}
    (φ₁ φ₂ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel} (hw : w ∈ G.names) :
    ∃ sg fs, (w, sg, φ₂ :: φ₁ :: fs) ∈ ((G.addForm w φ₁).addForm w φ₂).vertices := by
  obtain ⟨⟨sg, fs, _⟩, hfind⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
  have h1 := G.findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ₁ :: fs))
  rw [← NestedSequent.addForm_def, hfind, Option.map_some] at h1
  have h2 := (G.addForm w φ₁).findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ₂ :: fs))
  rw [← NestedSequent.addForm_def, h1, Option.map_some] at h2
  exact ⟨sg, fs, NestedSequent.findNode?_mem_vertices h2⟩

private theorem addForm_three_mem_vertices [DecidableEq Name] {w : Name}
    (φ₁ φ₂ φ₃ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel} (hw : w ∈ G.names) :
    ∃ sg fs,
      (w, sg, φ₃ :: φ₂ :: φ₁ :: fs) ∈ (((G.addForm w φ₁).addForm w φ₂).addForm w φ₃).vertices := by
  obtain ⟨⟨sg, fs, _⟩, hfind⟩ :=
    Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
  have h1 := G.findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ₁ :: fs))
  rw [← NestedSequent.addForm_def, hfind, Option.map_some] at h1
  have h2 := (G.addForm w φ₁).findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ₂ :: fs))
  rw [← NestedSequent.addForm_def, h1, Option.map_some] at h2
  have h3 :=
    ((G.addForm w φ₁).addForm w φ₂).findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ₃ :: fs))
  rw [← NestedSequent.addForm_def, h2, Option.map_some] at h3
  exact ⟨sg, fs, NestedSequent.findNode?_mem_vertices h3⟩

private theorem nodeEqv_swap12 [DecidableEq Name] (w : Name)
    (α β γ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    NodeEqv (((G.addForm w α).addForm w β).addForm w γ)
      (((G.addForm w β).addForm w α).addForm w γ) :=
  NodeEqv.addForm w γ (NestedSequent.addForm_comm w w α β G)

end Helpers

section SymmetryAndTransitivity

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- **Proposition (`prop:sym`, `sym_≠`, height-indexed)**: the inequality symmetry rule is
admissible in `NQ°.K(C)` (increasing proof height by at most `2`). -/
theorem prop_sym_derivable [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t s : Term Var Con)
    (d : Derivable C mode h
      ((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free t)))) :
    Derivable C mode (h + 2) (G.addForm w (.neq (.free t) (.free s))) := by
  by_cases hw : w ∈ G.names
  · let G₁ := G.addForm w (.neq (.free t) (.free s))
    let N : Formula Var Con Rel 1 := .neq (.bvar 0) (.free t)
    have hN : N.IsNegLiteral := by simp [N]
    have hNs : N.open0 s = .neq (.free s) (.free t) := by simp [N]
    have hNt : N.open0 t = .neq (.free t) (.free t) := by simp [N]
    have d' : Derivable C mode h ((G₁.addForm w (N.open0 s))) := by rwa [hNs]
    have d_wk := (lem_wk_admiss w (N.open0 t) d').nodeEqv
      (NestedSequent.addForm_comm w w (N.open0 s) (N.open0 t) G₁)
    obtain ⟨sg, fs, hv⟩ := addForm_addForm_mem_vertices (.neq (.free t) (.free s)) (N.open0 t) hw
    have d_rep : Derivable C mode (h + 1) (G₁.addForm w (N.open0 t)) :=
      Derivable.idrep w sg (N.open0 t :: .neq (.free t) (.free s) :: fs) t s N
        (G₁.addForm w (N.open0 t)) hv (by simp) hN (by simp) d_wk
    exact Derivable.nidref w t G₁ (by simp [G₁, hw]) (hNt ▸ d_rep)
  · have heq₁ : G.addForm w (.neq (.free t) (.free s)) = G := addForm_not_mem _ hw
    have heq₂ : (G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free t)) =
        G := by
      rw [heq₁]; exact addForm_not_mem _ hw
    rw [heq₂] at d
    rw [heq₁]
    exact d.weaken_height (by omega)

/-- **Proposition (`prop:sym`, `sym_≠`, `body-proof-prop2.tex:731-768`)**: admissibility of the
inequality symmetry rule `sym_≠` in `NQ°.K(C)`. -/
theorem prop_sym_provable [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t s : Term Var Con)
    (hp : Provable C mode
      ((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free t)))) :
    Provable C mode (G.addForm w (.neq (.free t) (.free s))) :=
  let ⟨_, d⟩ := hp
  ⟨_, prop_sym_derivable w t s d⟩

/-- **Proposition (`prop:sym`, `tra_≠`, height-indexed)**: the inequality transitivity rule is
admissible in `NQ°.K(C)` (increasing proof height by at most `3`). -/
theorem prop_tra_derivable [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t s r : Term Var Con)
    (d : Derivable C mode h
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r))).addForm
        w (.neq (.free t) (.free r)))) :
    Derivable C mode (h + 3)
      ((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r))) := by
  by_cases hw : w ∈ G.names
  · let G₁ := G.addForm w (.neq (.free t) (.free s))
    let G₂ := G₁.addForm w (.neq (.free s) (.free r))
    let G₃ := G₂.addForm w (.neq (.free s) (.free t))
    let N : Formula Var Con Rel 1 := .neq (.bvar 0) (.free r)
    have hN : N.IsNegLiteral := by simp [N]
    have hNs : N.open0 s = .neq (.free s) (.free r) := by simp [N]
    have hNt : N.open0 t = .neq (.free t) (.free r) := by simp [N]
    have d' : Derivable C mode h (G₂.addForm w (N.open0 t)) := by rwa [hNt]
    have d_wk := (lem_wk_admiss w (.neq (.free s) (.free t)) d').nodeEqv
      (NestedSequent.addForm_comm w w (N.open0 t) (.neq (.free s) (.free t)) G₂)
    obtain ⟨sg, fs, hv⟩ := addForm_three_mem_vertices (.neq (.free t) (.free s))
      (.neq (.free s) (.free r)) (.neq (.free s) (.free t)) hw
    have d_rep : Derivable C mode (h + 1) G₃ :=
      Derivable.idrep w sg
        (.neq (.free s) (.free t) :: .neq (.free s) (.free r) :: .neq (.free t) (.free s) :: fs)
        s t N G₃ hv (by simp) hN (by simp [hNs]) d_wk
    have d_swap := d_rep.nodeEqv
      (nodeEqv_swap12 w (.neq (.free t) (.free s)) (.neq (.free s) (.free r))
        (.neq (.free s) (.free t)) G)
    have d_sym := prop_sym_derivable w t s d_swap
    exact d_sym.nodeEqv
      (NestedSequent.addForm_comm w w (.neq (.free s) (.free r)) (.neq (.free t) (.free s)) G)
  · have heq₁ : G.addForm w (.neq (.free t) (.free s)) = G := addForm_not_mem _ hw
    have heq₂ : (G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r)) =
        G := by
      rw [heq₁]; exact addForm_not_mem _ hw
    have heq₃ : ((G.addForm w (.neq (.free t) (.free s))).addForm
        w (.neq (.free s) (.free r))).addForm w (.neq (.free t) (.free r)) = G := by
      rw [heq₂]; exact addForm_not_mem _ hw
    rw [heq₃] at d
    rw [heq₂]
    exact d.weaken_height (by omega)

/-- **Proposition (`prop:sym`, `tra_≠`, `body-proof-prop2.tex:731-788`)**: admissibility of the
inequality transitivity rule `tra_≠` in `NQ°.K(C)`. -/
theorem prop_tra_provable [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t s r : Term Var Con)
    (hp : Provable C mode
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r))).addForm
        w (.neq (.free t) (.free r)))) :
    Provable C mode
      ((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r))) :=
  let ⟨_, d⟩ := hp
  ⟨_, prop_tra_derivable w t s r d⟩

/-- **Proposition (`prop:sym`, `body-proof-prop2.tex:731-788`)**: admissibility of both `sym_≠`
and `tra_≠` in `NQ°.K(C)`. -/
theorem prop_sym [DecidableEq Name] [Infinite Name] [Infinite Var]
    (C : Set FrameCond) (mode : DpMode) :
    (∀ (G : NestedSequent Name Var Con Rel) (w : Name) (t s : Term Var Con),
      Provable C mode
        ((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free t))) →
      Provable C mode (G.addForm w (.neq (.free t) (.free s)))) ∧
    (∀ (G : NestedSequent Name Var Con Rel) (w : Name) (t s r : Term Var Con),
      Provable C mode
        (((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r))).addForm
          w (.neq (.free t) (.free r))) →
      Provable C mode
        ((G.addForm w (.neq (.free t) (.free s))).addForm w (.neq (.free s) (.free r)))) :=
  ⟨fun _ w t s hp ↦ prop_sym_provable w t s hp, fun _ w t s r hp ↦ prop_tra_provable w t s r hp⟩

end

end SymmetryAndTransitivity

section IdentityAxioms

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem id_axs_posLit [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {G : NestedSequent Name Var Con Rel} {w : Name}
    (hwn : G.WellNamed) (hw : w ∈ G.names) (t s : Term Var Con) (φ : Formula Var Con Rel 1)
    (hlit : (φ.open0 t).IsLiteral) (hnegLit : φ.neg.IsNegLiteral) :
    Provable C mode
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm
        w (φ.neg.open0 s)) := by
  obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
  let G0 := (G.addForm w (φ.open0 t)).addForm w (φ.neg.open0 s)
  let G1 := G0.addForm w (.neq (.free t) (.free s))
  let G2 := G1.addForm w (.neq (.free s) (.free t))
  let G3 := G2.addForm w (φ.neg.open0 t)
  have hv0 : (w, sg, φ.open0 t :: fs) ∈ (G.addForm w (φ.open0 t)).vertices :=
    mem_vertices_addForm_cons (φ.open0 t) hwn hvG
  have hv1 : (w, sg, φ.neg.open0 s :: φ.open0 t :: fs) ∈ G0.vertices :=
    mem_vertices_addForm_cons (φ.neg.open0 s) (by simp [hwn]) hv0
  have hv2 : (w, sg, .neq (.free t) (.free s) :: φ.neg.open0 s :: φ.open0 t :: fs) ∈ G1.vertices :=
    mem_vertices_addForm_cons (.neq (.free t) (.free s)) (by simp [G0, hwn]) hv1
  have hv3 : (w, sg, .neq (.free s) (.free t) :: .neq (.free t) (.free s) ::
      φ.neg.open0 s :: φ.open0 t :: fs) ∈ G2.vertices :=
    mem_vertices_addForm_cons (.neq (.free s) (.free t)) (by simp [G1, G0, hwn]) hv2
  have hv4 : (w, sg, φ.neg.open0 t :: .neq (.free s) (.free t) :: .neq (.free t) (.free s) ::
      φ.neg.open0 s :: φ.open0 t :: fs) ∈ G3.vertices :=
    mem_vertices_addForm_cons (φ.neg.open0 t) (by simp [G2, G1, G0, hwn]) hv3
  have d_ax : Derivable C mode 0 G3 :=
    Derivable.ax w sg _ (φ.open0 t) (by simp [G3, G2, G1, G0, hwn]) hv4 (by simp) hlit
      (by rw [Formula.neg_openAt]; simp)
  have d_rep : Derivable C mode 1 G2 :=
    Derivable.idrep w sg _ s t φ.neg G2 hv3 (by simp) hnegLit (by simp) d_ax
  have d_sym := prop_sym_derivable w t s d_rep
  have heqv : NodeEqv G1 (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm
      w (φ.neg.open0 s)) :=
    (NestedSequent.addForm_comm w w (φ.neg.open0 s) (.neq (.free t) (.free s))
      (G.addForm w (φ.open0 t))).trans
      (nodeEqv_swap12 w (φ.open0 t) (.neq (.free t) (.free s)) (φ.neg.open0 s) G)
  exact ⟨3, d_sym.nodeEqv heqv⟩

private theorem id_axs_negLit [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {G : NestedSequent Name Var Con Rel} {w : Name} (hwn : G.WellNamed) (hw : w ∈ G.names)
    (t s : Term Var Con) (φ : Formula Var Con Rel 1) (hnegLit : φ.IsNegLiteral) :
    Provable C mode
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm
        w (φ.neg.open0 s)) := by
  obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
  let G0 := G.addForm w (.neq (.free t) (.free s))
  let G1 := G0.addForm w (φ.open0 t)
  let G2 := G1.addForm w (φ.neg.open0 s)
  let G3 := G2.addForm w (φ.open0 s)
  have hv0 : (w, sg, .neq (.free t) (.free s) :: fs) ∈ G0.vertices :=
    mem_vertices_addForm_cons (.neq (.free t) (.free s)) hwn hvG
  have hv1 : (w, sg, φ.open0 t :: .neq (.free t) (.free s) :: fs) ∈ G1.vertices :=
    mem_vertices_addForm_cons (φ.open0 t) (by simp [G0, hwn]) hv0
  have hv2 : (w, sg, φ.neg.open0 s :: φ.open0 t :: .neq (.free t) (.free s) :: fs) ∈
      G2.vertices :=
    mem_vertices_addForm_cons (φ.neg.open0 s) (by simp [G1, G0, hwn]) hv1
  have hv3 : (w, sg, φ.open0 s :: φ.neg.open0 s :: φ.open0 t :: .neq (.free t) (.free s) :: fs) ∈
      G3.vertices :=
    mem_vertices_addForm_cons (φ.open0 s) (by simp [G2, G1, G0, hwn]) hv2
  have d_ax : Derivable C mode 0 G3 :=
    Derivable.ax w sg _ (φ.open0 s) (by simp [G3, G2, G1, G0, hwn]) hv3 (by simp)
      (hnegLit.isLiteral.openAt 0 s) (by rw [Formula.neg_openAt]; simp)
  exact ⟨1, Derivable.idrep w sg _ t s φ G2 hv2 (by simp) hnegLit (by simp) d_ax⟩

private theorem id_axs_rep_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    (C : Set FrameCond) (mode : DpMode) :
    ∀ (n : ℕ) {G : NestedSequent Name Var Con Rel} {w : Name} (t s : Term Var Con)
      (φ : Formula Var Con Rel 1),
      φ.length ≤ n → G.WellNamed → w ∈ G.names →
      Provable C mode
        (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm
          w (φ.neg.open0 s))
  | 0, _, _, _, _, φ, hlen, _, _ => False.elim (Nat.not_le_of_gt φ.length_pos hlen)
  | n + 1, G, w, t, s, φ, hlen, hwn, hw => by
    cases φ with
    | pred P ts =>
      exact id_axs_posLit hwn hw t s (.pred P ts) (by simp) (by simp)
    | npred P ts =>
      exact id_axs_negLit hwn hw t s (.npred P ts) (by simp)
    | eq u₁ u₂ =>
      exact id_axs_posLit hwn hw t s (.eq u₁ u₂) (by simp) (by simp)
    | neq u₁ u₂ =>
      exact id_axs_negLit hwn hw t s (.neq u₁ u₂) (by simp)
    | or ψ₁ ψ₂ =>
      simp only [Formula.length_or] at hlen
      obtain ⟨h₁, d₁⟩ := id_axs_rep_aux C mode n (G := G) t s ψ₁ (by omega) hwn hw
      obtain ⟨h₂, d₂⟩ := id_axs_rep_aux C mode n (G := G) t s ψ₂ (by omega) hwn hw
      have d₁' := (lem_wk_admiss w (ψ₂.open0 t) d₁).nodeEqv
        (NestedSequent.addForm_comm w w (ψ₁.neg.open0 s) (ψ₂.open0 t)
          ((G.addForm w (.neq (.free t) (.free s))).addForm w (ψ₁.open0 t)))
      have d₂' := (lem_wk_admiss w (ψ₁.open0 t) d₂).nodeEqv
        ((NestedSequent.addForm_comm w w (ψ₂.neg.open0 s) (ψ₁.open0 t)
          ((G.addForm w (.neq (.free t) (.free s))).addForm w (ψ₂.open0 t))).trans
          (nodeEqv_swap12 w (ψ₂.open0 t) (ψ₁.open0 t) (ψ₂.neg.open0 s)
            (G.addForm w (.neq (.free t) (.free s)))))
      let baseAnd := ((G.addForm w (.neq (.free t) (.free s))).addForm w (ψ₁.open0 t)).addForm w
        (ψ₂.open0 t)
      have d_and : Derivable C mode (max h₁ h₂ + 1)
          (baseAnd.addForm w ((ψ₁.neg.open0 s).and (ψ₂.neg.open0 s))) :=
        Derivable.and w (ψ₁.neg.open0 s) (ψ₂.neg.open0 s) baseAnd _ (by simp [baseAnd, hw])
          (NodeEqv.refl _) (d₁'.weaken_height (le_max_left h₁ h₂))
          (d₂'.weaken_height (le_max_right h₁ h₂))
      have d_and' := d_and.nodeEqv
        ((NestedSequent.addForm_comm w w (ψ₂.open0 t)
          ((ψ₁.neg.open0 s).and (ψ₂.neg.open0 s)) _).trans
          (nodeEqv_swap12 w (ψ₁.open0 t) ((ψ₁.neg.open0 s).and (ψ₂.neg.open0 s)) (ψ₂.open0 t)
            (G.addForm w (.neq (.free t) (.free s)))))
      let baseOr := (G.addForm w (.neq (.free t) (.free s))).addForm w
        ((ψ₁.neg.open0 s).and (ψ₂.neg.open0 s))
      have d_or : Derivable C mode (max h₁ h₂ + 2)
          (((G.addForm w (.neq (.free t) (.free s))).addForm w
            ((ψ₁.open0 t).or (ψ₂.open0 t))).addForm w ((ψ₁.neg.open0 s).and (ψ₂.neg.open0 s))) :=
        Derivable.or w (ψ₁.open0 t) (ψ₂.open0 t) baseOr _ (by simp [baseOr, hw])
          (NestedSequent.addForm_comm w w ((ψ₁.open0 t).or (ψ₂.open0 t))
            ((ψ₁.neg.open0 s).and (ψ₂.neg.open0 s)) (G.addForm w (.neq (.free t) (.free s))))
          d_and'
      simpa only [Formula.openAt_or, Formula.neg_or, Formula.openAt_and] using ⟨_, d_or⟩
    | and ψ₁ ψ₂ =>
      simp only [Formula.length_and] at hlen
      obtain ⟨h₁, d₁⟩ := id_axs_rep_aux C mode n (G := G) t s ψ₁ (by omega) hwn hw
      obtain ⟨h₂, d₂⟩ := id_axs_rep_aux C mode n (G := G) t s ψ₂ (by omega) hwn hw
      have d₁' := (lem_wk_admiss w (ψ₂.neg.open0 s) d₁).nodeEqv
        ((nodeEqv_swap12 w (ψ₁.open0 t) (ψ₁.neg.open0 s) (ψ₂.neg.open0 s)
          (G.addForm w (.neq (.free t) (.free s)))).trans
          (NestedSequent.addForm_comm w w (ψ₁.open0 t) (ψ₂.neg.open0 s)
            ((G.addForm w (.neq (.free t) (.free s))).addForm w (ψ₁.neg.open0 s))))
      have d₂' := (lem_wk_admiss w (ψ₁.neg.open0 s) d₂).nodeEqv
        (((nodeEqv_swap12 w (ψ₂.open0 t) (ψ₂.neg.open0 s) (ψ₁.neg.open0 s)
          (G.addForm w (.neq (.free t) (.free s)))).trans
          (NestedSequent.addForm_comm w w (ψ₂.open0 t) (ψ₁.neg.open0 s)
            ((G.addForm w (.neq (.free t) (.free s))).addForm w (ψ₂.neg.open0 s)))).trans
          (nodeEqv_swap12 w (ψ₂.neg.open0 s) (ψ₁.neg.open0 s) (ψ₂.open0 t)
            (G.addForm w (.neq (.free t) (.free s)))))
      let baseAnd := ((G.addForm w (.neq (.free t) (.free s))).addForm w
        (ψ₁.neg.open0 s)).addForm w (ψ₂.neg.open0 s)
      have d_and : Derivable C mode (max h₁ h₂ + 1)
          (baseAnd.addForm w ((ψ₁.open0 t).and (ψ₂.open0 t))) :=
        Derivable.and w (ψ₁.open0 t) (ψ₂.open0 t) baseAnd _ (by simp [baseAnd, hw])
          (NodeEqv.refl _) (d₁'.weaken_height (le_max_left h₁ h₂))
          (d₂'.weaken_height (le_max_right h₁ h₂))
      have d_and' := d_and.nodeEqv
        ((NestedSequent.addForm_comm w w (ψ₂.neg.open0 s) ((ψ₁.open0 t).and (ψ₂.open0 t)) _).trans
          (nodeEqv_swap12 w (ψ₁.neg.open0 s) ((ψ₁.open0 t).and (ψ₂.open0 t)) (ψ₂.neg.open0 s)
            (G.addForm w (.neq (.free t) (.free s)))))
      let baseOr := (G.addForm w (.neq (.free t) (.free s))).addForm w
        ((ψ₁.open0 t).and (ψ₂.open0 t))
      have d_or : Derivable C mode (max h₁ h₂ + 2)
          (baseOr.addForm w ((ψ₁.neg.open0 s).or (ψ₂.neg.open0 s))) :=
        Derivable.or w (ψ₁.neg.open0 s) (ψ₂.neg.open0 s) baseOr _ (by simp [baseOr, hw])
          (NodeEqv.refl _) d_and'
      simpa only [Formula.openAt_and, Formula.neg_and, Formula.openAt_or] using ⟨_, d_or⟩
    | all ψ =>
      simp only [Formula.length_all] at hlen
      let concl := ((G.addForm w (.neq (.free t) (.free s))).addForm w
        (ψ.openAt (0 : Fin 1).succ t).all).addForm w (ψ.neg.openAt (0 : Fin 1).succ s).ex
      obtain ⟨y, hy⟩ := exists_fresh_var
        ((G.finite_freeVars.union (Formula.neq (.free t) (.free s) :
            Formula Var Con Rel 0).finite_freeVars).union
          ((ψ.openAt (0 : Fin 1).succ t).all.finite_freeVars.union
            (ψ.neg.openAt (0 : Fin 1).succ s).ex.finite_freeVars))
      have hy_concl : y ∉ concl.freeVars := fun hm ↦ by
        rcases NestedSequent.freeVars_addForm_subset w _ _ hm with hm₁ | hm₂
        · rcases NestedSequent.freeVars_addForm_subset w _ _ hm₁ with hm₁₁ | hm₁₂
          · rcases NestedSequent.freeVars_addForm_subset w _ _ hm₁₁ with hG | hneq
            · exact hy (Or.inl (Or.inl hG))
            · exact hy (Or.inl (Or.inr hneq))
          · exact hy (Or.inr (Or.inl hm₁₂))
        · exact hy (Or.inr (Or.inr hm₂))
      let G' := (G.addTerm w (.fvar y)).addForm w (ψ.neg.openAt (0 : Fin 1).succ s).ex
      have hwn' : G'.WellNamed := by simp [G', hwn]
      have hw' : w ∈ G'.names := by simp [G', hw]
      obtain ⟨h₀, d₀⟩ := id_axs_rep_aux C mode n (G := G') t s (ψ.open0 (.fvar y))
        (by rw [Formula.length_openAt]; omega) hwn' hw'
      have hopen1 : ((ψ.openAt (0 : Fin 1).succ t).open0 (.fvar y)) =
          (ψ.open0 (.fvar y)).open0 t :=
        Formula.openAt_succ_openAt_zero 0 (.fvar y) t ψ
      have hopen2 : ((ψ.neg.openAt (0 : Fin 1).succ s).open0 (.fvar y)) =
          ((ψ.open0 (.fvar y)).neg).open0 s :=
        (Formula.openAt_succ_openAt_zero 0 (.fvar y) s ψ.neg).trans (by rw [Formula.neg_openAt])
      let baseAll := (G.addForm w (.neq (.free t) (.free s))).addForm w
        (ψ.neg.openAt (0 : Fin 1).succ s).ex
      let premAll := (baseAll.addTerm w (.fvar y)).addForm w
        ((ψ.openAt (0 : Fin 1).succ t).open0 (.fvar y))
      have heqvPrem : NodeEqv
          (((G'.addForm w (.neq (.free t) (.free s))).addForm w
            ((ψ.open0 (.fvar y)).open0 t)).addForm w (((ψ.open0 (.fvar y)).neg).open0 s))
          (premAll.addForm w ((ψ.neg.openAt (0 : Fin 1).succ s).open0 (.fvar y))) := by
        rw [← hopen1, ← hopen2]
        have hba : baseAll.addTerm w (.fvar y) =
            ((G.addTerm w (.fvar y)).addForm w (.neq (.free t) (.free s))).addForm w
              (ψ.neg.openAt (0 : Fin 1).succ s).ex := by
          simp only [baseAll, NestedSequent.addForm_addTerm_comm]
        rw [show premAll = (baseAll.addTerm w (.fvar y)).addForm w
            ((ψ.openAt (0 : Fin 1).succ t).open0 (.fvar y)) from rfl, hba]
        exact NodeEqv.addForm w _ (NodeEqv.addForm w _
          (NestedSequent.addForm_comm w w _ _ (G.addTerm w (.fvar y))))
      have d₀' := d₀.nodeEqv heqvPrem
      obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
      have hv1 : (w, sg, .neq (.free t) (.free s) :: fs) ∈
          (G.addForm w (.neq (.free t) (.free s))).vertices :=
        mem_vertices_addForm_cons _ hwn hvG
      have hv2 : (w, sg, (ψ.neg.openAt (0 : Fin 1).succ s).ex :: .neq (.free t) (.free s) :: fs) ∈
          baseAll.vertices :=
        mem_vertices_addForm_cons _ (by simp [hwn]) hv1
      have hv3 : (w, .fvar y :: sg,
          (ψ.neg.openAt (0 : Fin 1).succ s).ex :: .neq (.free t) (.free s) :: fs) ∈
          (baseAll.addTerm w (.fvar y)).vertices :=
        mem_vertices_addTerm_cons _ (by simp [baseAll, hwn]) hv2
      have hv4 : (w, .fvar y :: sg, ((ψ.openAt (0 : Fin 1).succ t).open0 (.fvar y)) ::
          (ψ.neg.openAt (0 : Fin 1).succ s).ex :: .neq (.free t) (.free s) :: fs) ∈
          premAll.vertices :=
        mem_vertices_addForm_cons _ (by simp [baseAll, hwn]) hv3
      have d_ex : Derivable C mode (h₀ + 1) premAll :=
        Derivable.ex w (.fvar y :: sg) _ (.fvar y) (ψ.neg.openAt (0 : Fin 1).succ s) premAll
          hv4 (by simp) (by simp) d₀'
      have d_all : Derivable C mode (h₀ + 2) concl :=
        Derivable.all w y (ψ.openAt (0 : Fin 1).succ t) baseAll concl (by simp [baseAll, hw])
          (NestedSequent.addForm_comm w w (ψ.openAt (0 : Fin 1).succ t).all
            (ψ.neg.openAt (0 : Fin 1).succ s).ex (G.addForm w (.neq (.free t) (.free s))))
          hy_concl d_ex
      simpa only [concl, Formula.openAt_all, Formula.neg_all, Formula.openAt_ex] using ⟨_, d_all⟩
    | ex ψ =>
      simp only [Formula.length_ex] at hlen
      let concl := ((G.addForm w (.neq (.free t) (.free s))).addForm w
        (ψ.openAt (0 : Fin 1).succ t).ex).addForm w (ψ.neg.openAt (0 : Fin 1).succ s).all
      obtain ⟨y, hy⟩ := exists_fresh_var
        ((G.finite_freeVars.union (Formula.neq (.free t) (.free s) :
            Formula Var Con Rel 0).finite_freeVars).union
          ((ψ.openAt (0 : Fin 1).succ t).ex.finite_freeVars.union
            (ψ.neg.openAt (0 : Fin 1).succ s).all.finite_freeVars))
      have hy_concl : y ∉ concl.freeVars := fun hm ↦ by
        rcases NestedSequent.freeVars_addForm_subset w _ _ hm with hm₁ | hm₂
        · rcases NestedSequent.freeVars_addForm_subset w _ _ hm₁ with hm₁₁ | hm₁₂
          · rcases NestedSequent.freeVars_addForm_subset w _ _ hm₁₁ with hG | hneq
            · exact hy (Or.inl (Or.inl hG))
            · exact hy (Or.inl (Or.inr hneq))
          · exact hy (Or.inr (Or.inl hm₁₂))
        · exact hy (Or.inr (Or.inr hm₂))
      let G' := (G.addTerm w (.fvar y)).addForm w (ψ.openAt (0 : Fin 1).succ t).ex
      have hwn' : G'.WellNamed := by simp [G', hwn]
      have hw' : w ∈ G'.names := by simp [G', hw]
      obtain ⟨h₀, d₀⟩ := id_axs_rep_aux C mode n (G := G') t s (ψ.open0 (.fvar y))
        (by rw [Formula.length_openAt]; omega) hwn' hw'
      have hopen1 : ((ψ.openAt (0 : Fin 1).succ t).open0 (.fvar y)) =
          (ψ.open0 (.fvar y)).open0 t :=
        Formula.openAt_succ_openAt_zero 0 (.fvar y) t ψ
      have hopen2 : ((ψ.neg.openAt (0 : Fin 1).succ s).open0 (.fvar y)) =
          ((ψ.open0 (.fvar y)).neg).open0 s :=
        (Formula.openAt_succ_openAt_zero 0 (.fvar y) s ψ.neg).trans (by rw [Formula.neg_openAt])
      let baseAll := (G.addForm w (.neq (.free t) (.free s))).addForm w
        (ψ.openAt (0 : Fin 1).succ t).ex
      let premAll := (baseAll.addTerm w (.fvar y)).addForm w
        ((ψ.neg.openAt (0 : Fin 1).succ s).open0 (.fvar y))
      have heqvPrem : NodeEqv
          (((G'.addForm w (.neq (.free t) (.free s))).addForm w
            ((ψ.open0 (.fvar y)).open0 t)).addForm w (((ψ.open0 (.fvar y)).neg).open0 s))
          (premAll.addForm w ((ψ.openAt (0 : Fin 1).succ t).open0 (.fvar y))) := by
        rw [← hopen1, ← hopen2]
        have hba : baseAll.addTerm w (.fvar y) =
            ((G.addTerm w (.fvar y)).addForm w (.neq (.free t) (.free s))).addForm w
              (ψ.openAt (0 : Fin 1).succ t).ex := by
          simp only [baseAll, NestedSequent.addForm_addTerm_comm]
        rw [show premAll = (baseAll.addTerm w (.fvar y)).addForm w
            ((ψ.neg.openAt (0 : Fin 1).succ s).open0 (.fvar y)) from rfl, hba]
        refine (NodeEqv.addForm w _ (NodeEqv.addForm w _
          (NestedSequent.addForm_comm w w _ _ (G.addTerm w (.fvar y))))).trans ?_
        exact NestedSequent.addForm_comm w w _ _ _
      have d₀' := d₀.nodeEqv heqvPrem
      obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
      have hv1 : (w, sg, .neq (.free t) (.free s) :: fs) ∈
          (G.addForm w (.neq (.free t) (.free s))).vertices :=
        mem_vertices_addForm_cons _ hwn hvG
      have hv2 : (w, sg, (ψ.openAt (0 : Fin 1).succ t).ex :: .neq (.free t) (.free s) :: fs) ∈
          baseAll.vertices :=
        mem_vertices_addForm_cons _ (by simp [hwn]) hv1
      have hv3 : (w, .fvar y :: sg,
          (ψ.openAt (0 : Fin 1).succ t).ex :: .neq (.free t) (.free s) :: fs) ∈
          (baseAll.addTerm w (.fvar y)).vertices :=
        mem_vertices_addTerm_cons _ (by simp [baseAll, hwn]) hv2
      have hv4 : (w, .fvar y :: sg, ((ψ.neg.openAt (0 : Fin 1).succ s).open0 (.fvar y)) ::
          (ψ.openAt (0 : Fin 1).succ t).ex :: .neq (.free t) (.free s) :: fs) ∈
          premAll.vertices :=
        mem_vertices_addForm_cons _ (by simp [baseAll, hwn]) hv3
      have d_ex : Derivable C mode (h₀ + 1) premAll :=
        Derivable.ex w (.fvar y :: sg) _ (.fvar y) (ψ.openAt (0 : Fin 1).succ t) premAll
          hv4 (by simp) (by simp) d₀'
      have d_all : Derivable C mode (h₀ + 2) concl :=
        Derivable.all w y (ψ.neg.openAt (0 : Fin 1).succ s) baseAll concl (by simp [baseAll, hw])
          (NodeEqv.refl _) hy_concl d_ex
      simpa only [concl, Formula.openAt_ex, Formula.neg_ex, Formula.openAt_all] using ⟨_, d_all⟩
    | box ψ =>
      simp only [Formula.length_box] at hlen
      obtain ⟨u, hu⟩ := exists_fresh_name G.names
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      let base := (G.addForm w (.neq (.free t) (.free s))).addForm w (ψ.neg.open0 s).dia
      have hu_base : u ∉ base.names := by simpa [base] using hu
      have hw_base : w ∈ base.names := by simp [base, hw]
      have hwn_base : base.WellNamed := by simp [base, hwn]
      let G0 := base.addChild w (.node u [] [] [])
      have hwn0 : G0.WellNamed := by
        refine NestedSequent.WellNamed.addChild hwn_base
          (by rw [NestedSequent.wellNamed_iff]; simp) fun z hz ↦ ?_
        simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
        exact hz ▸ hu_base
      have hu0 : u ∈ G0.names :=
        (NestedSequent.mem_names_addChild w (.node u [] [] []) base).mpr (Or.inr ⟨hw_base, by simp⟩)
      obtain ⟨h₀, d₀⟩ := id_axs_rep_aux C mode n (G := G0) t s ψ (by omega) hwn0 hu0
      let G1 := base.addChild w (.node u [] [ψ.open0 t] [])
      let G2 := G1.addForm u (ψ.neg.open0 s)
      let G3 := G2.addForm u (.neq (.free t) (.free s))
      have hG1_eq : G0.addForm u (ψ.open0 t) = G1 :=
        addForm_addChild_singleton (ψ.open0 t) hw_base hu_base
      have heqv3 : NodeEqv
          (((G0.addForm u (.neq (.free t) (.free s))).addForm u (ψ.open0 t)).addForm u
            (ψ.neg.open0 s)) G3 := by
        have h := (nodeEqv_swap12 u (.neq (.free t) (.free s)) (ψ.open0 t) (ψ.neg.open0 s) G0).trans
          (NestedSequent.addForm_comm u u (.neq (.free t) (.free s)) (ψ.neg.open0 s)
            (G0.addForm u (ψ.open0 t)))
        simpa only [hG1_eq] using h
      have d3 := d₀.nodeEqv heqv3
      obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
      have hv_base : (w, sg, (ψ.neg.open0 s).dia :: .neq (.free t) (.free s) :: fs) ∈
          base.vertices :=
        mem_vertices_addForm_cons _ (by simp [hwn])
          (mem_vertices_addForm_cons _ hwn hvG)
      have hv1 : (w, sg, (ψ.neg.open0 s).dia :: .neq (.free t) (.free s) :: fs) ∈ G1.vertices :=
        (NestedSequent.mem_vertices_addChild w (.node u [] [ψ.open0 t] []) base).mpr
          (Or.inl hv_base)
      have hv2 : (w, sg, (ψ.neg.open0 s).dia :: .neq (.free t) (.free s) :: fs) ∈ G2.vertices :=
        mem_vertices_addForm_ne hwu (ψ.neg.open0 s) hv1
      have hed1 : (w, u) ∈ G1.edges := by
        rw [NestedSequent.edges_addChild hw_base, NestedSequent.name_node]
        exact Set.mem_insert _ _
      have hpath1 : G1.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
        rw [NestedSequent.propPathLang_def]
        refine ⟨[.fwd], SetRel.PathGrammar.self_mem_lang _ _, ?_⟩
        rw [G1.propPath_singleton_iff, SetRel.letterRel_fwd]
        exact hed1
      have d2 : Derivable C mode (h₀ + 1) G2 :=
        Derivable.idrig w u sg _ t s G2 hv2 (by simp)
          (by rw [NestedSequent.names_addForm, NestedSequent.mem_names_addChild]
              exact Or.inr ⟨hw_base, by simp⟩) hwu d3
      have d1 : Derivable C mode (h₀ + 2) G1 :=
        Derivable.dia w u sg _ (ψ.neg.open0 s) G1 hv1 (by simp)
          ((NestedSequent.mem_names_addChild w _ base).mpr (Or.inr ⟨hw_base, by simp⟩)) hpath1 d2
      have d_box : Derivable C mode (h₀ + 3)
          (((G.addForm w (.neq (.free t) (.free s))).addForm w (ψ.open0 t).box).addForm w
            (ψ.neg.open0 s).dia) :=
        Derivable.box w u (ψ.open0 t) base _ hw_base
          (NestedSequent.addForm_comm w w (ψ.open0 t).box (ψ.neg.open0 s).dia
            (G.addForm w (.neq (.free t) (.free s)))) hu_base d1
      simpa only [Formula.openAt_box, Formula.neg_box, Formula.openAt_dia] using ⟨_, d_box⟩
    | dia ψ =>
      simp only [Formula.length_dia] at hlen
      obtain ⟨u, hu⟩ := exists_fresh_name G.names
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      let base := (G.addForm w (.neq (.free t) (.free s))).addForm w (ψ.open0 t).dia
      have hu_base : u ∉ base.names := by simpa [base] using hu
      have hw_base : w ∈ base.names := by simp [base, hw]
      have hwn_base : base.WellNamed := by simp [base, hwn]
      let G0 := base.addChild w (.node u [] [] [])
      have hwn0 : G0.WellNamed := by
        refine NestedSequent.WellNamed.addChild hwn_base
          (by rw [NestedSequent.wellNamed_iff]; simp) fun z hz ↦ ?_
        simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
        exact hz ▸ hu_base
      have hu0 : u ∈ G0.names :=
        (NestedSequent.mem_names_addChild w (.node u [] [] []) base).mpr (Or.inr ⟨hw_base, by simp⟩)
      obtain ⟨h₀, d₀⟩ := id_axs_rep_aux C mode n (G := G0) t s ψ (by omega) hwn0 hu0
      let G1 := base.addChild w (.node u [] [ψ.neg.open0 s] [])
      let G2 := G1.addForm u (ψ.open0 t)
      let G3 := G2.addForm u (.neq (.free t) (.free s))
      have hG1_eq : G0.addForm u (ψ.neg.open0 s) = G1 :=
        addForm_addChild_singleton (ψ.neg.open0 s) hw_base hu_base
      have heqv3 : NodeEqv
          (((G0.addForm u (.neq (.free t) (.free s))).addForm u (ψ.open0 t)).addForm u
            (ψ.neg.open0 s)) G3 := by
        have h' := (NodeEqv.addForm u (ψ.neg.open0 s)
          (NestedSequent.addForm_comm u u (.neq (.free t) (.free s)) (ψ.open0 t) G0)).trans
          (NestedSequent.addForm_comm u u (.neq (.free t) (.free s)) (ψ.neg.open0 s)
            (G0.addForm u (ψ.open0 t)))
        have h'' := h'.trans (NodeEqv.addForm u (.neq (.free t) (.free s))
          (NestedSequent.addForm_comm u u (ψ.open0 t) (ψ.neg.open0 s) G0))
        simpa only [hG1_eq] using h''
      have d3 := d₀.nodeEqv heqv3
      obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
      have hv_base : (w, sg, (ψ.open0 t).dia :: .neq (.free t) (.free s) :: fs) ∈
          base.vertices :=
        mem_vertices_addForm_cons _ (by simp [hwn])
          (mem_vertices_addForm_cons _ hwn hvG)
      have hv1 : (w, sg, (ψ.open0 t).dia :: .neq (.free t) (.free s) :: fs) ∈ G1.vertices :=
        (NestedSequent.mem_vertices_addChild w (.node u [] [ψ.neg.open0 s] []) base).mpr
          (Or.inl hv_base)
      have hv2 : (w, sg, (ψ.open0 t).dia :: .neq (.free t) (.free s) :: fs) ∈ G2.vertices :=
        mem_vertices_addForm_ne hwu (ψ.open0 t) hv1
      have hed1 : (w, u) ∈ G1.edges := by
        rw [NestedSequent.edges_addChild hw_base, NestedSequent.name_node]
        exact Set.mem_insert _ _
      have hpath1 : G1.PropPathLang w ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
        rw [NestedSequent.propPathLang_def]
        refine ⟨[.fwd], SetRel.PathGrammar.self_mem_lang _ _, ?_⟩
        rw [G1.propPath_singleton_iff, SetRel.letterRel_fwd]
        exact hed1
      have d2 : Derivable C mode (h₀ + 1) G2 :=
        Derivable.idrig w u sg _ t s G2 hv2 (by simp)
          (by rw [NestedSequent.names_addForm, NestedSequent.mem_names_addChild]
              exact Or.inr ⟨hw_base, by simp⟩) hwu d3
      have d1 : Derivable C mode (h₀ + 2) G1 :=
        Derivable.dia w u sg _ (ψ.open0 t) G1 hv1 (by simp)
          ((NestedSequent.mem_names_addChild w _ base).mpr (Or.inr ⟨hw_base, by simp⟩)) hpath1 d2
      have d_box : Derivable C mode (h₀ + 3)
          (base.addForm w (ψ.neg.open0 s).box) :=
        Derivable.box w u (ψ.neg.open0 s) base _ hw_base (NodeEqv.refl _) hu_base d1
      simpa only [base, Formula.openAt_dia, Formula.neg_dia, Formula.openAt_box] using ⟨_, d_box⟩

public section

/-- **Proposition (`prop:id-axs`, equality reflexivity)**: `G ⊕_w (t = t)` is derivable at
height `1` in `NQ°.K(C)` whenever `G` is well-named and `w ∈ G.names`. -/
theorem prop_id_axs_eq_refl [DecidableEq Name] {C : Set FrameCond} (mode : DpMode)
    {G : NestedSequent Name Var Con Rel} {w : Name} (hwn : G.WellNamed) (hw : w ∈ G.names)
    (t : Term Var Con) :
    Derivable C mode 1 (G.addForm w (.eq (.free t) (.free t))) := by
  obtain ⟨sg, fs, hvG⟩ := mem_vertices_of_mem_names hw
  let G1 := G.addForm w (.eq (.free t) (.free t))
  let G2 := G1.addForm w (.neq (.free t) (.free t))
  have hv1 : (w, sg, .eq (.free t) (.free t) :: fs) ∈ G1.vertices :=
    mem_vertices_addForm_cons _ hwn hvG
  have hv2 : (w, sg, .neq (.free t) (.free t) :: .eq (.free t) (.free t) :: fs) ∈ G2.vertices :=
    mem_vertices_addForm_cons _ (by simp [G1, hwn]) hv1
  have d_ax : Derivable C mode 0 G2 :=
    Derivable.ax w sg _ (.eq (.free t) (.free t)) (by simp [G2, G1, hwn]) hv2 (by simp)
      (by simp) (by simp)
  exact Derivable.nidref w t G1 (by simp [G1, hw]) d_ax

/-- **Proposition (`prop:id-axs`, identity axiom schema)**: `G ⊕_w (t ≠ s, φ(t/z), ¬̇φ(s/z))`
is provable in `NQ°.K(C)` for every well-named `G`, `w ∈ G.names`, terms `t, s`, and formula
`φ : Formula Var Con Rel 1`. -/
theorem prop_id_axs_rep [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {G : NestedSequent Name Var Con Rel} {w : Name}
    (hwn : G.WellNamed) (hw : w ∈ G.names) (t s : Term Var Con)
    (φ : Formula Var Con Rel 1) :
    Provable C mode
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm
        w (φ.neg.open0 s)) :=
  id_axs_rep_aux C mode φ.length t s φ (le_refl _) hwn hw

/-- **Proposition (`prop:id-axs`, `body-proof-prop2.tex:790-841`)**: both equality axiom
schemas `G ⊕_w (t = t)` and `G ⊕_w (t ≠ s, φ(t/z), ¬̇φ(s/z))` are provable in `NQ°.K(C)`. -/
theorem prop_id_axs [DecidableEq Name] [Infinite Name] [Infinite Var]
    (C : Set FrameCond) (mode : DpMode)
    {G : NestedSequent Name Var Con Rel} {w : Name} (hwn : G.WellNamed) (hw : w ∈ G.names)
    (t s : Term Var Con) (φ : Formula Var Con Rel 1) :
    Provable C mode (G.addForm w (.eq (.free t) (.free t))) ∧
    Provable C mode
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm
        w (φ.neg.open0 s)) :=
  ⟨⟨1, prop_id_axs_eq_refl mode hwn hw t⟩, prop_id_axs_rep hwn hw t s φ⟩

end

end IdentityAxioms

section GeneralReplacement

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- **Proposition (`prop:admiss-equality-rules`, `grp_≠`, `body-proof-prop2.tex:843-873`)**:
the general replacement rule `grp_≠` is admissible in `NQ°.K(C)` under `DpMode.repaired`,
via `prop_id_axs_rep` and `thm_cut_elim`. -/
theorem prop_admiss_equality_rules [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {G : NestedSequent Name Var Con Rel} {w : Name}
    (hwn : G.WellNamed) (hw : w ∈ G.names) (t s : Term Var Con)
    (φ : Formula Var Con Rel 1)
    (hp : Provable C .repaired
      (((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)).addForm w (φ.open0 s))) :
    Provable C .repaired ((G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)) := by
  let G' := (G.addForm w (.neq (.free t) (.free s))).addForm w (φ.open0 t)
  have hwn' : G'.WellNamed := by simp [G', hwn]
  have hw' : w ∈ G'.names := by simp [G', hw]
  have hp2 : Provable C .repaired (G'.addForm w (φ.open0 s).neg) := by
    rw [Formula.neg_openAt]
    exact prop_id_axs_rep hwn hw t s φ
  exact thm_cut_elim hwn' hw' hp hp2

end

end GeneralReplacement

end Papers.arxiv_2604_18403
