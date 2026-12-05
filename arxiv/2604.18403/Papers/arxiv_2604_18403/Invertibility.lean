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

public import Papers.arxiv_2604_18403.Weakening

/-!
# Height-Preserving Invertibility of `NQ°.K(C)` Rules

Height-preserving invertibility (`lem:hp-inver`, `body-proof-prop2.tex:225-230`) for all 14
non-initial rules of `NQ°.K(C)` (`arXiv:2604.18403v1`, Section 4.1): inductive inversions for the
removing rules (`or`, `and`, `all`, `box`), direct inversions via weakening admissibility for the 10
cumulative rules (`ex`, `dia`, `nidref`, `idrep`, `drep`, `idrig`, `dp`, `d`, `ne`, `cd`), and the
bundled summary theorem `lem_hp_inver`.

## Main declarations

- `Papers.arxiv_2604_18403.lem_or_inver`, `lem_and_inver_left`, `lem_and_inver_right`,
  `lem_all_inver`, `lem_box_inver`: height-preserving invertibility for removing rules.
- `Papers.arxiv_2604_18403.lem_ex_inver`, `lem_dia_inver`, `lem_nidref_inver`,
  `lem_idrep_inver`, `lem_drep_inver`, `lem_idrig_inver`, `lem_dp_inver`, `lem_d_inver`,
  `lem_ne_inver`, `lem_cd_inver`: height-preserving invertibility for cumulative rules.
- `Papers.arxiv_2604_18403.lem_hp_inver`: bundled height-preserving invertibility of all 14
  non-initial rules.

## Source correspondence

- `body-proof-prop2.tex:225-230` (`lem:hp-inver`): `lem_or_inver`, `lem_and_inver_left`,
  `lem_and_inver_right`, `lem_all_inver`, `lem_box_inver`, `lem_ex_inver`, `lem_dia_inver`,
  `lem_nidref_inver`, `lem_idrep_inver`, `lem_drep_inver`, `lem_idrig_inver`, `lem_dp_inver`,
  `lem_d_inver`, `lem_ne_inver`, `lem_cd_inver`, `lem_hp_inver`.

## Formalization Notes

None in `lem:hp-inver`.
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

private theorem wellNamed_singleton (u : Name) (fs : List (Formula Var Con Rel 0)) :
    (NestedSequent.node u [] fs [] : NestedSequent Name Var Con Rel).WellNamed := by
  rw [NestedSequent.wellNamed_iff, NestedSequent.names_node]; simp

private theorem term_freeVars_subst_fvar {y z' : Var} (hne : z' ≠ y) (t : Term Var Con) :
    y ∉ (t.subst y (.fvar z')).freeVars := by
  cases t with
  | fvar x =>
    by_cases hx : x = y
    · subst hx
      rw [Term.subst_fvar_self, Term.freeVars_fvar, Set.mem_singleton_iff]
      exact hne.symm
    · rw [Term.subst_fvar_of_ne hx, Term.freeVars_fvar, Set.mem_singleton_iff]
      exact Ne.symm hx
  | con _ => simp

private theorem scopedTerm_freeVars_subset_openAt {n : ℕ} (k : Fin (n + 1)) (s : Term Var Con)
    (u : ScopedTerm Var Con (n + 1)) :
    ScopedTerm.freeVars u ⊆ ScopedTerm.freeVars (ScopedTerm.openAt k s u) := by
  cases u <;> simp

private theorem formula_freeVars_subset_openAt :
    {n : ℕ} → (k : Fin (n + 1)) → (s : Term Var Con) → (φ : Formula Var Con Rel (n + 1)) →
      φ.freeVars ⊆ (φ.openAt k s).freeVars
  | _, k, s, .pred _ ts => fun _ hx ↦ by
    simp only [Formula.freeVars_pred, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [Formula.openAt_pred, Formula.freeVars_pred, Set.mem_iUnion]
    exact ⟨i, scopedTerm_freeVars_subset_openAt k s (ts i) hi⟩
  | _, k, s, .npred _ ts => fun _ hx ↦ by
    simp only [Formula.freeVars_npred, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    simp only [Formula.openAt_npred, Formula.freeVars_npred, Set.mem_iUnion]
    exact ⟨i, scopedTerm_freeVars_subset_openAt k s (ts i) hi⟩
  | _, k, s, .eq t₁ t₂ => fun _ hx ↦ by
    simp only [Formula.openAt_eq, Formula.freeVars_eq, Set.mem_union] at hx ⊢
    exact hx.imp (fun h ↦ scopedTerm_freeVars_subset_openAt k s t₁ h)
      (fun h ↦ scopedTerm_freeVars_subset_openAt k s t₂ h)
  | _, k, s, .neq t₁ t₂ => fun _ hx ↦ by
    simp only [Formula.openAt_neq, Formula.freeVars_neq, Set.mem_union] at hx ⊢
    exact hx.imp (fun h ↦ scopedTerm_freeVars_subset_openAt k s t₁ h)
      (fun h ↦ scopedTerm_freeVars_subset_openAt k s t₂ h)
  | _, k, s, .or φ ψ => fun _ hx ↦ by
    simp only [Formula.openAt_or, Formula.freeVars_or, Set.mem_union] at hx ⊢
    exact hx.imp (fun h ↦ formula_freeVars_subset_openAt k s φ h)
      (fun h ↦ formula_freeVars_subset_openAt k s ψ h)
  | _, k, s, .and φ ψ => fun _ hx ↦ by
    simp only [Formula.openAt_and, Formula.freeVars_and, Set.mem_union] at hx ⊢
    exact hx.imp (fun h ↦ formula_freeVars_subset_openAt k s φ h)
      (fun h ↦ formula_freeVars_subset_openAt k s ψ h)
  | _, k, s, .ex φ => by simpa using formula_freeVars_subset_openAt k.succ s φ
  | _, k, s, .all φ => by simpa using formula_freeVars_subset_openAt k.succ s φ
  | _, k, s, .dia φ => by simpa using formula_freeVars_subset_openAt k s φ
  | _, k, s, .box φ => by simpa using formula_freeVars_subset_openAt k s φ

private theorem freeVars_of_mem_vertices {G : NestedSequent Name Var Con Rel}
    {w : Name} {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) :
    (∀ t ∈ sg, t.freeVars ⊆ G.freeVars) ∧ (∀ φ ∈ fs, φ.freeVars ⊆ G.freeVars) := by
  classical
  obtain ⟨_, hfind⟩ := hwn.findNode?_of_mem_vertices hv
  exact G.findNode?_freeVars_subset hfind

private theorem rename_all_premise [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G base : NestedSequent Name Var Con Rel}
    {w' : Name} {y z' : Var} {ψ : Formula Var Con Rel 1}
    (hw' : w' ∈ base.names) (heqv : NodeEqv G (base.addForm w' ψ.all)) (hy : y ∉ G.freeVars)
    (dprem : Derivable C mode h ((base.addTerm w' (.fvar y)).addForm w' (ψ.open0 (.fvar y)))) :
    Derivable C mode h ((base.addTerm w' (.fvar z')).addForm w' (ψ.open0 (.fvar z'))) := by
  have heq_fv : G.freeVars = base.freeVars ∪ ψ.all.freeVars := by
    rw [heqv.freeVars_eq, NestedSequent.freeVars_addForm_eq ψ.all hw']
  have hy_base : y ∉ base.freeVars := fun hm ↦ hy (heq_fv ▸ Or.inl hm)
  have hy_psi : y ∉ ψ.freeVars := fun hm ↦ hy (heq_fv ▸ Or.inr (by simpa using hm))
  have d_ren := lem_ps_admiss y (.fvar z') dprem
  rwa [NestedSequent.subst_addForm, NestedSequent.subst_addTerm,
    base.subst_eq_self_of_notMem (.fvar z') hy_base, Term.subst_fvar_self,
    Formula.subst_openAt, Formula.subst_eq_self_of_notMem (.fvar z') ψ hy_psi,
    Term.subst_fvar_self] at d_ren

private theorem mem_vertices_base_of_nodeEqv_addForm [DecidableEq Name]
    {G base : NestedSequent Name Var Con Rel} {w w' : Name} {P : Formula Var Con Rel 0}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    (hwn : G.WellNamed) (heqv : NodeEqv G (base.addForm w P))
    (hv : (w', sg, fs) ∈ G.vertices) :
    ∃ sg' fs', (w', sg', fs') ∈ base.vertices ∧ sg.Perm sg' ∧ ∀ ξ ∈ fs, ξ ≠ P → ξ ∈ fs' := by
  have hwn_base : base.WellNamed :=
    (NestedSequent.wellNamed_addForm_iff w P base).mp (heqv.wellNamed_iff.mp hwn)
  obtain ⟨sg₁, fs₁, hsg, hfs, hv₁⟩ := heqv.mem_vertices hv
  rw [NestedSequent.addForm_def] at hv₁
  rcases (base.mem_vertices_mapLocal_iff _ hwn_base).mp hv₁ with
    ⟨_, hv_b⟩ | ⟨rfl, sg₀, fs₀, hv_b, hsg_eq, hfs_eq⟩
  · exact ⟨sg₁, fs₁, hv_b, hsg, fun ξ hξ _ ↦ hfs.mem_iff.mp hξ⟩
  · rw [hsg_eq] at hsg; rw [hfs_eq] at hfs
    exact ⟨sg₀, fs₀, hv_b, hsg,
      fun ξ hξ hne ↦ (List.mem_cons.mp (hfs.mem_iff.mp hξ)).resolve_left hne⟩

private theorem ax_base_of_nodeEqv_addForm [DecidableEq Name] {C : Set FrameCond}
    {mode : DpMode} {h : ℕ} {G base : NestedSequent Name Var Con Rel} {w w' : Name}
    {sg : List (Term Var Con)} {fs : List (Formula Var Con Rel 0)}
    {P χ : Formula Var Con Rel 0} (hp : ¬ P.IsLiteral)
    (heqv : NodeEqv G (base.addForm w P)) (hwn : G.WellNamed)
    (hv : (w', sg, fs) ∈ G.vertices) (hχ : χ ∈ fs) (hlit : χ.IsLiteral)
    (hneg : χ.neg ∈ fs) : Derivable C mode h base := by
  have hwn_b : base.WellNamed :=
    (NestedSequent.wellNamed_addForm_iff w P base).mp (heqv.wellNamed_iff.mp hwn)
  obtain ⟨sg', fs', hv', _, hsub⟩ := mem_vertices_base_of_nodeEqv_addForm hwn heqv hv
  exact Derivable.ax w' sg' fs' χ hwn_b hv' (hsub χ hχ fun hEq ↦ hp (hEq ▸ hlit)) hlit
    (hsub χ.neg hneg fun hEq ↦ hp (hEq ▸ (Formula.isLiteral_neg_iff.mpr hlit)))

private theorem notMem_freeVars_of_addForm_eqv [DecidableEq Name]
    {G base' : NestedSequent Name Var Con Rel} {w' : Name} {χ : Formula Var Con Rel 0} {y : Var}
    (hw' : w' ∈ base'.names) (heqv' : NodeEqv G (base'.addForm w' χ)) (hy : y ∉ G.freeVars) :
    y ∉ base'.freeVars ∧ y ∉ χ.freeVars := by
  have hfv : G.freeVars = base'.freeVars ∪ χ.freeVars := by
    rw [heqv'.freeVars_eq, NestedSequent.freeVars_addForm_eq χ hw']
  exact ⟨fun hm ↦ hy (hfv ▸ Or.inl hm), fun hm ↦ hy (hfv ▸ Or.inr hm)⟩

private theorem propPathLang_base_of_nodeEqv_addForm [DecidableEq Name]
    {G base : NestedSequent Name Var Con Rel} {w w' v : Name} {P : Formula Var Con Rel 0}
    {L : Set SetRel.PathWord} (heqv : NodeEqv G (base.addForm w P))
    (hp : G.PropPathLang w' L v) : base.PropPathLang w' L v := by
  have hp' := (NestedSequent.propPathLang_nodeEqv heqv w' v L).mp hp
  rw [NestedSequent.addForm_def] at hp'
  exact (NestedSequent.propPathLang_mapLocal w _ base w' v L).mp hp'

private theorem dpSideCond_base_of_nodeEqv_addForm [DecidableEq Name]
    {C : Set FrameCond} {mode : DpMode} {G base : NestedSequent Name Var Con Rel}
    {w w' v : Name} {P : Formula Var Con Rel 0}
    (heqv : NodeEqv G (base.addForm w P)) (hsc : dpSideCond C mode G w' v) :
    dpSideCond C mode base w' v := by
  have hsc' := (dpSideCond_nodeEqv heqv w' v).mp hsc
  rw [NestedSequent.addForm_def] at hsc'
  exact (dpSideCond_mapLocal w _ base w' v).mp hsc'

private theorem base_mem_names_of_nodeEqv_addForm [DecidableEq Name]
    {G base : NestedSequent Name Var Con Rel} {w z : Name} {P : Formula Var Con Rel 0}
    (heqv : NodeEqv G (base.addForm w P)) (hz : z ∈ G.names) : z ∈ base.names := by
  simpa only [NestedSequent.names_addForm] using heqv.names_perm.mem_iff.mp hz

private theorem nodeEqv_addForm2_addForm_comm [DecidableEq Name] (w w' : Name)
    (φ ψ χ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    NodeEqv (((G.addForm w' χ).addForm w φ).addForm w ψ)
      (((G.addForm w φ).addForm w ψ).addForm w' χ) :=
  (NodeEqv.addForm w ψ (NestedSequent.addForm_comm w' w χ φ G)).trans
    (NestedSequent.addForm_comm w' w χ ψ (G.addForm w φ))

private theorem nodeEqv_addForm_addTermForm_comm [DecidableEq Name] (w w' : Name)
    (χ : Formula Var Con Rel 0) (t : Term Var Con) (ξ : Formula Var Con Rel 0)
    (G : NestedSequent Name Var Con Rel) :
    NodeEqv (((G.addForm w' χ).addTerm w t).addForm w ξ)
      (((G.addTerm w t).addForm w ξ).addForm w' χ) := by
  rw [NestedSequent.addForm_addTerm_comm]
  exact NestedSequent.addForm_comm w' w χ ξ (G.addTerm w t)

private inductive InverGoal (Name : Type u₄) (Var : Type u₁) (Con : Type u₂) (Rel : ℕ → Type u₃)
  | or (φ ψ : Formula Var Con Rel 0)
  | andLeft (φ ψ : Formula Var Con Rel 0)
  | andRight (φ ψ : Formula Var Con Rel 0)
  | all (ψ : Formula Var Con Rel 1) (y : Var)
  | box (φ : Formula Var Con Rel 0) (u : Name)

private def InverGoal.principal : InverGoal Name Var Con Rel → Formula Var Con Rel 0
  | .or φ ψ => φ.or ψ
  | .andLeft φ ψ => φ.and ψ
  | .andRight φ ψ => φ.and ψ
  | .all ψ _ => ψ.all
  | .box φ _ => φ.box

private def InverGoal.apply [DecidableEq Name] (w : Name)
    (base : NestedSequent Name Var Con Rel) :
    InverGoal Name Var Con Rel → NestedSequent Name Var Con Rel
  | .or φ ψ => (base.addForm w φ).addForm w ψ
  | .andLeft φ _ => base.addForm w φ
  | .andRight _ ψ => base.addForm w ψ
  | .all ψ y => (base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))
  | .box φ u => base.addChild w (.node u [] [φ] [])

private def InverGoal.sideCond (base G : NestedSequent Name Var Con Rel) :
    InverGoal Name Var Con Rel → Prop
  | .all _ y => y ∉ G.freeVars
  | .box _ u => u ∉ base.names
  | _ => True

private def InverGoal.extraVars : InverGoal Name Var Con Rel → Set Var
  | .all _ y => {y}
  | _ => ∅

private def InverGoal.extraNames : InverGoal Name Var Con Rel → List Name
  | .box _ u => [u]
  | _ => []

private def InverGoal.freshName (z : Name) : InverGoal Name Var Con Rel → Prop
  | .box _ u => z ≠ u
  | _ => True

private theorem InverGoal.extraVars_finite (g : InverGoal Name Var Con Rel) :
    g.extraVars.Finite := by
  cases g <;> simp [InverGoal.extraVars]

private theorem InverGoal.freshName_of_mem_names {g : InverGoal Name Var Con Rel}
    {base G : NestedSequent Name Var Con Rel} {z : Name}
    (hg : g.sideCond base G) (hz : z ∈ base.names) : g.freshName z := by
  cases g with
  | box φ u => exact fun hEq ↦ hg (hEq ▸ hz)
  | _ => trivial

private theorem InverGoal.freshName_of_notMem_extraNames {g : InverGoal Name Var Con Rel} {z : Name}
    (hz : z ∉ g.extraNames) : g.freshName z := by
  cases g with
  | box φ u => exact fun hEq ↦ hz (by simp [InverGoal.extraNames, hEq])
  | _ => trivial

private theorem InverGoal.principal_not_isLiteral (g : InverGoal Name Var Con Rel) :
    ¬ g.principal.IsLiteral := by
  cases g <;> simp [InverGoal.principal]

private theorem InverGoal.principal_ne_ex (g : InverGoal Name Var Con Rel)
    (χ : Formula Var Con Rel 1) : χ.ex ≠ g.principal := by
  cases g <;> simp [InverGoal.principal]

private theorem InverGoal.principal_ne_dia (g : InverGoal Name Var Con Rel)
    (χ : Formula Var Con Rel 0) : χ.dia ≠ g.principal := by
  cases g <;> simp [InverGoal.principal]

private theorem InverGoal.principal_ne_neq (g : InverGoal Name Var Con Rel)
    (t s : ScopedTerm Var Con 0) : Formula.neq t s ≠ g.principal := by
  cases g <;> simp [InverGoal.principal]

private theorem InverGoal.apply_nodeEqv [DecidableEq Name] (g : InverGoal Name Var Con Rel)
    (w : Name) {b₁ b₂ : NestedSequent Name Var Con Rel} (h : NodeEqv b₁ b₂) :
    NodeEqv (g.apply w b₁) (g.apply w b₂) := by
  cases g with
  | or φ ψ => exact (NodeEqv.addForm w φ h).addForm w ψ
  | andLeft φ _ => exact NodeEqv.addForm w φ h
  | andRight _ ψ => exact NodeEqv.addForm w ψ h
  | all ψ y => exact (NodeEqv.addTerm w (.fvar y) h).addForm w (ψ.open0 (.fvar y))
  | box φ u => exact NodeEqv.addChild w h (.refl _)

private theorem InverGoal.apply_ax [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {g : InverGoal Name Var Con Rel}
    {base G : NestedSequent Name Var Con Rel} {w : Name} (hw : w ∈ base.names)
    (hg : g.sideCond base G) (d : Derivable C mode h base) :
    Derivable C mode h (g.apply w base) := by
  cases g with
  | or φ ψ => exact lem_wk_admiss w ψ (lem_wk_admiss w φ d)
  | andLeft φ _ => exact lem_wk_admiss w φ d
  | andRight _ ψ => exact lem_wk_admiss w ψ d
  | all ψ y => exact lem_wk_admiss w (ψ.open0 (.fvar y)) (lem_tw_admiss w (.fvar y) d)
  | box φ u =>
    exact lem_ew_admiss w (.node u [] [φ] []) (wellNamed_singleton u [φ]) (fun z hz ↦ by
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
      exact hz ▸ hg) hw d

private theorem InverGoal.mem_names_apply [DecidableEq Name] (g : InverGoal Name Var Con Rel)
    (w : Name) (base : NestedSequent Name Var Con Rel) {z : Name} (hz : z ∈ base.names) :
    z ∈ (g.apply w base).names := by
  cases g with
  | box φ u => exact (NestedSequent.mem_names_addChild w _ base).mpr (Or.inl hz)
  | _ => simp [InverGoal.apply, hz]

private theorem InverGoal.notMem_names_apply [DecidableEq Name] {g : InverGoal Name Var Con Rel}
    {w z : Name} {base : NestedSequent Name Var Con Rel}
    (hz : z ∉ base.names) (hf : g.freshName z) : z ∉ (g.apply w base).names := by
  cases g with
  | box φ u =>
    rw [InverGoal.apply, NestedSequent.mem_names_addChild]
    rintro (hm | ⟨_, hm⟩)
    · exact hz hm
    · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
      exact hf hm
  | _ => simp [InverGoal.apply, hz]

private theorem InverGoal.mem_vertices_apply [DecidableEq Name] (g : InverGoal Name Var Con Rel)
    {G base : NestedSequent Name Var Con Rel} {w w' : Name} {sg : List (Term Var Con)}
    {fs : List (Formula Var Con Rel 0)} (hwn : G.WellNamed)
    (heqv : NodeEqv G (base.addForm w g.principal)) (hv : (w', sg, fs) ∈ G.vertices) :
    ∃ sg' fs', (w', sg', fs') ∈ (g.apply w base).vertices ∧
      (∀ r ∈ sg, r ∈ sg') ∧ ∀ ξ ∈ fs, ξ ≠ g.principal → ξ ∈ fs' := by
  have hwn_b : base.WellNamed :=
    (NestedSequent.wellNamed_addForm_iff w _ base).mp (heqv.wellNamed_iff.mp hwn)
  obtain ⟨sg', fs', hv', hsg, hsub⟩ := mem_vertices_base_of_nodeEqv_addForm hwn heqv hv
  cases g with
  | or φ ψ =>
    obtain ⟨fs₁, hv₁, hsub₁⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwn_b hv'
    have hwn₁ : (base.addForm w φ).WellNamed := by
      rw [NestedSequent.wellNamed_addForm_iff]; exact hwn_b
    obtain ⟨fs₂, hv₂, hsub₂⟩ := NestedSequent.mem_vertices_addForm_subset w ψ hwn₁ hv₁
    exact ⟨sg', fs₂, hv₂, fun r hr ↦ hsg.mem_iff.mp hr,
      fun ξ hξ hne ↦ hsub₂ ξ (hsub₁ ξ (hsub ξ hξ hne))⟩
  | andLeft φ _ =>
    obtain ⟨fs₁, hv₁, hsub₁⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwn_b hv'
    exact ⟨sg', fs₁, hv₁, fun r hr ↦ hsg.mem_iff.mp hr,
      fun ξ hξ hne ↦ hsub₁ ξ (hsub ξ hξ hne)⟩
  | andRight _ ψ =>
    obtain ⟨fs₁, hv₁, hsub₁⟩ := NestedSequent.mem_vertices_addForm_subset w ψ hwn_b hv'
    exact ⟨sg', fs₁, hv₁, fun r hr ↦ hsg.mem_iff.mp hr,
      fun ξ hξ hne ↦ hsub₁ ξ (hsub ξ hξ hne)⟩
  | all ψ y =>
    obtain ⟨sg₁, hv₁, hsub_t⟩ :=
      NestedSequent.mem_vertices_addTerm_subset w (.fvar y) hwn_b hv'
    have hwn₁ : (base.addTerm w (.fvar y)).WellNamed := by
      rw [NestedSequent.wellNamed_addTerm_iff]; exact hwn_b
    obtain ⟨fs₁, hv₂, hsub_f⟩ :=
      NestedSequent.mem_vertices_addForm_subset w (ψ.open0 (.fvar y)) hwn₁ hv₁
    exact ⟨sg₁, fs₁, hv₂, fun r hr ↦ hsub_t r (hsg.mem_iff.mp hr),
      fun ξ hξ hne ↦ hsub_f ξ (hsub ξ hξ hne)⟩
  | box φ u =>
    exact ⟨sg', fs', (NestedSequent.mem_vertices_addChild w _ base).mpr (Or.inl hv'),
      fun r hr ↦ hsg.mem_iff.mp hr, hsub⟩

private theorem InverGoal.freeVars_apply_subset [DecidableEq Name]
    (g : InverGoal Name Var Con Rel) (w : Name) (base : NestedSequent Name Var Con Rel) :
    (g.apply w base).freeVars ⊆ base.freeVars ∪ g.principal.freeVars ∪ g.extraVars := by
  intro x hx
  cases g with
  | or φ ψ =>
    rcases (base.addForm w φ).freeVars_addForm_subset w ψ hx with hm | hψ
    · rcases base.freeVars_addForm_subset w φ hm with hb | hφ
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr (by simp [InverGoal.principal, hφ]))
    · exact Or.inl (Or.inr (by simp [InverGoal.principal, hψ]))
  | andLeft φ ψ =>
    rcases base.freeVars_addForm_subset w φ hx with hb | hφ
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr (by simp [InverGoal.principal, hφ]))
  | andRight φ ψ =>
    rcases base.freeVars_addForm_subset w ψ hx with hb | hψ
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr (by simp [InverGoal.principal, hψ]))
  | all ψ y =>
    rcases (base.addTerm w (.fvar y)).freeVars_addForm_subset w _ hx with hm | hψ
    · rcases base.freeVars_addTerm_subset w _ hm with hb | hy
      · exact Or.inl (Or.inl hb)
      · exact Or.inr (by simpa [InverGoal.extraVars] using hy)
    · rcases Formula.freeVars_openAt_subset 0 (.fvar y) ψ hψ with hψ' | hy
      · exact Or.inl (Or.inr (by simpa [InverGoal.principal] using hψ'))
      · exact Or.inr (by simpa [InverGoal.extraVars] using hy)
  | box φ u =>
    rcases NestedSequent.freeVars_addChild_subset w (.node u [] [φ] []) base hx with hb | hφ
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr (by simpa [InverGoal.principal] using hφ))

private theorem InverGoal.notMem_freeVars_apply [DecidableEq Name]
    {g : InverGoal Name Var Con Rel} {G base : NestedSequent Name Var Con Rel} {w : Name} {z : Var}
    (hw : w ∈ base.names) (heqv : NodeEqv G (base.addForm w g.principal))
    (hzG : z ∉ G.freeVars) (hzE : z ∉ g.extraVars) : z ∉ (g.apply w base).freeVars := by
  intro hm
  have hfv : G.freeVars = base.freeVars ∪ g.principal.freeVars := by
    rw [heqv.freeVars_eq, NestedSequent.freeVars_addForm_eq g.principal hw]
  rcases g.freeVars_apply_subset w base hm with (hb | hp) | he
  · exact hzG (hfv ▸ Or.inl hb)
  · exact hzG (hfv ▸ Or.inr hp)
  · exact hzE he

private theorem InverGoal.apply_addForm_comm [DecidableEq Name] {g : InverGoal Name Var Con Rel}
    {w w' : Name} (hfw' : g.freshName w') (χ : Formula Var Con Rel 0)
    (G : NestedSequent Name Var Con Rel) :
    NodeEqv ((g.apply w G).addForm w' χ) (g.apply w (G.addForm w' χ)) := by
  cases g with
  | or φ ψ => exact (nodeEqv_addForm2_addForm_comm w w' φ ψ χ G).symm
  | andLeft φ _ => exact NestedSequent.addForm_comm w w' φ χ G
  | andRight _ ψ => exact NestedSequent.addForm_comm w w' ψ χ G
  | all ψ y => exact (nodeEqv_addForm_addTermForm_comm w w' χ (.fvar y) (ψ.open0 (.fvar y)) G).symm
  | box φ u =>
    have hw' : w' ∉ (NestedSequent.node u [] [φ] [] : NestedSequent Name Var Con Rel).names := by
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton]
      exact hfw'
    rw [InverGoal.apply, InverGoal.apply, NestedSequent.addChild_addForm_comm hw']
    exact NodeEqv.refl _

private theorem InverGoal.apply_addTerm_comm [DecidableEq Name] {g : InverGoal Name Var Con Rel}
    {w w' : Name} (hfw' : g.freshName w') (t : Term Var Con)
    (G : NestedSequent Name Var Con Rel) :
    NodeEqv ((g.apply w G).addTerm w' t) (g.apply w (G.addTerm w' t)) := by
  cases g with
  | or φ ψ =>
    simp only [InverGoal.apply]
    rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm]
    exact NodeEqv.refl _
  | andLeft φ _ =>
    simp only [InverGoal.apply]; rw [NestedSequent.addForm_addTerm_comm]; exact NodeEqv.refl _
  | andRight _ ψ =>
    simp only [InverGoal.apply]; rw [NestedSequent.addForm_addTerm_comm]; exact NodeEqv.refl _
  | all ψ y =>
    simp only [InverGoal.apply]; rw [NestedSequent.addForm_addTerm_comm]
    exact NodeEqv.addForm w _ (NestedSequent.addTerm_comm w w' (.fvar y) t G)
  | box φ u =>
    have hw' : w' ∉ (NestedSequent.node u [] [φ] [] : NestedSequent Name Var Con Rel).names := by
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton]
      exact hfw'
    rw [InverGoal.apply, InverGoal.apply, NestedSequent.addChild_addTerm_comm hw']
    exact NodeEqv.refl _

private theorem InverGoal.apply_addChild_comm [DecidableEq Name] {g : InverGoal Name Var Con Rel}
    {w w' : Name} {H : NestedSequent Name Var Con Rel} (hfw' : g.freshName w')
    (hwH : w ∉ H.names) (G : NestedSequent Name Var Con Rel) :
    NodeEqv ((g.apply w G).addChild w' H) (g.apply w (G.addChild w' H)) := by
  cases g with
  | or φ ψ =>
    simp only [InverGoal.apply]
    rw [NestedSequent.addChild_addForm_comm hwH, NestedSequent.addChild_addForm_comm hwH]
    exact NodeEqv.refl _
  | andLeft φ _ =>
    simp only [InverGoal.apply]; rw [NestedSequent.addChild_addForm_comm hwH]; exact NodeEqv.refl _
  | andRight _ ψ =>
    simp only [InverGoal.apply]; rw [NestedSequent.addChild_addForm_comm hwH]; exact NodeEqv.refl _
  | all ψ y =>
    simp only [InverGoal.apply]
    rw [← NestedSequent.addChild_addForm_comm hwH, ← NestedSequent.addChild_addTerm_comm hwH]
    exact NodeEqv.refl _
  | box φ u =>
    have hw'n : w' ∉ (NestedSequent.node u [] [φ] [] : NestedSequent Name Var Con Rel).names := by
      simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton]
      exact hfw'
    have hwn : w ∉ H.names := hwH
    exact NestedSequent.addChild_comm hwn hw'n G

private theorem InverGoal.propPathLang_apply [DecidableEq Name] {C : Set FrameCond}
    {g : InverGoal Name Var Con Rel} {w w' v : Name} {base : NestedSequent Name Var Con Rel}
    (hw : w ∈ base.names)
    (hp : base.PropPathLang w' ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v) :
    (g.apply w base).PropPathLang w' ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) v := by
  cases g with
  | or φ ψ =>
    rw [InverGoal.apply, NestedSequent.addForm_def, NestedSequent.addForm_def,
      NestedSequent.propPathLang_mapLocal, NestedSequent.propPathLang_mapLocal]; exact hp
  | andLeft φ _ | andRight _ φ =>
    rw [InverGoal.apply, NestedSequent.addForm_def, NestedSequent.propPathLang_mapLocal]; exact hp
  | all ψ y =>
    rw [InverGoal.apply, NestedSequent.addForm_def, NestedSequent.addTerm_def,
      NestedSequent.propPathLang_mapLocal, NestedSequent.propPathLang_mapLocal]; exact hp
  | box φ u =>
    dsimp only [InverGoal.apply]
    rw [NestedSequent.propPathLang_def] at hp ⊢
    obtain ⟨s, hs, hps⟩ := hp
    exact ⟨s, hs, NestedSequent.propPath_addChild w hw hps⟩

private theorem InverGoal.dpSideCond_apply [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {g : InverGoal Name Var Con Rel} {w w' v : Name} {base : NestedSequent Name Var Con Rel}
    (hw : w ∈ base.names) (hsc : dpSideCond C mode base w' v) :
    dpSideCond C mode (g.apply w base) w' v := by
  cases g with
  | or φ ψ =>
    rw [InverGoal.apply, NestedSequent.addForm_def, NestedSequent.addForm_def,
      dpSideCond_mapLocal, dpSideCond_mapLocal]; exact hsc
  | andLeft φ _ | andRight _ φ =>
    rw [InverGoal.apply, NestedSequent.addForm_def, dpSideCond_mapLocal]; exact hsc
  | all ψ y =>
    rw [InverGoal.apply, NestedSequent.addForm_def, NestedSequent.addTerm_def,
      dpSideCond_mapLocal, dpSideCond_mapLocal]; exact hsc
  | box φ u =>
    refine dpSideCond_mono_env
      (fun z hz ↦ (NestedSequent.mem_names_addChild w _ base).mpr (Or.inl hz))
      (by rw [NestedSequent.edges_addChild hw]
          exact (Set.subset_insert _ _).trans (Set.insert_subset_insert Set.subset_union_left))
      hsc

private theorem InverGoal.sideCond_addForm_sub [DecidableEq Name]
    {g : InverGoal Name Var Con Rel} {base G : NestedSequent Name Var Con Rel} {w' : Name}
    {χ : Formula Var Con Rel 0} (hg : g.sideCond base G) (hsub : χ.freeVars ⊆ G.freeVars) :
    g.sideCond (base.addForm w' χ) (G.addForm w' χ) := by
  cases g with
  | all ψ y =>
    exact fun hm ↦ (G.freeVars_addForm_subset w' χ hm).elim hg (fun hχ ↦ hg (hsub hχ))
  | box φ u => simpa [InverGoal.sideCond] using hg
  | _ => trivial

private theorem InverGoal.sideCond_addTerm_sub [DecidableEq Name]
    {g : InverGoal Name Var Con Rel} {base G : NestedSequent Name Var Con Rel} {w' : Name}
    {t : Term Var Con} (hg : g.sideCond base G) (hsub : t.freeVars ⊆ G.freeVars) :
    g.sideCond (base.addTerm w' t) (G.addTerm w' t) := by
  cases g with
  | all ψ y =>
    exact fun hm ↦ (G.freeVars_addTerm_subset w' t hm).elim hg (fun ht ↦ hg (hsub ht))
  | box φ u => simpa [InverGoal.sideCond] using hg
  | _ => trivial

private theorem InverGoal.sideCond_nidref [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {g : InverGoal Name Var Con Rel}
    {base G : NestedSequent Name Var Con Rel} {w' : Name} {t : Term Var Con}
    (hg : g.sideCond base G)
    (dprem : Derivable C mode h (G.addForm w' (.neq (.free t) (.free t)))) :
    ∃ t', g.sideCond (base.addForm w' (.neq (.free t') (.free t')))
        (G.addForm w' (.neq (.free t') (.free t'))) ∧
      Derivable C mode h (G.addForm w' (.neq (.free t') (.free t'))) := by
  cases g with
  | all ψ y =>
    obtain ⟨z', hz'⟩ := exists_fresh_var (Set.finite_singleton y)
    have hne : z' ≠ y := fun hEq ↦ hz' (Set.mem_singleton_iff.mpr hEq)
    have d_ren := lem_ps_admiss y (.fvar z') dprem
    rw [NestedSequent.subst_addForm, G.subst_eq_self_of_notMem (.fvar z') hg,
      Formula.subst_neq, ScopedTerm.subst_inr] at d_ren
    refine ⟨t.subst y (.fvar z'), fun hm ↦ (G.freeVars_addForm_subset w' _ hm).elim hg ?_, d_ren⟩
    intro hneq
    simp only [Formula.freeVars_neq, ScopedTerm.freeVars_inr, Set.mem_union, or_self] at hneq
    exact term_freeVars_subst_fvar hne t hneq
  | box φ u => exact ⟨t, by simpa [InverGoal.sideCond] using hg, dprem⟩
  | _ => exact ⟨t, trivial, dprem⟩

private theorem InverGoal.sideCond_cd [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {g : InverGoal Name Var Con Rel}
    {base G : NestedSequent Name Var Con Rel} {w' : Name} {t : Term Var Con}
    (hg : g.sideCond base G) (dprem : Derivable C mode h (G.addTerm w' t)) :
    ∃ t', g.sideCond (base.addTerm w' t') (G.addTerm w' t') ∧
      Derivable C mode h (G.addTerm w' t') := by
  cases g with
  | all ψ y =>
    obtain ⟨z', hz'⟩ := exists_fresh_var (Set.finite_singleton y)
    have hne : z' ≠ y := fun hEq ↦ hz' (Set.mem_singleton_iff.mpr hEq)
    have d_ren := lem_ps_admiss y (.fvar z') dprem
    rw [NestedSequent.subst_addTerm, G.subst_eq_self_of_notMem (.fvar z') hg] at d_ren
    exact ⟨t.subst y (.fvar z'),
      fun hm ↦ (G.freeVars_addTerm_subset w' _ hm).elim hg (term_freeVars_subst_fvar hne t), d_ren⟩
  | box φ u => exact ⟨t, by simpa [InverGoal.sideCond] using hg, dprem⟩
  | _ => exact ⟨t, trivial, dprem⟩

end Helpers

section InvertibilityProof

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem inver_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} (g : InverGoal Name Var Con Rel) {base G : NestedSequent Name Var Con Rel}
      {w : Name}, w ∈ base.names → NodeEqv G (base.addForm w g.principal) → g.sideCond base G →
      Derivable C mode h G → Derivable C mode h (g.apply w base)
  | 0, g, base, G, w, hw, heqv, hg, d => by
    cases d with
    | ax w' sg fs χ hwn hv hχ hlit hneg =>
      exact g.apply_ax hw hg
        (ax_base_of_nodeEqv_addForm g.principal_not_isLiteral heqv hwn hv hχ hlit hneg)
  | h + 1, g, base, G, w, hw, heqv, hg, d => by
    have hwnG := d.wellNamed
    have hwn_base : base.WellNamed :=
      (NestedSequent.wellNamed_addForm_iff w g.principal base).mp (heqv.wellNamed_iff.mp hwnG)
    cases d with
    | ax w' sg fs χ hwn hv hχ hlit hneg =>
      exact g.apply_ax hw hg
        (ax_base_of_nodeEqv_addForm g.principal_not_isLiteral heqv hwn hv hχ hlit hneg)
    | or w' χ₁ χ₂ base' _ hw' heqv' dprem =>
      have hwn_b' : base'.WellNamed :=
        (NestedSequent.wellNamed_addForm_iff w' _ base').mp (heqv'.wellNamed_iff.mp hwnG)
      rcases NodeEqv.split_addForm hwn_b' hw' hw (heqv'.symm.trans heqv) with
        ⟨rfl, heq, hbb'⟩ | ⟨G', _, hnamesG', _, _, hbase', hbase⟩
      · cases g with
        | or φ ψ =>
          rcases Formula.or.inj heq with ⟨rfl, rfl⟩
          exact Derivable.weaken_height (Nat.le_succ h)
            (dprem.nodeEqv ((NodeEqv.addForm w' χ₁ hbb').addForm w' χ₂))
        | _ => simp [InverGoal.principal] at heq
      · have hw_G' : w ∈ G'.names := base_mem_names_of_nodeEqv_addForm hbase hw
        have hfw'_b : g.freshName w' :=
          g.freshName_of_mem_names hg (hbase.names_perm.mem_iff.mpr (by simp [hnamesG' ▸ hw']))
        have hg_p : g.sideCond ((G'.addForm w' χ₁).addForm w' χ₂)
            ((base'.addForm w' χ₁).addForm w' χ₂) := by
          cases g with
          | all ψ y =>
            have hy' := notMem_freeVars_of_addForm_eqv hw' heqv' hg
            simp only [Formula.freeVars_or, Set.mem_union, not_or] at hy'
            exact fun hm ↦ ((base'.addForm w' χ₁).freeVars_addForm_subset w' χ₂ hm).elim
              (fun hm' ↦ (base'.freeVars_addForm_subset w' χ₁ hm').elim hy'.1 hy'.2.1) hy'.2.2
          | box φ u =>
            exact fun hm ↦ hg (hbase.names_perm.mem_iff.mpr (by simpa using hm))
          | _ => trivial
        have heqv_p := ((NodeEqv.addForm w' χ₁ hbase').addForm w' χ₂).trans
          ((NodeEqv.addForm w' χ₂ (NestedSequent.addForm_comm w w' g.principal χ₁ G')).trans
            (NestedSequent.addForm_comm w w' g.principal χ₂ (G'.addForm w' χ₁)))
        have ih := inver_aux g (w := w) (by simpa using hw_G') heqv_p hg_p dprem
        have ih' := ih.nodeEqv (((g.apply_addForm_comm hfw'_b χ₂ (G'.addForm w' χ₁)).symm).trans
          (NodeEqv.addForm w' χ₂ (g.apply_addForm_comm hfw'_b χ₁ G').symm))
        exact Derivable.or w' χ₁ χ₂ (g.apply w G') (g.apply w base)
          (g.mem_names_apply w G' (hnamesG' ▸ hw'))
          ((g.apply_nodeEqv w hbase).trans (g.apply_addForm_comm hfw'_b (χ₁.or χ₂) G').symm) ih'
    | and w' χ₁ χ₂ base' _ hw' heqv' d₁ d₂ =>
      have hwn_b' : base'.WellNamed :=
        (NestedSequent.wellNamed_addForm_iff w' _ base').mp (heqv'.wellNamed_iff.mp hwnG)
      rcases NodeEqv.split_addForm hwn_b' hw' hw (heqv'.symm.trans heqv) with
        ⟨rfl, heq, hbb'⟩ | ⟨G', _, hnamesG', _, _, hbase', hbase⟩
      · cases g with
        | andLeft φ ψ =>
          rcases Formula.and.inj heq with ⟨rfl, rfl⟩
          exact Derivable.weaken_height (Nat.le_succ h) (d₁.nodeEqv (NodeEqv.addForm w' χ₁ hbb'))
        | andRight φ ψ =>
          rcases Formula.and.inj heq with ⟨rfl, rfl⟩
          exact Derivable.weaken_height (Nat.le_succ h) (d₂.nodeEqv (NodeEqv.addForm w' χ₂ hbb'))
        | _ => simp [InverGoal.principal] at heq
      · have hw_G' : w ∈ G'.names := base_mem_names_of_nodeEqv_addForm hbase hw
        have hfw'_b : g.freshName w' :=
          g.freshName_of_mem_names hg (hbase.names_perm.mem_iff.mpr (by simp [hnamesG' ▸ hw']))
        have hg_1 : g.sideCond (G'.addForm w' χ₁) (base'.addForm w' χ₁) := by
          cases g with
          | all ψ y =>
            have hy' := notMem_freeVars_of_addForm_eqv hw' heqv' hg
            simp only [Formula.freeVars_and, Set.mem_union, not_or] at hy'
            exact fun hm ↦ (base'.freeVars_addForm_subset w' χ₁ hm).elim hy'.1 hy'.2.1
          | box φ u => exact fun hm ↦ hg (hbase.names_perm.mem_iff.mpr (by simpa using hm))
          | _ => trivial
        have hg_2 : g.sideCond (G'.addForm w' χ₂) (base'.addForm w' χ₂) := by
          cases g with
          | all ψ y =>
            have hy' := notMem_freeVars_of_addForm_eqv hw' heqv' hg
            simp only [Formula.freeVars_and, Set.mem_union, not_or] at hy'
            exact fun hm ↦ (base'.freeVars_addForm_subset w' χ₂ hm).elim hy'.1 hy'.2.2
          | box φ u => exact fun hm ↦ hg (hbase.names_perm.mem_iff.mpr (by simpa using hm))
          | _ => trivial
        have ih₁ := inver_aux g (w := w) (by simpa using hw_G')
          ((NodeEqv.addForm w' χ₁ hbase').trans (NestedSequent.addForm_comm w w' g.principal χ₁ G'))
          hg_1 d₁
        have ih₂ := inver_aux g (w := w) (by simpa using hw_G')
          ((NodeEqv.addForm w' χ₂ hbase').trans (NestedSequent.addForm_comm w w' g.principal χ₂ G'))
          hg_2 d₂
        exact Derivable.and w' χ₁ χ₂ (g.apply w G') (g.apply w base)
          (g.mem_names_apply w G' (hnamesG' ▸ hw'))
          ((g.apply_nodeEqv w hbase).trans (g.apply_addForm_comm hfw'_b (χ₁.and χ₂) G').symm)
          (ih₁.nodeEqv (g.apply_addForm_comm hfw'_b χ₁ G').symm)
          (ih₂.nodeEqv (g.apply_addForm_comm hfw'_b χ₂ G').symm)
    | ex w' sg fs t χ _ hv ht hex dprem =>
      obtain ⟨sg', fs', hv', hsub_t, hsub_f⟩ := g.mem_vertices_apply hwnG heqv hv
      have hfw'_b : g.freshName w' :=
        g.freshName_of_mem_names hg (base_mem_names_of_nodeEqv_addForm heqv
          (G.fst_mem_names_of_mem_vertices hv))
      have hfv := freeVars_of_mem_vertices hwnG hv
      have hsub_fv : (χ.open0 t).freeVars ⊆ G.freeVars := fun _ hm ↦
        (Formula.freeVars_openAt_subset 0 t χ hm).elim
          (fun hχ ↦ hfv.2 _ hex (by simpa using hχ)) (fun ht' ↦ hfv.1 t ht ht')
      have ih := inver_aux g (w := w) (by simpa using hw)
        ((NodeEqv.addForm w' (χ.open0 t) heqv).trans
          (NestedSequent.addForm_comm w w' g.principal (χ.open0 t) base))
        (g.sideCond_addForm_sub hg hsub_fv) dprem
      exact Derivable.ex w' sg' fs' t χ (g.apply w base) hv' (hsub_t t ht)
        (hsub_f _ hex (g.principal_ne_ex χ)) (ih.nodeEqv (g.apply_addForm_comm hfw'_b _ base).symm)
    | all w' y' χ base' _ hw' heqv' hy' dprem =>
      have hwn_b' : base'.WellNamed :=
        (NestedSequent.wellNamed_addForm_iff w' _ base').mp (heqv'.wellNamed_iff.mp hwnG)
      rcases NodeEqv.split_addForm hwn_b' hw' hw (heqv'.symm.trans heqv) with
        ⟨rfl, heq, hbb'⟩ | ⟨G', _, hnamesG', _, _, hbase', hbase⟩
      · cases g with
        | all ψ y =>
          rcases Formula.all.inj heq with rfl
          exact Derivable.weaken_height (Nat.le_succ h)
            ((rename_all_premise (z' := y) hw' heqv' hy' dprem).nodeEqv
              ((NodeEqv.addTerm w' (.fvar y) hbb').addForm w' (χ.open0 (.fvar y))))
        | _ => simp [InverGoal.principal] at heq
      · have hw_G' : w ∈ G'.names := base_mem_names_of_nodeEqv_addForm hbase hw
        have hfw'_b : g.freshName w' :=
          g.freshName_of_mem_names hg (hbase.names_perm.mem_iff.mpr (by simp [hnamesG' ▸ hw']))
        obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union g.extraVars_finite)
        simp only [Set.mem_union, not_or] at hz'
        have d_ren := rename_all_premise (z' := z') hw' heqv' hy' dprem
        have hg_p : g.sideCond ((G'.addTerm w' (.fvar z')).addForm w' (χ.open0 (.fvar z')))
            ((base'.addTerm w' (.fvar z')).addForm w' (χ.open0 (.fvar z'))) := by
          cases g with
          | all ψ y =>
            have hy_b' := notMem_freeVars_of_addForm_eqv hw' heqv' hg
            have hzy : z' ≠ y := fun hEq ↦ hz'.2 (by simp [InverGoal.extraVars, hEq])
            intro hm
            rcases (base'.addTerm w' (.fvar z')).freeVars_addForm_subset w' _ hm with hm' | hχ
            · refine (base'.freeVars_addTerm_subset w' _ hm').elim hy_b'.1 (fun hmem ↦ hzy ?_)
              simp only [Term.freeVars_fvar, Set.mem_singleton_iff] at hmem
              exact hmem.symm
            · refine (Formula.freeVars_openAt_subset 0 (.fvar z') χ hχ).elim
                (fun hmem ↦ hy_b'.2 (by simpa using hmem)) (fun hmem ↦ hzy ?_)
              simp only [Term.freeVars_fvar, Set.mem_singleton_iff] at hmem
              exact hmem.symm
          | box φ u => exact fun hm ↦ hg (hbase.names_perm.mem_iff.mpr (by simpa using hm))
          | _ => trivial
        have heqv_p : NodeEqv ((base'.addTerm w' (.fvar z')).addForm w' (χ.open0 (.fvar z')))
            (((G'.addTerm w' (.fvar z')).addForm w' (χ.open0 (.fvar z'))).addForm w
              g.principal) := by
          refine ((NodeEqv.addTerm w' (.fvar z') hbase').addForm w' _).trans ?_
          rw [NestedSequent.addForm_addTerm_comm]
          exact NestedSequent.addForm_comm w w' g.principal _ (G'.addTerm w' (.fvar z'))
        have ih := inver_aux g (w := w) (by simpa using hw_G') heqv_p hg_p d_ren
        have ih' : Derivable C mode h
            (((g.apply w G').addTerm w' (.fvar z')).addForm w' (χ.open0 (.fvar z'))) :=
          ih.nodeEqv ((g.apply_addForm_comm hfw'_b _ (G'.addTerm w' (.fvar z'))).symm.trans
            (NodeEqv.addForm w' _ (g.apply_addTerm_comm hfw'_b (.fvar z') G').symm))
        have hz'_sub : z' ∉ (g.apply w base).freeVars :=
          g.notMem_freeVars_apply hw heqv hz'.1 hz'.2
        exact Derivable.all w' z' χ (g.apply w G') (g.apply w base)
          (g.mem_names_apply w G' (hnamesG' ▸ hw'))
          ((g.apply_nodeEqv w hbase).trans (g.apply_addForm_comm hfw'_b χ.all G').symm)
          hz'_sub ih'
    | dia w' v sg fs χ _ hv hdia hv_in hpath dprem =>
      obtain ⟨sg', fs', hv', _, hsub_f⟩ := g.mem_vertices_apply hwnG heqv hv
      have hv_b := base_mem_names_of_nodeEqv_addForm heqv hv_in
      have hfv_b : g.freshName v := g.freshName_of_mem_names hg hv_b
      have hfv := freeVars_of_mem_vertices hwnG hv
      have hsub_fv : χ.freeVars ⊆ G.freeVars := fun _ hx ↦ hfv.2 _ hdia (by simpa using hx)
      have ih := inver_aux g (w := w) (by simpa using hw)
        ((NodeEqv.addForm v χ heqv).trans (NestedSequent.addForm_comm w v g.principal χ base))
        (g.sideCond_addForm_sub hg hsub_fv) dprem
      exact Derivable.dia w' v sg' fs' χ (g.apply w base) hv'
        (hsub_f _ hdia (g.principal_ne_dia χ)) (g.mem_names_apply w base hv_b)
        (g.propPathLang_apply hw (propPathLang_base_of_nodeEqv_addForm heqv hpath))
        (ih.nodeEqv (g.apply_addForm_comm hfv_b χ base).symm)
    | box w' u' χ base' _ hw' heqv' hu' dprem =>
      have hwn_b' : base'.WellNamed :=
        (NestedSequent.wellNamed_addForm_iff w' _ base').mp (heqv'.wellNamed_iff.mp hwnG)
      rcases NodeEqv.split_addForm hwn_b' hw' hw (heqv'.symm.trans heqv) with
        ⟨rfl, heq, hbb'⟩ | ⟨G', _, hnamesG', _, _, hbase', hbase⟩
      · cases g with
        | box φ u =>
          rcases Formula.box.inj heq with rfl
          have hu_b' : u ∉ base'.names := fun hm ↦ hg (hbb'.names_perm.mem_iff.mp hm)
          exact Derivable.weaken_height (Nat.le_succ h)
            ((Derivable.rename_fresh_child [χ] hw' hu' hu_b' dprem).nodeEqv
              (NodeEqv.addChild w' hbb' (.refl _)))
        | _ => simp [InverGoal.principal] at heq
      · have hw_G' : w ∈ G'.names := base_mem_names_of_nodeEqv_addForm hbase hw
        have hfw'_b : g.freshName w' :=
          g.freshName_of_mem_names hg (hbase.names_perm.mem_iff.mpr (by simp [hnamesG' ▸ hw']))
        obtain ⟨u'', hu''⟩ := exists_fresh_name (base'.names ++ base.names ++ g.extraNames)
        simp only [List.mem_append, not_or] at hu''
        have d_ren := Derivable.rename_fresh_child [χ] hw' hu' hu''.1.1 dprem
        have hw_n'' :
            w ∉ (NestedSequent.node u'' [] [χ] [] : NestedSequent Name Var Con Rel).names := by
          simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton]
          exact fun hEq ↦ hu''.1.2 (hEq ▸ hw)
        have hfn'' : g.freshName u'' := g.freshName_of_notMem_extraNames hu''.2
        have hg_p : g.sideCond (G'.addChild w' (.node u'' [] [χ] []))
            (base'.addChild w' (.node u'' [] [χ] [])) := by
          cases g with
          | all ψ y =>
            have hy_b' := notMem_freeVars_of_addForm_eqv hw' heqv' hg
            exact fun hm ↦
              (NestedSequent.freeVars_addChild_subset w' (.node u'' [] [χ] []) base' hm).elim
                hy_b'.1 (fun hmem ↦ hy_b'.2 (by simpa using hmem))
          | box φ u =>
            have hu_G' : u ∉ G'.names :=
              fun hm ↦ hg (hbase.names_perm.mem_iff.mpr (by simpa using hm))
            dsimp only [InverGoal.sideCond]
            rw [NestedSequent.mem_names_addChild]
            rintro (hm | ⟨_, hm⟩)
            · exact hu_G' hm
            · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
              exact absurd hm (fun hEq ↦ hu''.2 (by simp [InverGoal.extraNames, hEq]))
          | _ => trivial
        have heqv_p : NodeEqv (base'.addChild w' (.node u'' [] [χ] []))
            ((G'.addChild w' (.node u'' [] [χ] [])).addForm w g.principal) := by
          rw [NestedSequent.addChild_addForm_comm hw_n'']
          exact NodeEqv.addChild w' hbase' (.refl _)
        have ih := inver_aux g (w := w)
          ((NestedSequent.mem_names_addChild w' _ G').mpr (Or.inl hw_G')) heqv_p hg_p d_ren
        have ih' := ih.nodeEqv (g.apply_addChild_comm hfw'_b hw_n'' G').symm
        have hu''_G' : u'' ∉ (g.apply w G').names :=
          g.notMem_names_apply (fun hm ↦ hu''.1.1 (hnamesG' ▸ hm)) hfn''
        exact Derivable.box w' u'' χ (g.apply w G') (g.apply w base)
          (g.mem_names_apply w G' (hnamesG' ▸ hw'))
          ((g.apply_nodeEqv w hbase).trans (g.apply_addForm_comm hfw'_b χ.box G').symm)
          hu''_G' ih'
    | nidref w' t _ hw' dprem =>
      have hw'_b := base_mem_names_of_nodeEqv_addForm heqv hw'
      have hfw'_b := g.freshName_of_mem_names hg hw'_b
      obtain ⟨t', hg_p, d_ren⟩ := g.sideCond_nidref hg dprem
      have ih := inver_aux g (w := w) (by simpa using hw)
        ((NodeEqv.addForm w' _ heqv).trans (NestedSequent.addForm_comm w w' g.principal _ base))
        hg_p d_ren
      exact Derivable.nidref w' t' (g.apply w base) (g.mem_names_apply w base hw'_b)
        (ih.nodeEqv (g.apply_addForm_comm hfw'_b _ base).symm)
    | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
      obtain ⟨sg', fs', hv', _, hsub_f⟩ := g.mem_vertices_apply hwnG heqv hv
      have hfw'_b := g.freshName_of_mem_names hg (base_mem_names_of_nodeEqv_addForm heqv
        (G.fst_mem_names_of_mem_vertices hv))
      have hfv := freeVars_of_mem_vertices hwnG hv
      have hsub_fv : (N.open0 s).freeVars ⊆ G.freeVars := fun _ hm ↦
        (Formula.freeVars_openAt_subset 0 s N hm).elim
          (fun hN' ↦ hfv.2 _ hN (formula_freeVars_subset_openAt 0 t N hN'))
          (fun hs' ↦ hfv.2 _ hneq (by simp [hs']))
      have ih := inver_aux g (w := w) (by simpa using hw)
        ((NodeEqv.addForm w' (N.open0 s) heqv).trans
          (NestedSequent.addForm_comm w w' g.principal (N.open0 s) base))
        (g.sideCond_addForm_sub hg hsub_fv) dprem
      exact Derivable.idrep w' sg' fs' t s N (g.apply w base) hv'
        (hsub_f _ hneq (g.principal_ne_neq _ _)) hneg
        (hsub_f _ hN (fun hEq ↦ g.principal_not_isLiteral (hEq ▸ hneg.isLiteral.openAt 0 t)))
        (ih.nodeEqv (g.apply_addForm_comm hfw'_b _ base).symm)
    | drep w' sg fs t s _ hv ht hneq dprem =>
      obtain ⟨sg', fs', hv', hsub_t, hsub_f⟩ := g.mem_vertices_apply hwnG heqv hv
      have hfw'_b := g.freshName_of_mem_names hg (base_mem_names_of_nodeEqv_addForm heqv
        (G.fst_mem_names_of_mem_vertices hv))
      have hfv := freeVars_of_mem_vertices hwnG hv
      have hsub_fv : s.freeVars ⊆ G.freeVars := fun _ hs ↦ hfv.2 _ hneq (by simp [hs])
      have heqv_p := NodeEqv.addTerm w' s heqv
      rw [NestedSequent.addForm_addTerm_comm] at heqv_p
      have ih := inver_aux g (w := w) (by simpa using hw) heqv_p
        (g.sideCond_addTerm_sub hg hsub_fv) dprem
      exact Derivable.drep w' sg' fs' t s (g.apply w base) hv' (hsub_t t ht)
        (hsub_f _ hneq (g.principal_ne_neq _ _))
        (ih.nodeEqv (g.apply_addTerm_comm hfw'_b s base).symm)
    | idrig w' v sg fs s t _ hv hneq hv_in hne dprem =>
      obtain ⟨sg', fs', hv', _, hsub_f⟩ := g.mem_vertices_apply hwnG heqv hv
      have hv_b := base_mem_names_of_nodeEqv_addForm heqv hv_in
      have hfv_b := g.freshName_of_mem_names hg hv_b
      have hfv := freeVars_of_mem_vertices hwnG hv
      have hsub_fv :
          (Formula.neq (.free s) (.free t) : Formula Var Con Rel 0).freeVars ⊆ G.freeVars :=
        hfv.2 _ hneq
      have ih := inver_aux g (w := w) (by simpa using hw)
        ((NodeEqv.addForm v _ heqv).trans (NestedSequent.addForm_comm w v g.principal _ base))
        (g.sideCond_addForm_sub hg hsub_fv) dprem
      exact Derivable.idrig w' v sg' fs' s t (g.apply w base) hv'
        (hsub_f _ hneq (g.principal_ne_neq _ _)) (g.mem_names_apply w base hv_b) hne
        (ih.nodeEqv (g.apply_addForm_comm hfv_b _ base).symm)
    | dp w' v sg fs t _ hdom hv ht hv_in hne hsc dprem =>
      obtain ⟨sg', fs', hv', hsub_t, _⟩ := g.mem_vertices_apply hwnG heqv hv
      have hv_b := base_mem_names_of_nodeEqv_addForm heqv hv_in
      have hfv_b := g.freshName_of_mem_names hg hv_b
      have hfv := freeVars_of_mem_vertices hwnG hv
      have heqv_p := NodeEqv.addTerm v t heqv
      rw [NestedSequent.addForm_addTerm_comm] at heqv_p
      have ih := inver_aux g (w := w) (by simpa using hw) heqv_p
        (g.sideCond_addTerm_sub hg (hfv.1 t ht)) dprem
      exact Derivable.dp w' v sg' fs' t (g.apply w base) hdom hv' (hsub_t t ht)
        (g.mem_names_apply w base hv_b) hne
        (g.dpSideCond_apply hw (dpSideCond_base_of_nodeEqv_addForm heqv hsc))
        (ih.nodeEqv (g.apply_addTerm_comm hfv_b t base).symm)
    | d w' u' _ hser hw' hu' dprem =>
      have hw'_b := base_mem_names_of_nodeEqv_addForm heqv hw'
      have hfw'_b := g.freshName_of_mem_names hg hw'_b
      obtain ⟨u'', hu''⟩ := exists_fresh_name (G.names ++ base.names ++ g.extraNames)
      simp only [List.mem_append, not_or] at hu''
      have d_ren := Derivable.rename_fresh_child [] hw' hu' hu''.1.1 dprem
      have hw_n'' :
          w ∉ (NestedSequent.node u'' [] [] [] : NestedSequent Name Var Con Rel).names := by
        simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton]
        exact fun hEq ↦ hu''.1.2 (hEq ▸ hw)
      have hfn'' : g.freshName u'' := g.freshName_of_notMem_extraNames hu''.2
      have hg_p : g.sideCond (base.addChild w' (.node u'' [] [] []))
          (G.addChild w' (.node u'' [] [] [])) := by
        cases g with
        | all ψ y =>
          exact fun hm ↦
            (NestedSequent.freeVars_addChild_subset w' (.node u'' [] [] []) G hm).elim hg
              (by simp)
        | box φ u =>
          dsimp only [InverGoal.sideCond]
          rw [NestedSequent.mem_names_addChild]
          rintro (hm | ⟨_, hm⟩)
          · exact hg hm
          · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
            exact absurd hm (fun hEq ↦ hu''.2 (by simp [InverGoal.extraNames, hEq]))
        | _ => trivial
      have heqv_p : NodeEqv (G.addChild w' (.node u'' [] [] []))
          ((base.addChild w' (.node u'' [] [] [])).addForm w g.principal) := by
        rw [NestedSequent.addChild_addForm_comm hw_n'']
        exact NodeEqv.addChild w' heqv (.refl _)
      have ih := inver_aux g (w := w)
        ((NestedSequent.mem_names_addChild w' _ base).mpr (Or.inl hw)) heqv_p hg_p d_ren
      have ih' := ih.nodeEqv (g.apply_addChild_comm hfw'_b hw_n'' base).symm
      exact Derivable.d w' u'' (g.apply w base) hser (g.mem_names_apply w base hw'_b)
        (g.notMem_names_apply hu''.1.2 hfn'') ih'
    | ne w' y' _ hne hw' hy' dprem =>
      have hw'_b := base_mem_names_of_nodeEqv_addForm heqv hw'
      have hfw'_b := g.freshName_of_mem_names hg hw'_b
      obtain ⟨z', hz'⟩ := exists_fresh_var
        ((G.finite_freeVars.union base.finite_freeVars).union g.extraVars_finite)
      simp only [Set.mem_union, not_or] at hz'
      have d_ren := lem_ps_admiss y' (.fvar z') dprem
      rw [NestedSequent.subst_addTerm, G.subst_eq_self_of_notMem (.fvar z') hy',
        Term.subst_fvar_self] at d_ren
      have hg_p : g.sideCond (base.addTerm w' (.fvar z')) (G.addTerm w' (.fvar z')) := by
        cases g with
        | all ψ y =>
          have hzy : z' ≠ y := fun hEq ↦ hz'.2 (by simp [InverGoal.extraVars, hEq])
          refine fun hm ↦ (G.freeVars_addTerm_subset w' _ hm).elim hg (fun hmem ↦ hzy ?_)
          simp only [Term.freeVars_fvar, Set.mem_singleton_iff] at hmem
          exact hmem.symm
        | box φ u => simpa [InverGoal.sideCond] using hg
        | _ => trivial
      have heqv_p := NodeEqv.addTerm w' (.fvar z') heqv
      rw [NestedSequent.addForm_addTerm_comm] at heqv_p
      have ih := inver_aux g (w := w) (by simpa using hw) heqv_p hg_p d_ren
      have hz'_sub : z' ∉ (g.apply w base).freeVars :=
        g.notMem_freeVars_apply hw heqv hz'.1.1 hz'.2
      exact Derivable.ne w' z' (g.apply w base) hne (g.mem_names_apply w base hw'_b) hz'_sub
        (ih.nodeEqv (g.apply_addTerm_comm hfw'_b (.fvar z') base).symm)
    | cd w' t _ hcd hw' dprem =>
      have hw'_b := base_mem_names_of_nodeEqv_addForm heqv hw'
      have hfw'_b := g.freshName_of_mem_names hg hw'_b
      obtain ⟨t', hg_p, d_ren⟩ := g.sideCond_cd hg dprem
      have heqv_p := NodeEqv.addTerm w' t' heqv
      rw [NestedSequent.addForm_addTerm_comm] at heqv_p
      have ih := inver_aux g (w := w) (by simpa using hw) heqv_p hg_p d_ren
      exact Derivable.cd w' t' (g.apply w base) hcd (g.mem_names_apply w base hw'_b)
        (ih.nodeEqv (g.apply_addTerm_comm hfw'_b t' base).symm)

end InvertibilityProof

section RemovingAndCumulativeInvertibility

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

public section

/-- **Lemma (`lem:hp-inver`, `∨`)**: height-preserving invertibility of `∨` in `NQ°.K(C)`. -/
theorem lem_or_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    {base G : NestedSequent Name Var Con Rel} {w : Name} {φ ψ : Formula Var Con Rel 0}
    (hw : w ∈ base.names) (heqv : NodeEqv G (base.addForm w (φ.or ψ)))
    (d : Derivable C mode h G) :
    Derivable C mode h ((base.addForm w φ).addForm w ψ) :=
  inver_aux (.or φ ψ) hw heqv trivial d

/-- **Lemma (`lem:hp-inver`, `∧` left)**: height-preserving left invertibility of `∧` in
`NQ°.K(C)`. -/
theorem lem_and_inver_left [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    {base G : NestedSequent Name Var Con Rel} {w : Name} {φ ψ : Formula Var Con Rel 0}
    (hw : w ∈ base.names) (heqv : NodeEqv G (base.addForm w (φ.and ψ)))
    (d : Derivable C mode h G) :
    Derivable C mode h (base.addForm w φ) :=
  inver_aux (.andLeft φ ψ) hw heqv trivial d

/-- **Lemma (`lem:hp-inver`, `∧` right)**: height-preserving right invertibility of `∧` in
`NQ°.K(C)`. -/
theorem lem_and_inver_right [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    {base G : NestedSequent Name Var Con Rel} {w : Name} {φ ψ : Formula Var Con Rel 0}
    (hw : w ∈ base.names) (heqv : NodeEqv G (base.addForm w (φ.and ψ)))
    (d : Derivable C mode h G) :
    Derivable C mode h (base.addForm w ψ) :=
  inver_aux (.andRight φ ψ) hw heqv trivial d

/-- **Lemma (`lem:hp-inver`, `∀`)**: height-preserving invertibility of `∀` in `NQ°.K(C)` for any
eigen-variable `y ∉ G.freeVars`. -/
theorem lem_all_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    {base G : NestedSequent Name Var Con Rel} {w : Name} {ψ : Formula Var Con Rel 1} {y : Var}
    (hw : w ∈ base.names) (heqv : NodeEqv G (base.addForm w ψ.all)) (hy : y ∉ G.freeVars)
    (d : Derivable C mode h G) :
    Derivable C mode h ((base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))) :=
  inver_aux (.all ψ y) hw heqv hy d

/-- **Lemma (`lem:hp-inver`, `□`)**: height-preserving invertibility of `□` in `NQ°.K(C)` for any
fresh child name `u ∉ base.names`. -/
theorem lem_box_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ}
    {base G : NestedSequent Name Var Con Rel} {w u : Name} {φ : Formula Var Con Rel 0}
    (hw : w ∈ base.names) (heqv : NodeEqv G (base.addForm w φ.box)) (hu : u ∉ base.names)
    (d : Derivable C mode h G) :
    Derivable C mode h (base.addChild w (.node u [] [φ] [])) :=
  inver_aux (.box φ u) hw heqv hu d

/-- **Lemma (`lem:hp-inver`, `∃`)**: height-preserving invertibility of `∃` in `NQ°.K(C)`. -/
theorem lem_ex_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t : Term Var Con) (ψ : Formula Var Con Rel 1) (d : Derivable C mode h G) :
    Derivable C mode h (G.addForm w (ψ.open0 t)) :=
  lem_wk_admiss w (ψ.open0 t) d

/-- **Lemma (`lem:hp-inver`, `◇`)**: height-preserving invertibility of `◇` in `NQ°.K(C)`. -/
theorem lem_dia_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (u : Name) (φ : Formula Var Con Rel 0) (d : Derivable C mode h G) :
    Derivable C mode h (G.addForm u φ) :=
  lem_wk_admiss u φ d

/-- **Lemma (`lem:hp-inver`, `ref_≠`)**: height-preserving invertibility of `ref_≠` in
`NQ°.K(C)`. -/
theorem lem_nidref_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t : Term Var Con) (d : Derivable C mode h G) :
    Derivable C mode h (G.addForm w (.neq (.free t) (.free t))) :=
  lem_wk_admiss w (.neq (.free t) (.free t)) d

/-- **Lemma (`lem:hp-inver`, `rep_≠`)**: height-preserving invertibility of `rep_≠` in
`NQ°.K(C)`. -/
theorem lem_idrep_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (s : Term Var Con) (N : Formula Var Con Rel 1) (d : Derivable C mode h G) :
    Derivable C mode h (G.addForm w (N.open0 s)) :=
  lem_wk_admiss w (N.open0 s) d

/-- **Lemma (`lem:hp-inver`, `rep_d`)**: height-preserving invertibility of `rep_d` in
`NQ°.K(C)`. -/
theorem lem_drep_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (s : Term Var Con) (d : Derivable C mode h G) :
    Derivable C mode h (G.addTerm w s) :=
  lem_tw_admiss w s d

/-- **Lemma (`lem:hp-inver`, `rig_≠`)**: height-preserving invertibility of `rig_≠` in
`NQ°.K(C)`. -/
theorem lem_idrig_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (u : Name) (s t : Term Var Con) (d : Derivable C mode h G) :
    Derivable C mode h (G.addForm u (.neq (.free s) (.free t))) :=
  lem_wk_admiss u (.neq (.free s) (.free t)) d

/-- **Lemma (`lem:hp-inver`, `dp`)**: height-preserving invertibility of domain propagation `dp` in
`NQ°.K(C)`. -/
theorem lem_dp_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (u : Name) (t : Term Var Con) (d : Derivable C mode h G) :
    Derivable C mode h (G.addTerm u t) :=
  lem_tw_admiss u t d

/-- **Lemma (`lem:hp-inver`, `d`)**: height-preserving invertibility of seriality `d` in
`NQ°.K(C)`. -/
theorem lem_d_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    {w u : Name} (d : Derivable C mode h G) (hw : w ∈ G.names) (hu : u ∉ G.names) :
    Derivable C mode h (G.addChild w (.node u [] [] [])) :=
  lem_ew_admiss w (.node u [] [] []) (wellNamed_singleton u []) (fun z hz ↦ by
    simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
    exact hz ▸ hu) hw d

/-- **Lemma (`lem:hp-inver`, `ne`)**: height-preserving invertibility of non-empty domains `ne` in
`NQ°.K(C)`. -/
theorem lem_ne_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (y : Var) (d : Derivable C mode h G) :
    Derivable C mode h (G.addTerm w (.fvar y)) :=
  lem_tw_admiss w (.fvar y) d

/-- **Lemma (`lem:hp-inver`, `cd`)**: height-preserving invertibility of classical domains `cd` in
`NQ°.K(C)`. -/
theorem lem_cd_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (t : Term Var Con) (d : Derivable C mode h G) :
    Derivable C mode h (G.addTerm w t) :=
  lem_tw_admiss w t d

/-- **Lemma (`lem:hp-inver`)**: bundled height-preserving invertibility for all 14 non-initial
rules of `NQ°.K(C)`. -/
theorem lem_hp_inver [DecidableEq Name] [Infinite Name] [Infinite Var]
    (C : Set FrameCond) (mode : DpMode) :
    (∀ {h : ℕ} {base G : NestedSequent Name Var Con Rel} {w : Name} {φ ψ : Formula Var Con Rel 0},
      w ∈ base.names → NodeEqv G (base.addForm w (φ.or ψ)) → Derivable C mode h G →
      Derivable C mode h ((base.addForm w φ).addForm w ψ)) ∧
    (∀ {h : ℕ} {base G : NestedSequent Name Var Con Rel} {w : Name} {φ ψ : Formula Var Con Rel 0},
      w ∈ base.names → NodeEqv G (base.addForm w (φ.and ψ)) → Derivable C mode h G →
      Derivable C mode h (base.addForm w φ) ∧ Derivable C mode h (base.addForm w ψ)) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (t : Term Var Con)
      (ψ : Formula Var Con Rel 1),
      Derivable C mode h G → Derivable C mode h (G.addForm w (ψ.open0 t))) ∧
    (∀ {h : ℕ} {base G : NestedSequent Name Var Con Rel} {w : Name} {ψ : Formula Var Con Rel 1}
      {y : Var}, w ∈ base.names → NodeEqv G (base.addForm w ψ.all) → y ∉ G.freeVars →
      Derivable C mode h G →
      Derivable C mode h ((base.addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y)))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (u : Name) (φ : Formula Var Con Rel 0),
      Derivable C mode h G → Derivable C mode h (G.addForm u φ)) ∧
    (∀ {h : ℕ} {base G : NestedSequent Name Var Con Rel} {w u : Name} {φ : Formula Var Con Rel 0},
      w ∈ base.names → NodeEqv G (base.addForm w φ.box) → u ∉ base.names →
      Derivable C mode h G → Derivable C mode h (base.addChild w (.node u [] [φ] []))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (t : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.addForm w (.neq (.free t) (.free t)))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (s : Term Var Con)
      (N : Formula Var Con Rel 1),
      Derivable C mode h G → Derivable C mode h (G.addForm w (N.open0 s))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (s : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.addTerm w s)) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (u : Name) (s t : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.addForm u (.neq (.free s) (.free t)))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (u : Name) (t : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.addTerm u t)) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} {w u : Name},
      Derivable C mode h G → w ∈ G.names → u ∉ G.names →
      Derivable C mode h (G.addChild w (.node u [] [] []))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (y : Var),
      Derivable C mode h G → Derivable C mode h (G.addTerm w (.fvar y))) ∧
    (∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (t : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.addTerm w t)) :=
  ⟨fun hw heqv d ↦ lem_or_inver hw heqv d,
   fun hw heqv d ↦ ⟨lem_and_inver_left hw heqv d, lem_and_inver_right hw heqv d⟩,
   fun w t ψ d ↦ lem_ex_inver w t ψ d,
   fun hw heqv hy d ↦ lem_all_inver hw heqv hy d,
   fun u φ d ↦ lem_dia_inver u φ d,
   fun hw heqv hu d ↦ lem_box_inver hw heqv hu d,
   fun w t d ↦ lem_nidref_inver w t d,
   fun w s N d ↦ lem_idrep_inver w s N d,
   fun w s d ↦ lem_drep_inver w s d,
   fun u s t d ↦ lem_idrig_inver u s t d,
   fun u t d ↦ lem_dp_inver u t d,
   fun d hw hu ↦ lem_d_inver d hw hu,
   fun w y d ↦ lem_ne_inver w y d,
   fun w t d ↦ lem_cd_inver w t d⟩

end

end RemovingAndCumulativeInvertibility

end Papers.arxiv_2604_18403
