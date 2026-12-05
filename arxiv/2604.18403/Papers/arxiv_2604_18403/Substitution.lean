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

public import Papers.arxiv_2604_18403.ShiftPaths

/-!
# Generalized Axioms and Substitution Admissibility

Height-preserving admissibility of generalized identity axioms (`lem:generalized-id`) and
substitution (`lem:ps-admiss`), together with fresh-child renaming helpers in `NQ°.K(C)`
(`arXiv:2604.18403v1`, Section 4.1).

## Main declarations

- `Papers.arxiv_2604_18403.Derivable.rename_fresh_child`: height-preserving renaming of a fresh
  leaf child component.
- `Papers.arxiv_2604_18403.lem_generalized_id`: generalized axioms `⊢ G ⊕_w φ, ¬̇φ`.
- `Papers.arxiv_2604_18403.lem_ps_admiss`: height-preserving admissibility of substitution `ps`.

## Source correspondence

- `body-proof-prop2.tex:147-212` (`lem:generalized-id`, `lem:ps-admiss`).

## Formalization Notes

None in `lem:generalized-id` or `lem:ps-admiss`.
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

private theorem renameName_eq_self_of_eqOn {g : Name → Name} :
    ∀ {G : NestedSequent Name Var Con Rel}, (∀ z ∈ G.names, g z = z) → G.renameName g = G
  | .node w sg fs cs, h => by
    have ih : ∀ H ∈ cs, (∀ z ∈ H.names, g z = z) → H.renameName g = H :=
      fun H _ ↦ renameName_eq_self_of_eqOn
    rw [NestedSequent.renameName_node, h w (by simp)]
    congr 1
    refine (List.map_congr_left fun H hH ↦ ih H hH fun z hz ↦ h z ?_).trans (List.map_id' cs)
    rw [NestedSequent.names_node]
    exact List.mem_cons_of_mem w (List.mem_flatMap.mpr ⟨H, hH, hz⟩)

private theorem findNode?_addForm_self [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel} {sg fs cs}
    (hfind : G.findNode? w = some (sg, fs, cs)) :
    (G.addForm w φ).findNode? w = some (sg, φ :: fs, cs) := by
  have h := G.findNode?_mapLocal_self w (fun sg fs ↦ (sg, φ :: fs))
  rw [← NestedSequent.addForm_def, hfind, Option.map_some] at h
  exact h

private theorem findNode?_addTerm_self [DecidableEq Name] (w : Name)
    (t : Term Var Con) {G : NestedSequent Name Var Con Rel} {sg fs cs}
    (hfind : G.findNode? w = some (sg, fs, cs)) :
    (G.addTerm w t).findNode? w = some (t :: sg, fs, cs) := by
  have h := G.findNode?_mapLocal_self w (fun sg fs ↦ (t :: sg, fs))
  rw [← NestedSequent.addTerm_def, hfind, Option.map_some] at h
  exact h

private theorem addChild_addForm_singleton [DecidableEq Name] {w u : Name}
    (φ : Formula Var Con Rel 0) :
    ∀ {G : NestedSequent Name Var Con Rel}, w ∈ G.names → u ∉ G.names →
      G.addChild w (.node u [] [φ] []) = (G.addChild w (.node u [] [] [])).addForm u φ
  | .node a sg fs cs, hw, hu => by
    have ih : ∀ K ∈ cs, w ∈ K.names → u ∉ K.names →
        K.addChild w (.node u [] [φ] []) = (K.addChild w (.node u [] [] [])).addForm u φ :=
      fun K _ ↦ addChild_addForm_singleton φ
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
      refine ((List.map_congr_left fun K hK ↦
        NestedSequent.mapLocal_eq_self_of_notMem _ (hucs K hK)).trans (List.map_id' cs)).symm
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

private theorem finite_freeVars_addForm [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) (G : NestedSequent Name Var Con Rel) :
    (G.addForm w φ).freeVars.Finite :=
  (G.finite_freeVars.union φ.finite_freeVars).subset (G.freeVars_addForm_subset w φ)

private theorem wellNamed_singleton (u : Name) (fs : List (Formula Var Con Rel 0)) :
    (NestedSequent.node u [] fs [] : NestedSequent Name Var Con Rel).WellNamed := by
  rw [NestedSequent.wellNamed_iff, NestedSequent.names_node]; simp

private theorem subst_neq_free (x : Var) (t r s : Term Var Con) :
    (Formula.neq (Rel := Rel) (ScopedTerm.free (n := 0) r)
      (ScopedTerm.free (n := 0) s)).subst x t =
      .neq (.free (r.subst x t)) (.free (s.subst x t)) := by
  simp

public section

/-- Membership of vertices commutes with variable substitution `G.subst x t`. -/
theorem NestedSequent.mem_vertices_subst (x : Var) (t : Term Var Con) :
    ∀ {G : NestedSequent Name Var Con Rel} {w sg fs},
      (w, sg, fs) ∈ G.vertices →
      (w, sg.map (fun r ↦ r.subst x t), fs.map (Formula.subst x t)) ∈ (G.subst x t).vertices
  | .node u sg₀ fs₀ cs, w, sg, fs, hv => by
    have ih : ∀ H ∈ cs, ∀ {w sg fs}, (w, sg, fs) ∈ H.vertices →
        (w, sg.map (fun r ↦ r.subst x t), fs.map (Formula.subst x t)) ∈ (H.subst x t).vertices :=
      fun H _ ↦ mem_vertices_subst x t
    rw [subst_node, mem_vertices_node]
    rw [mem_vertices_node, Prod.mk.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨H, hH, hvH⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨H.subst x t, List.mem_map_of_mem hH, ih H hH hvH⟩

/-- Under `addForm w φ`, every existing vertex `(w', sg', fs')` survives with a superset of
formulas. -/
theorem NestedSequent.mem_vertices_addForm_subset [DecidableEq Name] (w : Name)
    (φ : Formula Var Con Rel 0) {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) :
    ∀ {w' sg' fs'}, (w', sg', fs') ∈ G.vertices →
      ∃ fs'', (w', sg', fs'') ∈ (G.addForm w φ).vertices ∧ ∀ ψ ∈ fs', ψ ∈ fs'' := by
  intro w' sg' fs' hv
  by_cases hww : w' = w
  · subst hww
    obtain ⟨cs, hfind⟩ := hwn.findNode?_of_mem_vertices hv
    exact ⟨φ :: fs', (G.addForm w' φ).findNode?_mem_vertices (findNode?_addForm_self w' φ hfind),
      fun ψ hψ ↦ List.mem_cons_of_mem φ hψ⟩
  · refine ⟨fs', ?_, fun _ h ↦ h⟩
    rw [addForm_def]
    exact (G.mem_vertices_mapLocal_ne hww _).mpr hv

/-- Under `addTerm w t`, every existing vertex `(w', sg', fs')` survives with a superset of
terms. -/
theorem NestedSequent.mem_vertices_addTerm_subset [DecidableEq Name] (w : Name) (t : Term Var Con)
    {G : NestedSequent Name Var Con Rel} (hwn : G.WellNamed) :
    ∀ {w' sg' fs'}, (w', sg', fs') ∈ G.vertices →
      ∃ sg'', (w', sg'', fs') ∈ (G.addTerm w t).vertices ∧ ∀ r ∈ sg', r ∈ sg'' := by
  intro w' sg' fs' hv
  by_cases hww : w' = w
  · subst hww
    obtain ⟨cs, hfind⟩ := hwn.findNode?_of_mem_vertices hv
    exact ⟨t :: sg', (G.addTerm w' t).findNode?_mem_vertices (findNode?_addTerm_self w' t hfind),
      fun r hr ↦ List.mem_cons_of_mem t hr⟩
  · refine ⟨sg', ?_, fun _ h ↦ h⟩
    rw [addTerm_def]
    exact (G.mem_vertices_mapLocal_ne hww _).mpr hv

/-- Rename a fresh singleton leaf child `u ∉ G.names` at `w ∈ G.names` to another fresh name
`u' ∉ G.names`, preserving derivation height. -/
theorem Derivable.rename_fresh_child [DecidableEq Name] [Infinite Name]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    {w u u' : Name} (fs : List (Formula Var Con Rel 0))
    (hw : w ∈ G.names) (hu : u ∉ G.names) (hu' : u' ∉ G.names)
    (d : Derivable C mode h (G.addChild w (.node u [] fs []))) :
    Derivable C mode h (G.addChild w (.node u' [] fs [])) := by
  let g : Name → Name := fun z ↦ if z = u then u' else z
  have hinj_G : Set.InjOn g {z | z ∈ G.names} := by
    intro a ha b hb hab
    have hau : a ≠ u := fun h' ↦ hu (h' ▸ ha)
    have hbu : b ≠ u := fun h' ↦ hu (h' ▸ hb)
    simpa [g, hau, hbu] using hab
  have hinj_add : Set.InjOn g {z | z ∈ (G.addChild w (.node u [] fs [])).names} := by
    intro a ha b hb hab
    rw [Set.mem_ofPred_eq, NestedSequent.mem_names_addChild] at ha hb
    rcases ha with haG | ⟨_, haU⟩ <;> rcases hb with hbG | ⟨_, hbU⟩
    · exact hinj_G haG hbG hab
    · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hbU
      subst b
      have hau : a ≠ u := fun h' ↦ hu (h' ▸ haG)
      simp only [g, hau, ↓reduceIte] at hab
      exact absurd (hab ▸ haG) hu'
    · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at haU
      subst a
      have hbu : b ≠ u := fun h' ↦ hu (h' ▸ hbG)
      simp only [g, hbu, ↓reduceIte] at hab
      exact absurd (hab.symm ▸ hbG) hu'
    · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at haU hbU
      exact haU.trans hbU.symm
  have d' := Derivable.renameName h g hinj_add d
  have hG_eq : G.renameName g = G := renameName_eq_self_of_eqOn fun z hz ↦ by
    have hzu : z ≠ u := fun h' ↦ hu (h' ▸ hz)
    simp [g, hzu]
  have hgw : g w = w := by
    have hwu : w ≠ u := fun h' ↦ hu (h' ▸ hw)
    simp [g, hwu]
  rw [NestedSequent.renameName_addChild g w (.node u [] fs []) hinj_G hw, hG_eq, hgw] at d'
  simpa [g] using d'

end

end Helpers

section GeneralizedId

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem lem_generalized_id_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ n : ℕ, ∀ (φ : Formula Var Con Rel 0), φ.length ≤ n →
      ∀ (G : NestedSequent Name Var Con Rel) (w : Name),
        G.WellNamed → w ∈ G.names → Provable C mode ((G.addForm w φ.neg).addForm w φ)
  | _, .pred P ts, _, G, w, hwn, hw => by
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hwn' : ((G.addForm w (.npred P ts)).addForm w (.pred P ts)).WellNamed := by
      simp only [NestedSequent.wellNamed_addForm_iff]; exact hwn
    have hv : (w, sg, .pred P ts :: .npred P ts :: fs) ∈
        ((G.addForm w (.npred P ts)).addForm w (.pred P ts)).vertices :=
      NestedSequent.findNode?_mem_vertices
        (findNode?_addForm_self w (.pred P ts) (findNode?_addForm_self w (.npred P ts) hfind))
    rw [Formula.neg_pred]
    exact ⟨0, Derivable.ax w sg (.pred P ts :: .npred P ts :: fs) (.pred P ts) hwn' hv
      List.mem_cons_self (by simp) (by simp)⟩
  | _, .npred P ts, _, G, w, hwn, hw => by
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hwn' : ((G.addForm w (.pred P ts)).addForm w (.npred P ts)).WellNamed := by
      simp only [NestedSequent.wellNamed_addForm_iff]; exact hwn
    have hv : (w, sg, .npred P ts :: .pred P ts :: fs) ∈
        ((G.addForm w (.pred P ts)).addForm w (.npred P ts)).vertices :=
      NestedSequent.findNode?_mem_vertices
        (findNode?_addForm_self w (.npred P ts) (findNode?_addForm_self w (.pred P ts) hfind))
    rw [Formula.neg_npred]
    exact ⟨0, Derivable.ax w sg (.npred P ts :: .pred P ts :: fs) (.pred P ts) hwn' hv
      (List.mem_cons_of_mem _ List.mem_cons_self) (by simp) (by simp)⟩
  | _, .eq t s, _, G, w, hwn, hw => by
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hwn' : ((G.addForm w (.neq t s)).addForm w (.eq t s)).WellNamed := by
      simp only [NestedSequent.wellNamed_addForm_iff]; exact hwn
    have hv : (w, sg, .eq t s :: .neq t s :: fs) ∈
        ((G.addForm w (.neq t s)).addForm w (.eq t s)).vertices :=
      NestedSequent.findNode?_mem_vertices
        (findNode?_addForm_self w (.eq t s) (findNode?_addForm_self w (.neq t s) hfind))
    rw [Formula.neg_eq]
    exact ⟨0, Derivable.ax w sg (.eq t s :: .neq t s :: fs) (.eq t s) hwn' hv
      List.mem_cons_self (by simp) (by simp)⟩
  | _, .neq t s, _, G, w, hwn, hw => by
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hwn' : ((G.addForm w (.eq t s)).addForm w (.neq t s)).WellNamed := by
      simp only [NestedSequent.wellNamed_addForm_iff]; exact hwn
    have hv : (w, sg, .neq t s :: .eq t s :: fs) ∈
        ((G.addForm w (.eq t s)).addForm w (.neq t s)).vertices :=
      NestedSequent.findNode?_mem_vertices
        (findNode?_addForm_self w (.neq t s) (findNode?_addForm_self w (.eq t s) hfind))
    rw [Formula.neg_neq]
    exact ⟨0, Derivable.ax w sg (.neq t s :: .eq t s :: fs) (.eq t s) hwn' hv
      (List.mem_cons_of_mem _ List.mem_cons_self) (by simp) (by simp)⟩
  | 0, .or _ _, hlen, _, _, _, _ | 0, .and _ _, hlen, _, _, _, _ |
    0, .ex _, hlen, _, _, _, _ | 0, .all _, hlen, _, _, _, _ |
    0, .dia _, hlen, _, _, _, _ | 0, .box _, hlen, _, _, _, _ => by
    simp at hlen
  | n + 1, .or φ ψ, hlen, G, w, hwn, hw => by
    simp only [Formula.length_or] at hlen
    obtain ⟨h₁, d₁⟩ := lem_generalized_id_aux n φ (by omega) (G.addForm w ψ) w
      (by simp [hwn]) (by simp [hw])
    obtain ⟨h₂, d₂⟩ := lem_generalized_id_aux n ψ (by omega) (G.addForm w φ) w
      (by simp [hwn]) (by simp [hw])
    let h := max h₁ h₂
    have d₁' : Derivable C mode h (((G.addForm w φ).addForm w ψ).addForm w φ.neg) :=
      Derivable.nodeEqv ((NodeEqv.addForm w φ.neg (NestedSequent.addForm_comm w w φ ψ G)).trans
        (NestedSequent.addForm_comm w w φ φ.neg (G.addForm w ψ))).symm
        (d₁.weaken_height (le_max_left h₁ h₂))
    have d₂' : Derivable C mode h (((G.addForm w φ).addForm w ψ).addForm w ψ.neg) :=
      Derivable.nodeEqv (NestedSequent.addForm_comm w w ψ.neg ψ (G.addForm w φ))
        (d₂.weaken_height (le_max_right h₁ h₂))
    have h_and : Derivable C mode (h + 1) (((G.addForm w φ).addForm w ψ).addForm w
        (φ.neg.and ψ.neg)) :=
      Derivable.and w φ.neg ψ.neg ((G.addForm w φ).addForm w ψ) _ (by simp [hw])
        (NodeEqv.refl _) d₁' d₂'
    rw [Formula.neg_or]
    exact ⟨h + 2, Derivable.or w φ ψ (G.addForm w (φ.neg.and ψ.neg)) _ (by simp [hw])
      (NodeEqv.refl _) (Derivable.nodeEqv
        (((NestedSequent.addForm_comm w w (φ.neg.and ψ.neg) φ G).addForm w ψ).trans
          (NestedSequent.addForm_comm w w (φ.neg.and ψ.neg) ψ (G.addForm w φ))).symm h_and)⟩
  | n + 1, .and φ ψ, hlen, G, w, hwn, hw => by
    simp only [Formula.length_and] at hlen
    obtain ⟨h₁, d₁⟩ := lem_generalized_id_aux n φ (by omega) (G.addForm w ψ.neg) w
      (by simp [hwn]) (by simp [hw])
    obtain ⟨h₂, d₂⟩ := lem_generalized_id_aux n ψ (by omega) (G.addForm w φ.neg) w
      (by simp [hwn]) (by simp [hw])
    let h := max h₁ h₂
    have d₁' : Derivable C mode h (((G.addForm w φ.neg).addForm w ψ.neg).addForm w φ) :=
      Derivable.nodeEqv ((NestedSequent.addForm_comm w w ψ.neg φ.neg G).addForm w φ)
        (d₁.weaken_height (le_max_left h₁ h₂))
    have d₂' : Derivable C mode h (((G.addForm w φ.neg).addForm w ψ.neg).addForm w ψ) :=
      d₂.weaken_height (le_max_right h₁ h₂)
    have h_and : Derivable C mode (h + 1) (((G.addForm w φ.neg).addForm w ψ.neg).addForm w
        (φ.and ψ)) :=
      Derivable.and w φ ψ ((G.addForm w φ.neg).addForm w ψ.neg) _ (by simp [hw])
        (NodeEqv.refl _) d₁' d₂'
    rw [Formula.neg_and]
    exact ⟨h + 2, Derivable.or w φ.neg ψ.neg (G.addForm w (φ.and ψ)) _ (by simp [hw])
      (NestedSequent.addForm_comm w w (φ.neg.or ψ.neg) (φ.and ψ) G)
      (Derivable.nodeEqv
        (((NodeEqv.addForm w ψ.neg (NestedSequent.addForm_comm w w (φ.and ψ) φ.neg G)).trans
          (NestedSequent.addForm_comm w w (φ.and ψ) ψ.neg (G.addForm w φ.neg))).symm) h_and)⟩
  | n + 1, .ex ψ, hlen, G, w, hwn, hw => by
    simp only [Formula.length_ex] at hlen
    obtain ⟨y, hy⟩ := exists_fresh_var
      (finite_freeVars_addForm w ψ.neg.all (G.addForm w ψ.ex))
    rw [← (NestedSequent.addForm_comm w w ψ.neg.all ψ.ex G).freeVars_eq] at hy
    have hlen' : (ψ.open0 (.fvar y)).length ≤ n := by rw [Formula.length_openAt]; omega
    obtain ⟨h, d⟩ := lem_generalized_id_aux n (ψ.open0 (.fvar y)) hlen'
      ((G.addForm w ψ.ex).addTerm w (.fvar y)) w (by simp [hwn]) (by simp [hw])
    rw [Formula.neg_openAt] at d
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hv := NestedSequent.findNode?_mem_vertices
      (findNode?_addForm_self w (ψ.neg.open0 (.fvar y))
        (findNode?_addTerm_self w (.fvar y) (findNode?_addForm_self w ψ.ex hfind)))
    have d_ex : Derivable C mode (h + 1)
        (((G.addForm w ψ.ex).addTerm w (.fvar y)).addForm w (ψ.neg.open0 (.fvar y))) :=
      Derivable.ex w (.fvar y :: sg) (ψ.neg.open0 (.fvar y) :: ψ.ex :: fs) (.fvar y) ψ _ hv
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) d
    rw [Formula.neg_ex]
    exact ⟨h + 2, Derivable.all w y ψ.neg (G.addForm w ψ.ex) _ (by simp [hw])
      (NestedSequent.addForm_comm w w ψ.neg.all ψ.ex G) hy d_ex⟩
  | n + 1, .all ψ, hlen, G, w, hwn, hw => by
    simp only [Formula.length_all] at hlen
    obtain ⟨y, hy⟩ := exists_fresh_var
      (finite_freeVars_addForm w ψ.all (G.addForm w ψ.neg.ex))
    have hlen' : (ψ.open0 (.fvar y)).length ≤ n := by rw [Formula.length_openAt]; omega
    obtain ⟨h, d⟩ := lem_generalized_id_aux n (ψ.open0 (.fvar y)) hlen'
      ((G.addForm w ψ.neg.ex).addTerm w (.fvar y)) w (by simp [hwn]) (by simp [hw])
    rw [Formula.neg_openAt] at d
    have d' := Derivable.nodeEqv (NestedSequent.addForm_comm w w (ψ.open0 (.fvar y))
      (ψ.neg.open0 (.fvar y)) ((G.addForm w ψ.neg.ex).addTerm w (.fvar y))).symm d
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hv := NestedSequent.findNode?_mem_vertices (findNode?_addForm_self w (ψ.open0 (.fvar y))
      (findNode?_addTerm_self w (.fvar y) (findNode?_addForm_self w ψ.neg.ex hfind)))
    have d_ex : Derivable C mode (h + 1)
        (((G.addForm w ψ.neg.ex).addTerm w (.fvar y)).addForm w (ψ.open0 (.fvar y))) :=
      Derivable.ex w (.fvar y :: sg) (ψ.open0 (.fvar y) :: ψ.neg.ex :: fs) (.fvar y) ψ.neg _ hv
        List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) d'
    rw [Formula.neg_all]
    exact ⟨h + 2, Derivable.all w y ψ (G.addForm w ψ.neg.ex) _ (by simp [hw])
      (NodeEqv.refl _) hy d_ex⟩
  | n + 1, .dia ψ, hlen, G, w, hwn, hw => by
    simp only [Formula.length_dia] at hlen
    obtain ⟨u, hu⟩ := exists_fresh_name (G.addForm w ψ.dia).names
    let base' := (G.addForm w ψ.dia).addChild w (.node u [] [] [])
    have hwn' : base'.WellNamed := by
      refine NestedSequent.WellNamed.addChild ((G.wellNamed_addForm_iff w ψ.dia).mpr hwn)
        (wellNamed_singleton u []) (fun z hz ↦ by
          simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
          exact hz ▸ hu)
    have hu_in : u ∈ base'.names := (NestedSequent.mem_names_addChild w _ _).mpr
      (Or.inr ⟨by simp [hw], by simp⟩)
    obtain ⟨h, d⟩ := lem_generalized_id_aux n ψ (by omega) base' u hwn' hu_in
    have d' : Derivable C mode h
        (((G.addForm w ψ.dia).addChild w (.node u [] [ψ.neg] [])).addForm u ψ) := by
      rwa [addChild_addForm_singleton ψ.neg (by simp [hw]) hu]
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hv0 : (w, sg, ψ.dia :: fs) ∈ (G.addForm w ψ.dia).vertices :=
      NestedSequent.findNode?_mem_vertices (findNode?_addForm_self w ψ.dia hfind)
    have hv := (NestedSequent.mem_vertices_addChild w (.node u [] [ψ.neg] [])
      (G.addForm w ψ.dia)).mpr (Or.inl hv0)
    have hed : (w, u) ∈ ((G.addForm w ψ.dia).addChild w (.node u [] [ψ.neg] [])).edges := by
      rw [NestedSequent.edges_addChild (by simp [hw]), NestedSequent.name_node]
      exact Set.mem_insert _ _
    have hpath : ((G.addForm w ψ.dia).addChild w (.node u [] [ψ.neg] [])).PropPathLang w
        ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
      rw [NestedSequent.propPathLang_def]
      refine ⟨[.fwd], fwd_mem_ofGpcSet_lang C, ?_⟩
      rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_fwd]
      exact hed
    have hu_in2 : u ∈ ((G.addForm w ψ.dia).addChild w (.node u [] [ψ.neg] [])).names :=
      (NestedSequent.mem_names_addChild w _ _).mpr (Or.inr ⟨by simp [hw], by simp⟩)
    have d_dia := Derivable.dia w u sg (ψ.dia :: fs) ψ _ hv List.mem_cons_self hu_in2 hpath d'
    rw [Formula.neg_dia]
    exact ⟨h + 2, Derivable.box w u ψ.neg (G.addForm w ψ.dia) _ (by simp [hw])
      (NestedSequent.addForm_comm w w ψ.neg.box ψ.dia G) hu d_dia⟩
  | n + 1, .box ψ, hlen, G, w, hwn, hw => by
    simp only [Formula.length_box] at hlen
    obtain ⟨u, hu⟩ := exists_fresh_name (G.addForm w ψ.neg.dia).names
    let base' := (G.addForm w ψ.neg.dia).addChild w (.node u [] [] [])
    have hwn' : base'.WellNamed := by
      refine NestedSequent.WellNamed.addChild ((G.wellNamed_addForm_iff w ψ.neg.dia).mpr hwn)
        (wellNamed_singleton u []) (fun z hz ↦ by
          simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hz
          exact hz ▸ hu)
    have hu_in : u ∈ base'.names := (NestedSequent.mem_names_addChild w _ _).mpr
      (Or.inr ⟨by simp [hw], by simp⟩)
    obtain ⟨h, d⟩ := lem_generalized_id_aux n ψ (by omega) base' u hwn' hu_in
    have d' := Derivable.nodeEqv
      (NestedSequent.addForm_comm u u ψ ψ.neg base').symm d
    have d'' : Derivable C mode h
        (((G.addForm w ψ.neg.dia).addChild w (.node u [] [ψ] [])).addForm u ψ.neg) := by
      rwa [addChild_addForm_singleton ψ (by simp [hw]) hu]
    obtain ⟨⟨sg, fs, cs⟩, hfind⟩ :=
      Option.isSome_iff_exists.mp ((G.findNode?_isSome_iff_mem_names w).mpr hw)
    have hv0 : (w, sg, ψ.neg.dia :: fs) ∈ (G.addForm w ψ.neg.dia).vertices :=
      NestedSequent.findNode?_mem_vertices (findNode?_addForm_self w ψ.neg.dia hfind)
    have hv := (NestedSequent.mem_vertices_addChild w (.node u [] [ψ] [])
      (G.addForm w ψ.neg.dia)).mpr (Or.inl hv0)
    have hed : (w, u) ∈ ((G.addForm w ψ.neg.dia).addChild w (.node u [] [ψ] [])).edges := by
      rw [NestedSequent.edges_addChild (by simp [hw]), NestedSequent.name_node]
      exact Set.mem_insert _ _
    have hpath : ((G.addForm w ψ.neg.dia).addChild w (.node u [] [ψ] [])).PropPathLang w
        ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
      rw [NestedSequent.propPathLang_def]
      refine ⟨[.fwd], fwd_mem_ofGpcSet_lang C, ?_⟩
      rw [NestedSequent.propPath_singleton_iff, SetRel.letterRel_fwd]
      exact hed
    have hu_in2 : u ∈ ((G.addForm w ψ.neg.dia).addChild w (.node u [] [ψ] [])).names :=
      (NestedSequent.mem_names_addChild w _ _).mpr (Or.inr ⟨by simp [hw], by simp⟩)
    have d_dia := Derivable.dia w u sg (ψ.neg.dia :: fs) ψ.neg _ hv List.mem_cons_self hu_in2
      hpath d''
    rw [Formula.neg_box]
    exact ⟨h + 2, Derivable.box w u ψ (G.addForm w ψ.neg.dia) _ (by simp [hw])
      (NodeEqv.refl _) hu d_dia⟩

public section

/-- **Lemma (`lem:generalized-id`)**: for any formula `φ`, `(G.addForm w φ.neg).addForm w φ` is
provable in `NQ°.K(C)` whenever `G` is well-named and `w ∈ G.names`. -/
theorem lem_generalized_id [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {G : NestedSequent Name Var Con Rel} {w : Name}
    (hwn : G.WellNamed) (hw : w ∈ G.names) (φ : Formula Var Con Rel 0) :
    Provable C mode ((G.addForm w φ.neg).addForm w φ) :=
  lem_generalized_id_aux φ.length φ (le_refl _) G w hwn hw

end

end GeneralizedId

section SubstitutionAdmissibility

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem ps_ax_case [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (φ : Formula Var Con Rel 0)
    (hwn : G.WellNamed) (hv : (w, sg, fs) ∈ G.vertices) (hφ : φ ∈ fs)
    (hlit : φ.IsLiteral) (hneg : φ.neg ∈ fs) (x : Var) (t : Term Var Con) :
    Derivable C mode h (G.subst x t) :=
  Derivable.ax w (sg.map (fun r ↦ r.subst x t)) (fs.map (Formula.subst x t)) (φ.subst x t)
    (hwn.subst x t) (NestedSequent.mem_vertices_subst x t hv) (List.mem_map_of_mem hφ)
    (hlit.subst x t) (Formula.neg_subst x t φ ▸ List.mem_map_of_mem hneg)

public section

/-- **Lemma (`lem:ps-admiss`)**: height-preserving admissibility of substitution `ps` in
`NQ°.K(C)`. -/
theorem lem_ps_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (x : Var) (t : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.subst x t)
  | 0, G, x, t, d => by
    cases d with
    | ax w sg fs φ hwn hv hφ hlit hneg => exact ps_ax_case w sg fs φ hwn hv hφ hlit hneg x t
  | h + 1, G, x, t, d => by
    cases d with
    | ax w sg fs φ hwn hv hφ hlit hneg => exact ps_ax_case w sg fs φ hwn hv hφ hlit hneg x t
    | or w φ ψ base _ hw heqv dprem =>
      have heqv' := NodeEqv.subst x t heqv
      rw [NestedSequent.subst_addForm, Formula.subst_or] at heqv'
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addForm, NestedSequent.subst_addForm] at ih
      exact Derivable.or w (φ.subst x t) (ψ.subst x t) (base.subst x t) (G.subst x t)
        (by simpa using hw) heqv' ih
    | and w φ ψ base _ hw heqv d₁ d₂ =>
      have heqv' := NodeEqv.subst x t heqv
      rw [NestedSequent.subst_addForm, Formula.subst_and] at heqv'
      have ih₁ := lem_ps_admiss x t d₁
      have ih₂ := lem_ps_admiss x t d₂
      rw [NestedSequent.subst_addForm] at ih₁ ih₂
      exact Derivable.and w (φ.subst x t) (ψ.subst x t) (base.subst x t) (G.subst x t)
        (by simpa using hw) heqv' ih₁ ih₂
    | ex w sg fs r ψ _ hv hr hex dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addForm, Formula.subst_openAt] at ih
      exact Derivable.ex w (sg.map (fun s ↦ s.subst x t)) (fs.map (Formula.subst x t))
        (r.subst x t) (ψ.subst x t) (G.subst x t) (NestedSequent.mem_vertices_subst x t hv)
        (List.mem_map_of_mem hr) (Formula.subst_ex x t ψ ▸ List.mem_map_of_mem hex) ih
    | all w y ψ base _ hw heqv hy dprem =>
      obtain ⟨z', hz'⟩ := exists_fresh_var
        ((G.finite_freeVars.union t.finite_freeVars).union (Set.finite_singleton x))
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz'
      have heq_fv : G.freeVars = base.freeVars ∪ ψ.all.freeVars := by
        rw [heqv.freeVars_eq, NestedSequent.freeVars_addForm_eq ψ.all hw]
      have hy_base : y ∉ base.freeVars := fun hm ↦ hy (heq_fv ▸ Or.inl hm)
      have hy_psi : y ∉ ψ.freeVars := fun hm ↦ hy (heq_fv ▸ Or.inr (by simpa using hm))
      have d_ren := lem_ps_admiss y (.fvar z') dprem
      rw [NestedSequent.subst_addForm, NestedSequent.subst_addTerm,
        base.subst_eq_self_of_notMem (.fvar z') hy_base, Term.subst_fvar_self,
        Formula.subst_openAt, Formula.subst_eq_self_of_notMem (.fvar z') ψ hy_psi,
        Term.subst_fvar_self] at d_ren
      have ih := lem_ps_admiss x t d_ren
      rw [NestedSequent.subst_addForm, NestedSequent.subst_addTerm,
        Formula.subst_openAt, Term.subst_fvar_of_ne hz'.2] at ih
      have hz'_sub : z' ∉ (G.subst x t).freeVars := fun hm ↦ by
        rcases (G.freeVars_subst_subset x t hm) with ⟨hG, _⟩ | ht
        · exact hz'.1.1 hG
        · exact hz'.1.2 ht
      have heqv' := NodeEqv.subst x t heqv
      rw [NestedSequent.subst_addForm, Formula.subst_all] at heqv'
      exact Derivable.all w z' (ψ.subst x t) (base.subst x t) (G.subst x t)
        (by simpa using hw) heqv' hz'_sub ih
    | dia w u sg fs φ _ hv hdia hu hpath dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addForm] at ih
      exact Derivable.dia w u (sg.map (fun s ↦ s.subst x t)) (fs.map (Formula.subst x t))
        (φ.subst x t) (G.subst x t) (NestedSequent.mem_vertices_subst x t hv)
        (Formula.subst_dia x t φ ▸ List.mem_map_of_mem hdia) (by simpa using hu)
        ((G.propPathLang_subst x t w u _).mpr hpath) ih
    | box w u φ base _ hw heqv hu dprem =>
      have heqv' := NodeEqv.subst x t heqv
      rw [NestedSequent.subst_addForm, Formula.subst_box] at heqv'
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addChild, NestedSequent.subst_node] at ih
      simpa using Derivable.box w u (φ.subst x t) (base.subst x t) (G.subst x t)
        (by simpa using hw) heqv' (by simpa using hu) ih
    | nidref w r _ hw dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addForm, Formula.subst_neq, ScopedTerm.subst_inr] at ih
      exact Derivable.nidref w (r.subst x t) (G.subst x t) (by simpa using hw) ih
    | idrep w sg fs r s N _ hv hneq hneg hN dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addForm, Formula.subst_openAt] at ih
      have hneq' : Formula.neq (.free (r.subst x t)) (.free (s.subst x t)) ∈
          fs.map (Formula.subst x t) :=
        subst_neq_free x t r s ▸ List.mem_map_of_mem hneq
      have hN' : (N.subst x t).openAt 0 (r.subst x t) ∈ fs.map (Formula.subst x t) :=
        Formula.subst_openAt 0 x r t N ▸ List.mem_map_of_mem hN
      exact Derivable.idrep w (sg.map (fun u ↦ u.subst x t)) (fs.map (Formula.subst x t))
        (r.subst x t) (s.subst x t) (N.subst x t) (G.subst x t)
        (NestedSequent.mem_vertices_subst x t hv) hneq' (hneg.subst x t) hN' ih
    | drep w sg fs r s _ hv hr hneq dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addTerm] at ih
      have hneq' : Formula.neq (.free (r.subst x t)) (.free (s.subst x t)) ∈
          fs.map (Formula.subst x t) :=
        subst_neq_free x t r s ▸ List.mem_map_of_mem hneq
      exact Derivable.drep w (sg.map (fun u ↦ u.subst x t)) (fs.map (Formula.subst x t))
        (r.subst x t) (s.subst x t) (G.subst x t) (NestedSequent.mem_vertices_subst x t hv)
        (List.mem_map_of_mem hr) hneq' ih
    | idrig w u sg fs r s _ hv hneq hu hne dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addForm, Formula.subst_neq, ScopedTerm.subst_inr,
        ScopedTerm.subst_inr] at ih
      have hneq' : Formula.neq (.free (r.subst x t)) (.free (s.subst x t)) ∈
          fs.map (Formula.subst x t) :=
        subst_neq_free x t r s ▸ List.mem_map_of_mem hneq
      exact Derivable.idrig w u (sg.map (fun v ↦ v.subst x t)) (fs.map (Formula.subst x t))
        (r.subst x t) (s.subst x t) (G.subst x t) (NestedSequent.mem_vertices_subst x t hv)
        hneq' (by simpa using hu) hne ih
    | dp w u sg fs r _ hdom hv hr hu hne hsc dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addTerm] at ih
      exact Derivable.dp w u (sg.map (fun v ↦ v.subst x t)) (fs.map (Formula.subst x t))
        (r.subst x t) (G.subst x t) hdom (NestedSequent.mem_vertices_subst x t hv)
        (List.mem_map_of_mem hr) (by simpa using hu) hne ((dpSideCond_subst x t G w u).mpr hsc) ih
    | d w u _ hser hw hu dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addChild, NestedSequent.subst_node] at ih
      simpa using Derivable.d w u (G.subst x t) hser (by simpa using hw) (by simpa using hu) ih
    | ne w y _ hne hw hy dprem =>
      obtain ⟨z', hz'⟩ := exists_fresh_var
        ((G.finite_freeVars.union t.finite_freeVars).union (Set.finite_singleton x))
      simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hz'
      have d_ren := lem_ps_admiss y (.fvar z') dprem
      rw [NestedSequent.subst_addTerm, G.subst_eq_self_of_notMem (.fvar z') hy,
        Term.subst_fvar_self] at d_ren
      have ih := lem_ps_admiss x t d_ren
      rw [NestedSequent.subst_addTerm, Term.subst_fvar_of_ne hz'.2] at ih
      have hz'_sub : z' ∉ (G.subst x t).freeVars := fun hm ↦ by
        rcases (G.freeVars_subst_subset x t hm) with ⟨hG, _⟩ | ht
        · exact hz'.1.1 hG
        · exact hz'.1.2 ht
      exact Derivable.ne w z' (G.subst x t) hne (by simpa using hw) hz'_sub ih
    | cd w r _ hcd hw dprem =>
      have ih := lem_ps_admiss x t dprem
      rw [NestedSequent.subst_addTerm] at ih
      exact Derivable.cd w (r.subst x t) (G.subst x t) hcd (by simpa using hw) ih

end

end SubstitutionAdmissibility

end Papers.arxiv_2604_18403
