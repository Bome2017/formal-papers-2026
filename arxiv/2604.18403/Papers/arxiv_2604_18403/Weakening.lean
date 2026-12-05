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

public import Papers.arxiv_2604_18403.Substitution

/-!
# Weakening and Necessitation Admissibility

Height-preserving admissibility of external weakening (`ew`), necessitation (`nec`), formula
weakening (`wk`), and term weakening (`tw`) in `NQ°.K(C)` (`arXiv:2604.18403v1`, Section 4.1).

## Main declarations

- `Papers.arxiv_2604_18403.lem_ew_admiss`: height-preserving admissibility of external weakening
  `ew`.
- `Papers.arxiv_2604_18403.lem_nec_admiss`: height-preserving admissibility of necessitation
  `nec`.
- `Papers.arxiv_2604_18403.lem_wk_admiss`, `Papers.arxiv_2604_18403.lem_tw_admiss`:
  height-preserving admissibility of formula weakening `wk` and term weakening `tw`.

## Source correspondence

- `body-proof-prop2.tex:213-220` (`lem:wk-admiss`).

## Formalization Notes

None in `lem:wk-admiss`.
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

private theorem ew_ax_case [DecidableEq Name] {C : Set FrameCond} {mode : DpMode}
    {h : ℕ} {G : NestedSequent Name Var Con Rel} (w' : Name) (sg : List (Term Var Con))
    (fs : List (Formula Var Con Rel 0)) (φ : Formula Var Con Rel 0)
    (hwn : G.WellNamed) (hv : (w', sg, fs) ∈ G.vertices) (hφ : φ ∈ fs)
    (hlit : φ.IsLiteral) (hneg : φ.neg ∈ fs)
    {w : Name} {K : NestedSequent Name Var Con Rel} (hK : K.WellNamed)
    (hdisj : ∀ z ∈ K.names, z ∉ G.names) :
    Derivable C mode h (G.addChild w K) :=
  Derivable.ax w' sg fs φ (hwn.addChild hK hdisj)
    ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) hφ hlit hneg

private theorem rename_all_premise [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G base : NestedSequent Name Var Con Rel}
    {w' : Name} {y z' : Var} {ψ : Formula Var Con Rel 1}
    (hw' : w' ∈ base.names) (heqv : NodeEqv G (base.addForm w' ψ.all))
    (hy : y ∉ G.freeVars)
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

end Helpers

section WeakeningAdmissibility

variable {Name : Type u₄} {Var : Type u₁} {Con : Type u₂} {Rel : ℕ → Type u₃}

private theorem lem_ew_admiss_aux [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name)
      (K : NestedSequent Name Var Con Rel),
      Derivable C mode h G → K.WellNamed → (∀ z ∈ K.names, z ∉ G.names) → w ∈ G.names →
      Derivable C mode h (G.addChild w K)
  | 0, G, w, K, d, hK, hdisj, _ => by
    cases d with
    | ax w' sg fs φ hwn hv hφ hlit hneg =>
      exact ew_ax_case w' sg fs φ hwn hv hφ hlit hneg hK hdisj
  | h + 1, G, w, K, d, hK, hdisj, hw => by
    have hdisj_eqv : ∀ {A}, NodeEqv G A → ∀ z ∈ K.names, z ∉ A.names := fun hE z hz hm ↦
      hdisj z hz (hE.names_perm.mem_iff.mpr hm)
    cases d with
    | ax w' sg fs φ hwn hv hφ hlit hneg =>
      exact ew_ax_case w' sg fs φ hwn hv hφ hlit hneg hK hdisj
    | or w' φ ψ base _ hw' heqv dprem =>
      have hw_base : w ∈ base.names := by simpa using heqv.names_perm.mem_iff.mp hw
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (heqv.names_perm.mem_iff.mpr (by simpa using hw'))
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj_eqv heqv z hz (by simpa using hm)) (by simpa using hw_base)
      rw [← NestedSequent.addChild_addForm_comm hw'_K ψ,
        ← NestedSequent.addChild_addForm_comm hw'_K φ] at ih
      exact Derivable.or w' φ ψ (base.addChild w K) (G.addChild w K)
        ((NestedSequent.mem_names_addChild w K base).mpr (Or.inl hw'))
        (by rw [NestedSequent.addChild_addForm_comm hw'_K]; exact NodeEqv.addChild w heqv (.refl K))
        ih
    | and w' φ ψ base _ hw' heqv d₁ d₂ =>
      have hw_base : w ∈ base.names := by simpa using heqv.names_perm.mem_iff.mp hw
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (heqv.names_perm.mem_iff.mpr (by simpa using hw'))
      have ih₁ := lem_ew_admiss_aux w K d₁ hK
        (fun z hz hm ↦ hdisj_eqv heqv z hz (by simpa using hm)) (by simpa using hw_base)
      have ih₂ := lem_ew_admiss_aux w K d₂ hK
        (fun z hz hm ↦ hdisj_eqv heqv z hz (by simpa using hm)) (by simpa using hw_base)
      rw [← NestedSequent.addChild_addForm_comm hw'_K φ] at ih₁
      rw [← NestedSequent.addChild_addForm_comm hw'_K ψ] at ih₂
      exact Derivable.and w' φ ψ (base.addChild w K) (G.addChild w K)
        ((NestedSequent.mem_names_addChild w K base).mpr (Or.inl hw'))
        (by rw [NestedSequent.addChild_addForm_comm hw'_K]; exact NodeEqv.addChild w heqv (.refl K))
        ih₁ ih₂
    | ex w' sg fs t ψ _ hv ht hex dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (G.fst_mem_names_of_mem_vertices hv)
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addForm_comm hw'_K] at ih
      exact Derivable.ex w' sg fs t ψ (G.addChild w K)
        ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) ht hex ih
    | all w' y ψ base _ hw' heqv hy dprem =>
      have hw_base : w ∈ base.names := by simpa using heqv.names_perm.mem_iff.mp hw
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (heqv.names_perm.mem_iff.mpr (by simpa using hw'))
      obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union K.finite_freeVars)
      simp only [Set.mem_union, not_or] at hz'
      have d_ren := rename_all_premise (z' := z') hw' heqv hy dprem
      have ih := lem_ew_admiss_aux w K d_ren hK
        (fun z hz hm ↦ hdisj_eqv heqv z hz (by simpa using hm)) (by simpa using hw_base)
      rw [← NestedSequent.addChild_addForm_comm hw'_K,
        ← NestedSequent.addChild_addTerm_comm hw'_K] at ih
      have hz'_sub : z' ∉ (G.addChild w K).freeVars := fun hm ↦
        (NestedSequent.freeVars_addChild_subset w K G hm).elim hz'.1 hz'.2
      exact Derivable.all w' z' ψ (base.addChild w K) (G.addChild w K)
        ((NestedSequent.mem_names_addChild w K base).mpr (Or.inl hw'))
        (by rw [NestedSequent.addChild_addForm_comm hw'_K]; exact NodeEqv.addChild w heqv (.refl K))
        hz'_sub ih
    | dia w' u sg fs φ _ hv hdia hu hpath dprem =>
      have hu_K : u ∉ K.names := fun hm ↦ hdisj u hm hu
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addForm_comm hu_K] at ih
      have hpath' : (G.addChild w K).PropPathLang w'
          ((SetRel.PathGrammar.ofGpcSet (gpcSet C)).lang [.fwd]) u := by
        rw [NestedSequent.propPathLang_def] at hpath ⊢
        obtain ⟨s, hs, hp⟩ := hpath
        exact ⟨s, hs, NestedSequent.propPath_addChild w hw hp⟩
      exact Derivable.dia w' u sg fs φ (G.addChild w K)
        ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) hdia
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hu)) hpath' ih
    | box w' u φ base _ hw' heqv hu dprem =>
      have hw_base : w ∈ base.names := by simpa using heqv.names_perm.mem_iff.mp hw
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (heqv.names_perm.mem_iff.mpr (by simpa using hw'))
      obtain ⟨u', hu'⟩ := exists_fresh_name (base.names ++ K.names)
      rw [List.mem_append, not_or] at hu'
      have d_ren := Derivable.rename_fresh_child [φ] hw' hu hu'.1 dprem
      have ih := lem_ew_admiss_aux w K d_ren hK (fun z hz hm ↦ by
        rw [NestedSequent.mem_names_addChild] at hm
        rcases hm with hm | ⟨_, hm⟩
        · exact hdisj_eqv heqv z hz (by simpa using hm)
        · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
          exact absurd (hm ▸ hz) hu'.2)
        ((NestedSequent.mem_names_addChild w' (.node u' [] [φ] []) base).mpr (Or.inl hw_base))
      have heqv' : NodeEqv (G.addChild w K) ((base.addChild w K).addForm w' φ.box) := by
        rw [NestedSequent.addChild_addForm_comm hw'_K]
        exact NodeEqv.addChild w heqv (.refl K)
      have hwu' : w ≠ u' := fun heq ↦ hu'.1 (heq ▸ hw_base)
      have d_comm := Derivable.nodeEqv
        (NestedSequent.addChild_comm (w₁ := w') (w₂ := w) hw'_K (by simp [hwu']) base) ih
      have hu'_not : u' ∉ (base.addChild w K).names := by
        rw [NestedSequent.mem_names_addChild]
        rintro (hm | ⟨_, hm⟩)
        · exact hu'.1 hm
        · exact hu'.2 hm
      exact Derivable.box w' u' φ (base.addChild w K) (G.addChild w K)
        ((NestedSequent.mem_names_addChild w K base).mpr (Or.inl hw')) heqv' hu'_not d_comm
    | nidref w' t _ hw' dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦ hdisj w' hm hw'
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addForm_comm hw'_K] at ih
      exact Derivable.nidref w' t (G.addChild w K)
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hw')) ih
    | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (G.fst_mem_names_of_mem_vertices hv)
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addForm_comm hw'_K] at ih
      exact Derivable.idrep w' sg fs t s N (G.addChild w K)
        ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) hneq hneg hN ih
    | drep w' sg fs t s _ hv ht hneq dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦
        hdisj w' hm (G.fst_mem_names_of_mem_vertices hv)
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addTerm_comm hw'_K] at ih
      exact Derivable.drep w' sg fs t s (G.addChild w K)
        ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) ht hneq ih
    | idrig w' u sg fs s t _ hv hneq hu hne dprem =>
      have hu_K : u ∉ K.names := fun hm ↦ hdisj u hm hu
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addForm_comm hu_K] at ih
      exact Derivable.idrig w' u sg fs s t (G.addChild w K)
        ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) hneq
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hu)) hne ih
    | dp w' u sg fs t _ hdom hv ht hu hne hsc dprem =>
      have hu_K : u ∉ K.names := fun hm ↦ hdisj u hm hu
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addTerm_comm hu_K] at ih
      have hsc' : dpSideCond C mode (G.addChild w K) w' u :=
        dpSideCond_mono_env (fun z hz ↦ (NestedSequent.mem_names_addChild w K G).mpr (Or.inl hz))
          (by rw [NestedSequent.edges_addChild hw]
              exact (Set.subset_insert _ _).trans (Set.insert_subset_insert Set.subset_union_left))
          hsc
      exact Derivable.dp w' u sg fs t (G.addChild w K) hdom
        ((NestedSequent.mem_vertices_addChild w K G).mpr (Or.inl hv)) ht
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hu)) hne hsc' ih
    | d w' u _ hser hw' hu dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦ hdisj w' hm hw'
      obtain ⟨u', hu'⟩ := exists_fresh_name (G.names ++ K.names)
      rw [List.mem_append, not_or] at hu'
      have d_ren := Derivable.rename_fresh_child [] hw' hu hu'.1 dprem
      have ih := lem_ew_admiss_aux w K d_ren hK (fun z hz hm ↦ by
        rw [NestedSequent.mem_names_addChild] at hm
        rcases hm with hm | ⟨_, hm⟩
        · exact hdisj z hz hm
        · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
          exact absurd (hm ▸ hz) hu'.2)
        ((NestedSequent.mem_names_addChild w' (.node u' [] [] []) G).mpr (Or.inl hw))
      have hwu' : w ≠ u' := fun heq ↦ hu'.1 (heq ▸ hw)
      have d_comm := Derivable.nodeEqv
        (NestedSequent.addChild_comm (w₁ := w') (w₂ := w) hw'_K (by simp [hwu']) G) ih
      have hu'_not : u' ∉ (G.addChild w K).names := by
        rw [NestedSequent.mem_names_addChild]
        rintro (hm | ⟨_, hm⟩)
        · exact hu'.1 hm
        · exact hu'.2 hm
      exact Derivable.d w' u' (G.addChild w K) hser
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hw')) hu'_not d_comm
    | ne w' y _ hne hw' hy dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦ hdisj w' hm hw'
      obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union K.finite_freeVars)
      simp only [Set.mem_union, not_or] at hz'
      have d_ren := lem_ps_admiss y (.fvar z') dprem
      rw [NestedSequent.subst_addTerm, G.subst_eq_self_of_notMem (.fvar z') hy,
        Term.subst_fvar_self] at d_ren
      have ih := lem_ew_admiss_aux w K d_ren hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addTerm_comm hw'_K] at ih
      have hz'_sub : z' ∉ (G.addChild w K).freeVars := fun hm ↦
        (NestedSequent.freeVars_addChild_subset w K G hm).elim hz'.1 hz'.2
      exact Derivable.ne w' z' (G.addChild w K) hne
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hw')) hz'_sub ih
    | cd w' t _ hcd hw' dprem =>
      have hw'_K : w' ∉ K.names := fun hm ↦ hdisj w' hm hw'
      have ih := lem_ew_admiss_aux w K dprem hK
        (fun z hz hm ↦ hdisj z hz (by simpa using hm)) (by simpa using hw)
      rw [← NestedSequent.addChild_addTerm_comm hw'_K] at ih
      exact Derivable.cd w' t (G.addChild w K) hcd
        ((NestedSequent.mem_names_addChild w K G).mpr (Or.inl hw')) ih

public section

/-- **Lemma (`lem:wk-admiss`, `ew`)**: height-preserving admissibility of external weakening
`ew` in `NQ°.K(C)`. -/
theorem lem_ew_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} {h : ℕ} {G : NestedSequent Name Var Con Rel}
    (w : Name) (K : NestedSequent Name Var Con Rel) (hK : K.WellNamed)
    (hdisj : ∀ z ∈ K.names, z ∉ G.names) (hw : w ∈ G.names)
    (d : Derivable C mode h G) : Derivable C mode h (G.addChild w K) :=
  lem_ew_admiss_aux w K d hK hdisj hw

/-- **Lemma (`lem:wk-admiss`, `nec`)**: height-preserving admissibility of necessitation `nec`
in `NQ°.K(C)`. -/
theorem lem_nec_admiss [DecidableEq Name] [Infinite Name]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (u : Name),
      u ∉ G.names → Derivable C mode h G → Derivable C mode h (G.nec u)
  | 0, G, u, hu, d => by
    cases d with
    | ax w sg fs φ hwn hv hφ hlit hneg =>
      exact Derivable.ax w sg fs φ (hwn.nec hu) ((G.mem_vertices_nec u).mpr (Or.inr hv))
        hφ hlit hneg
  | h + 1, G, u, hu, d => by
    have hu_eqv : ∀ {A}, NodeEqv G A → u ∉ A.names := fun hE hm ↦
      hu (hE.names_perm.mem_iff.mpr hm)
    have hne : ∀ {w}, w ∈ G.names → u ≠ w := fun hw heq ↦ hu (heq ▸ hw)
    cases d with
    | ax w sg fs φ hwn hv hφ hlit hneg =>
      exact Derivable.ax w sg fs φ (hwn.nec hu) ((G.mem_vertices_nec u).mpr (Or.inr hv))
        hφ hlit hneg
    | or w φ ψ base _ hw heqv dprem =>
      have huw : u ≠ w := fun heq ↦ hu (heqv.names_perm.mem_iff.mpr (by simp [heq, hw]))
      have ih := lem_nec_admiss u (fun hm ↦ hu_eqv heqv (by simpa using hm)) dprem
      rw [← NestedSequent.addForm_nec huw, ← NestedSequent.addForm_nec huw] at ih
      exact Derivable.or w φ ψ (base.nec u) (G.nec u) (by simp [hw])
        ((NodeEqv.nec u heqv).trans
          (by rw [NestedSequent.addForm_nec huw]; exact NodeEqv.refl _)) ih
    | and w φ ψ base _ hw heqv d₁ d₂ =>
      have huw : u ≠ w := fun heq ↦ hu (heqv.names_perm.mem_iff.mpr (by simp [heq, hw]))
      have ih₁ := lem_nec_admiss u (fun hm ↦ hu_eqv heqv (by simpa using hm)) d₁
      have ih₂ := lem_nec_admiss u (fun hm ↦ hu_eqv heqv (by simpa using hm)) d₂
      rw [← NestedSequent.addForm_nec huw] at ih₁ ih₂
      exact Derivable.and w φ ψ (base.nec u) (G.nec u) (by simp [hw])
        ((NodeEqv.nec u heqv).trans (by rw [NestedSequent.addForm_nec huw]; exact NodeEqv.refl _))
        ih₁ ih₂
    | ex w sg fs t ψ _ hv ht hex dprem =>
      have huw : u ≠ w := hne (G.fst_mem_names_of_mem_vertices hv)
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addForm_nec huw] at ih
      exact Derivable.ex w sg fs t ψ (G.nec u) ((G.mem_vertices_nec u).mpr (Or.inr hv)) ht hex ih
    | all w y ψ base _ hw heqv hy dprem =>
      have huw : u ≠ w := fun heq ↦ hu (heqv.names_perm.mem_iff.mpr (by simp [heq, hw]))
      have ih := lem_nec_admiss u (fun hm ↦ hu_eqv heqv (by simpa using hm)) dprem
      rw [← NestedSequent.addForm_nec huw, ← NestedSequent.addTerm_nec huw] at ih
      exact Derivable.all w y ψ (base.nec u) (G.nec u) (by simp [hw])
        ((NodeEqv.nec u heqv).trans (by rw [NestedSequent.addForm_nec huw]; exact NodeEqv.refl _))
        (by simpa using hy) ih
    | dia w v sg fs φ _ hv hdia hv_in hpath dprem =>
      have huv : u ≠ v := hne hv_in
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addForm_nec huv] at ih
      exact Derivable.dia w v sg fs φ (G.nec u) ((G.mem_vertices_nec u).mpr (Or.inr hv)) hdia
        (by simp [hv_in]) (G.propPathLang_nec u hpath) ih
    | box w u₀ φ base _ hw heqv hu₀ dprem =>
      have huw : u ≠ w := fun heq ↦ hu (heqv.names_perm.mem_iff.mpr (by simp [heq, hw]))
      obtain ⟨u', hu'⟩ := exists_fresh_name (u :: base.names)
      rw [List.mem_cons, not_or] at hu'
      have d_ren := Derivable.rename_fresh_child [φ] hw hu₀ hu'.2 dprem
      have ih := lem_nec_admiss u (by
        rw [NestedSequent.mem_names_addChild]
        rintro (hm | ⟨_, hm⟩)
        · exact hu_eqv heqv (by simpa using hm)
        · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
          exact absurd hm.symm hu'.1) d_ren
      rw [← NestedSequent.addChild_nec huw] at ih
      exact Derivable.box w u' φ (base.nec u) (G.nec u) (by simp [hw])
        ((NodeEqv.nec u heqv).trans (by rw [NestedSequent.addForm_nec huw]; exact NodeEqv.refl _))
        (by simp [hu'.1, hu'.2]) ih
    | nidref w t _ hw dprem =>
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addForm_nec (hne hw)] at ih
      exact Derivable.nidref w t (G.nec u) (by simp [hw]) ih
    | idrep w sg fs t s N _ hv hneq hneg hN dprem =>
      have huw : u ≠ w := hne (G.fst_mem_names_of_mem_vertices hv)
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addForm_nec huw] at ih
      exact Derivable.idrep w sg fs t s N (G.nec u)
        ((G.mem_vertices_nec u).mpr (Or.inr hv)) hneq hneg hN ih
    | drep w sg fs t s _ hv ht hneq dprem =>
      have huw : u ≠ w := hne (G.fst_mem_names_of_mem_vertices hv)
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addTerm_nec huw] at ih
      exact Derivable.drep w sg fs t s (G.nec u)
        ((G.mem_vertices_nec u).mpr (Or.inr hv)) ht hneq ih
    | idrig w v sg fs s t _ hv hneq hv_in hne' dprem =>
      have huv : u ≠ v := hne hv_in
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addForm_nec huv] at ih
      exact Derivable.idrig w v sg fs s t (G.nec u)
        ((G.mem_vertices_nec u).mpr (Or.inr hv)) hneq (by simp [hv_in]) hne' ih
    | dp w v sg fs t _ hdom hv ht hv_in hne' hsc dprem =>
      have huv : u ≠ v := hne hv_in
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addTerm_nec huv] at ih
      exact Derivable.dp w v sg fs t (G.nec u) hdom
        ((G.mem_vertices_nec u).mpr (Or.inr hv)) ht (by simp [hv_in]) hne'
        (dpSideCond_nec u hsc) ih
    | d w u₀ _ hser hw hu₀ dprem =>
      obtain ⟨u', hu'⟩ := exists_fresh_name (u :: G.names)
      rw [List.mem_cons, not_or] at hu'
      have d_ren := Derivable.rename_fresh_child [] hw hu₀ hu'.2 dprem
      have ih := lem_nec_admiss u (by
        rw [NestedSequent.mem_names_addChild]
        rintro (hm | ⟨_, hm⟩)
        · exact hu hm
        · simp only [NestedSequent.names_node, List.flatMap_nil, List.mem_singleton] at hm
          exact absurd hm.symm hu'.1) d_ren
      rw [← NestedSequent.addChild_nec (hne hw)] at ih
      exact Derivable.d w u' (G.nec u) hser (by simp [hw]) (by simp [hu'.1, hu'.2]) ih
    | ne w y _ hne' hw hy dprem =>
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addTerm_nec (hne hw)] at ih
      exact Derivable.ne w y (G.nec u) hne' (by simp [hw]) (by simpa using hy) ih
    | cd w t _ hcd hw dprem =>
      have ih := lem_nec_admiss u (by simpa using hu) dprem
      rw [← NestedSequent.addTerm_nec (hne hw)] at ih
      exact Derivable.cd w t (G.nec u) hcd (by simp [hw]) ih

/-- **Lemma (`lem:wk-admiss`, `wk`)**: height-preserving admissibility of formula weakening `wk`
in `NQ°.K(C)`. -/
theorem lem_wk_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (φ : Formula Var Con Rel 0),
      Derivable C mode h G → Derivable C mode h (G.addForm w φ)
  | 0, G, w, φ, d => by
    cases d with
    | ax w' sg fs ψ hwn hv hψ hlit hneg =>
      obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwn hv
      exact Derivable.ax w' sg fs' ψ ((G.wellNamed_addForm_iff w φ).mpr hwn) hv'
        (hsub _ hψ) hlit (hsub _ hneg)
  | h + 1, G, w, φ, d => by
    have hwnG := d.wellNamed
    by_cases hw : w ∈ G.names
    · cases d with
      | ax w' sg fs ψ hwn hv hψ hlit hneg =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwn hv
        exact Derivable.ax w' sg fs' ψ ((G.wellNamed_addForm_iff w φ).mpr hwn) hv'
          (hsub _ hψ) hlit (hsub _ hneg)
      | or w' ψ₁ ψ₂ base _ hw' heqv dprem =>
        have ih := lem_wk_admiss w φ dprem
        have heqv' := (NodeEqv.addForm w φ heqv).trans
          (NestedSequent.addForm_comm w' w (ψ₁.or ψ₂) φ base)
        have ih' := Derivable.nodeEqv
          ((NestedSequent.addForm_comm w' w ψ₂ φ (base.addForm w' ψ₁)).trans
            ((NestedSequent.addForm_comm w' w ψ₁ φ base).addForm w' ψ₂)) ih
        exact Derivable.or w' ψ₁ ψ₂ (base.addForm w φ) (G.addForm w φ) (by simp [hw']) heqv' ih'
      | and w' ψ₁ ψ₂ base _ hw' heqv d₁ d₂ =>
        have ih₁ := Derivable.nodeEqv (NestedSequent.addForm_comm w' w ψ₁ φ base)
          (lem_wk_admiss w φ d₁)
        have ih₂ := Derivable.nodeEqv (NestedSequent.addForm_comm w' w ψ₂ φ base)
          (lem_wk_admiss w φ d₂)
        have heqv' := (NodeEqv.addForm w φ heqv).trans
          (NestedSequent.addForm_comm w' w (ψ₁.and ψ₂) φ base)
        exact Derivable.and w' ψ₁ ψ₂ (base.addForm w φ) (G.addForm w φ)
          (by simp [hw']) heqv' ih₁ ih₂
      | ex w' sg fs t ψ _ hv ht hex dprem =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwnG hv
        have ih := Derivable.nodeEqv (NestedSequent.addForm_comm w' w (ψ.open0 t) φ G)
          (lem_wk_admiss w φ dprem)
        exact Derivable.ex w' sg fs' t ψ (G.addForm w φ) hv' ht (hsub _ hex) ih
      | all w' y ψ base _ hw' heqv hy dprem =>
        obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union φ.finite_freeVars)
        simp only [Set.mem_union, not_or] at hz'
        have d_ren := rename_all_premise (z' := z') hw' heqv hy dprem
        have ih := lem_wk_admiss w φ d_ren
        have ih' := Derivable.nodeEqv
          (NestedSequent.addForm_comm w' w (ψ.open0 (.fvar z')) φ (base.addTerm w' (.fvar z'))) ih
        rw [← NestedSequent.addForm_addTerm_comm w w' φ (.fvar z') base] at ih'
        have hz'_sub : z' ∉ (G.addForm w φ).freeVars := fun hm ↦
          (G.freeVars_addForm_subset w φ hm).elim hz'.1 hz'.2
        have heqv' := (NodeEqv.addForm w φ heqv).trans
          (NestedSequent.addForm_comm w' w ψ.all φ base)
        exact Derivable.all w' z' ψ (base.addForm w φ) (G.addForm w φ)
          (by simp [hw']) heqv' hz'_sub ih'
      | dia w' u sg fs ψ _ hv hdia hu hpath dprem =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwnG hv
        have ih := Derivable.nodeEqv (NestedSequent.addForm_comm u w ψ φ G)
          (lem_wk_admiss w φ dprem)
        have hpath' := (G.propPathLang_mapLocal w (fun sg fs ↦ (sg, φ :: fs)) w' u _).mpr hpath
        rw [← NestedSequent.addForm_def] at hpath'
        exact Derivable.dia w' u sg fs' ψ (G.addForm w φ) hv' (hsub _ hdia) (by simp [hu]) hpath' ih
      | box w' u ψ base _ hw' heqv hu dprem =>
        have hw_base : w ∈ base.names := by simpa using heqv.names_perm.mem_iff.mp hw
        have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw_base)
        have ih := lem_wk_admiss w φ dprem
        rw [NestedSequent.addChild_addForm_comm (by simp [NestedSequent.names_node, hwu])] at ih
        have heqv' := (NodeEqv.addForm w φ heqv).trans
          (NestedSequent.addForm_comm w' w ψ.box φ base)
        exact Derivable.box w' u ψ (base.addForm w φ) (G.addForm w φ)
          (by simp [hw']) heqv' (by simp [hu]) ih
      | nidref w' t _ hw' dprem =>
        have ih := Derivable.nodeEqv (NestedSequent.addForm_comm w' w _ φ G)
          (lem_wk_admiss w φ dprem)
        exact Derivable.nidref w' t (G.addForm w φ) (by simp [hw']) ih
      | idrep w' sg fs t s N _ hv hneq hneg hN dprem =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwnG hv
        have ih := Derivable.nodeEqv (NestedSequent.addForm_comm w' w (N.open0 s) φ G)
          (lem_wk_admiss w φ dprem)
        exact Derivable.idrep w' sg fs' t s N (G.addForm w φ) hv' (hsub _ hneq) hneg (hsub _ hN) ih
      | drep w' sg fs t s _ hv ht hneq dprem =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwnG hv
        have ih := lem_wk_admiss w φ dprem
        rw [← NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.drep w' sg fs' t s (G.addForm w φ) hv' ht (hsub _ hneq) ih
      | idrig w' u sg fs s t _ hv hneq hu hne dprem =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwnG hv
        have ih := Derivable.nodeEqv (NestedSequent.addForm_comm u w _ φ G)
          (lem_wk_admiss w φ dprem)
        exact Derivable.idrig w' u sg fs' s t (G.addForm w φ) hv' (hsub _ hneq) (by simp [hu])
          hne ih
      | dp w' u sg fs t _ hdom hv ht hu hne hsc dprem =>
        obtain ⟨fs', hv', hsub⟩ := NestedSequent.mem_vertices_addForm_subset w φ hwnG hv
        have ih := lem_wk_admiss w φ dprem
        rw [← NestedSequent.addForm_addTerm_comm] at ih
        have hsc' := (dpSideCond_mapLocal w (fun sg fs ↦ (sg, φ :: fs)) G w' u).mpr hsc
        rw [← NestedSequent.addForm_def] at hsc'
        exact Derivable.dp w' u sg fs' t (G.addForm w φ) hdom hv' ht (by simp [hu]) hne hsc' ih
      | d w' u _ hser hw' hu dprem =>
        have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw)
        have ih := lem_wk_admiss w φ dprem
        rw [NestedSequent.addChild_addForm_comm (by simp [NestedSequent.names_node, hwu])] at ih
        exact Derivable.d w' u (G.addForm w φ) hser (by simp [hw']) (by simp [hu]) ih
      | ne w' y _ hne hw' hy dprem =>
        obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union φ.finite_freeVars)
        simp only [Set.mem_union, not_or] at hz'
        have d_ren := lem_ps_admiss y (.fvar z') dprem
        rw [NestedSequent.subst_addTerm, G.subst_eq_self_of_notMem (.fvar z') hy,
          Term.subst_fvar_self] at d_ren
        have ih := lem_wk_admiss w φ d_ren
        rw [← NestedSequent.addForm_addTerm_comm] at ih
        have hz'_sub : z' ∉ (G.addForm w φ).freeVars := fun hm ↦
          (G.freeVars_addForm_subset w φ hm).elim hz'.1 hz'.2
        exact Derivable.ne w' z' (G.addForm w φ) hne (by simp [hw']) hz'_sub ih
      | cd w' t _ hcd hw' dprem =>
        have ih := lem_wk_admiss w φ dprem
        rw [← NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.cd w' t (G.addForm w φ) hcd (by simp [hw']) ih
    · rw [NestedSequent.addForm_def, NestedSequent.mapLocal_eq_self_of_notMem _ hw]
      exact d

/-- **Lemma (`lem:wk-admiss`, `tw`)**: height-preserving admissibility of term weakening `tw`
in `NQ°.K(C)`. -/
theorem lem_tw_admiss [DecidableEq Name] [Infinite Name] [Infinite Var]
    {C : Set FrameCond} {mode : DpMode} :
    ∀ {h : ℕ} {G : NestedSequent Name Var Con Rel} (w : Name) (t : Term Var Con),
      Derivable C mode h G → Derivable C mode h (G.addTerm w t)
  | 0, G, w, t, d => by
    cases d with
    | ax w' sg fs ψ hwn hv hψ hlit hneg =>
      obtain ⟨sg', hv', _⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwn hv
      exact Derivable.ax w' sg' fs ψ ((G.wellNamed_addTerm_iff w t).mpr hwn) hv' hψ hlit hneg
  | h + 1, G, w, t, d => by
    have hwnG := d.wellNamed
    by_cases hw : w ∈ G.names
    · cases d with
      | ax w' sg fs ψ hwn hv hψ hlit hneg =>
        obtain ⟨sg', hv', _⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwn hv
        exact Derivable.ax w' sg' fs ψ ((G.wellNamed_addTerm_iff w t).mpr hwn) hv' hψ hlit hneg
      | or w' ψ₁ ψ₂ base _ hw' heqv dprem =>
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm, NestedSequent.addForm_addTerm_comm] at ih
        have heqv' := NodeEqv.addTerm w t heqv
        rw [NestedSequent.addForm_addTerm_comm] at heqv'
        exact Derivable.or w' ψ₁ ψ₂ (base.addTerm w t) (G.addTerm w t) (by simp [hw']) heqv' ih
      | and w' ψ₁ ψ₂ base _ hw' heqv d₁ d₂ =>
        have ih₁ := lem_tw_admiss w t d₁
        have ih₂ := lem_tw_admiss w t d₂
        rw [NestedSequent.addForm_addTerm_comm] at ih₁ ih₂
        have heqv' := NodeEqv.addTerm w t heqv
        rw [NestedSequent.addForm_addTerm_comm] at heqv'
        exact Derivable.and w' ψ₁ ψ₂ (base.addTerm w t) (G.addTerm w t)
          (by simp [hw']) heqv' ih₁ ih₂
      | ex w' sg fs r ψ _ hv hr hex dprem =>
        obtain ⟨sg', hv', hsub⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwnG hv
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.ex w' sg' fs r ψ (G.addTerm w t) hv' (hsub _ hr) hex ih
      | all w' y ψ base _ hw' heqv hy dprem =>
        obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union t.finite_freeVars)
        simp only [Set.mem_union, not_or] at hz'
        have d_ren := rename_all_premise (z' := z') hw' heqv hy dprem
        have ih := lem_tw_admiss w t d_ren
        rw [NestedSequent.addForm_addTerm_comm] at ih
        have ih' := Derivable.nodeEqv
          ((NestedSequent.addTerm_comm w' w (.fvar z') t base).addForm w' (ψ.open0 (.fvar z'))) ih
        have hz'_sub : z' ∉ (G.addTerm w t).freeVars := fun hm ↦
          (G.freeVars_addTerm_subset w t hm).elim hz'.1 hz'.2
        have heqv' := NodeEqv.addTerm w t heqv
        rw [NestedSequent.addForm_addTerm_comm] at heqv'
        exact Derivable.all w' z' ψ (base.addTerm w t) (G.addTerm w t)
          (by simp [hw']) heqv' hz'_sub ih'
      | dia w' u sg fs ψ _ hv hdia hu hpath dprem =>
        obtain ⟨sg', hv', _⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwnG hv
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        have hpath' := (G.propPathLang_mapLocal w (fun sg fs ↦ (t :: sg, fs)) w' u _).mpr hpath
        rw [← NestedSequent.addTerm_def] at hpath'
        exact Derivable.dia w' u sg' fs ψ (G.addTerm w t) hv' hdia (by simp [hu]) hpath' ih
      | box w' u ψ base _ hw' heqv hu dprem =>
        have hw_base : w ∈ base.names := by simpa using heqv.names_perm.mem_iff.mp hw
        have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw_base)
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addChild_addTerm_comm (by simp [NestedSequent.names_node, hwu])] at ih
        have heqv' := NodeEqv.addTerm w t heqv
        rw [NestedSequent.addForm_addTerm_comm] at heqv'
        exact Derivable.box w' u ψ (base.addTerm w t) (G.addTerm w t)
          (by simp [hw']) heqv' (by simp [hu]) ih
      | nidref w' r _ hw' dprem =>
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.nidref w' r (G.addTerm w t) (by simp [hw']) ih
      | idrep w' sg fs r s N _ hv hneq hneg hN dprem =>
        obtain ⟨sg', hv', _⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwnG hv
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.idrep w' sg' fs r s N (G.addTerm w t) hv' hneq hneg hN ih
      | drep w' sg fs r s _ hv hr hneq dprem =>
        obtain ⟨sg', hv', hsub⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwnG hv
        have ih := Derivable.nodeEqv (NestedSequent.addTerm_comm w' w s t G)
          (lem_tw_admiss w t dprem)
        exact Derivable.drep w' sg' fs r s (G.addTerm w t) hv' (hsub _ hr) hneq ih
      | idrig w' u sg fs r s _ hv hneq hu hne dprem =>
        obtain ⟨sg', hv', _⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwnG hv
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addForm_addTerm_comm] at ih
        exact Derivable.idrig w' u sg' fs r s (G.addTerm w t) hv' hneq (by simp [hu]) hne ih
      | dp w' u sg fs r _ hdom hv hr hu hne hsc dprem =>
        obtain ⟨sg', hv', hsub⟩ := NestedSequent.mem_vertices_addTerm_subset w t hwnG hv
        have ih := Derivable.nodeEqv (NestedSequent.addTerm_comm u w r t G)
          (lem_tw_admiss w t dprem)
        have hsc' := (dpSideCond_mapLocal w (fun sg fs ↦ (t :: sg, fs)) G w' u).mpr hsc
        rw [← NestedSequent.addTerm_def] at hsc'
        exact Derivable.dp w' u sg' fs r (G.addTerm w t) hdom hv' (hsub _ hr)
          (by simp [hu]) hne hsc' ih
      | d w' u _ hser hw' hu dprem =>
        have hwu : w ≠ u := fun heq ↦ hu (heq ▸ hw)
        have ih := lem_tw_admiss w t dprem
        rw [NestedSequent.addChild_addTerm_comm (by simp [NestedSequent.names_node, hwu])] at ih
        exact Derivable.d w' u (G.addTerm w t) hser (by simp [hw']) (by simp [hu]) ih
      | ne w' y _ hne hw' hy dprem =>
        obtain ⟨z', hz'⟩ := exists_fresh_var (G.finite_freeVars.union t.finite_freeVars)
        simp only [Set.mem_union, not_or] at hz'
        have d_ren := lem_ps_admiss y (.fvar z') dprem
        rw [NestedSequent.subst_addTerm, G.subst_eq_self_of_notMem (.fvar z') hy,
          Term.subst_fvar_self] at d_ren
        have ih := Derivable.nodeEqv (NestedSequent.addTerm_comm w' w (.fvar z') t G)
          (lem_tw_admiss w t d_ren)
        have hz'_sub : z' ∉ (G.addTerm w t).freeVars := fun hm ↦
          (G.freeVars_addTerm_subset w t hm).elim hz'.1 hz'.2
        exact Derivable.ne w' z' (G.addTerm w t) hne (by simp [hw']) hz'_sub ih
      | cd w' r _ hcd hw' dprem =>
        have ih := Derivable.nodeEqv (NestedSequent.addTerm_comm w' w r t G)
          (lem_tw_admiss w t dprem)
        exact Derivable.cd w' r (G.addTerm w t) hcd (by simp [hw']) ih
    · rw [NestedSequent.addTerm_def, NestedSequent.mapLocal_eq_self_of_notMem _ hw]
      exact d

end

end WeakeningAdmissibility

end Papers.arxiv_2604_18403
