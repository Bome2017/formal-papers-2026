module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Shapiro, "GLP: A Grassroots,
   Multiagent, Concurrent, Logic Programming Language for AI", arXiv:2607.21189,
   https://arxiv.org/abs/2607.21189, DOI: https://doi.org/10.4204/EPTCS.450.11. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21189.CGLP

/-!
# cGLP Computation is Deduction (Proposition 2.13)

This module proves Proposition 2.13 (`prop:cglp-deduction`, `main.tex:325-328`) of Ehud Shapiro,
*GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`):
for every proper cGLP run `(G₀, σ₀) → ⋯ → (Gₙ, σₙ)` starting from an SO initial goal `G₀` and
admitting a pair completion `σₙ⋆`, the outcome `(G₀ :- Gₙ)σₙ⋆/?` is a first-order logical
consequence of `P/?` across all model universes.

## Main results

- `SatisfiesPairEqs`: weak pair-completion equations implied by `ReaderSubst.HasPairCompletion`.
- `cglp_computation_is_deduction`: **Proposition 2.13 (`prop:cglp-deduction`)**.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section Deduction

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

/-- Weak pair-completion equations: `θ` is a fixed point on all bindings in `σ` and equates
each reader `X?` with its paired writer `X` after erasing readers `/?`. -/
@[expose] def SatisfiesPairEqs (σ : ReaderSubst L V) (θ : GLPVar V → L.Term (GLPVar V)) : Prop :=
  (∀ x t, σ.map x = some t → θ (.reader x) = t.subst θ ∧ θ (.writer x) = t.subst θ) ∧
  (∀ x, eraseReadersTerm (θ (.reader x)) = eraseReadersTerm (θ (.writer x)))

theorem HasPairCompletion.satisfiesPairEqs {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : σ.HasPairCompletion θ) :
    SatisfiesPairEqs σ θ :=
  ⟨fun x t hm => ⟨h.reader_eq x t hm, h.writer_eq x t hm⟩, h.eraseReaders_eq⟩

private theorem eraseReaders_subst_of_pairEqs {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : SatisfiesPairEqs σ θ) (t : L.Term (GLPVar V)) :
    eraseReadersTerm (t.subst θ) =
      (eraseReadersTerm t).subst (fun x => eraseReadersTerm (θ (.writer x))) := by
  induction t with
  | var v =>
    cases v with
    | writer x => rfl
    | reader x => simpa [eraseReadersTerm_eq_relabel] using h.2 x
  | func f ts ih =>
    simp only [Term.subst, eraseReadersTerm_func]
    congr 1
    funext i
    exact ih i

private theorem eraseReaders_atom_subst_of_pairEqs {σ : ReaderSubst L V}
    {θ : GLPVar V → L.Term (GLPVar V)} (h : SatisfiesPairEqs σ θ) (a : Atom L (GLPVar V)) :
    (a.subst θ).eraseReaders =
      a.eraseReaders.subst (fun x => eraseReadersTerm (θ (.writer x))) := by
  cases a with
  | mk n r args =>
    simp only [Atom.subst_mk, Atom.eraseReaders_mk, Atom.mk.injEq, heq_eq_eq, true_and]
    funext i
    exact eraseReaders_subst_of_pairEqs h (args i)

/-- Backward deduction step: if `θ` satisfies `r.subst`'s pair equations along a proper SO
cGLP run and `M` models `P/?`, then `M ⊨ (Gₙ θ)/? → M ⊨ (G₀ θ)/?`. -/
private theorem cglp_deduction_aux [DecidableEq V] {P : GLPProgram L V} {g₀ : IdGoal L V Id}
    {r : Resolvent L V Id} (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : CGLPRun P g₀ r) (hprop : run.IsProper)
    {θ : GLPVar V → L.Term (GLPVar V)} (hθ : SatisfiesPairEqs r.subst θ)
    {M : Type*} [L.Structure M] (hM : ModelsProgram M P) (ρ : V → M)
    (hgn : ∀ a ∈ idGoalToGoal r.goals, (a.subst θ).eraseReaders.Realize ρ) :
    ∀ a ∈ idGoalToGoal g₀, (a.subst θ).eraseReaders.Realize ρ := by
  induction run with
  | nil => exact hgn
  | @snoc r r' prev step ih =>
    cases step with
    | comm d =>
      have hprop_prev : prev.IsProper := (CGLPRun.isProper_snoc_comm_iff prev d).mp hprop
      have hθ_prev : SatisfiesPairEqs r.subst θ := d.subst_eq ▸ hθ
      apply ih hprop_prev hθ_prev
      intro a ha
      rw [mem_idGoalToGoal_iff] at ha
      rcases ha with ⟨ga, hga, rfl⟩
      let sng := ReaderSubst.single d.var d.term (r.subst.not_writer d.var d.term d.mem_subst)
      have ha' : ga.atom.subst sng.toFun ∈ idGoalToGoal r'.goals := by
        rw [d.goals_eq, idGoalToGoal_subst, mem_substGoal_iff]
        exact ⟨ga.atom, mem_idGoalToGoal_iff.mpr ⟨ga, hga, rfl⟩, rfl⟩
      have hreal := hgn _ ha'
      have heq : (ga.atom.subst sng.toFun).subst θ = ga.atom.subst θ := by
        rw [Atom.subst_subst]
        apply Atom.subst_congr
        intro v _
        cases v with
        | writer y => rfl
        | reader y =>
          by_cases hy : y = d.var
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self]
            exact (hθ_prev.1 d.var d.term d.mem_subst).1.symm
          · rw [ReaderSubst.toFun_single_reader_of_ne hy]
            rfl
      rwa [heq] at hreal
    | reduce d =>
      rcases (CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop with
        ⟨hprop_prev, hapart_used, _⟩
      obtain ⟨live, _, _, _, _, hno_writer, _, hsubst_used, _, _⟩ :=
        cglp_resource_inv hso prev hprop_prev
      let c' := d.clause.relabel d.rename.apply
      have hperm_goal := idGoalVars_removeAt_perm d.goal_mem
      have hdom_mgu : ∀ x ∈ d.mgu.dom,
          GLPVar.writer x ∈ d.goal.atom.vars ∨ GLPVar.writer x ∈ c'.head.vars :=
        fun x hx => WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx
      have hdom_disj : ∀ x ∈ d.mgu.dom, r.subst.map x = none := by
        intro x hx
        cases hm : r.subst.map x with
        | none => rfl
        | some t =>
          rcases hdom_mgu x hx with hxA | hxH
          · exact False.elim (hno_writer x t hm
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA))))
          · obtain ⟨u, hu, hub⟩ := hsubst_used x t hm
            exact False.elim ((varsApart_iff c'.vars prev.usedVars).mp hapart_used
              (.writer x) (List.mem_append_left _ hxH) u hu hub.symm)
      have hθ_mgu : ∀ v : GLPVar V, (d.mgu.toFun v).subst θ = θ v := by
        intro v
        cases v with
        | reader y => rfl
        | writer y =>
          cases hl : d.mgu.lookup y with
          | none =>
            rw [WriterSubst.toFun_writer_of_not_mem ((d.mgu.lookup_eq_none_iff y).mp hl)]
            rfl
          | some t =>
            have hmem := (d.mgu.lookup_eq_some_iff y t).mp hl
            rw [WriterSubst.toFun_writer_of_mem hmem]
            have hy_dom : y ∈ d.mgu.dom := List.mem_map.mpr ⟨(y, t), hmem, rfl⟩
            have hmap' : r'.subst.map y = some t := by
              rw [d.subst_eq, ReaderSubst.comp_map_of_none (hdom_disj y hy_dom),
                ReaderSubst.ofWriterSubst_map, hl]
            exact (hθ.1 y t hmap').2.symm
      have hθ_prev : SatisfiesPairEqs r.subst θ := by
        refine ⟨fun x s hs => ?_, hθ.2⟩
        have hmap' : r'.subst.map x = some (s.subst (ReaderSubst.ofWriterSubst d.mgu).toFun) := by
          rw [d.subst_eq, ReaderSubst.comp_map_of_some hs]
        have hpair := hθ.1 x _ hmap'
        have hs_eq : (s.subst (ReaderSubst.ofWriterSubst d.mgu).toFun).subst θ = s.subst θ := by
          rw [subst_subst_term]
          apply subst_congr_term
          intro v _
          cases v with
          | writer y => rfl
          | reader y =>
            cases hl : d.mgu.lookup y with
            | none =>
              have hl' : (ReaderSubst.ofWriterSubst d.mgu).map y = none := by
                rw [ReaderSubst.ofWriterSubst_map]; exact hl
              rw [ReaderSubst.toFun_reader_of_none hl']
              rfl
            | some t =>
              have hl' : (ReaderSubst.ofWriterSubst d.mgu).map y = some t := by
                rw [ReaderSubst.ofWriterSubst_map]; exact hl
              rw [ReaderSubst.toFun_reader_of_some hl']
              have hmem := (d.mgu.lookup_eq_some_iff y t).mp hl
              have hy_dom : y ∈ d.mgu.dom := List.mem_map.mpr ⟨(y, t), hmem, rfl⟩
              have hmapy : r'.subst.map y = some t := by
                rw [d.subst_eq, ReaderSubst.comp_map_of_none (hdom_disj y hy_dom),
                  ReaderSubst.ofWriterSubst_map, hl]
              exact (hθ.1 y t hmapy).1.symm
        rw [hs_eq] at hpair
        exact hpair
      have hatom_mgu : ∀ e : Atom L (GLPVar V), (e.subst d.mgu.toFun).subst θ = e.subst θ := by
        intro e
        rw [Atom.subst_subst]
        exact Atom.subst_congr (fun v _ => hθ_mgu v)
      apply ih hprop_prev hθ_prev
      intro a ha
      have hperm : (d.goal :: listRemoveAt r.goals d.goalIdx).Perm r.goals :=
        listRemoveAt_perm d.goal_mem
      have ha_split : a = d.goal.atom ∨ a ∈ idGoalToGoal (listRemoveAt r.goals d.goalIdx) := by
        have hm := (hperm.map IdAtom.atom).symm.subset ha
        simpa [idGoalToGoal_eq_map] using hm
      rcases ha_split with rfl | ha_rem
      · have hbody_real : ∀ b ∈ c'.body, (b.subst θ).eraseReaders.Realize ρ := by
          intro b hb
          have hzip_mem : b ∈ idGoalToGoal (d.bodyIds.zipWith IdAtom.mk c'.body) := by
            have aux : ∀ (ids : List Id) (bs : Goal L (GLPVar V)),
                ids.length = bs.length → idGoalToGoal (ids.zipWith IdAtom.mk bs) = bs := by
              intro ids
              induction ids with
              | nil =>
                intro bs hlen
                cases bs with
                | nil => rfl
                | cons _ _ => simp at hlen
              | cons id rest ih' =>
                intro bs hlen
                cases bs with
                | nil => simp at hlen
                | cons b0 brest =>
                  simp only [List.length_cons, Nat.succ.injEq] at hlen
                  change b0 :: idGoalToGoal (rest.zipWith IdAtom.mk brest) = b0 :: brest
                  rw [ih' brest hlen]
            rw [aux d.bodyIds c'.body d.bodyIds_len]
            exact hb
          have hb_in_r' : b.subst d.mgu.toFun ∈ idGoalToGoal r'.goals := by
            rw [d.goals_eq, idGoalToGoal_subst, mem_substGoal_iff]
            refine ⟨b, ?_, rfl⟩
            rw [idGoalToGoal_append, List.mem_append]
            exact Or.inr hzip_mem
          have hreal := hgn _ hb_in_r'
          rwa [hatom_mgu b] at hreal
        let val : V → M := fun x => (eraseReadersTerm (θ (.writer (d.rename.onBase x)))).realize ρ
        have hc_form :=
          (modelsProgram_iff M P).mp hM d.clause (List.mem_of_getElem? d.clause_mem) val
        rw [Clause.realize_toFormula] at hc_form
        have hhead_c : d.clause.eraseReaders.head.Realize val := by
          apply hc_form
          intro b0 hb0
          rw [Clause.eraseReaders_body, mem_eraseReadersGoal_iff] at hb0
          rcases hb0 with ⟨b, hb, rfl⟩
          have hb' : b.relabel d.rename.apply ∈ c'.body := by
            rw [Clause.relabel_body, mem_relabelGoal_iff]
            exact ⟨b, hb, rfl⟩
          have hbr := hbody_real _ hb'
          rw [eraseReaders_atom_subst_of_pairEqs hθ] at hbr
          rw [Atom.realize_subst] at hbr
          have hrel_eq : (b.relabel d.rename.apply).eraseReaders =
              b.eraseReaders.relabel d.rename.onBase := by
            rw [Atom.eraseReaders_relabel, Atom.eraseReaders_eq_relabel, Atom.relabel_relabel]
            congr 1
            funext v
            exact d.rename.base_apply v
          rw [hrel_eq, Atom.realize_relabel] at hbr
          exact hbr
        have hhead_c' : (c'.head.subst θ).eraseReaders.Realize ρ := by
          rw [eraseReaders_atom_subst_of_pairEqs hθ, Atom.realize_subst]
          have hrel_eq : c'.head.eraseReaders =
              d.clause.eraseReaders.head.relabel d.rename.onBase := by
            simp only [c', Clause.relabel_head, Clause.eraseReaders_head]
            rw [Atom.eraseReaders_relabel, Atom.eraseReaders_eq_relabel, Atom.relabel_relabel]
            congr 1
            funext v
            exact d.rename.base_apply v
          rw [hrel_eq, Atom.realize_relabel]
          exact hhead_c
        have hgoal_eq_head : d.goal.atom.subst θ = c'.head.subst θ := by
          rw [← hatom_mgu d.goal.atom, ← hatom_mgu c'.head, d.is_mgu.unifies]
        rw [hgoal_eq_head]
        exact hhead_c'
      · have ha_in_r' : a.subst d.mgu.toFun ∈ idGoalToGoal r'.goals := by
          rw [d.goals_eq, idGoalToGoal_subst, mem_substGoal_iff]
          refine ⟨a, ?_, rfl⟩
          rw [idGoalToGoal_append, List.mem_append]
          exact Or.inl ha_rem
        have hreal := hgn _ ha_in_r'
        rwa [hatom_mgu a] at hreal

/-- **Proposition 2.13 (`prop:cglp-deduction`, `main.tex:325-328`)**:
Let `(G₀ :- Gₙ)σₙ⋆` be the outcome of a proper cGLP run `(G₀, σ₀) → ⋯ → (Gₙ, σₙ)` starting from
an SO initial goal `G₀` and admitting pair completion `θ = σₙ⋆`. Then `(G₀ :- Gₙ)σₙ⋆/?` is a
first-order logical consequence of `P/?` (across all model universes). -/
theorem cglp_computation_is_deduction.{m} [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : CGLPRun P g₀ r) (hprop : run.IsProper)
    {θ : GLPVar V → L.Term (GLPVar V)} (hcomp : r.subst.HasPairCompletion θ) :
    LogicalConsequenceUniv.{m} P
      (eraseReadersGoal (substGoal (idGoalToGoal g₀) θ))
      (eraseReadersGoal (substGoal (idGoalToGoal r.goals) θ)) := by
  rw [logicalConsequenceUniv_iff]
  intro M _ hM ρ
  rw [realize_goalClauseFormula]
  intro hgn a ha
  rw [mem_eraseReadersGoal_iff] at ha
  rcases ha with ⟨_, hmem, rfl⟩
  rw [mem_substGoal_iff] at hmem
  rcases hmem with ⟨a₀, ha₀, rfl⟩
  apply cglp_deduction_aux hso run hprop (HasPairCompletion.satisfiesPairEqs hcomp) hM ρ
  · intro b hb
    apply hgn
    exact mem_eraseReadersGoal_iff.mpr ⟨b.subst θ, mem_substGoal_iff.mpr ⟨b, hb, rfl⟩, rfl⟩
  · exact ha₀

end Deduction

end Papers.arxiv_2607_21189
