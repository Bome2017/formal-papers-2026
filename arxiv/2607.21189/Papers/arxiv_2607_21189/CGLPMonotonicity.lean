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

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Basic

/-!
# cGLP Monotonicity (Proposition 2.15)

This module proves Proposition 2.15 (`prop:glp-monotonicity`, `main.tex:337-340`) of Ehud Shapiro,
*GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI* (`arXiv:2607.21189`):
in any proper SO-preserving cGLP run, if unit goal `A` can reduce with clause `C` at step `i`,
then at any later step `j > i`, either an instance of `A` has been reduced before step `j`, or an
instance of `A` can still reduce with `C` at step `j`.

## Main results

- `canReduceWith_subst_reader`: writer-MGU lifting lemma across SO-preserving readers substitutions.
- `CGLPRun.ReducedInstanceBetween`: witness that an instance of a unit goal was reduced in `[i, j)`.
- `cglp_goal_evolution`: goal persistence / reduction dichotomy along proper cGLP runs.
- `cglp_monotonicity`: **Proposition 2.15 (`prop:glp-monotonicity`)**.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section Monotonicity

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

/-- Build a bijection `e : V ≃ V` fixing every element of `keep` and moving every element of
`move` outside `avoid` (assuming `keep` and `move` are disjoint and `V` is infinite). -/
private theorem exists_equiv_fix_and_avoid [Infinite V] (keep move avoid : List V)
    (hdisj : keep.Disjoint move) :
    ∃ e : V ≃ V, (∀ x ∈ keep, e x = x) ∧ (∀ y ∈ move, e y ∉ avoid) := by
  classical
  induction move generalizing avoid with
  | nil => exact ⟨Equiv.refl V, fun _ _ => rfl, by simp⟩
  | cons y rest ih =>
    have hdisj_rest : keep.Disjoint rest :=
      fun x hx hr => hdisj hx (List.mem_cons_of_mem y hr)
    have hy_not_keep : y ∉ keep := fun hk => hdisj hk List.mem_cons_self
    obtain ⟨e₁, hfix₁, havoid₁⟩ := ih (y :: avoid) hdisj_rest
    by_cases hy_avoid : e₁ y ∉ avoid
    · refine ⟨e₁, hfix₁, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hzr
      · exact hy_avoid
      · exact fun h => havoid₁ z hzr (List.mem_cons_of_mem y h)
    · push Not at hy_avoid
      let bad : Finset V :=
        (keep ++ avoid ++ (e₁ y :: rest.map e₁)).toFinset
      obtain ⟨fresh, hfresh⟩ := Infinite.exists_notMem_finset bad
      have hfresh_not_keep : fresh ∉ keep := by
        intro h; exact hfresh (List.mem_toFinset.mpr (by simp [h]))
      have hfresh_not_avoid : fresh ∉ avoid := by
        intro h; exact hfresh (List.mem_toFinset.mpr (by simp [h]))
      have hfresh_not_rest : fresh ∉ rest.map e₁ := by
        intro h; exact hfresh (List.mem_toFinset.mpr (by simp [h]))
      refine ⟨e₁.trans (Equiv.swap (e₁ y) fresh), ?_, ?_⟩
      · intro x hx
        simp only [Equiv.trans_apply, hfix₁ x hx]
        have hx_ne_ey : x ≠ e₁ y := by
          intro hEq
          have : e₁ x = e₁ y := by rw [hfix₁ x hx, hEq]
          exact hy_not_keep (e₁.injective this ▸ hx)
        have hx_ne_fr : x ≠ fresh := fun hEq => hfresh_not_keep (hEq ▸ hx)
        exact Equiv.swap_apply_of_ne_of_ne hx_ne_ey hx_ne_fr
      · intro z hz
        simp only [Equiv.trans_apply]
        by_cases hzy : z = y
        · subst hzy
          rw [Equiv.swap_apply_left]
          exact hfresh_not_avoid
        · rcases List.mem_cons.mp hz with rfl | hzr
          · exact False.elim (hzy rfl)
          · have hz_ne_ey : e₁ z ≠ e₁ y := fun hEq => hzy (e₁.injective hEq)
            have hz_ne_fr : e₁ z ≠ fresh :=
              fun hEq => hfresh_not_rest (List.mem_map.mpr ⟨z, hzr, hEq⟩)
            rw [Equiv.swap_apply_of_ne_of_ne hz_ne_ey hz_ne_fr]
            exact fun h => havoid₁ z hzr (List.mem_cons_of_mem y h)

/-- Lift a bijection `e : V ≃ V` to a `GLPRenaming V`. -/
private def equivToGLPRenaming (e : V ≃ V) : GLPRenaming V :=
  ⟨e, e.injective⟩

/-- Conjugate a `WriterSubst` by a bijection `e : V ≃ V`. -/
private def WriterSubst.relabelEquiv (e : V ≃ V) (σ : WriterSubst L V) : WriterSubst L V where
  bindings := σ.bindings.map (fun p => (e p.1, p.2.relabel (equivToGLPRenaming e).apply))
  not_writer := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨⟨x, t⟩, hxt, rfl⟩
    have hnw := σ.not_writer (x, t) hxt
    cases t with
    | var v =>
      cases v with
      | writer y => simp at hnw
      | reader y => rfl
    | func f ts => rfl
  joint_so := by
    have hflat : ∀ bs : List (V × L.Term (GLPVar V)),
        (bs.map (fun p => (e p.1, p.2.relabel (equivToGLPRenaming e).apply))).flatMap
          (fun p => GLPVar.writer p.1 :: termVars p.2) =
        (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).map
          (equivToGLPRenaming e).apply := by
      intro bs
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, termVars_relabel, ih]
        rfl
    rw [hflat σ.bindings]
    exact σ.joint_so.map (equivToGLPRenaming e).apply_injective

private theorem WriterSubst.toFun_relabelEquiv [DecidableEq V] (e : V ≃ V)
    (σ : WriterSubst L V) (v : GLPVar V) :
    (σ.relabelEquiv e).toFun ((equivToGLPRenaming e).apply v) =
      (σ.toFun v).relabel (equivToGLPRenaming e).apply := by
  cases v with
  | reader x => rfl
  | writer x =>
    cases hl : σ.lookup x with
    | none =>
      have hnot : x ∉ σ.dom := (σ.lookup_eq_none_iff x).mp hl
      have hnot' : e x ∉ (σ.relabelEquiv e).dom := by
        intro hmem
        simp only [relabelEquiv, WriterSubst.dom_mk, List.mem_map] at hmem
        rcases hmem with ⟨_, ⟨⟨y, t⟩, hyt, rfl⟩, hyx⟩
        have hy : y = x := e.injective hyx
        subst hy
        exact hnot (List.mem_map.mpr ⟨(y, t), hyt, rfl⟩)
      change (σ.relabelEquiv e).toFun (.writer (e x)) = _
      rw [WriterSubst.toFun_writer_of_not_mem hnot,
        WriterSubst.toFun_writer_of_not_mem hnot']
      rfl
    | some t =>
      have hmem := (σ.lookup_eq_some_iff x t).mp hl
      have hmem' : (e x, t.relabel (equivToGLPRenaming e).apply) ∈ (σ.relabelEquiv e).bindings :=
        List.mem_map.mpr ⟨(x, t), hmem, rfl⟩
      change (σ.relabelEquiv e).toFun (.writer (e x)) = _
      rw [WriterSubst.toFun_writer_of_mem hmem, WriterSubst.toFun_writer_of_mem hmem']

private theorem term_subst_relabelEquiv [DecidableEq V] (e : V ≃ V) (σ : WriterSubst L V)
    (t : L.Term (GLPVar V)) :
    (t.relabel (equivToGLPRenaming e).apply).subst (σ.relabelEquiv e).toFun =
      (t.subst σ.toFun).relabel (equivToGLPRenaming e).apply := by
  induction t with
  | var v => exact WriterSubst.toFun_relabelEquiv e σ v
  | func f ts ih =>
    simp only [Term.relabel, Term.subst]
    congr 1
    funext i
    exact ih i

private theorem atom_subst_relabelEquiv [DecidableEq V] (e : V ≃ V) (σ : WriterSubst L V)
    (a : Atom L (GLPVar V)) :
    (a.relabel (equivToGLPRenaming e).apply).subst (σ.relabelEquiv e).toFun =
      (a.subst σ.toFun).relabel (equivToGLPRenaming e).apply := by
  cases a with
  | mk n r args =>
    simp only [Atom.relabel_mk, Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and]
    funext i
    exact term_subst_relabelEquiv e σ (args i)

private theorem isWriterMGU_relabelEquiv [DecidableEq V] (e : V ≃ V) {a h : Atom L (GLPVar V)}
    {σ : WriterSubst L V} (hmgu : IsWriterMGU a h σ) :
    IsWriterMGU (a.relabel (equivToGLPRenaming e).apply)
      (h.relabel (equivToGLPRenaming e).apply) (σ.relabelEquiv e) := by
  rw [isWriterMGU_iff]
  constructor
  · rw [atom_subst_relabelEquiv, atom_subst_relabelEquiv, hmgu.unifies]
  · intro τ hτ
    let τ₀ := τ.relabelEquiv e.symm
    have hsymm_cancel : ∀ t : L.Term (GLPVar V),
        (t.relabel (equivToGLPRenaming e).apply).relabel (equivToGLPRenaming e.symm).apply = t := by
      intro t
      rw [Term.relabel_relabel]
      have hid : (equivToGLPRenaming e.symm).apply ∘ (equivToGLPRenaming e).apply = id := by
        funext v; cases v <;> simp [equivToGLPRenaming]
      rw [hid, Term.relabel_id]
    have hsymm_cancel_atom : ∀ x : Atom L (GLPVar V),
        (x.relabel (equivToGLPRenaming e).apply).relabel (equivToGLPRenaming e.symm).apply = x := by
      intro x
      cases x with
      | mk n r args =>
        simp only [Atom.relabel_mk, Atom.mk.injEq, heq_eq_eq, true_and]
        funext i
        exact hsymm_cancel (args i)
    have hτ₀_unif : a.subst τ₀.toFun = h.subst τ₀.toFun := by
      have h1 := congrArg (Atom.relabel (equivToGLPRenaming e.symm).apply) hτ
      rw [← atom_subst_relabelEquiv, ← atom_subst_relabelEquiv,
        hsymm_cancel_atom, hsymm_cancel_atom] at h1
      exact h1
    obtain ⟨θ, hθ⟩ := (moreGeneralWriterSubst_iff _ _).mp (hmgu.most_general hτ₀_unif)
    refine (moreGeneralWriterSubst_iff _ _).mpr ⟨θ.relabelEquiv e, ?_⟩
    intro v
    have hv_eq : v = (equivToGLPRenaming e).apply ((equivToGLPRenaming e.symm).apply v) := by
      cases v <;> simp [equivToGLPRenaming]
    conv_lhs => rw [hv_eq]
    rw [WriterSubst.toFun_relabelEquiv, term_subst_relabelEquiv, hθ,
      WriterSubst.toFun_relabelEquiv, Term.relabel_relabel]
    have hid : (equivToGLPRenaming e).apply ∘ (equivToGLPRenaming e.symm).apply = id := by
      funext w; cases w <;> simp [equivToGLPRenaming]
    rw [hid, Term.relabel_id]

/-- Restrict a `ReaderSubst` to base variables appearing in a list `vs`. -/
private def ReaderSubst.restrictTo [DecidableEq V] (θ : ReaderSubst L V) (vs : List V) :
    ReaderSubst L V where
  map := fun x => if x ∈ vs then θ.map x else none
  not_writer := by
    intro x t h
    by_cases hx : x ∈ vs
    · simp only [hx, ↓reduceIte] at h
      exact θ.not_writer x t h
    · simp only [hx, ↓reduceIte, reduceCtorEq] at h

/-- Witness that `(s₁, s₂)` occur at the same tree position inside `(t₁, t₂)`. -/
private inductive AlignedSubterm {α : Type w}
    (s₁ s₂ : L.Term α) : L.Term α → L.Term α → Prop
  | refl : AlignedSubterm s₁ s₂ s₁ s₂
  | func {n : ℕ} (f : L.Functions n) (ts₁ ts₂ : Fin n → L.Term α) (i : Fin n) :
      AlignedSubterm s₁ s₂ (ts₁ i) (ts₂ i) →
      AlignedSubterm s₁ s₂ (Term.func f ts₁) (Term.func f ts₂)

private theorem AlignedSubterm.sublist_left {α : Type w}
    {s₁ s₂ t₁ t₂ : L.Term α} (h : AlignedSubterm s₁ s₂ t₁ t₂) :
    (termVars s₁).Sublist (termVars t₁) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | func f ts₁ ts₂ i _ ih =>
    simp only [termVars_func]
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange i)
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    exact ih.trans (List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _))

private theorem AlignedSubterm.sublist_right {α : Type w}
    {s₁ s₂ t₁ t₂ : L.Term α} (h : AlignedSubterm s₁ s₂ t₁ t₂) :
    (termVars s₂).Sublist (termVars t₂) := by
  induction h with
  | refl => exact List.Sublist.refl _
  | func f ts₁ ts₂ i _ ih =>
    simp only [termVars_func]
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange i)
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    exact ih.trans (List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _))

private theorem finRange_flatMap_disjoint_of_nodup {α : Type w} {n : ℕ}
    (f : Fin n → List α) (hnd : ((List.finRange n).flatMap f).Nodup)
    {i j : Fin n} (hij : j ≠ i) : (f j).Disjoint (f i) := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange i)
  rw [hsplit, List.flatMap_append, List.flatMap_cons] at hnd
  have hj_mem : j ∈ pre ++ post := by
    have hj := hsplit ▸ List.mem_finRange j
    simp only [List.mem_append, List.mem_cons] at hj ⊢
    rcases hj with h1 | rfl | h2
    · exact Or.inl h1
    · exact False.elim (hij rfl)
    · exact Or.inr h2
  intro x hxj hxi
  rcases List.mem_append.mp hj_mem with hpre | hpost
  · exact (List.nodup_append.mp hnd).2.2 _
      (List.mem_flatMap.mpr ⟨j, hpre, hxj⟩) _ (List.mem_append_left _ hxi) rfl
  · exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 _
      hxi _ (List.mem_flatMap.mpr ⟨j, hpost, hxj⟩) rfl

private theorem AlignedSubterm.subst_eq {α : Type w}
    {s₁ s₂ t₁ t₂ : L.Term α} (h : AlignedSubterm s₁ s₂ t₁ t₂)
    {σ₁ σ₀ : α → L.Term α}
    (heq₁ : t₁.subst σ₁ = t₂.subst σ₁)
    (hnd₁ : (termVars t₁).Nodup) (hnd₂ : (termVars t₂).Nodup)
    (hdisj : (termVars t₁).Disjoint (termVars t₂))
    (hagree : ∀ v, v ∉ termVars s₁ → v ∉ termVars s₂ → σ₀ v = σ₁ v)
    (hs_eq : s₁.subst σ₀ = s₂.subst σ₀) :
    t₁.subst σ₀ = t₂.subst σ₀ := by
  induction h with
  | refl => exact hs_eq
  | func f ts₁ ts₂ i hsub ih =>
    simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at heq₁ ⊢
    funext j
    have heq₁_j : (ts₁ j).subst σ₁ = (ts₂ j).subst σ₁ := congrFun heq₁ j
    by_cases hji : j = i
    · subst hji
      have hsub1 : (termVars (ts₁ j)).Sublist (termVars (Term.func f ts₁)) := by
        simp only [termVars_func]
        obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange j)
        rw [hsplit, List.flatMap_append, List.flatMap_cons]
        exact List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _)
      have hsub2 : (termVars (ts₂ j)).Sublist (termVars (Term.func f ts₂)) := by
        simp only [termVars_func]
        obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange j)
        rw [hsplit, List.flatMap_append, List.flatMap_cons]
        exact List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _)
      exact ih heq₁_j (hnd₁.sublist hsub1) (hnd₂.sublist hsub2)
        (fun x hx1 hx2 => hdisj (hsub1.subset hx1) (hsub2.subset hx2))
    · simp only [termVars_func] at hnd₁ hnd₂ hdisj
      have hdj1 := finRange_flatMap_disjoint_of_nodup (fun k => termVars (ts₁ k)) hnd₁ hji
      have hdj2 := finRange_flatMap_disjoint_of_nodup (fun k => termVars (ts₂ k)) hnd₂ hji
      have h1 : (ts₁ j).subst σ₀ = (ts₁ j).subst σ₁ := by
        apply subst_congr_term
        intro v hv
        apply hagree v
        · intro hs1; exact hdj1 hv (hsub.sublist_left.subset hs1)
        · intro hs2
          exact hdisj (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hv⟩)
            (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hsub.sublist_right.subset hs2⟩)
      have h2 : (ts₂ j).subst σ₀ = (ts₂ j).subst σ₁ := by
        apply subst_congr_term
        intro v hv
        apply hagree v
        · intro hs1
          exact hdisj (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hsub.sublist_left.subset hs1⟩)
            (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hv⟩)
        · intro hs2; exact hdj2 hv (hsub.sublist_right.subset hs2)
      rw [h1, h2, heq₁_j]

private theorem atom_subst_eq_of_aligned {α : Type w}
    {a h : Atom L α} {s₁ s₂ : L.Term α}
    (hrel : a.arity = h.arity)
    (hr : h.rel = hrel ▸ a.rel)
    {i : Fin a.arity} (halign : AlignedSubterm s₁ s₂ (a.args i) (h.args (Fin.cast hrel i)))
    {σ₁ σ₀ : α → L.Term α}
    (heq₁ : a.subst σ₁ = h.subst σ₁)
    (hnd₁ : a.vars.Nodup) (hnd₂ : h.vars.Nodup)
    (hdisj : a.vars.Disjoint h.vars)
    (hagree : ∀ v, v ∉ termVars s₁ → v ∉ termVars s₂ → σ₀ v = σ₁ v)
    (hs_eq : s₁.subst σ₀ = s₂.subst σ₀) :
    a.subst σ₀ = h.subst σ₀ := by
  cases a with
  | mk n₁ r₁ args₁ =>
    cases h with
    | mk n₂ r₂ args₂ =>
      dsimp only at hrel hr halign
      subst hrel
      subst hr
      simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and] at heq₁ ⊢
      funext j
      have heq₁_j : (args₁ j).subst σ₁ = (args₂ j).subst σ₁ := congrFun heq₁ j
      by_cases hji : j = i
      · subst hji
        have hsub1 : (termVars (args₁ j)).Sublist ((List.finRange n₁).flatMap (fun k =>
            termVars (args₁ k))) := by
          obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange j)
          rw [hsplit, List.flatMap_append, List.flatMap_cons]
          exact List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _)
        have hsub2 : (termVars (args₂ j)).Sublist ((List.finRange n₁).flatMap (fun k =>
            termVars (args₂ k))) := by
          obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange j)
          rw [hsplit, List.flatMap_append, List.flatMap_cons]
          exact List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _)
        exact halign.subst_eq heq₁_j (hnd₁.sublist hsub1) (hnd₂.sublist hsub2)
          (fun x hx1 hx2 => hdisj (hsub1.subset hx1) (hsub2.subset hx2)) hagree hs_eq
      · have hdj1 := finRange_flatMap_disjoint_of_nodup (fun k => termVars (args₁ k)) hnd₁ hji
        have hdj2 := finRange_flatMap_disjoint_of_nodup (fun k => termVars (args₂ k)) hnd₂ hji
        have h1 : (args₁ j).subst σ₀ = (args₁ j).subst σ₁ := by
          apply subst_congr_term
          intro v hv
          apply hagree v
          · intro hs1; exact hdj1 hv (halign.sublist_left.subset hs1)
          · intro hs2
            exact hdisj (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hv⟩)
              (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, halign.sublist_right.subset hs2⟩)
        have h2 : (args₂ j).subst σ₀ = (args₂ j).subst σ₁ := by
          apply subst_congr_term
          intro v hv
          apply hagree v
          · intro hs1
            exact hdisj (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
                halign.sublist_left.subset hs1⟩)
              (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hv⟩)
          · intro hs2; exact hdj2 hv (halign.sublist_right.subset hs2)
        rw [h1, h2, heq₁_j]

private theorem atom_arg_vars_sublist {α : Type w} (a : Atom L α) (i : Fin a.arity) :
    (termVars (a.args i)).Sublist a.vars := by
  cases a with
  | mk n r args =>
    simp only [Atom.vars_mk]
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem (List.mem_finRange i)
    rw [hsplit, List.flatMap_append, List.flatMap_cons]
    exact List.sublist_append_left _ _ |>.trans (List.sublist_append_right _ _)

private theorem atom_subst_eq_parts {α : Type w} {a h : Atom L α} {σ : α → L.Term α}
    (heq : a.subst σ = h.subst σ) :
    ∃ (hrel : a.arity = h.arity),
      h.rel = hrel ▸ a.rel ∧
      ∀ i : Fin a.arity, (a.args i).subst σ = (h.args (Fin.cast hrel i)).subst σ := by
  cases a with
  | mk n₁ r₁ args₁ =>
    cases h with
    | mk n₂ r₂ args₂ =>
      have hn : n₁ = n₂ := congrArg Atom.arity heq
      subst hn
      simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and] at heq
      exact ⟨rfl, heq.1.symm, fun i => congrFun heq.2 i⟩

private theorem atom_subst_eq_args {α : Type w} {a h : Atom L α} {σ : α → L.Term α}
    (hrel : a.arity = h.arity) (heq : a.subst σ = h.subst σ) (i : Fin a.arity) :
    (a.args i).subst σ = (h.args (Fin.cast hrel i)).subst σ := by
  cases a with
  | mk n₁ r₁ args₁ =>
    cases h with
    | mk n₂ r₂ args₂ =>
      dsimp only at hrel
      subst hrel
      simp only [Atom.subst_mk, Atom.mk.injEq, heq_eq_eq, true_and] at heq
      exact congrFun heq.2 i

/-- Key monotonicity lifting lemma: if unit goal `a` satisfies SO, `a` can reduce with clause `c`,
and `θ` is any readers substitution such that `a.subst θ.toFun` satisfies SO (with `V` infinite
for fresh clause renaming), then `a.subst θ.toFun` can still reduce with `c`. -/
theorem canReduceWith_subst_reader [DecidableEq V] [Infinite V]
    {a : Atom L (GLPVar V)} {c : Clause L (GLPVar V)}
    (ha_so : a.vars.Nodup) (hc_so : c.SatisfiesSRSW)
    (hred : CanReduceWith a c)
    (θ : ReaderSubst L V) (ha'_so : (a.subst θ.toFun).vars.Nodup) :
    CanReduceWith (a.subst θ.toFun) c := by
  let a' := a.subst θ.toFun
  rcases (canReduceWith_iff a c).mp hred with ⟨b₀, σ₀, hglp⟩
  rcases (glpReduction_iff a c b₀ σ₀).mp hglp with ⟨ρ₀, hapart₀, _, hmgu₀⟩
  let c₀ := c.relabel ρ₀.apply
  let keep := a.vars.map GLPVar.base
  let move := c₀.vars.map GLPVar.base
  let avoid := (a'.vars ++ a.vars).map GLPVar.base
  have hdisj_km : keep.Disjoint move := by
    intro x hxk hxm
    rw [List.mem_map] at hxk hxm
    rcases hxk with ⟨va, hva, rfl⟩
    rcases hxm with ⟨vc, hvc, hEq⟩
    exact (varsApart_iff c₀.vars a.vars).mp hapart₀ vc hvc va hva hEq
  obtain ⟨e, hfix, havoid⟩ := exists_equiv_fix_and_avoid keep move avoid hdisj_km
  let ρ₁ : GLPRenaming V := ⟨e ∘ ρ₀.onBase, e.injective.comp ρ₀.injective⟩
  let c₁ := c.relabel ρ₁.apply
  have hc₁_eq : c₁ = c₀.relabel (equivToGLPRenaming e).apply := by
    cases c with
    | mk hd bd =>
      dsimp only [c₁, c₀]
      simp only [Clause.relabel_mk, Atom.relabel_relabel, relabelGoal_relabelGoal]
      congr 1
      · congr 1; funext v; cases v <;> rfl
      · congr 1; funext v; cases v <;> rfl
  have ha_fix : a.relabel (equivToGLPRenaming e).apply = a := by
    rw [Atom.relabel_eq_subst]
    apply Atom.subst_eq_self_of_not_mem
    intro v hv
    have hx := hfix v.base (List.mem_map.mpr ⟨v, hv, rfl⟩)
    cases v <;>
      simp only [equivToGLPRenaming, GLPRenaming.apply_writer, GLPRenaming.apply_reader,
        GLPVar.base_writer, GLPVar.base_reader] at hx ⊢ <;>
      exact congrArg (Term.var ∘ _) hx
  have hapart₁ : VarsApart c₁.vars a'.vars := by
    rw [varsApart_iff]
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [hc₁_eq, Clause.vars_relabel, List.mem_map] at hv₁
    rcases hv₁ with ⟨w, hw, rfl⟩
    have h1 : e w.base ∉ avoid := havoid w.base (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have h2 : v₂.base ∈ avoid := List.mem_map.mpr ⟨v₂, List.mem_append_left _ hv₂, rfl⟩
    have hbase : ((equivToGLPRenaming e).apply w).base = e w.base := by cases w <;> rfl
    rw [hbase] at hEq
    exact h1 (hEq ▸ h2)
  have hapart₁_a : VarsApart c₁.vars a.vars := by
    rw [varsApart_iff]
    intro v₁ hv₁ v₂ hv₂ hEq
    rw [hc₁_eq, Clause.vars_relabel, List.mem_map] at hv₁
    rcases hv₁ with ⟨w, hw, rfl⟩
    have h1 : e w.base ∉ avoid := havoid w.base (List.mem_map.mpr ⟨w, hw, rfl⟩)
    have h2 : v₂.base ∈ avoid := List.mem_map.mpr ⟨v₂, List.mem_append_right _ hv₂, rfl⟩
    have hbase : ((equivToGLPRenaming e).apply w).base = e w.base := by cases w <;> rfl
    rw [hbase] at hEq
    exact h1 (hEq ▸ h2)
  let σ₁ := σ₀.relabelEquiv e
  have hmgu₁ : IsWriterMGU a c₁.head σ₁ := by
    have := isWriterMGU_relabelEquiv e hmgu₀
    rw [ha_fix] at this
    have hh : c₁.head = c₀.head.relabel (equivToGLPRenaming e).apply := by
      rw [hc₁_eq]; rfl
    rw [hh]
    exact this
  let θ₀ : ReaderSubst L V := θ.restrictTo keep
  have ha'_eq : a' = a.subst θ₀.toFun := by
    apply Atom.subst_congr
    intro v hv
    cases v with
    | writer x => rfl
    | reader x =>
      have hx : x ∈ keep := List.mem_map.mpr ⟨.reader x, hv, rfl⟩
      simp [θ₀, ReaderSubst.restrictTo, ReaderSubst.toFun_reader_eq, hx]
  have hθ₀_fix_c₁ : ∀ v ∈ c₁.vars, θ₀.toFun v = Term.var v := by
    intro v hv
    cases v with
    | writer x => rfl
    | reader x =>
      have hx : x ∉ keep := by
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨va, hva, hEq⟩
        exact (varsApart_iff c₁.vars a.vars).mp hapart₁_a (.reader x) hv va hva hEq.symm
      simp [θ₀, ReaderSubst.restrictTo, ReaderSubst.toFun_reader_eq, hx]
  have hθ₀_fix_term_c₁ : ∀ t : L.Term (GLPVar V), (∀ v ∈ termVars t, v ∈ c₁.vars) →
      t.subst θ₀.toFun = t :=
    fun t ht => subst_eq_self_of_not_mem (fun v hv => hθ₀_fix_c₁ v (ht v hv))
  have hapart_ah₁ : VarsApart a.vars c₁.head.vars := by
    rw [varsApart_iff]
    intro v₁ hv₁ v₂ hv₂ hEq
    exact (varsApart_iff c₁.vars a.vars).mp hapart₁_a v₂
      (List.mem_append_left _ hv₂) v₁ hv₁ hEq.symm
  have hdom₁ : ∀ x ∈ σ₁.dom, GLPVar.writer x ∈ a.vars ∨ GLPVar.writer x ∈ c₁.head.vars :=
    fun x hx => WriterSubst.mem_dom_of_isWriterMGU hmgu₁ hx
  have hc₁_nd : c₁.head.vars.Nodup :=
    (List.nodup_append.mp ((Clause.satisfiesSO_iff c₁).mp (ρ₁.clause_srsw hc_so).so)).1
  let σ'bindings : List (V × L.Term (GLPVar V)) :=
    σ₁.bindings.map (fun p => (p.1, p.2.subst θ₀.toFun))
  have hσ'_so : (σ'bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Nodup := by
    have hflat_aux : ∀ bs : List (V × L.Term (GLPVar V)),
        (bs.map (fun p => (p.1, p.2.subst θ₀.toFun))).flatMap
          (fun p => GLPVar.writer p.1 :: termVars p.2) =
        (bs.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).flatMap
          (fun v => termVars (θ₀.toFun v)) := by
      intro bs
      induction bs with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.flatMap_append,
          ReaderSubst.toFun_writer, termVars_var, List.singleton_append, termVars_subst, ih]
    rw [show σ'bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) =
        (σ₁.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).flatMap
          (fun v => termVars (θ₀.toFun v)) from hflat_aux σ₁.bindings]
    let src := σ₁.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)
    have hsrc_sub : ∀ v ∈ src, v ∈ a.vars ++ c₁.head.vars := by
      intro v hv
      rw [List.mem_flatMap] at hv
      rcases hv with ⟨⟨x, t⟩, hxt, hvp⟩
      have hx_dom : x ∈ σ₁.dom := List.mem_map.mpr ⟨(x, t), hxt, rfl⟩
      rcases List.mem_cons.mp hvp with rfl | hvt
      · exact List.mem_append.mpr (hdom₁ x hx_dom)
      · exact List.mem_append.mpr (WriterSubst.mem_vars_of_unifier_rhs hmgu₁.unifies
          hapart_ah₁ hxt (hdom₁ x hx_dom) hvt)
    have hbig_nd : ((a.vars ++ c₁.head.vars).flatMap (fun v => termVars (θ₀.toFun v))).Nodup := by
      rw [List.flatMap_append]
      have ha_eq : a.vars.flatMap (fun v => termVars (θ₀.toFun v)) = a'.vars := by
        rw [ha'_eq, Atom.vars_subst]
      have hc_eq : c₁.head.vars.flatMap (fun v => termVars (θ₀.toFun v)) = c₁.head.vars := by
        calc
          c₁.head.vars.flatMap (fun v => termVars (θ₀.toFun v))
              = c₁.head.vars.flatMap (fun v => [v]) := by
                apply List.flatMap_congr
                intro v hv
                rw [hθ₀_fix_c₁ v (List.mem_append_left _ hv), termVars_var]
          _ = c₁.head.vars := by simp
      rw [ha_eq, hc_eq, List.nodup_append]
      refine ⟨ha'_so, hc₁_nd, ?_⟩
      intro u hu w hw hEq
      subst hEq
      exact (varsApart_iff c₁.vars a'.vars).mp hapart₁ u (List.mem_append_left _ hw) u hu rfl
    have flatMap_nodup_of_subset : ∀ (l₁ l₂ : List (GLPVar V)) (f : GLPVar V → List (GLPVar V)),
        l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → (l₂.flatMap f).Nodup → (l₁.flatMap f).Nodup := by
      intro l₁ l₂ f hnd₁ hsub hnd₂
      induction l₁ with
      | nil => simp
      | cons x rest ih =>
        rw [List.nodup_cons] at hnd₁
        rw [List.flatMap_cons, List.nodup_append]
        have hx_in : x ∈ l₂ := hsub x List.mem_cons_self
        obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hx_in
        have hnd₂' := hsplit ▸ hnd₂
        rw [List.flatMap_append, List.flatMap_cons] at hnd₂'
        have hfx_nd : (f x).Nodup :=
          (List.nodup_append.mp (List.nodup_append.mp hnd₂').2.1).1
        refine ⟨hfx_nd, ih hnd₁.2 (fun y hy => hsub y (List.mem_cons_of_mem x hy)), ?_⟩
        intro b hb₁ b₂ hb₂ hEq
        subst hEq
        rw [List.mem_flatMap] at hb₂
        rcases hb₂ with ⟨y, hy, hby⟩
        have hyx : y ≠ x := fun h => hnd₁.1 (h ▸ hy)
        have hy_in : y ∈ pre ++ post := by
          have := hsplit ▸ hsub y (List.mem_cons_of_mem x hy)
          simp only [List.mem_append, List.mem_cons] at this ⊢
          rcases this with h1 | rfl | h2
          · exact Or.inl h1
          · exact False.elim (hyx rfl)
          · exact Or.inr h2
        rcases List.mem_append.mp hy_in with hp | hpo
        · exact (List.nodup_append.mp hnd₂').2.2 _ (List.mem_flatMap.mpr ⟨y, hp, hby⟩) _
            (List.mem_append_left _ hb₁) rfl
        · exact (List.nodup_append.mp (List.nodup_append.mp hnd₂').2.1).2.2 _ hb₁ _
            (List.mem_flatMap.mpr ⟨y, hpo, hby⟩) rfl
    exact flatMap_nodup_of_subset src (a.vars ++ c₁.head.vars) _ σ₁.joint_so hsrc_sub hbig_nd
  let σ' : WriterSubst L V :=
    { bindings := σ'bindings
      not_writer := by
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨⟨x, t⟩, hxt, rfl⟩
        exact ReaderSubst.isWriterTerm_subst_reader θ₀ (σ₁.not_writer (x, t) hxt)
      joint_so := hσ'_so }
  have hσ'_dom : σ'.dom = σ₁.dom := by
    rw [WriterSubst.dom_eq_map_fst, WriterSubst.dom_eq_map_fst]
    simp [σ', σ'bindings, List.map_map, Function.comp_def]
  have hσ'_toFun_writer :
      ∀ x : V, σ'.toFun (.writer x) = (σ₁.toFun (.writer x)).subst θ₀.toFun := by
    intro x
    cases hl : σ₁.lookup x with
    | none =>
      have hnot : x ∉ σ₁.dom := (σ₁.lookup_eq_none_iff x).mp hl
      have hnot' : x ∉ σ'.dom := hσ'_dom ▸ hnot
      rw [WriterSubst.toFun_writer_of_not_mem hnot, WriterSubst.toFun_writer_of_not_mem hnot']
      rfl
    | some t =>
      have hmem := (σ₁.lookup_eq_some_iff x t).mp hl
      have hmem' : (x, t.subst θ₀.toFun) ∈ σ'.bindings :=
        List.mem_map.mpr ⟨(x, t), hmem, rfl⟩
      rw [WriterSubst.toFun_writer_of_mem hmem, WriterSubst.toFun_writer_of_mem hmem']
  have hno_dom_in_θ₀ : ∀ r : V, GLPVar.reader r ∈ a.vars →
      ∀ w ∈ σ₁.dom, GLPVar.writer w ∉ termVars (θ₀.toFun (.reader r)) := by
    intro r hr w hw hmem
    rcases hdom₁ w hw with hwA | hwH
    · obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hr
      have hne_wr : GLPVar.writer w ≠ GLPVar.reader r := by simp
      have hvars_a' : a'.vars = a.vars.flatMap (fun v => termVars (θ₀.toFun v)) := by
        rw [ha'_eq, Atom.vars_subst]
      rw [hsplit, List.flatMap_append, List.flatMap_cons] at hvars_a'
      have hw_other : GLPVar.writer w ∈ pre ++ post := by
        have hm := hsplit ▸ hwA
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h1 | hEq | h2
        · exact Or.inl h1
        · exact False.elim (hne_wr hEq)
        · exact Or.inr h2
      have hnd := hvars_a' ▸ ha'_so
      rcases List.mem_append.mp hw_other with hpre | hpost
      · have h1 : GLPVar.writer w ∈ pre.flatMap (fun v => termVars (θ₀.toFun v)) :=
          List.mem_flatMap.mpr ⟨.writer w, hpre, by simp⟩
        exact (List.nodup_append.mp hnd).2.2 _ h1 _ (List.mem_append_left _ hmem) rfl
      · have h2 : GLPVar.writer w ∈ post.flatMap (fun v => termVars (θ₀.toFun v)) :=
          List.mem_flatMap.mpr ⟨.writer w, hpost, by simp⟩
        exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 _ hmem _ h2 rfl
    · have hmem_a' : GLPVar.writer w ∈ a'.vars := by
        rw [ha'_eq, Atom.vars_subst, List.mem_flatMap]
        exact ⟨.reader r, hr, hmem⟩
      exact (varsApart_iff c₁.vars a'.vars).mp hapart₁
        (.writer w) (List.mem_append_left _ hwH) (.writer w) hmem_a' rfl
  have hunif' : a'.subst σ'.toFun = c₁.head.subst σ'.toFun := by
    have ha_lhs : a'.subst σ'.toFun = (a.subst σ₁.toFun).subst θ₀.toFun := by
      rw [ha'_eq, Atom.subst_subst, Atom.subst_subst]
      apply Atom.subst_congr
      intro v hv
      cases v with
      | writer x => simpa [ReaderSubst.toFun_writer] using hσ'_toFun_writer x
      | reader r =>
        rw [WriterSubst.toFun_reader, Term.subst]
        apply subst_eq_self_of_not_mem
        intro u hu
        cases u with
        | reader y => rfl
        | writer w =>
          apply WriterSubst.toFun_writer_of_not_mem
          intro hw
          exact hno_dom_in_θ₀ r hv w (hσ'_dom ▸ hw) hu
    have hh_rhs : c₁.head.subst σ'.toFun = (c₁.head.subst σ₁.toFun).subst θ₀.toFun := by
      rw [Atom.subst_subst]
      apply Atom.subst_congr
      intro v hv
      cases v with
      | writer y => exact hσ'_toFun_writer y
      | reader y =>
        rw [WriterSubst.toFun_reader, WriterSubst.toFun_reader, Term.subst]
        exact (hθ₀_fix_c₁ (.reader y) (List.mem_append_left _ hv)).symm
    rw [ha_lhs, hh_rhs, hmgu₁.unifies]
  obtain ⟨hrel_eq, hr_eq, hargs_σ₁⟩ := atom_subst_eq_parts hmgu₁.unifies
  have isWriterTerm_subst_writer : ∀ (σ : WriterSubst L V) {t : L.Term (GLPVar V)},
      isWriterTerm t = false → isWriterTerm (t.subst σ.toFun) = false := by
    intro σ t hnw
    cases t with
    | var v =>
      cases v with
      | writer x => simp at hnw
      | reader x => rfl
    | func f ts => rfl
  have not_var_writer_of_mem_dom : ∀ {σ δ : WriterSubst L V} {w u : V},
      w ∈ σ.dom → (σ.toFun (.writer w)).subst δ.toFun ≠ Term.var (.writer u) := by
    intro σ δ w u hw hEq
    rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hw
    rcases hw with ⟨⟨y, t⟩, hmem, rfl⟩
    rw [WriterSubst.toFun_writer_of_mem hmem] at hEq
    have hnw := isWriterTerm_subst_writer δ (σ.not_writer (y, t) hmem)
    rw [hEq] at hnw
    simp at hnw
  have no_dom_in_aligned_rhs :
      ∀ (side : Bool) (i : Fin a.arity) (w u : V) (r : L.Term (GLPVar V)),
        (if side then
          AlignedSubterm (Term.var (.writer w)) r (a.args i) (c₁.head.args (Fin.cast hrel_eq i))
        else
          AlignedSubterm r (Term.var (.writer w)) (a.args i) (c₁.head.args (Fin.cast hrel_eq i))) →
        isWriterTerm r = false →
        σ₁.toFun (.writer w) = r.subst σ₁.toFun →
        GLPVar.writer u ∈ termVars r →
        u ∉ σ₁.dom := by
    intro side i w u r halign hnw hwr hu_in hu_dom
    have hsub_arg1 := atom_arg_vars_sublist a i
    have hsub_arg2 := atom_arg_vars_sublist c₁.head (Fin.cast hrel_eq i)
    have ⟨hr_nd, hw_not_r, huw⟩ :
        (termVars r).Nodup ∧ GLPVar.writer w ∉ termVars r ∧ u ≠ w := by
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at halign
      · have hr_sub := halign.sublist_left.trans hsub_arg1
        have hw_mem : GLPVar.writer w ∈ c₁.head.vars :=
          hsub_arg2.subset (halign.sublist_right.subset (by simp [termVars_var]))
        refine ⟨ha_so.sublist hr_sub, ?_, ?_⟩
        · intro hw; exact varsApart_disjoint hapart_ah₁ (hr_sub.subset hw) hw_mem
        · intro hEq; subst hEq; exact varsApart_disjoint hapart_ah₁ (hr_sub.subset hu_in) hw_mem
      · have hr_sub := halign.sublist_right.trans hsub_arg2
        have hw_mem : GLPVar.writer w ∈ a.vars :=
          hsub_arg1.subset (halign.sublist_left.subset (by simp [termVars_var]))
        refine ⟨hc₁_nd.sublist hr_sub, ?_, ?_⟩
        · intro hw; exact varsApart_disjoint hapart_ah₁ hw_mem (hr_sub.subset hw)
        · intro hEq; subst hEq; exact varsApart_disjoint hapart_ah₁ hw_mem (hr_sub.subset hu_in)
    have hw_dom : w ∈ σ₁.dom := by
      by_contra hnot
      rw [WriterSubst.toFun_writer_of_not_mem hnot] at hwr
      have hnw' := isWriterTerm_subst_writer σ₁ hnw
      rw [← hwr] at hnw'
      simp at hnw'
    let σu := σ₁.erase u
    let σuw := σu.erase w
    have hσu_ne : ∀ v : GLPVar V, v ≠ .writer u → σu.toFun v = σ₁.toFun v := by
      intro v hv
      cases v with
      | reader y => rfl
      | writer y =>
        have hyu : y ≠ u := fun hEq => hv (congrArg GLPVar.writer hEq)
        cases hl : σ₁.lookup y with
        | none =>
          rw [WriterSubst.toFun_writer_of_not_mem ((σ₁.lookup_eq_none_iff y).mp hl),
            WriterSubst.toFun_writer_of_not_mem (fun hm =>
              ((σ₁.lookup_eq_none_iff y).mp hl) ((σ₁.erase_dom_mem u y).mp hm).1)]
        | some s =>
          have hys := (σ₁.lookup_eq_some_iff y s).mp hl
          have hys' : (y, s) ∈ σu.bindings := (σ₁.erase_bindings u y s).mpr ⟨hys, hyu⟩
          rw [WriterSubst.toFun_writer_of_mem hys, WriterSubst.toFun_writer_of_mem hys']
    have hσu_u : σu.toFun (.writer u) = Term.var (.writer u) :=
      WriterSubst.toFun_writer_of_not_mem (fun hm => ((σ₁.erase_dom_mem u u).mp hm).2 rfl)
    have hσuw_not_mem : ∀ z : V, z = u ∨ z = w →
        GLPVar.writer z ∉ σuw.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) := by
      intro z hz hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨⟨y, s⟩, hys, hzy⟩
      have hys_u : (y, s) ∈ σu.bindings ∧ y ≠ w := (σu.erase_bindings w y s).mp hys
      have hys₁ : (y, s) ∈ σ₁.bindings ∧ y ≠ u := (σ₁.erase_bindings u y s).mp hys_u.1
      rcases List.mem_cons.mp hzy with hEq | hs
      · have hyz : y = z := GLPVar.writer.inj hEq.symm
        subst hyz
        rcases hz with rfl | rfl
        · exact hys₁.2 rfl
        · exact hys_u.2 rfl
      · rcases hz with rfl | rfl
        · exact WriterSubst.not_mem_rhs_of_mem_dom hu_dom hys₁.1 hs
        · exact WriterSubst.not_mem_rhs_of_mem_dom hw_dom hys₁.1 hs
    obtain ⟨pre, post, hr_split⟩ := List.append_of_mem hu_in
    have hpre_ne : ∀ v ∈ pre, v ≠ .writer u := by
      intro v hv hEq; subst hEq
      exact (List.nodup_append.mp (hr_split ▸ hr_nd)).2.2 _ hv _ List.mem_cons_self rfl
    have hpost_ne : ∀ v ∈ post, v ≠ .writer u := by
      intro v hv hEq; subst hEq
      exact (List.nodup_cons.mp (List.nodup_append.mp (hr_split ▸ hr_nd)).2.1).1 hv
    have hpre_eq : pre.flatMap (fun v => termVars (σu.toFun v)) =
        pre.flatMap (fun v => termVars (σ₁.toFun v)) :=
      List.flatMap_congr (fun v hv => by rw [hσu_ne v (hpre_ne v hv)])
    have hpost_eq : post.flatMap (fun v => termVars (σu.toFun v)) =
        post.flatMap (fun v => termVars (σ₁.toFun v)) :=
      List.flatMap_congr (fun v hv => by rw [hσu_ne v (hpost_ne v hv)])
    have hr_σu_vars : termVars (r.subst σu.toFun) =
        pre.flatMap (fun v => termVars (σ₁.toFun v)) ++
        GLPVar.writer u :: post.flatMap (fun v => termVars (σ₁.toFun v)) := by
      rw [termVars_subst, hr_split, List.flatMap_append, List.flatMap_cons,
        hpre_eq, hpost_eq, hσu_u, termVars_var, List.singleton_append]
    have hr_σ₁_vars : termVars (σ₁.toFun (.writer w)) =
        pre.flatMap (fun v => termVars (σ₁.toFun v)) ++
        termVars (σ₁.toFun (.writer u)) ++ post.flatMap (fun v => termVars (σ₁.toFun v)) := by
      rw [hwr, termVars_subst, hr_split, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    have hwl : (w, σ₁.toFun (.writer w)) ∈ σ₁.bindings := by
      rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hw_dom
      rcases hw_dom with ⟨⟨y, t⟩, hmem, rfl⟩
      rw [WriterSubst.toFun_writer_of_mem hmem]
      exact hmem
    have hσw_vars_nd : (termVars (σ₁.toFun (.writer w))).Nodup := by
      obtain ⟨b₁, b₂, hb_split⟩ := List.append_of_mem hwl
      have hnd := σ₁.joint_so
      rw [hb_split, List.flatMap_append, List.flatMap_cons] at hnd
      exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1).2
    have hσw_disj_σuw :
        (σuw.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).Disjoint
          (termVars (σ₁.toFun (.writer w))) := by
      obtain ⟨b₁, b₂, hb_split⟩ := List.append_of_mem hwl
      have hnd := σ₁.joint_so
      rw [hb_split, List.flatMap_append, List.flatMap_cons] at hnd
      intro x hx_uw hx_w
      rw [List.mem_flatMap] at hx_uw
      rcases hx_uw with ⟨⟨y, s⟩, hys, hxy⟩
      have hys_u := (σu.erase_bindings w y s).mp hys
      have hys₁ := (σ₁.erase_bindings u y s).mp hys_u.1
      have hmem_b12 : (y, s) ∈ b₁ ++ b₂ := by
        have hm := hb_split ▸ hys₁.1
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h1 | hEq | h2
        · exact Or.inl h1
        · exact False.elim (hys_u.2 (Prod.mk.inj hEq).1)
        · exact Or.inr h2
      rcases List.mem_append.mp hmem_b12 with hb1 | hb2
      · exact (List.nodup_append.mp hnd).2.2 _
          (List.mem_flatMap.mpr ⟨(y, s), hb1, hxy⟩) _
          (List.mem_append_left _ (List.mem_cons_of_mem _ hx_w)) rfl
      · exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 _
          (List.mem_cons_of_mem _ hx_w) _ (List.mem_flatMap.mpr ⟨(y, s), hb2, hxy⟩) rfl
    have hsub_prepost : (pre.flatMap (fun v => termVars (σ₁.toFun v)) ++
        post.flatMap (fun v => termVars (σ₁.toFun v))).Sublist
        (termVars (σ₁.toFun (.writer w))) := by
      rw [hr_σ₁_vars, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _) (List.sublist_append_right _ _)
    have hu_not_rhs_w : GLPVar.writer u ∉ termVars (σ₁.toFun (.writer w)) :=
      WriterSubst.not_mem_rhs_of_mem_dom hu_dom hwl
    have hw_not_rhs_w : GLPVar.writer w ∉ termVars (σ₁.toFun (.writer w)) :=
      WriterSubst.not_mem_rhs_of_mem_dom hw_dom hwl
    have hr_σu_nd : (termVars (r.subst σu.toFun)).Nodup := by
      rw [hr_σu_vars]
      have hpp := List.nodup_append.mp (hσw_vars_nd.sublist hsub_prepost)
      rw [List.nodup_append, List.nodup_cons]
      refine ⟨hpp.1, ⟨fun hm => hu_not_rhs_w (hsub_prepost.subset (List.mem_append_right _ hm)),
        hpp.2.1⟩, ?_⟩
      intro x hx1 y hy2 hEq
      subst hEq
      rcases List.mem_cons.mp hy2 with rfl | hy_post
      · exact hu_not_rhs_w (hsub_prepost.subset (List.mem_append_left _ hx1))
      · exact hpp.2.2 _ hx1 _ hy_post rfl
    let σ₀ : WriterSubst L V :=
      { bindings := σuw.bindings ++ [(w, r.subst σu.toFun)]
        not_writer := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact σuw.not_writer p h1
          · rw [List.mem_singleton] at h2; subst h2
            exact isWriterTerm_subst_writer σu hnw
        joint_so := by
          rw [List.flatMap_append, List.flatMap_singleton, List.nodup_append]
          refine ⟨σuw.joint_so, List.nodup_cons.mpr ⟨?_, hr_σu_nd⟩, ?_⟩
          · rw [hr_σu_vars]
            intro hm
            rcases List.mem_append.mp hm with h1 | h2
            · exact hw_not_rhs_w (hsub_prepost.subset (List.mem_append_left _ h1))
            · rcases List.mem_cons.mp h2 with hEq | h3
              · exact huw (GLPVar.writer.inj hEq).symm
              · exact hw_not_rhs_w (hsub_prepost.subset (List.mem_append_right _ h3))
          · intro x hx1 y hy2 hEq
            subst hEq
            rcases List.mem_cons.mp hy2 with rfl | hy_r
            · exact hσuw_not_mem w (Or.inr rfl) hx1
            · rw [hr_σu_vars] at hy_r
              rcases List.mem_append.mp hy_r with h1 | h2
              · exact hσw_disj_σuw hx1 (hsub_prepost.subset (List.mem_append_left _ h1))
              · rcases List.mem_cons.mp h2 with rfl | h3
                · exact hσuw_not_mem u (Or.inl rfl) hx1
                · exact hσw_disj_σuw hx1 (hsub_prepost.subset (List.mem_append_right _ h3)) }
    have hσ₀_u : σ₀.toFun (.writer u) = Term.var (.writer u) := by
      apply WriterSubst.toFun_writer_of_not_mem
      intro hm
      rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hm
      rcases hm with ⟨⟨y, s⟩, hys, rfl⟩
      rcases List.mem_append.mp hys with h1 | h2
      · exact ((σ₁.erase_bindings y y s).mp ((σu.erase_bindings w y s).mp h1).1).2 rfl
      · rw [List.mem_singleton] at h2
        exact huw (Prod.mk.inj h2).1
    have hσ₀_w : σ₀.toFun (.writer w) = r.subst σu.toFun :=
      WriterSubst.toFun_writer_of_mem (List.mem_append_right _ List.mem_cons_self)
    have hσ₀_agree : ∀ v : GLPVar V, v ≠ .writer u → v ≠ .writer w → σ₀.toFun v = σ₁.toFun v := by
      intro v hvu hvw
      cases v with
      | reader y => rfl
      | writer y =>
        have hyu : y ≠ u := fun hEq => hvu (congrArg GLPVar.writer hEq)
        have hyw : y ≠ w := fun hEq => hvw (congrArg GLPVar.writer hEq)
        cases hl : σ₁.lookup y with
        | none =>
          rw [WriterSubst.toFun_writer_of_not_mem ((σ₁.lookup_eq_none_iff y).mp hl)]
          apply WriterSubst.toFun_writer_of_not_mem
          intro hm
          rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hm
          rcases hm with ⟨⟨z, s⟩, hzs, rfl⟩
          rcases List.mem_append.mp hzs with h1 | h2
          · have h1' := ((σ₁.erase_bindings u z s).mp ((σu.erase_bindings w z s).mp h1).1).1
            exact ((σ₁.lookup_eq_none_iff z).mp hl) (List.mem_map.mpr ⟨(z, s), h1', rfl⟩)
          · rw [List.mem_singleton] at h2
            exact hyw (Prod.mk.inj h2).1
        | some s =>
          have hys := (σ₁.lookup_eq_some_iff y s).mp hl
          have hys_uw : (y, s) ∈ σuw.bindings :=
            (σu.erase_bindings w y s).mpr ⟨(σ₁.erase_bindings u y s).mpr ⟨hys, hyu⟩, hyw⟩
          rw [WriterSubst.toFun_writer_of_mem hys,
            WriterSubst.toFun_writer_of_mem (List.mem_append_left _ hys_uw)]
    have hr_σ₀_eq : r.subst σ₀.toFun = r.subst σu.toFun := by
      apply subst_congr_term
      intro v hv
      by_cases hvu : v = .writer u
      · rw [hvu, hσ₀_u, hσu_u]
      · have hvw : v ≠ .writer w := fun hEq => hw_not_r (hEq ▸ hv)
        rw [hσ₀_agree v hvu hvw, hσu_ne v hvu]
    have hunif₀ : a.subst σ₀.toFun = c₁.head.subst σ₀.toFun := by
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at halign
      · exact atom_subst_eq_of_aligned hrel_eq hr_eq halign hmgu₁.unifies ha_so hc₁_nd
          (varsApart_disjoint hapart_ah₁)
          (fun v hv1 hv2 => hσ₀_agree v (fun h => hv1 (h ▸ hu_in))
            (fun h => hv2 (by simp [termVars_var, h])))
          (by rw [hr_σ₀_eq]; simp [Term.subst, hσ₀_w])
      · exact atom_subst_eq_of_aligned hrel_eq hr_eq halign hmgu₁.unifies ha_so hc₁_nd
          (varsApart_disjoint hapart_ah₁)
          (fun v hv1 hv2 => hσ₀_agree v (fun h => hv2 (h ▸ hu_in))
            (fun h => hv1 (by simp [termVars_var, h])))
          (by rw [hr_σ₀_eq]; simp [Term.subst, hσ₀_w])
    obtain ⟨δ, hδ⟩ := (moreGeneralWriterSubst_iff _ _).mp (hmgu₁.most_general hunif₀)
    have hbad := hδ (.writer u)
    rw [hσ₀_u] at hbad
    exact not_var_writer_of_mem_dom hu_dom hbad
  have both_writers_ground_eq :
      ∀ (τ : WriterSubst L V) (_hτ : a'.subst τ.toFun = c₁.head.subst τ.toFun)
        (i : Fin a.arity) (w₁ w₂ : V),
        AlignedSubterm (Term.var (.writer w₁)) (Term.var (.writer w₂))
          (a.args i) (c₁.head.args (Fin.cast hrel_eq i)) →
        σ₁.toFun (.writer w₁) = σ₁.toFun (.writer w₂) →
        τ.toFun (.writer w₁) = τ.toFun (.writer w₂) →
        (σ'.toFun (.writer w₁)).subst τ.toFun = τ.toFun (.writer w₁) ∧
        (σ'.toFun (.writer w₂)).subst τ.toFun = τ.toFun (.writer w₂) := by
    intro τ _ i w₁ w₂ halign hσ₁_eq hτ_eq
    have hsub_arg1 := atom_arg_vars_sublist a i
    have hsub_arg2 := atom_arg_vars_sublist c₁.head (Fin.cast hrel_eq i)
    have hw₁₂ : w₁ ≠ w₂ := by
      intro hEq; subst hEq
      have h1 : GLPVar.writer w₁ ∈ a.vars :=
        hsub_arg1.subset (halign.sublist_left.subset (by simp [termVars_var]))
      have h2 : GLPVar.writer w₁ ∈ c₁.head.vars :=
        hsub_arg2.subset (halign.sublist_right.subset (by simp [termVars_var]))
      exact varsApart_disjoint hapart_ah₁ h1 h2
    have shared_image_ground : ∀ (σ : WriterSubst L V),
        σ.toFun (.writer w₁) = σ.toFun (.writer w₂) →
        ∃ t, (w₁, t) ∈ σ.bindings ∧ (w₂, t) ∈ σ.bindings ∧
          isWriterTerm t = false ∧ termVars t = [] := by
      intro σ hEq
      have hw1_dom : w₁ ∈ σ.dom := by
        by_contra hnot
        rw [WriterSubst.toFun_writer_of_not_mem hnot] at hEq
        cases hl : σ.lookup w₂ with
        | none =>
          rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff w₂).mp hl)] at hEq
          exact hw₁₂ (GLPVar.writer.inj (Term.var.inj hEq))
        | some s =>
          have hmem := (σ.lookup_eq_some_iff w₂ s).mp hl
          rw [WriterSubst.toFun_writer_of_mem hmem] at hEq
          have hnw := σ.not_writer (w₂, s) hmem
          rw [← hEq] at hnw; simp at hnw
      have hw2_dom : w₂ ∈ σ.dom := by
        by_contra hnot
        rw [WriterSubst.toFun_writer_of_not_mem hnot] at hEq
        rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hw1_dom
        rcases hw1_dom with ⟨⟨y, t⟩, hmem, rfl⟩
        rw [WriterSubst.toFun_writer_of_mem hmem] at hEq
        have hnw := σ.not_writer (y, t) hmem
        rw [hEq] at hnw; simp at hnw
      rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hw1_dom hw2_dom
      rcases hw1_dom with ⟨⟨y₁, t₁⟩, hm1, rfl⟩
      rcases hw2_dom with ⟨⟨y₂, t₂⟩, hm2, rfl⟩
      rw [WriterSubst.toFun_writer_of_mem hm1, WriterSubst.toFun_writer_of_mem hm2] at hEq
      subst hEq
      refine ⟨t₁, hm1, hm2, σ.not_writer (y₁, t₁) hm1, ?_⟩
      cases hv : termVars t₁ with
      | nil => rfl
      | cons v vs =>
        exfalso
        have hv_mem : v ∈ termVars t₁ := by rw [hv]; exact List.mem_cons_self
        obtain ⟨b₁, b₂, hb_split⟩ := List.append_of_mem hm1
        have hm2' : (y₂, t₁) ∈ b₁ ++ b₂ := by
          have hm := hb_split ▸ hm2
          simp only [List.mem_append, List.mem_cons] at hm ⊢
          rcases hm with h1 | hE | h2
          · exact Or.inl h1
          · exact False.elim (hw₁₂ (Prod.mk.inj hE).1.symm)
          · exact Or.inr h2
        have hnd := σ.joint_so
        rw [hb_split, List.flatMap_append, List.flatMap_cons] at hnd
        rcases List.mem_append.mp hm2' with hb1 | hb2
        · exact (List.nodup_append.mp hnd).2.2 _
            (List.mem_flatMap.mpr ⟨(y₂, t₁), hb1, List.mem_cons_of_mem _ hv_mem⟩) _
            (List.mem_append_left _ (List.mem_cons_of_mem _ hv_mem)) rfl
        · exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 _
            (List.mem_cons_of_mem _ hv_mem) _
            (List.mem_flatMap.mpr ⟨(y₂, t₁), hb2, List.mem_cons_of_mem _ hv_mem⟩) rfl
    obtain ⟨t, ht1, ht2, _, ht_ground⟩ := shared_image_ground σ₁ hσ₁_eq
    obtain ⟨s, hs1, hs2, hs_nw, hs_ground⟩ := shared_image_ground τ hτ_eq
    let σbase := (σ₁.erase w₁).erase w₂
    have hnot_base : ∀ z : V, z = w₁ ∨ z = w₂ →
        GLPVar.writer z ∉ σbase.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2) := by
      intro z hz hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨⟨y, u⟩, hyu, hzy⟩
      have h1 := ((σ₁.erase w₁).erase_bindings w₂ y u).mp hyu
      have h2 := (σ₁.erase_bindings w₁ y u).mp h1.1
      rcases List.mem_cons.mp hzy with hEq | hu
      · have hyz : y = z := GLPVar.writer.inj hEq.symm
        subst hyz
        rcases hz with rfl | rfl
        · exact h2.2 rfl
        · exact h1.2 rfl
      · rcases hz with rfl | rfl
        · exact WriterSubst.not_mem_rhs_of_mem_dom (List.mem_map.mpr ⟨(z, t), ht1, rfl⟩) h2.1 hu
        · exact WriterSubst.not_mem_rhs_of_mem_dom (List.mem_map.mpr ⟨(z, t), ht2, rfl⟩) h2.1 hu
    let σ₀ : WriterSubst L V :=
      { bindings := σbase.bindings ++ [(w₁, s), (w₂, s)]
        not_writer := by
          intro p hp
          rcases List.mem_append.mp hp with h1 | h2
          · exact σbase.not_writer p h1
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with rfl | rfl <;> exact hs_nw
        joint_so := by
          rw [List.flatMap_append, List.flatMap_cons, List.flatMap_singleton, hs_ground]
          simp only [List.cons_append, List.nil_append, List.nodup_append]
          refine ⟨σbase.joint_so, ?_, ?_⟩
          · simp [hw₁₂]
          · intro x hx1 y hy2 hEq
            subst hEq
            rcases List.mem_cons.mp hy2 with rfl | hy2'
            · exact hnot_base w₁ (Or.inl rfl) hx1
            · rw [List.mem_singleton] at hy2'
              subst hy2'
              exact hnot_base w₂ (Or.inr rfl) hx1 }
    have hσ₀_w1 : σ₀.toFun (.writer w₁) = s :=
      WriterSubst.toFun_writer_of_mem (List.mem_append_right _ List.mem_cons_self)
    have hσ₀_w2 : σ₀.toFun (.writer w₂) = s :=
      WriterSubst.toFun_writer_of_mem
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hσ₀_agree : ∀ v : GLPVar V, v ≠ .writer w₁ → v ≠ .writer w₂ →
        σ₀.toFun v = σ₁.toFun v := by
      intro v hv1 hv2
      cases v with
      | reader y => rfl
      | writer y =>
        have hy1 : y ≠ w₁ := fun h => hv1 (congrArg GLPVar.writer h)
        have hy2 : y ≠ w₂ := fun h => hv2 (congrArg GLPVar.writer h)
        cases hl : σ₁.lookup y with
        | none =>
          rw [WriterSubst.toFun_writer_of_not_mem ((σ₁.lookup_eq_none_iff y).mp hl)]
          apply WriterSubst.toFun_writer_of_not_mem
          intro hm
          rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hm
          rcases hm with ⟨⟨z, u⟩, hzu, rfl⟩
          rcases List.mem_append.mp hzu with h1 | h2
          · have h1' := ((σ₁.erase_bindings w₁ z u).mp
              (((σ₁.erase w₁).erase_bindings w₂ z u).mp h1).1).1
            exact ((σ₁.lookup_eq_none_iff z).mp hl) (List.mem_map.mpr ⟨(z, u), h1', rfl⟩)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with hE | hE
            · exact hy1 (Prod.mk.inj hE).1
            · exact hy2 (Prod.mk.inj hE).1
        | some u =>
          have hyu := (σ₁.lookup_eq_some_iff y u).mp hl
          have hyu' : (y, u) ∈ σbase.bindings :=
            ((σ₁.erase w₁).erase_bindings w₂ y u).mpr
              ⟨(σ₁.erase_bindings w₁ y u).mpr ⟨hyu, hy1⟩, hy2⟩
          rw [WriterSubst.toFun_writer_of_mem hyu,
            WriterSubst.toFun_writer_of_mem (List.mem_append_left _ hyu')]
    have hunif₀ : a.subst σ₀.toFun = c₁.head.subst σ₀.toFun :=
      atom_subst_eq_of_aligned hrel_eq hr_eq halign hmgu₁.unifies ha_so hc₁_nd
        (varsApart_disjoint hapart_ah₁)
        (fun v hv1 hv2 => hσ₀_agree v (fun h => hv1 (by simp [termVars_var, h]))
          (fun h => hv2 (by simp [termVars_var, h])))
        (by simp [Term.subst, hσ₀_w1, hσ₀_w2])
    obtain ⟨δ, hδ⟩ := (moreGeneralWriterSubst_iff _ _).mp (hmgu₁.most_general hunif₀)
    have hts : t = s := by
      have h1 := hδ (.writer w₁)
      rw [WriterSubst.toFun_writer_of_mem ht1, hσ₀_w1] at h1
      have ht_fix : t.subst δ.toFun = t :=
        subst_eq_self_of_not_mem (fun v hv => by rw [ht_ground] at hv; cases hv)
      rw [ht_fix] at h1
      exact h1
    have ht_fix_θ : t.subst θ₀.toFun = t :=
      subst_eq_self_of_not_mem (fun v hv => by rw [ht_ground] at hv; cases hv)
    have ht_fix_τ : t.subst τ.toFun = t :=
      subst_eq_self_of_not_mem (fun v hv => by rw [ht_ground] at hv; cases hv)
    rw [hσ'_toFun_writer, hσ'_toFun_writer, WriterSubst.toFun_writer_of_mem ht1,
      WriterSubst.toFun_writer_of_mem ht2, ht_fix_θ, ht_fix_τ, hts,
      WriterSubst.toFun_writer_of_mem hs1, WriterSubst.toFun_writer_of_mem hs2]
    exact ⟨rfl, rfl⟩
  refine (canReduceWith_iff a' c).mpr ⟨c₁.body, σ', (glpReduction_iff a' c c₁.body σ').mpr
    ⟨ρ₁, hapart₁, rfl, (isWriterMGU_iff a' c₁.head σ').mpr ⟨hunif', ?_⟩⟩⟩
  intro τ hτ
  have hterm_ind :
      ∀ (i : Fin a.arity) (s₁ s₂ : L.Term (GLPVar V)),
        AlignedSubterm s₁ s₂ (a.args i) (c₁.head.args (Fin.cast hrel_eq i)) →
        s₁.subst σ₁.toFun = s₂.subst σ₁.toFun →
        (s₁.subst θ₀.toFun).subst τ.toFun = s₂.subst τ.toFun →
        ∀ x ∈ σ₁.dom, GLPVar.writer x ∈ termVars s₁ ∨ GLPVar.writer x ∈ termVars s₂ →
          (σ'.toFun (.writer x)).subst τ.toFun = τ.toFun (.writer x) := by
    intro i s₁
    induction s₁ with
    | var v₁ =>
      intro s₂ halign hσ₁_eq hτ_eq x hx_dom hx_in
      cases v₁ with
      | reader r₁ =>
        cases s₂ with
        | func f ts => simp [Term.subst] at hσ₁_eq
        | var v₂ =>
          cases v₂ with
          | reader r₂ =>
            simp only [Term.subst, WriterSubst.toFun_reader, Term.var.injEq,
              GLPVar.reader.injEq] at hσ₁_eq
            subst hσ₁_eq
            have h1 : GLPVar.reader r₁ ∈ a.vars :=
              (atom_arg_vars_sublist a i).subset
                (halign.sublist_left.subset (by simp [termVars_var]))
            have h2 : GLPVar.reader r₁ ∈ c₁.head.vars :=
              (atom_arg_vars_sublist c₁.head (Fin.cast hrel_eq i)).subset
                (halign.sublist_right.subset (by simp [termVars_var]))
            exact False.elim (varsApart_disjoint hapart_ah₁ h1 h2)
          | writer w₂ =>
            have hxw : x = w₂ := by
              rcases hx_in with h1 | h2
              · simp [termVars_var] at h1
              · simp only [termVars_var, List.mem_singleton, GLPVar.writer.injEq] at h2
                exact h2
            subst hxw
            simp only [Term.subst, WriterSubst.toFun_reader] at hσ₁_eq
            rw [hσ'_toFun_writer, ← hσ₁_eq]
            simpa [Term.subst] using hτ_eq
      | writer w₁ =>
        cases s₂ with
        | var v₂ =>
          cases v₂ with
          | writer w₂ =>
            have hpair := both_writers_ground_eq τ hτ i w₁ w₂ halign hσ₁_eq
              (by simpa [Term.subst, ReaderSubst.toFun_writer] using hτ_eq)
            rcases hx_in with h1 | h2
            · simp only [termVars_var, List.mem_singleton, GLPVar.writer.injEq] at h1
              subst h1; exact hpair.1
            · simp only [termVars_var, List.mem_singleton, GLPVar.writer.injEq] at h2
              subst h2; exact hpair.2
          | reader r₂ =>
            have hxw : x = w₁ := by
              rcases hx_in with h1 | h2
              · simp only [termVars_var, List.mem_singleton, GLPVar.writer.injEq] at h1; exact h1
              · simp [termVars_var] at h2
            subst hxw
            simp only [Term.subst, WriterSubst.toFun_reader] at hσ₁_eq
            rw [hσ'_toFun_writer, hσ₁_eq]
            have hr₂_c₁ : GLPVar.reader r₂ ∈ c₁.vars :=
              List.mem_append_left _
                ((atom_arg_vars_sublist c₁.head (Fin.cast hrel_eq i)).subset
                  (halign.sublist_right.subset (by simp [termVars_var])))
            rw [Term.subst, hθ₀_fix_c₁ (.reader r₂) hr₂_c₁]
            simpa [Term.subst, ReaderSubst.toFun_writer] using hτ_eq.symm
        | func f ts₂ =>
          simp only [Term.subst] at hσ₁_eq
          have hno := no_dom_in_aligned_rhs true i w₁ x (Term.func f ts₂) halign rfl hσ₁_eq
          have hxw : x = w₁ := by
            rcases hx_in with h1 | h2
            · simp only [termVars_var, List.mem_singleton, GLPVar.writer.injEq] at h1; exact h1
            · exact False.elim (hno h2 hx_dom)
          subst hxw
          have hfix_s₂ : (Term.func f ts₂).subst σ₁.toFun = Term.func f ts₂ := by
            apply subst_eq_self_of_not_mem
            intro v hv
            cases v with
            | reader _ => rfl
            | writer u =>
              apply WriterSubst.toFun_writer_of_not_mem
              exact no_dom_in_aligned_rhs true i x u (Term.func f ts₂) halign rfl hσ₁_eq hv
          have hθ₀_s₂ : (Term.func f ts₂).subst θ₀.toFun = Term.func f ts₂ :=
            hθ₀_fix_term_c₁ _ (fun v hv =>
              List.mem_append_left _
                ((atom_arg_vars_sublist c₁.head (Fin.cast hrel_eq i)).subset
                  (halign.sublist_right.subset hv)))
          rw [hσ'_toFun_writer, hσ₁_eq]
          change ((Term.func f ts₂).subst σ₁.toFun |>.subst θ₀.toFun).subst τ.toFun = _
          rw [hfix_s₂, hθ₀_s₂]
          simpa [Term.subst, ReaderSubst.toFun_writer] using hτ_eq.symm
    | func f ts₁ ih =>
      intro s₂ halign hσ₁_eq hτ_eq x hx_dom hx_in
      cases s₂ with
      | var v₂ =>
        cases v₂ with
        | reader r₂ => simp [Term.subst] at hσ₁_eq
        | writer w₂ =>
          simp only [Term.subst] at hσ₁_eq
          have hno := no_dom_in_aligned_rhs false i w₂ x (Term.func f ts₁) halign rfl hσ₁_eq.symm
          have hxw : x = w₂ := by
            rcases hx_in with h1 | h2
            · exact False.elim (hno h1 hx_dom)
            · simp only [termVars_var, List.mem_singleton, GLPVar.writer.injEq] at h2; exact h2
          subst hxw
          have hfix_s₁ : (Term.func f ts₁).subst σ₁.toFun = Term.func f ts₁ := by
            apply subst_eq_self_of_not_mem
            intro v hv
            cases v with
            | reader _ => rfl
            | writer u =>
              apply WriterSubst.toFun_writer_of_not_mem
              exact no_dom_in_aligned_rhs false i x u (Term.func f ts₁) halign rfl hσ₁_eq.symm hv
          rw [hσ'_toFun_writer, ← hσ₁_eq]
          change ((Term.func f ts₁).subst σ₁.toFun |>.subst θ₀.toFun).subst τ.toFun = _
          rw [hfix_s₁]
          simpa [Term.subst] using hτ_eq
      | func g ts₂ =>
        simp only [Term.subst, Term.func.injEq] at hσ₁_eq
        rcases hσ₁_eq with ⟨rfl, hfg, hts_eq⟩
        have hfg' : f = g := eq_of_heq hfg
        subst hfg'
        have hts_eq' : (fun k => (ts₁ k).subst σ₁.toFun) = fun k => (ts₂ k).subst σ₁.toFun :=
          eq_of_heq hts_eq
        simp only [Term.subst, Term.func.injEq, heq_eq_eq, true_and] at hτ_eq
        have align_child : ∀ {m : ℕ} (fn : L.Functions m) (us₁ us₂ : Fin m → L.Term (GLPVar V))
            {t₁ t₂ : L.Term (GLPVar V)},
            AlignedSubterm (Term.func fn us₁) (Term.func fn us₂) t₁ t₂ →
            ∀ k : Fin m, AlignedSubterm (us₁ k) (us₂ k) t₁ t₂ := by
          intro m fn us₁ us₂ t₁ t₂ hal k
          induction hal with
          | refl => exact AlignedSubterm.func fn us₁ us₂ k AlignedSubterm.refl
          | func fn' vs₁ vs₂ idx _ ih_a =>
            exact AlignedSubterm.func fn' vs₁ vs₂ idx ih_a
        rcases hx_in with h1 | h2
        · rw [termVars_func, List.mem_flatMap] at h1
          rcases h1 with ⟨k, _, hxk⟩
          exact ih k (ts₂ k) (align_child f ts₁ ts₂ halign k) (congrFun hts_eq' k)
            (congrFun hτ_eq k) x hx_dom (Or.inl hxk)
        · rw [termVars_func, List.mem_flatMap] at h2
          rcases h2 with ⟨k, _, hxk⟩
          exact ih k (ts₂ k) (align_child f ts₁ ts₂ halign k) (congrFun hts_eq' k)
            (congrFun hτ_eq k) x hx_dom (Or.inr hxk)
  let γ : WriterSubst L V := τ.filterDom (fun x => decide (x ∉ σ'.dom))
  refine (moreGeneralWriterSubst_iff σ' τ).mpr ⟨γ, ?_⟩
  have hγ_of_not_mem : ∀ y : V, y ∉ σ'.dom → γ.toFun (.writer y) = τ.toFun (.writer y) := by
    intro y hy
    cases hl : τ.lookup y with
    | none =>
      rw [WriterSubst.toFun_writer_of_not_mem ((τ.lookup_eq_none_iff y).mp hl)]
      apply WriterSubst.toFun_writer_of_not_mem
      intro hm
      rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hm
      rcases hm with ⟨⟨z, u⟩, hzu, rfl⟩
      exact ((τ.lookup_eq_none_iff z).mp hl)
        (List.mem_map.mpr ⟨(z, u), ((τ.filterDom_bindings _ z u).mp hzu).1, rfl⟩)
    | some u =>
      have hyu := (τ.lookup_eq_some_iff y u).mp hl
      have hyu' : (y, u) ∈ γ.bindings := (τ.filterDom_bindings _ y u).mpr ⟨hyu, by simp [hy]⟩
      rw [WriterSubst.toFun_writer_of_mem hyu, WriterSubst.toFun_writer_of_mem hyu']
  intro v
  cases v with
  | reader r => rfl
  | writer x =>
    by_cases hx_dom : x ∈ σ'.dom
    · have hx_dom₁ : x ∈ σ₁.dom := hσ'_dom ▸ hx_dom
      have hagree_rhs : (σ'.toFun (.writer x)).subst γ.toFun =
          (σ'.toFun (.writer x)).subst τ.toFun := by
        apply subst_congr_term
        intro u hu
        cases u with
        | reader r => rfl
        | writer y =>
          apply hγ_of_not_mem y
          intro hy_dom
          rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hx_dom
          rcases hx_dom with ⟨⟨z, t⟩, hzt, rfl⟩
          rw [WriterSubst.toFun_writer_of_mem hzt] at hu
          exact WriterSubst.not_mem_rhs_of_mem_dom hy_dom hzt hu
      rw [hagree_rhs]
      have hargs_τ : ∀ i : Fin a.arity,
          ((a.args i).subst θ₀.toFun).subst τ.toFun =
            (c₁.head.args (Fin.cast hrel_eq i)).subst τ.toFun := by
        have hτ_eq' : (a.subst θ₀.toFun).subst τ.toFun = c₁.head.subst τ.toFun := ha'_eq ▸ hτ
        intro i
        exact atom_subst_eq_args (a := a.subst θ₀.toFun) (h := c₁.head) hrel_eq hτ_eq' i
      rcases hdom₁ x hx_dom₁ with hxA | hxH
      · rw [Atom.mem_vars] at hxA
        rcases hxA with ⟨i, hxi⟩
        exact hterm_ind i (a.args i) (c₁.head.args (Fin.cast hrel_eq i))
          AlignedSubterm.refl (hargs_σ₁ i) (hargs_τ i) x hx_dom₁ (Or.inl hxi)
      · rw [Atom.mem_vars] at hxH
        rcases hxH with ⟨i', hxi'⟩
        let i : Fin a.arity := Fin.cast hrel_eq.symm i'
        have hi_cast : Fin.cast hrel_eq i = i' := by ext; rfl
        exact hterm_ind i (a.args i) (c₁.head.args (Fin.cast hrel_eq i))
          AlignedSubterm.refl (hargs_σ₁ i) (hargs_τ i) x hx_dom₁ (Or.inr (hi_cast.symm ▸ hxi'))
    · rw [WriterSubst.toFun_writer_of_not_mem hx_dom, Term.subst, hγ_of_not_mem x hx_dom]

/-- Predicate expressing that some Reduce step `k` with `i ≤ k < j` along a cGLP run reduced
a readers-substitution instance of unit goal `g` (carrying the same goal identity `g.id`). -/
def CGLPRun.ReducedInstanceBetween [DecidableEq V] {P : GLPProgram L V} {g₀ : IdGoal L V Id}
    {r : Resolvent L V Id} :
    CGLPRun P g₀ r → ℕ → ℕ → IdAtom L V Id → Prop
  | .nil, _, _, _ => False
  | .snoc prev (.reduce d), i, j, g =>
    prev.ReducedInstanceBetween i j g ∨
      (i ≤ prev.length ∧ prev.length < j ∧
        ∃ θ : ReaderSubst L V,
          d.goal.id = g.id ∧ d.goal.atom = g.atom.subst θ.toFun)
  | .snoc prev (.comm _), i, j, g =>
    prev.ReducedInstanceBetween i j g

private theorem CGLPRun.reducedInstanceBetween_mono [DecidableEq V] {P : GLPProgram L V}
    {g₀ : IdGoal L V Id} {r : Resolvent L V Id} {run : CGLPRun P g₀ r} {i j j' : ℕ}
    {g : IdAtom L V Id} (h : run.ReducedInstanceBetween i j g) (hjj : j ≤ j') :
    run.ReducedInstanceBetween i j' g := by
  induction run with
  | nil => exact h
  | snoc prev step ih =>
    cases step with
    | comm _ => exact ih h
    | reduce d =>
      rcases h with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl (ih h1)
      · exact Or.inr ⟨h1, Nat.lt_of_lt_of_le h2 hjj, h3⟩

/-- Goal evolution along a proper SO-preserving cGLP run: any unit goal `g` present at step `i`
has either had a readers-substitution instance reduced before step `j ≥ i`, or persists at step `j`
as a readers-substitution instance `⟨g.id, g.atom.subst θ.toFun⟩`. -/
theorem cglp_goal_evolution [DecidableEq V] {P : GLPProgram L V} {g₀ : IdGoal L V Id}
    {r : Resolvent L V Id} (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : CGLPRun P g₀ r) (hprop : run.IsProper)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ run.length)
    (g : IdAtom L V Id) (hg : g ∈ (run.resolventAt i (Nat.le_trans hij hj)).goals) :
    run.ReducedInstanceBetween i j g ∨
      ∃ θ : ReaderSubst L V,
        (⟨g.id, g.atom.subst θ.toFun⟩ : IdAtom L V Id) ∈ (run.resolventAt j hj).goals := by
  induction run generalizing j with
  | nil =>
    right
    refine ⟨ReaderSubst.empty, ?_⟩
    simpa [CGLPRun.resolventAt_nil, ReaderSubst.toFun_empty] using hg
  | @snoc ra rb prev step ih =>
    have hprop_prev : prev.IsProper := by
      cases step with
      | reduce d => exact ((CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop).1
      | comm d => exact (CGLPRun.isProper_snoc_comm_iff prev d).mp hprop
    by_cases hj_le : j ≤ prev.length
    · have hi_le : i ≤ prev.length := Nat.le_trans hij hj_le
      rw [CGLPRun.resolventAt_snoc_of_le prev step hi_le] at hg
      rw [CGLPRun.resolventAt_snoc_of_le prev step hj_le]
      rcases ih hprop_prev j hij hj_le hg with hred | hstay
      · left
        cases step with
        | reduce _ => exact Or.inl hred
        | comm _ => exact hred
      · exact Or.inr hstay
    · have hj_eq : j = prev.length + 1 := by
        simp only [CGLPRun.length_snoc] at hj
        omega
      subst hj_eq
      by_cases hi_le : i ≤ prev.length
      · rw [CGLPRun.resolventAt_snoc_of_le prev step hi_le] at hg
        rw [CGLPRun.resolventAt_snoc_of_gt prev step (by omega)]
        rcases ih hprop_prev prev.length hi_le (Nat.le_refl _) hg with hred | ⟨θ, hstay⟩
        · left
          have hred' := CGLPRun.reducedInstanceBetween_mono hred (Nat.le_add_right _ 1)
          cases step with
          | reduce _ => exact Or.inl hred'
          | comm _ => exact hred'
        · rw [CGLPRun.resolventAt_length] at hstay
          cases step with
          | comm d =>
            right
            let θc : ReaderSubst L V :=
              ReaderSubst.single d.var d.term (ra.subst.not_writer d.var d.term d.mem_subst)
            refine ⟨θ.comp θc, ?_⟩
            rw [d.goals_eq]
            have hmem : (⟨g.id, (g.atom.subst θ.toFun).subst θc.toFun⟩ : IdAtom L V Id) ∈
                substIdGoal ra.goals θc.toFun :=
              List.mem_map.mpr ⟨⟨g.id, g.atom.subst θ.toFun⟩, hstay, rfl⟩
            have heq : (g.atom.subst θ.toFun).subst θc.toFun = g.atom.subst (θ.comp θc).toFun := by
              rw [Atom.subst_subst]
              apply Atom.subst_congr
              intro v _
              exact (ReaderSubst.toFun_comp θ θc v).symm
            rwa [heq] at hmem
          | reduce d =>
            have hperm := listRemoveAt_perm d.goal_mem
            have hmem_split : (⟨g.id, g.atom.subst θ.toFun⟩ : IdAtom L V Id) ∈
                d.goal :: listRemoveAt ra.goals d.goalIdx := hperm.symm.subset hstay
            rcases List.mem_cons.mp hmem_split with hEq | hrem
            · left
              exact Or.inr ⟨hi_le, Nat.lt_succ_self _, θ, by rw [← hEq], by rw [← hEq]⟩
            · right
              refine ⟨θ, ?_⟩
              obtain ⟨_, hapart_used, _⟩ := (CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop
              obtain ⟨live, _, _, hjoint_nd, _, _, hvu, _, _, _⟩ :=
                cglp_resource_inv hso prev hprop_prev
              let c' := d.clause.relabel d.rename.apply
              have hdom_mgu : ∀ x ∈ d.mgu.dom,
                  GLPVar.writer x ∈ d.goal.atom.vars ∨ GLPVar.writer x ∈ c'.head.vars :=
                fun x hx => WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx
              have hperm_vars := idGoalVars_removeAt_perm d.goal_mem
              have hnd_split := (hperm_vars.symm.nodup_iff).mp (List.nodup_append.mp hjoint_nd).1
              have hfix : (g.atom.subst θ.toFun).subst d.mgu.toFun = g.atom.subst θ.toFun := by
                apply Atom.subst_eq_self_of_not_mem
                intro v hv
                cases v with
                | reader _ => rfl
                | writer y =>
                  apply WriterSubst.toFun_writer_of_not_mem
                  intro hy_dom
                  have hv_rem : GLPVar.writer y ∈ idGoalVars (listRemoveAt ra.goals d.goalIdx) :=
                    List.mem_flatMap.mpr ⟨g.atom.subst θ.toFun,
                      List.mem_map.mpr ⟨⟨g.id, g.atom.subst θ.toFun⟩, hrem, rfl⟩, hv⟩
                  rcases hdom_mgu y hy_dom with hyA | hyH
                  · exact (List.nodup_append.mp hnd_split).2.2 _ hyA _ hv_rem rfl
                  · obtain ⟨u', hu', hub⟩ := hvu (.writer y)
                      (List.mem_append_left _ (hperm_vars.subset (List.mem_append_right _ hv_rem)))
                    exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                      (.writer y) (List.mem_append_left _ hyH) u' hu' hub.symm
              rw [d.goals_eq]
              have hmem_app : (⟨g.id, g.atom.subst θ.toFun⟩ : IdAtom L V Id) ∈
                  listRemoveAt ra.goals d.goalIdx ++
                    d.bodyIds.zipWith IdAtom.mk c'.body := List.mem_append_left _ hrem
              have hmapped : (⟨g.id, (g.atom.subst θ.toFun).subst d.mgu.toFun⟩ : IdAtom L V Id) ∈
                  substIdGoal (listRemoveAt ra.goals d.goalIdx ++
                    d.bodyIds.zipWith IdAtom.mk c'.body) d.mgu.toFun :=
                List.mem_map.mpr ⟨⟨g.id, g.atom.subst θ.toFun⟩, hmem_app, rfl⟩
              rwa [hfix] at hmapped
      · have hi_eq : i = prev.length + 1 := by omega
        subst hi_eq
        right
        refine ⟨ReaderSubst.empty, ?_⟩
        simpa [ReaderSubst.toFun_empty] using hg

/-- **Proposition 2.15 (`prop:glp-monotonicity`, `main.tex:337-340`)**:
In any proper SO-preserving cGLP run (with infinite variable supply `V`), if unit goal `g` at
step `i` can reduce with an SRSW clause `c`, then at every later step `j > i`, either a
readers-substitution instance of `g` has been reduced before step `j`, or a readers-substitution
instance of `g` is still present at step `j` and can still reduce with `c`. -/
theorem cglp_monotonicity [DecidableEq V] [Infinite V] {P : GLPProgram L V} {g₀ : IdGoal L V Id}
    {r : Resolvent L V Id} (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : CGLPRun P g₀ r) (hprop : run.IsProper)
    {c : Clause L (GLPVar V)} (hc : c.SatisfiesSRSW)
    {i j : ℕ} (hij : i < j) (hj : j ≤ run.length)
    {g : IdAtom L V Id} (hg : g ∈ (run.resolventAt i (Nat.le_trans (Nat.le_of_lt hij) hj)).goals)
    (hcan : CanReduceWith g.atom c) :
    run.ReducedInstanceBetween i j g ∨
      ∃ θ : ReaderSubst L V,
        (⟨g.id, g.atom.subst θ.toFun⟩ : IdAtom L V Id) ∈ (run.resolventAt j hj).goals ∧
        CanReduceWith (g.atom.subst θ.toFun) c := by
  have hi : i ≤ run.length := Nat.le_trans (Nat.le_of_lt hij) hj
  rcases cglp_goal_evolution hso run hprop i j (Nat.le_of_lt hij) hj g hg with hred | ⟨θ, hstay⟩
  · exact Or.inl hred
  · right
    refine ⟨θ, hstay, ?_⟩
    have atom_nodup_of_goal_so : ∀ {gs : IdGoal L V Id} {a : IdAtom L V Id},
        GoalSatisfiesSO (idGoalToGoal gs) → a ∈ gs → a.atom.vars.Nodup := by
      intro gs a hgs ha
      have hnd := (goalSatisfiesSO_iff (idGoalToGoal gs)).mp hgs
      have ha_mem : a.atom ∈ idGoalToGoal gs := List.mem_map.mpr ⟨a, ha, rfl⟩
      obtain ⟨pre, post, hsplit⟩ := List.append_of_mem ha_mem
      rw [goalVars_eq_flatMap, hsplit, List.flatMap_append, List.flatMap_cons] at hnd
      exact (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
    have hg_nd : g.atom.vars.Nodup :=
      atom_nodup_of_goal_so (cglp_so_preservation hso run hprop i hi) hg
    have hg'_nd : (g.atom.subst θ.toFun).vars.Nodup :=
      atom_nodup_of_goal_so (cglp_so_preservation hso run hprop j hj) hstay
    exact canReduceWith_subst_reader hg_nd hc hcan θ hg'_nd

end Monotonicity

end Papers.arxiv_2607_21189
