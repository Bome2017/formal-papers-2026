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


public import Papers.arxiv_2607_21189.CGLPDefs

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.Basic

/-!
# Concurrent GLP (cGLP) Linear Resource Invariant and SO Preservation

This module proves **Proposition 2.14 (`prop:so-preservation`, `main.tex:332-335`)** of Ehud
Shapiro, *GLP: A Grassroots, Multiagent, Concurrent, Logic Programming Language for AI*
(`arXiv:2607.21189`): every goal occurring along a proper cGLP run starting from an SO initial
goal satisfies the Single-Occurrence (SO) invariant.

## Main definitions

- `CGLPResourceInv`: linear resource invariant tracking live reader assignments across cGLP runs.

## Main results

- `cglp_resource_inv`: inductive preservation of `CGLPResourceInv` along proper cGLP runs.
- `cglp_so_preservation`: **Proposition 2.14 (`prop:so-preservation`)**.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder Language

universe u v w z

/-! ### Linear Resource Invariant and SO Preservation (Proposition 2.14, `prop:so-preservation`) -/

section SOPreservation

variable {L : Language.{u, v}} {V : Type w} {Id : Type z}

/-- Helper: variables of `listRemoveAt g idx` plus `a.vars` is a permutation of `idGoalVars g`. -/
theorem idGoalVars_removeAt_perm {g : IdGoal L V Id} {idx : ℕ} {a : IdAtom L V Id}
    (h : g[idx]? = some a) :
    (a.atom.vars ++ idGoalVars (listRemoveAt g idx)).Perm (idGoalVars g) := by
  have hperm : (a :: listRemoveAt g idx).Perm g := listRemoveAt_perm h
  have hmap : (a.atom :: idGoalToGoal (listRemoveAt g idx)).Perm (idGoalToGoal g) :=
    hperm.map IdAtom.atom
  have hflat : ∀ {l₁ l₂ : List (Atom L (GLPVar V))}, l₁.Perm l₂ →
      (l₁.flatMap Atom.vars).Perm (l₂.flatMap Atom.vars) := by
    intro l₁ l₂ hp
    induction hp with
    | nil => exact List.Perm.refl _
    | cons x _ ih => exact List.Perm.append_left x.vars ih
    | swap x y l =>
      simp only [List.flatMap_cons, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa [idGoalVars_eq_goalVars, goalVars_eq_flatMap] using hflat hmap

/-- Helper: `idGoalVars` of `bodyIds.zipWith IdAtom.mk bs` equals `goalVars bs` when lengths
match. -/
theorem idGoalVars_zipWith {ids : List Id} {bs : Goal L (GLPVar V)}
    (hlen : ids.length = bs.length) :
    idGoalVars (ids.zipWith IdAtom.mk bs) = goalVars bs := by
  induction ids generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons id rest ih =>
    cases bs with
    | nil => simp at hlen
    | cons b brest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      change b.vars ++ idGoalVars (rest.zipWith IdAtom.mk brest) = b.vars ++ goalVars brest
      rw [ih hlen]

/-- Helper: `idGoalIds` of `bodyIds.zipWith IdAtom.mk bs` equals `bodyIds` when lengths match. -/
theorem idGoalIds_zipWith {ids : List Id} {bs : Goal L (GLPVar V)}
    (hlen : ids.length = bs.length) :
    idGoalIds (ids.zipWith IdAtom.mk bs) = ids := by
  induction ids generalizing bs with
  | nil => rfl
  | cons id rest ih =>
    cases bs with
    | nil => simp at hlen
    | cons b brest =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      change id :: idGoalIds (rest.zipWith IdAtom.mk brest) = id :: rest
      rw [ih hlen]

/-- Helper: `listRemoveAt` produces a sublist of the original list. -/
theorem listRemoveAt_sublist {α : Type*} (l : List α) (k : ℕ) :
    (listRemoveAt l k).Sublist l := by
  induction l generalizing k with
  | nil => simp
  | cons hd tl ih =>
    cases k with
    | zero => exact List.sublist_cons_self _ _
    | succ n => exact List.Sublist.cons_cons _ (ih n)

variable [DecidableEq V]

/-- Helper: replacing a single reader `x?` occurring in `t` with `s` replaces every occurrence
of `x?` in `termVars t` by `termVars s`. For a `Nodup` list containing `x?`, removing `x?`
and inserting `termVars s` preserves `Nodup` if `termVars s` is `Nodup` and disjoint. -/
private theorem nodup_flatMap_single_reader {vs : List (GLPVar V)} {x : V}
    {s : L.Term (GLPVar V)} (hnot : isWriterTerm s = false)
    (hnd : (vs ++ termVars s).Nodup) :
    (vs.flatMap (fun v => termVars ((ReaderSubst.single x s hnot).toFun v))).Nodup := by
  induction vs with
  | nil => simp
  | cons v rest ih =>
    rw [List.cons_append, List.nodup_cons] at hnd
    have hrest := ih hnd.2
    rw [List.flatMap_cons, List.nodup_append]
    have hnot_rest : v ∉ rest := fun hm => hnd.1 (List.mem_append_left _ hm)
    have hnot_s : v ∉ termVars s := fun hm => hnd.1 (List.mem_append_right _ hm)
    cases v with
    | writer y =>
      refine ⟨by simp, hrest, ?_⟩
      intro a ha b hb heq
      simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at ha
      subst ha; subst heq
      rw [List.mem_flatMap] at hb
      rcases hb with ⟨w, hw, hmem⟩
      cases w with
      | writer z =>
        simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hmem
        cases hmem
        exact hnot_rest hw
      | reader z =>
        by_cases hzx : z = x
        · subst hzx
          rw [ReaderSubst.toFun_single_reader_self] at hmem
          exact hnot_s hmem
        · rw [ReaderSubst.toFun_single_reader_of_ne hzx, termVars_var, List.mem_singleton] at hmem
          cases hmem
    | reader y =>
      by_cases hyx : y = x
      · subst hyx
        rw [ReaderSubst.toFun_single_reader_self]
        have hnd_app := List.nodup_append.mp hnd.2
        refine ⟨hnd_app.2.1, hrest, ?_⟩
        intro a ha b hb heq
        subst heq
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨w, hw, haw⟩
        cases w with
        | writer z =>
          simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at haw
          subst haw
          exact hnd_app.2.2 _ hw _ ha rfl
        | reader z =>
          have hzy : z ≠ y := fun hEq => hnot_rest (hEq ▸ hw)
          rw [ReaderSubst.toFun_single_reader_of_ne hzy, termVars_var, List.mem_singleton] at haw
          subst haw
          exact hnd_app.2.2 _ hw _ ha rfl
      · rw [ReaderSubst.toFun_single_reader_of_ne hyx, termVars_var]
        refine ⟨List.nodup_singleton _, hrest, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at ha
        subst ha; subst heq
        rw [List.mem_flatMap] at hb
        rcases hb with ⟨w, hw, haw⟩
        cases w with
        | writer z =>
          simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at haw
          cases haw
        | reader z =>
          by_cases hzx : z = x
          · subst hzx
            rw [ReaderSubst.toFun_single_reader_self] at haw
            exact hnot_s haw
          · rw [ReaderSubst.toFun_single_reader_of_ne hzx, termVars_var, List.mem_singleton] at haw
            cases haw
            exact hnot_rest hw

/-- Helper: substituting a reader substitution `τ` (from a `WriterSubst`) whose bindings are
disjoint from `vs` except for readers consumed inside `vs`, preserving `Nodup` across `vs`
plus remaining unconsumed RHSs. -/
private theorem nodup_apply_readerSubst_list
    (vs : List (GLPVar V)) (bs : List (V × L.Term (GLPVar V)))
    (τ : ReaderSubst L V)
    (hbs_nodup : (bs.map Prod.fst).Nodup)
    (hτ_mem : ∀ x t, (x, t) ∈ bs → τ.map x = some t)
    (hτ_none : ∀ x, x ∉ bs.map Prod.fst → τ.map x = none)
    (hnd : (vs ++ bs.flatMap (fun p => termVars p.2)).Nodup) :
    (vs.flatMap (fun v => termVars (τ.toFun v)) ++
      (bs.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
        (fun p => termVars p.2)).Nodup := by
  -- Prove by induction on `bs`, applying one binding at a time or via direct element tracking!
  -- Actually, proving by induction on `vs` is even easier!
  induction bs generalizing vs τ with
  | nil =>
    have hfun : ∀ v, τ.toFun v = Term.var v := by
      intro v
      cases v with
      | writer x => rfl
      | reader x =>
        rw [ReaderSubst.toFun_reader_of_none (hτ_none x (by simp))]
    simpa [hfun] using hnd
  | cons hd tl ih =>
    rcases hd with ⟨x, s⟩
    rw [List.map_cons, List.nodup_cons] at hbs_nodup
    have hnotx : x ∉ tl.map Prod.fst := hbs_nodup.1
    have hs_nw : isWriterTerm s = false :=
      τ.not_writer x s (hτ_mem x s List.mem_cons_self)
    -- Split `τ` into `single x s` followed by `τ' = τ.erase x`?
    -- Better: observe that `x?` appears at most once in `vs` (since `vs` is Nodup)!
    -- Define `τ₁` on `tl` only (`τ.erase x`).
    let τ₁ : ReaderSubst L V := τ.erase x
    have hτ₁_mem : ∀ y t, (y, t) ∈ tl → τ₁.map y = some t := by
      intro y t hmem
      have hyx : y ≠ x := fun hEq => hnotx (hEq ▸ List.mem_map.mpr ⟨(y, t), hmem, rfl⟩)
      rw [ReaderSubst.erase_map_of_ne τ hyx]
      exact hτ_mem y t (List.mem_cons_of_mem _ hmem)
    have hτ₁_none : ∀ y, y ∉ tl.map Prod.fst → τ₁.map y = none := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        exact ReaderSubst.erase_map_self τ y
      · rw [ReaderSubst.erase_map_of_ne τ hyx]
        apply hτ_none y
        simp [hyx, hy]
    -- Check whether `GLPVar.reader x ∈ vs`
    by_cases hxvs : GLPVar.reader x ∈ vs
    · -- `x?` occurs once in `vs`, so `τ` replaces `x?` by `s` (without touching `s` with `τ₁`!).
      -- Wait: `τ.toFun (.reader x) = s`, whereas `vs.flatMap (τ₁)` leaves `x?` as `x?`!
      -- Compare `vs.flatMap (termVars ∘ τ.toFun)` with
      -- `(vs.flatMap (termVars ∘ τ₁.toFun))` replacing `x?` by `termVars s`!
      have hnd_tl : (vs ++ tl.flatMap (fun p => termVars p.2)).Nodup := by
        rw [List.flatMap_cons] at hnd
        exact hnd.sublist (List.Sublist.append (List.Sublist.refl vs)
          (List.sublist_append_right _ _))
      have hih := ih vs τ₁ hbs_nodup.2 hτ₁_mem hτ₁_none hnd_tl
      -- Furthermore `termVars s` is Nodup and disjoint from `vs` and `tl.flatMap ...`
      rw [List.flatMap_cons] at hnd
      have hperm_hnd : ((vs ++ tl.flatMap (fun p => termVars p.2)) ++ termVars s).Nodup := by
        have hp : (vs ++ (termVars s ++ tl.flatMap (fun p => termVars p.2))).Perm
            ((vs ++ tl.flatMap (fun p => termVars p.2)) ++ termVars s) := by
          rw [List.append_assoc]
          exact List.Perm.append_left vs (List.perm_append_comm)
        exact (hp.nodup_iff).mp hnd
      -- Show `vs.flatMap (termVars ∘ τ.toFun) ++ filtered_tl` is a permutation of replacing
      -- `x?` in `vs.flatMap (termVars ∘ τ₁.toFun) ++ filtered_tl` by `termVars s`!
      have hfilt : ((x, s) :: tl).filter (fun p => decide (GLPVar.reader p.1 ∉ vs)) =
          tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs)) := by
        simp [hxvs]
      rw [hfilt]
      -- Notice every variable in `vs.flatMap (termVars ∘ τ₁.toFun) ++ filtered_tl` is in
      -- `vs ++ tl.flatMap ...`, hence disjoint from `termVars s`!
      have hdisj_s : (vs.flatMap (fun v => termVars (τ₁.toFun v)) ++
          (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
            (fun p => termVars p.2)).Disjoint (termVars s) := by
        intro v hv₁ hv₂
        have hnd_app := List.nodup_append.mp hperm_hnd
        have hv_mem : v ∈ vs ++ tl.flatMap (fun p => termVars p.2) := by
          rcases List.mem_append.mp hv₁ with h1 | h2
          · rw [List.mem_flatMap] at h1
            rcases h1 with ⟨w, hw, hvw⟩
            cases w with
            | writer z =>
              simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
              subst hvw; exact List.mem_append_left _ hw
            | reader z =>
              cases hl : τ₁.map z with
              | none =>
                rw [ReaderSubst.toFun_reader_of_none hl, termVars_var, List.mem_singleton] at hvw
                subst hvw; exact List.mem_append_left _ hw
              | some t =>
                rw [ReaderSubst.toFun_reader_of_some hl] at hvw
                have hz_mem : z ∈ tl.map Prod.fst := by
                  by_contra hnot
                  rw [hτ₁_none z hnot] at hl
                  cases hl
                rw [List.mem_map] at hz_mem
                rcases hz_mem with ⟨⟨z', t'⟩, ht'mem, rfl⟩
                have htEq : t' = t := by
                  have h1 := hτ₁_mem z' t' ht'mem
                  rw [hl] at h1
                  exact (Option.some.inj h1).symm
                subst htEq
                exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(z', t'), ht'mem, hvw⟩)
          · rw [List.mem_flatMap] at h2
            rcases h2 with ⟨p, hp, hvp⟩
            exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨p, List.mem_of_mem_filter hp, hvp⟩)
        exact hnd_app.2.2 _ hv_mem _ hv₂ rfl
      -- Now relate `vs.flatMap (termVars ∘ τ.toFun)` to `vs.flatMap (termVars ∘ τ₁.toFun)`!
      -- Since `x?` occurs ONCE in `vs`, split `vs = pre ++ [x?] ++ post`.
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem hxvs
      have hvs_nd : (pre ++ GLPVar.reader x :: post).Nodup :=
        (List.nodup_append.mp hnd).1
      have hx_not_pre : GLPVar.reader x ∉ pre := by
        intro hmem
        have := List.nodup_append.mp hvs_nd
        exact this.2.2 _ hmem _ List.mem_cons_self rfl
      have hx_not_post : GLPVar.reader x ∉ post := by
        have := (List.nodup_append.mp hvs_nd).2.1
        exact (List.nodup_cons.mp this).1
      have hagree : ∀ l : List (GLPVar V), GLPVar.reader x ∉ l →
          l.flatMap (fun v => termVars (τ.toFun v)) =
          l.flatMap (fun v => termVars (τ₁.toFun v)) := by
        intro l hl
        apply List.flatMap_congr
        intro w hw
        cases w with
        | writer z => rfl
        | reader z =>
          have hzx : z ≠ x := fun hEq => hl (hEq ▸ hw)
          rw [ReaderSubst.toFun_erase_reader_of_ne τ hzx]
      have hτx : τ.toFun (.reader x) = s :=
        ReaderSubst.toFun_reader_of_some (hτ_mem x s List.mem_cons_self)
      have hτ₁x : τ₁.toFun (.reader x) = Term.var (.reader x) :=
        ReaderSubst.toFun_erase_reader_self τ x
      simp only [List.flatMap_append, List.flatMap_cons, hagree pre hx_not_pre,
        hagree post hx_not_post, hτx] at hih hdisj_s ⊢
      simp only [hτ₁x, termVars_var, List.singleton_append] at hih hdisj_s
      have hsub_ih : (pre.flatMap (fun v => termVars (τ₁.toFun v)) ++
          post.flatMap (fun v => termVars (τ₁.toFun v)) ++
          (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ pre ++ GLPVar.reader x :: post))).flatMap
            (fun p => termVars p.2)).Nodup := by
        refine hih.sublist ?_
        simp only [List.append_assoc]
        exact List.Sublist.append (List.Sublist.refl _)
          (List.Sublist.cons _ (List.Sublist.refl _))
      have hnd_s : (termVars s).Nodup := (List.nodup_append.mp hperm_hnd).2.1
      have hperm_goal : (pre.flatMap (fun v => termVars (τ₁.toFun v)) ++
          (termVars s ++ post.flatMap (fun v => termVars (τ₁.toFun v))) ++
          (tl.filter (fun p => decide (GLPVar.reader p.1 ∉
            pre ++ GLPVar.reader x :: post))).flatMap
            (fun p => termVars p.2)).Perm
          ((pre.flatMap (fun v => termVars (τ₁.toFun v)) ++
            post.flatMap (fun v => termVars (τ₁.toFun v)) ++
            (tl.filter (fun p => decide (GLPVar.reader p.1 ∉
              pre ++ GLPVar.reader x :: post))).flatMap
              (fun p => termVars p.2)) ++ termVars s) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left
        exact List.Perm.trans List.perm_append_comm
          (by simp only [List.append_assoc]; exact List.Perm.refl _)
      rw [hperm_goal.nodup_iff, List.nodup_append]
      refine ⟨hsub_ih, hnd_s, ?_⟩
      intro a ha b hb heq
      subst heq
      apply hdisj_s _ hb
      simp only [List.mem_append] at ha ⊢
      rcases ha with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (List.mem_cons_of_mem _ h2))
      · exact Or.inr h3
    · -- `x? ∉ vs`, so `τ` and `τ₁` agree on ALL of `vs`, and `(x, s)` stays in the filtered list!
      have hfilt : ((x, s) :: tl).filter (fun p => decide (GLPVar.reader p.1 ∉ vs)) =
          (x, s) :: tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs)) := by
        simp [hxvs]
      rw [hfilt, List.flatMap_cons]
      have hagree : vs.flatMap (fun v => termVars (τ.toFun v)) =
          vs.flatMap (fun v => termVars (τ₁.toFun v)) := by
        apply List.flatMap_congr
        intro w hw
        cases w with
        | writer z => rfl
        | reader z =>
          have hzx : z ≠ x := fun hEq => hxvs (hEq ▸ hw)
          rw [ReaderSubst.toFun_erase_reader_of_ne τ hzx]
      rw [hagree]
      rw [List.flatMap_cons] at hnd
      have hnd_tl : (vs ++ tl.flatMap (fun p => termVars p.2)).Nodup :=
        hnd.sublist (List.Sublist.append (List.Sublist.refl vs) (List.sublist_append_right _ _))
      have hih := ih vs τ₁ hbs_nodup.2 hτ₁_mem hτ₁_none hnd_tl
      have hperm_hnd : ((vs ++ tl.flatMap (fun p => termVars p.2)) ++ termVars s).Nodup := by
        have hp : (vs ++ (termVars s ++ tl.flatMap (fun p => termVars p.2))).Perm
            ((vs ++ tl.flatMap (fun p => termVars p.2)) ++ termVars s) := by
          rw [List.append_assoc]
          exact List.Perm.append_left vs List.perm_append_comm
        exact (hp.nodup_iff).mp hnd
      have hnd_s : (termVars s).Nodup := (List.nodup_append.mp hperm_hnd).2.1
      have hdisj_s : (vs.flatMap (fun v => termVars (τ₁.toFun v)) ++
          (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
            (fun p => termVars p.2)).Disjoint (termVars s) := by
        intro v hv₁ hv₂
        have hnd_app := List.nodup_append.mp hperm_hnd
        have hv_mem : v ∈ vs ++ tl.flatMap (fun p => termVars p.2) := by
          rcases List.mem_append.mp hv₁ with h1 | h2
          · rw [List.mem_flatMap] at h1
            rcases h1 with ⟨w, hw, hvw⟩
            cases w with
            | writer z =>
              simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
              subst hvw; exact List.mem_append_left _ hw
            | reader z =>
              cases hl : τ₁.map z with
              | none =>
                rw [ReaderSubst.toFun_reader_of_none hl, termVars_var, List.mem_singleton] at hvw
                subst hvw; exact List.mem_append_left _ hw
              | some t =>
                rw [ReaderSubst.toFun_reader_of_some hl] at hvw
                have hz_mem : z ∈ tl.map Prod.fst := by
                  by_contra hnot
                  rw [hτ₁_none z hnot] at hl
                  cases hl
                rw [List.mem_map] at hz_mem
                rcases hz_mem with ⟨⟨z', t'⟩, ht'mem, rfl⟩
                have htEq : t' = t := by
                  have h1 := hτ₁_mem z' t' ht'mem
                  rw [hl] at h1
                  exact (Option.some.inj h1).symm
                subst htEq
                exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(z', t'), ht'mem, hvw⟩)
          · rw [List.mem_flatMap] at h2
            rcases h2 with ⟨p, hp, hvp⟩
            exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨p, List.mem_of_mem_filter hp, hvp⟩)
        exact hnd_app.2.2 _ hv_mem _ hv₂ rfl
      have hperm_goal : (vs.flatMap (fun v => termVars (τ₁.toFun v)) ++
          (termVars s ++ (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
            (fun p => termVars p.2))).Perm
          ((vs.flatMap (fun v => termVars (τ₁.toFun v)) ++
            (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
              (fun p => termVars p.2)) ++ termVars s) := by
        rw [← List.append_assoc]
        have hp : (vs.flatMap (fun v => termVars (τ₁.toFun v)) ++ termVars s ++
            (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
              (fun p => termVars p.2)).Perm
            (vs.flatMap (fun v => termVars (τ₁.toFun v)) ++
              (tl.filter (fun p => decide (GLPVar.reader p.1 ∉ vs))).flatMap
                (fun p => termVars p.2) ++ termVars s) := by
          simp only [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm
        exact hp
      rw [hperm_goal.nodup_iff, List.nodup_append]
      exact ⟨hih, hnd_s, fun a ha b hb heq => hdisj_s (heq ▸ ha) hb⟩

/-- The linear resource invariant maintained along every proper cGLP run starting from an SO
initial goal: tracks a duplicate-free list `live` of unconsumed `(X, T)` assignments in `r.subst`
whose RHSs together with `r.goals` are jointly `Nodup`, contain no already-assigned writer,
and cover every bound reader still reachable from `r.goals`. -/
structure CGLPResourceInv {L : Language.{u, v}} {V : Type w} {Id : Type z}
    (r : Resolvent L V Id) (usedVars : List (GLPVar V)) (usedIds : List Id) : Prop where
  /-- List of currently live (unconsumed) reader assignments `(X, T)`. -/
  exists_live : ∃ live : List (V × L.Term (GLPVar V)),
    (live.map Prod.fst).Nodup ∧
    (∀ x t, (x, t) ∈ live → r.subst.map x = some t) ∧
    (idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2)).Nodup ∧
    (∀ x t, r.subst.map x = some t →
      (GLPVar.reader x ∈ idGoalVars r.goals ∨
       ∃ p ∈ live, GLPVar.reader x ∈ termVars p.2) → (x, t) ∈ live) ∧
    (∀ x t, r.subst.map x = some t →
      GLPVar.writer x ∉ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2)) ∧
    (∀ v ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2),
      ∃ u ∈ usedVars, u.base = v.base) ∧
    (∀ x t, r.subst.map x = some t → ∃ u ∈ usedVars, u.base = x) ∧
    (idGoalIds r.goals).Nodup ∧
    (∀ gid ∈ idGoalIds r.goals, gid ∈ usedIds)

/-- Inductive preservation of `CGLPResourceInv` along any proper cGLP run. -/
theorem cglp_resource_inv {P : GLPProgram L V} {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : CGLPRun P g₀ r) (hprop : run.IsProper) :
    CGLPResourceInv r run.usedVars run.usedIds := by
  induction run with
  | nil =>
    refine ⟨⟨[], by simp, by simp, ?_, by simp,
      by simp, ?_, by simp, (CGLPRun.isProper_nil_iff).mp hprop, fun _ h => h⟩⟩
    · simpa [idGoalVars_eq_goalVars] using (goalSatisfiesSO_iff _).mp hso
    · intro v hv
      simp only [List.flatMap_nil, List.append_nil] at hv
      exact ⟨v, hv, rfl⟩
  | @snoc r r' prev step ih =>
    cases step with
    | comm d =>
      obtain ⟨live, hdom_nd, hlive_sub, hjoint_nd, hcov, hno_writer, hvars_used, hsubst_used,
        hids_nd, hids_used⟩ := ih ((CGLPRun.isProper_snoc_comm_iff prev d).mp hprop)
      have hx_in_goals : GLPVar.reader d.var ∈ idGoalVars r.goals := by
        have hperm := idGoalVars_removeAt_perm d.goal_mem
        exact hperm.subset (List.mem_append_left _ d.mem_goal)
      have hx_live : (d.var, d.term) ∈ live :=
        hcov d.var d.term d.mem_subst (Or.inl hx_in_goals)
      obtain ⟨preL, postL, rfl⟩ := List.append_of_mem hx_live
      let live' := preL ++ postL
      have hdom_nd' : (live'.map Prod.fst).Nodup := by
        simp only [live', List.map_append] at hdom_nd ⊢
        simp only [List.map_cons] at hdom_nd
        exact hdom_nd.sublist (List.Sublist.append (List.Sublist.refl _)
          (List.Sublist.cons _ (List.Sublist.refl _)))
      have hlive'_sub : ∀ x t, (x, t) ∈ live' → r'.subst.map x = some t := by
        intro x t hmem
        rw [d.subst_eq]
        apply hlive_sub x t
        rcases List.mem_append.mp hmem with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      have hperm_split : (idGoalVars r.goals ++
          (preL ++ (d.var, d.term) :: postL).flatMap (fun p => termVars p.2)).Perm
          ((idGoalVars r.goals ++ live'.flatMap (fun p => termVars p.2)) ++ termVars d.term) := by
        simp only [live', List.flatMap_append, List.flatMap_cons, List.append_assoc]
        apply List.Perm.append_left
        apply List.Perm.append_left
        exact List.perm_append_comm
      have hjoint_split : ((idGoalVars r.goals ++ live'.flatMap (fun p => termVars p.2)) ++
          termVars d.term).Nodup := (hperm_split.nodup_iff).mp hjoint_nd
      have hx_not_rest : GLPVar.reader d.var ∉ live'.flatMap (fun p => termVars p.2) := by
        have h1 := List.nodup_append.mp hjoint_split
        have h2 := List.nodup_append.mp h1.1
        intro hm
        exact h2.2.2 _ hx_in_goals _ hm rfl
      have hx_not_term : GLPVar.reader d.var ∉ termVars d.term := by
        have h1 := List.nodup_append.mp hjoint_split
        intro hm
        exact h1.2.2 _ (List.mem_append_left _ hx_in_goals) _ hm rfl
      let sng := ReaderSubst.single d.var d.term (r.subst.not_writer d.var d.term d.mem_subst)
      have hgoals'_vars : idGoalVars r'.goals =
          (idGoalVars r.goals).flatMap (fun v => termVars (sng.toFun v)) := by
        rw [d.goals_eq, idGoalVars_subst]
      have hlive'_unchanged : live'.flatMap (fun p => termVars p.2) =
          (live'.flatMap (fun p => termVars p.2)).flatMap (fun v => termVars (sng.toFun v)) := by
        symm
        calc
          (live'.flatMap (fun p => termVars p.2)).flatMap (fun v => termVars (sng.toFun v))
              = (live'.flatMap (fun p => termVars p.2)).flatMap (fun v => [v]) := by
                apply List.flatMap_congr
                intro v hv
                cases v with
                | writer y => rfl
                | reader y =>
                  have hyx : y ≠ d.var := fun hEq => hx_not_rest (hEq ▸ hv)
                  simp [sng, ReaderSubst.toFun_single_reader_of_ne hyx]
          _ = live'.flatMap (fun p => termVars p.2) := by simp
      have hjoint'_nd : (idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2)).Nodup := by
        rw [hgoals'_vars, hlive'_unchanged, ← List.flatMap_append]
        exact nodup_flatMap_single_reader (r.subst.not_writer d.var d.term d.mem_subst) hjoint_split
      have hgoals'_mem : ∀ v ∈ idGoalVars r'.goals,
          (v ∈ idGoalVars r.goals ∧ v ≠ GLPVar.reader d.var) ∨ v ∈ termVars d.term := by
        intro v hv
        rw [hgoals'_vars, List.mem_flatMap] at hv
        rcases hv with ⟨w, hw, hvw⟩
        cases w with
        | writer y =>
          simp only [sng, ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
          subst hvw
          exact Or.inl ⟨hw, by simp⟩
        | reader y =>
          by_cases hyx : y = d.var
          · subst hyx
            simp only [sng, ReaderSubst.toFun_single_reader_self] at hvw
            exact Or.inr hvw
          · simp only [sng, ReaderSubst.toFun_single_reader_of_ne hyx,
              termVars_var, List.mem_singleton] at hvw
            subst hvw
            exact Or.inl ⟨hw, fun hEq => hyx (GLPVar.reader.inj hEq)⟩
      have hsub_old : ∀ v ∈ idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2),
          v ∈ idGoalVars r.goals ++
            (preL ++ (d.var, d.term) :: postL).flatMap (fun p => termVars p.2) := by
        intro v hv
        apply hperm_split.symm.subset
        rcases List.mem_append.mp hv with h1 | h2
        · rcases hgoals'_mem v h1 with ⟨hg, _⟩ | hterm
          · exact List.mem_append_left _ (List.mem_append_left _ hg)
          · exact List.mem_append_right _ hterm
        · exact List.mem_append_left _ (List.mem_append_right _ h2)
      refine ⟨⟨live', hdom_nd', hlive'_sub, hjoint'_nd, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro x t hmap hocc
        rw [d.subst_eq] at hmap
        have hxne : x ≠ d.var := by
          intro hEq
          subst hEq
          rcases hocc with h1 | ⟨p, hp, h2⟩
          · rcases hgoals'_mem _ h1 with ⟨_, hne⟩ | hterm
            · exact hne rfl
            · exact hx_not_term hterm
          · exact hx_not_rest (List.mem_flatMap.mpr ⟨p, hp, h2⟩)
        have hmem_old : (x, t) ∈ preL ++ (d.var, d.term) :: postL := by
          apply hcov x t hmap
          rcases hocc with h1 | ⟨p, hp, h2⟩
          · rcases hgoals'_mem _ h1 with ⟨hg, _⟩ | hterm
            · exact Or.inl hg
            · exact Or.inr ⟨(d.var, d.term), hx_live, hterm⟩
          · refine Or.inr ⟨p, ?_, h2⟩
            rcases List.mem_append.mp hp with hp1 | hp2
            · exact List.mem_append_left _ hp1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp2)
        rcases List.mem_append.mp hmem_old with h1 | h2
        · exact List.mem_append_left _ h1
        · rcases List.mem_cons.mp h2 with hEq | h2'
          · exact False.elim (hxne (Prod.mk.inj hEq).1)
          · exact List.mem_append_right _ h2'
      · intro x t hmap hmem
        rw [d.subst_eq] at hmap
        exact hno_writer x t hmap (hsub_old _ hmem)
      · intro v hv
        exact hvars_used v (hsub_old v hv)
      · intro x t hmap
        rw [d.subst_eq] at hmap
        exact hsubst_used x t hmap
      · rw [d.goals_eq, idGoalIds_subst]
        exact hids_nd
      · intro gid hgid
        rw [d.goals_eq, idGoalIds_subst] at hgid
        exact hids_used gid hgid
    | reduce d =>
      rcases (CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop with
        ⟨hprop_prev, hapart_used, hids_disj⟩
      obtain ⟨live, hdom_nd, hlive_sub, hjoint_nd, hcov, hno_writer, hvars_used, hsubst_used,
        hids_nd, hids_used⟩ := ih hprop_prev
      let c' := d.clause.relabel d.rename.apply
      have hc'_srsw : c'.SatisfiesSRSW := d.rename.clause_srsw (P.srsw d.clause
        (List.mem_of_getElem? d.clause_mem))
      have hc'_so : c'.vars.Nodup := (Clause.satisfiesSO_iff c').mp hc'_srsw.so
      have hperm_goal := idGoalVars_removeAt_perm d.goal_mem
      have hdom_mgu : ∀ x ∈ d.mgu.dom,
          GLPVar.writer x ∈ d.goal.atom.vars ∨ GLPVar.writer x ∈ c'.head.vars :=
        fun x hx => WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx
      have hc'_disj_all : ∀ v ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2),
          ∀ w ∈ c'.vars, w.base ≠ v.base := by
        intro v hv w hw
        obtain ⟨u, hu, hub⟩ := hvars_used v hv
        rw [← hub]
        exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used w hw u hu
      have hmgu_not_in_rem : ∀ x ∈ d.mgu.dom,
          GLPVar.writer x ∉ idGoalVars (listRemoveAt r.goals d.goalIdx) := by
        intro x hx hmem
        rcases hdom_mgu x hx with hxA | hxH
        · have hnd_g : (idGoalVars r.goals).Nodup := (List.nodup_append.mp hjoint_nd).1
          have hnd_split := (hperm_goal.symm.nodup_iff).mp hnd_g
          exact (List.nodup_append.mp hnd_split).2.2 _ hxA _ hmem rfl
        · exact hc'_disj_all _ (List.mem_append_left _ (hperm_goal.subset
            (List.mem_append_right _ hmem))) _ (List.mem_append_left _ hxH) rfl
      have hmgu_not_in_body : ∀ x ∈ d.mgu.dom, GLPVar.writer x ∉ goalVars c'.body := by
        intro x hx hmem
        rcases hdom_mgu x hx with hxA | hxH
        · exact hc'_disj_all _ (List.mem_append_left _ (hperm_goal.subset
            (List.mem_append_left _ hxA))) _ (List.mem_append_right _ hmem) rfl
        · exact (List.nodup_append.mp hc'_so).2.2 _ hxH _ hmem rfl
      let rawGoals' : IdGoal L V Id :=
        listRemoveAt r.goals d.goalIdx ++ d.bodyIds.zipWith IdAtom.mk c'.body
      have hraw_vars : idGoalVars rawGoals' =
          idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body := by
        rw [show rawGoals' = listRemoveAt r.goals d.goalIdx ++ d.bodyIds.zipWith IdAtom.mk c'.body
          from rfl, idGoalVars_append, idGoalVars_zipWith d.bodyIds_len]
      have hgoals'_eq_raw : r'.goals = rawGoals' := by
        rw [d.goals_eq, substIdGoal_eq_map]
        rw [List.map_congr_left (g := id) ?_, List.map_id]
        intro g hg
        cases g with
        | mk gid a =>
          simp only [id_eq]
          congr 1
          apply Atom.subst_eq_self_of_not_mem
          intro v hv
          cases v with
          | reader y => rfl
          | writer y =>
            apply WriterSubst.toFun_writer_of_not_mem
            intro hy_dom
            have hv_raw : GLPVar.writer y ∈ idGoalVars rawGoals' :=
              mem_idGoalVars_iff.mpr ⟨⟨gid, a⟩, hg, hv⟩
            rw [hraw_vars, List.mem_append] at hv_raw
            rcases hv_raw with h1 | h2
            · exact hmgu_not_in_rem y hy_dom h1
            · exact hmgu_not_in_body y hy_dom h2
      have hdom_disj_subst : ∀ x ∈ d.mgu.dom, r.subst.map x = none := by
        intro x hx
        cases hm : r.subst.map x with
        | none => rfl
        | some t =>
          rcases hdom_mgu x hx with hxA | hxH
          · exact False.elim (hno_writer x t hm
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA))))
          · obtain ⟨u, hu, hub⟩ := hsubst_used x t hm
            have hne := (varsApart_iff c'.vars prev.usedVars).mp hapart_used
              (.writer x) (List.mem_append_left _ hxH) u hu
            exact False.elim (hne hub.symm)
      -- Step 3: Build `live'` for `r'.subst = r.subst.comp (ofWriterSubst d.mgu)`!
      let τ : ReaderSubst L V := ReaderSubst.ofWriterSubst d.mgu
      let liveVars : List (GLPVar V) := live.flatMap (fun p => termVars p.2)
      let liveUpdated : List (V × L.Term (GLPVar V)) :=
        live.map (fun p => (p.1, p.2.subst τ.toFun))
      let newLive : List (V × L.Term (GLPVar V)) :=
        d.mgu.bindings.filter (fun p => decide (GLPVar.reader p.1 ∉ liveVars))
      let live' : List (V × L.Term (GLPVar V)) := liveUpdated ++ newLive
      -- Check `live'.map Prod.fst` is `Nodup`
      have hdom_nd' : (live'.map Prod.fst).Nodup := by
        simp only [live', liveUpdated, newLive, List.map_append, List.map_map,
          Function.comp_def, List.nodup_append]
        refine ⟨hdom_nd, (d.mgu.dom_nodup).sublist (List.Sublist.map Prod.fst List.filter_sublist),
          ?_⟩
        intro a ha b hb heq
        subst heq
        rw [List.mem_map] at ha hb
        rcases ha with ⟨⟨x, t⟩, hxt, rfl⟩
        rcases hb with ⟨⟨y, s⟩, hys, hyx⟩
        dsimp only at hyx
        subst hyx
        have hy_dom : y ∈ d.mgu.dom :=
          List.mem_map.mpr ⟨(y, s), List.mem_of_mem_filter hys, rfl⟩
        have hnone := hdom_disj_subst y hy_dom
        have hsome := hlive_sub y t hxt
        rw [hnone] at hsome
        cases hsome
      -- Check `live'` is contained in `r'.subst`
      have hlive'_sub : ∀ x t, (x, t) ∈ live' → r'.subst.map x = some t := by
        intro x t hmem
        rw [d.subst_eq]
        rcases List.mem_append.mp hmem with h1 | h2
        · rw [List.mem_map] at h1
          rcases h1 with ⟨⟨y, s⟩, hys, hEq⟩
          cases hEq
          exact ReaderSubst.comp_map_of_some (hlive_sub y s hys)
        · have hbm : (x, t) ∈ d.mgu.bindings := List.mem_of_mem_filter h2
          have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), hbm, rfl⟩
          rw [ReaderSubst.comp_map_of_none (hdom_disj_subst x hx_dom),
            ReaderSubst.ofWriterSubst_map, (d.mgu.lookup_eq_some_iff x t).mpr hbm]
      -- Step 4: Prove joint `Nodup` of `idGoalVars r'.goals ++ live'.flatMap ...`!
      have hbase_nd : ((idGoalVars rawGoals' ++ liveVars) ++
          d.mgu.bindings.flatMap (fun p => termVars p.2)).Nodup := by
        -- Notice `d.mgu.bindings.flatMap (termVars ∘ snd)` is `Nodup` (sublist of `d.mgu.joint_so`)
        -- and EVERY variable in it lies in `d.goal.atom.vars ++ c'.head.vars`!
        have hmgu_rhs_nd : (d.mgu.bindings.flatMap (fun p => termVars p.2)).Nodup := by
          refine d.mgu.joint_so.sublist ?_
          clear hjoint_nd
          induction d.mgu.bindings with
          | nil => simp
          | cons hd tl ih =>
            simp only [List.flatMap_cons, List.cons_append]
            exact List.Sublist.cons _ (List.Sublist.append (List.Sublist.refl _) ih)
        have hmgu_rhs_mem : ∀ v ∈ d.mgu.bindings.flatMap (fun p => termVars p.2),
            v ∈ d.goal.atom.vars ∨ v ∈ c'.head.vars := by
          intro v hv
          rw [List.mem_flatMap] at hv
          rcases hv with ⟨⟨x, t⟩, hxt, hvt⟩
          have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), hxt, rfl⟩
          have hapart_ah : VarsApart d.goal.atom.vars c'.head.vars := by
            rw [varsApart_iff]
            intro v₁ hv₁ v₂ hv₂ heq
            exact (varsApart_iff c'.vars d.goal.atom.vars).mp d.apart_goal
              v₂ (List.mem_append_left _ hv₂) v₁ hv₁ heq.symm
          exact WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hxt
            (hdom_mgu x hx_dom) hvt
        -- Also `(idGoalVars (listRemoveAt r.goals d.goalIdx) ++ liveVars)` is Nodup and disjoint
        -- from `d.goal.atom.vars` and `c'.vars`!
        have hrem_live_nd : (idGoalVars (listRemoveAt r.goals d.goalIdx) ++ liveVars).Nodup := by
          have hp : ((d.goal.atom.vars ++ idGoalVars (listRemoveAt r.goals d.goalIdx)) ++
              liveVars).Nodup := ((hperm_goal.append_right liveVars).nodup_iff).mpr hjoint_nd
          rw [List.append_assoc] at hp
          exact (List.nodup_append.mp hp).2.1
        have hraw_live_nd : (idGoalVars rawGoals' ++ liveVars).Nodup := by
          rw [hraw_vars]
          have hp : (idGoalVars (listRemoveAt r.goals d.goalIdx) ++ goalVars c'.body ++
              liveVars).Perm
              ((idGoalVars (listRemoveAt r.goals d.goalIdx) ++ liveVars) ++ goalVars c'.body) := by
            simp only [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          rw [hp.nodup_iff, List.nodup_append]
          refine ⟨hrem_live_nd, (List.nodup_append.mp hc'_so).2.1, ?_⟩
          intro a ha b hb heq
          subst heq
          have ha_old : a ∈ idGoalVars r.goals ++ liveVars := by
            rcases List.mem_append.mp ha with h1 | h2
            · exact List.mem_append_left _ (hperm_goal.subset (List.mem_append_right _ h1))
            · exact List.mem_append_right _ h2
          exact hc'_disj_all a ha_old a (List.mem_append_right _ hb) rfl
        rw [List.nodup_append]
        refine ⟨hraw_live_nd, hmgu_rhs_nd, ?_⟩
        intro a ha b hb heq
        subst heq
        rcases hmgu_rhs_mem a hb with haA | haH
        · rw [hraw_vars, List.mem_append, List.mem_append] at ha
          rcases ha with (hrem | hbody) | hlive
          · have hnd_g := (hperm_goal.symm.nodup_iff).mp (List.nodup_append.mp hjoint_nd).1
            exact (List.nodup_append.mp hnd_g).2.2 _ haA _ hrem rfl
          · exact hc'_disj_all a (List.mem_append_left _
              (hperm_goal.subset (List.mem_append_left _ haA))) a
              (List.mem_append_right _ hbody) rfl
          · exact (List.nodup_append.mp hjoint_nd).2.2 _
              (hperm_goal.subset (List.mem_append_left _ haA)) _ hlive rfl
        · rw [hraw_vars, List.mem_append, List.mem_append] at ha
          rcases ha with (hrem | hbody) | hlive
          · exact hc'_disj_all a (List.mem_append_left _
              (hperm_goal.subset (List.mem_append_right _ hrem))) a
              (List.mem_append_left _ haH) rfl
          · exact (List.nodup_append.mp hc'_so).2.2 _ haH _ hbody rfl
          · exact hc'_disj_all a (List.mem_append_right _ hlive) a
              (List.mem_append_left _ haH) rfl
      -- Now apply `nodup_apply_readerSubst_list` to `liveVars` and `d.mgu.bindings`,
      -- keeping `idGoalVars rawGoals'` untouched!
      have hraw_disj_mgu_readers : ∀ x ∈ d.mgu.dom,
          GLPVar.reader x ∉ idGoalVars rawGoals' ∨
          GLPVar.reader x ∉ liveVars := by
        intro x _
        by_cases h1 : GLPVar.reader x ∈ idGoalVars rawGoals'
        · right
          intro h2
          have hnd_rl := (List.nodup_append.mp hbase_nd).1
          exact (List.nodup_append.mp hnd_rl).2.2 _ h1 _ h2 rfl
        · exact Or.inl h1
      -- Actually: apply `nodup_apply_readerSubst_list` to `liveVars` alone, then check
      -- disjointness with `idGoalVars rawGoals'`!
      have hlive_mgu_nd : (liveVars ++ d.mgu.bindings.flatMap (fun p => termVars p.2)).Nodup := by
        have hp : ((idGoalVars rawGoals' ++ liveVars) ++
            d.mgu.bindings.flatMap (fun p => termVars p.2)).Perm
            (idGoalVars rawGoals' ++ (liveVars ++
              d.mgu.bindings.flatMap (fun p => termVars p.2))) := by
          simp only [List.append_assoc]
          exact List.Perm.refl _
        exact (List.nodup_append.mp ((hp.nodup_iff).mp hbase_nd)).2.1
      have hlive'_vars_eq : live'.flatMap (fun p => termVars p.2) =
          liveVars.flatMap (fun v => termVars (τ.toFun v)) ++
          newLive.flatMap (fun p => termVars p.2) := by
        simp only [live', liveUpdated, List.flatMap_append, List.flatMap_map,
          liveVars, List.flatMap_assoc, termVars_subst]
      have hlive'_nd : (live'.flatMap (fun p => termVars p.2)).Nodup := by
        rw [hlive'_vars_eq]
        exact nodup_apply_readerSubst_list liveVars d.mgu.bindings τ d.mgu.dom_nodup
          (fun x t hxt => by
            rw [show τ.map x = d.mgu.lookup x from ReaderSubst.ofWriterSubst_map d.mgu x]
            exact (d.mgu.lookup_eq_some_iff x t).mpr hxt)
          (fun x hx => by
            rw [show τ.map x = d.mgu.lookup x from ReaderSubst.ofWriterSubst_map d.mgu x]
            exact (d.mgu.lookup_eq_none_iff x).mpr hx)
          hlive_mgu_nd
      -- Helper: every var in `live'.flatMap ...` was in `liveVars` or in `d.mgu.bindings` RHSs!
      have hlive'_mem_src : ∀ v ∈ live'.flatMap (fun p => termVars p.2),
          (v ∈ liveVars ∧ ∀ x ∈ d.mgu.dom, v ≠ GLPVar.reader x) ∨
          v ∈ d.mgu.bindings.flatMap (fun p => termVars p.2) := by
        intro v hv
        rw [hlive'_vars_eq, List.mem_append] at hv
        rcases hv with h1 | h2
        · rw [List.mem_flatMap] at h1
          rcases h1 with ⟨w, hw, hvw⟩
          cases w with
          | writer y =>
            simp only [ReaderSubst.toFun_writer, termVars_var, List.mem_singleton] at hvw
            subst hvw
            exact Or.inl ⟨hw, by simp⟩
          | reader y =>
            cases hl : d.mgu.lookup y with
            | none =>
              have hl' : τ.map y = none := by
                rw [show τ.map y = d.mgu.lookup y from ReaderSubst.ofWriterSubst_map d.mgu y]
                exact hl
              have hfun : τ.toFun (.reader y) = Term.var (.reader y) :=
                ReaderSubst.toFun_reader_of_none hl'
              rw [hfun, termVars_var, List.mem_singleton] at hvw
              subst hvw
              refine Or.inl ⟨hw, fun x hx hEq => ?_⟩
              have hyx : y = x := GLPVar.reader.inj hEq
              subst hyx
              exact (d.mgu.lookup_eq_none_iff y).mp hl hx
            | some s =>
              have hl' : τ.map y = some s := by
                rw [show τ.map y = d.mgu.lookup y from ReaderSubst.ofWriterSubst_map d.mgu y]
                exact hl
              have hfun : τ.toFun (.reader y) = s := ReaderSubst.toFun_reader_of_some hl'
              rw [hfun] at hvw
              exact Or.inr (List.mem_flatMap.mpr
                ⟨(y, s), (d.mgu.lookup_eq_some_iff y s).mp hl, hvw⟩)
        · rw [List.mem_flatMap] at h2
          rcases h2 with ⟨p, hp, hvp⟩
          exact Or.inr (List.mem_flatMap.mpr ⟨p, List.mem_of_mem_filter hp, hvp⟩)
      have hjoint'_nd : (idGoalVars r'.goals ++ live'.flatMap (fun p => termVars p.2)).Nodup := by
        rw [hgoals'_eq_raw, List.nodup_append]
        have hraw_nd : (idGoalVars rawGoals').Nodup :=
          (List.nodup_append.mp (List.nodup_append.mp hbase_nd).1).1
        refine ⟨hraw_nd, hlive'_nd, ?_⟩
        intro a ha b hb heq
        subst heq
        rcases hlive'_mem_src a hb with ⟨hl, _⟩ | hmgu
        · exact (List.nodup_append.mp (List.nodup_append.mp hbase_nd).1).2.2 _ ha _ hl rfl
        · exact (List.nodup_append.mp hbase_nd).2.2 _ (List.mem_append_left _ ha) _ hmgu rfl
      -- Assemble all 9 conjuncts of `CGLPResourceInv`!
      refine ⟨⟨live', hdom_nd', hlive'_sub, hjoint'_nd, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
      · -- Coverage
        intro x t hmap hocc
        rw [d.subst_eq] at hmap
        cases hrm : r.subst.map x with
        | some s =>
          rw [ReaderSubst.comp_map_of_some hrm, Option.some.injEq] at hmap
          subst hmap
          -- Show `(x, s) ∈ live`!
          have hx_not_mgu : GLPVar.reader x ∉ d.mgu.bindings.flatMap (fun p => termVars p.2) →
              GLPVar.reader x ∈ idGoalVars r.goals ∨
              ∃ p ∈ live, GLPVar.reader x ∈ termVars p.2 := by
            intro hnot_mgu
            rcases hocc with h1 | ⟨p, hp, h2⟩
            · rw [hgoals'_eq_raw, hraw_vars, List.mem_append] at h1
              rcases h1 with hrem | hbody
              · exact Or.inl (hperm_goal.subset (List.mem_append_right _ hrem))
              · obtain ⟨u, hu, hub⟩ := hsubst_used x s hrm
                exact False.elim ((varsApart_iff c'.vars prev.usedVars).mp hapart_used
                  (.reader x) (List.mem_append_right _ hbody) u hu hub.symm)
            · have hv : GLPVar.reader x ∈ live'.flatMap (fun q => termVars q.2) :=
                List.mem_flatMap.mpr ⟨p, hp, h2⟩
              rcases hlive'_mem_src _ hv with ⟨hl, _⟩ | hm
              · rw [List.mem_flatMap] at hl
                exact Or.inr hl
              · exact False.elim (hnot_mgu hm)
          -- Also `x?` could occur in `d.mgu.bindings` RHSs ONLY IF `x? ∈ d.goal.atom.vars`
          -- (since `x ∈ prev.usedVars` is apart from `c'.head.vars`)!
          have hx_old : (x, s) ∈ live := by
            apply hcov x s hrm
            by_cases hm : GLPVar.reader x ∈ d.mgu.bindings.flatMap (fun p => termVars p.2)
            · rw [List.mem_flatMap] at hm
              rcases hm with ⟨⟨y, ty⟩, hyt, hxy⟩
              have hapart_ah : VarsApart d.goal.atom.vars c'.head.vars := by
                rw [varsApart_iff]
                intro v₁ hv₁ v₂ hv₂ heq
                exact (varsApart_iff c'.vars d.goal.atom.vars).mp d.apart_goal
                  v₂ (List.mem_append_left _ hv₂) v₁ hv₁ heq.symm
              rcases WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hyt
                  (hdom_mgu y (List.mem_map.mpr ⟨(y, ty), hyt, rfl⟩)) hxy with hxA | hxH
              · exact Or.inl (hperm_goal.subset (List.mem_append_left _ hxA))
              · obtain ⟨u, hu, hub⟩ := hsubst_used x s hrm
                exact False.elim ((varsApart_iff c'.vars prev.usedVars).mp hapart_used
                  (.reader x) (List.mem_append_left _ hxH) u hu hub.symm)
            · exact hx_not_mgu hm
          exact List.mem_append_left _ (List.mem_map.mpr ⟨(x, s), hx_old, rfl⟩)
        | none =>
          rw [ReaderSubst.comp_map_of_none hrm, ReaderSubst.ofWriterSubst_map] at hmap
          have hxm : (x, t) ∈ d.mgu.bindings := (d.mgu.lookup_eq_some_iff x t).mp hmap
          have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), hxm, rfl⟩
          -- Show `GLPVar.reader x ∉ liveVars`, so `(x, t) ∈ newLive`!
          have hx_not_live : GLPVar.reader x ∉ liveVars := by
            intro hxl
            -- If `x? ∈ liveVars`, then `x?` CANNOT appear in `rawGoals'`, CANNOT appear in
            -- `liveUpdated` (was substituted out by `τ`), and CANNOT appear in `d.mgu` RHSs
            -- (since `hbase_nd` has `liveVars` disjoint from `d.mgu` RHSs)!
            rcases hocc with h1 | ⟨p, hp, h2⟩
            · rw [hgoals'_eq_raw] at h1
              exact (List.nodup_append.mp (List.nodup_append.mp hbase_nd).1).2.2 _ h1 _ hxl rfl
            · have hv : GLPVar.reader x ∈ live'.flatMap (fun q => termVars q.2) :=
                List.mem_flatMap.mpr ⟨p, hp, h2⟩
              rcases hlive'_mem_src _ hv with ⟨_, hnot_dom⟩ | hmgu
              · exact hnot_dom x hx_dom rfl
              · exact (List.nodup_append.mp hbase_nd).2.2 _ (List.mem_append_right _ hxl) _ hmgu rfl
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨hxm, by simp [hx_not_live]⟩)
      · -- No assigned writer in `idGoalVars r'.goals ++ live'.flatMap ...`
        intro x t hmap hmem
        rw [d.subst_eq] at hmap
        rw [hgoals'_eq_raw] at hmem
        -- First show `GLPVar.writer x` is either in `rawGoals'` or in `liveVars` or in `d.mgu` RHSs
        have hwhere : GLPVar.writer x ∈ idGoalVars rawGoals' ∨
            GLPVar.writer x ∈ liveVars ∨
            GLPVar.writer x ∈ d.mgu.bindings.flatMap (fun p => termVars p.2) := by
          rcases List.mem_append.mp hmem with h1 | h2
          · exact Or.inl h1
          · rcases hlive'_mem_src _ h2 with ⟨hl, _⟩ | hmgu
            · exact Or.inr (Or.inl hl)
            · exact Or.inr (Or.inr hmgu)
        cases hrm : r.subst.map x with
        | some s =>
          rcases hwhere with hraw | hlv | hmgu
          · rw [hraw_vars, List.mem_append] at hraw
            rcases hraw with hrem | hbody
            · exact hno_writer x s hrm
                (List.mem_append_left _ (hperm_goal.subset (List.mem_append_right _ hrem)))
            · obtain ⟨u, hu, hub⟩ := hsubst_used x s hrm
              exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                (.writer x) (List.mem_append_right _ hbody) u hu hub.symm
          · exact hno_writer x s hrm (List.mem_append_right _ hlv)
          · rw [List.mem_flatMap] at hmgu
            rcases hmgu with ⟨⟨y, ty⟩, hyt, hxy⟩
            have hapart_ah : VarsApart d.goal.atom.vars c'.head.vars := by
              rw [varsApart_iff]
              intro v₁ hv₁ v₂ hv₂ heq
              exact (varsApart_iff c'.vars d.goal.atom.vars).mp d.apart_goal
                v₂ (List.mem_append_left _ hv₂) v₁ hv₁ heq.symm
            rcases WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hyt
                (hdom_mgu y (List.mem_map.mpr ⟨(y, ty), hyt, rfl⟩)) hxy with hxA | hxH
            · exact hno_writer x s hrm
                (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA)))
            · obtain ⟨u, hu, hub⟩ := hsubst_used x s hrm
              exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
                (.writer x) (List.mem_append_left _ hxH) u hu hub.symm
        | none =>
          rw [ReaderSubst.comp_map_of_none hrm, ReaderSubst.ofWriterSubst_map] at hmap
          have hxm : (x, t) ∈ d.mgu.bindings := (d.mgu.lookup_eq_some_iff x t).mp hmap
          have hx_dom : x ∈ d.mgu.dom := List.mem_map.mpr ⟨(x, t), hxm, rfl⟩
          rcases hwhere with hraw | hlv | hmgu
          · rw [hraw_vars, List.mem_append] at hraw
            rcases hraw with hrem | hbody
            · exact hmgu_not_in_rem x hx_dom hrem
            · exact hmgu_not_in_body x hx_dom hbody
          · rcases hdom_mgu x hx_dom with hxA | hxH
            · exact (List.nodup_append.mp hjoint_nd).2.2 _
                (hperm_goal.subset (List.mem_append_left _ hxA)) _ hlv rfl
            · exact hc'_disj_all _ (List.mem_append_right _ hlv) _
                (List.mem_append_left _ hxH) rfl
          · rw [List.mem_flatMap] at hmgu
            rcases hmgu with ⟨⟨y, ty⟩, hyt, hxy⟩
            exact WriterSubst.not_mem_rhs_of_mem_dom hx_dom hyt hxy
      · -- Variables lie in `prev.usedVars ++ c'.vars`
        intro v hv
        rw [hgoals'_eq_raw] at hv
        rcases List.mem_append.mp hv with h1 | h2
        · rw [hraw_vars, List.mem_append] at h1
          rcases h1 with hrem | hbody
          · obtain ⟨u, hu, hub⟩ := hvars_used v
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_right _ hrem)))
            exact ⟨u, List.mem_append_left _ hu, hub⟩
          · exact ⟨v, List.mem_append_right _ (List.mem_append_right _ hbody), rfl⟩
        · rcases hlive'_mem_src v h2 with ⟨hl, _⟩ | hmgu
          · obtain ⟨u, hu, hub⟩ := hvars_used v (List.mem_append_right _ hl)
            exact ⟨u, List.mem_append_left _ hu, hub⟩
          · rw [List.mem_flatMap] at hmgu
            rcases hmgu with ⟨⟨y, ty⟩, hyt, hvy⟩
            have hapart_ah : VarsApart d.goal.atom.vars c'.head.vars := by
              rw [varsApart_iff]
              intro v₁ hv₁ v₂ hv₂ heq
              exact (varsApart_iff c'.vars d.goal.atom.vars).mp d.apart_goal
                v₂ (List.mem_append_left _ hv₂) v₁ hv₁ heq.symm
            rcases WriterSubst.mem_vars_of_unifier_rhs d.is_mgu.unifies hapart_ah hyt
                (hdom_mgu y (List.mem_map.mpr ⟨(y, ty), hyt, rfl⟩)) hvy with hvA | hvH
            · obtain ⟨u, hu, hub⟩ := hvars_used v
                (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hvA)))
              exact ⟨u, List.mem_append_left _ hu, hub⟩
            · exact ⟨v, List.mem_append_right _ (List.mem_append_left _ hvH), rfl⟩
      · -- Subst domain base vars lie in `prev.usedVars ++ c'.vars`
        intro x t hmap
        rw [d.subst_eq] at hmap
        cases hrm : r.subst.map x with
        | some s =>
          obtain ⟨u, hu, hub⟩ := hsubst_used x s hrm
          exact ⟨u, List.mem_append_left _ hu, hub⟩
        | none =>
          rw [ReaderSubst.comp_map_of_none hrm, ReaderSubst.ofWriterSubst_map] at hmap
          have hx_dom : x ∈ d.mgu.dom :=
            List.mem_map.mpr ⟨(x, t), (d.mgu.lookup_eq_some_iff x t).mp hmap, rfl⟩
          rcases hdom_mgu x hx_dom with hxA | hxH
          · obtain ⟨u, hu, hub⟩ := hvars_used (.writer x)
              (List.mem_append_left _ (hperm_goal.subset (List.mem_append_left _ hxA)))
            exact ⟨u, List.mem_append_left _ hu, hub⟩
          · exact ⟨.writer x, List.mem_append_right _ (List.mem_append_left _ hxH), rfl⟩
      · -- Goal IDs `Nodup`
        rw [hgoals'_eq_raw]
        have hzip_ids : idGoalIds (d.bodyIds.zipWith IdAtom.mk c'.body) = d.bodyIds :=
          idGoalIds_zipWith d.bodyIds_len
        have hrem_ids_sub : (idGoalIds (listRemoveAt r.goals d.goalIdx)).Sublist
            (idGoalIds r.goals) := (listRemoveAt_sublist r.goals d.goalIdx).map IdAtom.id
        rw [show rawGoals' = listRemoveAt r.goals d.goalIdx ++ d.bodyIds.zipWith IdAtom.mk c'.body
          from rfl, idGoalIds_append, hzip_ids, List.nodup_append]
        refine ⟨hids_nd.sublist hrem_ids_sub, d.bodyIds_nodup, ?_⟩
        intro a ha b hb heq
        subst heq
        exact d.bodyIds_fresh hb (hrem_ids_sub.subset ha)
      · -- Goal IDs lie in `prev.usedIds ++ d.bodyIds`
        intro gid hgid
        rw [hgoals'_eq_raw] at hgid
        have hzip_ids : idGoalIds (d.bodyIds.zipWith IdAtom.mk c'.body) = d.bodyIds :=
          idGoalIds_zipWith d.bodyIds_len
        have hrem_ids_sub : (idGoalIds (listRemoveAt r.goals d.goalIdx)).Sublist
            (idGoalIds r.goals) := (listRemoveAt_sublist r.goals d.goalIdx).map IdAtom.id
        rw [show rawGoals' = listRemoveAt r.goals d.goalIdx ++ d.bodyIds.zipWith IdAtom.mk c'.body
          from rfl, idGoalIds_append, hzip_ids, List.mem_append] at hgid
        rcases hgid with h1 | h2
        · exact List.mem_append_left _ (hids_used gid (hrem_ids_sub.subset h1))
        · exact List.mem_append_right _ h2

/-- **Proposition 2.14 (`prop:so-preservation`, `main.tex:332-335`)**:
If the initial goal `G₀` satisfies SO, then every goal in a proper cGLP run satisfies SO. -/
theorem cglp_so_preservation {P : GLPProgram L V} {g₀ : IdGoal L V Id} {r : Resolvent L V Id}
    (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (run : CGLPRun P g₀ r) (hprop : run.IsProper)
    (i : ℕ) (hi : i ≤ run.length) :
    GoalSatisfiesSO (idGoalToGoal (run.resolventAt i hi).goals) := by
  induction run with
  | nil =>
    simpa [CGLPRun.resolventAt_nil] using hso
  | @snoc r r' prev step ih =>
    by_cases hle : i ≤ prev.length
    · have hprop_prev : prev.IsProper := by
        cases step with
        | reduce d => exact ((CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop).1
        | comm d => exact (CGLPRun.isProper_snoc_comm_iff prev d).mp hprop
      rw [CGLPRun.resolventAt_snoc_of_le prev step hle hi]
      exact ih hprop_prev hle
    · rw [CGLPRun.resolventAt_snoc_of_gt prev step hle hi]
      obtain ⟨live, _, _, hjoint_nd, _, _, _, _, _, _⟩ :=
        cglp_resource_inv hso (.snoc prev step) hprop
      exact (goalSatisfiesSO_iff _).mpr (List.nodup_append.mp hjoint_nd).1

/-- On every Reduce step of a proper cGLP run, any variable newly introduced into `G_{i+1}`
(not occurring in `G_i`) never occurred in any earlier goal `G_j` (`j < i`). -/
theorem cglp_isProper_reduce_fresh {P : GLPProgram L V} {g₀ : IdGoal L V Id}
    {r r' : Resolvent L V Id} (hso : GoalSatisfiesSO (idGoalToGoal g₀))
    (prev : CGLPRun P g₀ r) (d : CGLPReduceData P r r')
    (hprop : (CGLPRun.snoc prev (.reduce d)).IsProper)
    (v : GLPVar V) (hv_next : v ∈ idGoalVars r'.goals) (hv_curr : v ∉ idGoalVars r.goals)
    (j : ℕ) (hj : j ≤ prev.length) :
    v ∉ idGoalVars (prev.resolventAt j hj).goals := by
  have hbase_in_used : ∀ {r₁ : Resolvent L V Id} (run₁ : CGLPRun P g₀ r₁),
      run₁.IsProper → ∀ (k : ℕ) (hk : k ≤ run₁.length) (w : GLPVar V),
        w ∈ idGoalVars (run₁.resolventAt k hk).goals → ∃ u ∈ run₁.usedVars, u.base = w.base := by
    intro r₁ run₁
    induction run₁ with
    | nil =>
      intro _ _ _ w hw
      exact ⟨w, hw, rfl⟩
    | @snoc ra rb prev₁ step₁ ih₁ =>
      intro hp₁ k hk w hw
      by_cases hkle : k ≤ prev₁.length
      · have hpp : prev₁.IsProper := by
          cases step₁ with
          | reduce d₁ => exact ((CGLPRun.isProper_snoc_reduce_iff prev₁ d₁).mp hp₁).1
          | comm d₁ => exact (CGLPRun.isProper_snoc_comm_iff prev₁ d₁).mp hp₁
        rw [CGLPRun.resolventAt_snoc_of_le prev₁ step₁ hkle hk] at hw
        obtain ⟨u, hu, hub⟩ := ih₁ hpp k hkle w hw
        cases step₁ with
        | reduce _ => exact ⟨u, List.mem_append_left _ hu, hub⟩
        | comm _ => exact ⟨u, hu, hub⟩
      · rw [CGLPRun.resolventAt_snoc_of_gt prev₁ step₁ hkle hk] at hw
        obtain ⟨live, _, _, _, _, _, hvu, _, _, _⟩ := cglp_resource_inv hso (.snoc prev₁ step₁) hp₁
        exact hvu w (List.mem_append_left _ hw)
  rcases (CGLPRun.isProper_snoc_reduce_iff prev d).mp hprop with ⟨hprop_prev, hapart_used, _⟩
  obtain ⟨live, _, _, hjoint_nd, _, _, hvu, _, _, _⟩ := cglp_resource_inv hso prev hprop_prev
  let c' := d.clause.relabel d.rename.apply
  have hperm_goal := idGoalVars_removeAt_perm d.goal_mem
  have hdom_mgu : ∀ x ∈ d.mgu.dom,
      GLPVar.writer x ∈ d.goal.atom.vars ∨ GLPVar.writer x ∈ c'.head.vars :=
    fun x hx => WriterSubst.mem_dom_of_isWriterMGU d.is_mgu hx
  have hc'_srsw : c'.SatisfiesSRSW := d.rename.clause_srsw (P.srsw d.clause
    (List.mem_of_getElem? d.clause_mem))
  have hc'_disj_all : ∀ w ∈ idGoalVars r.goals ++ live.flatMap (fun p => termVars p.2),
      ∀ u ∈ c'.vars, u.base ≠ w.base := by
    intro w hw u hu
    obtain ⟨u', hu', hub⟩ := hvu w hw
    rw [← hub]
    exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used u hu u' hu'
  have hv_in_body : v ∈ goalVars c'.body := by
    rw [d.goals_eq, idGoalVars_subst, List.mem_flatMap] at hv_next
    rcases hv_next with ⟨w, hw, hvw⟩
    have hraw_mem : w ∈ idGoalVars (listRemoveAt r.goals d.goalIdx) ∨ w ∈ goalVars c'.body := by
      rw [idGoalVars_append, idGoalVars_zipWith d.bodyIds_len, List.mem_append] at hw
      exact hw
    have hmgu_id : d.mgu.toFun w = Term.var w := by
      cases w with
      | reader y => rfl
      | writer y =>
        apply WriterSubst.toFun_writer_of_not_mem
        intro hy_dom
        rcases hraw_mem with hrem | hbody
        · rcases hdom_mgu y hy_dom with hyA | hyH
          · have hnd_split := (hperm_goal.symm.nodup_iff).mp (List.nodup_append.mp hjoint_nd).1
            exact (List.nodup_append.mp hnd_split).2.2 _ hyA _ hrem rfl
          · exact hc'_disj_all _ (List.mem_append_left _ (hperm_goal.subset
              (List.mem_append_right _ hrem))) _ (List.mem_append_left _ hyH) rfl
        · rcases hdom_mgu y hy_dom with hyA | hyH
          · exact hc'_disj_all _ (List.mem_append_left _ (hperm_goal.subset
              (List.mem_append_left _ hyA))) _ (List.mem_append_right _ hbody) rfl
          · exact (List.nodup_append.mp ((Clause.satisfiesSO_iff c').mp hc'_srsw.so)).2.2
              _ hyH _ hbody rfl
    rw [hmgu_id, termVars_var, List.mem_singleton] at hvw
    subst hvw
    rcases hraw_mem with hrem | hbody
    · exact False.elim (hv_curr (hperm_goal.subset (List.mem_append_right _ hrem)))
    · exact hbody
  intro hv_j
  obtain ⟨u, hu, hub⟩ := hbase_in_used prev hprop_prev j hj v hv_j
  exact (varsApart_iff c'.vars prev.usedVars).mp hapart_used
    v (List.mem_append_right _ hv_in_body) u hu hub.symm

end SOPreservation

end Papers.arxiv_2607_21189
