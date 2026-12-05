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

public import Papers.arxiv_2607_21189.MaGLPRun

import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Basic

/-!
# Lockstep Simulation State and `Reduce` Step for maGLP

This module defines the lockstep simulation invariant `SimState` linking a proper maGLP run
over a finite agent group `P` and GLP program `M` to a proper lifted `AsyncCGLPRun` of
`liftedProgram M enum`, together with the cycle-free reader-forwarding chains (`IncInrChain`,
`InrChain`), base case (`simState_init`), and local reduction step (`simState_step_reduce`).
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w z

section ChainHelpers

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {n : ℕ}

/-- Strictly increasing chain of `Sum.inr m` reader redirections in a lifted `ReaderSubst`. -/
inductive IncInrChain
    (σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)) :
    ℕ → LiftedVar Ag V → Prop
  | refl (m : ℕ) : IncInrChain σ m (Sum.inr m)
  | step {m m' : ℕ} {z : LiftedVar Ag V}
      (hmem : σ.map (Sum.inr m) = some (Term.var (.reader (Sum.inr m'))))
      (hlt : m < m')
      (hrest : IncInrChain σ m' z) : IncInrChain σ m z

/-- Reader redirection chain from `Sum.inl x` to `wl.fw x` passing only through strictly
increasing `Sum.inr m` nodes. -/
inductive InrChain
    (σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)) :
    AgentVar Ag V → LiftedVar Ag V → Prop
  | refl (x : AgentVar Ag V) : InrChain σ x (Sum.inl x)
  | start {x : AgentVar Ag V} {m : ℕ} {z : LiftedVar Ag V}
      (hmem : σ.map (Sum.inl x) = some (Term.var (.reader (Sum.inr m))))
      (hrest : IncInrChain σ m z) : InrChain σ x z

theorem IncInrChain.mono
    {σ σ' : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    (hsub : σ.SubMap σ') {m : ℕ} {z : LiftedVar Ag V}
    (h : IncInrChain σ m z) : IncInrChain σ' m z := by
  induction h with
  | refl m => exact .refl m
  | step hmem hlt _ ih => exact .step (hsub _ _ hmem) hlt ih

theorem InrChain.mono
    {σ σ' : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    (hsub : σ.SubMap σ') {x : AgentVar Ag V} {z : LiftedVar Ag V}
    (h : InrChain σ x z) : InrChain σ' x z := by
  cases h with
  | refl => exact .refl x
  | start hmem hrest => exact .start (hsub _ _ hmem) (hrest.mono hsub)

theorem IncInrChain.snoc
    {σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    {m k k' : ℕ} (h : IncInrChain σ m (Sum.inr k))
    (hmem : σ.map (Sum.inr k) = some (Term.var (.reader (Sum.inr k'))))
    (hlt : k < k') : IncInrChain σ m (Sum.inr k') := by
  generalize hz : (Sum.inr k : LiftedVar Ag V) = z at h
  induction h with
  | refl m =>
    cases hz
    exact .step hmem hlt (.refl k')
  | step hm hl _ ih => exact .step hm hl (ih hz)

theorem InrChain.snoc
    {σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    {x : AgentVar Ag V} {z : LiftedVar Ag V} {k' : ℕ}
    (h : InrChain σ x z)
    (hmem : σ.map z = some (Term.var (.reader (Sum.inr k'))))
    (hlt : ∀ k, z = Sum.inr k → k < k') : InrChain σ x (Sum.inr k') := by
  cases h with
  | refl => exact .start hmem (.refl k')
  | start hm hrest =>
    cases hz : z with
    | inl y =>
      have : ∀ {a : ℕ} {w : LiftedVar Ag V}, IncInrChain σ a w → ∃ b, w = Sum.inr b := by
        intro a w hc; induction hc with
        | refl a => exact ⟨a, rfl⟩
        | step _ _ _ ih => exact ih
      rcases this hrest with ⟨b, hb⟩
      rw [hz] at hb; cases hb
    | inr k =>
      subst hz
      exact .start hm (hrest.snoc hmem (hlt k rfl))

theorem IncInrChain.toResolvesTo [DecidableEq Ag] [DecidableEq V]
    {σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    {m : ℕ} {z : LiftedVar Ag V} (h : IncInrChain σ m z) :
    ResolvesTo σ (Term.var (.reader (Sum.inr m))) (Term.var (.reader z)) := by
  induction h with
  | refl m => exact .refl _
  | @step m m' z hmem hlt _ ih =>
    have hne : Term.var (L := LiftedLang Ag AppFn AppRel n)
        (GLPVar.reader (Sum.inr m' : LiftedVar Ag V)) ≠
        Term.var (.reader (Sum.inr m : LiftedVar Ag V)) := by
      intro hEq; injection hEq with h1; injection h1 with h2; injection h2 with h3; omega
    exact .step hmem hne (by simp [termVars_var]) (by simp [ReaderSubst.toFun_single_reader_self])
      ih

theorem InrChain.toResolvesTo [DecidableEq Ag] [DecidableEq V]
    {σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    {x : AgentVar Ag V} {z : LiftedVar Ag V} (h : InrChain σ x z) :
    ResolvesTo σ (Term.var (.reader (Sum.inl x))) (Term.var (.reader z)) := by
  cases h with
  | refl => exact .refl _
  | start hmem hrest =>
    rename_i m
    have hne : Term.var (L := LiftedLang Ag AppFn AppRel n)
        (GLPVar.reader (Sum.inr m : LiftedVar Ag V)) ≠ Term.var (.reader (Sum.inl x)) := by
      intro hEq; injection hEq with h1; injection h1 with h2; cases h2
    exact .step hmem hne (by simp [termVars_var]) (by simp [ReaderSubst.toFun_single_reader_self])
      hrest.toResolvesTo

private theorem IncInrChain.replay_in_term [DecidableEq Ag] [DecidableEq V]
    {σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    {m : ℕ} {z : LiftedVar Ag V} (h : IncInrChain σ m z)
    {s : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))}
    (hfresh : ∀ k, m < k → GLPVar.reader (Sum.inr k) ∉ termVars s) :
    ResolvesTo σ s
      (s.subst (ReaderSubst.single (Sum.inr m) (Term.var (.reader z))
        (isWriterTerm_reader z)).toFun) := by
  induction h generalizing s with
  | refl m =>
    have hid : s.subst (ReaderSubst.single (Sum.inr m)
        (Term.var (.reader (Sum.inr m))) (isWriterTerm_reader _)).toFun = s := by
      conv_rhs => rw [← subst_id_term s]
      apply subst_congr_term
      intro v _
      cases v with
      | writer _ => rfl
      | reader y =>
        by_cases hy : y = Sum.inr m
        · subst hy; rw [ReaderSubst.toFun_single_reader_self]
        · rw [ReaderSubst.toFun_single_reader_of_ne hy]
    rw [hid]; exact .refl s
  | @step m m' z hmem hlt hrest ih =>
    by_cases hocc : GLPVar.reader (Sum.inr m) ∈ termVars s
    · have hne : Term.var (L := LiftedLang Ag AppFn AppRel n)
          (GLPVar.reader (Sum.inr m' : LiftedVar Ag V)) ≠
          Term.var (.reader (Sum.inr m : LiftedVar Ag V)) := by
        intro hEq; injection hEq with h1; injection h1 with h2; injection h2 with h3; omega
      let s₁ := s.subst
        (ReaderSubst.single (Sum.inr m) (Term.var (.reader (Sum.inr m')))
          (isWriterTerm_reader _)).toFun
      have h1 : ResolvesTo σ s s₁ := .step hmem hne hocc rfl (.refl _)
      have hfresh₁ : ∀ k, m' < k → GLPVar.reader (Sum.inr k) ∉ termVars s₁ := by
        intro k hk hmemk
        rw [termVars_subst, List.mem_flatMap] at hmemk
        rcases hmemk with ⟨v, hv, hkv⟩
        cases v with
        | writer _ => simp [ReaderSubst.toFun_writer, termVars_var] at hkv
        | reader y =>
          by_cases hy : y = Sum.inr m
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self, termVars_var, List.mem_singleton,
              GLPVar.reader.injEq, Sum.inr.injEq] at hkv
            omega
          · rw [ReaderSubst.toFun_single_reader_of_ne hy, termVars_var, List.mem_singleton,
              GLPVar.reader.injEq] at hkv
            subst hkv
            exact hfresh k (Nat.lt_trans hlt hk) hv
      have h2 := ih hfresh₁
      have hcomp : s₁.subst (ReaderSubst.single (Sum.inr m') (Term.var (.reader z))
            (isWriterTerm_reader z)).toFun =
          s.subst (ReaderSubst.single (Sum.inr m) (Term.var (.reader z))
            (isWriterTerm_reader z)).toFun := by
        simp only [s₁, subst_subst_term]
        apply subst_congr_term
        intro v hv
        cases v with
        | writer _ => rfl
        | reader y =>
          by_cases hy : y = Sum.inr m
          · subst hy
            simp only [ReaderSubst.toFun_single_reader_self, Term.subst]
          · have hym' : y ≠ Sum.inr m' := fun hEq => hfresh m' hlt (hEq ▸ hv)
            simp only [ReaderSubst.toFun_single_reader_of_ne hy, Term.subst,
              ReaderSubst.toFun_single_reader_of_ne hym']
      rw [hcomp] at h2
      exact h1.trans h2
    · have hid : s.subst (ReaderSubst.single (Sum.inr m)
          (Term.var (.reader z)) (isWriterTerm_reader z)).toFun = s := by
        conv_rhs => rw [← subst_id_term s]
        apply subst_congr_term
        intro v hv
        cases v with
        | writer _ => rfl
        | reader y =>
          have hy : y ≠ Sum.inr m := fun hEq => hocc (hEq ▸ hv)
          rw [ReaderSubst.toFun_single_reader_of_ne hy]
      rw [hid]; exact .refl s

private theorem InrChain.replay_in_term [DecidableEq Ag] [DecidableEq V]
    {σ : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    {x : AgentVar Ag V} {z : LiftedVar Ag V} (h : InrChain σ x z)
    {s : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V))}
    (hno_inr : ∀ k, GLPVar.reader (Sum.inr k) ∉ termVars s) :
    ResolvesTo σ s
      (s.subst (ReaderSubst.single (Sum.inl x) (Term.var (.reader z))
        (isWriterTerm_reader z)).toFun) := by
  cases h with
  | refl =>
    have hid : s.subst (ReaderSubst.single (Sum.inl x)
        (Term.var (.reader (Sum.inl x))) (isWriterTerm_reader _)).toFun = s := by
      conv_rhs => rw [← subst_id_term s]
      apply subst_congr_term
      intro v _
      cases v with
      | writer _ => rfl
      | reader y =>
        by_cases hy : y = Sum.inl x
        · subst hy; rw [ReaderSubst.toFun_single_reader_self]
        · rw [ReaderSubst.toFun_single_reader_of_ne hy]
    rw [hid]; exact .refl s
  | start hmem hrest =>
    rename_i m
    by_cases hocc : GLPVar.reader (Sum.inl x) ∈ termVars s
    · have hne : Term.var (L := LiftedLang Ag AppFn AppRel n)
          (GLPVar.reader (Sum.inr m : LiftedVar Ag V)) ≠ Term.var (.reader (Sum.inl x)) := by
        intro hEq; injection hEq with h1; injection h1 with h2; cases h2
      let s₁ := s.subst
        (ReaderSubst.single (Sum.inl x) (Term.var (.reader (Sum.inr m)))
          (isWriterTerm_reader _)).toFun
      have h1 : ResolvesTo σ s s₁ := .step hmem hne hocc rfl (.refl _)
      have hfresh₁ : ∀ k, m < k → GLPVar.reader (Sum.inr k) ∉ termVars s₁ := by
        intro k hk hmemk
        rw [termVars_subst, List.mem_flatMap] at hmemk
        rcases hmemk with ⟨v, hv, hkv⟩
        cases v with
        | writer _ => simp [ReaderSubst.toFun_writer, termVars_var] at hkv
        | reader y =>
          by_cases hy : y = Sum.inl x
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self, termVars_var, List.mem_singleton,
              GLPVar.reader.injEq, Sum.inr.injEq] at hkv
            omega
          · rw [ReaderSubst.toFun_single_reader_of_ne hy, termVars_var, List.mem_singleton,
              GLPVar.reader.injEq] at hkv
            subst hkv; exact hno_inr k hv
      have h2 := hrest.replay_in_term hfresh₁
      have hcomp : s₁.subst (ReaderSubst.single (Sum.inr m) (Term.var (.reader z))
            (isWriterTerm_reader z)).toFun =
          s.subst (ReaderSubst.single (Sum.inl x) (Term.var (.reader z))
            (isWriterTerm_reader z)).toFun := by
        simp only [s₁, subst_subst_term]
        apply subst_congr_term
        intro v hv
        cases v with
        | writer _ => rfl
        | reader y =>
          by_cases hy : y = Sum.inl x
          · subst hy; simp only [ReaderSubst.toFun_single_reader_self, Term.subst]
          · have hym : y ≠ Sum.inr m := fun hEq => hno_inr m (hEq ▸ hv)
            simp only [ReaderSubst.toFun_single_reader_of_ne hy, Term.subst,
              ReaderSubst.toFun_single_reader_of_ne hym]
      rw [hcomp] at h2
      exact h1.trans h2
    · have hid : s.subst (ReaderSubst.single (Sum.inl x)
          (Term.var (.reader z)) (isWriterTerm_reader z)).toFun = s := by
        conv_rhs => rw [← subst_id_term s]
        apply subst_congr_term
        intro v hv
        cases v with
        | writer _ => rfl
        | reader y =>
          have hy : y ≠ Sum.inl x := fun hEq => hocc (hEq ▸ hv)
          rw [ReaderSubst.toFun_single_reader_of_ne hy]
      rw [hid]; exact .refl s

/-- Replay `σ_p.comp s_new` on a lifted term `liftTermMap wl.apply t₀` inside `rL'.subst`:
handles both `wl` redirections (`InrChain`) and the new MGU bindings from `a` into `c'.head`. -/
private theorem resolvesTo_lift_comp [DecidableEq Ag] [DecidableEq V]
    {σL : ReaderSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V)}
    (wl : WriterLift Ag V)
    (hchain : ∀ x, InrChain σL x (wl.fw x))
    {mgu : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    (hsub_mgu : ∀ x u, mgu.lookup x = some u →
      σL.map (wl.fw x) = some (liftTermMap wl.apply u))
    (hdisj_rhs : ∀ x ∈ mgu.dom, ∀ y u, mgu.lookup y = some u →
      GLPVar.reader x ∉ termVars u)
    (t₀ : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))) :
    ResolvesTo σL (liftTermMap (n := n) wl.apply t₀)
      (liftTermMap (n := n) wl.apply (t₀.subst (ReaderSubst.ofWriterSubst mgu).toFun)) := by
  let listSubst
      (bs : List (AgentVar Ag V × (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))) :
      GLPVar (AgentVar Ag V) → (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)) :=
    fun v => match v with
      | .writer y => Term.var (.writer y)
      | .reader y => match bs.find? (fun p => decide (p.1 = y)) with
        | some (_, u) => u
        | none => Term.var (.reader y)
  have aux : ∀ (bs : List (AgentVar Ag V ×
        (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)))),
      (bs.map Prod.fst).Nodup →
      (∀ p ∈ bs, isWriterTerm p.2 = false) →
      (∀ x u, (x, u) ∈ bs → σL.map (wl.fw x) = some (liftTermMap wl.apply u)) →
      (∀ x u, (x, u) ∈ bs → ∀ y v, (y, v) ∈ bs → GLPVar.reader x ∉ termVars v) →
      ∀ (s : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))),
        ResolvesTo σL (liftTermMap (n := n) wl.apply s)
          (liftTermMap (n := n) wl.apply (s.subst (listSubst bs))) := by
    intro bs
    induction bs with
    | nil =>
      intro _ _ _ _ s
      have hid : s.subst (listSubst []) = s := by
        conv_rhs => rw [← subst_id_term s]
        apply subst_congr_term; intro v _; cases v <;> rfl
      simpa [hid] using ResolvesTo.refl (σ := σL) (liftTermMap (n := n) wl.apply s)
    | cons hd tl ih =>
      rcases hd with ⟨x, u⟩
      intro hnd hnw hsub hdisj s
      rw [List.map_cons, List.nodup_cons] at hnd
      have hno_inr : ∀ k,
          GLPVar.reader (Sum.inr k) ∉ termVars (liftTermMap (n := n) wl.apply s) := by
        intro k hm
        rw [liftTermMap_vars, List.mem_map] at hm
        rcases hm with ⟨v, _, hEq⟩
        cases v <;> simp at hEq
      have hstep1 : ResolvesTo σL (liftTermMap (n := n) wl.apply s)
          ((liftTermMap (n := n) wl.apply s).subst
            (ReaderSubst.single (Sum.inl x) (Term.var (.reader (wl.fw x)))
              (isWriterTerm_reader _)).toFun) :=
        (hchain x).replay_in_term hno_inr
      let s₁L := (liftTermMap (n := n) wl.apply s).subst
        (ReaderSubst.single (Sum.inl x) (Term.var (.reader (wl.fw x)))
          (isWriterTerm_reader _)).toFun
      have hmemx := hsub x u (List.mem_cons_self ..)
      have hnwu : isWriterTerm u = false := hnw (x, u) (List.mem_cons_self ..)
      have hstep2 : ResolvesTo σL s₁L
          (s₁L.subst (ReaderSubst.single (wl.fw x) (liftTermMap (n := n) wl.apply u)
            (by rw [wl.liftTermMap_apply_isWriter]; exact hnwu)).toFun) := by
        by_cases hocc : GLPVar.reader (wl.fw x) ∈ termVars s₁L
        · by_cases hne : liftTermMap (n := n) wl.apply u = Term.var (.reader (wl.fw x))
          · have hid : s₁L.subst (ReaderSubst.single (wl.fw x) (liftTermMap (n := n) wl.apply u)
                (by rw [wl.liftTermMap_apply_isWriter]; exact hnwu)).toFun = s₁L := by
              conv_rhs => rw [← subst_id_term s₁L]
              apply subst_congr_term
              intro v _
              cases v with
              | writer _ => rfl
              | reader y =>
                by_cases hy : y = wl.fw x
                · subst hy; rw [ReaderSubst.toFun_single_reader_self, hne]
                · rw [ReaderSubst.toFun_single_reader_of_ne hy]
            rw [hid]; exact .refl s₁L
          · exact .step hmemx hne hocc rfl (.refl _)
        · have hid : s₁L.subst (ReaderSubst.single (wl.fw x) (liftTermMap (n := n) wl.apply u)
              (by rw [wl.liftTermMap_apply_isWriter]; exact hnwu)).toFun = s₁L := by
            conv_rhs => rw [← subst_id_term s₁L]
            apply subst_congr_term
            intro v hv
            cases v with
            | writer _ => rfl
            | reader y =>
              have hy : y ≠ wl.fw x := fun h => hocc (h ▸ hv)
              rw [ReaderSubst.toFun_single_reader_of_ne hy]
          rw [hid]; exact .refl s₁L
      have hxeq : s₁L.subst (ReaderSubst.single (wl.fw x) (liftTermMap (n := n) wl.apply u)
          (by rw [wl.liftTermMap_apply_isWriter]; exact hnwu)).toFun =
          liftTermMap (n := n) wl.apply (s.subst (ReaderSubst.single x u hnwu).toFun) := by
        simp only [s₁L, subst_subst_term]
        rw [← liftTermMap_subst_eq wl.apply wl.apply (ReaderSubst.single x u hnwu).toFun
          (fun v =>
            ((ReaderSubst.single (Sum.inl x) (Term.var (.reader (wl.fw x)))
              (isWriterTerm_reader _)).toFun v).subst
            (ReaderSubst.single (wl.fw x) (liftTermMap (n := n) wl.apply u)
              (by rw [wl.liftTermMap_apply_isWriter]; exact hnwu)).toFun)]
        intro v
        cases v with
        | writer y => rfl
        | reader y =>
          by_cases hy : y = x
          · subst hy
            simp only [WriterLift.apply_reader, ReaderSubst.toFun_single_reader_self, Term.subst]
          · have hne1 : (Sum.inl y : LiftedVar Ag V) ≠ Sum.inl x :=
              fun h => hy (Sum.inl_injective h)
            have hne2 : Sum.inl y ≠ wl.fw x := by
              intro hEq
              rcases wl.fw_shape x with h1 | ⟨k, h2⟩
              · exact hy (Sum.inl_injective (hEq.trans h1))
              · rw [h2] at hEq; cases hEq
            simp only [WriterLift.apply_reader, ReaderSubst.toFun_single_reader_of_ne hne1,
              Term.subst, ReaderSubst.toFun_single_reader_of_ne hne2,
              ReaderSubst.toFun_single_reader_of_ne hy]
            rfl
      rw [hxeq] at hstep2
      have hstep3 := ih hnd.2 (fun p hp => hnw p (List.mem_cons_of_mem _ hp))
        (fun y v hy => hsub y v (List.mem_cons_of_mem _ hy))
        (fun y v hy z w hz =>
          hdisj y v (List.mem_cons_of_mem _ hy) z w (List.mem_cons_of_mem _ hz))
        (s.subst (ReaderSubst.single x u hnwu).toFun)
      have hcomp_eq :
          (s.subst (ReaderSubst.single x u hnwu).toFun).subst (listSubst tl) =
          s.subst (listSubst ((x, u) :: tl)) := by
        rw [subst_subst_term]
        apply subst_congr_term
        intro v _
        cases v with
        | writer _ => rfl
        | reader y =>
          by_cases hy : y = x
          · subst hy
            rw [ReaderSubst.toFun_single_reader_self]
            simp only [listSubst, List.find?_cons, decide_true]
            conv_rhs => rw [← subst_id_term u]
            apply subst_congr_term
            intro w hw
            cases w with
            | writer _ => rfl
            | reader z =>
              cases hf : tl.find? (fun p => decide (p.1 = z)) with
              | none => simp [hf]
              | some pw =>
                have hpmem := List.mem_of_find?_eq_some hf
                have hpeq : pw.1 = z := by simpa using List.find?_some hf
                exact False.elim (hdisj pw.1 pw.2 (List.mem_cons_of_mem _ hpmem) y u
                  (List.mem_cons_self ..) (hpeq ▸ hw))
          · rw [ReaderSubst.toFun_single_reader_of_ne hy]
            simp [listSubst, Ne.symm hy]
      rw [hcomp_eq] at hstep3
      exact (hstep1.trans hstep2).trans hstep3
  have hres := aux mgu.bindings mgu.dom_nodup mgu.not_writer
    (fun x u hmem => hsub_mgu x u ((mgu.lookup_eq_some_iff x u).mpr hmem))
    (fun x u hxu y v hyv =>
      hdisj_rhs x (List.mem_map.mpr ⟨(x, u), hxu, rfl⟩) y v ((mgu.lookup_eq_some_iff y v).mpr hyv))
    t₀
  have hfun_eq : listSubst mgu.bindings = (ReaderSubst.ofWriterSubst mgu).toFun := by
    funext v
    cases v with
    | writer _ => rfl
    | reader y =>
      cases hf : mgu.lookup y with
      | none =>
        rw [ReaderSubst.toFun_reader_of_none (by rw [ReaderSubst.ofWriterSubst_map]; exact hf)]
        have hnone : mgu.bindings.find? (fun p => decide (p.1 = y)) = none := by
          cases hfind : mgu.bindings.find? (fun p => decide (p.1 = y)) with
          | none => rfl
          | some pw =>
            have hpmem := List.mem_of_find?_eq_some hfind
            have hpeq : pw.1 = y := by simpa using List.find?_some hfind
            have h1 := (mgu.lookup_eq_some_iff y pw.2).mpr (hpeq ▸ hpmem)
            rw [hf] at h1; cases h1
        simp [listSubst, hnone]
      | some u =>
        rw [ReaderSubst.toFun_reader_of_some (by rw [ReaderSubst.ofWriterSubst_map]; exact hf)]
        have hmem := (mgu.lookup_eq_some_iff y u).mp hf
        cases hfind : mgu.bindings.find? (fun p => decide (p.1 = y)) with
        | none =>
          have hnot := List.find?_eq_none.mp hfind (y, u) hmem
          simp at hnot
        | some pw =>
          have hpmem := List.mem_of_find?_eq_some hfind
          have hpeq : pw.1 = y := by simpa using List.find?_some hfind
          have h1 := (mgu.lookup_eq_some_iff y pw.2).mpr (hpeq ▸ hpmem)
          rw [hf] at h1
          simp [listSubst, hfind, (Option.some.inj h1).symm]
  rwa [hfun_eq] at hres

end ChainHelpers

section Simulation

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {Id : Type z}

/-- Lockstep simulation invariant linking a proper maGLP run `run` over `P` and `M` to a proper
lifted `AsyncCGLPRun` over `liftedProgram M enum`. -/
structure SimState [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init c : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (run : MaGLPRun M P init c) : Type (max u v w z) where
  /-- Current lifted resolvent matching `c`. -/
  rL : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id)
  /-- Proper asynchronous lifted cGLP run reaching `rL`. -/
  runL : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) rL
  propL : runL.IsProper
  /-- Current writer-lifting injection mapping local writers into lifted variables. -/
  wl : WriterLift Ag V
  /-- Current lifted network output cursor variable for each enumerated agent. -/
  netOutL : Fin n → LiftedVar Ag V
  /-- Current lifted network input cursor variable for each enumerated agent. -/
  netInL : Fin n → LiftedVar Ag V
  /-- Current persistent identifier of the `network` goal in `rL.goals`. -/
  netId : ℕ
  /-- Strict upper bound on all `Sum.inr` fresh variable indices used so far in `runL`. -/
  freshIdx : ℕ
  goals_perm : rL.goals.Perm (
    ⟨Sum.inr netId, networkAtom (fun k => Term.var (.reader (netOutL k)))
      (fun k => Term.var (.writer (netInL k)))⟩ ::
    (List.finRange n).flatMap (fun k =>
      (materializeLocal (enum k).1 (c (enum k))).res.goals.map (fun g =>
        ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) wl.apply g.atom⟩)))
  subst_live : ∀ (p : P) (x : AgentVar Ag V)
      (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))),
      (materializeLocal p.1 (c p)).res.subst.map x = some t →
      ReaderLive rL.subst rL.goals (Sum.inl x) →
      ResolvesTo rL.subst (Term.var (.reader (Sum.inl x))) (liftTermMap (n := n) wl.apply t)
  netOut_res : ∀ k : Fin n,
      ResolvesTo rL.subst (Term.var (.reader (netOutL k)))
        (Term.var (.reader (Sum.inl (materializeLocal (enum k).1 (c (enum k))).netOutVar)))
  netIn_res : ∀ k : Fin n,
      ResolvesTo rL.subst
        (Term.var (.reader (Sum.inl (materializeLocal (enum k).1 (c (enum k))).netInVar)))
        (Term.var (.reader (netInL k)))
  wl_chain : ∀ x : AgentVar Ag V, InrChain rL.subst x (wl.fw x)
  used_bound : ∀ v ∈ runL.usedVars,
      (∃ (x : AgentVar Ag V), v.base = Sum.inl x ∧
        ∃ p : P, ∃ w ∈ run.agentUsedVars p, w.base = x) ∨
      (∃ m : ℕ, v.base = Sum.inr m ∧ m < freshIdx)
  subst_dom_used : ∀ (p : P) (x : AgentVar Ag V)
      (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))),
      (materializeLocal p.1 (c p)).res.subst.map x = some t →
      ∃ v ∈ runL.usedVars, v.base = Sum.inl x
  wl_used : ∀ x : AgentVar Ag V, wl.fw x ≠ Sum.inl x →
      (∃ v ∈ runL.usedVars, v.base = Sum.inl x) ∧ (∃ m, wl.fw x = Sum.inr m ∧ m < freshIdx)

/-- Permutation on goals induces a permutation on their flattened variable lists. -/
theorem goalVars_perm_of_perm {L : Language.{u, v}} {W : Type w}
    {l₁ l₂ : Goal L (GLPVar W)} (hp : l₁.Perm l₂) :
    (l₁.flatMap Atom.vars).Perm (l₂.flatMap Atom.vars) := by
  induction hp with
  | nil => exact .nil
  | cons x _ ih => simpa only [List.flatMap_cons] using ih.append_left x.vars
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Helper: lift `substIdGoal` over an `IdGoal` mapped by `liftAtomMap wl.apply`. -/
theorem lift_substIdGoal [DecidableEq Ag] [DecidableEq V] {n : ℕ}
    (wl : WriterLift Ag V) (p : Ag)
    (gs : IdGoal (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) Id)
    (σ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)) :
    substIdGoal (gs.map (fun g =>
        ⟨(Sum.inl (p, g.id) : LiftedId Ag Id), liftAtomMap (n := n) wl.apply g.atom⟩))
      (wl.liftWriterSubst (n := n) σ).toFun =
    (substIdGoal gs σ.toFun).map (fun g =>
      ⟨(Sum.inl (p, g.id) : LiftedId Ag Id), liftAtomMap (n := n) wl.apply g.atom⟩) := by
  simp only [substIdGoal_eq_map, List.map_map]
  refine List.map_congr_left (fun g _ => ?_)
  simp only [Function.comp_def, IdAtom.mk.injEq, true_and]
  cases g.atom with
  | mk k r args =>
    rw [liftAtomMap_subst, Atom.subst_mk, liftAtomMap_mk]
    congr 1; funext i
    exact (liftTermMap_subst_eq wl.apply wl.apply σ.toFun (wl.liftWriterSubst (n := n) σ).toFun
      (wl.liftWriterSubst_toFun_apply σ) (args i)).symm

/-- Helper: if `mgu` binds no writer occurring in `gs`, then `substIdGoal gs mgu.toFun = gs`. -/
theorem substIdGoal_eq_self_of_disj {L : Language.{u, v}} {W : Type w} [DecidableEq W]
    {gs : IdGoal L W Id} {σ : WriterSubst L W}
    (hdisj : ∀ x ∈ σ.dom, GLPVar.writer x ∉ idGoalVars gs) :
    substIdGoal gs σ.toFun = gs := by
  induction gs with
  | nil => rfl
  | cons a tl ih =>
    simp only [substIdGoal_cons, List.cons.injEq]
    constructor
    · cases a with
      | mk id at_ =>
        simp only [IdAtom.mk.injEq, true_and]
        conv_rhs => rw [← Atom.subst_id at_]
        apply Atom.subst_congr
        intro v hv
        cases v with
        | reader _ => rfl
        | writer x =>
          apply WriterSubst.toFun_writer_of_not_mem
          intro hx; exact hdisj x hx (List.mem_append_left _ hv)
    · exact ih (fun x hx hm => hdisj x hx (List.mem_append_right _ hm))

/-- Base case of the lockstep simulation for the empty maGLP run. -/
theorem simState_init [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init) :
    Nonempty (SimState enum (MaGLPRun.nil (M := M) (P := P) (init := init))) := by
  refine ⟨{
    rL := ⟨liftedInitGoal init enum, ReaderSubst.empty⟩
    runL := .nil
    propL := AsyncCGLPRun.isProper_nil
    wl := WriterLift.id
    netOutL := fun k => Sum.inl (materializeLocal (enum k).1 (init (enum k))).netOutVar
    netInL := fun k => Sum.inl (materializeLocal (enum k).1 (init (enum k))).netInVar
    netId := 0
    freshIdx := 0
    goals_perm := by
      have hwl : WriterLift.id.apply = GLPVar.map (α := AgentVar Ag V) Sum.inl := by
        funext v; cases v <;> rfl
      rw [hwl]; exact List.Perm.refl _
    subst_live := fun p x t hm _ => by rw [hinit.subst_empty p] at hm; cases hm
    netOut_res := fun _ => .refl _
    netIn_res := fun _ => .refl _
    wl_chain := fun x => .refl x
    used_bound := by
      intro v hv
      left
      change v ∈ idGoalVars (liftedInitGoal init enum) at hv
      rw [liftedInitGoal_eq_cons] at hv
      have hcons : ∀ (a : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id))
          (tl : IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id)),
          idGoalVars (a :: tl) = a.atom.vars ++ idGoalVars tl := fun _ _ => rfl
      rw [hcons, List.mem_append] at hv
      rcases hv with hnet | hag
      · rw [mem_networkAtom_vars_iff] at hnet
        rcases hnet with ⟨k, hk⟩ | ⟨k, hk⟩
        · simp only [termVars_var, List.mem_singleton] at hk; subst hk
          exact ⟨(materializeLocal (enum k).1 (init (enum k))).netOutVar, rfl, enum k,
            .reader (materializeLocal (enum k).1 (init (enum k))).netOutVar, by simp, rfl⟩
        · simp only [termVars_var, List.mem_singleton] at hk; subst hk
          exact ⟨(materializeLocal (enum k).1 (init (enum k))).netInVar, rfl, enum k,
            .writer (materializeLocal (enum k).1 (init (enum k))).netInVar, by simp, rfl⟩
      · simp only [idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
          List.map_flatMap, List.flatMap_assoc, List.mem_flatMap] at hag
        rcases hag with ⟨k, _, hvk⟩
        simp only [List.map_map, Function.comp_def] at hvk
        rcases hvk with ⟨gaL, hgaL, hvga⟩
        rcases List.mem_map.mp hgaL with ⟨ga, hga, rfl⟩
        rw [liftAtomMap_vars, List.mem_map] at hvga
        rcases hvga with ⟨w, hw, rfl⟩
        refine ⟨w.base, by cases w <;> rfl, enum k, w, ?_, rfl⟩
        simp only [MaGLPRun.agentUsedVars_nil, List.mem_append]
        exact Or.inl (List.mem_flatMap.mpr ⟨ga.atom, List.mem_map.mpr ⟨ga, hga, rfl⟩, hw⟩)
    subst_dom_used := fun p x t hm => by rw [hinit.subst_empty p] at hm; cases hm
    wl_used := fun _ h => False.elim (h rfl) }⟩

/-- Simulation of a `Reduce p` maGLP step in the lifted system `L`. -/
theorem simState_step_reduce [DecidableEq Ag] [DecidableEq V]
    [Infinite (AgentVar Ag V)]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init)
    (prev : MaGLPRun M P init c) (S : SimState enum prev)
    (p : P) (s' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPReduceStep M p.1 (c p) s') (hc' : c' = Function.update c p s')
    (hprop' : (MaGLPRun.snoc prev (.reduce p s' d hc')).IsProper) :
    Nonempty (SimState enum (MaGLPRun.snoc prev (.reduce p s' d hc'))) := by
  have hapart_p : VarsApart (d.step.clause.relabel d.step.rename.apply).vars
      (prev.agentUsedVars p) :=
    ((MaGLPRun.isProper_snoc_reduce_iff prev p s' d hc').mp hprop').2
  let c₀ := d.step.clause
  let ρ := d.step.rename
  let c₀' := c₀.relabel ρ.apply
  let cL := liftClause (n := n) c₀
  let ρL := liftRenaming ρ
  let cL' := cL.relabel ρL.apply
  have hc₀'_owned : ∀ v ∈ c₀'.vars, v.base.owner = some p.1 := by
    intro v hv
    rw [Clause.vars_relabel, List.mem_map] at hv
    rcases hv with ⟨w, hw, rfl⟩
    have hb : (ρ.apply w).base = ρ.onBase w.base := by cases w <;> rfl
    rw [hb]; exact d.rename_owned w hw
  have hcL'_vars : cL'.vars = c₀'.vars.map (GLPVar.map Sum.inl) := by
    change ((liftClause (n := n) c₀).relabel (liftRenaming ρ).apply).vars = _
    rw [Clause.vars_relabel, Clause.vars_relabel, liftClause_vars, List.map_map, List.map_map]
    refine List.map_congr_left (fun v _ => ?_)
    exact liftRenaming_apply_inl ρ v
  have hapart_usedL : VarsApart cL'.vars S.runL.usedVars := by
    rw [varsApart_iff]
    intro u hu w hw hEq
    rw [hcL'_vars, List.mem_map] at hu
    rcases hu with ⟨v, hv, rfl⟩
    have hv_base : (v.map (Sum.inl : AgentVar Ag V → LiftedVar Ag V)).base = Sum.inl v.base := by
      cases v <;> rfl
    rw [hv_base] at hEq
    rcases S.used_bound w hw with ⟨x, hwx, q, wq, hwq, hqx⟩ | ⟨m, hwm, _⟩
    · rw [hwx, Sum.inl.injEq] at hEq
      have hown_q : x.owner = some q.1 := hqx ▸ prev.agentUsedVars_owned hinit q wq hwq
      have hown_p : x.owner = some p.1 := hEq ▸ hc₀'_owned v hv
      have hpq : p = q := Subtype.ext (Option.some.inj (hown_p.symm.trans hown_q))
      subst hpq
      exact (varsApart_iff _ _).mp hapart_p v hv wq hwq (hEq.trans hqx.symm)
    · rw [hwm] at hEq; cases hEq
  have hso0 := liftedInitGoal_so hinit enum
  obtain ⟨live, _, hlive_sub, hjoint_nd, hno_wr, hcov, hvars_used, hsubst_used⟩ :=
    asyncCGLP_resource_inv hso0 S.runL S.propL
  have hapart_goalsL : VarsApart cL'.vars (idGoalVars S.rL.goals) := by
    rw [varsApart_iff]
    intro u hu w hw hEq
    obtain ⟨w', hw', hwb⟩ := hvars_used w (List.mem_append_left _ hw)
    exact (varsApart_iff _ _).mp hapart_usedL u hu w' hw' (hEq.trans hwb.symm)
  have hwl_fix_c₀' : ∀ v ∈ c₀'.vars, S.wl.apply v = v.map Sum.inl := by
    intro v hv
    cases v with
    | reader _ => rfl
    | writer x =>
      simp only [WriterLift.apply_writer, GLPVar.map_writer, GLPVar.writer.injEq]
      by_contra hne
      obtain ⟨⟨w, hw, hwx⟩, _⟩ := S.wl_used x hne
      have hu : (GLPVar.writer x).map Sum.inl ∈ cL'.vars := by
        rw [hcL'_vars]; exact List.mem_map_of_mem hv
      exact (varsApart_iff _ _).mp hapart_usedL _ hu w hw hwx.symm
  have hcL'_head : cL'.head = liftAtomMap (n := n) S.wl.apply c₀'.head :=
    liftRenaming_relabel_clause_head ρ S.wl c₀ hwl_fix_c₀'
  have hcL'_body : cL'.body = c₀'.body.map (liftAtomMap (n := n) S.wl.apply) :=
    liftRenaming_relabel_clause_body ρ S.wl c₀ hwl_fix_c₀'
  let i := enum.symm p
  have hip : enum i = p := enum.apply_symm_apply p
  let gL : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨Sum.inl (p.1, d.step.goal.id), liftAtomMap (n := n) S.wl.apply d.step.goal.atom⟩
  let agBlock : Fin n →
      IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    fun k => (materializeLocal (enum k).1 (c (enum k))).res.goals.map (fun g =>
      ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)
  let netGoal : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨Sum.inr S.netId, networkAtom (fun k => Term.var (.reader (S.netOutL k)))
      (fun k => Term.var (.writer (S.netInL k)))⟩
  have hgL_in_block : gL ∈ agBlock i := by
    simp only [agBlock, hip, List.mem_map]
    exact ⟨d.step.goal, List.mem_of_getElem? d.step.goal_mem, rfl⟩
  have hgL_mem : gL ∈ S.rL.goals :=
    S.goals_perm.symm.subset (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨i, List.mem_finRange i, hgL_in_block⟩))
  obtain ⟨gIdxL, hgIdxL_lt, hgIdxL_eq⟩ := List.mem_iff_getElem.mp hgL_mem
  have hgIdxL_some : S.rL.goals[gIdxL]? = some gL :=
    List.getElem?_eq_some_iff.mpr ⟨hgIdxL_lt, hgIdxL_eq⟩
  have hcl_memL : (liftedProgram M enum).clauses[d.step.clauseIdx]? = some cL := by
    have hlt := (List.getElem?_eq_some_iff.mp d.step.clause_mem).1
    rw [liftedProgram_clauses, List.getElem?_append_left (by simp [hlt]), List.getElem?_map,
      d.step.clause_mem]
    rfl
  have hfirstL : ∀ j < d.step.clauseIdx, ∀ c',
      (liftedProgram M enum).clauses[j]? = some c' → ¬ CanReduceWith gL.atom c' := by
    intro j hj c' hc'
    have hlt_M : j < M.clauses.length :=
      Nat.lt_trans hj (List.getElem?_eq_some_iff.mp d.step.clause_mem).1
    rw [liftedProgram_clauses, List.getElem?_append_left (by simp [hlt_M]),
      List.getElem?_map] at hc'
    cases hMj : M.clauses[j]? with
    | none => rw [hMj] at hc'; cases hc'
    | some c_orig =>
      rw [hMj, Option.map_some, Option.some.injEq] at hc'
      subst hc'
      exact S.wl.lift_not_canReduceWith (d.step.first_clause j hj c_orig hMj)
  have hapart_ah : VarsApart d.step.goal.atom.vars c₀'.head.vars := by
    rw [varsApart_iff]
    intro u hu w hw hEq
    exact (varsApart_iff _ _).mp d.step.apart_goal w (List.mem_append_left _ hw) u hu hEq.symm
  have hapart_goalL : VarsApart cL'.vars gL.atom.vars := by
    rw [varsApart_iff]
    intro u hu w hw hEq
    exact (varsApart_iff _ _).mp hapart_goalsL u hu w
      (List.mem_flatMap.mpr ⟨gL.atom, List.mem_map.mpr ⟨gL, hgL_mem, rfl⟩, hw⟩) hEq
  let mguL := S.wl.liftWriterSubst (n := n) d.step.mgu
  have hmguL : IsWriterMGU gL.atom cL'.head mguL := by
    rw [hcL'_head]
    exact S.wl.lift_isWriterMGU hapart_ah d.step.is_mgu
  let bodyIdsL : List (LiftedId Ag Id) := d.step.bodyIds.map (fun gid => Sum.inl (p.1, gid))
  have hbodyIdsL_len : bodyIdsL.length = cL'.body.length := by
    simp [bodyIdsL, hcL'_body, c₀', ρ, c₀, d.step.bodyIds_len]
  have hbodyIdsL_nd : bodyIdsL.Nodup :=
    d.step.bodyIds_nodup.map (fun a b h => by
      simp only [Sum.inl.injEq, Prod.mk.injEq] at h; exact h.2)
  have hbodyIdsL_fresh : bodyIdsL.Disjoint (idGoalIds S.rL.goals) := by
    intro lid hlid hmem
    rw [List.mem_map] at hlid
    rcases hlid with ⟨gid, hgid, rfl⟩
    have hm' := (S.goals_perm.map IdAtom.id).subset hmem
    simp only [List.map_cons, List.mem_cons, List.map_flatMap, List.mem_flatMap,
      List.map_map, Function.comp_def, List.mem_map] at hm'
    rcases hm' with h1 | ⟨k, _, ga, hga, h2⟩
    · cases h1
    · simp only [Sum.inl.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨hkp, hgidEq⟩
      have hkeq : enum k = p := Subtype.ext hkp
      subst hgidEq
      have hga' : ga ∈ (materializeLocal p.1 (c p)).res.goals := hkeq ▸ hga
      exact d.step.bodyIds_fresh hgid (List.mem_map.mpr ⟨ga, hga', rfl⟩)
  let rL' : Resolvent (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨substIdGoal (listRemoveAt S.rL.goals gIdxL ++ bodyIdsL.zipWith IdAtom.mk cL'.body) mguL.toFun,
     S.rL.subst.union (ReaderSubst.ofWriterSubst mguL)⟩
  let stepL : AsyncCGLPReduceData (liftedProgram M enum) S.rL rL' :=
    { goalIdx := gIdxL
      goal := gL
      goal_mem := hgIdxL_some
      clauseIdx := d.step.clauseIdx
      clause := cL
      clause_mem := hcl_memL
      first_clause := hfirstL
      rename := ρL
      apart_goal := hapart_goalL
      mgu := mguL
      is_mgu := hmguL
      bodyIds := bodyIdsL
      bodyIds_len := hbodyIdsL_len
      bodyIds_nodup := hbodyIdsL_nd
      bodyIds_fresh := hbodyIdsL_fresh
      goals_eq := rfl
      subst_eq := rfl }
  let runL' : AsyncCGLPRun (liftedProgram M enum) (liftedInitGoal init enum) rL' :=
    .snoc S.runL (.reduce stepL)
  have hpropL' : runL'.IsProper :=
    (AsyncCGLPRun.isProper_snoc_reduce_iff S.runL stepL).mpr ⟨S.propL, hapart_usedL, hapart_goalsL⟩
  have hmguL_dom_disj : ∀ z ∈ mguL.dom, S.rL.subst.map z = none := by
    intro z hz
    cases hm : S.rL.subst.map z with
    | none => rfl
    | some s =>
      rcases WriterSubst.mem_dom_of_isWriterMGU hmguL hz with hzA | hzH
      · exact False.elim (hno_wr z s hm (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨gL.atom, List.mem_map.mpr ⟨gL, hgL_mem, rfl⟩, hzA⟩)))
      · obtain ⟨u, hu, hub⟩ := hsubst_used z s hm
        exact False.elim ((varsApart_iff cL'.vars S.runL.usedVars).mp hapart_usedL
          (.writer z) (List.mem_append_left _ hzH) u hu hub.symm)
  have hsub_left : S.rL.subst.SubMap rL'.subst := ReaderSubst.subMap_union_left _ _
  have hsub_mguL : ∀ z u, mguL.lookup z = some u → rL'.subst.map z = some u := by
    intro z u hlu
    have hz : z ∈ mguL.dom :=
      List.mem_map.mpr ⟨(z, u), (mguL.lookup_eq_some_iff z u).mp hlu, rfl⟩
    change (S.rL.subst.union (ReaderSubst.ofWriterSubst mguL)).map z = some u
    rw [ReaderSubst.union_map_of_none (hmguL_dom_disj z hz), ReaderSubst.ofWriterSubst_map, hlu]
  have hzip_lift : bodyIdsL.zipWith IdAtom.mk cL'.body =
      (d.step.bodyIds.zipWith IdAtom.mk c₀'.body).map
        (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩) := by
    have aux : ∀ (ids : List Id)
        (bs : Goal (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))),
        (ids.map (fun gid => (Sum.inl (p.1, gid) : LiftedId Ag Id))).zipWith IdAtom.mk
          (bs.map (liftAtomMap (n := n) S.wl.apply)) =
        (ids.zipWith IdAtom.mk bs).map
          (fun g => ⟨(Sum.inl (p.1, g.id) : LiftedId Ag Id),
            liftAtomMap (n := n) S.wl.apply g.atom⟩) := by
      intro ids
      induction ids with
      | nil => intro bs; cases bs <;> rfl
      | cons hd tl ih =>
        intro bs; cases bs with
        | nil => rfl
        | cons b bs' => simp [List.zipWith_cons_cons, ih bs']
    rw [hcL'_body]; exact aux d.step.bodyIds c₀'.body
  have hrem_perm : (listRemoveAt S.rL.goals gIdxL).Perm
      (netGoal :: ((listRemoveAt (materializeLocal p.1 (c p)).res.goals d.step.goalIdx).map
          (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩) ++
        (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k))) := by
    have hsplit := perm_flatMap_finRange_split i agBlock
    have hblk_perm : (gL :: (listRemoveAt (materializeLocal p.1 (c p)).res.goals
        d.step.goalIdx).map
          (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)).Perm
        (agBlock i) := by
      have hp0 := (listRemoveAt_perm d.step.goal_mem).map
        (fun g => (⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩ :
          IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id)))
      simpa [agBlock, hip, gL] using hp0
    have h1 : (gL :: listRemoveAt S.rL.goals gIdxL).Perm
        (gL :: netGoal ::
          ((listRemoveAt (materializeLocal p.1 (c p)).res.goals d.step.goalIdx).map
              (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩) ++
            (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k))) := by
      refine (listRemoveAt_perm hgIdxL_some).trans (S.goals_perm.trans ?_)
      have h2 := List.Perm.cons netGoal (hsplit.trans
        (List.Perm.append_right _ hblk_perm.symm))
      exact h2.trans (List.Perm.swap _ _ _)
    exact h1.cons_inv
  have hdisj_rem_other : ∀ z ∈ mguL.dom,
      GLPVar.writer z ∉ idGoalVars (netGoal ::
        (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k)) := by
    intro z hz hmem
    rcases WriterSubst.mem_dom_of_isWriterMGU hmguL hz with hzA | hzH
    · have hnd_gL : (gL.atom.vars ++ idGoalVars (listRemoveAt S.rL.goals gIdxL)).Nodup :=
        (idGoalVars_removeAt_perm hgIdxL_some).nodup_iff.mpr (List.nodup_append.mp hjoint_nd).1
      have hmem_rem : GLPVar.writer z ∈ idGoalVars (listRemoveAt S.rL.goals gIdxL) := by
        have hperm_vars : (idGoalVars (listRemoveAt S.rL.goals gIdxL)).Perm
            (netGoal.atom.vars ++
              (idGoalVars ((listRemoveAt (materializeLocal p.1 (c p)).res.goals d.step.goalIdx).map
                (fun g => ⟨(Sum.inl (p.1, g.id) : LiftedId Ag Id),
                  liftAtomMap (n := n) S.wl.apply g.atom⟩)) ++
               idGoalVars ((List.finRange n).flatMap
                (fun k => if k = i then [] else agBlock k)))) := by
          simpa [idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
            List.flatMap_append] using goalVars_perm_of_perm (hrem_perm.map IdAtom.atom)
        apply hperm_vars.symm.subset
        change GLPVar.writer z ∈ netGoal.atom.vars ++
          idGoalVars ((List.finRange n).flatMap (fun k => if k = i then [] else agBlock k)) at hmem
        rw [List.mem_append] at hmem
        rcases hmem with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h2)
      exact (List.nodup_append.mp hnd_gL).2.2 _ hzA _ hmem_rem rfl
    · have hmem_goals : GLPVar.writer z ∈ idGoalVars S.rL.goals := by
        have hsub_all : ∀ a ∈ (netGoal ::
            (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k)),
            a ∈ S.rL.goals := by
          intro a ha
          apply S.goals_perm.symm.subset
          rw [List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact List.mem_cons_self ..
          · rw [List.mem_flatMap] at ha
            rcases ha with ⟨k, hk, hak⟩
            by_cases hki : k = i
            · simp [hki] at hak
            · simp only [hki, ↓reduceIte] at hak
              exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, hk, hak⟩)
        rw [idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
          List.mem_flatMap] at hmem
        rcases hmem with ⟨at', hat', hz'⟩
        rw [List.mem_map] at hat'
        rcases hat' with ⟨ga, hga, rfl⟩
        exact List.mem_flatMap.mpr ⟨ga.atom, List.mem_map.mpr ⟨ga, hsub_all ga hga, rfl⟩, hz'⟩
      exact (varsApart_iff cL'.vars (idGoalVars S.rL.goals)).mp hapart_goalsL
        (.writer z) (List.mem_append_left _ hzH) (.writer z) hmem_goals rfl
  have hgoals_perm' : rL'.goals.Perm (netGoal ::
      (List.finRange n).flatMap (fun k =>
        (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
          ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩))) := by
    let agBlock' : Fin n →
        IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
      fun k => (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
        ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)
    have hag'_ne : ∀ k : Fin n, k ≠ i → agBlock' k = agBlock k := by
      intro k hk
      have hne : enum k ≠ p := fun h => hk (enum.injective (h.trans hip.symm))
      simp only [agBlock', agBlock, hc', Function.update_of_ne hne]
    have hag'_i : agBlock' i = substIdGoal
        ((listRemoveAt (materializeLocal p.1 (c p)).res.goals d.step.goalIdx).map
            (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩) ++
          bodyIdsL.zipWith IdAtom.mk cL'.body) mguL.toFun := by
      simp only [agBlock', hip, hc', Function.update_self, materializeLocal_of_true d.mat_eq,
        d.step.goals_eq]
      rw [← lift_substIdGoal S.wl p.1 _ d.step.mgu, List.map_append, hzip_lift]
    have hsplit' := perm_flatMap_finRange_split i agBlock'
    have hrest_eq : (List.finRange n).flatMap (fun k => if k = i then [] else agBlock' k) =
        (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k) := by
      refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
      by_cases hk : k = i
      · simp [hk]
      · simp [hk, hag'_ne k hk]
    have h1 : (listRemoveAt S.rL.goals gIdxL ++ bodyIdsL.zipWith IdAtom.mk cL'.body).Perm
        ((netGoal :: (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k)) ++
          ((listRemoveAt (materializeLocal p.1 (c p)).res.goals d.step.goalIdx).map
              (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩) ++
            bodyIdsL.zipWith IdAtom.mk cL'.body)) := by
      refine (hrem_perm.append_right _).trans ?_
      simp only [List.cons_append, List.append_assoc]
      apply List.Perm.cons
      exact List.perm_append_comm_assoc _ _ _
    have h2 : rL'.goals.Perm
        (substIdGoal (netGoal ::
            (List.finRange n).flatMap (fun k => if k = i then [] else agBlock k)) mguL.toFun ++
          substIdGoal ((listRemoveAt (materializeLocal p.1 (c p)).res.goals d.step.goalIdx).map
              (fun g => ⟨Sum.inl (p.1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩) ++
            bodyIdsL.zipWith IdAtom.mk cL'.body) mguL.toFun) := by
      simpa only [rL', substIdGoal_eq_map, List.map_append] using
        h1.map (fun g => (⟨g.id, g.atom.subst mguL.toFun⟩ :
          IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id)))
    rw [substIdGoal_eq_self_of_disj hdisj_rem_other, ← hag'_i] at h2
    refine h2.trans ?_
    simp only [List.cons_append]
    apply List.Perm.cons
    rw [← hrest_eq]
    exact List.perm_append_comm.trans hsplit'.symm
  refine ⟨
    { rL := rL'
      runL := runL'
      propL := hpropL'
      wl := S.wl
      netOutL := S.netOutL
      netInL := S.netInL
      netId := S.netId
      freshIdx := S.freshIdx
      goals_perm := hgoals_perm'
      subst_live := ?_
      netOut_res := fun k => by
        by_cases hkp : enum k = p
        · rw [hkp, hc', Function.update_self, materializeLocal_of_true d.mat_eq, d.netOut_eq]
          exact (hkp ▸ S.netOut_res k).mono hsub_left
        · rw [hc', Function.update_of_ne hkp]
          exact (S.netOut_res k).mono hsub_left
      netIn_res := fun k => by
        by_cases hkp : enum k = p
        · rw [hkp, hc', Function.update_self, materializeLocal_of_true d.mat_eq, d.netIn_eq]
          exact (hkp ▸ S.netIn_res k).mono hsub_left
        · rw [hc', Function.update_of_ne hkp]
          exact (S.netIn_res k).mono hsub_left
      wl_chain := fun x => (S.wl_chain x).mono hsub_left
      used_bound := ?_
      subst_dom_used := ?_
      wl_used := fun x hx =>
        ⟨let ⟨v, hv, hvb⟩ := (S.wl_used x hx).1; ⟨v, List.mem_append_left _ hv, hvb⟩,
         (S.wl_used x hx).2⟩ }⟩
  · intro q x t' hmap' hlive'
    by_cases hqp : q = p
    · subst hqp
      rw [hc', Function.update_self, materializeLocal_of_true d.mat_eq, d.step.subst_eq] at hmap'
      cases hold : (materializeLocal q.1 (c q)).res.subst.map x with
      | none =>
        rw [ReaderSubst.comp_map_of_none hold, ReaderSubst.ofWriterSubst_map] at hmap'
        have hlkL := S.wl.liftWriterSubst_lookup (n := n) d.step.mgu x
        rw [hmap', Option.map_some] at hlkL
        exact ((S.wl_chain x).toResolvesTo.mono hsub_left).trans
          (ResolvesTo.single (hsub_mguL _ _ hlkL))
      | some t₀ =>
        rw [ReaderSubst.comp_map_of_some hold, Option.some.injEq] at hmap'
        subst hmap'
        obtain ⟨u_x, hu_x, hub_x⟩ := S.subst_dom_used q x t₀ hold
        have hx_not_cL : ∀ v ∈ cL'.vars, v.base ≠ Sum.inl x := fun v hv hEq =>
          (varsApart_iff cL'.vars S.runL.usedVars).mp hapart_usedL v hv u_x hu_x
            (hEq.trans hub_x.symm)
        have hlive_prev : ReaderLive S.rL.subst S.rL.goals (Sum.inl x) :=
          readerLive_back_of_reduce hso0 S.runL stepL hpropL' hlive' hx_not_cL
        have hres0 : ResolvesTo S.rL.subst (Term.var (.reader (Sum.inl x)))
            (liftTermMap (n := n) S.wl.apply t₀) := S.subst_live q x t₀ hold hlive_prev
        have ht₀_used : ∀ y, GLPVar.reader y ∈ termVars t₀ →
            ∃ u ∈ S.runL.usedVars, u.base = Sum.inl y := by
          intro y hy
          have hxr_live := readerLive_in_live hlive_sub hcov hlive_prev
          have hall := (resolvesTo_vars_in_live hlive_sub hcov hres0
            (fun v hv => by
              simp only [termVars_var, List.mem_singleton] at hv; subst hv; exact hxr_live)
            (fun w hw => by simp [termVars_var] at hw)).1
          have hy_in : GLPVar.reader (Sum.inl y) ∈
              idGoalVars S.rL.goals ++ live.flatMap (fun p => termVars p.2) :=
            hall _ (by rw [liftTermMap_vars]; exact List.mem_map.mpr ⟨.reader y, hy, rfl⟩)
          exact hvars_used _ hy_in
        let mguA :=
          d.step.mgu.filterDom (fun z => decide (GLPVar.writer z ∈ d.step.goal.atom.vars))
        have ht₀_eq : t₀.subst (ReaderSubst.ofWriterSubst d.step.mgu).toFun =
            t₀.subst (ReaderSubst.ofWriterSubst mguA).toFun := by
          apply subst_congr_term
          intro v hv
          cases v with
          | writer _ => rfl
          | reader y =>
            cases hl : d.step.mgu.lookup y with
            | none =>
              have hnoneA : mguA.lookup y = none := by
                apply (mguA.lookup_eq_none_iff y).mpr
                intro hd
                rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hd
                rcases hd with ⟨⟨z, s⟩, hzs, rfl⟩
                have h1 := ((d.step.mgu.filterDom_bindings _ z s).mp hzs).1
                exact (d.step.mgu.lookup_eq_none_iff z).mp hl
                  (List.mem_map.mpr ⟨(z, s), h1, rfl⟩)
              rw [ReaderSubst.toFun_reader_of_none
                  (by rw [ReaderSubst.ofWriterSubst_map]; exact hl),
                ReaderSubst.toFun_reader_of_none
                  (by rw [ReaderSubst.ofWriterSubst_map]; exact hnoneA)]
            | some u =>
              have hmem_mgu := (d.step.mgu.lookup_eq_some_iff y u).mp hl
              have hy_dom : y ∈ d.step.mgu.dom := List.mem_map.mpr ⟨(y, u), hmem_mgu, rfl⟩
              have hy_in_a : GLPVar.writer y ∈ d.step.goal.atom.vars := by
                rcases WriterSubst.mem_dom_of_isWriterMGU d.step.is_mgu hy_dom with hA | hH
                · exact hA
                · obtain ⟨w₀, hw₀, hwb₀⟩ := ht₀_used y hv
                  have hyl : (GLPVar.writer y).map Sum.inl ∈ cL'.vars := by
                    rw [hcL'_vars]; exact List.mem_map_of_mem (List.mem_append_left _ hH)
                  exact False.elim ((varsApart_iff cL'.vars S.runL.usedVars).mp hapart_usedL
                    _ hyl w₀ hw₀ hwb₀.symm)
              have hmemA : (y, u) ∈ mguA.bindings :=
                (d.step.mgu.filterDom_bindings _ y u).mpr ⟨hmem_mgu, decide_eq_true hy_in_a⟩
              have hlA := (mguA.lookup_eq_some_iff y u).mpr hmemA
              rw [ReaderSubst.toFun_reader_of_some
                  (by rw [ReaderSubst.ofWriterSubst_map]; exact hl),
                ReaderSubst.toFun_reader_of_some
                  (by rw [ReaderSubst.ofWriterSubst_map]; exact hlA)]
        rw [ht₀_eq]
        refine (hres0.mono hsub_left).trans (resolvesTo_lift_comp S.wl
          (fun z => (S.wl_chain z).mono hsub_left) ?_ ?_ t₀)
        · intro y u hly
          have hmemA := (mguA.lookup_eq_some_iff y u).mp hly
          have hmem_mgu := ((d.step.mgu.filterDom_bindings _ y u).mp hmemA).1
          have hlk := (d.step.mgu.lookup_eq_some_iff y u).mpr hmem_mgu
          have hlkL := S.wl.liftWriterSubst_lookup (n := n) d.step.mgu y
          rw [hlk, Option.map_some] at hlkL
          exact hsub_mguL _ _ hlkL
        · intro y hy z u hlu hocc
          rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hy
          rcases hy with ⟨⟨y', s'⟩, hys', rfl⟩
          have hyA : GLPVar.writer y' ∈ d.step.goal.atom.vars :=
            of_decide_eq_true ((d.step.mgu.filterDom_bindings _ y' s').mp hys').2
          have hmemA := (mguA.lookup_eq_some_iff z u).mp hlu
          have hz_b := (d.step.mgu.filterDom_bindings _ z u).mp hmemA
          have hzA : GLPVar.writer z ∈ d.step.goal.atom.vars := of_decide_eq_true hz_b.2
          have hocc_H : GLPVar.reader y' ∈ c₀'.head.vars :=
            WriterSubst.mem_head_vars_of_unifier_rhs d.step.is_mgu.unifies hapart_ah hz_b.1
              hzA hocc
          exact (varsApart_iff _ _).mp hapart_ah (.writer y') hyA (.reader y') hocc_H rfl
    · rw [hc', Function.update_of_ne hqp] at hmap'
      obtain ⟨u_x, hu_x, hub_x⟩ := S.subst_dom_used q x t' hmap'
      have hx_not_cL : ∀ v ∈ cL'.vars, v.base ≠ Sum.inl x := fun v hv hEq =>
        (varsApart_iff cL'.vars S.runL.usedVars).mp hapart_usedL v hv u_x hu_x
          (hEq.trans hub_x.symm)
      have hlive_prev := readerLive_back_of_reduce hso0 S.runL stepL hpropL' hlive' hx_not_cL
      exact (S.subst_live q x t' hmap' hlive_prev).mono hsub_left
  · intro v hv
    change v ∈ S.runL.usedVars ++ cL'.vars at hv
    rw [List.mem_append] at hv
    rcases hv with h1 | h2
    · rcases S.used_bound v h1 with ⟨x, hvx, q, w, hw, hwx⟩ | h2
      · left; refine ⟨x, hvx, q, w, ?_, hwx⟩
        by_cases hqp : q = p
        · subst hqp; simp only [MaGLPRun.agentUsedVars_snoc_reduce, ↓reduceIte, List.mem_append]
          exact Or.inl hw
        · simp only [MaGLPRun.agentUsedVars_snoc_reduce, hqp, ↓reduceIte]; exact hw
      · exact Or.inr h2
    · left
      rw [hcL'_vars, List.mem_map] at h2
      rcases h2 with ⟨w, hw, rfl⟩
      refine ⟨w.base, by cases w <;> rfl, p, w, ?_, rfl⟩
      simp only [MaGLPRun.agentUsedVars_snoc_reduce, ↓reduceIte, List.mem_append]
      exact Or.inr hw
  · intro q x t' hmap'
    by_cases hqp : q = p
    · subst hqp
      rw [hc', Function.update_self, materializeLocal_of_true d.mat_eq, d.step.subst_eq] at hmap'
      cases hold : (materializeLocal q.1 (c q)).res.subst.map x with
      | some t₀ =>
        obtain ⟨v, hv, hvb⟩ := S.subst_dom_used q x t₀ hold
        exact ⟨v, List.mem_append_left _ hv, hvb⟩
      | none =>
        rw [ReaderSubst.comp_map_of_none hold, ReaderSubst.ofWriterSubst_map] at hmap'
        have hmem_b := (d.step.mgu.lookup_eq_some_iff x t').mp hmap'
        have hx_dom : x ∈ d.step.mgu.dom := List.mem_map.mpr ⟨(x, t'), hmem_b, rfl⟩
        rcases WriterSubst.mem_dom_of_isWriterMGU d.step.is_mgu hx_dom with hA | hH
        · by_cases hwlx : S.wl.fw x = Sum.inl x
          · have hxL : GLPVar.writer (Sum.inl x) ∈ idGoalVars S.rL.goals :=
              List.mem_flatMap.mpr ⟨gL.atom, List.mem_map.mpr ⟨gL, hgL_mem, rfl⟩, by
                rw [liftAtomMap_vars, ← hwlx]
                exact List.mem_map.mpr ⟨.writer x, hA, rfl⟩⟩
            obtain ⟨v, hv, hvb⟩ := hvars_used _ (List.mem_append_left _ hxL)
            exact ⟨v, List.mem_append_left _ hv, hvb⟩
          · obtain ⟨⟨v, hv, hvb⟩, _⟩ := S.wl_used x hwlx
            exact ⟨v, List.mem_append_left _ hv, hvb⟩
        · refine ⟨(GLPVar.writer x).map Sum.inl, List.mem_append_right _ ?_, rfl⟩
          rw [hcL'_vars]
          exact List.mem_map_of_mem (List.mem_append_left _ hH)
    · rw [hc', Function.update_of_ne hqp] at hmap'
      obtain ⟨v, hv, hvb⟩ := S.subst_dom_used q x t' hmap'
      exact ⟨v, List.mem_append_left _ hv, hvb⟩

/-- Simulation of a `Communicate p to q` maGLP step in the lifted system `L` via
`AsyncCGLPRun.replay_resolvesTo`. -/
theorem simState_step_comm [DecidableEq Ag] [DecidableEq V]
    {M : GLPProgram (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    {n : ℕ} {P : Finset Ag} (enum : Fin n ≃ P)
    {init c c' : Config P (MaGLPLocalState Ag AppFn AppRel V Id)}
    (hinit : MaGLPInitSO init)
    (prev : MaGLPRun M P init c) (S : SimState enum prev)
    (p q : P) (sp' sq' : MaGLPLocalState Ag AppFn AppRel V Id)
    (d : MaGLPCommStep p.1 q.1 (c p) (c q) sp' sq')
    (hself : p = q → sp' = sq')
    (hc' : c' = if p = q then Function.update c p sp'
      else Function.update (Function.update c p sp') q sq') :
    Nonempty (SimState enum (MaGLPRun.snoc prev (.comm p q sp' sq' d hself hc'))) := by
  have hso0 := liftedInitGoal_so hinit enum
  let j := enum.symm q
  have hjq : enum j = q := enum.apply_symm_apply q
  let gL : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨Sum.inl (q.1, d.goal.id), liftAtomMap (n := n) S.wl.apply d.goal.atom⟩
  let agBlock : Fin n →
      IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    fun k => (materializeLocal (enum k).1 (c (enum k))).res.goals.map (fun g =>
      ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)
  let netGoal : IdAtom (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
    ⟨Sum.inr S.netId, networkAtom (fun k => Term.var (.reader (S.netOutL k)))
      (fun k => Term.var (.writer (S.netInL k)))⟩
  have hgL_in_block : gL ∈ agBlock j := by
    simp only [agBlock, hjq, List.mem_map]
    exact ⟨d.goal, List.mem_of_getElem? d.goal_mem, rfl⟩
  have hgL_mem : gL ∈ S.rL.goals :=
    S.goals_perm.symm.subset (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨j, List.mem_finRange j, hgL_in_block⟩))
  obtain ⟨gIdxL, hgIdxL_lt, hgIdxL_eq⟩ := List.mem_iff_getElem.mp hgL_mem
  have hgIdxL_some : S.rL.goals[gIdxL]? = some gL :=
    List.getElem?_eq_some_iff.mpr ⟨hgIdxL_lt, hgIdxL_eq⟩
  have hx_occL : GLPVar.reader (Sum.inl d.var) ∈ gL.atom.vars := by
    rw [liftAtomMap_vars]
    exact List.mem_map.mpr ⟨.reader d.var, d.mem_goal, rfl⟩
  have hlive_x : ReaderLive S.rL.subst S.rL.goals (Sum.inl d.var) :=
    readerLive_of_mem_goals hgL_mem hx_occL
  have hres_x : ResolvesTo S.rL.subst (Term.var (.reader (Sum.inl d.var)))
      (liftTermMap (n := n) S.wl.apply d.term) :=
    S.subst_live p d.var d.term d.mem_subst hlive_x
  have hnotW : isWriterTerm d.term = false :=
    (materializeLocal p.1 (c p)).res.subst.not_writer d.var d.term d.mem_subst
  have hnotWL : isWriterTerm (liftTermMap (n := n) S.wl.apply d.term) = false := by
    rw [S.wl.liftTermMap_apply_isWriter]; exact hnotW
  obtain ⟨rL', runL', hpropL', husedL', hsubstL', hgoalsL'⟩ :=
    S.runL.replay_resolvesTo hso0 S.propL hgIdxL_some hx_occL hnotWL hres_x
  let sng := ReaderSubst.single d.var d.term hnotW
  let sngL := ReaderSubst.single (Sum.inl d.var) (liftTermMap (n := n) S.wl.apply d.term) hnotWL
  have hso_rL := asyncCGLP_so_preservation hso0 S.runL S.propL S.runL.length (le_refl _)
  rw [AsyncCGLPRun.resolventAt_last] at hso_rL
  have hnd_rL : (idGoalVars S.rL.goals).Nodup := (goalSatisfiesSO_iff _).mp hso_rL
  have hlift_sng_atom : liftAtomMap (n := n) S.wl.apply (d.goal.atom.subst sng.toFun) =
      gL.atom.subst sngL.toFun := by
    simp only [gL]
    cases d.goal.atom with
    | mk k r args =>
      simp only [liftAtomMap_mk, Atom.subst_mk]
      congr 1; funext idx
      refine liftTermMap_subst_eq S.wl.apply S.wl.apply sng.toFun sngL.toFun ?_ (args idx)
      intro v
      cases v with
      | writer y => rfl
      | reader y =>
        by_cases hy : y = d.var
        · subst hy; simp [sng, sngL, ReaderSubst.toFun_single_reader_self]
        · have hne : (Sum.inl y : LiftedVar Ag V) ≠ Sum.inl d.var :=
            fun h => hy (Sum.inl_injective h)
          simp [sng, sngL, ReaderSubst.toFun_single_reader_of_ne hy,
            ReaderSubst.toFun_single_reader_of_ne hne]
  have hq_goals_set : substIdGoal (materializeLocal q.1 (c q)).res.goals sng.toFun =
      (materializeLocal q.1 (c q)).res.goals.set d.goalIdx
        ⟨d.goal.id, d.goal.atom.subst sng.toFun⟩ := by
    have hnd_blk : (idGoalVars (agBlock j)).Nodup := by
      have hsplit := perm_flatMap_finRange_split j agBlock
      have hperm_vars : (idGoalVars S.rL.goals).Perm
          (netGoal.atom.vars ++ (idGoalVars (agBlock j) ++
            idGoalVars ((List.finRange n).flatMap
              (fun k => if k = j then [] else agBlock k)))) := by
        simpa [idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
          List.flatMap_append] using goalVars_perm_of_perm
            ((S.goals_perm.trans (List.Perm.cons netGoal hsplit)).map IdAtom.atom)
      exact (List.nodup_append.mp (List.nodup_append.mp
        (hperm_vars.nodup_iff.mp hnd_rL)).2.1).1
    have hnd_q : (idGoalVars (materializeLocal q.1 (c q)).res.goals).Nodup := by
      have hmap : idGoalVars (agBlock j) =
          (idGoalVars (materializeLocal q.1 (c q)).res.goals).map S.wl.apply := by
        simp only [agBlock, hjq, idGoalVars_eq_goalVars, idGoalToGoal_eq_map, goalVars_eq_flatMap,
          List.map_map, Function.comp_def, List.flatMap_map, List.map_flatMap]
        exact congrArg (fun g => (materializeLocal q.1 (c q)).res.goals.flatMap g)
          (funext fun ga => liftAtomMap_vars (n := n) S.wl.apply ga.atom)
      rw [hmap] at hnd_blk
      exact List.Nodup.of_map S.wl.apply hnd_blk
    apply List.ext_getElem?
    intro k
    by_cases hk : k = d.goalIdx
    · subst hk
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp d.goal_mem).1,
        substIdGoal_getElem?, d.goal_mem]
      rfl
    · rw [List.getElem?_set_ne (Ne.symm hk), substIdGoal_getElem?]
      cases hgk : (materializeLocal q.1 (c q)).res.goals[k]? with
      | none => rfl
      | some gb =>
        simp only [Option.map_some, Option.some.injEq]
        cases gb with
        | mk idb atb =>
          simp only [IdAtom.mk.injEq, true_and]
          have hnot_occ : GLPVar.reader d.var ∉ atb.vars := by
            intro hmem_b
            have hrem_nd : (d.goal.atom.vars ++
                idGoalVars (listRemoveAt (materializeLocal q.1 (c q)).res.goals d.goalIdx)).Nodup :=
              (idGoalVars_removeAt_perm d.goal_mem).nodup_iff.mpr hnd_q
            have hgb_rem : ⟨idb, atb⟩ ∈
                listRemoveAt (materializeLocal q.1 (c q)).res.goals d.goalIdx := by
              have aux : ∀ (l : IdGoal (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) Id)
                  (i₁ i₂ : ℕ) (x : IdAtom (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) Id),
                  i₁ ≠ i₂ → l[i₁]? = some x → x ∈ listRemoveAt l i₂ := by
                intro l
                induction l with
                | nil => intro _ _ _ _ h; simp at h
                | cons hd tl iht =>
                  intro i₁ i₂ x hne hx
                  cases i₂ with
                  | zero =>
                    cases i₁ with
                    | zero => exact False.elim (hne rfl)
                    | succ i₁' =>
                      simp only [List.getElem?_cons_succ] at hx
                      exact List.mem_of_getElem? hx
                  | succ i₂' =>
                    cases i₁ with
                    | zero =>
                      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                      subst hx; exact List.mem_cons_self ..
                    | succ i₁' =>
                      simp only [List.getElem?_cons_succ] at hx
                      exact List.mem_cons_of_mem _ (iht i₁' i₂' x (fun h => hne (by rw [h])) hx)
              exact aux _ k d.goalIdx ⟨idb, atb⟩ hk hgk
            exact (List.nodup_append.mp hrem_nd).2.2 _ d.mem_goal _
              (List.mem_flatMap.mpr ⟨atb, List.mem_map.mpr ⟨⟨idb, atb⟩, hgb_rem, rfl⟩, hmem_b⟩) rfl
          conv_rhs => rw [← Atom.subst_id atb]
          apply Atom.subst_congr
          intro v hv
          cases v with
          | writer _ => rfl
          | reader z =>
            have hz : z ≠ d.var := fun h => hnot_occ (h ▸ hv)
            rw [ReaderSubst.toFun_single_reader_of_ne hz]
  have hgoals_perm' : rL'.goals.Perm (netGoal ::
      (List.finRange n).flatMap (fun k =>
        (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
          ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩))) := by
    let agBlock' : Fin n →
        IdGoal (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) (LiftedId Ag Id) :=
      fun k => (materializeLocal (enum k).1 (c' (enum k))).res.goals.map (fun g =>
        ⟨Sum.inl ((enum k).1, g.id), liftAtomMap (n := n) S.wl.apply g.atom⟩)
    have hag'_ne : ∀ k : Fin n, k ≠ j → agBlock' k = agBlock k := by
      intro k hk
      have hne_q : enum k ≠ q := fun h => hk (enum.injective (h.trans hjq.symm))
      by_cases hkp : enum k = p
      · have hpq : p ≠ q := fun h => hne_q (hkp.trans h)
        have hpq1 : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
        simp only [agBlock', agBlock, hkp, hc', hpq, ↓reduceIte, Function.update_of_ne hpq,
          Function.update_self, materializeLocal_of_true d.mat_p_eq, d.goals_p_eq, hpq1]
      · by_cases hpq : p = q
        · simp only [agBlock', agBlock, hc', hpq, ↓reduceIte, Function.update_of_ne hne_q]
        · simp only [agBlock', agBlock, hc', hpq, ↓reduceIte, Function.update_of_ne hne_q,
            Function.update_of_ne hkp]
    have hag'_j : agBlock' j =
        (agBlock j).set d.goalIdx ⟨gL.id, gL.atom.subst sngL.toFun⟩ := by
      have hcq' : materializeLocal q.1 (c' q) = sq' := by
        by_cases hpq : p = q
        · subst hpq
          simp only [hc', ↓reduceIte, Function.update_self, hself rfl,
            materializeLocal_of_true d.mat_q_eq]
        · simp only [hc', hpq, ↓reduceIte, Function.update_self,
            materializeLocal_of_true d.mat_q_eq]
      simp only [agBlock', agBlock, hjq, hcq', d.goals_q_eq]
      have hsng_eq : ReaderSubst.single d.var d.term
          ((materializeLocal p.1 (c p)).res.subst.not_writer d.var d.term d.mem_subst) = sng := rfl
      rw [hsng_eq, hq_goals_set, List.map_set, hlift_sng_atom]
    have hsplit := perm_flatMap_finRange_split j agBlock
    have hsplit' := perm_flatMap_finRange_split j agBlock'
    have hrest_eq : (List.finRange n).flatMap (fun k => if k = j then [] else agBlock' k) =
        (List.finRange n).flatMap (fun k => if k = j then [] else agBlock k) := by
      refine congrArg (fun g => (List.finRange n).flatMap g) (funext fun k => ?_)
      by_cases hk : k = j
      · simp [hk]
      · simp [hk, hag'_ne k hk]
    have hperm_mid : S.rL.goals.Perm (agBlock j ++ (netGoal ::
        (List.finRange n).flatMap (fun k => if k = j then [] else agBlock k))) := by
      refine S.goals_perm.trans ((List.Perm.cons netGoal hsplit).trans ?_)
      exact List.perm_middle.symm
    have hlt_j : d.goalIdx < (agBlock j).length := by
      simp only [agBlock, hjq, List.length_map]
      exact (List.getElem?_eq_some_iff.mp d.goal_mem).1
    have hget_mid : (agBlock j ++ (netGoal ::
        (List.finRange n).flatMap (fun k => if k = j then [] else agBlock k)))[d.goalIdx]? =
        some gL := by
      rw [List.getElem?_append_left hlt_j]
      simp only [agBlock, hjq, List.getElem?_map, d.goal_mem, Option.map_some, gL]
    have hset_perm := perm_set_of_getElem? (b := ⟨gL.id, gL.atom.subst sngL.toFun⟩)
      hperm_mid hgIdxL_some hget_mid
    rw [← hgoalsL', List.set_append_left _ _ hlt_j, ← hag'_j] at hset_perm
    refine hset_perm.trans ?_
    rw [← hrest_eq]
    exact List.perm_middle.trans (List.Perm.cons netGoal hsplit'.symm)
  have hlive_back : ∀ y : LiftedVar Ag V, ReaderLive rL'.subst rL'.goals y →
      ReaderLive S.rL.subst S.rL.goals y := by
    intro y hy
    rcases (readerLive_iff ..).mp hy with ⟨g', hg', u, hu, hreach⟩
    rw [hsubstL'] at hreach
    rw [hgoalsL'] at hg'
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hg'
    by_cases hki : k = gIdxL
    · subst hki
      rw [List.getElem_set_self] at hk_eq
      subst hk_eq
      rw [Atom.vars_subst, List.mem_flatMap] at hu
      rcases hu with ⟨w, hw, huw⟩
      cases w with
      | writer _ => simp [ReaderSubst.toFun_writer, termVars_var] at huw
      | reader z =>
        by_cases hz : z = Sum.inl d.var
        · subst hz
          rw [ReaderSubst.toFun_single_reader_self] at huw
          obtain ⟨v₀, hv₀, hr₀⟩ := ReaderReach.of_resolvesTo hres_x huw
          simp only [termVars_var, List.mem_singleton, GLPVar.reader.injEq] at hv₀
          subst hv₀
          exact (readerLive_iff ..).mpr ⟨gL, hgL_mem, Sum.inl d.var, hw, hr₀.trans hreach⟩
        · rw [ReaderSubst.toFun_single_reader_of_ne hz, termVars_var, List.mem_singleton,
            GLPVar.reader.injEq] at huw
          subst huw
          exact (readerLive_iff ..).mpr ⟨gL, hgL_mem, u, hw, hreach⟩
    · rw [List.getElem_set_ne (Ne.symm hki)] at hk_eq
      have hmem_orig : g' ∈ S.rL.goals :=
        hk_eq ▸ List.getElem_mem (by rw [List.length_set] at hk_lt; exact hk_lt)
      exact (readerLive_iff ..).mpr ⟨g', hmem_orig, u, hu, hreach⟩
  have hsubst_sub : ∀ (r : P) (x : AgentVar Ag V)
      (t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V))),
      (materializeLocal r.1 (c' r)).res.subst.map x = some t →
      (materializeLocal r.1 (c r)).res.subst.map x = some t := by
    intro r x t hm
    by_cases hrp : r = p
    · subst hrp
      by_cases hpq : r = q
      · subst hpq
        simp only [hc', ↓reduceIte, Function.update_self, materializeLocal_of_true d.mat_p_eq,
          d.subst_p_eq] at hm
        by_cases hxv : x = d.var
        · subst hxv; rw [ReaderSubst.erase_map_self] at hm; cases hm
        · rwa [ReaderSubst.erase_map_of_ne _ hxv] at hm
      · simp only [hc', hpq, ↓reduceIte, Function.update_of_ne hpq, Function.update_self,
          materializeLocal_of_true d.mat_p_eq, d.subst_p_eq] at hm
        by_cases hxv : x = d.var
        · subst hxv; rw [ReaderSubst.erase_map_self] at hm; cases hm
        · rwa [ReaderSubst.erase_map_of_ne _ hxv] at hm
    · by_cases hrq : r = q
      · subst hrq
        have hpq : p ≠ r := Ne.symm hrp
        have hpq1 : p.1 ≠ r.1 := fun h => hpq (Subtype.ext h)
        simp only [hc', hpq, ↓reduceIte, Function.update_self,
          materializeLocal_of_true d.mat_q_eq, d.subst_q_eq, hpq1] at hm
        exact hm
      · by_cases hpq : p = q
        · simp only [hc', hpq, ↓reduceIte, Function.update_of_ne hrq] at hm; exact hm
        · simp only [hc', hpq, ↓reduceIte, Function.update_of_ne hrq,
            Function.update_of_ne hrp] at hm; exact hm
  have hnetOut_eq : ∀ k : Fin n,
      (materializeLocal (enum k).1 (c' (enum k))).netOutVar =
      (materializeLocal (enum k).1 (c (enum k))).netOutVar := by
    intro k
    by_cases hkp : enum k = p
    · rw [hkp]
      by_cases hpq : p = q
      · subst hpq; simp [hc', materializeLocal_of_true d.mat_p_eq, d.netOut_p_eq]
      · simp [hc', hpq, materializeLocal_of_true d.mat_p_eq, d.netOut_p_eq]
    · by_cases hkq : enum k = q
      · rw [hkq]
        have hpq : p ≠ q := fun h => hkp (hkq.trans h.symm)
        simp [hc', hpq, materializeLocal_of_true d.mat_q_eq, d.netOut_q_eq]
      · by_cases hpq : p = q
        · simp [hc', hpq, Function.update_of_ne hkq]
        · simp [hc', hpq, Function.update_of_ne hkq, Function.update_of_ne hkp]
  have hnetIn_eq : ∀ k : Fin n,
      (materializeLocal (enum k).1 (c' (enum k))).netInVar =
      (materializeLocal (enum k).1 (c (enum k))).netInVar := by
    intro k
    by_cases hkp : enum k = p
    · rw [hkp]
      by_cases hpq : p = q
      · subst hpq; simp [hc', materializeLocal_of_true d.mat_p_eq, d.netIn_p_eq]
      · simp [hc', hpq, materializeLocal_of_true d.mat_p_eq, d.netIn_p_eq]
    · by_cases hkq : enum k = q
      · rw [hkq]
        have hpq : p ≠ q := fun h => hkp (hkq.trans h.symm)
        simp [hc', hpq, materializeLocal_of_true d.mat_q_eq, d.netIn_q_eq]
      · by_cases hpq : p = q
        · simp [hc', hpq, Function.update_of_ne hkq]
        · simp [hc', hpq, Function.update_of_ne hkq, Function.update_of_ne hkp]
  exact ⟨
    { rL := rL'
      runL := runL'
      propL := hpropL'
      wl := S.wl
      netOutL := S.netOutL
      netInL := S.netInL
      netId := S.netId
      freshIdx := S.freshIdx
      goals_perm := hgoals_perm'
      subst_live := fun r x t hm hl => hsubstL'.symm ▸
        S.subst_live r x t (hsubst_sub r x t hm) (hlive_back _ hl)
      netOut_res := fun k => by rw [hsubstL', hnetOut_eq k]; exact S.netOut_res k
      netIn_res := fun k => by rw [hsubstL', hnetIn_eq k]; exact S.netIn_res k
      wl_chain := fun x => by rw [hsubstL']; exact S.wl_chain x
      used_bound := fun v hv => S.used_bound v (husedL' ▸ hv)
      subst_dom_used := fun r x t hm => by
        rw [husedL']; exact S.subst_dom_used r x t (hsubst_sub r x t hm)
      wl_used := fun x hx => by rw [husedL']; exact S.wl_used x hx }⟩

end Simulation

end Papers.arxiv_2607_21189
