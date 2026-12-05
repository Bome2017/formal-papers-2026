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

public import Papers.arxiv_2607_21189.MaGLPLiftedMGU

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Basic

/-!
# Agent-Clause Lifting and First-Clause Preservation for the Lifted System `L`

This module lifts agent-local `Reduce` steps (writer MGUs and `first_clause` priority) from
`MaGLPLang` into `LiftedLang` along a `WriterLift`:

- `exists_perm_disjoint`, `exists_extend_inj_on_finset`: finite-set injection/permutation helpers
  on infinite variable types.
- `liftRenaming`: lifts a `GLPRenaming (AgentVar Ag V)` to `GLPRenaming (LiftedVar Ag V)`.
- `WriterLift.liftWriterSubst`: lifts a `MaGLPLang` writer substitution into `LiftedLang`.
- `WriterLift.lift_isWriterMGU`: preserves `IsWriterMGU` along a `WriterLift` under
  `VarsApart a.vars h.vars` and `[Infinite (AgentVar Ag V)]`.
- `WriterLift.lift_not_canReduceWith`: preserves `¬ CanReduceWith` (hence `first_clause` priority)
  from `MaGLPLang` to `LiftedLang` under `[Infinite (AgentVar Ag V)]`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v w

section AgentReduceLift

variable {Ag : Type u} {AppFn : ℕ → Type u} {AppRel : ℕ → Type v} {V : Type w} {n : ℕ}

/-- In an infinite type, any finite set `s` can be mapped off a finite forbidden set via a global
permutation `Equiv.Perm α`. -/
theorem exists_perm_disjoint {α : Type*} [Infinite α]
    (s forbidden : Finset α) :
    ∃ e : Equiv.Perm α, ∀ x ∈ s, e x ∉ forbidden := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Equiv.refl α, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert a s ha ih =>
    obtain ⟨e₀, he₀⟩ := ih
    by_cases hfa : e₀ a ∉ forbidden
    · refine ⟨e₀, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hfa
      · exact he₀ x hxs
    · obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset
        (forbidden ∪ s.image e₀ ∪ {e₀ a})
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton, not_or,
        not_exists, not_and] at hb
      refine ⟨Equiv.swap (e₀ a) b * e₀, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left]
        exact hb.1.1
      · have hne1 : e₀ x ≠ e₀ a := fun h => ha (e₀.injective h ▸ hxs)
        have hne2 : e₀ x ≠ b := fun h => hb.1.2 x hxs h
        simp only [Equiv.Perm.coe_mul, Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact he₀ x hxs

/-- Finite-set injection helper: given an infinite type `β`, a finite set `S : Finset α`, a
subset `K` with an existing injection `f₀ : α → β` on `K`, and a finite forbidden set `F`,
there is a map `f : α → β` agreeing with `f₀` on `K`, mapping `S \ K` outside `F`, and injective
on `S`. -/
theorem exists_extend_inj_on_finset {α β : Type*} [Infinite β]
    (S K : Finset α) (F : Finset β) (f₀ : α → β)
    (hinj₀ : ∀ x ∈ K, ∀ y ∈ K, f₀ x = f₀ y → x = y) :
    ∃ f : α → β,
      (∀ x ∈ K, f x = f₀ x) ∧
      (∀ x ∈ S, x ∉ K → f x ∉ F) ∧
      (∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y) := by
  classical
  suffices h : ∀ (T : Finset α),
      ∃ f : α → β,
        (∀ x ∈ K, f x = f₀ x) ∧
        (∀ x ∈ T, x ∉ K → f x ∉ F) ∧
        (∀ x ∈ K ∪ T, ∀ y ∈ K ∪ T, f x = f y → x = y) by
    obtain ⟨f, h1, h2, h3⟩ := h S
    exact ⟨f, h1, h2, fun x hx y hy => h3 x (Finset.mem_union_right _ hx)
      y (Finset.mem_union_right _ hy)⟩
  intro T
  induction T using Finset.induction with
  | empty =>
    refine ⟨f₀, fun _ _ => rfl, fun _ h => False.elim (Finset.notMem_empty _ h), ?_⟩
    intro x hx y hy hEq
    rw [Finset.union_empty] at hx hy
    exact hinj₀ x hx y hy hEq
  | @insert a T ha ih =>
    obtain ⟨f, hK, hout, hinj⟩ := ih
    by_cases haK : a ∈ K
    · refine ⟨f, hK, ?_, ?_⟩
      · intro x hx hxK
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · exact False.elim (hxK haK)
        · exact hout x hxT hxK
      · have hEqU : K ∪ insert a T = K ∪ T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · intro h
            rcases h with h1 | rfl | h2
            · exact Or.inl h1
            · exact Or.inl haK
            · exact Or.inr h2
          · intro h
            rcases h with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (Or.inr h2)
        rw [hEqU]; exact hinj
    · obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (F ∪ (K ∪ T).image f)
      rw [Finset.mem_union, not_or] at hb
      let f' : α → β := fun x => if x = a then b else f x
      refine ⟨f', ?_, ?_, ?_⟩
      · intro x hx
        have hxa : x ≠ a := fun h => haK (h ▸ hx)
        simp only [f', hxa, ↓reduceIte]
        exact hK x hx
      · intro x hx hxK
        rcases Finset.mem_insert.mp hx with rfl | hxT
        · simp only [f', ↓reduceIte]; exact hb.1
        · have hxa : x ≠ a := fun h => ha (h ▸ hxT)
          simp only [f', hxa, ↓reduceIte]; exact hout x hxT hxK
      · intro x hx y hy hEq
        have hx' : x = a ∨ x ∈ K ∪ T := by
          simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
        have hy' : y = a ∨ y ∈ K ∪ T := by
          simp only [Finset.mem_union, Finset.mem_insert] at hy ⊢; tauto
        have hne_of_mem : ∀ z ∈ K ∪ T, z ≠ a := by
          intro z hz hza
          subst hza
          rcases Finset.mem_union.mp hz with h1 | h2
          · exact haK h1
          · exact ha h2
        rcases hx' with hxa | hxU <;> rcases hy' with hya | hyU
        · exact hxa.trans hya.symm
        · have hny := hne_of_mem y hyU
          rw [hxa] at hEq
          simp only [f', ↓reduceIte, hny] at hEq
          exact False.elim (hb.2 (Finset.mem_image.mpr ⟨y, hyU, hEq.symm⟩))
        · have hnx := hne_of_mem x hxU
          rw [hya] at hEq
          simp only [f', hnx, ↓reduceIte] at hEq
          exact False.elim (hb.2 (Finset.mem_image.mpr ⟨x, hxU, hEq⟩))
        · have hnx := hne_of_mem x hxU
          have hny := hne_of_mem y hyU
          simp only [f', hnx, hny, ↓reduceIte] at hEq
          exact hinj x hxU y hyU hEq

private theorem unliftTermMap_vars {α β : Type*} (f : α → β)
    (t : (LiftedLang Ag AppFn AppRel n).Term α) :
    termVars (unliftTermMap (n := n) f t) = (termVars t).map f := by
  induction t with
  | var v => rfl
  | func g ts ih =>
    simp only [unliftTermMap_func, termVars_func, List.map_flatMap]
    exact congrArg (fun h => (List.finRange _).flatMap h) (funext fun i => ih i)

private theorem unliftTermMap_inj_on {α β : Type*} (f : α → β) (S : List α)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    {s₁ s₂ : (LiftedLang Ag AppFn AppRel n).Term α}
    (hs₁ : ∀ v ∈ termVars s₁, v ∈ S) (hs₂ : ∀ v ∈ termVars s₂, v ∈ S)
    (hEq : unliftTermMap (n := n) f s₁ = unliftTermMap (n := n) f s₂) :
    s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | var v₁ =>
    cases s₂ with
    | var v₂ =>
      simp only [unliftTermMap_var, Term.var.injEq] at hEq
      exact congrArg Term.var (hinj v₁ (hs₁ v₁ (by simp [termVars_var]))
        v₂ (hs₂ v₂ (by simp [termVars_var])) hEq)
    | func _ _ => simp at hEq
  | func g₁ ts₁ ih =>
    cases s₂ with
    | var _ => simp at hEq
    | func g₂ ts₂ =>
      simp only [unliftTermMap_func] at hEq
      injection hEq with hk hg hts
      subst hk
      have hg' : g₁ = g₂ := eq_of_heq hg
      have hts' := eq_of_heq hts
      subst hg'
      congr 1
      funext i
      exact ih i (s₂ := ts₂ i)
        (fun v hv => hs₁ v (by
          rw [termVars_func, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, hv⟩))
        (fun v hv => hs₂ v (by
          rw [termVars_func, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, hv⟩))
        (congrFun hts' i)

private theorem liftTermMap_inj_on {α β : Type*} (f : α → β) (S : List α)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y)
    {s₁ s₂ : (MaGLPLang Ag AppFn AppRel).Term α}
    (hs₁ : ∀ v ∈ termVars s₁, v ∈ S) (hs₂ : ∀ v ∈ termVars s₂, v ∈ S)
    (hEq : liftTermMap (n := n) f s₁ = liftTermMap (n := n) f s₂) :
    s₁ = s₂ := by
  induction s₁ generalizing s₂ with
  | var v₁ =>
    cases s₂ with
    | var v₂ =>
      simp only [liftTermMap_var, Term.var.injEq] at hEq
      exact congrArg Term.var (hinj v₁ (hs₁ v₁ (by simp [termVars_var]))
        v₂ (hs₂ v₂ (by simp [termVars_var])) hEq)
    | func _ _ => simp at hEq
  | func g₁ ts₁ ih =>
    cases s₂ with
    | var _ => simp at hEq
    | func g₂ ts₂ =>
      simp only [liftTermMap_func] at hEq
      injection hEq with hk hg hts
      subst hk
      have hg' : g₁ = g₂ := eq_of_heq hg
      have hts' := eq_of_heq hts
      subst hg'
      congr 1
      funext i
      exact ih i (s₂ := ts₂ i)
        (fun v hv => hs₁ v (by
          rw [termVars_func, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, hv⟩))
        (fun v hv => hs₂ v (by
          rw [termVars_func, List.mem_flatMap]
          exact ⟨i, List.mem_finRange i, hv⟩))
        (congrFun hts' i)

private theorem filterDom_toFun_of_true {L : Language.{u, v}} {α : Type w} [DecidableEq α]
    (τ : WriterSubst L α) (p : α → Bool) {x : α} (hp : p x = true) :
    (τ.filterDom p).toFun (.writer x) = τ.toFun (.writer x) := by
  cases hl : τ.lookup x with
  | none =>
    have hnot : x ∉ (τ.filterDom p).dom := by
      intro hmem
      rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hmem
      rcases hmem with ⟨⟨y, s⟩, hys, rfl⟩
      have h1 := ((τ.filterDom_bindings p y s).mp hys).1
      exact (τ.lookup_eq_none_iff y).mp hl (List.mem_map.mpr ⟨(y, s), h1, rfl⟩)
    rw [WriterSubst.toFun_writer_of_not_mem hnot,
      WriterSubst.toFun_writer_of_not_mem ((τ.lookup_eq_none_iff x).mp hl)]
  | some s =>
    have hmem : (x, s) ∈ (τ.filterDom p).bindings :=
      (τ.filterDom_bindings p x s).mpr ⟨(τ.lookup_eq_some_iff x s).mp hl, hp⟩
    rw [WriterSubst.toFun_writer_of_mem hmem,
      WriterSubst.toFun_writer_of_mem ((τ.lookup_eq_some_iff x s).mp hl)]

/-- Lift a `GLPRenaming (AgentVar Ag V)` to `GLPRenaming (LiftedVar Ag V)` fixing all fresh
`Sum.inr k` variables. -/
def liftRenaming (ρ : GLPRenaming (AgentVar Ag V)) : GLPRenaming (LiftedVar Ag V) where
  onBase
    | .inl x => .inl (ρ.onBase x)
    | .inr k => .inr k
  injective := by
    intro a b h
    cases a <;> cases b <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl (ρ.injective h)
    · exact congrArg Sum.inr h

theorem liftRenaming_apply_inl (ρ : GLPRenaming (AgentVar Ag V)) (v : GLPVar (AgentVar Ag V)) :
    (liftRenaming ρ).apply (v.map Sum.inl) = (ρ.apply v).map Sum.inl := by
  cases v <;> rfl

theorem liftRenaming_relabel_atom (ρ : GLPRenaming (AgentVar Ag V)) (wl : WriterLift Ag V)
    (a : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)))
    (hfix : ∀ v ∈ (a.relabel ρ.apply).vars, wl.apply v = v.map Sum.inl) :
    (liftAtomMap (n := n) (GLPVar.map Sum.inl) a).relabel (liftRenaming ρ).apply =
      liftAtomMap (n := n) wl.apply (a.relabel ρ.apply) := by
  have hterm : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
      (∀ v ∈ termVars (t.relabel ρ.apply), wl.apply v = v.map Sum.inl) →
      (liftTermMap (n := n) (GLPVar.map Sum.inl) t).relabel (liftRenaming ρ).apply =
        liftTermMap (n := n) wl.apply (t.relabel ρ.apply) := by
    intro t
    induction t with
    | var v =>
      intro hv
      simp only [liftTermMap_var, Term.relabel, liftRenaming_apply_inl]
      exact congrArg Term.var (hv (ρ.apply v) (by simp [Term.relabel, termVars_var])).symm
    | func g ts ih =>
      intro hv
      simp only [liftTermMap_func, Term.relabel]
      congr 1; funext j
      exact ih j (fun v hmem => hv v (by
        simp only [Term.relabel, termVars_func, List.mem_flatMap]
        exact ⟨j, List.mem_finRange j, hmem⟩))
  cases a with
  | mk k r args =>
    change Atom.mk k (LiftedRel.base r) (fun i => (liftTermMap _ (args i)).relabel _) =
      Atom.mk k (LiftedRel.base r) (fun i => liftTermMap _ ((args i).relabel _))
    congr 1; funext i
    exact hterm (args i) (fun v hv => hfix v (Atom.mem_vars.mpr ⟨i, hv⟩))

theorem liftRenaming_relabel_clause_head (ρ : GLPRenaming (AgentVar Ag V)) (wl : WriterLift Ag V)
    (c : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)))
    (hfix : ∀ v ∈ (c.relabel ρ.apply).vars, wl.apply v = v.map Sum.inl) :
    ((liftClause (n := n) c).relabel (liftRenaming ρ).apply).head =
      liftAtomMap (n := n) wl.apply (c.relabel ρ.apply).head :=
  liftRenaming_relabel_atom ρ wl c.head (fun v hv => hfix v (List.mem_append_left _ hv))

theorem liftRenaming_relabel_clause_body (ρ : GLPRenaming (AgentVar Ag V)) (wl : WriterLift Ag V)
    (c : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)))
    (hfix : ∀ v ∈ (c.relabel ρ.apply).vars, wl.apply v = v.map Sum.inl) :
    ((liftClause (n := n) c).relabel (liftRenaming ρ).apply).body =
      (c.relabel ρ.apply).body.map (liftAtomMap (n := n) wl.apply) := by
  simp only [liftClause_body, Clause.relabel_body, relabelGoal_eq_map, List.map_map]
  refine List.map_congr_left (fun a ha => ?_)
  exact liftRenaming_relabel_atom ρ wl a (fun v hv => hfix v (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a.relabel ρ.apply, List.mem_map.mpr ⟨a, ha, rfl⟩, hv⟩)))

/-- Lift a `MaGLPLang` writer substitution `σ` into `LiftedLang` along a `WriterLift`. -/
def WriterLift.liftWriterSubst (wl : WriterLift Ag V)
    (σ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)) :
    WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) where
  bindings := σ.bindings.map (fun p => (wl.fw p.1, liftTermMap (n := n) wl.apply p.2))
  not_writer := by
    intro p hp
    rw [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    rw [wl.liftTermMap_apply_isWriter]
    exact σ.not_writer q hq
  joint_so := by
    have hflat : (σ.bindings.map (fun p => (wl.fw p.1, liftTermMap (n := n) wl.apply p.2))).flatMap
        (fun p => GLPVar.writer p.1 :: termVars p.2) =
        (σ.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)).map wl.apply := by
      induction σ.bindings with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.map_append, liftTermMap_vars, ih]
        rfl
    rw [hflat]
    exact σ.joint_so.map wl.apply_injective

theorem WriterLift.liftWriterSubst_lookup [DecidableEq Ag] [DecidableEq V] (wl : WriterLift Ag V)
    (σ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)) (x : AgentVar Ag V) :
    (wl.liftWriterSubst (n := n) σ).lookup (wl.fw x) =
      (σ.lookup x).map (liftTermMap (n := n) wl.apply) := by
  cases hl : σ.lookup x with
  | none =>
    apply ((wl.liftWriterSubst (n := n) σ).lookup_eq_none_iff _).mpr
    intro hdom
    rw [WriterSubst.dom_eq_map_fst, WriterLift.liftWriterSubst, List.map_map] at hdom
    rw [List.mem_map] at hdom
    rcases hdom with ⟨⟨y, t⟩, hyt, hEq⟩
    have hyx : y = x := wl.fw_inj hEq
    subst hyx
    have := (σ.lookup_eq_none_iff y).mp hl
    exact this (List.mem_map.mpr ⟨(y, t), hyt, rfl⟩)
  | some t =>
    simp only [Option.map_some]
    apply ((wl.liftWriterSubst (n := n) σ).lookup_eq_some_iff _ _).mpr
    exact List.mem_map.mpr ⟨(x, t), (σ.lookup_eq_some_iff x t).mp hl, rfl⟩

theorem WriterLift.liftWriterSubst_toFun_apply [DecidableEq Ag] [DecidableEq V]
    (wl : WriterLift Ag V)
    (σ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V))
    (v : GLPVar (AgentVar Ag V)) :
    (wl.liftWriterSubst (n := n) σ).toFun (wl.apply v) =
      liftTermMap (n := n) wl.apply (σ.toFun v) := by
  cases v with
  | reader y => rfl
  | writer x =>
    simp only [WriterLift.apply_writer]
    cases hl : σ.lookup x with
    | none =>
      have h1 := wl.liftWriterSubst_lookup (n := n) σ x
      rw [hl] at h1
      rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff x).mp hl),
        WriterSubst.toFun_writer_of_not_mem (((wl.liftWriterSubst (n := n) σ).lookup_eq_none_iff
          _).mp h1)]
      rfl
    | some t =>
      have h1 := wl.liftWriterSubst_lookup (n := n) σ x
      rw [hl, Option.map_some] at h1
      rw [WriterSubst.toFun_writer_of_mem ((σ.lookup_eq_some_iff x t).mp hl),
        WriterSubst.toFun_writer_of_mem
          (((wl.liftWriterSubst (n := n) σ).lookup_eq_some_iff _ _).mp h1)]

/-- Lift `IsWriterMGU a h σ` along a `WriterLift` for variable-apart atoms `a` and `h` under
`[Infinite (AgentVar Ag V)]`. -/
theorem WriterLift.lift_isWriterMGU [DecidableEq Ag] [DecidableEq V]
    [Infinite (AgentVar Ag V)] (wl : WriterLift Ag V)
    {a h : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))}
    {σ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V)}
    (hapart : VarsApart a.vars h.vars)
    (hmgu : IsWriterMGU a h σ) :
    IsWriterMGU (liftAtomMap (n := n) wl.apply a) (liftAtomMap (n := n) wl.apply h)
      (wl.liftWriterSubst (n := n) σ) := by
  let aL := liftAtomMap (n := n) wl.apply a
  let hL := liftAtomMap (n := n) wl.apply h
  let σL := wl.liftWriterSubst (n := n) σ
  refine (isWriterMGU_iff _ _ _).mpr ⟨?_, ?_⟩
  · have hcomm : ∀ e : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)),
        (liftAtomMap (n := n) wl.apply e).subst σL.toFun =
          liftAtomMap (n := n) wl.apply (e.subst σ.toFun) := by
      intro e
      cases e with
      | mk k r args =>
        rw [liftAtomMap_subst, Atom.subst_mk, liftAtomMap_mk]
        congr 1; funext i
        exact (liftTermMap_subst_eq wl.apply wl.apply σ.toFun σL.toFun
          (wl.liftWriterSubst_toFun_apply σ) (args i)).symm
    rw [hcomm a, hcomm h, hmgu.unifies]
  · intro τL hτL
    rw [moreGeneralWriterSubst_iff]
    refine ⟨τL, fun v => ?_⟩
    cases v with
    | reader _ => rfl
    | writer z =>
      cases hl : σL.lookup z with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((σL.lookup_eq_none_iff z).mp hl)]; rfl
      | some tL =>
        have hmem_σL := (σL.lookup_eq_some_iff z tL).mp hl
        rw [WriterSubst.toFun_writer_of_mem hmem_σL]
        rw [show σL.bindings = σ.bindings.map (fun p => (wl.fw p.1, liftTermMap wl.apply p.2))
          from rfl, List.mem_map] at hmem_σL
        rcases hmem_σL with ⟨⟨x, t⟩, hxt, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        let keep : LiftedVar Ag V → Bool := fun u =>
          decide (GLPVar.writer u ∈ aL.vars ∨ GLPVar.writer u ∈ hL.vars)
        let τL₁ := τL.filterDom keep
        have hτL₁_agree : ∀ u, (GLPVar.writer u ∈ aL.vars ∨ GLPVar.writer u ∈ hL.vars) →
            τL₁.toFun (.writer u) = τL.toFun (.writer u) :=
          fun u hu => filterDom_toFun_of_true τL keep (decide_eq_true hu)
        have hτL₁_unif : aL.subst τL₁.toFun = hL.subst τL₁.toFun := by
          have hA : aL.subst τL₁.toFun = aL.subst τL.toFun :=
            Atom.subst_congr (fun v hv => by
              cases v with
              | reader _ => rfl
              | writer u => exact hτL₁_agree u (Or.inl hv))
          have hH : hL.subst τL₁.toFun = hL.subst τL.toFun :=
            Atom.subst_congr (fun v hv => by
              cases v with
              | reader _ => rfl
              | writer u => exact hτL₁_agree u (Or.inr hv))
          rw [hA, hH, hτL]
        let ahBases : Finset (AgentVar Ag V) := (a.vars ++ h.vars).toFinset.image GLPVar.base
        let KW : Finset (LiftedVar Ag V) := ahBases.image wl.fw
        let KR : Finset (LiftedVar Ag V) := ahBases.image Sum.inl
        let allLiftedVars : List (GLPVar (LiftedVar Ag V)) :=
          aL.vars ++ hL.vars ++ τL₁.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)
        let SW : Finset (LiftedVar Ag V) := allLiftedVars.toFinset.image GLPVar.base ∪ KW
        let SR : Finset (LiftedVar Ag V) := allLiftedVars.toFinset.image GLPVar.base ∪ KR
        have : Nonempty (AgentVar Ag V) := ⟨.anon .netOut⟩
        let invW₀ : LiftedVar Ag V → AgentVar Ag V := Function.invFun wl.fw
        let invR₀ : LiftedVar Ag V → AgentVar Ag V := Function.invFun Sum.inl
        have hinvW₀ : ∀ y, invW₀ (wl.fw y) = y := Function.leftInverse_invFun wl.fw_inj
        have hinvR₀ : ∀ y, invR₀ (Sum.inl y) = y := Function.leftInverse_invFun Sum.inl_injective
        obtain ⟨backW, hbackW_K, _, hbackW_inj⟩ :=
          exists_extend_inj_on_finset SW KW ahBases invW₀
            (fun u₁ hu₁ u₂ hu₂ hEq => by
              rcases Finset.mem_image.mp hu₁ with ⟨y₁, _, rfl⟩
              rcases Finset.mem_image.mp hu₂ with ⟨y₂, _, rfl⟩
              rw [hinvW₀, hinvW₀] at hEq; exact congrArg wl.fw hEq)
        obtain ⟨backR, hbackR_K, _, hbackR_inj⟩ :=
          exists_extend_inj_on_finset SR KR ahBases invR₀
            (fun u₁ hu₁ u₂ hu₂ hEq => by
              rcases Finset.mem_image.mp hu₁ with ⟨y₁, _, rfl⟩
              rcases Finset.mem_image.mp hu₂ with ⟨y₂, _, rfl⟩
              rw [hinvR₀, hinvR₀] at hEq; exact congrArg Sum.inl hEq)
        let backVar : GLPVar (LiftedVar Ag V) → GLPVar (AgentVar Ag V)
          | .writer u => .writer (backW u)
          | .reader u => .reader (backR u)
        have hbackVar_inj : ∀ v₁ ∈ allLiftedVars, ∀ v₂ ∈ allLiftedVars,
            backVar v₁ = backVar v₂ → v₁ = v₂ := by
          intro v₁ hv₁ v₂ hv₂ hEq
          cases v₁ with
          | writer u₁ =>
            cases v₂ with
            | writer u₂ =>
              simp only [backVar, GLPVar.writer.injEq] at hEq
              have hu₁ : u₁ ∈ SW := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.writer u₁, List.mem_toFinset.mpr hv₁, rfl⟩)
              have hu₂ : u₂ ∈ SW := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.writer u₂, List.mem_toFinset.mpr hv₂, rfl⟩)
              exact congrArg GLPVar.writer (hbackW_inj u₁ hu₁ u₂ hu₂ hEq)
            | reader _ => simp [backVar] at hEq
          | reader u₁ =>
            cases v₂ with
            | writer _ => simp [backVar] at hEq
            | reader u₂ =>
              simp only [backVar, GLPVar.reader.injEq] at hEq
              have hu₁ : u₁ ∈ SR := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.reader u₁, List.mem_toFinset.mpr hv₁, rfl⟩)
              have hu₂ : u₂ ∈ SR := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.reader u₂, List.mem_toFinset.mpr hv₂, rfl⟩)
              exact congrArg GLPVar.reader (hbackR_inj u₁ hu₁ u₂ hu₂ hEq)
        let τ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) :=
          { bindings := τL₁.bindings.map (fun p => (backW p.1, unliftTermMap backVar p.2))
            not_writer := by
              intro p hp
              rw [List.mem_map] at hp
              rcases hp with ⟨⟨u, s⟩, hus, rfl⟩
              have hnw := τL₁.not_writer (u, s) hus
              cases s with
              | var wv => cases wv <;> simp [backVar] at hnw ⊢
              | func _ _ => rfl
            joint_so := by
              have hflat : (τL₁.bindings.map
                  (fun p => (backW p.1, unliftTermMap backVar p.2))).flatMap
                  (fun p => GLPVar.writer p.1 :: termVars p.2) =
                  (τL₁.bindings.flatMap
                    (fun p => GLPVar.writer p.1 :: termVars p.2)).map backVar := by
                induction τL₁.bindings with
                | nil => rfl
                | cons hd tl ih =>
                  simp only [List.map_cons, List.flatMap_cons, List.map_append,
                    unliftTermMap_vars, ih]
                  rfl
              rw [hflat]
              exact List.Nodup.map_on (fun v₁ hv₁ v₂ hv₂ =>
                hbackVar_inj v₁ (List.mem_append_right _ hv₁) v₂ (List.mem_append_right _ hv₂))
                τL₁.joint_so }
        have hτ_toFun : ∀ u ∈ a.vars ++ h.vars,
            τ.toFun u = unliftTermMap backVar (τL₁.toFun (wl.apply u)) := by
          intro u hu
          cases u with
          | reader y =>
            have hbase : y ∈ ahBases :=
              Finset.mem_image.mpr ⟨.reader y, List.mem_toFinset.mpr hu, rfl⟩
            simp only [WriterSubst.toFun_reader, WriterLift.apply_reader, unliftTermMap_var,
              backVar]
            rw [hbackR_K (Sum.inl y) (Finset.mem_image.mpr ⟨y, hbase, rfl⟩), hinvR₀]
          | writer y =>
            have hbase : y ∈ ahBases :=
              Finset.mem_image.mpr ⟨.writer y, List.mem_toFinset.mpr hu, rfl⟩
            have hbw : backW (wl.fw y) = y := by
              rw [hbackW_K (wl.fw y) (Finset.mem_image.mpr ⟨y, hbase, rfl⟩), hinvW₀]
            cases hlu : τL₁.lookup (wl.fw y) with
            | none =>
              have hnot_dom : y ∉ τ.dom := by
                intro hmem
                rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hmem
                rcases hmem with ⟨⟨y', s'⟩, hys', hyEq⟩
                rw [show τ.bindings = τL₁.bindings.map
                  (fun p => (backW p.1, unliftTermMap backVar p.2)) from rfl,
                  List.mem_map] at hys'
                rcases hys' with ⟨⟨u', s⟩, hu's, hEq⟩
                have hbu' : backW u' = y := ((Prod.mk.inj hEq).1).trans hyEq
                have hu'_in_SW : u' ∈ SW := Finset.mem_union_left _
                  (Finset.mem_image.mpr ⟨.writer u',
                    List.mem_toFinset.mpr (List.mem_append_right _
                      (List.mem_flatMap.mpr ⟨(u', s), hu's, List.mem_cons_self ..⟩)), rfl⟩)
                have hfw_in_SW : wl.fw y ∈ SW :=
                  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hbase, rfl⟩)
                have hu'_eq : u' = wl.fw y :=
                  hbackW_inj u' hu'_in_SW (wl.fw y) hfw_in_SW (hbu'.trans hbw.symm)
                subst hu'_eq
                exact (τL₁.lookup_eq_none_iff (wl.fw y)).mp hlu
                  (List.mem_map.mpr ⟨(wl.fw y, s), hu's, rfl⟩)
              rw [WriterSubst.toFun_writer_of_not_mem hnot_dom, WriterLift.apply_writer,
                WriterSubst.toFun_writer_of_not_mem ((τL₁.lookup_eq_none_iff _).mp hlu)]
              simp [backVar, hbw]
            | some s =>
              have hmem_τL₁ := (τL₁.lookup_eq_some_iff _ _).mp hlu
              have hmem_τ : (y, unliftTermMap backVar s) ∈ τ.bindings := by
                rw [← hbw]
                exact List.mem_map.mpr ⟨(wl.fw y, s), hmem_τL₁, rfl⟩
              rw [WriterSubst.toFun_writer_of_mem hmem_τ, WriterLift.apply_writer,
                WriterSubst.toFun_writer_of_mem hmem_τL₁]
        have hpull_term : ∀ s : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
            (∀ u ∈ termVars s, u ∈ a.vars ++ h.vars) →
            s.subst τ.toFun = unliftTermMap backVar ((liftTermMap wl.apply s).subst τL₁.toFun) := by
          intro s hs
          induction s with
          | var u => exact hτ_toFun u (hs u (by simp [termVars_var]))
          | func g ts ih =>
            simp only [Term.subst, liftTermMap_func]
            congr 1; funext j
            exact ih j (fun u hu => hs u (by
              rw [termVars_func, List.mem_flatMap]
              exact ⟨j, List.mem_finRange j, hu⟩))
        have hτ_unif : a.subst τ.toFun = h.subst τ.toFun := by
          have hpull : ∀ e : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)),
              (∀ u ∈ e.vars, u ∈ a.vars ++ h.vars) →
              e.subst τ.toFun = ⟨e.arity, e.rel, fun i =>
                unliftTermMap backVar (((liftAtomMap (n := n) wl.apply e).args i).subst
                  τL₁.toFun)⟩ := by
            intro e he
            cases e with
            | mk k r args =>
              simp only [Atom.subst_mk, liftAtomMap_args]
              congr 1; funext i
              exact hpull_term (args i)
                (fun u hu => he u (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hu⟩))
          rw [hpull a (fun _ hu => List.mem_append_left _ hu),
            hpull h (fun _ hu => List.mem_append_right _ hu)]
          cases ha_eq : a with
          | mk k₁ r₁ args₁ =>
            cases hh_eq : h with
            | mk k₂ r₂ args₂ =>
              dsimp only [aL, hL] at hτL₁_unif
              rw [ha_eq, hh_eq] at hτL₁_unif
              simp only [liftAtomMap_mk] at hτL₁_unif ⊢
              injection hτL₁_unif with hk hrel hargs
              subst hk
              have hrel' : r₁ = r₂ := by
                have := eq_of_heq hrel
                injection this
              have hargs' := eq_of_heq hargs
              subst hrel'
              congr 1; funext i
              exact congrArg (unliftTermMap backVar) (congrFun hargs' i)
        have hfactor := isWriterMGU_self_factor hmgu hτ_unif (.writer x)
        rw [WriterSubst.toFun_writer_of_mem hxt] at hfactor
        have hx_dom : x ∈ σ.dom := List.mem_map.mpr ⟨(x, t), hxt, rfl⟩
        have hx_in_ah : GLPVar.writer x ∈ a.vars ++ h.vars :=
          List.mem_append.mpr (WriterSubst.mem_dom_of_isWriterMGU hmgu hx_dom)
        have ht_in_ah : ∀ u ∈ termVars t, u ∈ a.vars ++ h.vars := fun u hu =>
          List.mem_append.mpr (WriterSubst.mem_vars_of_unifier_rhs hmgu.unifies hapart hxt
            (List.mem_append.mp hx_in_ah) hu)
        have hwl_in_aLhL : ∀ u ∈ a.vars ++ h.vars, wl.apply u ∈ aL.vars ++ hL.vars := by
          intro u hu
          rcases List.mem_append.mp hu with hua | huh
          · exact List.mem_append_left _ (by rw [liftAtomMap_vars]; exact List.mem_map_of_mem hua)
          · exact List.mem_append_right _ (by rw [liftAtomMap_vars]; exact List.mem_map_of_mem huh)
        have hτL₁_vars_in : ∀ wv ∈ aL.vars ++ hL.vars,
            ∀ w' ∈ termVars (τL₁.toFun wv), w' ∈ allLiftedVars := by
          intro wv hwv w' hw'
          cases wv with
          | reader y =>
            simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hw'
            subst hw'
            exact List.mem_append_left _ hwv
          | writer y =>
            cases hly : τL₁.lookup y with
            | none =>
              rw [WriterSubst.toFun_writer_of_not_mem ((τL₁.lookup_eq_none_iff y).mp hly),
                termVars_var, List.mem_singleton] at hw'
              subst hw'
              exact List.mem_append_left _ hwv
            | some s =>
              have hms := (τL₁.lookup_eq_some_iff y s).mp hly
              rw [WriterSubst.toFun_writer_of_mem hms] at hw'
              exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨(y, s), hms, List.mem_cons_of_mem _ hw'⟩)
        have hunlift_eq :
            unliftTermMap backVar ((liftTermMap wl.apply t).subst τL₁.toFun) =
              unliftTermMap backVar (τL₁.toFun (.writer (wl.fw x))) := by
          rw [← hpull_term t ht_in_ah, hfactor]
          exact hτ_toFun (.writer x) hx_in_ah
        have hτL₁_eq :
            (liftTermMap wl.apply t).subst τL₁.toFun = τL₁.toFun (.writer (wl.fw x)) := by
          refine unliftTermMap_inj_on backVar allLiftedVars hbackVar_inj ?_ ?_ hunlift_eq
          · intro w' hw'
            rw [termVars_subst, liftTermMap_vars, List.mem_flatMap] at hw'
            rcases hw' with ⟨wv, hwv, hw'⟩
            rw [List.mem_map] at hwv
            rcases hwv with ⟨u, hu, rfl⟩
            exact hτL₁_vars_in (wl.apply u) (hwl_in_aLhL u (ht_in_ah u hu)) w' hw'
          · intro w' hw'
            exact hτL₁_vars_in (.writer (wl.fw x)) (hwl_in_aLhL (.writer x) hx_in_ah) w' hw'
        have hagree_lhs : (liftTermMap wl.apply t).subst τL.toFun =
            (liftTermMap wl.apply t).subst τL₁.toFun := by
          apply subst_congr_term
          intro wv hwv
          rw [liftTermMap_vars, List.mem_map] at hwv
          rcases hwv with ⟨u, hu, rfl⟩
          have hmem := hwl_in_aLhL u (ht_in_ah u hu)
          cases u with
          | reader _ => rfl
          | writer y => exact (hτL₁_agree (wl.fw y) (List.mem_append.mp hmem)).symm
        have hagree_rhs : τL.toFun (.writer (wl.fw x)) = τL₁.toFun (.writer (wl.fw x)) :=
          (hτL₁_agree (wl.fw x) (List.mem_append.mp (hwl_in_aLhL (.writer x) hx_in_ah))).symm
        rw [hagree_lhs, hagree_rhs]
        exact hτL₁_eq

/-- Lifting preserves failure to reduce (`¬ CanReduceWith`), ensuring `first_clause` priority of
earlier clauses in `M` carries over to `liftedProgram M enum`. -/
theorem WriterLift.lift_not_canReduceWith [DecidableEq Ag] [DecidableEq V]
    [Infinite (AgentVar Ag V)] (wl : WriterLift Ag V)
    {a : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))}
    {c : Clause (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))}
    (hnot : ¬ CanReduceWith a c) :
    ¬ CanReduceWith (liftAtomMap (n := n) wl.apply a) (liftClause (n := n) c) := by
  intro hcan
  rw [canReduceWith_iff] at hcan
  rcases hcan with ⟨bL, σL, hredL⟩
  rw [glpReduction_iff] at hredL
  rcases hredL with ⟨ρL, hapartL, _, hσL⟩
  let aL := liftAtomMap (n := n) wl.apply a
  let cL := liftClause (n := n) c
  let hL := (cL.relabel ρL.apply).head
  -- Build an apart renaming `ρ : GLPRenaming (AgentVar Ag V)` for `c` against `a`.
  obtain ⟨e, he⟩ := exists_perm_disjoint
    (c.vars.toFinset.image GLPVar.base) (a.vars.toFinset.image GLPVar.base)
  let ρ : GLPRenaming (AgentVar Ag V) := ⟨e, e.injective⟩
  have hapart : VarsApart (c.relabel ρ.apply).vars a.vars := by
    rw [varsApart_iff]
    intro u hu wv hw hEq
    rw [Clause.vars_relabel, List.mem_map] at hu
    rcases hu with ⟨u₀, hu₀, rfl⟩
    have hu_not : e u₀.base ∉ a.vars.toFinset.image GLPVar.base :=
      he u₀.base (Finset.mem_image.mpr ⟨u₀, List.mem_toFinset.mpr hu₀, rfl⟩)
    have hbase_eq : (ρ.apply u₀).base = e u₀.base := by cases u₀ <;> rfl
    rw [hbase_eq] at hEq
    exact hu_not (hEq ▸ Finset.mem_image.mpr ⟨wv, List.mem_toFinset.mpr hw, rfl⟩)
  let h := (c.relabel ρ.apply).head
  have hapart_ah : VarsApart a.vars h.vars := by
    rw [varsApart_iff]
    intro u hu wv hw hEq
    exact (varsApart_iff _ _).mp hapart wv (List.mem_append_left _ hw) u hu hEq.symm
  have hapartL_ah : VarsApart aL.vars hL.vars := by
    rw [varsApart_iff]
    intro u hu wv hw hEq
    exact (varsApart_iff _ _).mp hapartL wv (List.mem_append_left _ hw) u hu hEq.symm
  -- Writer/reader base sets for `a` and `c.head`, disjoint between `a` and `h` on both sides.
  let aW : Finset (AgentVar Ag V) :=
    (a.vars.filterMap (fun | .writer x => some x | .reader _ => none)).toFinset
  let aR : Finset (AgentVar Ag V) :=
    (a.vars.filterMap (fun | .reader x => some x | .writer _ => none)).toFinset
  let cW : Finset (AgentVar Ag V) :=
    (c.head.vars.filterMap (fun | .writer x => some x | .reader _ => none)).toFinset
  let cR : Finset (AgentVar Ag V) :=
    (c.head.vars.filterMap (fun | .reader x => some x | .writer _ => none)).toFinset
  have hW_iff : ∀ (l : List (GLPVar (AgentVar Ag V))) (x : AgentVar Ag V),
      x ∈ (l.filterMap (fun | .writer y => some y | .reader _ => none)).toFinset ↔
        GLPVar.writer x ∈ l := fun l x => by
    simp only [List.mem_toFinset, List.mem_filterMap]
    refine ⟨?_, fun hx => ⟨.writer x, hx, rfl⟩⟩
    rintro ⟨b, hb, h⟩; cases b with | writer y => cases h; exact hb | reader _ => cases h
  have hR_iff : ∀ (l : List (GLPVar (AgentVar Ag V))) (x : AgentVar Ag V),
      x ∈ (l.filterMap (fun | .reader y => some y | .writer _ => none)).toFinset ↔
        GLPVar.reader x ∈ l := fun l x => by
    simp only [List.mem_toFinset, List.mem_filterMap]
    refine ⟨?_, fun hx => ⟨.reader x, hx, rfl⟩⟩
    rintro ⟨b, hb, h⟩; cases b with | reader y => cases h; exact hb | writer _ => cases h
  have haW_iff : ∀ x, x ∈ aW ↔ GLPVar.writer x ∈ a.vars := hW_iff a.vars
  have haR_iff : ∀ x, x ∈ aR ↔ GLPVar.reader x ∈ a.vars := hR_iff a.vars
  have hcW_iff : ∀ x, x ∈ cW ↔ GLPVar.writer x ∈ c.head.vars := hW_iff c.head.vars
  have hcR_iff : ∀ x, x ∈ cR ↔ GLPVar.reader x ∈ c.head.vars := hR_iff c.head.vars
  have hdisj_aW_cW_L : ∀ x ∈ aW, ∀ y ∈ cW, wl.fw x ≠ ρL.onBase (Sum.inl y) := by
    intro x hx y hy hEq
    have hx' : GLPVar.writer (wl.fw x) ∈ aL.vars := by
      rw [liftAtomMap_vars]
      exact List.mem_map.mpr ⟨.writer x, (haW_iff x).mp hx, rfl⟩
    have hy' : GLPVar.writer (ρL.onBase (Sum.inl y)) ∈ hL.vars := by
      change GLPVar.writer (ρL.onBase (Sum.inl y)) ∈
        ((liftAtomMap (n := n) (GLPVar.map Sum.inl) c.head).relabel ρL.apply).vars
      rw [Atom.vars_relabel, liftAtomMap_vars, List.mem_map]
      exact ⟨.writer (Sum.inl y), List.mem_map.mpr ⟨.writer y, (hcW_iff y).mp hy, rfl⟩, rfl⟩
    exact (varsApart_iff _ _).mp hapartL_ah _ hx' _ hy' hEq
  have hdisj_aR_cR_L : ∀ x ∈ aR, ∀ y ∈ cR, Sum.inl x ≠ ρL.onBase (Sum.inl y) := by
    intro x hx y hy hEq
    have hx' : GLPVar.reader (Sum.inl x) ∈ aL.vars := by
      rw [liftAtomMap_vars]
      exact List.mem_map.mpr ⟨.reader x, (haR_iff x).mp hx, rfl⟩
    have hy' : GLPVar.reader (ρL.onBase (Sum.inl y)) ∈ hL.vars := by
      change GLPVar.reader (ρL.onBase (Sum.inl y)) ∈
        ((liftAtomMap (n := n) (GLPVar.map Sum.inl) c.head).relabel ρL.apply).vars
      rw [Atom.vars_relabel, liftAtomMap_vars, List.mem_map]
      exact ⟨.reader (Sum.inl y), List.mem_map.mpr ⟨.reader y, (hcR_iff y).mp hy, rfl⟩, rfl⟩
    exact (varsApart_iff _ _).mp hapartL_ah _ hx' _ hy' hEq
  have hdisj_aW_cW : ∀ x ∈ aW, ∀ y ∈ cW, x ≠ ρ.onBase y := by
    intro x hx y hy hEq
    have hy' : GLPVar.writer (ρ.onBase y) ∈ h.vars := by
      change GLPVar.writer (ρ.onBase y) ∈ (c.head.relabel ρ.apply).vars
      rw [Atom.vars_relabel, List.mem_map]
      exact ⟨.writer y, (hcW_iff y).mp hy, rfl⟩
    exact (varsApart_iff _ _).mp hapart_ah _ ((haW_iff x).mp hx) _ hy' hEq
  have hdisj_aR_cR : ∀ x ∈ aR, ∀ y ∈ cR, x ≠ ρ.onBase y := by
    intro x hx y hy hEq
    have hy' : GLPVar.reader (ρ.onBase y) ∈ h.vars := by
      change GLPVar.reader (ρ.onBase y) ∈ (c.head.relabel ρ.apply).vars
      rw [Atom.vars_relabel, List.mem_map]
      exact ⟨.reader y, (hcR_iff y).mp hy, rfl⟩
    exact (varsApart_iff _ _).mp hapart_ah _ ((haR_iff x).mp hx) _ hy' hEq
  -- Retract `aL ∪ hL ∪ σL` back to `AgentVar Ag V`.
  let mapCL : AgentVar Ag V → LiftedVar Ag V := fun y => ρL.onBase (Sum.inl y)
  have hmapCL_inj : Function.Injective mapCL := fun _ _ hEq =>
    Sum.inl_injective (ρL.injective hEq)
  have : Nonempty (AgentVar Ag V) := ⟨.anon .netOut⟩
  let invW₀ : LiftedVar Ag V → AgentVar Ag V := Function.invFun wl.fw
  let invR₀ : LiftedVar Ag V → AgentVar Ag V := Function.invFun Sum.inl
  let invCL : LiftedVar Ag V → AgentVar Ag V := Function.invFun mapCL
  have hinvW₀ : ∀ x, invW₀ (wl.fw x) = x := Function.leftInverse_invFun wl.fw_inj
  have hinvR₀ : ∀ x, invR₀ (Sum.inl x) = x := Function.leftInverse_invFun Sum.inl_injective
  have hinvCL : ∀ x, invCL (mapCL x) = x := Function.leftInverse_invFun hmapCL_inj
  let f₀W : LiftedVar Ag V → AgentVar Ag V := fun u =>
    if u ∈ aW.image wl.fw then invW₀ u else ρ.onBase (invCL u)
  let f₀R : LiftedVar Ag V → AgentVar Ag V := fun u =>
    if u ∈ aR.image Sum.inl then invR₀ u else ρ.onBase (invCL u)
  let KW : Finset (LiftedVar Ag V) := aW.image wl.fw ∪ cW.image mapCL
  let KR : Finset (LiftedVar Ag V) := aR.image Sum.inl ∪ cR.image mapCL
  let FW : Finset (AgentVar Ag V) := aW ∪ cW.image ρ.onBase
  let FR : Finset (AgentVar Ag V) := aR ∪ cR.image ρ.onBase
  let allLiftedVars : List (GLPVar (LiftedVar Ag V)) :=
    aL.vars ++ hL.vars ++ σL.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)
  let SW : Finset (LiftedVar Ag V) := allLiftedVars.toFinset.image GLPVar.base ∪ KW
  let SR : Finset (LiftedVar Ag V) := allLiftedVars.toFinset.image GLPVar.base ∪ KR
  have hf₀W_a : ∀ x ∈ aW, f₀W (wl.fw x) = x := by
    intro x hx
    simp only [f₀W, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ↓reduceIte, hinvW₀]
  have hf₀W_c : ∀ y ∈ cW, f₀W (mapCL y) = ρ.onBase y := by
    intro y hy
    have hnot : mapCL y ∉ aW.image wl.fw := by
      rw [Finset.mem_image]; rintro ⟨x, hx, hEq⟩
      exact hdisj_aW_cW_L x hx y hy hEq
    simp only [f₀W, hnot, ↓reduceIte, hinvCL]
  have hf₀R_a : ∀ x ∈ aR, f₀R (Sum.inl x) = x := by
    intro x hx
    simp only [f₀R, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ↓reduceIte, hinvR₀]
  have hf₀R_c : ∀ y ∈ cR, f₀R (mapCL y) = ρ.onBase y := by
    intro y hy
    have hnot : mapCL y ∉ aR.image Sum.inl := by
      rw [Finset.mem_image]; rintro ⟨x, hx, hEq⟩
      exact hdisj_aR_cR_L x hx y hy hEq
    simp only [f₀R, hnot, ↓reduceIte, hinvCL]
  obtain ⟨backW, hbackW_K, _, hbackW_inj⟩ :=
    exists_extend_inj_on_finset SW KW FW f₀W
      (fun u₁ hu₁ u₂ hu₂ hEq => by
        rcases Finset.mem_union.mp hu₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp hu₂ with h2 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
          rw [hf₀W_a x₁ hx₁, hf₀W_a x₂ hx₂] at hEq; exact congrArg wl.fw hEq
        · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y₂, hy₂, rfl⟩
          rw [hf₀W_a x₁ hx₁, hf₀W_c y₂ hy₂] at hEq
          exact False.elim (hdisj_aW_cW x₁ hx₁ y₂ hy₂ hEq)
        · rcases Finset.mem_image.mp h1 with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
          rw [hf₀W_c y₁ hy₁, hf₀W_a x₂ hx₂] at hEq
          exact False.elim (hdisj_aW_cW x₂ hx₂ y₁ hy₁ hEq.symm)
        · rcases Finset.mem_image.mp h1 with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y₂, hy₂, rfl⟩
          rw [hf₀W_c y₁ hy₁, hf₀W_c y₂ hy₂] at hEq
          exact congrArg mapCL (ρ.injective hEq))
  obtain ⟨backR, hbackR_K, _, hbackR_inj⟩ :=
    exists_extend_inj_on_finset SR KR FR f₀R
      (fun u₁ hu₁ u₂ hu₂ hEq => by
        rcases Finset.mem_union.mp hu₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp hu₂ with h2 | h2
        · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
          rw [hf₀R_a x₁ hx₁, hf₀R_a x₂ hx₂] at hEq; exact congrArg Sum.inl hEq
        · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y₂, hy₂, rfl⟩
          rw [hf₀R_a x₁ hx₁, hf₀R_c y₂ hy₂] at hEq
          exact False.elim (hdisj_aR_cR x₁ hx₁ y₂ hy₂ hEq)
        · rcases Finset.mem_image.mp h1 with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
          rw [hf₀R_c y₁ hy₁, hf₀R_a x₂ hx₂] at hEq
          exact False.elim (hdisj_aR_cR x₂ hx₂ y₁ hy₁ hEq.symm)
        · rcases Finset.mem_image.mp h1 with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨y₂, hy₂, rfl⟩
          rw [hf₀R_c y₁ hy₁, hf₀R_c y₂ hy₂] at hEq
          exact congrArg mapCL (ρ.injective hEq))
  let backVar : GLPVar (LiftedVar Ag V) → GLPVar (AgentVar Ag V)
    | .writer u => .writer (backW u)
    | .reader u => .reader (backR u)
  have hbackW_a : ∀ x ∈ aW, backW (wl.fw x) = x := fun x hx =>
    (hbackW_K _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).trans (hf₀W_a x hx)
  have hbackW_c : ∀ y ∈ cW, backW (mapCL y) = ρ.onBase y := fun y hy =>
    (hbackW_K _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))).trans (hf₀W_c y hy)
  have hbackR_a : ∀ x ∈ aR, backR (Sum.inl x) = x := fun x hx =>
    (hbackR_K _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).trans (hf₀R_a x hx)
  have hbackR_c : ∀ y ∈ cR, backR (mapCL y) = ρ.onBase y := fun y hy =>
    (hbackR_K _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩))).trans (hf₀R_c y hy)
  have hbackVar_inj : ∀ v₁ ∈ allLiftedVars, ∀ v₂ ∈ allLiftedVars,
      backVar v₁ = backVar v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hEq
    cases v₁ with
    | writer u₁ =>
      cases v₂ with
      | writer u₂ =>
        simp only [backVar, GLPVar.writer.injEq] at hEq
        have hu₁ : u₁ ∈ SW := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨.writer u₁, List.mem_toFinset.mpr hv₁, rfl⟩)
        have hu₂ : u₂ ∈ SW := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨.writer u₂, List.mem_toFinset.mpr hv₂, rfl⟩)
        exact congrArg GLPVar.writer (hbackW_inj u₁ hu₁ u₂ hu₂ hEq)
      | reader _ => simp [backVar] at hEq
    | reader u₁ =>
      cases v₂ with
      | writer _ => simp [backVar] at hEq
      | reader u₂ =>
        simp only [backVar, GLPVar.reader.injEq] at hEq
        have hu₁ : u₁ ∈ SR := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨.reader u₁, List.mem_toFinset.mpr hv₁, rfl⟩)
        have hu₂ : u₂ ∈ SR := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨.reader u₂, List.mem_toFinset.mpr hv₂, rfl⟩)
        exact congrArg GLPVar.reader (hbackR_inj u₁ hu₁ u₂ hu₂ hEq)
  -- Pull `σL` back to `σ` on `AgentVar Ag V`.
  let σ : WriterSubst (MaGLPLang Ag AppFn AppRel) (AgentVar Ag V) :=
    { bindings := σL.bindings.map (fun p => (backW p.1, unliftTermMap backVar p.2))
      not_writer := by
        intro p hp
        rw [List.mem_map] at hp
        rcases hp with ⟨⟨u, s⟩, hus, rfl⟩
        have hnw := σL.not_writer (u, s) hus
        cases s with
        | var wv => cases wv <;> simp [backVar] at hnw ⊢
        | func _ _ => rfl
      joint_so := by
        have hflat : (σL.bindings.map
            (fun p => (backW p.1, unliftTermMap backVar p.2))).flatMap
            (fun p => GLPVar.writer p.1 :: termVars p.2) =
            (σL.bindings.flatMap
              (fun p => GLPVar.writer p.1 :: termVars p.2)).map backVar := by
          induction σL.bindings with
          | nil => rfl
          | cons hd tl ih =>
            simp only [List.map_cons, List.flatMap_cons, List.map_append, unliftTermMap_vars, ih]
            rfl
        rw [hflat]
        exact List.Nodup.map_on (fun v₁ hv₁ v₂ hv₂ =>
          hbackVar_inj v₁ (List.mem_append_right _ hv₁) v₂ (List.mem_append_right _ hv₂))
          σL.joint_so }
  have hσ_toFun_W : ∀ u ∈ KW,
      σ.toFun (.writer (backW u)) = unliftTermMap backVar (σL.toFun (.writer u)) := by
    intro u hu
    cases hlu : σL.lookup u with
    | none =>
      have hnot_dom : backW u ∉ σ.dom := by
        intro hmem
        rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hmem
        rcases hmem with ⟨⟨y', s'⟩, hys', hyEq⟩
        rw [show σ.bindings = σL.bindings.map
          (fun p => (backW p.1, unliftTermMap backVar p.2)) from rfl, List.mem_map] at hys'
        rcases hys' with ⟨⟨u', s⟩, hu's, hEq⟩
        have hbu' : backW u' = backW u := ((Prod.mk.inj hEq).1).trans hyEq
        have hu'_SW : u' ∈ SW := Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨.writer u',
            List.mem_toFinset.mpr (List.mem_append_right _
              (List.mem_flatMap.mpr ⟨(u', s), hu's, List.mem_cons_self ..⟩)), rfl⟩)
        have hu'_eq : u' = u := hbackW_inj u' hu'_SW u (Finset.mem_union_right _ hu) hbu'
        subst hu'_eq
        exact (σL.lookup_eq_none_iff u').mp hlu (List.mem_map.mpr ⟨(u', s), hu's, rfl⟩)
      rw [WriterSubst.toFun_writer_of_not_mem hnot_dom,
        WriterSubst.toFun_writer_of_not_mem ((σL.lookup_eq_none_iff u).mp hlu)]
      rfl
    | some s =>
      have hmem_σL := (σL.lookup_eq_some_iff u s).mp hlu
      have hmem_σ : (backW u, unliftTermMap backVar s) ∈ σ.bindings :=
        List.mem_map.mpr ⟨(u, s), hmem_σL, rfl⟩
      rw [WriterSubst.toFun_writer_of_mem hmem_σ, WriterSubst.toFun_writer_of_mem hmem_σL]
  -- Show `σ` unifies `a` and `h`.
  have hσ_unif : a.subst σ.toFun = h.subst σ.toFun := by
    have hpull_term_a : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
        (∀ u ∈ termVars t, u ∈ a.vars) →
        t.subst σ.toFun = unliftTermMap backVar ((liftTermMap wl.apply t).subst σL.toFun) := by
      intro t
      induction t with
      | var u =>
        intro hi
        have hu := hi u (by simp [termVars_var])
        cases u with
        | reader y =>
          simp only [WriterSubst.toFun_reader, WriterLift.apply_reader, liftTermMap_var,
            Term.subst, unliftTermMap_var, backVar]
          exact congrArg (Term.var ∘ GLPVar.reader) (hbackR_a y ((haR_iff y).mpr hu)).symm
        | writer y =>
          have hy : y ∈ aW := (haW_iff y).mpr hu
          have hK : wl.fw y ∈ KW := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          have h1 := hσ_toFun_W (wl.fw y) hK
          rw [hbackW_a y hy] at h1
          exact h1
      | func g ts ih =>
        intro hi
        simp only [Term.subst, liftTermMap_func]
        congr 1; funext j
        exact ih j (fun u hu => hi u (by
          rw [termVars_func, List.mem_flatMap]; exact ⟨j, List.mem_finRange j, hu⟩))
    have hpull_term_h : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
        (∀ u ∈ termVars t, u ∈ c.head.vars) →
        (t.relabel ρ.apply).subst σ.toFun =
          unliftTermMap backVar (((liftTermMap (n := n) (GLPVar.map Sum.inl) t).relabel
            ρL.apply).subst σL.toFun) := by
      intro t
      induction t with
      | var u =>
        intro hi
        have hu := hi u (by simp [termVars_var])
        cases u with
        | reader y =>
          simp only [Term.relabel, Term.subst, liftTermMap_var, GLPVar.map_reader, ρ.apply_reader,
            ρL.apply_reader, WriterSubst.toFun_reader, unliftTermMap_var, backVar]
          exact congrArg (fun z => Term.var (GLPVar.reader z))
            (hbackR_c y ((hcR_iff y).mpr hu)).symm
        | writer y =>
          have hy : y ∈ cW := (hcW_iff y).mpr hu
          have hK : mapCL y ∈ KW := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
          have h1 := hσ_toFun_W (mapCL y) hK
          rw [hbackW_c y hy] at h1
          simpa [Term.relabel, ρ.apply_writer, ρL.apply_writer, mapCL] using h1
      | func g ts ih =>
        intro hi
        simp only [Term.relabel, Term.subst, liftTermMap_func]
        congr 1; funext j
        exact ih j (fun u hu => hi u (by
          rw [termVars_func, List.mem_flatMap]; exact ⟨j, List.mem_finRange j, hu⟩))
    have hpull_a : a.subst σ.toFun =
        ⟨a.arity, a.rel, fun i => unliftTermMap backVar ((aL.args i).subst σL.toFun)⟩ := by
      rcases a with ⟨k, r, args⟩
      simp only [Atom.subst_mk, aL, liftAtomMap_args]
      congr 1; funext i
      exact hpull_term_a (args i) (fun u hu => Atom.mem_vars.mpr ⟨i, hu⟩)
    have hpull_h : h.subst σ.toFun =
        ⟨c.head.arity, c.head.rel, fun i =>
          unliftTermMap backVar ((hL.args i).subst σL.toFun)⟩ := by
      change (c.head.relabel ρ.apply).subst σ.toFun = _
      have hgen : ∀ e : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)),
          (∀ u ∈ e.vars, u ∈ c.head.vars) →
          (e.relabel ρ.apply).subst σ.toFun =
            ⟨e.arity, e.rel, fun i =>
              unliftTermMap backVar (((liftAtomMap (n := n) (GLPVar.map Sum.inl) e).relabel
                ρL.apply).args i |>.subst σL.toFun)⟩ := by
        intro e he
        cases e with
        | mk k r args =>
          simp only [Atom.relabel_mk, Atom.subst_mk, liftAtomMap_mk]
          congr 1; funext i
          exact hpull_term_h (args i) (fun u hu => he u (Atom.mem_vars.mpr ⟨i, hu⟩))
      exact hgen c.head (fun _ hu => hu)
    rw [hpull_a, hpull_h]
    have hAtom : ∀ (e₁ e₂ : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))),
        (liftAtomMap (n := n) wl.apply e₁).subst σL.toFun =
          ((liftAtomMap (n := n) (GLPVar.map Sum.inl) e₂).relabel ρL.apply).subst σL.toFun →
        (⟨e₁.arity, e₁.rel, fun i => unliftTermMap backVar
            (((liftAtomMap (n := n) wl.apply e₁).args i).subst σL.toFun)⟩ :
          Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V))) =
        ⟨e₂.arity, e₂.rel, fun i => unliftTermMap backVar
            ((((liftAtomMap (n := n) (GLPVar.map Sum.inl) e₂).relabel ρL.apply).args i).subst
              σL.toFun)⟩ := by
      intro e₁ e₂ hE
      cases e₁ with
      | mk k₁ r₁ args₁ =>
        cases e₂ with
        | mk k₂ r₂ args₂ =>
          simp only [liftAtomMap_mk] at hE ⊢
          injection hE with hk hrel hargs
          subst hk
          have hrel' : r₁ = r₂ := by have := eq_of_heq hrel; injection this
          have hargs' := eq_of_heq hargs
          subst hrel'
          congr 1; funext i
          exact congrArg (unliftTermMap backVar) (congrFun hargs' i)
    exact hAtom a c.head hσL.unifies
  -- Show `σ` is most general for `(a, h)` by lifting any unifier `τ` of `(a, h)` to `(aL, hL)`.
  have hσ_mgu : IsWriterMGU a h σ := by
    refine (isWriterMGU_iff _ _ _).mpr ⟨hσ_unif, ?_⟩
    intro τ hτ
    rw [moreGeneralWriterSubst_iff]
    refine ⟨τ, fun v => ?_⟩
    cases v with
    | reader _ => rfl
    | writer y =>
      cases hl : σ.lookup y with
      | none =>
        rw [WriterSubst.toFun_writer_of_not_mem ((σ.lookup_eq_none_iff y).mp hl)]; rfl
      | some t =>
        have hmem_σ := (σ.lookup_eq_some_iff y t).mp hl
        rw [WriterSubst.toFun_writer_of_mem hmem_σ]
        rw [show σ.bindings = σL.bindings.map (fun p => (backW p.1, unliftTermMap backVar p.2))
          from rfl, List.mem_map] at hmem_σ
        rcases hmem_σ with ⟨⟨u, s⟩, hus, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        -- Filter `τ` to writers in `a.vars ∪ h.vars`.
        let keep : AgentVar Ag V → Bool := fun z =>
          decide (GLPVar.writer z ∈ a.vars ∨ GLPVar.writer z ∈ h.vars)
        let τ₁ := τ.filterDom keep
        have hτ₁_agree : ∀ z, (GLPVar.writer z ∈ a.vars ∨ GLPVar.writer z ∈ h.vars) →
            τ₁.toFun (.writer z) = τ.toFun (.writer z) :=
          fun z hz => filterDom_toFun_of_true τ keep (decide_eq_true hz)
        have hτ₁_unif : a.subst τ₁.toFun = h.subst τ₁.toFun := by
          have hA : a.subst τ₁.toFun = a.subst τ.toFun :=
            Atom.subst_congr (fun v hv => by
              cases v with
              | reader _ => rfl
              | writer z => exact hτ₁_agree z (Or.inl hv))
          have hH : h.subst τ₁.toFun = h.subst τ.toFun :=
            Atom.subst_congr (fun v hv => by
              cases v with
              | reader _ => rfl
              | writer z => exact hτ₁_agree z (Or.inr hv))
          rw [hA, hH, hτ]
        -- Forward map `fwdW`, `fwdR : AgentVar Ag V → LiftedVar Ag V` inverting `backW`/`backR` on
        -- `FW`/`FR` and injective on all variables of `a`, `h`, `τ₁`!
        let invRho : AgentVar Ag V → AgentVar Ag V := Function.invFun ρ.onBase
        have hinvRho : ∀ x, invRho (ρ.onBase x) = x := Function.leftInverse_invFun ρ.injective
        let g₀W : AgentVar Ag V → LiftedVar Ag V := fun z =>
          if z ∈ aW then wl.fw z else mapCL (invRho z)
        let g₀R : AgentVar Ag V → LiftedVar Ag V := fun z =>
          if z ∈ aR then Sum.inl z else mapCL (invRho z)
        have hg₀W_a : ∀ x ∈ aW, g₀W x = wl.fw x := fun x hx => by simp [g₀W, hx]
        have hg₀W_c : ∀ x ∈ cW, g₀W (ρ.onBase x) = mapCL x := fun x hx => by
          have hnot : ρ.onBase x ∉ aW := fun hm => hdisj_aW_cW _ hm x hx rfl
          simp [g₀W, hnot, hinvRho]
        have hg₀R_a : ∀ x ∈ aR, g₀R x = Sum.inl x := fun x hx => by simp [g₀R, hx]
        have hg₀R_c : ∀ x ∈ cR, g₀R (ρ.onBase x) = mapCL x := fun x hx => by
          have hnot : ρ.onBase x ∉ aR := fun hm => hdisj_aR_cR _ hm x hx rfl
          simp [g₀R, hnot, hinvRho]
        let allBaseVars : List (GLPVar (AgentVar Ag V)) :=
          a.vars ++ h.vars ++ τ₁.bindings.flatMap (fun p => GLPVar.writer p.1 :: termVars p.2)
        let TW : Finset (AgentVar Ag V) := allBaseVars.toFinset.image GLPVar.base ∪ FW
        let TR : Finset (AgentVar Ag V) := allBaseVars.toFinset.image GLPVar.base ∪ FR
        have : Infinite (LiftedVar Ag V) := Infinite.of_injective Sum.inr Sum.inr_injective
        obtain ⟨fwdW, hfwdW_K, _, hfwdW_inj⟩ :=
          exists_extend_inj_on_finset TW FW KW g₀W
            (fun z₁ hz₁ z₂ hz₂ hEq => by
              rcases Finset.mem_union.mp hz₁ with h1 | h1 <;>
              rcases Finset.mem_union.mp hz₂ with h2 | h2
              · rw [hg₀W_a z₁ h1, hg₀W_a z₂ h2] at hEq; exact wl.fw_inj hEq
              · rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
                rw [hg₀W_a z₁ h1, hg₀W_c x₂ hx₂] at hEq
                exact False.elim (hdisj_aW_cW_L z₁ h1 x₂ hx₂ hEq)
              · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
                rw [hg₀W_c x₁ hx₁, hg₀W_a z₂ h2] at hEq
                exact False.elim (hdisj_aW_cW_L z₂ h2 x₁ hx₁ hEq.symm)
              · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
                rw [hg₀W_c x₁ hx₁, hg₀W_c x₂ hx₂] at hEq
                exact congrArg ρ.onBase (hmapCL_inj hEq))
        obtain ⟨fwdR, hfwdR_K, _, hfwdR_inj⟩ :=
          exists_extend_inj_on_finset TR FR KR g₀R
            (fun z₁ hz₁ z₂ hz₂ hEq => by
              rcases Finset.mem_union.mp hz₁ with h1 | h1 <;>
              rcases Finset.mem_union.mp hz₂ with h2 | h2
              · rw [hg₀R_a z₁ h1, hg₀R_a z₂ h2] at hEq; exact Sum.inl_injective hEq
              · rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
                rw [hg₀R_a z₁ h1, hg₀R_c x₂ hx₂] at hEq
                exact False.elim (hdisj_aR_cR_L z₁ h1 x₂ hx₂ hEq)
              · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
                rw [hg₀R_c x₁ hx₁, hg₀R_a z₂ h2] at hEq
                exact False.elim (hdisj_aR_cR_L z₂ h2 x₁ hx₁ hEq.symm)
              · rcases Finset.mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
                rcases Finset.mem_image.mp h2 with ⟨x₂, hx₂, rfl⟩
                rw [hg₀R_c x₁ hx₁, hg₀R_c x₂ hx₂] at hEq
                exact congrArg ρ.onBase (hmapCL_inj hEq))
        let fwdVar : GLPVar (AgentVar Ag V) → GLPVar (LiftedVar Ag V)
          | .writer z => .writer (fwdW z)
          | .reader z => .reader (fwdR z)
        have hfwdW_a : ∀ x ∈ aW, fwdW x = wl.fw x := fun x hx =>
          (hfwdW_K x (Finset.mem_union_left _ hx)).trans (hg₀W_a x hx)
        have hfwdW_c : ∀ x ∈ cW, fwdW (ρ.onBase x) = mapCL x := fun x hx =>
          (hfwdW_K _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).trans
            (hg₀W_c x hx)
        have hfwdR_a : ∀ x ∈ aR, fwdR x = Sum.inl x := fun x hx =>
          (hfwdR_K x (Finset.mem_union_left _ hx)).trans (hg₀R_a x hx)
        have hfwdR_c : ∀ x ∈ cR, fwdR (ρ.onBase x) = mapCL x := fun x hx =>
          (hfwdR_K _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).trans
            (hg₀R_c x hx)
        have hfwdVar_inj : ∀ v₁ ∈ allBaseVars, ∀ v₂ ∈ allBaseVars,
            fwdVar v₁ = fwdVar v₂ → v₁ = v₂ := by
          intro v₁ hv₁ v₂ hv₂ hEq
          cases v₁ with
          | writer z₁ =>
            cases v₂ with
            | writer z₂ =>
              simp only [fwdVar, GLPVar.writer.injEq] at hEq
              have hz₁ : z₁ ∈ TW := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.writer z₁, List.mem_toFinset.mpr hv₁, rfl⟩)
              have hz₂ : z₂ ∈ TW := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.writer z₂, List.mem_toFinset.mpr hv₂, rfl⟩)
              exact congrArg GLPVar.writer (hfwdW_inj z₁ hz₁ z₂ hz₂ hEq)
            | reader _ => simp [fwdVar] at hEq
          | reader z₁ =>
            cases v₂ with
            | writer _ => simp [fwdVar] at hEq
            | reader z₂ =>
              simp only [fwdVar, GLPVar.reader.injEq] at hEq
              have hz₁ : z₁ ∈ TR := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.reader z₁, List.mem_toFinset.mpr hv₁, rfl⟩)
              have hz₂ : z₂ ∈ TR := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.reader z₂, List.mem_toFinset.mpr hv₂, rfl⟩)
              exact congrArg GLPVar.reader (hfwdR_inj z₁ hz₁ z₂ hz₂ hEq)
        -- Lift `τ₁` via `fwdVar`.
        let τL : WriterSubst (LiftedLang Ag AppFn AppRel n) (LiftedVar Ag V) :=
          { bindings := τ₁.bindings.map (fun p => (fwdW p.1, liftTermMap (n := n) fwdVar p.2))
            not_writer := by
              intro p hp
              rw [List.mem_map] at hp
              rcases hp with ⟨⟨z, r⟩, hzr, rfl⟩
              have hnw := τ₁.not_writer (z, r) hzr
              cases r with
              | var wv => cases wv <;> simp [fwdVar] at hnw ⊢
              | func _ _ => rfl
            joint_so := by
              have hflat : (τ₁.bindings.map
                  (fun p => (fwdW p.1, liftTermMap (n := n) fwdVar p.2))).flatMap
                  (fun p => GLPVar.writer p.1 :: termVars p.2) =
                  (τ₁.bindings.flatMap
                    (fun p => GLPVar.writer p.1 :: termVars p.2)).map fwdVar := by
                induction τ₁.bindings with
                | nil => rfl
                | cons hd tl ih =>
                  simp only [List.map_cons, List.flatMap_cons, List.map_append,
                    liftTermMap_vars, ih]
                  rfl
              rw [hflat]
              exact List.Nodup.map_on (fun v₁ hv₁ v₂ hv₂ =>
                hfwdVar_inj v₁ (List.mem_append_right _ hv₁) v₂ (List.mem_append_right _ hv₂))
                τ₁.joint_so }
        have hτL_toFun : ∀ z ∈ FW,
            τL.toFun (.writer (fwdW z)) = liftTermMap (n := n) fwdVar (τ₁.toFun (.writer z)) := by
          intro z hz
          cases hlz : τ₁.lookup z with
          | none =>
            have hnot_dom : fwdW z ∉ τL.dom := by
              intro hmem
              rw [WriterSubst.dom_eq_map_fst, List.mem_map] at hmem
              rcases hmem with ⟨⟨u', r'⟩, hu'r', huEq⟩
              rw [show τL.bindings = τ₁.bindings.map
                (fun p => (fwdW p.1, liftTermMap (n := n) fwdVar p.2)) from rfl,
                List.mem_map] at hu'r'
              rcases hu'r' with ⟨⟨z', r⟩, hz'r, hEq⟩
              have hfz' : fwdW z' = fwdW z := ((Prod.mk.inj hEq).1).trans huEq
              have hz'_TW : z' ∈ TW := Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨.writer z',
                  List.mem_toFinset.mpr (List.mem_append_right _
                    (List.mem_flatMap.mpr ⟨(z', r), hz'r, List.mem_cons_self ..⟩)), rfl⟩)
              have hz'_eq : z' = z := hfwdW_inj z' hz'_TW z (Finset.mem_union_right _ hz) hfz'
              subst hz'_eq
              exact (τ₁.lookup_eq_none_iff z').mp hlz (List.mem_map.mpr ⟨(z', r), hz'r, rfl⟩)
            rw [WriterSubst.toFun_writer_of_not_mem hnot_dom,
              WriterSubst.toFun_writer_of_not_mem ((τ₁.lookup_eq_none_iff z).mp hlz)]
            rfl
          | some r =>
            have hmem_τ₁ := (τ₁.lookup_eq_some_iff z r).mp hlz
            have hmem_τL : (fwdW z, liftTermMap (n := n) fwdVar r) ∈ τL.bindings :=
              List.mem_map.mpr ⟨(z, r), hmem_τ₁, rfl⟩
            rw [WriterSubst.toFun_writer_of_mem hmem_τL, WriterSubst.toFun_writer_of_mem hmem_τ₁]
        -- `τL` unifies `aL` and `hL`!
        have hτL_unif : aL.subst τL.toFun = hL.subst τL.toFun := by
          have hlft_term_a : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
              (∀ wv ∈ termVars t, wv ∈ a.vars) →
              (liftTermMap (n := n) wl.apply t).subst τL.toFun =
                liftTermMap (n := n) fwdVar (t.subst τ₁.toFun) := by
            intro t
            induction t with
            | var wv =>
              intro hi
              have hwv := hi wv (by simp [termVars_var])
              cases wv with
              | reader x =>
                simp only [WriterLift.apply_reader, liftTermMap_var, Term.subst,
                  WriterSubst.toFun_reader, fwdVar]
                exact congrArg (fun z => Term.var (GLPVar.reader z))
                  (hfwdR_a x ((haR_iff x).mpr hwv)).symm
              | writer x =>
                have hx : x ∈ aW := (haW_iff x).mpr hwv
                simpa [Term.subst, hfwdW_a x hx] using
                  hτL_toFun x (Finset.mem_union_left _ hx)
            | func g ts ih =>
              intro hi
              simp only [liftTermMap_func, Term.subst]
              congr 1; funext j
              exact ih j (fun wv hwv => hi wv (by
                rw [termVars_func, List.mem_flatMap]; exact ⟨j, List.mem_finRange j, hwv⟩))
          have hlft_term_h : ∀ t : (MaGLPLang Ag AppFn AppRel).Term (GLPVar (AgentVar Ag V)),
              (∀ wv ∈ termVars t, wv ∈ c.head.vars) →
              ((liftTermMap (n := n) (GLPVar.map Sum.inl) t).relabel ρL.apply).subst τL.toFun =
                liftTermMap (n := n) fwdVar ((t.relabel ρ.apply).subst τ₁.toFun) := by
            intro t
            induction t with
            | var wv =>
              intro hi
              have hwv := hi wv (by simp [termVars_var])
              cases wv with
              | reader x =>
                simp only [liftTermMap_var, Term.relabel, Term.subst, GLPVar.map_reader,
                  ρL.apply_reader, ρ.apply_reader, WriterSubst.toFun_reader, fwdVar]
                exact congrArg (fun z => Term.var (GLPVar.reader z))
                  (hfwdR_c x ((hcR_iff x).mpr hwv)).symm
              | writer x =>
                have hx : x ∈ cW := (hcW_iff x).mpr hwv
                simpa [Term.relabel, Term.subst, ρL.apply_writer,
                  ρ.apply_writer, hfwdW_c x hx, mapCL] using
                  hτL_toFun (ρ.onBase x)
                    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
            | func g ts ih =>
              intro hi
              simp only [liftTermMap_func, Term.relabel, Term.subst]
              congr 1; funext j
              exact ih j (fun wv hwv => hi wv (by
                rw [termVars_func, List.mem_flatMap]; exact ⟨j, List.mem_finRange j, hwv⟩))
          have hlft_a : aL.subst τL.toFun =
              liftAtomMap (n := n) fwdVar (a.subst τ₁.toFun) := by
            have hgen : ∀ e : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)),
                (∀ wv ∈ e.vars, wv ∈ a.vars) →
                (liftAtomMap (n := n) wl.apply e).subst τL.toFun =
                  liftAtomMap (n := n) fwdVar (e.subst τ₁.toFun) := by
              intro e he
              cases e with
              | mk k r args =>
                rw [liftAtomMap_subst, Atom.subst_mk, liftAtomMap_mk]
                congr 1; funext i
                exact hlft_term_a (args i) (fun wv hwv => he wv (Atom.mem_vars.mpr ⟨i, hwv⟩))
            exact hgen a (fun _ hwv => hwv)
          have hlft_h : hL.subst τL.toFun =
              liftAtomMap (n := n) fwdVar (h.subst τ₁.toFun) := by
            change ((liftAtomMap (n := n) (GLPVar.map Sum.inl) c.head).relabel ρL.apply).subst
              τL.toFun = liftAtomMap (n := n) fwdVar ((c.head.relabel ρ.apply).subst τ₁.toFun)
            have hgen : ∀ e : Atom (MaGLPLang Ag AppFn AppRel) (GLPVar (AgentVar Ag V)),
                (∀ wv ∈ e.vars, wv ∈ c.head.vars) →
                ((liftAtomMap (n := n) (GLPVar.map Sum.inl) e).relabel ρL.apply).subst τL.toFun =
                  liftAtomMap (n := n) fwdVar ((e.relabel ρ.apply).subst τ₁.toFun) := by
              intro e he
              cases e with
              | mk k r args =>
                change Atom.mk k (LiftedRel.base r)
                    (fun i => ((liftTermMap _ (args i)).relabel _).subst _) =
                  Atom.mk k (LiftedRel.base r)
                    (fun i => liftTermMap _ (((args i).relabel _).subst _))
                congr 1; funext i
                exact hlft_term_h (args i) (fun wv hwv => he wv (Atom.mem_vars.mpr ⟨i, hwv⟩))
            exact hgen c.head (fun _ hwv => hwv)
          rw [hlft_a, hlft_h, hτ₁_unif]
        -- Apply `isWriterMGU_self_factor` to `hσL` and `τL` at `.writer u`!
        have hfacL := isWriterMGU_self_factor hσL hτL_unif (.writer u)
        rw [WriterSubst.toFun_writer_of_mem hus] at hfacL
        -- Every variable of `u` and `s` lies in `aL.vars ++ hL.vars`, with `fwdVar ∘ backVar = id`.
        have hu_mem : GLPVar.writer u ∈ aL.vars ∨ GLPVar.writer u ∈ hL.vars :=
          WriterSubst.mem_dom_of_isWriterMGU hσL (List.mem_map.mpr ⟨(u, s), hus, rfl⟩)
        have hs_mem : ∀ wv ∈ termVars s, wv ∈ aL.vars ∨ wv ∈ hL.vars := fun wv hwv =>
          WriterSubst.mem_vars_of_unifier_rhs hσL.unifies hapartL_ah hus hu_mem hwv
        have hback_in_ah : ∀ wv, (wv ∈ aL.vars ∨ wv ∈ hL.vars) →
            backVar wv ∈ a.vars ++ h.vars ∧ fwdVar (backVar wv) = wv := by
          intro wv hwv
          rcases hwv with haL | hhL
          · rw [liftAtomMap_vars, List.mem_map] at haL
            rcases haL with ⟨w₀, hw₀, rfl⟩
            cases w₀ with
            | writer x =>
              have hx : x ∈ aW := (haW_iff x).mpr hw₀
              simp only [WriterLift.apply_writer, backVar, fwdVar, hbackW_a x hx, hfwdW_a x hx,
                and_true]
              exact List.mem_append_left _ hw₀
            | reader x =>
              have hx : x ∈ aR := (haR_iff x).mpr hw₀
              simp only [WriterLift.apply_reader, backVar, fwdVar, hbackR_a x hx, hfwdR_a x hx,
                and_true]
              exact List.mem_append_left _ hw₀
          · change wv ∈ ((liftAtomMap (n := n) (GLPVar.map Sum.inl) c.head).relabel ρL.apply).vars
              at hhL
            rw [Atom.vars_relabel, liftAtomMap_vars, List.mem_map] at hhL
            rcases hhL with ⟨w₁, hw₁, rfl⟩
            rw [List.mem_map] at hw₁
            rcases hw₁ with ⟨w₀, hw₀, rfl⟩
            cases w₀ with
            | writer x =>
              have hx : x ∈ cW := (hcW_iff x).mpr hw₀
              have hmem_h : GLPVar.writer (ρ.onBase x) ∈ h.vars := by
                change GLPVar.writer (ρ.onBase x) ∈ (c.head.relabel ρ.apply).vars
                rw [Atom.vars_relabel, List.mem_map]
                exact ⟨.writer x, hw₀, rfl⟩
              simp only [GLPVar.map_writer, ρL.apply_writer, backVar, fwdVar]
              rw [show ρL.onBase (Sum.inl x) = mapCL x from rfl, hbackW_c x hx, hfwdW_c x hx]
              exact ⟨List.mem_append_right _ hmem_h, rfl⟩
            | reader x =>
              have hx : x ∈ cR := (hcR_iff x).mpr hw₀
              have hmem_h : GLPVar.reader (ρ.onBase x) ∈ h.vars := by
                change GLPVar.reader (ρ.onBase x) ∈ (c.head.relabel ρ.apply).vars
                rw [Atom.vars_relabel, List.mem_map]
                exact ⟨.reader x, hw₀, rfl⟩
              simp only [GLPVar.map_reader, ρL.apply_reader, backVar, fwdVar]
              rw [show ρL.onBase (Sum.inl x) = mapCL x from rfl, hbackR_c x hx, hfwdR_c x hx]
              exact ⟨List.mem_append_right _ hmem_h, rfl⟩
        have hbackW_mem_FW : ∀ w, (GLPVar.writer w ∈ aL.vars ∨ GLPVar.writer w ∈ hL.vars) →
            backW w ∈ FW := by
          intro w hw
          rcases hw with haL | hhL
          · rw [liftAtomMap_vars, List.mem_map] at haL
            rcases haL with ⟨w₀, hw₀, hEq⟩
            cases w₀ with
            | writer x =>
              simp only [WriterLift.apply_writer, GLPVar.writer.injEq] at hEq; subst hEq
              have hx : x ∈ aW := (haW_iff x).mpr hw₀
              rw [hbackW_a x hx]; exact Finset.mem_union_left _ hx
            | reader _ => simp at hEq
          · change GLPVar.writer w ∈
              ((liftAtomMap (n := n) (GLPVar.map Sum.inl) c.head).relabel ρL.apply).vars at hhL
            rw [Atom.vars_relabel, liftAtomMap_vars, List.mem_map] at hhL
            rcases hhL with ⟨w₁, hw₁, hEq⟩
            rw [List.mem_map] at hw₁
            rcases hw₁ with ⟨w₀, hw₀, rfl⟩
            cases w₀ with
            | writer x =>
              simp only [GLPVar.map_writer, ρL.apply_writer, GLPVar.writer.injEq] at hEq; subst hEq
              have hx : x ∈ cW := (hcW_iff x).mpr hw₀
              rw [show ρL.onBase (Sum.inl x) = mapCL x from rfl, hbackW_c x hx]
              exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
            | reader _ => simp [ρL.apply_reader] at hEq
        have hlft_subst_s :
            liftTermMap (n := n) fwdVar ((unliftTermMap backVar s).subst τ₁.toFun) =
              s.subst τL.toFun := by
          have hgen : ∀ s' : (LiftedLang Ag AppFn AppRel n).Term (GLPVar (LiftedVar Ag V)),
              (∀ wv ∈ termVars s', wv ∈ aL.vars ∨ wv ∈ hL.vars) →
              liftTermMap (n := n) fwdVar ((unliftTermMap backVar s').subst τ₁.toFun) =
                s'.subst τL.toFun := by
            intro s'
            induction s' with
            | var wv =>
              intro hsm
              have hwv := hsm wv (by simp [termVars_var])
              have hbi := hback_in_ah wv hwv
              cases wv with
              | reader r =>
                simp only [unliftTermMap_var, backVar, Term.subst, WriterSubst.toFun_reader,
                  liftTermMap_var]
                exact congrArg Term.var hbi.2
              | writer w =>
                have hfwd_eq : fwdW (backW w) = w := by
                  have := hbi.2
                  simp only [backVar, fwdVar, GLPVar.writer.injEq] at this
                  exact this
                simp only [unliftTermMap_var, backVar, Term.subst]
                rw [← hτL_toFun (backW w) (hbackW_mem_FW w hwv), hfwd_eq]
            | func g ts ih =>
              intro hsm
              change Term.func g (fun i =>
                  liftTermMap fwdVar ((unliftTermMap backVar (ts i)).subst τ₁.toFun)) =
                Term.func g (fun i => (ts i).subst τL.toFun)
              congr 1; funext j
              exact ih j (fun wv hwv => hsm wv (by
                rw [termVars_func, List.mem_flatMap]; exact ⟨j, List.mem_finRange j, hwv⟩))
          exact hgen s hs_mem
        have hfwd_u_eq : fwdW (backW u) = u := by
          have := (hback_in_ah (.writer u) hu_mem).2
          simp only [backVar, fwdVar, GLPVar.writer.injEq] at this
          exact this
        have hlft_eq :
            liftTermMap (n := n) fwdVar ((unliftTermMap backVar s).subst τ₁.toFun) =
              liftTermMap (n := n) fwdVar (τ₁.toFun (.writer (backW u))) := by
          rw [hlft_subst_s, hfacL, ← hτL_toFun (backW u) (hbackW_mem_FW u hu_mem), hfwd_u_eq]
        have hτ₁_vars_in : ∀ wv ∈ a.vars ++ h.vars,
            ∀ w' ∈ termVars (τ₁.toFun wv), w' ∈ allBaseVars := by
          intro wv hwv w' hw'
          cases wv with
          | reader r =>
            simp only [WriterSubst.toFun_reader, termVars_var, List.mem_singleton] at hw'
            subst hw'; exact List.mem_append_left _ hwv
          | writer z =>
            cases hlz : τ₁.lookup z with
            | none =>
              rw [WriterSubst.toFun_writer_of_not_mem ((τ₁.lookup_eq_none_iff z).mp hlz),
                termVars_var, List.mem_singleton] at hw'
              subst hw'; exact List.mem_append_left _ hwv
            | some r =>
              have hmr := (τ₁.lookup_eq_some_iff z r).mp hlz
              rw [WriterSubst.toFun_writer_of_mem hmr] at hw'
              exact List.mem_append_right _
                (List.mem_flatMap.mpr ⟨(z, r), hmr, List.mem_cons_of_mem _ hw'⟩)
        have hτ₁_eq : (unliftTermMap backVar s).subst τ₁.toFun = τ₁.toFun (.writer (backW u)) := by
          refine liftTermMap_inj_on fwdVar allBaseVars hfwdVar_inj ?_ ?_ hlft_eq
          · intro w' hw'
            rw [termVars_subst, unliftTermMap_vars, List.mem_flatMap] at hw'
            rcases hw' with ⟨wv, hwv, hw'⟩
            rw [List.mem_map] at hwv
            rcases hwv with ⟨v₀, hv₀, rfl⟩
            exact hτ₁_vars_in (backVar v₀) (hback_in_ah v₀ (hs_mem v₀ hv₀)).1 w' hw'
          · intro w' hw'
            exact hτ₁_vars_in (.writer (backW u)) (hback_in_ah (.writer u) hu_mem).1 w' hw'
        have hagree_lhs : (unliftTermMap backVar s).subst τ.toFun =
            (unliftTermMap backVar s).subst τ₁.toFun := by
          apply subst_congr_term
          intro wv hwv
          rw [unliftTermMap_vars, List.mem_map] at hwv
          rcases hwv with ⟨v₀, hv₀, rfl⟩
          have hmem := (hback_in_ah v₀ (hs_mem v₀ hv₀)).1
          cases v₀ with
          | reader _ => rfl
          | writer w => exact (hτ₁_agree (backW w) (List.mem_append.mp hmem)).symm
        have hagree_rhs : τ.toFun (.writer (backW u)) = τ₁.toFun (.writer (backW u)) :=
          (hτ₁_agree (backW u) (List.mem_append.mp (hback_in_ah (.writer u) hu_mem).1)).symm
        rw [hagree_lhs, hagree_rhs]
        exact hτ₁_eq
  exact hnot ((canReduceWith_iff a c).mpr
    ⟨(c.relabel ρ.apply).body, σ, (glpReduction_iff _ _ _ _).mpr ⟨ρ, hapart, rfl, hσ_mgu⟩⟩)

end AgentReduceLift

end Papers.arxiv_2607_21189
