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

public import Papers.arxiv_2607_21189.SocialGraph

import Mathlib.Tactic.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Grassroots Social Graph Cold-Call Execution Trace (Section 4)

This module constructs the explicit 7-step local maGLP execution trace of `socialGraphProgram`
showing that any agent `q ∈ P` starting from the universal initial state `maGLPInitLocal 0` can
prepare a cold-call `msg(p, intro(q, Resp))` to any target agent `p ∈ P` with a `q`-owned response
writer `Resp` (`main.tex:548, 591`), used in `Grassroots.lean` to prove Theorem 5.1 and
Corollary 5.4.

## Main results

- `socialGraph_coldcall_ready`: 7-step unary trajectory from `maGLPInitLocal 0` to a local state
  resolving `netOutVar` via `NetOutResolve` to `[msg(p, intro(q, Resp)) | nextOut?]`.
-/

public section

namespace Papers.arxiv_2607_21189

open FirstOrder FirstOrder.Language

universe u v

section ColdCallExecution

variable {Ag : Type u}

/-- Involution on `AgentVar Ag ℕ` mapping template variables `sgVar k` (`k < bound`) to
`AgentVar.fresh q (offset + k)` whenever `bound ≤ offset`. -/
private noncomputable def sgSwapFn [DecidableEq Ag] [Nonempty Ag]
    (q : Ag) (offset bound : ℕ) : AgentVar Ag ℕ → AgentVar Ag ℕ
  | .anon s => .anon s
  | .owned a s => .owned a s
  | .fresh a k =>
    if a = Classical.arbitrary Ag ∧ k < bound then .fresh q (offset + k)
    else if a = q ∧ offset ≤ k ∧ k < offset + bound then
      .fresh (Classical.arbitrary Ag) (k - offset)
    else .fresh a k

private theorem sgSwapFn_involutive [DecidableEq Ag] [Nonempty Ag]
    (q : Ag) {offset bound : ℕ} (hbo : bound ≤ offset) :
    Function.Involutive (sgSwapFn q offset bound) := by
  intro x
  cases x with
  | anon _ => rfl
  | owned _ _ => rfl
  | fresh a k =>
    by_cases h1 : a = Classical.arbitrary Ag ∧ k < bound
    · have hnot1 : ¬ (q = Classical.arbitrary Ag ∧ offset + k < bound) := fun h => by omega
      have h2 : q = q ∧ offset ≤ offset + k ∧ offset + k < offset + bound :=
        ⟨rfl, by omega, by omega⟩
      have hs1 : sgSwapFn q offset bound (.fresh a k) = .fresh q (offset + k) := by
        simp [sgSwapFn, h1]
      rw [hs1]
      simp [sgSwapFn, hnot1, h2, h1.1]
    · by_cases h2 : a = q ∧ offset ≤ k ∧ k < offset + bound
      · have h3 : Classical.arbitrary Ag = Classical.arbitrary Ag ∧ k - offset < bound :=
          ⟨rfl, by omega⟩
        have hnot2 : ¬ (q = Classical.arbitrary Ag ∧ k < bound) := fun h => by omega
        have hs1 : sgSwapFn q offset bound (.fresh a k) =
            .fresh (Classical.arbitrary Ag) (k - offset) := by
          simp [sgSwapFn, h2, hnot2]
        rw [hs1]
        simp [sgSwapFn, h3, h2.1, Nat.add_sub_cancel' h2.2.1]
      · have hs1 : sgSwapFn q offset bound (.fresh a k) = .fresh a k := by
          simp [sgSwapFn, h1, h2]
        rw [hs1, hs1]

private noncomputable def sgRename [DecidableEq Ag] [Nonempty Ag]
    (q : Ag) {offset bound : ℕ} (hbo : bound ≤ offset) : GLPRenaming (AgentVar Ag ℕ) :=
  ⟨sgSwapFn q offset bound, (sgSwapFn_involutive q hbo).injective⟩

private theorem sgRename_sgVar [DecidableEq Ag] [Nonempty Ag]
    (q : Ag) {offset bound k : ℕ} (hbo : bound ≤ offset) (hk : k < bound) :
    (sgRename q hbo).onBase (sgVar k) = AgentVar.fresh q (offset + k) := by
  change sgSwapFn q offset bound (.fresh (Classical.arbitrary Ag) k) = AgentVar.fresh q (offset + k)
  simp [sgSwapFn, hk]

private theorem sg_writer_mgu_of_list [DecidableEq Ag]
    {a h : Atom (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ))}
    {σ : WriterSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ)}
    (hunif : a.subst σ.toFun = h.subst σ.toFun)
    (hgen : ∀ x ∈ σ.dom, ∀ τ : WriterSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ),
      a.subst τ.toFun = h.subst τ.toFun →
      (σ.toFun (.writer x)).subst τ.toFun = τ.toFun (.writer x)) :
    IsWriterMGU a h σ := by
  rw [isWriterMGU_iff]
  refine ⟨hunif, fun τ hτ => ?_⟩
  rw [moreGeneralWriterSubst_iff]
  refine ⟨τ, fun w => ?_⟩
  cases w with
  | reader y => rfl
  | writer x =>
    by_cases hx : x ∈ σ.dom
    · exact hgen x hx τ hτ
    · rw [WriterSubst.toFun_writer_of_not_mem hx]; rfl

private theorem sg_atom_arg_eq {n₁ n₂ : ℕ}
    {r₁ : (SocialGraphLang.{u, v} Ag).Relations n₁}
    {r₂ : (SocialGraphLang.{u, v} Ag).Relations n₂}
    {ts₁ : Fin n₁ → (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ))}
    {ts₂ : Fin n₂ → (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ))}
    (h : (⟨n₁, r₁, ts₁⟩ : Atom (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ))) =
      ⟨n₂, r₂, ts₂⟩)
    (hn : n₁ = n₂) (hr : HEq r₁ r₂) (i : Fin n₁) :
    ts₁ i = ts₂ (Fin.cast hn i) := by
  subst hn
  have hr' : r₁ = r₂ := eq_of_heq hr
  subst hr'
  cases h
  rfl

private theorem sg_func_arg_eq {n : ℕ} {f : (SocialGraphLang.{u, v} Ag).Functions n}
    {ts₁ ts₂ : Fin n → (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ))}
    (h : Term.func f ts₁ = Term.func f ts₂) (i : Fin n) :
    ts₁ i = ts₂ i := by
  cases h; rfl

private theorem sg_not_canReduceWith_of_ne_rel [DecidableEq Ag]
    {a : Atom (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ))}
    {c : Clause (SocialGraphLang.{u, v} Ag) (GLPVar (AgentVar Ag ℕ))}
    (hne : ¬ (a.arity = c.head.arity ∧ HEq a.rel c.head.rel)) :
    ¬ CanReduceWith a c := by
  intro hcr
  rw [canReduceWith_iff] at hcr
  rcases hcr with ⟨b, σ, hred⟩
  rw [glpReduction_iff] at hred
  rcases hred with ⟨ρ, _, _, hmgu⟩
  have hu := hmgu.unifies
  cases a
  cases c with
  | mk hd bd =>
    cases hd
    simp only [Clause.relabel_head, Atom.relabel_mk, Atom.subst_mk, Atom.mk.injEq] at hu
    exact hne ⟨hu.1, hu.2.1⟩

/-- Helper: lift a single unary `Reduce` step of agent `q ∈ P` to a transition in
`(maGLPMTS M initId P).ts`. -/
private theorem maGLP_step_of_reduce [DecidableEq Ag]
    {M : GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ)} {initId : ℕ}
    {P : Finset Ag} {q : Ag} (hq : q ∈ P)
    {c : Config P (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ)}
    {sq' : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ}
    (d : MaGLPReduceStep M q (c ⟨q, hq⟩) sq') :
    (maGLPMTS M initId P).ts.step c (Function.update c ⟨q, hq⟩ sq') := by
  have hne_s : c ⟨q, hq⟩ ≠ sq' := by
    intro hEq
    by_cases hm : sq'.materialized = true
    · have hmat : materializeLocal q sq' = sq' := materializeLocal_of_true hm
      exact d.res_ne (by rw [hEq, hmat])
    · exact hm d.mat_eq
  let tx : TaggedTransaction Ag (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ) :=
    ⟨{q}, Finset.singleton_nonempty q,
      ⟨fun _ => c ⟨q, hq⟩, fun _ => sq',
        fun h => hne_s (congrFun h ⟨q, Finset.mem_singleton_self q⟩)⟩⟩
  refine ⟨tx, Or.inl ⟨q, rfl, ⟨d⟩⟩, Finset.singleton_subset_iff.mpr hq, ?_, ?_⟩
  · intro x hx
    have hxq : x = q := Finset.mem_singleton.mp hx
    subst hxq
    simp [tx, Function.update_self]
  · intro ⟨x, hx⟩ hnot
    have hne : (⟨x, hx⟩ : P) ≠ ⟨q, hq⟩ := fun h => hnot (by
      have := congrArg Subtype.val h; exact Finset.mem_singleton.mpr this)
    rw [isStationary_iff]
    simp [Function.update_of_ne hne]

/-- Helper: lift a single unary `UserSend` step of agent `q ∈ P` to a transition in
`(maGLPMTS M initId P).ts`. -/
private theorem maGLP_step_of_userSend [DecidableEq Ag]
    {M : GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ)} {initId : ℕ}
    {P : Finset Ag} {q : Ag} (hq : q ∈ P)
    {c : Config P (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ)}
    {sq' : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ}
    (d : MaGLPUserSendStep P q (c ⟨q, hq⟩) sq') :
    (maGLPMTS M initId P).ts.step c (Function.update c ⟨q, hq⟩ sq') := by
  have hne_s : c ⟨q, hq⟩ ≠ sq' := by
    intro hEq
    by_cases hm : sq'.materialized = true
    · have hmat : materializeLocal q sq' = sq' := materializeLocal_of_true hm
      have h := d.nextUserIn_ne
      rw [← d.userIn_eq] at h
      rw [hEq, hmat] at h
      exact h rfl
    · exact hm d.mat_eq
  let tx : TaggedTransaction Ag (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ) :=
    ⟨{q}, Finset.singleton_nonempty q,
      ⟨fun _ => c ⟨q, hq⟩, fun _ => sq',
        fun h => hne_s (congrFun h ⟨q, Finset.mem_singleton_self q⟩)⟩⟩
  refine ⟨tx, Or.inr (Or.inr (Or.inr ⟨q, rfl, ⟨d⟩⟩)), Finset.singleton_subset_iff.mpr hq, ?_, ?_⟩
  · intro x hx
    have hxq : x = q := Finset.mem_singleton.mp hx
    subst hxq
    simp [tx, Function.update_self]
  · intro ⟨x, hx⟩ hnot
    have hne : (⟨x, hx⟩ : P) ≠ ⟨q, hq⟩ := fun h => hnot (by
      have := congrArg Subtype.val h; exact Finset.mem_singleton.mpr this)
    rw [isStationary_iff]
    simp [Function.update_of_ne hne]

/-- Helper: lift a single self-`Communicate` step of agent `q ∈ P` to a transition in
`(maGLPMTS M initId P).ts`. -/
private theorem maGLP_step_of_selfComm [DecidableEq Ag]
    {M : GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ)} {initId : ℕ}
    {P : Finset Ag} {q : Ag} (hq : q ∈ P)
    {c : Config P (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ)}
    {sq' : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ}
    (d : MaGLPCommStep q q (c ⟨q, hq⟩) (c ⟨q, hq⟩) sq' sq') :
    (maGLPMTS M initId P).ts.step c (Function.update c ⟨q, hq⟩ sq') := by
  have hne_s : c ⟨q, hq⟩ ≠ sq' := by
    intro hEq
    by_cases hm : sq'.materialized = true
    · have hmat : materializeLocal q sq' = sq' := materializeLocal_of_true hm
      exact d.goals_q_ne (by rw [hEq, hmat])
    · exact hm d.mat_q_eq
  have hpq : ({q, q} : Finset Ag) = {q} := Finset.pair_eq_singleton q
  let tx : TaggedTransaction Ag (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ) :=
    ⟨{q, q}, ⟨q, Finset.mem_insert_self q {q}⟩,
      ⟨fun _ => c ⟨q, hq⟩, fun _ => sq',
        fun h => hne_s (congrFun h ⟨q, Finset.mem_insert_self q {q}⟩)⟩⟩
  refine ⟨tx, Or.inr (Or.inl ⟨q, q, rfl, ⟨d⟩⟩),
    by rw [show tx.participants = {q, q} from rfl, hpq]; exact Finset.singleton_subset_iff.mpr hq,
    ?_, ?_⟩
  · intro x hx
    have hxq : x = q := by simpa [tx] using hx
    subst hxq
    simp [tx, Function.update_self]
  · intro ⟨x, hx⟩ hnot
    have hne : (⟨x, hx⟩ : P) ≠ ⟨q, hq⟩ := fun h => hnot (by
      have := congrArg Subtype.val h; rw [this]; exact Finset.mem_insert_self q {q})
    rw [isStationary_iff]
    simp [Function.update_of_ne hne]

/-- **Section 4 Cold-Call Readiness (`socialGraphProgram`)**:
In any agent group `P` containing agents `q, p ∈ P`, starting from any configuration `c₀` in which
agent `q` is in the universal initial local state `maGLPInitLocal 0`, agent `q` executes a 7-step
local trajectory (leaving every other agent `r ≠ q` stationary) to a local state `sq` whose network
output cursor resolves via `NetOutResolve` to `[msg(p, intro(q, Resp)) | nextOut?]`, where `Resp`
is a `q`-owned response writer (`main.tex:548, 591`). -/
theorem socialGraph_coldcall_ready [DecidableEq Ag] [Nonempty Ag]
    {P : Finset Ag} {q p : Ag} (hq : q ∈ P) (hp : p ∈ P)
    (c₀ : Config P (MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ))
    (hq0 : c₀ ⟨q, hq⟩ = maGLPInitLocal 0) :
    ∃ (sq : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ)
      (rawOut : (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)))
      (resolvedSubst : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ))
      (respVar nextOut : AgentVar Ag ℕ),
      (maGLPMTS (socialGraphProgram (Ag := Ag)) 0 P).ts.ReachableFrom
        c₀ (Function.update c₀ ⟨q, hq⟩ sq) ∧
      (materializeLocal q sq).res.subst.map (materializeLocal q sq).netOutVar = some rawOut ∧
      Nonempty (NetOutResolve
        ((materializeLocal q sq).res.subst.erase (materializeLocal q sq).netOutVar)
        rawOut resolvedSubst
        (mgCons (mgMsg (mgAgentId p) (sgIntro (mgAgentId q) (Term.var (.writer respVar))))
          (Term.var (.reader nextOut)))) ∧
      respVar.owner = some q := by
  let M : GLPProgram (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) := socialGraphProgram
  let qP : P := ⟨q, hq⟩
  let x0 : AgentVar Ag ℕ := .fresh q 10
  let x1 : AgentVar Ag ℕ := .fresh q 11
  let x2 : AgentVar Ag ℕ := .fresh q 12
  let x3 : AgentVar Ag ℕ := .fresh q 13
  let uNext : AgentVar Ag ℕ := .fresh q 100
  let y0 : AgentVar Ag ℕ := .fresh q 20
  let y1 : AgentVar Ag ℕ := .fresh q 21
  let y2 : AgentVar Ag ℕ := .fresh q 22
  let y3 : AgentVar Ag ℕ := .fresh q 23
  let y4 : AgentVar Ag ℕ := .fresh q 24
  let y5 : AgentVar Ag ℕ := .fresh q 25
  let y6 : AgentVar Ag ℕ := .fresh q 26
  let y7 : AgentVar Ag ℕ := .fresh q 27
  let z0 : AgentVar Ag ℕ := .fresh q 30
  let z1 : AgentVar Ag ℕ := .fresh q 31
  let z2 : AgentVar Ag ℕ := .fresh q 32
  let z3 : AgentVar Ag ℕ := .fresh q 33
  -- Step 1: Boot Reduce (Clause 0).
  let ρ1 : GLPRenaming (AgentVar Ag ℕ) := sgRename q (offset := 10) (bound := 4) (by omega)
  have hρ1_0 : ρ1.onBase (sgVar 0) = x0 := sgRename_sgVar q (by omega) (by omega)
  have hρ1_1 : ρ1.onBase (sgVar 1) = x1 := sgRename_sgVar q (by omega) (by omega)
  have hρ1_2 : ρ1.onBase (sgVar 2) = x2 := sgRename_sgVar q (by omega) (by omega)
  have hρ1_3 : ρ1.onBase (sgVar 3) = x3 := sgRename_sgVar q (by omega) (by omega)
  let mgu1 : WriterSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    ⟨[(x0, Term.var (.reader (.owned q .userIn))),
      (.owned q .userOut, Term.var (.reader x1)),
      (x2, Term.var (.reader (.owned q .netIn))),
      (.owned q .netOut, Term.var (.reader x3))],
     by simp,
     by simp [termVars_var, x0, x1, x2, x3]⟩
  have hmgu1_0 : mgu1.toFun (.writer x0) = Term.var (.reader (.owned q .userIn)) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu1])
  have hmgu1_1 : mgu1.toFun (.writer (.owned q .userOut)) = Term.var (.reader x1) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu1])
  have hmgu1_2 : mgu1.toFun (.writer x2) = Term.var (.reader (.owned q .netIn)) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu1])
  have hmgu1_3 : mgu1.toFun (.writer (.owned q .netOut)) = Term.var (.reader x3) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu1])
  have hmgu1 : IsWriterMGU
      (mgAgent
        (mgCh (Term.var (.reader (.owned q .userIn))) (Term.var (.writer (.owned q .userOut))))
        (mgCh (Term.var (.reader (.owned q .netIn))) (Term.var (.writer (.owned q .netOut)))))
      (sgBootClause.relabel ρ1.apply).head mgu1 := by
    apply sg_writer_mgu_of_list
    · simp only [sgBootClause_head, Clause.relabel_head, relabel_mgAgent, relabel_mgCh,
        Term.relabel, ρ1.apply_writer, ρ1.apply_reader, hρ1_0, hρ1_1, hρ1_2, hρ1_3,
        subst_mgAgent, subst_mgCh, Term.subst, WriterSubst.toFun_reader,
        hmgu1_0, hmgu1_1, hmgu1_2, hmgu1_3]
    · intro x hx τ hτ
      simp only [sgBootClause_head, Clause.relabel_head, relabel_mgAgent, relabel_mgCh,
        Term.relabel, ρ1.apply_writer, ρ1.apply_reader, hρ1_0, hρ1_1, hρ1_2, hρ1_3,
        subst_mgAgent, subst_mgCh] at hτ
      have ha0 := sg_atom_arg_eq hτ rfl HEq.rfl (0 : Fin 2)
      have ha1 := sg_atom_arg_eq hτ rfl HEq.rfl (1 : Fin 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
      have h00 := sg_func_arg_eq ha0 (0 : Fin 2)
      have h01 := sg_func_arg_eq ha0 (1 : Fin 2)
      have h10 := sg_func_arg_eq ha1 (0 : Fin 2)
      have h11 := sg_func_arg_eq ha1 (1 : Fin 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Term.subst, WriterSubst.toFun_reader] at h00 h01 h10 h11
      simp only [mgu1, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [hmgu1_0]; simpa [Term.subst] using h00
      · rw [hmgu1_1]; simpa [Term.subst] using h01.symm
      · rw [hmgu1_2]; simpa [Term.subst] using h10
      · rw [hmgu1_3]; simpa [Term.subst] using h11.symm
  let σ1 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    ReaderSubst.empty.comp (ReaderSubst.ofWriterSubst mgu1)
  let s1 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨[⟨1, sgAgentLoop (Term.var (.reader x0)) (Term.var (.reader x2))
                (sgOuts (Term.var (.writer x1)) (Term.var (.writer x3)) mgNil)⟩], σ1⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := .owned q .userIn
      materialized := true
      lastAction := some (.reduce q 0 0) }
  have hstep1 : (maGLPMTS M 0 P).ts.step c₀ (Function.update c₀ qP s1) := by
    apply maGLP_step_of_reduce hq
    rw [hq0]
    exact
      { step :=
          { goalIdx := 0
            goal := ⟨0, mgAgent
              (mgCh (Term.var (.reader (.owned q .userIn)))
                (Term.var (.writer (.owned q .userOut))))
              (mgCh (Term.var (.reader (.owned q .netIn)))
                (Term.var (.writer (.owned q .netOut))))⟩
            goal_mem := by rw [materializeLocal_init]; rfl
            clauseIdx := 0
            clause := sgBootClause
            clause_mem := rfl
            first_clause := fun j hj => by omega
            rename := ρ1
            apart_goal := by
              rw [varsApart_iff]
              intro u hu w hw
              rw [Clause.vars_relabel, List.mem_map] at hu
              simp only [Clause.vars_eq_append, sgBootClause_head, sgBootClause_body,
                goalVars_cons, goalVars_nil, atomVars_mgAgent, termVars_mgCh,
                atomVars_sgAgentLoop, termVars_sgOuts, termVars_mgNil, termVars_var,
                List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
                List.not_mem_nil, or_false] at hu
              simp only [atomVars_mgAgent, termVars_mgCh, termVars_var, List.cons_append,
                List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hu with ⟨u₀, hu₀, rfl⟩
              rcases hu₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                rcases hw with rfl | rfl | rfl | rfl <;>
                simp [ρ1.apply_writer, ρ1.apply_reader, hρ1_0, hρ1_1, hρ1_2, hρ1_3,
                  x0, x1, x2, x3]
            mgu := mgu1
            is_mgu := hmgu1
            bodyIds := [1]
            bodyIds_len := rfl
            bodyIds_nodup := List.nodup_singleton _
            bodyIds_fresh := by rw [materializeLocal_init]; simp
            goals_eq := by
              rw [materializeLocal_init]
              have hx1_not : x1 ∉ mgu1.dom := by simp [mgu1, x0, x1, x2]
              have hx3_not : x3 ∉ mgu1.dom := by simp [mgu1, x0, x2, x3]
              simp only [s1, substIdGoal_cons, substIdGoal_nil, listRemoveAt_zero,
                List.nil_append, Clause.relabel_body, sgBootClause_body, relabelGoal_cons,
                relabelGoal_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
                relabel_sgAgentLoop, relabel_sgOuts, relabel_sgMgNil, Term.relabel,
                ρ1.apply_writer, ρ1.apply_reader, hρ1_0, hρ1_1, hρ1_2, hρ1_3,
                subst_sgAgentLoop, subst_sgOuts, subst_sgMgNil, Term.subst,
                WriterSubst.toFun_reader, WriterSubst.toFun_writer_of_not_mem hx1_not,
                WriterSubst.toFun_writer_of_not_mem hx3_not]
            subst_eq := by rw [materializeLocal_init] }
        rename_owned := by
          intro v hv
          simp only [Clause.vars_eq_append, sgBootClause_head, sgBootClause_body,
            goalVars_cons, goalVars_nil, atomVars_mgAgent, termVars_mgCh,
            atomVars_sgAgentLoop, termVars_sgOuts, termVars_mgNil, termVars_var,
            List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hρ1_0, hρ1_1, hρ1_2, hρ1_3, x0, x1, x2, x3]
        netIn_not_bound := by
          change (materializeLocal q (maGLPInitLocal 0)).netInVar ∉ mgu1.dom
          rw [materializeLocal_init]
          simp [mgu1, x0, x2]
        res_ne := fun h => by
          rw [materializeLocal_init] at h
          have h' := congrArg (fun r => r.goals.head?.map fun g => g.id) h
          simp [s1] at h'
        netOut_eq := by rw [materializeLocal_init]
        netIn_eq := by rw [materializeLocal_init]
        userIn_eq := by rw [materializeLocal_init]
        mat_eq := rfl
        action_eq := rfl }
  -- Step 2: UserSend `msg3('_user', q, connect(p))` on `q`'s user input stream.
  let c1 := Function.update c₀ qP s1
  let userMsg : (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
    sgMsg3 sgUserTag (mgAgentId q) (sgConnect (mgAgentId p))
  let userStreamTerm : (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
    mgCons userMsg (Term.var (.reader uNext))
  have hσ1_uIn : σ1.map (.owned q .userIn) = none := by
    rw [ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact (mgu1.lookup_eq_none_iff _).mpr (by simp [mgu1, x0, x2])
  let σ2 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    σ1.insert (.owned q .userIn) userStreamTerm (isWriterTerm_mgCons _ _)
  let s2 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨s1.res.goals, σ2⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := uNext
      materialized := true
      lastAction := some (.userSend q userMsg) }
  have hstep2 : (maGLPMTS M 0 P).ts.step c1 (Function.update c1 qP s2) := by
    apply maGLP_step_of_userSend hq
    simp only [c1, qP, Function.update_self]
    exact
      { msg := userMsg
        msg_agents_in := fun a ha => by
          have ha' : a ∈ [q, p] := by
            simpa [userMsg, termAgentIds_sgMsg3, termAgentIds_sgUserTag,
              termAgentIds_sgConnect, termAgentIds_mgAgentId] using ha
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
          rcases ha' with rfl | rfl <;> assumption
        msg_vars_owned := fun v hv => by
          simp [userMsg, termVars_sgMsg3, termVars_sgUserTag, termVars_mgAgentId,
            termVars_sgConnect] at hv
        nextUserIn := uNext
        nextUserIn_owned := rfl
        nextUserIn_ne := by simp [s1, uNext]
        nextUserIn_ne_netIn := by simp [s1, uNext]
        userIn_unbound := by simp [s1, hσ1_uIn]
        goals_eq := by simp [s2, s1]
        subst_eq := by simp [s2, s1, σ2, userStreamTerm]
        netOut_eq := by simp [s2, s1]
        netIn_eq := by simp [s2, s1]
        userIn_eq := rfl
        mat_eq := rfl
        action_eq := rfl }
  -- Step 3: Self-Communicate `q → q`: `x0? := (owned q .userIn)?`.
  let c2 := Function.update c1 qP s2
  have hσ2_x0 : σ2.map x0 = some (Term.var (.reader (.owned q .userIn))) := by
    rw [ReaderSubst.insert_map_of_ne _ (by simp [x0]),
      ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact (mgu1.lookup_eq_some_iff x0 _).mpr (by simp [mgu1])
  let σ3 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) := σ2.erase x0
  let s3 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨[⟨1, sgAgentLoop (Term.var (.reader (.owned q .userIn))) (Term.var (.reader x2))
                (sgOuts (Term.var (.writer x1)) (Term.var (.writer x3)) mgNil)⟩], σ3⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := uNext
      materialized := true
      lastAction := some (.comm q q x0 1) }
  have hstep3 : (maGLPMTS M 0 P).ts.step c2 (Function.update c2 qP s3) := by
    apply maGLP_step_of_selfComm hq
    simp only [c2, qP, Function.update_self]
    exact
      { goalIdx := 0
        goal := ⟨1, sgAgentLoop (Term.var (.reader x0)) (Term.var (.reader x2))
          (sgOuts (Term.var (.writer x1)) (Term.var (.writer x3)) mgNil)⟩
        goal_mem := by simp [s2, s1]
        var := x0
        term := Term.var (.reader (.owned q .userIn))
        mem_subst := by simp [s2, hσ2_x0]
        mem_goal := by simp [atomVars_sgAgentLoop, termVars_var]
        goals_p_eq := by
          simp [s3, s2, s1, subst_sgAgentLoop, subst_sgOuts,
            subst_sgMgNil, Term.subst, ReaderSubst.toFun_single_reader_self,
            ReaderSubst.toFun_single_reader_of_ne (by simp [x0, x2] : x2 ≠ x0)]
        subst_p_eq := by simp [s3, s2, σ3]
        goals_q_eq := by
          simp [s3, s2, s1, subst_sgAgentLoop, subst_sgOuts,
            subst_sgMgNil, Term.subst, ReaderSubst.toFun_single_reader_self,
            ReaderSubst.toFun_single_reader_of_ne (by simp [x0, x2] : x2 ≠ x0)]
        subst_q_eq := by simp [s3, s2, σ3]
        goals_q_ne := fun h => by
          have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
          simp only [s3, s2, s1, materializeLocal_mk_true, List.head?_cons, Option.map_some,
            Option.some.injEq] at h'
          have harg := (sgAgentLoop_inj h').1
          simp [x0] at harg
        netOut_p_eq := by simp [s3, s2]
        netIn_p_eq := by simp [s3, s2]
        userIn_p_eq := by simp [s3, s2]
        mat_p_eq := rfl
        action_p_eq := rfl
        netOut_q_eq := by simp [s3, s2]
        netIn_q_eq := by simp [s3, s2]
        userIn_q_eq := by simp [s3, s2]
        mat_q_eq := rfl
        action_q_eq := rfl }
  -- Step 4: Self-Communicate `q → q`: `(owned q .userIn)? := [userMsg | uNext?]`.
  let c3 := Function.update c2 qP s3
  have hσ3_uIn : σ3.map (.owned q .userIn) = some userStreamTerm := by
    rw [ReaderSubst.erase_map_of_ne _ (by simp [x0]), ReaderSubst.insert_map_self]
  let σ4 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    σ3.erase (.owned q .userIn)
  let s4 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨[⟨1, sgAgentLoop userStreamTerm (Term.var (.reader x2))
                (sgOuts (Term.var (.writer x1)) (Term.var (.writer x3)) mgNil)⟩], σ4⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := uNext
      materialized := true
      lastAction := some (.comm q q (.owned q .userIn) 1) }
  have hstep4 : (maGLPMTS M 0 P).ts.step c3 (Function.update c3 qP s4) := by
    apply maGLP_step_of_selfComm hq
    simp only [c3, qP, Function.update_self]
    exact
      { goalIdx := 0
        goal := ⟨1, sgAgentLoop (Term.var (.reader (.owned q .userIn))) (Term.var (.reader x2))
          (sgOuts (Term.var (.writer x1)) (Term.var (.writer x3)) mgNil)⟩
        goal_mem := by simp [s3]
        var := .owned q .userIn
        term := userStreamTerm
        mem_subst := by simp [s3, hσ3_uIn]
        mem_goal := by simp [atomVars_sgAgentLoop, termVars_var]
        goals_p_eq := by
          simp [s4, s3, subst_sgAgentLoop, subst_sgOuts,
            subst_sgMgNil, Term.subst, ReaderSubst.toFun_single_reader_self,
            ReaderSubst.toFun_single_reader_of_ne (by simp [x2] : x2 ≠ .owned q .userIn)]
        subst_p_eq := by simp [s4, s3, σ4]
        goals_q_eq := by
          simp [s4, s3, subst_sgAgentLoop, subst_sgOuts,
            subst_sgMgNil, Term.subst, ReaderSubst.toFun_single_reader_self,
            ReaderSubst.toFun_single_reader_of_ne (by simp [x2] : x2 ≠ .owned q .userIn)]
        subst_q_eq := by simp [s4, s3, σ4]
        goals_q_ne := fun h => by
          have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
          simp only [s4, s3, materializeLocal_mk_true, List.head?_cons, Option.map_some,
            Option.some.injEq] at h'
          have harg := (sgAgentLoop_inj h').1
          dsimp only [userStreamTerm] at harg
          cases harg
        netOut_p_eq := by simp [s4, s3]
        netIn_p_eq := by simp [s4, s3]
        userIn_p_eq := by simp [s4, s3]
        mat_p_eq := rfl
        action_p_eq := rfl
        netOut_q_eq := by simp [s4, s3]
        netIn_q_eq := by simp [s4, s3]
        userIn_q_eq := by simp [s4, s3]
        mat_q_eq := rfl
        action_q_eq := rfl }
  -- Step 5: Reduce `q` with Clause 1 (`connect`).
  let c4 := Function.update c3 qP s4
  let ρ5 : GLPRenaming (AgentVar Ag ℕ) := sgRename q (offset := 20) (bound := 8) (by omega)
  have hρ5_0 : ρ5.onBase (sgVar 0) = y0 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_1 : ρ5.onBase (sgVar 1) = y1 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_2 : ρ5.onBase (sgVar 2) = y2 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_3 : ρ5.onBase (sgVar 3) = y3 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_4 : ρ5.onBase (sgVar 4) = y4 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_5 : ρ5.onBase (sgVar 5) = y5 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_6 : ρ5.onBase (sgVar 6) = y6 := sgRename_sgVar q (by omega) (by omega)
  have hρ5_7 : ρ5.onBase (sgVar 7) = y7 := sgRename_sgVar q (by omega) (by omega)
  let outsTerm : (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
    sgOuts (Term.var (.writer x1)) (Term.var (.writer x3)) mgNil
  let mgu5 : WriterSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    ⟨[(y0, mgAgentId q),
      (y1, mgAgentId p),
      (y2, Term.var (.reader uNext)),
      (y3, Term.var (.reader x2)),
      (y4, outsTerm)],
     by simp [outsTerm],
     by simp [termVars_mgAgentId, termVars_var, outsTerm, termVars_sgOuts, termVars_mgNil,
          y0, y1, y2, y3, y4, uNext, x1, x2, x3]⟩
  have hmgu5_0 : mgu5.toFun (.writer y0) = mgAgentId q :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu5])
  have hmgu5_1 : mgu5.toFun (.writer y1) = mgAgentId p :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu5])
  have hmgu5_2 : mgu5.toFun (.writer y2) = Term.var (.reader uNext) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu5])
  have hmgu5_3 : mgu5.toFun (.writer y3) = Term.var (.reader x2) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu5])
  have hmgu5_4 : mgu5.toFun (.writer y4) = outsTerm :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu5])
  have hmgu5 : IsWriterMGU
      (sgAgentLoop userStreamTerm (Term.var (.reader x2)) outsTerm)
      (sgConnectExecClause.relabel ρ5.apply).head mgu5 := by
    apply sg_writer_mgu_of_list
    · simp only [sgConnectExecClause_head, Clause.relabel_head, relabel_sgAgentLoop,
        relabel_mgCons, relabel_sgMsg3, relabel_sgUserTag, relabel_sgConnect, Term.relabel,
        ρ5.apply_writer, hρ5_0, hρ5_1, hρ5_2, hρ5_3, hρ5_4, subst_sgAgentLoop, subst_mgCons,
        subst_sgMsg3, subst_sgUserTag, subst_sgConnect, subst_mgAgentId, subst_sgOuts,
        subst_sgMgNil, Term.subst, WriterSubst.toFun_reader,
        hmgu5_0, hmgu5_1, hmgu5_2, hmgu5_3, hmgu5_4, userStreamTerm, userMsg, outsTerm]
      have hx1_not : x1 ∉ mgu5.dom := by simp [mgu5, x1, y0, y1, y2, y3, y4]
      have hx3_not : x3 ∉ mgu5.dom := by simp [mgu5, x3, y0, y1, y2, y3, y4]
      rw [WriterSubst.toFun_writer_of_not_mem hx1_not,
        WriterSubst.toFun_writer_of_not_mem hx3_not]
    · intro x hx τ hτ
      simp only [sgConnectExecClause_head, Clause.relabel_head, relabel_sgAgentLoop,
        relabel_mgCons, relabel_sgMsg3, relabel_sgUserTag, relabel_sgConnect, Term.relabel,
        ρ5.apply_writer, hρ5_0, hρ5_1, hρ5_2, hρ5_3, hρ5_4, subst_sgAgentLoop,
        userStreamTerm, userMsg] at hτ
      have ha0 := sg_atom_arg_eq hτ rfl HEq.rfl (0 : Fin 3)
      have ha1 := sg_atom_arg_eq hτ rfl HEq.rfl (1 : Fin 3)
      have ha2 := sg_atom_arg_eq hτ rfl HEq.rfl (2 : Fin 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, subst_mgCons, Term.subst, WriterSubst.toFun_reader] at ha0 ha1 ha2
      have hc0 := sg_func_arg_eq ha0 (0 : Fin 2)
      have hc1 := sg_func_arg_eq ha0 (1 : Fin 2)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, subst_sgMsg3,
        subst_sgUserTag, subst_mgAgentId, subst_sgConnect, Term.subst] at hc0 hc1
      have hm1 := sg_func_arg_eq hc0 (1 : Fin 3)
      have hm2 := sg_func_arg_eq hc0 (2 : Fin 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hm1 hm2
      have hconn := sg_func_arg_eq hm2 (0 : Fin 1)
      simp only [Matrix.cons_val_zero] at hconn
      simp only [mgu5, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hmgu5_0, subst_mgAgentId]; exact hm1
      · rw [hmgu5_1, subst_mgAgentId]; exact hconn
      · rw [hmgu5_2]; simpa [Term.subst] using hc1
      · rw [hmgu5_3]; simpa [Term.subst] using ha1
      · rw [hmgu5_4]; exact ha2
  let σ5 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    σ4.comp (ReaderSubst.ofWriterSubst mgu5)
  let g5_0 : IdAtom (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) ℕ :=
    ⟨2, sgSendNet (mgMsg (Term.var (.reader y1))
      (sgIntro (Term.var (.reader y0)) (Term.var (.writer y5))))
      (Term.var (.reader y4)) (Term.var (.writer y6))⟩
  let g5_1 : IdAtom (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) ℕ :=
    ⟨3, sgInjectResp (Term.var (.reader y5)) (Term.var (.reader y2)) (Term.var (.writer y7))⟩
  let g5_2 : IdAtom (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) ℕ :=
    ⟨4, sgAgentLoop (Term.var (.reader y7)) (Term.var (.reader y3)) (Term.var (.reader y6))⟩
  let s5 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨[g5_0, g5_1, g5_2], σ5⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := uNext
      materialized := true
      lastAction := some (.reduce q 1 1) }
  have hstep5 : (maGLPMTS M 0 P).ts.step c4 (Function.update c4 qP s5) := by
    apply maGLP_step_of_reduce hq
    simp only [c4, qP, Function.update_self]
    exact
      { step :=
          { goalIdx := 0
            goal := ⟨1, sgAgentLoop userStreamTerm (Term.var (.reader x2)) outsTerm⟩
            goal_mem := by simp [s4, outsTerm]
            clauseIdx := 1
            clause := sgConnectExecClause
            clause_mem := rfl
            first_clause := fun j hj c' hc' => by
              interval_cases j
              simp only [M, socialGraphProgram_clauses, List.getElem?_cons_zero,
                Option.some.injEq] at hc'
              subst hc'
              exact sg_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
            rename := ρ5
            apart_goal := by
              rw [varsApart_iff]
              intro u hu w hw
              rw [Clause.vars_relabel, List.mem_map] at hu
              simp only [Clause.vars_eq_append, sgConnectExecClause_head, sgConnectExecClause_body,
                goalVars_cons, goalVars_nil, atomVars_sgAgentLoop, atomVars_sgSendNet,
                atomVars_sgInjectResp, termVars_mgCons, termVars_sgMsg3, termVars_sgUserTag,
                termVars_sgConnect, termVars_mgMsg, termVars_sgIntro, termVars_var,
                List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
                List.not_mem_nil, or_false] at hu
              simp only [atomVars_sgAgentLoop, userStreamTerm, userMsg, outsTerm, termVars_mgCons,
                termVars_sgMsg3, termVars_sgUserTag, termVars_mgAgentId, termVars_sgConnect,
                termVars_sgOuts, termVars_mgNil, termVars_var, List.append_nil, List.nil_append,
                List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hu with ⟨u₀, hu₀, rfl⟩
              rcases hu₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                rcases hw with rfl | rfl | rfl | rfl <;>
                simp [ρ5.apply_writer, ρ5.apply_reader, hρ5_0, hρ5_1, hρ5_2, hρ5_3, hρ5_4, hρ5_5,
                  hρ5_6, hρ5_7, y0, y1, y2, y3, y4, y5, y6, y7, uNext, x1, x2, x3]
            mgu := mgu5
            is_mgu := hmgu5
            bodyIds := [2, 3, 4]
            bodyIds_len := rfl
            bodyIds_nodup := by decide
            bodyIds_fresh := by simp [s4]
            goals_eq := by
              have hy5_not : y5 ∉ mgu5.dom := by
                simp [mgu5, y0, y1, y2, y3, y4, y5]
              have hy6_not : y6 ∉ mgu5.dom := by
                simp [mgu5, y0, y1, y2, y3, y4, y6]
              have hy7_not : y7 ∉ mgu5.dom := by
                simp [mgu5, y0, y1, y2, y3, y4, y7]
              simp only [s5, s4, materializeLocal_mk_true, substIdGoal_cons, substIdGoal_nil,
                listRemoveAt_zero, List.nil_append, Clause.relabel_body, sgConnectExecClause_body,
                relabelGoal_cons, relabelGoal_nil, List.zipWith_cons_cons, List.zipWith_nil_left,
                relabel_sgSendNet, relabel_mgMsg, relabel_sgIntro, relabel_sgInjectResp,
                relabel_sgAgentLoop, Term.relabel, ρ5.apply_writer, ρ5.apply_reader, hρ5_0, hρ5_1,
                hρ5_2, hρ5_3, hρ5_4, hρ5_5, hρ5_6, hρ5_7, subst_sgSendNet, subst_mgMsg,
                subst_sgIntro, subst_sgInjectResp, subst_sgAgentLoop, Term.subst,
                WriterSubst.toFun_reader, WriterSubst.toFun_writer_of_not_mem hy5_not,
                WriterSubst.toFun_writer_of_not_mem hy6_not,
                WriterSubst.toFun_writer_of_not_mem hy7_not, g5_0, g5_1, g5_2]
            subst_eq := by simp [s5, s4, σ5] }
        rename_owned := by
          intro v hv
          simp only [Clause.vars_eq_append, sgConnectExecClause_head, sgConnectExecClause_body,
            goalVars_cons, goalVars_nil, atomVars_sgAgentLoop, atomVars_sgSendNet,
            atomVars_sgInjectResp, termVars_mgCons, termVars_sgMsg3, termVars_sgUserTag,
            termVars_sgConnect, termVars_mgMsg, termVars_sgIntro, termVars_var, List.append_nil,
            List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hρ5_0, hρ5_1, hρ5_2, hρ5_3, hρ5_4, hρ5_5, hρ5_6, hρ5_7,
              y0, y1, y2, y3, y4, y5, y6, y7]
        netIn_not_bound := by
          simp [s4, mgu5, y0, y1, y2, y3, y4]
        res_ne := fun h => by
          have h' := congrArg (fun r => r.goals.length) h
          simp [s5, s4] at h'
        netOut_eq := by simp [s5, s4]
        netIn_eq := by simp [s5, s4]
        userIn_eq := by simp [s5, s4]
        mat_eq := rfl
        action_eq := rfl }
  -- Step 6: Self-Communicate `q → q`: `y4? := outs(x1, x3, [])` into `send_net`.
  let c5 := Function.update c4 qP s5
  have hσ4_none_y : ∀ k, 20 ≤ k → k ≤ 33 → σ4.map (.fresh q k) = none := by
    intro k hk1 hk2
    rw [ReaderSubst.erase_map_of_ne _ (by simp), ReaderSubst.erase_map_of_ne _ (by
      simp only [x0, ne_eq, AgentVar.fresh.injEq, true_and]; omega),
      ReaderSubst.insert_map_of_ne _ (by simp),
      ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
    exact (mgu1.lookup_eq_none_iff _).mpr (by
      simp only [mgu1, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, false_or, x0, x2, AgentVar.fresh.injEq, true_and,
        reduceCtorEq]
      omega)
  have hσ5_y4 : σ5.map y4 = some outsTerm := by
    rw [ReaderSubst.comp_map_of_none (hσ4_none_y 24 (by omega) (by omega)),
      ReaderSubst.ofWriterSubst_map]
    exact (mgu5.lookup_eq_some_iff y4 _).mpr (by simp [mgu5])
  let σ6 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) := σ5.erase y4
  let g6_0 : IdAtom (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) ℕ :=
    ⟨2, sgSendNet (mgMsg (Term.var (.reader y1))
      (sgIntro (Term.var (.reader y0)) (Term.var (.writer y5))))
      outsTerm (Term.var (.writer y6))⟩
  let s6 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨[g6_0, g5_1, g5_2], σ6⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := uNext
      materialized := true
      lastAction := some (.comm q q y4 2) }
  have hstep6 : (maGLPMTS M 0 P).ts.step c5 (Function.update c5 qP s6) := by
    apply maGLP_step_of_selfComm hq
    simp only [c5, qP, Function.update_self]
    exact
      { goalIdx := 0
        goal := g5_0
        goal_mem := by simp [s5]
        var := y4
        term := outsTerm
        mem_subst := by simp [s5, hσ5_y4]
        mem_goal := by simp [g5_0, atomVars_sgSendNet, termVars_var]
        goals_p_eq := by
          simp [s6, s5, g5_0, g5_1, g5_2, g6_0, subst_sgSendNet,
            subst_mgMsg, subst_sgIntro, subst_sgInjectResp, subst_sgAgentLoop, Term.subst,
            ReaderSubst.toFun_single_reader_self,
            ReaderSubst.toFun_single_reader_of_ne (by simp [y0, y4] : y0 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y1, y4] : y1 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y2, y4] : y2 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y3, y4] : y3 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y5, y4] : y5 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y6, y4] : y6 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y7, y4] : y7 ≠ y4)]
        subst_p_eq := by simp [s6, s5, σ6]
        goals_q_eq := by
          simp [s6, s5, g5_0, g5_1, g5_2, g6_0, subst_sgSendNet,
            subst_mgMsg, subst_sgIntro, subst_sgInjectResp, subst_sgAgentLoop, Term.subst,
            ReaderSubst.toFun_single_reader_self,
            ReaderSubst.toFun_single_reader_of_ne (by simp [y0, y4] : y0 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y1, y4] : y1 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y2, y4] : y2 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y3, y4] : y3 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y5, y4] : y5 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y6, y4] : y6 ≠ y4),
            ReaderSubst.toFun_single_reader_of_ne (by simp [y7, y4] : y7 ≠ y4)]
        subst_q_eq := by simp [s6, s5, σ6]
        goals_q_ne := fun h => by
          have h' := congrArg (fun l => l.head?.map fun g => g.atom) h
          simp only [s6, s5, materializeLocal_mk_true, List.head?_cons, Option.map_some,
            Option.some.injEq, g6_0, g5_0] at h'
          have harg := (sgSendNet_inj h').2.1
          dsimp only [outsTerm] at harg
          cases harg
        netOut_p_eq := by simp [s6, s5]
        netIn_p_eq := by simp [s6, s5]
        userIn_p_eq := by simp [s6, s5]
        mat_p_eq := rfl
        action_p_eq := rfl
        netOut_q_eq := by simp [s6, s5]
        netIn_q_eq := by simp [s6, s5]
        userIn_q_eq := by simp [s6, s5]
        mat_q_eq := rfl
        action_q_eq := rfl }
  -- Step 7: Reduce `q` with Clause 2 (`send_net`).
  let c6 := Function.update c5 qP s6
  let ρ7 : GLPRenaming (AgentVar Ag ℕ) := sgRename q (offset := 30) (bound := 4) (by omega)
  have hρ7_0 : ρ7.onBase (sgVar 0) = z0 := sgRename_sgVar q (by omega) (by omega)
  have hρ7_1 : ρ7.onBase (sgVar 1) = z1 := sgRename_sgVar q (by omega) (by omega)
  have hρ7_2 : ρ7.onBase (sgVar 2) = z2 := sgRename_sgVar q (by omega) (by omega)
  have hρ7_3 : ρ7.onBase (sgVar 3) = z3 := sgRename_sgVar q (by omega) (by omega)
  let msgDraft : (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
    mgMsg (Term.var (.reader y1)) (sgIntro (Term.var (.reader y0)) (Term.var (.writer y5)))
  let rawNetOut : (SocialGraphLang.{u, v} Ag).Term (GLPVar (AgentVar Ag ℕ)) :=
    mgCons (Term.var (.reader z0)) (Term.var (.reader z2))
  let mgu7 : WriterSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    ⟨[(z0, msgDraft),
      (x1, Term.var (.reader z1)),
      (x3, rawNetOut),
      (z3, mgNil),
      (y6, sgOuts (Term.var (.writer z1)) (Term.var (.writer z2)) (Term.var (.reader z3)))],
     by simp [msgDraft, rawNetOut],
     by simp [msgDraft, rawNetOut, termVars_mgMsg, termVars_sgIntro, termVars_mgCons,
          termVars_mgNil, termVars_sgOuts, termVars_var,
          x1, x3, y0, y1, y5, y6, z0, z1, z2, z3]⟩
  have hmgu7_0 : mgu7.toFun (.writer z0) = msgDraft :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu7])
  have hmgu7_x1 : mgu7.toFun (.writer x1) = Term.var (.reader z1) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu7])
  have hmgu7_x3 : mgu7.toFun (.writer x3) = rawNetOut :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu7])
  have hmgu7_z3 : mgu7.toFun (.writer z3) = mgNil :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu7])
  have hmgu7_y6 : mgu7.toFun (.writer y6) =
      sgOuts (Term.var (.writer z1)) (Term.var (.writer z2)) (Term.var (.reader z3)) :=
    WriterSubst.toFun_writer_of_mem (by simp [mgu7])
  have hmgu7 : IsWriterMGU g6_0.atom (sgSendNetClause.relabel ρ7.apply).head mgu7 := by
    apply sg_writer_mgu_of_list
    · have hy5_not : y5 ∉ mgu7.dom := by simp [mgu7, y5, z0, x1, x3, z3, y6]
      have hz1_not : z1 ∉ mgu7.dom := by simp [mgu7, z1, z0, x1, x3, z3, y6]
      have hz2_not : z2 ∉ mgu7.dom := by simp [mgu7, z2, z0, x1, x3, z3, y6]
      simp only [g6_0, sgSendNetClause_head, Clause.relabel_head, relabel_sgSendNet,
        relabel_sgOuts, relabel_mgCons, Term.relabel, ρ7.apply_writer, ρ7.apply_reader,
        hρ7_0, hρ7_1, hρ7_2, hρ7_3, subst_sgSendNet, subst_mgMsg, subst_sgIntro, subst_sgOuts,
        subst_mgCons, subst_sgMgNil, Term.subst, WriterSubst.toFun_reader, outsTerm, msgDraft,
        rawNetOut, hmgu7_0, hmgu7_x1, hmgu7_x3, hmgu7_z3, hmgu7_y6,
        WriterSubst.toFun_writer_of_not_mem hy5_not,
        WriterSubst.toFun_writer_of_not_mem hz1_not,
        WriterSubst.toFun_writer_of_not_mem hz2_not]
    · intro x hx τ hτ
      simp only [g6_0, sgSendNetClause_head, Clause.relabel_head, relabel_sgSendNet,
        relabel_sgOuts, relabel_mgCons, Term.relabel, ρ7.apply_writer, ρ7.apply_reader,
        hρ7_0, hρ7_1, hρ7_2, hρ7_3, subst_sgSendNet, outsTerm] at hτ
      have ha0 := sg_atom_arg_eq hτ rfl HEq.rfl (0 : Fin 3)
      have ha1 := sg_atom_arg_eq hτ rfl HEq.rfl (1 : Fin 3)
      have ha2 := sg_atom_arg_eq hτ rfl HEq.rfl (2 : Fin 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, subst_sgOuts, subst_mgCons, subst_sgMgNil, Term.subst,
        WriterSubst.toFun_reader] at ha0 ha1 ha2
      have ho0 := sg_func_arg_eq ha1 (0 : Fin 3)
      have ho1 := sg_func_arg_eq ha1 (1 : Fin 3)
      have ho2 := sg_func_arg_eq ha1 (2 : Fin 3)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at ho0 ho1 ho2
      simp only [mgu7, WriterSubst.dom_mk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hmgu7_0]; exact ha0
      · rw [hmgu7_x1]; simpa [Term.subst] using ho0.symm
      · rw [hmgu7_x3]; simpa [rawNetOut, subst_mgCons, Term.subst] using ho1.symm
      · rw [hmgu7_z3, subst_sgMgNil]; exact ho2
      · rw [hmgu7_y6]; simpa [subst_sgOuts, Term.subst] using ha2.symm
  let σ7 : ReaderSubst (SocialGraphLang.{u, v} Ag) (AgentVar Ag ℕ) :=
    σ6.comp (ReaderSubst.ofWriterSubst mgu7)
  let s7 : MaGLPLocalState Ag SocialGraphFn.{u} SocialGraphRel.{v} ℕ ℕ :=
    { res := ⟨[g5_1, g5_2], σ7⟩
      netOutVar := .owned q .netOut
      netInVar := .owned q .netIn
      userInVar := uNext
      materialized := true
      lastAction := some (.reduce q 2 2) }
  have hstep7 : (maGLPMTS M 0 P).ts.step c6 (Function.update c6 qP s7) := by
    apply maGLP_step_of_reduce hq
    simp only [c6, qP, Function.update_self]
    exact
      { step :=
          { goalIdx := 0
            goal := g6_0
            goal_mem := by simp [s6]
            clauseIdx := 2
            clause := sgSendNetClause
            clause_mem := rfl
            first_clause := fun j hj c' hc' => by
              interval_cases j
              · simp only [M, socialGraphProgram_clauses, List.getElem?_cons_zero,
                  Option.some.injEq] at hc'
                subst hc'
                exact sg_not_canReduceWith_of_ne_rel (by intro h; cases h.1)
              · simp only [M, socialGraphProgram_clauses, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.some.injEq] at hc'
                subst hc'
                exact sg_not_canReduceWith_of_ne_rel (by
                  intro h; have h2 : MaGLPRel.app SocialGraphRel.sendNet =
                    MaGLPRel.app SocialGraphRel.agentLoop := eq_of_heq h.2
                  cases h2)
            rename := ρ7
            apart_goal := by
              rw [varsApart_iff]
              intro u hu w hw
              rw [Clause.vars_relabel, List.mem_map] at hu
              simp only [Clause.vars_eq_append, sgSendNetClause_head, sgSendNetClause_body,
                goalVars_nil, atomVars_sgSendNet, termVars_sgOuts, termVars_mgCons,
                termVars_var, List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
                List.not_mem_nil, or_false] at hu
              simp only [g6_0, atomVars_sgSendNet, termVars_mgMsg, termVars_sgIntro, outsTerm,
                termVars_sgOuts, termVars_mgNil, termVars_var, List.append_nil, List.nil_append,
                List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hw
              rcases hu with ⟨u₀, hu₀, rfl⟩
              rcases hu₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
                simp [ρ7.apply_writer, ρ7.apply_reader, hρ7_0, hρ7_1, hρ7_2, hρ7_3,
                  z0, z1, z2, z3, x1, x3, y0, y1, y5, y6]
            mgu := mgu7
            is_mgu := hmgu7
            bodyIds := []
            bodyIds_len := rfl
            bodyIds_nodup := List.nodup_nil
            bodyIds_fresh := List.disjoint_nil_left _
            goals_eq := by
              have hy7_not : y7 ∉ mgu7.dom := by
                simp [mgu7, y7, z0, x1, x3, z3, y6]
              simp only [s7, s6, materializeLocal_mk_true, substIdGoal_cons, substIdGoal_nil,
                listRemoveAt_zero, List.append_nil, Clause.relabel_body, sgSendNetClause_body,
                relabelGoal_nil, List.zipWith_nil_left, g5_1, g5_2, subst_sgInjectResp,
                subst_sgAgentLoop, Term.subst, WriterSubst.toFun_reader,
                WriterSubst.toFun_writer_of_not_mem hy7_not]
            subst_eq := by simp [s7, s6, σ7] }
        rename_owned := by
          intro v hv
          simp only [Clause.vars_eq_append, sgSendNetClause_head, sgSendNetClause_body,
            goalVars_nil, atomVars_sgSendNet, termVars_sgOuts, termVars_mgCons, termVars_var,
            List.append_nil, List.nil_append, List.cons_append, List.mem_cons,
            List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hρ7_0, hρ7_1, hρ7_2, hρ7_3, z0, z1, z2, z3]
        netIn_not_bound := by
          simp [s6, mgu7, z0, x1, x3, z3, y6]
        res_ne := fun h => by
          have h' := congrArg (fun r => r.goals.length) h
          simp [s7, s6] at h'
        netOut_eq := by simp [s7, s6]
        netIn_eq := by simp [s7, s6]
        userIn_eq := by simp [s7, s6]
        mat_eq := rfl
        action_eq := rfl }
  -- Combine the 7 transitions into `ReachableFrom c₀ (Function.update c₀ qP s7)`.
  have hreach : (maGLPMTS M 0 P).ts.ReachableFrom c₀ (Function.update c₀ qP s7) := by
    have hupd : Function.update c6 qP s7 = Function.update c₀ qP s7 := by
      simp [c6, c5, c4, c3, c2, c1]
    rw [← hupd]
    let ts := (maGLPMTS M 0 P).ts
    exact ts.reachableFrom_step
      (ts.reachableFrom_step
        (ts.reachableFrom_step
          (ts.reachableFrom_step
            (ts.reachableFrom_step
              (ts.reachableFrom_step
                (ts.reachableFrom_step (ts.reachableFrom_refl c₀) hstep1)
                hstep2)
              hstep3)
            hstep4)
          hstep5)
        hstep6)
      hstep7
  -- Compute the 4 relevant bindings in `σ7` and construct the 3-step `NetOutResolve`.
  have hσ6_netOut : σ6.map (.owned q .netOut) = some (Term.var (.reader x3)) := by
    rw [ReaderSubst.erase_map_of_ne _ (by simp [y4])]
    have hσ4_netOut : σ4.map (.owned q .netOut) = some (Term.var (.reader x3)) := by
      rw [ReaderSubst.erase_map_of_ne _ (by simp),
        ReaderSubst.erase_map_of_ne _ (by simp [x0]),
        ReaderSubst.insert_map_of_ne _ (by simp),
        ReaderSubst.comp_map_of_none rfl, ReaderSubst.ofWriterSubst_map]
      exact (mgu1.lookup_eq_some_iff (.owned q .netOut) _).mpr (by simp [mgu1])
    rw [ReaderSubst.comp_map_of_some hσ4_netOut]
    have hx3_none : (ReaderSubst.ofWriterSubst mgu5).map x3 = none := by
      rw [ReaderSubst.ofWriterSubst_map]
      exact (mgu5.lookup_eq_none_iff x3).mpr (by
        simp [mgu5, x3, y0, y1, y2, y3, y4])
    rw [Term.subst, ReaderSubst.toFun_reader_of_none hx3_none]
  have hσ7_netOut : σ7.map (.owned q .netOut) = some rawNetOut := by
    rw [ReaderSubst.comp_map_of_some hσ6_netOut, Term.subst]
    have hx3_some : (ReaderSubst.ofWriterSubst mgu7).map x3 = some rawNetOut := by
      rw [ReaderSubst.ofWriterSubst_map]
      exact (mgu7.lookup_eq_some_iff x3 _).mpr (by simp [mgu7])
    rw [ReaderSubst.toFun_reader_of_some hx3_some]
  have hσ7_z0 : σ7.map z0 = some msgDraft := by
    have hσ6_z0 : σ6.map z0 = none := by
      rw [ReaderSubst.erase_map_of_ne _ (by simp [z0, y4]),
        ReaderSubst.comp_map_of_none (hσ4_none_y 30 (by omega) (by omega)),
        ReaderSubst.ofWriterSubst_map]
      exact (mgu5.lookup_eq_none_iff z0).mpr (by
        simp [mgu5, z0, y0, y1, y2, y3, y4])
    rw [ReaderSubst.comp_map_of_none hσ6_z0, ReaderSubst.ofWriterSubst_map]
    exact (mgu7.lookup_eq_some_iff z0 _).mpr (by simp [mgu7])
  have hσ7_y1 : σ7.map y1 = some (mgAgentId p) := by
    have hσ6_y1 : σ6.map y1 = some (mgAgentId p) := by
      rw [ReaderSubst.erase_map_of_ne _ (by simp [y1, y4]),
        ReaderSubst.comp_map_of_none (hσ4_none_y 21 (by omega) (by omega)),
        ReaderSubst.ofWriterSubst_map]
      exact (mgu5.lookup_eq_some_iff y1 _).mpr (by simp [mgu5])
    rw [ReaderSubst.comp_map_of_some hσ6_y1, subst_mgAgentId]
  have hσ7_y0 : σ7.map y0 = some (mgAgentId q) := by
    have hσ6_y0 : σ6.map y0 = some (mgAgentId q) := by
      rw [ReaderSubst.erase_map_of_ne _ (by simp [y0, y4]),
        ReaderSubst.comp_map_of_none (hσ4_none_y 20 (by omega) (by omega)),
        ReaderSubst.ofWriterSubst_map]
      exact (mgu5.lookup_eq_some_iff y0 _).mpr (by simp [mgu5])
    rw [ReaderSubst.comp_map_of_some hσ6_y0, subst_mgAgentId]
  -- Build the 3-step `NetOutResolve` witness: `z0 ↦ msgDraft`, `y1 ↦ p`, `y0 ↦ q`.
  let ρA := σ7.erase (.owned q .netOut)
  have hρA_z0 : ρA.map z0 = some msgDraft := by
    rw [ReaderSubst.erase_map_of_ne _ (by simp [z0])]; exact hσ7_z0
  let ρB := ρA.erase z0
  have hρB_y1 : ρB.map y1 = some (mgAgentId p) := by
    rw [ReaderSubst.erase_map_of_ne _ (by simp [y1, z0]),
      ReaderSubst.erase_map_of_ne _ (by simp [y1])]; exact hσ7_y1
  let ρC := ρB.erase y1
  have hρC_y0 : ρC.map y0 = some (mgAgentId q) := by
    rw [ReaderSubst.erase_map_of_ne _ (by simp [y0, y1]),
      ReaderSubst.erase_map_of_ne _ (by simp [y0, z0]),
      ReaderSubst.erase_map_of_ne _ (by simp [y0])]; exact hσ7_y0
  let ρD := ρC.erase y0
  have hsub1 : rawNetOut.subst (ReaderSubst.single z0 msgDraft (ρA.not_writer _ _ hρA_z0)).toFun =
      mgCons msgDraft (Term.var (.reader z2)) := by
    simp [rawNetOut, subst_mgCons, Term.subst, ReaderSubst.toFun_single_reader_self,
      ReaderSubst.toFun_single_reader_of_ne (by simp [z2, z0] : z2 ≠ z0)]
  have hsub2 : (mgCons msgDraft (Term.var (.reader z2))).subst
        (ReaderSubst.single y1 (mgAgentId p) (ρB.not_writer _ _ hρB_y1)).toFun =
      mgCons (mgMsg (mgAgentId p) (sgIntro (Term.var (.reader y0)) (Term.var (.writer y5))))
        (Term.var (.reader z2)) := by
    simp [msgDraft, subst_mgCons, subst_mgMsg, subst_sgIntro, Term.subst,
      ReaderSubst.toFun_single_reader_self,
      ReaderSubst.toFun_single_reader_of_ne (by simp [y0, y1] : y0 ≠ y1),
      ReaderSubst.toFun_single_reader_of_ne (by simp [z2, y1] : z2 ≠ y1)]
  have hsub3 : (mgCons (mgMsg (mgAgentId p)
        (sgIntro (Term.var (.reader y0)) (Term.var (.writer y5))))
        (Term.var (.reader z2))).subst
        (ReaderSubst.single y0 (mgAgentId q) (ρC.not_writer _ _ hρC_y0)).toFun =
      mgCons (mgMsg (mgAgentId p) (sgIntro (mgAgentId q) (Term.var (.writer y5))))
        (Term.var (.reader z2)) := by
    simp [subst_mgCons, subst_mgMsg, subst_mgAgentId, subst_sgIntro, Term.subst,
      ReaderSubst.toFun_single_reader_self,
      ReaderSubst.toFun_single_reader_of_ne (by simp [z2, y0] : z2 ≠ y0)]
  let hres3 : NetOutResolve ρC
      (mgCons (mgMsg (mgAgentId p) (sgIntro (Term.var (.reader y0)) (Term.var (.writer y5))))
        (Term.var (.reader z2)))
      ρD
      (mgCons (mgMsg (mgAgentId p) (sgIntro (mgAgentId q) (Term.var (.writer y5))))
        (Term.var (.reader z2))) :=
    NetOutResolve.step y0 (mgAgentId q) hρC_y0
      (by simp [termVars_mgCons, termVars_mgMsg, termVars_sgIntro, termVars_var])
      (by intro h; cases h)
      (hsub3.symm ▸ NetOutResolve.refl ρD _)
  let hres2 : NetOutResolve ρB (mgCons msgDraft (Term.var (.reader z2))) ρD
      (mgCons (mgMsg (mgAgentId p) (sgIntro (mgAgentId q) (Term.var (.writer y5))))
        (Term.var (.reader z2))) :=
    NetOutResolve.step y1 (mgAgentId p) hρB_y1
      (by simp [msgDraft, termVars_mgCons, termVars_mgMsg, termVars_var])
      (by intro h; cases h)
      (hsub2.symm ▸ hres3)
  let hres1 : NetOutResolve ρA rawNetOut ρD
      (mgCons (mgMsg (mgAgentId p) (sgIntro (mgAgentId q) (Term.var (.writer y5))))
        (Term.var (.reader z2))) :=
    NetOutResolve.step z0 msgDraft hρA_z0
      (by simp [rawNetOut, termVars_mgCons, termVars_var])
      (by intro h; dsimp only [msgDraft] at h; cases h)
      (hsub1.symm ▸ hres2)
  refine ⟨s7, rawNetOut, ρD, y5, z2, hreach, ?_, ?_, rfl⟩
  · simpa [s7, s6, s5, s4, s3, s2, s1] using hσ7_netOut
  · exact ⟨by simpa [s7, s6, s5, s4, s3, s2, s1, ρA] using hres1⟩

end ColdCallExecution

end Papers.arxiv_2607_21189
