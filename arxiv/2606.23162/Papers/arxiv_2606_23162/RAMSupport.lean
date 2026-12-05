module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23162.GeneratorsFSBounds
public import Papers.arxiv_2606_23162.HandleOracle
public import Papers.arxiv_2606_23162.MonomialGroupAlgo
public import Papers.arxiv_2606_23162.OracleModel
import CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Support Reasoning for Oracle RAM Programs

Provides reusable support-transfer infrastructure bridging deterministic `DetHandleOracle` bounds
into structural `ProbOracleComp` support bounds for both `RAMStmt.compileFS` and
`RAMStmt.compilePS`:

1. `RAMStmt.compilePS_transcript_length` and `RAMStmt.compilePS_isQueryBounded_of_support`:
   structural `ProbOracleComp.IsQueryBounded` for PS-model RAM programs directly from support
   query counts.
2. `tapeHandleOracle`: vacuous-`decode` `DetHandleOracle` reading arbitrary oracle answers from a
   `List ℕ` tape, enabling every magma-independent `DetHandleOracle` bound to transfer verbatim
   onto structural `compileFS` and `compilePS` execution supports.
3. `RAMSupportModel`, `fsSupportModel`, `psSupportModel`, and `RAMSupportModel.of_forUp`:
   unified support-invariant reasoning shared by `compileFS` and `compilePS`.

## Main definitions

* `tapeHandleOracle`, `RAMSupportModel`, `fsSupportModel`, `psSupportModel`.

## Main results

* `RAMStmt.compilePS_transcript_length`, `RAMStmt.compilePS_isQueryBounded_of_support`.
* `RAMSupportModel.of_forUp`.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib

/-! ### Structural PS Transcript-Length Equivalence (`compilePS_isQueryBounded_of_support`) -/

private theorem compileLoopPS_transcript_length
    {State : Type} (oracle : (q : PSQuery) → StateT State PMF (psSpec q))
    {body : RAMStmt}
    (hbody : ∀ (s : RAMState) {st st' : State} {res : RAMState × ℕ × ℕ}
      {tr : OracleComp.Transcript psSpec},
      (res, st', tr) ∈
        (ProbOracleComp.runWith (OracleComp.withTranscript oracle) (body.compilePS s)
          (st, [])).support → tr.length = res.2.2)
    (cond : RAMExpr) (k : ℕ) (s : RAMState)
    {st st' : State} {res : RAMState × ℕ × ℕ} {tr : OracleComp.Transcript psSpec}
    (hmem : (res, st', tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle)
        (RAMStmt.compileLoop (fun x => body.compilePS x) cond k s) (st, [])).support) :
    tr.length = res.2.2 := by
  induction k generalizing s st st' res tr with
  | zero =>
    rw [RAMStmt.compileLoop_zero, ProbOracleComp.runWith_pure] at hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | succ k ih =>
    rw [RAMStmt.compileLoop_succ] at hmem
    split_ifs at hmem
    · rw [ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨⟨s₁, c₁, q₁⟩, st₁, tr₁⟩, h₁, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      have hlen₁ : tr₁.length = q₁ := hbody s h₁
      rw [ProbOracleComp.runWith_bind] at hrest
      obtain ⟨⟨⟨s₂, c₂, q₂⟩, st₂, tr₂⟩, h₂, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrest
      simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin
      obtain ⟨rfl, _, rfl⟩ := hfin
      have hshift := ProbOracleComp.run_interpret_withTranscript_append oracle
        (RAMStmt.compileLoop (fun x => body.compilePS x) cond k s₁) st₁ tr₁
      rw [hshift, PMF.mem_support_map_iff] at h₂
      obtain ⟨⟨r, stx, trx⟩, hx, hEq⟩ := h₂
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl, rfl⟩ := hEq
      have hlen₂ : trx.length = q₂ := ih s₁ hx
      simp [List.length_append, hlen₁, hlen₂, Nat.add_comm]
    · simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      obtain ⟨rfl, _, rfl⟩ := hmem; rfl

/-- Every logged execution of `p.compilePS s` against any stateful PS-oracle makes exactly
`res.2.2` external queries. -/
theorem RAMStmt.compilePS_transcript_length (p : RAMStmt) (s : RAMState)
    {State : Type} (oracle : (q : PSQuery) → StateT State PMF (psSpec q))
    {st st' : State} {res : RAMState × ℕ × ℕ} {tr : OracleComp.Transcript psSpec}
    (hmem : (res, st', tr) ∈
      (ProbOracleComp.runWith (OracleComp.withTranscript oracle) (p.compilePS s)
        (st, [])).support) :
    tr.length = res.2.2 := by
  induction p generalizing s st st' res tr with
  | skip =>
    rw [compilePS_skip, ProbOracleComp.runWith_pure] at hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | assign _ _ =>
    rw [compilePS_assign, ProbOracleComp.runWith_pure] at hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | store _ _ _ =>
    rw [compilePS_store, ProbOracleComp.runWith_pure] at hmem
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, _, rfl⟩ := hmem; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [compilePS_seq, ProbOracleComp.runWith_bind] at hmem
    obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hrest⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    have hlen₁ := ih₁ s h₁
    dsimp only at hrest
    rw [ProbOracleComp.runWith_bind] at hrest
    obtain ⟨⟨⟨st₂, c₂, q₂⟩, o₂, tr₂⟩, h₂, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hrest
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    have hshift := ProbOracleComp.run_interpret_withTranscript_append oracle
      (s₂.compilePS st₁) o₁ tr₁
    rw [hshift, PMF.mem_support_map_iff] at h₂
    obtain ⟨⟨r, ox, trx⟩, hx, hEq⟩ := h₂
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨rfl, rfl, rfl⟩ := hEq
    have hlen₂ := ih₂ st₁ hx
    simp [List.length_append, hlen₁, hlen₂, Nat.add_comm]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    rw [compilePS_ite] at hmem
    split_ifs at hmem
    · rw [ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin
      obtain ⟨rfl, _, rfl⟩ := hfin; simpa using ih₁ s h₁
    · rw [ProbOracleComp.runWith_bind] at hmem
      obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
      simp only [ProbOracleComp.runWith_pure, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hfin
      obtain ⟨rfl, _, rfl⟩ := hfin; simpa using ih₂ s h₁
  | whileBound maxIter cond body ih =>
    rw [compilePS_whileBound, ProbOracleComp.runWith_bind] at hmem
    obtain ⟨⟨⟨st₁, c₁, q₁⟩, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    simpa using compileLoopPS_transcript_length oracle (fun x => ih x) cond (maxIter.eval s) s h₁
  | rand _ _ =>
    rw [compilePS_rand, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
      PMF.bind_map] at hmem
    obtain ⟨_, _, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [Function.comp_apply, ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin; rfl
  | oracleSample _ =>
    rw [compilePS_oracleSample, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
    simp only [OracleComp.withTranscript] at hmem
    obtain ⟨⟨ans, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    simp only [PMF.mem_support_map_iff] at h₁
    obtain ⟨⟨_, _⟩, _, hEq⟩ := h₁
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨_, _, rfl⟩ := hEq; rfl
  | oracleMul _ _ _ =>
    rw [compilePS_oracleMul, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hmem
    simp only [OracleComp.withTranscript] at hmem
    obtain ⟨⟨ans, o₁, tr₁⟩, h₁, hfin⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
    simp only [ProbOracleComp.runWith_pure, PMF.support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hfin
    obtain ⟨rfl, _, rfl⟩ := hfin
    simp only [PMF.mem_support_map_iff] at h₁
    obtain ⟨⟨_, _⟩, _, hEq⟩ := h₁
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨_, _, rfl⟩ := hEq; rfl

/-- A `RAMStmt` whose PS-model support always terminates with `queries ≤ Q` is structurally
`ProbOracleComp.IsQueryBounded` by `Q`. -/
theorem RAMStmt.compilePS_isQueryBounded_of_support (p : RAMStmt) (s : RAMState) {Q : ℕ}
    (hQ : ∀ res ∈ (p.compilePS s).support, res.2.2 ≤ Q) :
    ProbOracleComp.IsQueryBounded (p.compilePS s) Q := by
  have : ∀ q : PSQuery, Nonempty (psSpec q) := fun q => by cases q <;> exact ⟨default⟩
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le ?_
  intro State oracle st st' res tr hmem
  rw [p.compilePS_transcript_length s oracle hmem]
  have hsup : res ∈ (p.compilePS s).support :=
    OracleComp.mem_supportWith_of_mem_support_runWith (oracle := _)
      (fun _ _ _ _ _ => Set.mem_univ _) hmem
  exact hQ res hsup

/-- Monadic `bind` preserves `ProbOracleComp.IsQueryBounded` when the continuation bound holds on
every element of the first program's structural support. -/
theorem isQueryBounded_bind_of_mem_support {Query : Type} {spec : Query → Type}
    [∀ q, Nonempty (spec q)] {α β : Type} {P : ProbOracleComp spec α}
    {f : α → ProbOracleComp spec β} {q₁ q₂ : ℕ}
    (h₁ : ProbOracleComp.IsQueryBounded P q₁)
    (h₂ : ∀ a ∈ P.support, ProbOracleComp.IsQueryBounded (f a) q₂) :
    ProbOracleComp.IsQueryBounded (P >>= f) (q₁ + q₂) := by
  refine ProbOracleComp.isQueryBounded_of_length_transcript_le ?_
  intro State oracle st st' res tr hmem
  rw [ProbOracleComp.runWith_bind] at hmem
  obtain ⟨⟨a, o₁, tr₁⟩, hm₁, hm₂⟩ := (PMF.mem_support_bind_iff _ _ _).mp hmem
  have hlen₁ : tr₁.length ≤ q₁ := h₁.length_transcript_le oracle hm₁
  have ha : a ∈ P.support :=
    OracleComp.mem_supportWith_of_mem_support_runWith (oracle := _)
      (fun _ _ _ _ _ => Set.mem_univ _) hm₁
  have hshift := ProbOracleComp.run_interpret_withTranscript_append oracle (f a) o₁ tr₁
  rw [hshift, PMF.mem_support_map_iff] at hm₂
  obtain ⟨⟨r, ox, trx⟩, hx, hEq⟩ := hm₂
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl⟩ := hEq
  have hlen₂ : trx.length ≤ q₂ := (h₂ a ha).length_transcript_le oracle hx
  rw [List.length_append]
  omega

/-! ### Universal Nondeterministic Tape Oracle and `RAMSupportModel` -/

/-- A vacuous-`decode` `DetHandleOracle` reading arbitrary oracle responses from a `List ℕ` tape.
Instantiating magma-independent `DetHandleOracle` bounds with `tapeHandleOracle` transfers them
verbatim onto structural `compileFS` and `compilePS` execution supports. -/
abbrev tapeHandleOracle : DetHandleOracle Unit (fun _ _ => ()) where
  Ω := List ℕ
  mulStep
    | a :: rest, _, _ => (a, rest)
    | [], _, _ => (0, [])
  decode _ _ := none
  decode_inj _ _ _ _ h := nomatch h
  mul_spec _ _ _ _ _ h := nomatch h

private theorem execDetHLoop_tape_len {body : RAMStmt}
    (hbody : ∀ s t, let r := body.execDetH tapeHandleOracle s t
      t.length ≤ r.2.2.2 + r.2.1.length)
    (cond : RAMExpr) (k : ℕ) (s : RAMState) (t : List ℕ) :
    let r := RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω) cond k s t
    t.length ≤ r.2.2.2 + r.2.1.length := by
  induction k generalizing s t with
  | zero => simp [execDetHLoop_zero]
  | succ k ih =>
    simp only [execDetHLoop_succ]
    split_ifs
    · have h1 := hbody s t; dsimp only at h1
      rcases hr1 : body.execDetH tapeHandleOracle s t with ⟨s₁, rem₁, c₁, q₁⟩
      rw [hr1] at h1; dsimp only at h1
      have h2 := ih s₁ rem₁; dsimp only at h2
      rcases hr2 : RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω)
          cond k s₁ rem₁ with ⟨s₂, rem₂, c₂, q₂⟩
      rw [hr2] at h2; dsimp only at h2 ⊢; omega
    · simp

private theorem execDetH_tape_len {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState) (t : List ℕ) :
    let r := p.execDetH tapeHandleOracle s t
    t.length ≤ r.2.2.2 + r.2.1.length := by
  induction p generalizing s t with
  | skip => simp
  | assign _ _ => simp
  | store _ _ _ => simp
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH_seq]
    have h1 := ih₁ hp.1 s t; dsimp only at h1
    rcases hr1 : s₁.execDetH tapeHandleOracle s t with ⟨st₁, rem₁, c₁, q₁⟩
    rw [hr1] at h1; dsimp only at h1
    have h2 := ih₂ hp.2 st₁ rem₁; dsimp only at h2
    rcases hr2 : s₂.execDetH tapeHandleOracle st₁ rem₁ with ⟨st₂, rem₂, c₂, q₂⟩
    rw [hr2] at h2; dsimp only at h2 ⊢; omega
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH_ite]; split_ifs
    · have h1 := ih₁ hp.1 s t; dsimp only at h1
      rcases hr1 : s₁.execDetH tapeHandleOracle s t with ⟨st₁, rem₁, c₁, q₁⟩
      rw [hr1] at h1; exact h1
    · have h2 := ih₂ hp.2 s t; dsimp only at h2
      rcases hr2 : s₂.execDetH tapeHandleOracle s t with ⟨st₂, rem₂, c₂, q₂⟩
      rw [hr2] at h2; exact h2
  | whileBound maxIter cond body ih =>
    simp only [execDetH_whileBound]
    exact execDetHLoop_tape_len (fun st ω => ih hp st ω) cond (maxIter.eval s) s t
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ =>
    cases t with
    | nil => simp [tapeHandleOracle]
    | cons a rest => simp [tapeHandleOracle]

private theorem execDetHLoop_tape_append {body : RAMStmt}
    (hlen : ∀ s t, let r := body.execDetH tapeHandleOracle s t
      t.length ≤ r.2.2.2 + r.2.1.length)
    (hbody : ∀ s t₁ t₂,
      let r := body.execDetH tapeHandleOracle s t₁
      t₁.length = r.2.2.2 + r.2.1.length →
      body.execDetH tapeHandleOracle s (t₁ ++ t₂) = (r.1, r.2.1 ++ t₂, r.2.2.1, r.2.2.2))
    (cond : RAMExpr) (k : ℕ) (s : RAMState) (t₁ t₂ : List ℕ)
    (heq : let r :=
        RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω) cond k s t₁
      t₁.length = r.2.2.2 + r.2.1.length) :
    let r := RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω) cond k s t₁
    RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω) cond k s (t₁ ++ t₂) =
      (r.1, r.2.1 ++ t₂, r.2.2.1, r.2.2.2) := by
  induction k generalizing s t₁ with
  | zero => simp [execDetHLoop_zero]
  | succ k ih =>
    dsimp only at heq ⊢
    simp only [execDetHLoop_succ] at heq ⊢
    split_ifs at heq ⊢
    · rcases hr1 : body.execDetH tapeHandleOracle s t₁ with ⟨s₁, rem₁, c₁, q₁⟩
      rw [hr1] at heq; dsimp only at heq
      rcases hr2 : RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω)
          cond k s₁ rem₁ with ⟨s₂, rem₂, c₂, q₂⟩
      rw [hr2] at heq; dsimp only at heq
      have hl1 := hlen s t₁; rw [hr1] at hl1; dsimp only at hl1
      have hl2 := execDetHLoop_tape_len hlen cond k s₁ rem₁; rw [hr2] at hl2; dsimp only at hl2
      have h1eq : t₁.length = q₁ + rem₁.length := by omega
      have h2eq : rem₁.length = q₂ + rem₂.length := by omega
      have ha1 := hbody s t₁ t₂ (by rw [hr1]; exact h1eq)
      rw [hr1] at ha1; dsimp only at ha1
      have ha2 := ih s₁ rem₁ (by rw [hr2]; exact h2eq)
      rw [hr2] at ha2; dsimp only at ha2
      rw [ha1]; dsimp only; rw [ha2]
    · rfl

private theorem execDetH_tape_append {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState)
    (t₁ t₂ : List ℕ)
    (heq : let r := p.execDetH tapeHandleOracle s t₁
      t₁.length = r.2.2.2 + r.2.1.length) :
    let r := p.execDetH tapeHandleOracle s t₁
    p.execDetH tapeHandleOracle s (t₁ ++ t₂) = (r.1, r.2.1 ++ t₂, r.2.2.1, r.2.2.2) := by
  induction p generalizing s t₁ t₂ with
  | skip => rfl
  | assign _ _ => rfl
  | store _ _ _ => rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH_seq] at heq ⊢
    rcases hr1 : s₁.execDetH tapeHandleOracle s t₁ with ⟨st₁, rem₁, c₁, q₁⟩
    rw [hr1] at heq; dsimp only at heq
    rcases hr2 : s₂.execDetH tapeHandleOracle st₁ rem₁ with ⟨st₂, rem₂, c₂, q₂⟩
    rw [hr2] at heq; dsimp only at heq
    have hl1 := execDetH_tape_len hp.1 s t₁; rw [hr1] at hl1; dsimp only at hl1
    have hl2 := execDetH_tape_len hp.2 st₁ rem₁; rw [hr2] at hl2; dsimp only at hl2
    have ha1 := ih₁ hp.1 s t₁ t₂ (by rw [hr1]; dsimp only; omega)
    rw [hr1] at ha1; dsimp only at ha1
    have ha2 := ih₂ hp.2 st₁ rem₁ t₂ (by rw [hr2]; dsimp only; omega)
    rw [hr2] at ha2; dsimp only at ha2
    rw [ha1]; dsimp only; rw [ha2]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    simp only [execDetH_ite] at heq ⊢; split_ifs at heq ⊢
    · rcases hr1 : s₁.execDetH tapeHandleOracle s t₁ with ⟨st₁, rem₁, c₁, q₁⟩
      rw [hr1] at heq; dsimp only at heq
      have ha1 := ih₁ hp.1 s t₁ t₂ (by rw [hr1]; exact heq)
      rw [hr1] at ha1; dsimp only at ha1; rw [ha1]
    · rcases hr2 : s₂.execDetH tapeHandleOracle s t₁ with ⟨st₂, rem₂, c₂, q₂⟩
      rw [hr2] at heq; dsimp only at heq
      have ha2 := ih₂ hp.2 s t₁ t₂ (by rw [hr2]; exact heq)
      rw [hr2] at ha2; dsimp only at ha2; rw [ha2]
  | whileBound maxIter cond body ih =>
    simp only [execDetH_whileBound] at heq ⊢
    have hL := execDetHLoop_tape_append (body := body)
      (fun st ω => execDetH_tape_len (p := body) hp st ω)
      (fun st a b h => ih hp st a b h) cond (maxIter.eval s) s t₁ t₂ heq
    rcases hr : RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω) cond
      (maxIter.eval s) s t₁ with ⟨st₁, rem₁, c₁, q₁⟩
    rw [hr] at hL; dsimp only at hL; rw [hL]
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul _ _ _ =>
    cases t₁ with
    | nil => simp [tapeHandleOracle] at heq
    | cons a rest => rfl

private theorem exists_tape_compileLoop {Query : Type} {spec : Query → Type}
    {step : RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)} {body : RAMStmt}
    (hb : body.IsDetFS)
    (hstep : ∀ s res, res ∈ (step s).support →
      ∃ t : List ℕ,
        body.execDetH tapeHandleOracle s t = (res.1, [], res.2.1, res.2.2) ∧ t.length = res.2.2)
    (cond : RAMExpr) (k : ℕ) (s : RAMState) {res : RAMState × ℕ × ℕ}
    (hres : res ∈ (RAMStmt.compileLoop step cond k s).support) :
    ∃ t : List ℕ,
      RAMStmt.execDetHLoop (fun st ω => body.execDetH tapeHandleOracle st ω) cond k s t =
        (res.1, [], res.2.1, res.2.2) ∧ t.length = res.2.2 := by
  induction k generalizing s res with
  | zero =>
    rw [RAMStmt.compileLoop_zero] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    rw [RAMStmt.compileLoop_succ] at hres
    split_ifs at hres with hcond
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨s₁, c₁, q₁⟩, h₁, ⟨s₂, c₂, q₂⟩, h₂, rfl⟩
      obtain ⟨t₁, ht₁, hl₁⟩ := hstep s (s₁, c₁, q₁) h₁
      obtain ⟨t₂, ht₂, hl₂⟩ := ih s₁ h₂
      refine ⟨t₁ ++ t₂, ?_, by simp [List.length_append, hl₁, hl₂]⟩
      have ha := execDetH_tape_append hb s t₁ t₂ (by rw [ht₁]; simpa using hl₁)
      rw [ht₁] at ha; dsimp only at ha; rw [List.nil_append] at ha
      simp only [execDetHLoop_succ]
      split_ifs
      rw [ha]; dsimp only; rw [ht₂]
    · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨[], by simp only [execDetHLoop_succ]; simp only [hcond, ↓reduceIte], rfl⟩

private theorem exists_tape_of_mem_support_compileFS {n : ℕ} [NeZero n]
    {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState) {res : RAMState × ℕ × ℕ}
    (hres : res ∈ (p.compileFS n s).support) :
    ∃ t : List ℕ,
      p.execDetH tapeHandleOracle s t = (res.1, [], res.2.1, res.2.2) ∧ t.length = res.2.2 := by
  induction p generalizing s res with
  | skip =>
    rw [RAMStmt.compileFS_skip] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | assign _ _ =>
    rw [RAMStmt.compileFS_assign] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | store _ _ _ =>
    rw [RAMStmt.compileFS_store] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [RAMStmt.compileFS_seq] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st₁, c₁, q₁⟩, h₁, ⟨st₂, c₂, q₂⟩, h₂, rfl⟩
    obtain ⟨t₁, ht₁, hl₁⟩ := ih₁ hp.1 s h₁
    obtain ⟨t₂, ht₂, hl₂⟩ := ih₂ hp.2 st₁ h₂
    refine ⟨t₁ ++ t₂, ?_, by simp [List.length_append, hl₁, hl₂]⟩
    have ha := execDetH_tape_append hp.1 s t₁ t₂ (by rw [ht₁]; simpa using hl₁)
    rw [ht₁] at ha; dsimp only at ha; rw [List.nil_append] at ha
    simp only [execDetH_seq]; rw [ha]; dsimp only; rw [ht₂]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    rw [RAMStmt.compileFS_ite] at hres
    split_ifs at hres with hc
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      obtain ⟨t, ht, hl⟩ := ih₁ hp.1 s h₁
      exact ⟨t, by simp only [execDetH_ite]; split_ifs; rw [ht], hl⟩
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      obtain ⟨t, ht, hl⟩ := ih₂ hp.2 s h₁
      exact ⟨t, by simp only [execDetH_ite]; split_ifs; rw [ht], hl⟩
  | whileBound maxIter cond body ih =>
    rw [RAMStmt.compileFS_whileBound] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
    obtain ⟨t, ht, hl⟩ := exists_tape_compileLoop (body := body) hp (fun st' _ h => ih hp st' h)
      cond (maxIter.eval s) s h₁
    exact ⟨t, by simp only [execDetH_whileBound]; rw [ht], hl⟩
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul r e₁ e₂ =>
    rw [RAMStmt.compileFS_oracleMul] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨ans, _, rfl⟩
    exact ⟨[ans.val], rfl, rfl⟩

private theorem exists_tape_of_mem_support_compilePS
    {p : RAMStmt} (hp : p.IsDetFS) (s : RAMState) {res : RAMState × ℕ × ℕ}
    (hres : res ∈ (p.compilePS s).support) :
    ∃ t : List ℕ,
      p.execDetH tapeHandleOracle s t = (res.1, [], res.2.1, res.2.2) ∧ t.length = res.2.2 := by
  induction p generalizing s res with
  | skip =>
    rw [RAMStmt.compilePS_skip] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | assign _ _ =>
    rw [RAMStmt.compilePS_assign] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | store _ _ _ =>
    rw [RAMStmt.compilePS_store] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨[], rfl, rfl⟩
  | seq s₁ s₂ ih₁ ih₂ =>
    rw [RAMStmt.compilePS_seq] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st₁, c₁, q₁⟩, h₁, ⟨st₂, c₂, q₂⟩, h₂, rfl⟩
    obtain ⟨t₁, ht₁, hl₁⟩ := ih₁ hp.1 s h₁
    obtain ⟨t₂, ht₂, hl₂⟩ := ih₂ hp.2 st₁ h₂
    refine ⟨t₁ ++ t₂, ?_, by simp [List.length_append, hl₁, hl₂]⟩
    have ha := execDetH_tape_append hp.1 s t₁ t₂ (by rw [ht₁]; simpa using hl₁)
    rw [ht₁] at ha; dsimp only at ha; rw [List.nil_append] at ha
    simp only [execDetH_seq]; rw [ha]; dsimp only; rw [ht₂]
  | ite cond s₁ s₂ ih₁ ih₂ =>
    rw [RAMStmt.compilePS_ite] at hres
    split_ifs at hres with hc
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      obtain ⟨t, ht, hl⟩ := ih₁ hp.1 s h₁
      exact ⟨t, by simp only [execDetH_ite]; split_ifs; rw [ht], hl⟩
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      obtain ⟨t, ht, hl⟩ := ih₂ hp.2 s h₁
      exact ⟨t, by simp only [execDetH_ite]; split_ifs; rw [ht], hl⟩
  | whileBound maxIter cond body ih =>
    rw [RAMStmt.compilePS_whileBound] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
    obtain ⟨t, ht, hl⟩ := exists_tape_compileLoop (body := body) hp (fun st' _ h => ih hp st' h)
      cond (maxIter.eval s) s h₁
    exact ⟨t, by simp only [execDetH_whileBound]; rw [ht], hl⟩
  | rand _ _ => exact False.elim hp
  | oracleSample _ => exact False.elim hp
  | oracleMul r e₁ e₂ =>
    rw [RAMStmt.compilePS_oracleMul] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨ans, _, rfl⟩
    exact ⟨[ans.getD 0], rfl, rfl⟩

/-- Shared abstract interface for structural support reasoning across `compileFS` and
`compilePS`. -/
structure RAMSupportModel where
  /-- External query cost of `.oracleSample` (`0` for FS, `1` for PS). -/
  sampleQ : ℕ
  /-- `sampleQ ≤ 1`. -/
  hsq : sampleQ ≤ 1
  /-- Membership in the structural execution support of `p` from state `s`. -/
  mem : RAMStmt → RAMState → RAMState × ℕ × ℕ → Prop
  /-- Every supported run of an `IsDetFS` statement matches `execDetH tapeHandleOracle`. -/
  of_detFS : ∀ {p : RAMStmt}, p.IsDetFS → ∀ s res, mem p s res →
    ∃ t : List ℕ, p.execDetH tapeHandleOracle s t = (res.1, [], res.2.1, res.2.2)
  /-- Sequential composition rule. -/
  of_seq : ∀ s₁ s₂ s res, mem (.seq s₁ s₂) s res →
    ∃ st₁ c₁ q₁ st₂ c₂ q₂, mem s₁ s (st₁, c₁, q₁) ∧ mem s₂ st₁ (st₂, c₂, q₂) ∧
      res = (st₂, c₁ + c₂, q₁ + q₂)
  /-- Conditional branch rule. -/
  of_ite : ∀ cond s₁ s₂ s res, mem (.ite cond s₁ s₂) s res →
    (cond.eval s ≠ 0 ∧ ∃ st c q, mem s₁ s (st, c, q) ∧ res = (st, cond.cost + c, q)) ∨
    (cond.eval s = 0 ∧ ∃ st c q, mem s₂ s (st, c, q) ∧ res = (st, cond.cost + c, q))
  /-- Bounded while-loop invariant and cost rule. -/
  of_while : ∀ maxIter cond body s res, mem (.whileBound maxIter cond body) s res →
    ∃ st c q, res = (st, maxIter.cost + c, q) ∧
      (∀ (Inv : ℕ → RAMState → Prop) (C Q : ℕ),
        Inv 0 s →
        (∀ i u r, i < maxIter.eval s → cond.eval u ≠ 0 → Inv i u → mem body u r →
          Inv (i + 1) r.1 ∧ r.2.1 ≤ C ∧ r.2.2 ≤ Q) →
        (∀ i u, i < maxIter.eval s → cond.eval u = 0 → Inv i u → Inv (maxIter.eval s) u) →
        Inv (maxIter.eval s) st ∧
        c ≤ cond.cost + 1 + maxIter.eval s * (cond.cost + C) ∧
        q ≤ maxIter.eval s * Q)
  /-- `.oracleSample` support rule. -/
  of_sample : ∀ r s res, mem (.oracleSample r) s res →
    ∃ v : ℕ, res = (s.setReg r v, 1, sampleQ)

private theorem compileLoop_support_inv {Query : Type} {spec : Query → Type}
    {step : RAMState → ProbOracleComp spec (RAMState × ℕ × ℕ)} (cond : RAMExpr)
    (k : ℕ) (s : RAMState) {res : RAMState × ℕ × ℕ}
    (hres : res ∈ (RAMStmt.compileLoop step cond k s).support)
    (Inv : ℕ → RAMState → Prop) (C Q : ℕ) (base : ℕ)
    (h0 : Inv base s)
    (hstep : ∀ i u r, i < k → cond.eval u ≠ 0 → Inv (base + i) u → r ∈ (step u).support →
      Inv (base + i + 1) r.1 ∧ r.2.1 ≤ C ∧ r.2.2 ≤ Q)
    (hexit : ∀ i u, i < k → cond.eval u = 0 → Inv (base + i) u → Inv (base + k) u) :
    Inv (base + k) res.1 ∧
    res.2.1 ≤ cond.cost + 1 + k * (cond.cost + C) ∧
    res.2.2 ≤ k * Q := by
  induction k generalizing s res base with
  | zero =>
    rw [RAMStmt.compileLoop_zero] at hres
    simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨h0, by dsimp only; omega, by dsimp only; omega⟩
  | succ k ih =>
    rw [RAMStmt.compileLoop_succ] at hres
    split_ifs at hres with hcond
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨s₁, c₁, q₁⟩, h₁, ⟨s₂, c₂, q₂⟩, h₂, rfl⟩
      have hs₁ := hstep 0 s (s₁, c₁, q₁) (Nat.zero_lt_succ k) hcond (by simpa using h0) h₁
      have hrest := ih s₁ h₂ (base + 1) hs₁.1
        (fun i u r hi hc hI hr => by
          have := hstep (i + 1) u r (by omega) hc
            (by rw [show base + (i + 1) = base + 1 + i by omega]; exact hI) hr
          rwa [show base + 1 + i + 1 = base + (i + 1) + 1 by omega])
        (fun i u hi hc hI => by
          have := hexit (i + 1) u (by omega) hc
            (by rw [show base + (i + 1) = base + 1 + i by omega]; exact hI)
          rwa [show base + 1 + k = base + (k + 1) by omega])
      dsimp only at hrest hs₁ ⊢
      rw [show base + (k + 1) = base + 1 + k by omega]
      have hm1 : (k + 1) * (cond.cost + C) = (cond.cost + C) + k * (cond.cost + C) := by ring
      have hm2 : (k + 1) * Q = Q + k * Q := by ring
      exact ⟨hrest.1, by omega, by omega⟩
    · simp only [OracleComp.support, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨hexit 0 s (Nat.zero_lt_succ k) (not_ne_iff.mp hcond) (by simpa using h0),
        by dsimp only; omega, Nat.zero_le _⟩

/-- Support-level `forUpProg` invariant and step/query bound for any `RAMSupportModel`. -/
theorem RAMSupportModel.of_forUp (M : RAMSupportModel) {regIdx regLim : ℕ}
    (hne : regIdx ≠ regLim) (limit : RAMExpr) (body : RAMStmt) (s₀ : RAMState)
    (Inv : ℕ → RAMState → Prop) (C Q : ℕ)
    (hinit : Inv 0 ((s₀.setReg regLim (limit.eval s₀)).setReg regIdx 0))
    (hstep : ∀ i u r, i < limit.eval s₀ → u.regs regIdx = i → u.regs regLim = limit.eval s₀ →
      Inv i u → M.mem body u r →
      r.1.regs regIdx = i ∧ r.1.regs regLim = limit.eval s₀ ∧
      Inv (i + 1) (r.1.setReg regIdx (i + 1)) ∧ r.2.1 ≤ C ∧ r.2.2 ≤ Q)
    {res : RAMState × ℕ × ℕ} (hres : M.mem (forUpProg regIdx regLim limit body) s₀ res) :
    res.1.regs regIdx = limit.eval s₀ ∧ res.1.regs regLim = limit.eval s₀ ∧
    Inv (limit.eval s₀) res.1 ∧
    res.2.1 ≤ limit.cost + 8 + limit.eval s₀ * (C + 7) ∧
    res.2.2 ≤ limit.eval s₀ * Q := by
  obtain ⟨s1, c1, q1, st2, c2, q2, h1, h2, rfl⟩ := M.of_seq _ _ _ _ hres
  obtain ⟨t1, ht1⟩ := M.of_detFS (p := .assign regLim limit) trivial s₀ _ h1
  simp only [execDetH_assign] at ht1
  obtain ⟨rfl, _, rfl, rfl⟩ := ht1
  obtain ⟨s2, c2a, q2a, st3, c3, q3, h2a, h3, hEq2⟩ := M.of_seq _ _ _ _ h2
  simp only [Prod.mk.injEq] at hEq2; obtain ⟨rfl, rfl, rfl⟩ := hEq2
  obtain ⟨t2, ht2⟩ := M.of_detFS (p := .assign regIdx (.const 0)) trivial _ _ h2a
  simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.cost_const] at ht2
  obtain ⟨rfl, _, rfl, rfl⟩ := ht2
  obtain ⟨stW, cW, qW, hEq3, hW⟩ := M.of_while _ _ _ _ _ h3
  simp only [Prod.mk.injEq] at hEq3; obtain ⟨rfl, rfl, rfl⟩ := hEq3
  set sInit := (s₀.setReg regLim (limit.eval s₀)).setReg regIdx 0
  have hev : RAMExpr.eval sInit (.reg regLim) = limit.eval s₀ := by
    simp [sInit, RAMState.setReg_regs_ne _ hne.symm]
  let WInv (i : ℕ) (u : RAMState) : Prop :=
    u.regs regIdx = i ∧ u.regs regLim = limit.eval s₀ ∧ Inv i u
  have hRun := hW WInv (C + 4) Q
    ⟨RAMState.setReg_regs_same _ _ _, by simp [sInit, RAMState.setReg_regs_ne _ hne.symm], hinit⟩
    (fun i u r hi _ ⟨hI, hL, hInv⟩ hr => by
      rw [hev] at hi
      obtain ⟨r1, cb, qb, r2, ci, qi, hb, hi', rfl⟩ := M.of_seq _ _ _ _ hr
      obtain ⟨hRI, hRL, hNext, hCb, hQb⟩ := hstep i u (r1, cb, qb) hi hI hL hInv hb
      dsimp only at hRI hRL hNext hCb hQb
      obtain ⟨ti, hti⟩ := M.of_detFS (p := .assign regIdx (.add (.reg regIdx) (.const 1)))
        trivial r1 _ hi'
      simp only [execDetH_assign, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_add,
        RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, hRI] at hti
      obtain ⟨rfl, _, rfl, rfl⟩ := hti
      exact ⟨⟨RAMState.setReg_regs_same _ _ _,
        (RAMState.setReg_regs_ne _ hne.symm _).trans hRL, hNext⟩, by dsimp only; omega,
        by dsimp only; omega⟩)
    (fun i u hi hcond ⟨hI, hL, _⟩ => by
      rw [hev] at hi
      simp only [RAMExpr.eval_reg, RAMExpr.eval_lt, hI, hL, hi, ↓reduceIte] at hcond
      exact absurd hcond one_ne_zero)
  rw [hev] at hRun
  have hcost : (RAMExpr.lt (.reg regIdx) (.reg regLim)).cost = 3 := rfl
  have hcost2 : (RAMExpr.reg regLim).cost = 1 := rfl
  rw [hcost] at hRun
  have hmul : limit.eval s₀ * (3 + (C + 4)) = limit.eval s₀ * (C + 7) := by ring
  exact ⟨hRun.1.1, hRun.1.2.1, hRun.1.2.2, by dsimp only; omega, by dsimp only; omega⟩

/-- Structural `RAMSupportModel` instance for `RAMStmt.compileFS n`. -/
@[expose]
def fsSupportModel (n : ℕ) [NeZero n] : RAMSupportModel where
  sampleQ := 0
  hsq := Nat.zero_le 1
  mem p s res := res ∈ (p.compileFS n s).support
  of_detFS hp s _ hres := by
    obtain ⟨t, ht, _⟩ := exists_tape_of_mem_support_compileFS hp s hres; exact ⟨t, ht⟩
  of_seq _ _ _ _ hres := by
    rw [RAMStmt.compileFS_seq] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st₁, c₁, q₁⟩, h₁, ⟨st₂, c₂, q₂⟩, h₂, rfl⟩
    exact ⟨st₁, c₁, q₁, st₂, c₂, q₂, h₁, h₂, rfl⟩
  of_ite cond _ _ s _ hres := by
    rw [RAMStmt.compileFS_ite] at hres
    split_ifs at hres with hc
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      exact Or.inl ⟨hc, st, c, q, h₁, rfl⟩
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      exact Or.inr ⟨not_ne_iff.mp hc, st, c, q, h₁, rfl⟩
  of_while maxIter cond body s _ hres := by
    rw [RAMStmt.compileFS_whileBound] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st, c, q⟩, hloop, rfl⟩
    exact ⟨st, c, q, rfl, fun Inv C Q h0 hstep hexit => by
      simpa using compileLoop_support_inv cond (maxIter.eval s) s hloop Inv C Q 0 h0
        (fun i u r hi hc hI hr => by simpa using hstep i u r hi hc (by simpa using hI) hr)
        (fun i u hi hc hI => by simpa using hexit i u hi hc (by simpa using hI))⟩
  of_sample r s _ hres := by
    rw [RAMStmt.compileFS_oracleSample] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨x, _, rfl⟩
    exact ⟨x.val % n, rfl⟩

/-- Structural `RAMSupportModel` instance for `RAMStmt.compilePS`. -/
@[expose]
def psSupportModel : RAMSupportModel where
  sampleQ := 1
  hsq := le_rfl
  mem p s res := res ∈ (p.compilePS s).support
  of_detFS hp s _ hres := by
    obtain ⟨t, ht, _⟩ := exists_tape_of_mem_support_compilePS hp s hres; exact ⟨t, ht⟩
  of_seq _ _ _ _ hres := by
    rw [RAMStmt.compilePS_seq] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st₁, c₁, q₁⟩, h₁, ⟨st₂, c₂, q₂⟩, h₂, rfl⟩
    exact ⟨st₁, c₁, q₁, st₂, c₂, q₂, h₁, h₂, rfl⟩
  of_ite cond _ _ s _ hres := by
    rw [RAMStmt.compilePS_ite] at hres
    split_ifs at hres with hc
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      exact Or.inl ⟨hc, st, c, q, h₁, rfl⟩
    · simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
        OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
      rcases hres with ⟨⟨st, c, q⟩, h₁, rfl⟩
      exact Or.inr ⟨not_ne_iff.mp hc, st, c, q, h₁, rfl⟩
  of_while maxIter cond body s _ hres := by
    rw [RAMStmt.compilePS_whileBound] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨st, c, q⟩, hloop, rfl⟩
    exact ⟨st, c, q, rfl, fun Inv C Q h0 hstep hexit => by
      simpa using compileLoop_support_inv cond (maxIter.eval s) s hloop Inv C Q 0 h0
        (fun i u r hi hc hI hr => by simpa using hstep i u r hi hc (by simpa using hI) hr)
        (fun i u hi hc hI => by simpa using hexit i u hi hc (by simpa using hI))⟩
  of_sample r s _ hres := by
    rw [RAMStmt.compilePS_oracleSample] at hres
    simp only [OracleComp.support, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hres
    rcases hres with ⟨h, _, rfl⟩
    exact ⟨h, rfl⟩

@[simp] theorem fsSupportModel_sampleQ (n : ℕ) [NeZero n] :
    (fsSupportModel n).sampleQ = 0 := rfl

@[simp] theorem fsSupportModel_mem (n : ℕ) [NeZero n] (p : RAMStmt) (s : RAMState)
    (res : RAMState × ℕ × ℕ) :
    (fsSupportModel n).mem p s res ↔ res ∈ (p.compileFS n s).support := Iff.rfl

@[simp] theorem psSupportModel_sampleQ : psSupportModel.sampleQ = 1 := rfl

@[simp] theorem psSupportModel_mem (p : RAMStmt) (s : RAMState) (res : RAMState × ℕ × ℕ) :
    psSupportModel.mem p s res ↔ res ∈ (p.compilePS s).support := Iff.rfl

end Papers.arxiv_2606_23162
