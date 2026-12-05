module

public import Papers.arxiv_2609_11576.PeriodicDomino
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.TuringMachine.PostTuringMachine

import PaperLib.Computability.Halting.Completeness
import Mathlib.Computability.TuringMachine.ToPartrec

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawel Pawlowski, "Medvedev Logic is Not
   Decidable. It is π01 -complete. Who Would Have Guessed?", arXiv:2609.11576 (v1),
   https://arxiv.org/abs/2609.11576v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_11576/README.md.
-/

/-!
# Input-Prepending `TM0`, Universal Finite `TM0`, and `FinWangSystem`

Defines:
1. `PrependState`, `prependInput`, and `tm0_eval_prependInput_dom`: transforms any `TM0.Machine`
   and finite input word `l : List Γ` into an equivalent blank-tape `TM0.Machine`.
2. `univFinTM0`, `univInputFin`, `univFinMatrix`, and `univFinTM0_eval_dom_iff_partrec`: compiles a
   universal `Nat.Partrec.Code × ℕ` evaluator through `TM2 → TM1 → TM0` onto canonical finite
   types `Fin (univGammaCardPred + 1)` and `Fin (univStateCardPred + 1)`.
3. `FinWangSystem`: list-encoded finite Wang systems over `Fin (D.sizePred + 1)` with
   `Primcodable FinWangSystem` and `FinWangSystem.toWangSystem`.
-/

public section

namespace Papers.arxiv_2609_11576

open Turing

/-! ### 1. Prepending a Finite Input Word to a `TM0` Machine -/

section PrependInput

/-- Augmented state space prepending a length-`n` input word onto a `TM0` tape starting from
`[]`. -/
inductive PrependState (Λ : Type*) (n : ℕ) : Type _ where
  | init : PrependState Λ n
  | stepMove (i : Fin n) : PrependState Λ n
  | stepWrite (i : Fin n) : PrependState Λ n
  | run (q : Λ) : PrependState Λ n
  deriving DecidableEq

instance PrependState.instInhabited (Λ : Type*) (n : ℕ) :
    Inhabited (PrependState Λ n) :=
  ⟨.init⟩

@[simp]
lemma PrependState.default_eq_init (Λ : Type*) (n : ℕ) :
    (default : PrependState Λ n) = .init := by rfl

/-- Deterministic `TM0` machine that writes `l` onto the blank tape and then runs `M`. -/
def prependInput {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) :
    TM0.Machine Γ (PrependState Λ l.length)
  | .init, a =>
    if h0 : 0 < l.length then
      let sym := l.reverse[0]'(by rw [List.length_reverse]; exact h0)
      let next := if h1 : 1 < l.length then PrependState.stepMove ⟨1, h1⟩ else .run default
      some (next, .write sym)
    else
      (M default a).map fun p ↦ (.run p.1, p.2)
  | .stepMove i, _ => some (.stepWrite i, .move .left)
  | .stepWrite i, _ =>
    let sym := l.reverse[i.1]'(by rw [List.length_reverse]; exact i.2)
    let next :=
      if hi : i.1 + 1 < l.length then PrependState.stepMove ⟨i.1 + 1, hi⟩ else .run default
    some (next, .write sym)
  | .run q, a => (M q a).map fun p ↦ (.run p.1, p.2)

lemma prependInput_init {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) (a : Γ) :
    prependInput M l .init a =
      if h0 : 0 < l.length then
        let sym := l.reverse[0]'(by rw [List.length_reverse]; exact h0)
        let next := if h1 : 1 < l.length then PrependState.stepMove ⟨1, h1⟩ else .run default
        some (next, .write sym)
      else
        (M default a).map fun p ↦ (.run p.1, p.2) := by rfl

lemma prependInput_stepMove {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) (i : Fin l.length) (a : Γ) :
    prependInput M l (.stepMove i) a = some (.stepWrite i, .move .left) := by rfl

lemma prependInput_stepWrite {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) (i : Fin l.length) (a : Γ) :
    prependInput M l (.stepWrite i) a =
      let sym := l.reverse[i.1]'(by rw [List.length_reverse]; exact i.2)
      let next :=
        if hi : i.1 + 1 < l.length then PrependState.stepMove ⟨i.1 + 1, hi⟩ else .run default
      some (next, .write sym) := by rfl

lemma prependInput_run {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) (q : Λ) (a : Γ) :
    prependInput M l (.run q) a = (M q a).map fun p ↦ (.run p.1, p.2) := by rfl

private lemma write_move_left_mk₁ {Γ : Type*} [Inhabited Γ] (x : Γ) (xs : List Γ)
    (hxs : xs ≠ []) :
    ((Tape.mk₁ xs).move .left).write x = Tape.mk₁ (x :: xs) := by
  rcases List.exists_cons_of_ne_nil hxs with ⟨b, ys, rfl⟩
  rfl

private lemma reaches_prependInput_run {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) {l : List Γ} (hl : 0 < l.length) :
    StateTransition.Reaches (TM0.step (prependInput M l))
      (TM0.init ([] : List Γ)) ⟨.run default, Tape.mk₁ l⟩ := by
  let n := l.length
  have hinv : ∀ k, 1 ≤ k → k ≤ n →
      StateTransition.Reaches (TM0.step (prependInput M l)) (TM0.init [])
        ⟨if hk : k < n then PrependState.stepMove ⟨k, hk⟩ else .run default,
          Tape.mk₁ (l.drop (n - k))⟩ := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hstep0 :
            TM0.step (prependInput M l) (TM0.init ([] : List Γ)) =
              some ⟨if h1 : 1 < n then PrependState.stepMove ⟨1, h1⟩ else .run default,
                Tape.mk₁ [l.reverse[0]'(by rw [List.length_reverse]; exact hl)]⟩ := by
          change ((prependInput M l) .init (Tape.mk₁ ([] : List Γ)).1).map _ = _
          dsimp only [prependInput]
          rw [dite_eq_left hl]
          rfl
        have hdrop : l.drop (n - 1) =
            [l.reverse[0]'(by rw [List.length_reverse]; exact hl)] := by
          have hlt : n - 1 < l.length := by omega
          rw [List.drop_eq_getElem_cons hlt,
            List.drop_eq_nil_of_le (by omega : l.length ≤ n - 1 + 1), List.getElem_reverse]
          simp [n]
        rw [hdrop]
        exact Relation.ReflTransGen.single hstep0
      · have ih' := ih hkpos (Nat.le_of_succ_le hkn)
        have hklt : k < n := by omega
        rw [dite_eq_left hklt] at ih'
        have hdrop_ne : l.drop (n - k) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at hlen
          omega
        have hstep_m :
            TM0.step (prependInput M l)
              ⟨PrependState.stepMove ⟨k, hklt⟩, Tape.mk₁ (l.drop (n - k))⟩ =
              some ⟨PrependState.stepWrite ⟨k, hklt⟩,
                (Tape.mk₁ (l.drop (n - k))).move .left⟩ := rfl
        have hstep_w :
            TM0.step (prependInput M l)
              ⟨PrependState.stepWrite ⟨k, hklt⟩, (Tape.mk₁ (l.drop (n - k))).move .left⟩ =
              some ⟨if hk1 : k + 1 < n then PrependState.stepMove ⟨k + 1, hk1⟩ else .run default,
                ((Tape.mk₁ (l.drop (n - k))).move .left).write
                  (l.reverse[k]'(by rw [List.length_reverse]; exact hklt))⟩ := rfl
        rw [write_move_left_mk₁ _ _ hdrop_ne] at hstep_w
        have hdrop_succ :
            l.reverse[k]'(by rw [List.length_reverse]; exact hklt) :: l.drop (n - k) =
              l.drop (n - (k + 1)) := by
          have hlt : n - (k + 1) < l.length := by omega
          have hsub : n - (k + 1) + 1 = n - k := by omega
          rw [List.drop_eq_getElem_cons hlt, hsub, List.getElem_reverse]
          congr 1; simp only [n, Nat.sub_sub, Nat.add_comm]
        rw [hdrop_succ] at hstep_w
        exact Relation.ReflTransGen.tail (Relation.ReflTransGen.tail ih' hstep_m) hstep_w
  have hfin := hinv n hl le_rfl
  rw [dite_eq_right (lt_irrefl n), Nat.sub_self, List.drop_zero] at hfin
  exact hfin

/-- Prepending `l` to a blank-tape `TM0` execution preserves the halting domain. -/
theorem tm0_eval_prependInput_dom {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (l : List Γ) :
    (TM0.eval (prependInput M l) []).Dom ↔ (TM0.eval M l).Dom := by
  have hresp_run : StateTransition.Respects (TM0.step M) (TM0.step (prependInput M l))
      (fun c₁ c₂ ↦ (⟨.run c₁.q, c₁.Tape⟩ : TM0.Cfg Γ (PrependState Λ l.length)) = c₂) := by
    refine StateTransition.fun_respects.2 fun ⟨q, T⟩ ↦ ?_
    rcases h : M q T.1 with - | ⟨q', s⟩
    · simp [TM0.step, prependInput, h, StateTransition.FRespects]
    · simp only [TM0.step, h, StateTransition.FRespects]
      exact Relation.TransGen.single (by simp [TM0.step, prependInput, h])
  rcases Nat.eq_zero_or_pos l.length with hl0 | hlpos
  · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero hl0
    have hresp0 : StateTransition.Respects (TM0.step M) (TM0.step (prependInput M []))
        (fun c₁ c₂ ↦
          c₂.Tape = c₁.Tape ∧ (c₂.q = .run c₁.q ∨ (c₁.q = default ∧ c₂.q = .init))) := by
      rintro ⟨q, T⟩ ⟨q₂, T₂⟩ ⟨hT, hq⟩
      dsimp only at hT hq
      subst hT
      rcases hq with rfl | ⟨rfl, rfl⟩
      · rcases h : M q T₂.1 with - | ⟨q', s⟩
        · simp [TM0.step, prependInput, h]
        · simp only [TM0.step, h, Option.map_some]
          refine ⟨⟨.run q', _⟩, ⟨rfl, Or.inl rfl⟩,
            Relation.TransGen.single (by simp [TM0.step, prependInput, h])⟩
      · rcases h : M default T₂.1 with - | ⟨q', s⟩
        · simp [TM0.step, prependInput, h]
        · simp only [TM0.step, h, Option.map_some]
          refine ⟨⟨.run q', _⟩, ⟨rfl, Or.inl rfl⟩,
            Relation.TransGen.single (by simp [TM0.step, prependInput, h])⟩
    have hinit0 :
        (TM0.init ([] : List Γ) : TM0.Cfg Γ (PrependState Λ 0)).Tape =
          (TM0.init ([] : List Γ) : TM0.Cfg Γ Λ).Tape ∧
          ((TM0.init ([] : List Γ) : TM0.Cfg Γ (PrependState Λ 0)).q =
            .run (TM0.init ([] : List Γ) : TM0.Cfg Γ Λ).q ∨
           (TM0.init ([] : List Γ) : TM0.Cfg Γ Λ).q = default ∧
            (TM0.init ([] : List Γ) : TM0.Cfg Γ (PrependState Λ 0)).q = .init) :=
      ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
    have hdom := StateTransition.tr_eval_dom hresp0 hinit0
    simpa [TM0.eval] using hdom
  · have hreach := reaches_prependInput_run M hlpos
    have heval_reach := StateTransition.reaches_eval hreach
    have hinit_run :
        (⟨.run (TM0.init l : TM0.Cfg Γ Λ).q, (TM0.init l : TM0.Cfg Γ Λ).Tape⟩ :
          TM0.Cfg Γ (PrependState Λ l.length)) = ⟨.run default, Tape.mk₁ l⟩ := rfl
    have hdom := StateTransition.tr_eval_dom hresp_run hinit_run
    dsimp only [TM0.init] at hdom
    have h1 : (TM0.eval (prependInput M l) []).Dom ↔
        (StateTransition.eval (TM0.step (prependInput M l)) (TM0.init [])).Dom := by
      simp [TM0.eval]
    have h2 : (TM0.eval M l).Dom ↔
        (StateTransition.eval (TM0.step M) ⟨default, Tape.mk₁ l⟩).Dom := by
      simp [TM0.eval, TM0.init]
    rw [h1, heval_reach, h2, hdom]

end PrependInput

/-! ### 2. `TM0` Support Restriction and Universal Finite `TM0` -/

section TM0Restriction

private def restrictTM0 {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (S : Finset Λ) (ss : TM0.Supports M ↑S) :
    let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
    TM0.Machine Γ ↥S :=
  let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
  fun q a ↦
    match h : M q.1 a with
    | none => none
    | some (q', s) => some (⟨q', ss.2 h q.2⟩, s)

private lemma restrictTM0_eq_none {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (S : Finset Λ) (ss : TM0.Supports M ↑S)
    (q : ↥S) (a : Γ) (h : M q.1 a = none) :
    restrictTM0 M S ss q a = none := by
  dsimp only [restrictTM0]; split
  · rfl
  · next _ _ heq => rw [h] at heq; cases heq

private lemma restrictTM0_eq_some {Γ Λ : Type*} [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (S : Finset Λ) (ss : TM0.Supports M ↑S)
    (q : ↥S) (a : Γ) {q' : Λ} {s : TM0.Stmt Γ} (h : M q.1 a = some (q', s)) :
    ∃ hq' : q' ∈ S, restrictTM0 M S ss q a = some (⟨q', hq'⟩, s) := by
  refine ⟨ss.2 h q.2, ?_⟩
  dsimp only [restrictTM0]; split
  · next heq => rw [h] at heq; cases heq
  · next _ _ heq =>
    rw [h] at heq
    injection heq with hpair; injection hpair with hq_eq hs_eq; subst hq_eq hs_eq; rfl

private lemma tm0_eval_restrictTM0_dom {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (S : Finset Λ) (ss : TM0.Supports M ↑S) (input : List Γ) :
    let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
    (TM0.eval (restrictTM0 M S ss) input).Dom ↔ (TM0.eval M input).Dom := by
  dsimp only
  let _ : Inhabited ↥S := ⟨⟨default, ss.1⟩⟩
  let trCfg : TM0.Cfg Γ ↥S → TM0.Cfg Γ Λ := fun c ↦ ⟨c.q.1, c.Tape⟩
  have hresp : StateTransition.Respects
      (TM0.step (restrictTM0 M S ss)) (TM0.step M) (fun c₁ c₂ ↦ trCfg c₁ = c₂) := by
    refine StateTransition.fun_respects.2 fun ⟨⟨q, hq⟩, T⟩ ↦ ?_
    rcases h : M q T.1 with - | ⟨q', s⟩
    · simp only [TM0.step, restrictTM0_eq_none M S ss ⟨q, hq⟩ T.1 h,
        Option.map_none, StateTransition.FRespects, trCfg, h]
    · obtain ⟨hq', hreq⟩ := restrictTM0_eq_some M S ss ⟨q, hq⟩ T.1 h
      simp only [TM0.step, hreq, Option.map_some, StateTransition.FRespects, trCfg]
      refine Relation.TransGen.single ?_
      change (M q T.1).map _ = some _
      rw [h]; rfl
  have hinit : trCfg (TM0.init input) = TM0.init input := rfl
  have hdom := StateTransition.tr_eval_dom hresp hinit
  simpa [TM0.eval] using hdom.symm

end TM0Restriction

section UniversalTM0

private def univCodeFn (p : ℕ) : Part ℕ :=
  (Denumerable.ofNat Nat.Partrec.Code p.unpair.1).eval p.unpair.2

private lemma partrec_univCodeFn : Partrec univCodeFn :=
  Partrec₂.comp Nat.Partrec.Code.eval_part
    ((Computable.ofNat Nat.Partrec.Code).comp (Primrec.fst.comp Primrec.unpair).to_comp)
    (Primrec.snd.comp Primrec.unpair).to_comp

private noncomputable def univToPartrecCode : ToPartrec.Code :=
  (ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 partrec_univCodeFn)).choose

private lemma eval_univToPartrecCode (v : List.Vector ℕ 1) :
    univToPartrecCode.eval v.1 = pure <$> univCodeFn v.head :=
  (ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 partrec_univCodeFn)).choose_spec v

private def mapTM2Stmt {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) :
    TM2.Stmt Γ Λ₁ σ → TM2.Stmt Γ Λ₂ σ
  | .push k g q => .push k g (mapTM2Stmt f q)
  | .peek k g q => .peek k g (mapTM2Stmt f q)
  | .pop k g q => .pop k g (mapTM2Stmt f q)
  | .load g q => .load g (mapTM2Stmt f q)
  | .branch p q₁ q₂ => .branch p (mapTM2Stmt f q₁) (mapTM2Stmt f q₂)
  | .goto l => .goto (fun v ↦ f (l v))
  | .halt => .halt

private def mapTM2Cfg {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*} (f : Λ₁ → Λ₂) :
    TM2.Cfg Γ Λ₁ σ → TM2.Cfg Γ Λ₂ σ
  | ⟨l, v, S⟩ => ⟨l.map f, v, S⟩

private lemma mapTM2Stmt_supportsStmt {K : Type*} {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    [DecidableEq Λ₂] (f : Λ₁ → Λ₂) {S : Finset Λ₁} {q : TM2.Stmt Γ Λ₁ σ}
    (hq : TM2.SupportsStmt S q) : TM2.SupportsStmt (S.image f) (mapTM2Stmt f q) := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hq
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | goto l => exact fun v ↦ Finset.mem_image_of_mem f (hq v)
  | halt => trivial

private lemma supportsStmt_mono_tm2 {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {S₁ S₂ : Finset Λ} (hsub : S₁ ⊆ S₂) {q : TM2.Stmt Γ Λ σ}
    (hq : TM2.SupportsStmt S₁ q) : TM2.SupportsStmt S₂ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih hq
  | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ hq.1, ih₂ hq.2⟩
  | goto l => exact fun v ↦ hsub (hq v)
  | halt => trivial

private lemma stepAux_mapTM2Stmt {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ₁ Λ₂ σ : Type*}
    (f : Λ₁ → Λ₂) (q : TM2.Stmt Γ Λ₁ σ) (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.stepAux (mapTM2Stmt f q) v S = mapTM2Cfg f (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push _ _ _ ih => simp only [mapTM2Stmt, TM2.stepAux]; exact ih v _
  | peek _ _ _ ih => simp only [mapTM2Stmt, TM2.stepAux]; exact ih _ S
  | pop _ _ _ ih => simp only [mapTM2Stmt, TM2.stepAux]; exact ih _ _
  | load _ _ ih => simp only [mapTM2Stmt, TM2.stepAux]; exact ih _ S
  | branch p _ _ ih₁ ih₂ =>
    simp only [mapTM2Stmt, TM2.stepAux]; cases p v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto _ | halt => rfl

private noncomputable def univTM2 :
    Option PartrecToTM2.Λ' →
      TM2.Stmt (fun _ : PartrecToTM2.K' ↦ PartrecToTM2.Γ')
        (Option PartrecToTM2.Λ') (Option PartrecToTM2.Γ')
  | none =>
    .load (fun _ ↦ none) (.goto (fun _ ↦ some (PartrecToTM2.trNormal univToPartrecCode .halt)))
  | some q => mapTM2Stmt some (PartrecToTM2.tr q)

private noncomputable def univTM2Supp : Finset (Option PartrecToTM2.Λ') := by
  classical
  exact insert none ((PartrecToTM2.codeSupp univToPartrecCode .halt).image some)

private lemma univTM2_supports : TM2.Supports univTM2 univTM2Supp := by
  classical
  unfold univTM2Supp
  refine ⟨Finset.mem_insert_self _ _, fun l hl ↦ ?_⟩
  rcases Finset.mem_insert.mp hl with rfl | hl
  · intro _; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
      (PartrecToTM2.codeSupp_self _ _ (PartrecToTM2.trStmts₁_self _)))
  · rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    exact supportsStmt_mono_tm2 (Finset.subset_insert _ _)
      (mapTM2Stmt_supportsStmt some (PartrecToTM2.codeSupp_supports (Finset.Subset.refl _) q hq))

private lemma univTM2_eval_dom (v : List ℕ) :
    (TM2.eval univTM2 .main (PartrecToTM2.trList v)).Dom ↔ (univToPartrecCode.eval v).Dom := by
  have hk_eq : Function.update (fun _ : PartrecToTM2.K' ↦ []) .main (PartrecToTM2.trList v) =
      PartrecToTM2.K'.elim (PartrecToTM2.trList v) [] [] [] := by
    funext k; cases k <;> rfl
  have hstep1 : TM2.step univTM2 (TM2.init .main (PartrecToTM2.trList v)) =
      some (mapTM2Cfg some (PartrecToTM2.init univToPartrecCode v)) := by
    rw [TM2.init, hk_eq]; rfl
  have hresp : StateTransition.Respects (TM2.step PartrecToTM2.tr) (TM2.step univTM2)
      (fun c₁ c₂ ↦ mapTM2Cfg some c₁ = c₂) := by
    refine StateTransition.fun_respects.2 fun ⟨l, var, S⟩ ↦ ?_
    rcases l with - | q
    · rfl
    · refine Relation.TransGen.single ?_
      change some (TM2.stepAux (mapTM2Stmt some (PartrecToTM2.tr q)) var S) =
        some (mapTM2Cfg some (TM2.stepAux (PartrecToTM2.tr q) var S))
      exact congrArg some (stepAux_mapTM2Stmt some (PartrecToTM2.tr q) var S)
  have hreach := StateTransition.reaches_eval (Relation.ReflTransGen.single hstep1)
  have hdom_map := StateTransition.tr_eval_dom hresp
    (rfl : mapTM2Cfg some (PartrecToTM2.init univToPartrecCode v) =
      mapTM2Cfg some (PartrecToTM2.init univToPartrecCode v))
  have htr := PartrecToTM2.tr_eval univToPartrecCode v
  have h1 : (TM2.eval univTM2 .main (PartrecToTM2.trList v)).Dom ↔
      (StateTransition.eval (TM2.step univTM2)
        (TM2.init .main (PartrecToTM2.trList v))).Dom := by simp [TM2.eval]
  rw [h1, hreach, hdom_map, htr]; simp

private def kEquivFin4 : PartrecToTM2.K' ≃ Fin 4 where
  toFun | .main => 0 | .rev => 1 | .aux => 2 | .stack => 3
  invFun | 0 => .main | 1 => .rev | 2 => .aux | 3 => .stack
  left_inv k := by cases k <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> [rfl; rfl; rfl; rfl; omega]

private instance instFintypePartrecK' : Fintype PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4) kEquivFin4.symm

private def gammaEquivFin4 : PartrecToTM2.Γ' ≃ Fin 4 where
  toFun | .consₗ => 0 | .cons => 1 | .bit0 => 2 | .bit1 => 3
  invFun | 0 => .consₗ | 1 => .cons | 2 => .bit0 | 3 => .bit1
  left_inv x := by cases x <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> [rfl; rfl; rfl; rfl; omega]

private instance instPrimcodablePartrecΓ' : Primcodable PartrecToTM2.Γ' :=
  Primcodable.ofEquiv (Fin 4) gammaEquivFin4

private instance instPrimcodableKFunOptionΓ' :
    Primcodable (PartrecToTM2.K' → Option PartrecToTM2.Γ') :=
  Primcodable.ofEquiv (Fin 4 → Option PartrecToTM2.Γ') (Equiv.piCongrLeft' _ kEquivFin4)

private abbrev UnivTM0Γ :=
  TM2to1.Γ' PartrecToTM2.K' (fun _ ↦ PartrecToTM2.Γ')

private def univTM0ΓEquiv :
    UnivTM0Γ ≃ Bool × (Option PartrecToTM2.Γ' × Option PartrecToTM2.Γ' ×
      Option PartrecToTM2.Γ' × Option PartrecToTM2.Γ') where
  toFun x := (x.1, (x.2 .main, x.2 .rev, x.2 .aux, x.2 .stack))
  invFun y := (y.1, fun
    | .main => y.2.1 | .rev => y.2.2.1 | .aux => y.2.2.2.1 | .stack => y.2.2.2.2)
  left_inv x := by rcases x with ⟨b, f⟩; exact Prod.ext rfl (funext fun k ↦ by cases k <;> rfl)
  right_inv y := by rcases y with ⟨b, ⟨_, _, _, _⟩⟩; rfl

private instance instDecidableEqUnivTM0Γ : DecidableEq UnivTM0Γ :=
  univTM0ΓEquiv.decidableEq

private instance instFintypeUnivTM0Γ : Fintype UnivTM0Γ :=
  Fintype.ofEquiv _ univTM0ΓEquiv.symm

private instance instPrimcodableUnivTM0Γ : Primcodable UnivTM0Γ :=
  Primcodable.prod

private abbrev UnivTM1State :=
  TM2to1.Λ' PartrecToTM2.K' (fun _ ↦ PartrecToTM2.Γ')
    (Option PartrecToTM2.Λ') (Option PartrecToTM2.Γ')

private noncomputable def univTM1 :
    UnivTM1State → TM1.Stmt UnivTM0Γ UnivTM1State (Option PartrecToTM2.Γ') :=
  TM2to1.tr univTM2

private noncomputable def univTM1Supp : Finset UnivTM1State :=
  TM2to1.trSupp univTM2 univTM2Supp

private lemma univTM1_supports : TM1.Supports univTM1 univTM1Supp :=
  TM2to1.tr_supports univTM2 univTM2_supports

private abbrev UnivTM0RawState := TM1to0.Λ' univTM1

private noncomputable def univTM0Raw : TM0.Machine UnivTM0Γ UnivTM0RawState :=
  TM1to0.tr univTM1

private noncomputable def univTM0Supp : Finset UnivTM0RawState :=
  TM1to0.trStmts univTM1 univTM1Supp

private lemma univTM0Raw_supports : TM0.Supports univTM0Raw ↑univTM0Supp :=
  TM1to0.tr_supports univTM1 univTM1_supports

private noncomputable instance instInhabitedUnivTM0State : Inhabited ↥univTM0Supp :=
  ⟨⟨default, univTM0Raw_supports.1⟩⟩

private noncomputable def univTM0Machine : TM0.Machine UnivTM0Γ ↥univTM0Supp :=
  restrictTM0 univTM0Raw univTM0Supp univTM0Raw_supports

private def univInputList (q : Nat.Partrec.Code × ℕ) : List UnivTM0Γ :=
  TM2to1.trInit .main (PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])

private lemma univTM0_eval_dom_iff (q : Nat.Partrec.Code × ℕ) :
    (TM0.eval univTM0Machine (univInputList q)).Dom ↔ (q.1.eval q.2).Dom := by
  let inp := univInputList q
  have h3 : (TM0.eval univTM0Machine inp).Dom ↔ (TM0.eval univTM0Raw inp).Dom :=
    tm0_eval_restrictTM0_dom univTM0Raw univTM0Supp univTM0Raw_supports inp
  have h4 : (TM0.eval univTM0Raw inp).Dom ↔ (TM1.eval univTM1 inp).Dom := by
    change (TM0.eval (TM1to0.tr univTM1) inp).Dom ↔ _; rw [TM1to0.tr_eval univTM1 inp]
  have h5 : (TM1.eval univTM1 inp).Dom ↔
      (TM2.eval univTM2 .main
        (PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])).Dom :=
    TM2to1.tr_eval_dom univTM2 .main _
  have h6 : (TM2.eval univTM2 .main
        (PartrecToTM2.trList [Nat.pair (Encodable.encode q.1) q.2])).Dom ↔
      (univToPartrecCode.eval [Nat.pair (Encodable.encode q.1) q.2]).Dom :=
    univTM2_eval_dom _
  let v : List.Vector ℕ 1 := ⟨[Nat.pair (Encodable.encode q.1) q.2], rfl⟩
  have h7 : (univToPartrecCode.eval [Nat.pair (Encodable.encode q.1) q.2]).Dom ↔
      (q.1.eval q.2).Dom := by
    have hv := eval_univToPartrecCode v
    change (univToPartrecCode.eval v.1).Dom ↔ (q.1.eval q.2).Dom
    rw [hv]
    change ((Denumerable.ofNat Nat.Partrec.Code
      (Nat.unpair (Nat.pair (Encodable.encode q.1) q.2)).1).eval
      (Nat.unpair (Nat.pair (Encodable.encode q.1) q.2)).2).Dom ↔ (q.1.eval q.2).Dom
    rw [Nat.unpair_pair, Denumerable.ofNat_encode]
  rw [h3, h4, h5, h6, h7]

private def succBits : List PartrecToTM2.Γ' → List PartrecToTM2.Γ'
  | [] => [.bit1]
  | .bit0 :: xs => .bit1 :: xs
  | .bit1 :: xs => .bit0 :: succBits xs
  | _ :: xs => xs

private lemma trNat_succ (n : ℕ) :
    PartrecToTM2.trNat (n + 1) = succBits (PartrecToTM2.trNat n) := by
  have trPos :
      ∀ a : PosNum, PartrecToTM2.trPosNum a.succ = succBits (PartrecToTM2.trPosNum a) := by
    intro a
    induction a with
    | one => rfl
    | bit0 m => rfl
    | bit1 m ih => simp [PosNum.succ, PartrecToTM2.trPosNum, succBits, ih]
  simp only [PartrecToTM2.trNat, Nat.cast_succ, Num.add_one]
  rcases (n : Num) with - | a <;> [rfl; exact trPos a]

private lemma primrec_trNat : Primrec PartrecToTM2.trNat := by
  have hsucc : Primrec succBits := by
    let x := Primrec.fst.comp (Primrec.snd (α := List PartrecToTM2.Γ')
      (β := PartrecToTM2.Γ' × List PartrecToTM2.Γ' × List PartrecToTM2.Γ'))
    let xs := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd (α := List PartrecToTM2.Γ')
      (β := PartrecToTM2.Γ' × List PartrecToTM2.Γ' × List PartrecToTM2.Γ')))
    let ih := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd (α := List PartrecToTM2.Γ')
      (β := PartrecToTM2.Γ' × List PartrecToTM2.Γ' × List PartrecToTM2.Γ')))
    refine (Primrec.list_rec Primrec.id (Primrec.const [.bit1])
      (Primrec.nat_casesOn (Primrec.encode.comp x) xs
        (Primrec.nat_casesOn Primrec.snd (xs.comp Primrec.fst)
          (Primrec.nat_casesOn Primrec.snd
            (Primrec₂.comp Primrec.list_cons (Primrec.const PartrecToTM2.Γ'.bit1)
              (xs.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec₂.comp Primrec.list_cons (Primrec.const PartrecToTM2.Γ'.bit0)
              (ih.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to₂).to₂).to₂).to₂).of_eq
      fun l ↦ ?_
    induction l with
    | nil => rfl
    | cons c _ ih_l =>
      dsimp only [id]; cases c <;> try rfl
      exact congrArg (PartrecToTM2.Γ'.bit0 :: ·) ih_l
  exact (Primrec.nat_rec₁ [] (hsucc.comp Primrec.snd).to₂).of_eq fun n ↦ by
    induction n with
    | zero => exact PartrecToTM2.trNat_zero.symm
    | succ n ih => rw [trNat_succ, ← ih]

private lemma primrec_univInputList : Primrec univInputList := by
  have hpair : Primrec (fun q : Nat.Partrec.Code × ℕ ↦ Nat.pair (Encodable.encode q.1) q.2) :=
    Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd
  have htrList : Primrec (fun n : ℕ ↦ PartrecToTM2.trList [n]) :=
    (Primrec.list_append.comp primrec_trNat (Primrec.const [.cons])).of_eq fun _ ↦ rfl
  let elemFn : PartrecToTM2.Γ' → UnivTM0Γ :=
    fun a ↦ (false, Function.update (fun _ ↦ none) .main (some a))
  have helem : Primrec elemFn := Primrec.dom_finite elemFn
  have hL' : Primrec (fun l : List PartrecToTM2.Γ' ↦ l.reverse.map elemFn) :=
    Primrec.list_map Primrec.list_reverse (helem.comp Primrec.snd).to₂
  have htrInit :
      Primrec (TM2to1.trInit (K := PartrecToTM2.K') (Γ := fun _ ↦ PartrecToTM2.Γ') .main) :=
    (Primrec₂.comp Primrec.list_cons
      (Primrec.pair (Primrec.const true) (Primrec.snd.comp (Primrec.list_headI.comp hL')))
      (Primrec.list_tail.comp hL')).of_eq fun _ ↦ rfl
  exact htrInit.comp (htrList.comp hpair)

/-- Cardinality minus one of the canonical universal `TM0` tape alphabet. -/
def univGammaCardPred : ℕ := Fintype.card UnivTM0Γ - 1

private lemma univGammaCardPred_succ : univGammaCardPred + 1 = Fintype.card UnivTM0Γ :=
  Nat.sub_add_cancel Fintype.card_pos

/-- Cardinality minus one of the canonical universal `TM0` state space. -/
noncomputable def univStateCardPred : ℕ := by
  classical
  exact Fintype.card ↥univTM0Supp - 1

private lemma univStateCardPred_succ : univStateCardPred + 1 = Fintype.card ↥univTM0Supp := by
  classical
  exact Nat.sub_add_cancel Fintype.card_pos

private noncomputable def eGamma : UnivTM0Γ ≃ Fin (univGammaCardPred + 1) :=
  let e₀ := (Fintype.equivFin UnivTM0Γ).trans (finCongr univGammaCardPred_succ.symm)
  e₀.trans (Equiv.swap (e₀ default) 0)

private lemma eGamma_default : eGamma default = 0 := by
  dsimp only [eGamma, Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

private noncomputable def eState : ↥univTM0Supp ≃ Fin (univStateCardPred + 1) := by
  classical
  let e₀ := (Fintype.equivFin ↥univTM0Supp).trans (finCongr univStateCardPred_succ.symm)
  exact e₀.trans (Equiv.swap (e₀ default) 0)

private lemma eState_default : eState default = 0 := by
  classical
  simp only [eState, Equiv.trans_apply, Equiv.swap_apply_left]

private noncomputable def eGammaPointed : PointedMap UnivTM0Γ (Fin (univGammaCardPred + 1)) :=
  ⟨eGamma, eGamma_default⟩

private noncomputable def eGammaSymmPointed :
    PointedMap (Fin (univGammaCardPred + 1)) UnivTM0Γ :=
  ⟨eGamma.symm, eGamma.symm_apply_eq.mpr eGamma_default.symm⟩

/-- Fixed finite-type universal `TM0` machine. -/
noncomputable def univFinTM0 :
    TM0.Machine (Fin (univGammaCardPred + 1)) (Fin (univStateCardPred + 1)) :=
  univTM0Machine.map eGammaPointed eGammaSymmPointed eState eState.symm

/-- Encoded input tape list on `Fin (univGammaCardPred + 1)` for `(c, x)`. -/
noncomputable def univInputFin (q : Nat.Partrec.Code × ℕ) : List (Fin (univGammaCardPred + 1)) :=
  (univInputList q).map eGamma

/-- Primitive recursiveness of the encoded input symbol indices. -/
lemma primrec_univInputFin_map_val :
    Primrec (fun q : Nat.Partrec.Code × ℕ ↦ (univInputFin q).map Fin.val) := by
  have he : Primrec (fun x : UnivTM0Γ ↦ (eGamma x).1) := Primrec.dom_finite _
  refine (Primrec.list_map primrec_univInputList (he.comp Primrec.snd).to₂).of_eq fun q ↦ ?_
  simp [univInputFin, List.map_map]

/-- Universal finite `TM0` evaluation domain matches `Nat.Partrec.Code.eval`. -/
theorem univFinTM0_eval_dom_iff (q : Nat.Partrec.Code × ℕ) :
    (TM0.eval univFinTM0 (univInputFin q)).Dom ↔ (q.1.eval q.2).Dom := by
  let g₁ : PointedMap ↥univTM0Supp (Fin (univStateCardPred + 1)) := ⟨eState, eState_default⟩
  have hresp := TM0.Machine.map_respects univTM0Machine eGammaPointed eGammaSymmPointed
    g₁ eState.symm (TM0.univ_supports univTM0Machine)
    (fun x ↦ eGamma.symm_apply_apply x) (fun s _ ↦ eState.symm_apply_apply s)
  have hinit : (TM0.init (univInputList q)).q ∈ (Set.univ : Set ↥univTM0Supp) ∧
      TM0.Cfg.map eGammaPointed g₁ (TM0.init (univInputList q)) =
        TM0.init (univInputFin q) := by
    refine ⟨trivial, ?_⟩
    simpa [univInputFin, eGammaPointed] using TM0.map_init eGammaPointed g₁ (univInputList q)
  have hdom := StateTransition.tr_eval_dom hresp hinit
  have hfin : (TM0.eval univFinTM0 (univInputFin q)).Dom ↔
      (TM0.eval univTM0Machine (univInputList q)).Dom := by
    simpa [TM0.eval, univFinTM0, g₁] using hdom
  exact hfin.trans (univTM0_eval_dom_iff q)

/-- Numeric encoding of `TM0.Stmt (Fin (G + 1))`. -/
def stmtToNat {G : ℕ} : TM0.Stmt (Fin (G + 1)) → Bool × ℕ
  | .move .left => (true, 0)
  | .move .right => (true, 1)
  | .write a => (false, a.1)

@[simp]
lemma stmtToNat_move_left {G : ℕ} : stmtToNat (.move .left : TM0.Stmt (Fin (G + 1))) = (true, 0) :=
  by rfl

@[simp]
lemma stmtToNat_move_right {G : ℕ} :
    stmtToNat (.move .right : TM0.Stmt (Fin (G + 1))) = (true, 1) := by rfl

@[simp]
lemma stmtToNat_write {G : ℕ} (a : Fin (G + 1)) :
    stmtToNat (.write a : TM0.Stmt (Fin (G + 1))) = (false, a.1) := by rfl

/-- Constant 2D transition lookup matrix for `univFinTM0`. -/
noncomputable def univFinMatrix : List (List (Option (ℕ × Bool × ℕ))) :=
  (List.finRange (univStateCardPred + 1)).map fun q ↦
    (List.finRange (univGammaCardPred + 1)).map fun a ↦
      (univFinTM0 q a).map fun p ↦ (p.1.1, stmtToNat p.2)

lemma univFinMatrix_lookup (q : Fin (univStateCardPred + 1))
    (a : Fin (univGammaCardPred + 1)) :
    (univFinMatrix[q.1]?.bind (·[a.1]?)).join =
      (univFinTM0 q a).map fun p ↦ (p.1.1, stmtToNat p.2) := by
  have hq : q.1 < (List.finRange (univStateCardPred + 1)).length := by
    rw [List.length_finRange]; exact q.2
  have ha : a.1 < (List.finRange (univGammaCardPred + 1)).length := by
    rw [List.length_finRange]; exact a.2
  simp only [univFinMatrix, List.getElem?_map, List.getElem?_eq_getElem hq,
    List.getElem_finRange, Option.map_some, Option.bind_some,
    List.getElem?_eq_getElem ha, Fin.cast_mk, Fin.eta]
  rfl

end UniversalTM0

/-! ### 3. Explicit List-Encoded Finite Wang Systems -/

section FinWang

/-- Computable finite Wang system over `Fin (sizePred + 1)` with explicit adjacency lists. -/
@[ext]
structure FinWangSystem where
  /-- One less than the number of tile types (ensuring at least one tile type). -/
  sizePred : ℕ
  /-- Allowed horizontal pairs `(i, j)` of tile indices. -/
  horizPairs : List (ℕ × ℕ)
  /-- Allowed vertical pairs `(i, j)` of tile indices. -/
  vertPairs : List (ℕ × ℕ)
  deriving DecidableEq

/-- Product equivalence witnessing `Primcodable FinWangSystem`. -/
def FinWangSystem.equivProd : FinWangSystem ≃ ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) where
  toFun D := (D.sizePred, D.horizPairs, D.vertPairs)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma FinWangSystem.equivProd_apply (D : FinWangSystem) :
    FinWangSystem.equivProd D = (D.sizePred, D.horizPairs, D.vertPairs) := by rfl

@[simp]
lemma FinWangSystem.equivProd_symm_apply (p : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :
    FinWangSystem.equivProd.symm p = ⟨p.1, p.2.1, p.2.2⟩ := by rfl

instance FinWangSystem.instPrimcodable : Primcodable FinWangSystem :=
  Primcodable.ofEquiv _ FinWangSystem.equivProd

/-- Convert a `FinWangSystem` into a canonical `WangSystem (Fin (D.sizePred + 1))`. -/
def FinWangSystem.toWangSystem (D : FinWangSystem) : WangSystem (Fin (D.sizePred + 1)) where
  horiz := {p | (p.1.1, p.2.1) ∈ D.horizPairs}
  vert := {p | (p.1.1, p.2.1) ∈ D.vertPairs}

lemma FinWangSystem.mem_toWangSystem_horiz (D : FinWangSystem)
    (t₁ t₂ : Fin (D.sizePred + 1)) :
    (t₁, t₂) ∈ D.toWangSystem.horiz ↔ (t₁.1, t₂.1) ∈ D.horizPairs := Iff.rfl

lemma FinWangSystem.mem_toWangSystem_vert (D : FinWangSystem)
    (t₁ t₂ : Fin (D.sizePred + 1)) :
    (t₁, t₂) ∈ D.toWangSystem.vert ↔ (t₁.1, t₂.1) ∈ D.vertPairs := Iff.rfl

lemma primrec_finWangSystem_mk {α : Type*} [Primcodable α]
    {s : α → ℕ} {h v : α → List (ℕ × ℕ)}
    (hs : Primrec s) (hh : Primrec h) (hv : Primrec v) :
    Primrec (fun a ↦ (⟨s a, h a, v a⟩ : FinWangSystem)) :=
  ((Primrec.of_equiv_symm (e := FinWangSystem.equivProd)).comp
    (Primrec.pair hs (Primrec.pair hh hv))).of_eq fun _ ↦ rfl

end FinWang

end Papers.arxiv_2609_11576
