module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Norman, Jeremy Avigad, "Implementing
   Dependent Type Theory Inhabitation and Unification", arXiv:2603.01463,
   https://arxiv.org/abs/2603.01463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01463.Checker

/-!
# Soundness, Completeness, and Locality of Monadic Constraint Suspension

Proves the fundamental equivalence between Canonical-min's continuation-monad constraint-suspension
type checker (`Section 4`, `main.tex:324-397`) and the grounded dependent type theory semantics
(`Section 2`, `main.tex:90-141`), forming the core bridge for the soundness and completeness claims
in Section 7 (`main.tex:610`).

## Main results

- `Papers.arxiv_2603_01463.termEqFuel_append`, `Papers.arxiv_2603_01463.checkFuel_append`:
  judgments monotonically advance the fresh counter and append to the constraint array.
- `Papers.arxiv_2603_01463.termEqFuel_sound`, `Papers.arxiv_2603_01463.whnfEqFuel_sound`,
  `Papers.arxiv_2603_01463.checkFuel_sound`: if a judgment succeeds under partial `ρ` and all
  emitted constraints discharge under extension `ρ'`, then the grounded DTT judgment holds under
  `ρ'`.
- `Papers.arxiv_2603_01463.termEqFuel_complete`, `Papers.arxiv_2603_01463.whnfEqFuel_complete`,
  `Papers.arxiv_2603_01463.checkFuel_complete`: if the grounded DTT judgment holds at height
  `fuel` under `ρ_ext`, then under every partial `ρ` extending to `ρ_ext` the monadic judgment
  succeeds and every emitted constraint is monotonically valid (`Constraint.ValidUnder ρ_ext`).
- `Papers.arxiv_2603_01463.termEqFuel_localized`, `Papers.arxiv_2603_01463.checkFuel_localized`:
  every constraint emitted by the monadic checker is stuck on an unassigned metavariable reachable
  from `root` and remains localized under all future extensions.
-/

public section

namespace Papers.arxiv_2603_01463

/-! ### Auxiliary Lemmas for `Array` and `JudgmentM` Reductions -/

private theorem array_append_left_cancel {α : Type*} {a b c : Array α} (h : a ++ b = a ++ c) :
    b = c := by
  have hL : a.toList ++ b.toList = a.toList ++ c.toList := by
    simpa only [Array.toList_append] using congrArg Array.toList h
  exact Array.toList_inj.mp (List.append_cancel_left hL)

private theorem liftJudgment_trivial (j : Judgment) (s : Nat × Array Constraint) (ρ : Env) :
    (liftJudgment j).run (fun _ s' _ ↦ some ((), s')) s ρ = j s ρ := by
  simp only [liftJudgment_run]
  cases hj : j s ρ with
  | none => rfl
  | some p => rcases p with ⟨⟨⟩, s'⟩; rfl

private theorem fresh_none_bind_run (k : Block → Judgment)
    (n : Nat) (l : Array Constraint) (ρ : Env) :
    (liftJudgment (fresh none)).run k (n, l) ρ = k (.vars n none) (n + 1, l) ρ := rfl

private theorem fresh_some_bind_run (ty : Typ) (k : Block → Judgment)
    (n : Nat) (l : Array Constraint) (ρ : Env) :
    (liftJudgment (fresh (some ty))).run k (n, l) ρ =
      k (.vars n (some (ty.inputs (.vars n none)))) (n + 1, l) ρ := rfl

private theorem pure_judgment_apply (s : Nat × Array Constraint) (ρ : Env) :
    (pure () : Judgment) s ρ = some ((), s) := rfl

private theorem seqRight_judgment_apply (j₁ j₂ : Judgment) (s : Nat × Array Constraint) (ρ : Env) :
    (j₁ *> j₂) s ρ = (j₁ s ρ >>= fun (_, s') ↦ j₂ s' ρ) := rfl

private theorem termEqFuel_succ_apply (fuel : Nat) (t1 t2 : Term)
    (n : Nat) (l : Array Constraint) (ρ : Env) :
    termEqFuel (fuel + 1) t1 t2 (n, l) ρ =
      (t1.applyFuel (fuel + 1) (.vars n none) (other (fuel + 1) t2 (.vars n none))).run
        (fun w1 ↦ (t2.applyFuel (fuel + 1) (.vars n none) rigid).run
          (fun w2 s' ρ' ↦ whnfEqFuel fuel w1 w2 s' ρ'))
        (n + 1, l) ρ := by
  simp only [termEqFuel, judgment_run, ContT.run_bind, fresh_none_bind_run]
  refine congrFun (congrFun (congrArg
    (ContT.run (t1.applyFuel (fuel + 1) (.vars n none) (other (fuel + 1) t2 (.vars n none)))) ?_)
    (n + 1, l)) ρ
  funext w1
  refine congrArg (ContT.run (t2.applyFuel (fuel + 1) (.vars n none) rigid)) ?_
  funext w2 s' ρ'
  exact liftJudgment_trivial (whnfEqFuel fuel w1 w2) s' ρ'

private theorem checkFuel_succ_apply (fuel : Nat) (t : Term) (ty : Typ)
    (n : Nat) (l : Array Constraint) (ρ : Env) :
    let vars := Block.vars n (some (ty.inputs (.vars n none)))
    checkFuel (fuel + 1) t ty (n, l) ρ =
      (t.applyFuel (fuel + 1) vars (fun _ ↦ some false)).run
        (fun w s ρ' ↦
          match w.type with
          | none => none
          | some hty =>
            let inputs := hty.inputs (.terms w.args)
            if w.args.size = inputs.size then
              checkArgs fuel w.args inputs 0 s ρ' >>= fun (_, s₁) ↦
                (hty.output.applyFuel (fuel + 1) (.terms w.args)
                  (other (fuel + 1) ty.output vars)).run
                  (fun w1 ↦ (ty.output.applyFuel (fuel + 1) vars rigid).run
                    (fun w2 s₂ ρ₂ ↦ whnfEqFuel fuel w1 w2 s₂ ρ₂))
                  s₁ ρ'
            else none)
        (n + 1, l) ρ := by
  intro vars
  simp only [checkFuel, judgment_run, ContT.run_bind, fresh_some_bind_run]
  refine congrFun (congrFun (congrArg
    (ContT.run (t.applyFuel (fuel + 1) vars (fun _ ↦ some false))) ?_) (n + 1, l)) ρ
  funext w s ρ'
  cases hwt : w.type with
  | none => rfl
  | some hty =>
    dsimp only
    by_cases hsz : w.args.size = hty.mvar.inputs.size
    · simp only [Typ.inputs_size, hsz, beq_self_eq_true, ↓reduceIte, ContT.run_bind,
        liftJudgment_run]
      cases hca : checkArgs fuel w.args (hty.inputs (.terms w.args)) 0 s ρ' with
      | none => rfl
      | some p =>
        rcases p with ⟨⟨⟩, s₁⟩
        change (hty.output.applyFuel (fuel + 1) (.terms w.args) _).run _ s₁ ρ' = _
        refine congrFun (congrFun (congrArg
          (ContT.run (hty.output.applyFuel (fuel + 1) (.terms w.args)
            (other (fuel + 1) ty.output vars))) ?_) s₁) ρ'
        funext w1
        refine congrArg (ContT.run (ty.output.applyFuel (fuel + 1) vars rigid)) ?_
        funext w2 s₂ ρ₂
        exact liftJudgment_trivial (whnfEqFuel fuel w1 w2) s₂ ρ₂
    · have hb : (w.args.size == hty.mvar.inputs.size) = false := beq_false_of_ne hsz
      simp only [Typ.inputs_size, hb, hsz, Bool.false_eq_true, ↓reduceIte, failSearch_run]

/-! ### Prefix Preservation (Constraint Append & Counter Monotonicity) -/

private theorem applyFuel_append :
    ∀ (fuel : Nat) {ρ : Env} {t : Term} {args : Block} {isRigid : ConstraintM Bool}
      {k : WHNF → Judgment} {n n' : Nat} {l l' : Array Constraint},
      (∀ w m m' a a', k w (m, a) ρ = some ((), m', a') → m ≤ m' ∧ ∃ cs, a' = a ++ cs) →
      (t.applyFuel fuel args isRigid).run k (n, l) ρ = some ((), n', l') →
      n ≤ n' ∧ ∃ cs, l' = l ++ cs
  | 0, _, _, _, _, _, _, _, _, _, _, hrun => by
    simp [Term.applyFuel, failSearch] at hrun
  | fuel + 1, ρ, t, args, isRigid, k, n, n', l, l', hk, hrun => by
    simp only [Term.applyFuel, ContT.run_bind] at hrun
    cases hm : Env.lookup ρ t.mvar with
    | none =>
      rw [mvar_assignment_none hm] at hrun
      injection hrun with hEq
      have hn : n = n' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.1) hEq
      have hl : l.push _ = l' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
      subst hn
      rw [Array.push_eq_append] at hl
      exact ⟨Nat.le_refl n, #[_], hl.symm⟩
    | some assn =>
      rw [mvar_assignment_some hm] at hrun
      cases hblk : (args :: t.es)[assn.debruijn]? with
      | none => simp [hblk, failSearch_run] at hrun
      | some blk =>
        simp only [hblk] at hrun
        cases blk with
        | vars bid types =>
          simp only [ContT.run_pure] at hrun
          exact hk _ n n' l l' hrun
        | terms ts =>
          cases hget : ts.get? assn.index with
          | none => simp [hget, failSearch_run] at hrun
          | some headTerm =>
            simp only [hget] at hrun
            exact applyFuel_append fuel hk hrun

private theorem whnfEqArgs_append_of_termEq {fuel : Nat}
    (ihT : ∀ {ρ : Env} {t1 t2 : Term} {n n' : Nat} {l l' : Array Constraint},
      termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l') → n ≤ n' ∧ ∃ cs, l' = l ++ cs)
    (a1 a2 : Terms) (i : Nat) {ρ : Env} {n n' : Nat} {l l' : Array Constraint}
    (hrun : whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l')) :
    n ≤ n' ∧ ∃ cs, l' = l ++ cs := by
  suffices ∀ k (i : Nat), a1.size - i = k →
      ∀ {n n' : Nat} {l l' : Array Constraint},
        whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l') →
        n ≤ n' ∧ ∃ cs, l' = l ++ cs from
    this (a1.size - i) i rfl hrun
  intro k
  induction k with
  | zero =>
    intro i hi n n' l l' hr
    unfold whnfEqArgs at hr
    have hnot : ¬(i < a1.size) := by omega
    simp only [hnot, ↓reduceDIte, pure_judgment_apply] at hr
    injection hr with hEq
    have hn : n = n' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.1) hEq
    have hl : l = l' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
    subst hn; subst hl
    exact ⟨Nat.le_refl n, #[], by simp⟩
  | succ k ihk =>
    intro i hi n n' l l' hr
    unfold whnfEqArgs at hr
    have hlt : i < a1.size := by omega
    simp only [hlt, ↓reduceDIte] at hr
    cases h1 : a1.get? i with
    | none => simp [h1, failJudgment_run] at hr
    | some t1 =>
      cases h2 : a2.get? i with
      | none => simp [h1, h2, failJudgment_run] at hr
      | some t2 =>
        simp only [h1, h2, seqRight_judgment_apply] at hr
        cases ht : termEqFuel fuel t1 t2 (n, l) ρ with
        | none => simp [ht] at hr
        | some res1 =>
          rcases res1 with ⟨⟨⟩, n1, l1⟩
          rw [ht] at hr
          have ⟨hn1, cs1, hl1⟩ := ihT ht
          have ⟨hn2, cs2, hl2⟩ := ihk (i + 1) (by omega) hr
          exact ⟨Nat.le_trans hn1 hn2, cs1 ++ cs2, by rw [hl2, hl1, Array.append_assoc]⟩

private theorem eqFuel_append_aux :
    ∀ (fuel : Nat),
      (∀ {ρ : Env} {t1 t2 : Term} {n n' : Nat} {l l' : Array Constraint},
        termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l') →
        n ≤ n' ∧ ∃ cs, l' = l ++ cs) ∧
      (∀ {ρ : Env} {w1 w2 : WHNF} {n n' : Nat} {l l' : Array Constraint},
        whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l') →
        n ≤ n' ∧ ∃ cs, l' = l ++ cs)
  | 0 => ⟨fun h ↦ by simp [termEqFuel, failJudgment] at h,
          fun h ↦ by simp [whnfEqFuel, failJudgment] at h⟩
  | fuel + 1 => by
    have ⟨ihT, ihW⟩ := eqFuel_append_aux fuel
    constructor
    · intro ρ t1 t2 n n' l l' hrun
      rw [termEqFuel_succ_apply] at hrun
      have ⟨hle, cs, hl⟩ := applyFuel_append (fuel + 1) (fun w1 m m' a a' h1 ↦
        applyFuel_append (fuel + 1) (fun w2 m1 m2 b b' h2 ↦ ihW h2) h1) hrun
      exact ⟨Nat.le_trans (Nat.le_succ n) hle, cs, hl⟩
    · intro ρ w1 w2 n n' l l' hrun
      simp only [whnfEqFuel] at hrun
      by_cases hcond : (w1.head == w2.head && w1.args.size == w2.args.size) = true
      · simp only [hcond, ↓reduceIte] at hrun
        exact whnfEqArgs_append_of_termEq ihT w1.args w2.args 0 hrun
      · simp [hcond, failJudgment_run] at hrun

theorem termEqFuel_append {fuel : Nat} {ρ : Env} {t1 t2 : Term} {n n' : Nat}
    {l l' : Array Constraint} (h : termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l')) :
    n ≤ n' ∧ ∃ cs, l' = l ++ cs :=
  (eqFuel_append_aux fuel).1 h

theorem whnfEqFuel_append {fuel : Nat} {ρ : Env} {w1 w2 : WHNF} {n n' : Nat}
    {l l' : Array Constraint} (h : whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l')) :
    n ≤ n' ∧ ∃ cs, l' = l ++ cs :=
  (eqFuel_append_aux fuel).2 h

private theorem whnfEqArgs_append {fuel : Nat} {a1 a2 : Terms} {i : Nat} {ρ : Env}
    {n n' : Nat} {l l' : Array Constraint}
    (h : whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l')) :
    n ≤ n' ∧ ∃ cs, l' = l ++ cs :=
  whnfEqArgs_append_of_termEq (fun hr ↦ termEqFuel_append hr) a1 a2 i h

private theorem checkArgs_append_of_check {fuel : Nat}
    (ihC : ∀ {ρ : Env} {t : Term} {ty : Typ} {n n' : Nat} {l l' : Array Constraint},
      checkFuel fuel t ty (n, l) ρ = some ((), n', l') → n ≤ n' ∧ ∃ cs, l' = l ++ cs)
    (args : Terms) (inputs : Types) (i : Nat) {ρ : Env} {n n' : Nat} {l l' : Array Constraint}
    (hrun : checkArgs fuel args inputs i (n, l) ρ = some ((), n', l')) :
    n ≤ n' ∧ ∃ cs, l' = l ++ cs := by
  suffices ∀ k (i : Nat), args.size - i = k →
      ∀ {n n' : Nat} {l l' : Array Constraint},
        checkArgs fuel args inputs i (n, l) ρ = some ((), n', l') →
        n ≤ n' ∧ ∃ cs, l' = l ++ cs from
    this (args.size - i) i rfl hrun
  intro k
  induction k with
  | zero =>
    intro i hi n n' l l' hr
    unfold checkArgs at hr
    have hnot : ¬(i < args.size) := by omega
    simp only [hnot, ↓reduceDIte, pure_judgment_apply] at hr
    injection hr with hEq
    have hn : n = n' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.1) hEq
    have hl : l = l' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
    subst hn; subst hl
    exact ⟨Nat.le_refl n, #[], by simp⟩
  | succ k ihk =>
    intro i hi n n' l l' hr
    unfold checkArgs at hr
    have hlt : i < args.size := by omega
    simp only [hlt, ↓reduceDIte] at hr
    cases ha : args.get? i with
    | none => simp [ha, failJudgment_run] at hr
    | some arg =>
      cases hi' : inputs.get? i with
      | none => simp [ha, hi', failJudgment_run] at hr
      | some inp =>
        simp only [ha, hi', seqRight_judgment_apply] at hr
        cases hc : checkFuel fuel arg inp (n, l) ρ with
        | none => simp [hc] at hr
        | some r =>
          rcases r with ⟨⟨⟩, nm, am⟩
          rw [hc] at hr
          have ⟨h1, cs1, ha1⟩ := ihC hc
          have ⟨h2, cs2, ha2⟩ := ihk (i + 1) (by omega) hr
          exact ⟨Nat.le_trans h1 h2, cs1 ++ cs2, by rw [ha2, ha1, Array.append_assoc]⟩

theorem checkFuel_append :
    ∀ (fuel : Nat) {ρ : Env} {t : Term} {ty : Typ} {n n' : Nat} {l l' : Array Constraint},
      checkFuel fuel t ty (n, l) ρ = some ((), n', l') →
      n ≤ n' ∧ ∃ cs, l' = l ++ cs
  | 0, _, _, _, _, _, _, _, h => by simp [checkFuel, failJudgment] at h
  | fuel + 1, ρ, t, ty, n, n', l, l', hrun => by
    rw [checkFuel_succ_apply] at hrun
    have ⟨hle, cs, hl⟩ := applyFuel_append (fuel + 1) (fun w m m' a a' h1 ↦ by
      dsimp only at h1
      cases hwt : w.type with
      | none => rw [hwt] at h1; cases h1
      | some hty =>
        rw [hwt] at h1
        dsimp only at h1
        by_cases hsz : w.args.size = hty.mvar.inputs.size
        · simp only [Typ.inputs_size, hsz, ↓reduceIte] at h1
          cases hca : checkArgs fuel w.args (hty.inputs (.terms w.args)) 0 (m, a) ρ with
          | none => rw [hca] at h1; cases h1
          | some r1 =>
            rcases r1 with ⟨⟨⟩, m1, a1⟩
            rw [hca] at h1
            have ⟨hm1, cs1, ha1⟩ :=
              checkArgs_append_of_check (checkFuel_append fuel) w.args
                (hty.inputs (.terms w.args)) 0 hca
            have ⟨hm2, cs2, ha2⟩ := applyFuel_append (fuel + 1) (fun w1 m2 m3 b b' h2 ↦
              applyFuel_append (fuel + 1) (fun w2 m4 m5 c c' h3 ↦ whnfEqFuel_append h3) h2) h1
            exact ⟨Nat.le_trans hm1 hm2, cs1 ++ cs2, by rw [ha2, ha1, Array.append_assoc]⟩
        · simp only [Typ.inputs_size, hsz, ↓reduceIte] at h1; cases h1) hrun
    exact ⟨Nat.le_trans (Nat.le_succ n) hle, cs, hl⟩

private theorem checkArgs_append {fuel : Nat} {args : Terms} {inputs : Types} {i : Nat} {ρ : Env}
    {n n' : Nat} {l l' : Array Constraint}
    (h : checkArgs fuel args inputs i (n, l) ρ = some ((), n', l')) :
    n ≤ n' ∧ ∃ cs, l' = l ++ cs :=
  checkArgs_append_of_check (checkFuel_append fuel) args inputs i h

/-! ### Monadic Constraint Suspension Soundness (Section 4 & 7, `main.tex:610`) -/

private theorem applyFuel_sound :
    ∀ (fuel : Nat) {ρ ρ' : Env} (_hext : Env.Extends ρ ρ')
      {t : Term} {args : Block} {isRigid : ConstraintM Bool}
      {k : WHNF → Judgment} {n n' : Nat} {l l' : Array Constraint}
      (P : WHNF → Nat → Prop),
      (∀ (ρ₁ : Env), Env.Extends ρ₁ ρ' →
        ∀ w m m' a a', n ≤ m → k w (m, a) ρ₁ = some ((), m', a') →
        (∀ c ∈ a', Constraint.Satisfied ρ' c) → P w m ∧ m ≤ m') →
      (t.applyFuel fuel args isRigid).run k (n, l) ρ = some ((), n', l') →
      (∀ c ∈ l', Constraint.Satisfied ρ' c) →
      ∃ w, GroundApplyH ρ' fuel t args w ∧ P w n ∧ n ≤ n'
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hrun, _ => by
    simp [Term.applyFuel, failSearch] at hrun
  | fuel + 1, ρ, ρ', hext, t, args, isRigid, k, n, n', l, l', P, hk, hrun, hsat => by
    simp only [Term.applyFuel, ContT.run_bind] at hrun
    cases hm : Env.lookup ρ t.mvar with
    | none =>
      rw [mvar_assignment_none hm] at hrun
      injection hrun with hEq
      have hnEq : n = n' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.1) hEq
      have hlEq : l.push _ = l' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
      subst hnEq
      have hcMem : _ ∈ l' := hlEq ▸ Array.mem_push_self
      have hcSat := hsat _ hcMem
      cases hcSat with
      | @step _ ρ₁ cs hext₁ hcont hcsSat =>
        dsimp only at hcont
        cases hm₁ : Env.lookup ρ₁ t.mvar with
        | none => rw [hm₁] at hcont; cases hcont
        | some assn =>
          rw [hm₁] at hcont
          have hm' : Env.lookup ρ' t.mvar = some assn := hext₁.lookup hm₁
          simp only [Option.map_eq_some_iff] at hcont
          rcases hcont with ⟨⟨⟨⟩, n'', cs'⟩, hkRun, rfl⟩
          cases hblk : (args :: t.es)[assn.debruijn]? with
          | none => simp [hblk, failSearch_run] at hkRun
          | some blk =>
            simp only [hblk] at hkRun
            cases blk with
            | vars bid types =>
              simp only [ContT.run_pure] at hkRun
              have ⟨hP, _⟩ := hk ρ₁ hext₁ _ n n'' #[] cs' (Nat.le_refl n)
                hkRun hcsSat
              exact ⟨_, .vars hm' hblk, hP, Nat.le_refl n⟩
            | terms ts =>
              cases hget : ts.get? assn.index with
              | none => simp [hget, failSearch_run] at hkRun
              | some headTerm =>
                simp only [hget] at hkRun
                have ⟨w, hw, hP, _⟩ :=
                  applyFuel_sound fuel hext₁ P hk hkRun hcsSat
                exact ⟨w, .terms hm' hblk hget hw, hP, Nat.le_refl n⟩
    | some assn =>
      rw [mvar_assignment_some hm] at hrun
      cases hblk : (args :: t.es)[assn.debruijn]? with
      | none => simp [hblk, failSearch_run] at hrun
      | some blk =>
        simp only [hblk] at hrun
        cases blk with
        | vars bid types =>
          simp only [ContT.run_pure] at hrun
          have ⟨hP, hle⟩ := hk ρ hext _ n n' l l' (Nat.le_refl n) hrun hsat
          exact ⟨_, .vars (hext.lookup hm) hblk, hP, hle⟩
        | terms ts =>
          cases hget : ts.get? assn.index with
          | none => simp [hget, failSearch_run] at hrun
          | some headTerm =>
            simp only [hget] at hrun
            have ⟨w, hw, hP, hle⟩ := applyFuel_sound fuel hext P hk hrun hsat
            exact ⟨w, .terms (hext.lookup hm) hblk hget hw, hP, hle⟩

private theorem eqFuel_sound_aux :
    ∀ (fuel : Nat),
      (∀ {ρ ρ' : Env}, Env.Extends ρ ρ' →
        ∀ {t1 t2 : Term} {n n' : Nat} {l l' : Array Constraint},
          t1.BlockIdsLt n → t2.BlockIdsLt n →
          termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l') →
          (∀ c ∈ l', Constraint.Satisfied ρ' c) →
          GroundTermEqH ρ' fuel n t1 t2 ∧ n ≤ n') ∧
      (∀ {ρ ρ' : Env}, Env.Extends ρ ρ' →
        ∀ {w1 w2 : WHNF} {n n' : Nat} {l l' : Array Constraint},
          w1.BlockIdsLt n → w2.BlockIdsLt n →
          whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l') →
          (∀ c ∈ l', Constraint.Satisfied ρ' c) →
          GroundWHNFEqH ρ' fuel n w1 w2 ∧ n ≤ n')
  | 0 => ⟨(by intro _ _ _ _ _ _ _ _ _ _ _ h _; simp [termEqFuel, failJudgment] at h),
          (by intro _ _ _ _ _ _ _ _ _ _ _ h _; simp [whnfEqFuel, failJudgment] at h)⟩
  | fuel + 1 => by
    have ⟨ihT, ihW⟩ := eqFuel_sound_aux fuel
    have hArgs : ∀ (a1 a2 : Terms) (i : Nat) {ρ ρ' : Env}, Env.Extends ρ ρ' →
        ∀ {m n n' : Nat} {l l' : Array Constraint},
        a1.BlockIdsLt m → a2.BlockIdsLt m → m ≤ n → a1.size = a2.size →
        whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l') →
        (∀ c ∈ l', Constraint.Satisfied ρ' c) →
        (∀ j ≥ i, ∀ t1 t2, a1.get? j = some t1 → a2.get? j = some t2 →
          GroundTermEqH ρ' fuel m t1 t2) ∧ n ≤ n' := by
      intro a1 a2 i ρ ρ' hext
      suffices ∀ k (i : Nat), a1.size - i = k →
          ∀ {m n n' : Nat} {l l' : Array Constraint},
            a1.BlockIdsLt m → a2.BlockIdsLt m → m ≤ n → a1.size = a2.size →
            whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l') →
            (∀ c ∈ l', Constraint.Satisfied ρ' c) →
            (∀ j ≥ i, ∀ t1 t2, a1.get? j = some t1 → a2.get? j = some t2 →
              GroundTermEqH ρ' fuel m t1 t2) ∧ n ≤ n' from
        @this (a1.size - i) i rfl
      intro k
      induction k with
      | zero =>
        intro i hi m n n' l l' _ _ _ _ hrun _
        unfold whnfEqArgs at hrun
        have hnot : ¬(i < a1.size) := by omega
        simp only [hnot, ↓reduceDIte, pure_judgment_apply] at hrun
        injection hrun with hEq
        have hn : n = n' := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.1) hEq
        subst hn
        refine ⟨fun j hj t1 _ ht1 _ ↦ ?_, Nat.le_refl n⟩
        have hjlt : j < a1.size := Terms.get?_isSome_iff.mp (by rw [ht1]; rfl)
        omega
      | succ k ihk =>
        intro i hi m n n' l l' ha1 ha2 hmn hsz hrun hsat
        unfold whnfEqArgs at hrun
        have hlt : i < a1.size := by omega
        simp only [hlt, ↓reduceDIte] at hrun
        cases h1 : a1.get? i with
        | none => simp [h1, failJudgment_run] at hrun
        | some t1 =>
          cases h2 : a2.get? i with
          | none => simp [h1, h2, failJudgment_run] at hrun
          | some t2 =>
            simp only [h1, h2, seqRight_judgment_apply] at hrun
            cases ht : termEqFuel fuel t1 t2 (n, l) ρ with
            | none => simp [ht] at hrun
            | some res1 =>
              rcases res1 with ⟨⟨⟩, n1, l1⟩
              rw [ht] at hrun
              have ⟨hn1, _, _⟩ := termEqFuel_append ht
              have ⟨_, cs2, hl2⟩ := whnfEqArgs_append hrun
              have hsat1 : ∀ c ∈ l1, Constraint.Satisfied ρ' c :=
                fun c hc ↦ hsat c (hl2 ▸ Array.mem_append.mpr (Or.inl hc))
              have ⟨htEq, _⟩ := ihT hext ((ha1.get? h1).mono hmn) ((ha2.get? h2).mono hmn) ht hsat1
              have htEqM := (GroundTermEqH.fresh_invariant (ha1.get? h1) (ha2.get? h2)
                (Nat.le_refl m) hmn).mpr htEq
              have ⟨hrest, hn2⟩ := ihk (i + 1) (by omega) ha1 ha2 (Nat.le_trans hmn hn1) hsz
                hrun hsat
              refine ⟨fun j hj u1 u2 hu1 hu2 ↦ ?_, Nat.le_trans hn1 hn2⟩
              by_cases hji : j = i
              · subst hji
                rw [h1] at hu1; cases hu1
                rw [h2] at hu2; cases hu2
                exact htEqM
              · exact hrest j (by omega) u1 u2 hu1 hu2
    constructor
    · intro ρ ρ' hext t1 t2 n n' l l' ht1 ht2 hrun hsat
      rw [termEqFuel_succ_apply] at hrun
      have hvarsLt : (Block.vars n none).BlockIdsLt (n + 1) :=
        (Block.blockIdsLt_vars_none (n + 1) n).mpr (Nat.lt_succ_self n)
      have ⟨w1, ha1, hP1, hle⟩ := applyFuel_sound (fuel + 1) hext
        (fun w1 m ↦ GroundApplyH ρ' (fuel + 1) t1 (.vars n none) w1 →
          ∃ w2, GroundApplyH ρ' (fuel + 1) t2 (.vars n none) w2 ∧
            GroundWHNFEqH ρ' fuel m w1 w2)
        (fun ρ₁ hext₁ w1 m m' a a' hnm h1 hsat1 ↦ by
          have ⟨w2, ha2, hP2, hle2⟩ := applyFuel_sound (fuel + 1) hext₁
            (fun w2 m1 ↦ GroundApplyH ρ' (fuel + 1) t1 (.vars n none) w1 →
              GroundApplyH ρ' (fuel + 1) t2 (.vars n none) w2 →
              GroundWHNFEqH ρ' fuel m1 w1 w2)
            (fun ρ₂ hext₂ w2 m1 m2 b b' hm1 h2 hsat2 ↦ by
              have ⟨hleW, _⟩ := whnfEqFuel_append h2
              refine ⟨fun hga1 hga2 ↦ ?_, hleW⟩
              have hw1Lt := (hga1.blockIdsLt (ht1.mono (Nat.le_succ n)) hvarsLt).mono
                (Nat.le_trans hnm hm1)
              have hw2Lt := (hga2.blockIdsLt (ht2.mono (Nat.le_succ n)) hvarsLt).mono
                (Nat.le_trans hnm hm1)
              exact (ihW hext₂ hw1Lt hw2Lt h2 hsat2).1) h1 hsat1
          exact ⟨fun hga1 ↦ ⟨w2, ha2, hP2 hga1 ha2⟩, hle2⟩) hrun hsat
      rcases hP1 ha1 with ⟨w2, ha2, hwEq⟩
      exact ⟨.mk ha1 ha2 hwEq, Nat.le_trans (Nat.le_succ n) hle⟩
    · intro ρ ρ' hext w1 w2 n n' l l' hw1 hw2 hrun hsat
      simp only [whnfEqFuel] at hrun
      by_cases hcond : (w1.head == w2.head && w1.args.size == w2.args.size) = true
      · simp only [hcond, ↓reduceIte] at hrun
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        have ⟨hAll, hle⟩ := hArgs w1.args w2.args 0 hext hw1.args_lt hw2.args_lt (Nat.le_refl n)
          hcond.2 hrun hsat
        exact ⟨.mk hcond.1 hcond.2 (fun i t1 t2 ht1 ht2 ↦ hAll i (Nat.zero_le i) t1 t2 ht1 ht2),
          hle⟩
      · simp [hcond, failJudgment_run] at hrun

/-- Soundness of `termEqFuel` (`main.tex:103-106, 610`): if `termEqFuel` succeeds under partial
`ρ` and all accumulated constraints discharge under extension `ρ'`, then `GroundTermEqH ρ'`
holds. -/
theorem termEqFuel_sound {fuel : Nat} {ρ ρ' : Env} (hext : Env.Extends ρ ρ')
    {t1 t2 : Term} {n n' : Nat} {l l' : Array Constraint}
    (ht1 : t1.BlockIdsLt n) (ht2 : t2.BlockIdsLt n)
    (hrun : termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l'))
    (hsat : ∀ c ∈ l', Constraint.Satisfied ρ' c) :
    GroundTermEqH ρ' fuel n t1 t2 ∧ n ≤ n' :=
  (eqFuel_sound_aux fuel).1 hext ht1 ht2 hrun hsat

/-- Soundness of `whnfEqFuel` (`main.tex:111-116, 610`). -/
theorem whnfEqFuel_sound {fuel : Nat} {ρ ρ' : Env} (hext : Env.Extends ρ ρ')
    {w1 w2 : WHNF} {n n' : Nat} {l l' : Array Constraint}
    (hw1 : w1.BlockIdsLt n) (hw2 : w2.BlockIdsLt n)
    (hrun : whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l'))
    (hsat : ∀ c ∈ l', Constraint.Satisfied ρ' c) :
    GroundWHNFEqH ρ' fuel n w1 w2 ∧ n ≤ n' :=
  (eqFuel_sound_aux fuel).2 hext hw1 hw2 hrun hsat

/-- Soundness of `checkFuel` (`main.tex:131-139, 610`): if `checkFuel` succeeds under partial `ρ`
and all accumulated constraints discharge under extension `ρ'`, then `GroundCheckH ρ'` holds. -/
theorem checkFuel_sound :
    ∀ (fuel : Nat) {ρ ρ' : Env} (_hext : Env.Extends ρ ρ')
      {t : Term} {ty : Typ} {n n' : Nat} {l l' : Array Constraint},
      t.BlockIdsLt n → ty.BlockIdsLt n →
      checkFuel fuel t ty (n, l) ρ = some ((), n', l') →
      (∀ c ∈ l', Constraint.Satisfied ρ' c) →
      GroundCheckH ρ' fuel n t ty ∧ n ≤ n'
  | 0, _, _, _, _, _, _, _, _, _, _, _, hrun, _ => by
    simp [checkFuel, failJudgment] at hrun
  | fuel + 1, ρ, ρ', hext, t, ty, n, n', l, l', ht, hty, hrun, hsat => by
    have hArgs : ∀ (args : Terms) (inputs : Types) (i : Nat) {ρ₁ : Env}, Env.Extends ρ₁ ρ' →
        ∀ {m m1 m2 : Nat} {a1 a2 : Array Constraint},
        args.BlockIdsLt m → inputs.BlockIdsLt m → m ≤ m1 → args.size = inputs.size →
        checkArgs fuel args inputs i (m1, a1) ρ₁ = some ((), m2, a2) →
        (∀ c ∈ a2, Constraint.Satisfied ρ' c) →
        (∀ j ≥ i, ∀ a inp, args.get? j = some a → inputs.get? j = some inp →
          GroundCheckH ρ' fuel m a inp) ∧ m1 ≤ m2 := by
      intro args inputs i ρ₁ hext₁
      suffices ∀ k (i : Nat), args.size - i = k →
          ∀ {m m1 m2 : Nat} {a1 a2 : Array Constraint},
            args.BlockIdsLt m → inputs.BlockIdsLt m → m ≤ m1 → args.size = inputs.size →
            checkArgs fuel args inputs i (m1, a1) ρ₁ = some ((), m2, a2) →
            (∀ c ∈ a2, Constraint.Satisfied ρ' c) →
            (∀ j ≥ i, ∀ a inp, args.get? j = some a → inputs.get? j = some inp →
              GroundCheckH ρ' fuel m a inp) ∧ m1 ≤ m2 from
        @this (args.size - i) i rfl
      intro k
      induction k with
      | zero =>
        intro i hi m m1 m2 a1 a2 _ _ _ _ hr _
        unfold checkArgs at hr
        have hnot : ¬(i < args.size) := by omega
        simp only [hnot, ↓reduceDIte, pure_judgment_apply] at hr
        injection hr with hEq
        have hm : m1 = m2 := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.1) hEq
        subst hm
        refine ⟨fun j hj a _ ha _ ↦ ?_, Nat.le_refl m1⟩
        have hjlt : j < args.size := Terms.get?_isSome_iff.mp (by rw [ha]; rfl)
        omega
      | succ k ihk =>
        intro i hi m m1 m2 a1 a2 haLt hiLt hmm1 hsz hr hsat2
        unfold checkArgs at hr
        have hlt : i < args.size := by omega
        simp only [hlt, ↓reduceDIte] at hr
        cases hga : args.get? i with
        | none => simp [hga, failJudgment_run] at hr
        | some arg =>
          cases hgi : inputs.get? i with
          | none => simp [hga, hgi, failJudgment_run] at hr
          | some inp =>
            simp only [hga, hgi, seqRight_judgment_apply] at hr
            cases hc : checkFuel fuel arg inp (m1, a1) ρ₁ with
            | none => simp [hc] at hr
            | some r =>
              rcases r with ⟨⟨⟩, mm, am⟩
              rw [hc] at hr
              have ⟨hmm, _, _⟩ := checkFuel_append fuel hc
              have ⟨_, cs2, hl2⟩ := checkArgs_append hr
              have hsat1 : ∀ c ∈ am, Constraint.Satisfied ρ' c :=
                fun c hc' ↦ hsat2 c (hl2 ▸ Array.mem_append.mpr (Or.inl hc'))
              have ⟨hck, _⟩ := checkFuel_sound fuel hext₁
                ((haLt.get? hga).mono hmm1) ((hiLt.get? hgi).mono hmm1) hc hsat1
              have hckM := (GroundCheckH.fresh_invariant (haLt.get? hga) (hiLt.get? hgi)
                (Nat.le_refl m) hmm1).mpr hck
              have ⟨hrest, hm2⟩ := ihk (i + 1) (by omega) haLt hiLt (Nat.le_trans hmm1 hmm)
                hsz hr hsat2
              refine ⟨fun j hj u inp' hu hinp' ↦ ?_, Nat.le_trans hmm hm2⟩
              by_cases hji : j = i
              · subst hji
                rw [hga] at hu; cases hu
                rw [hgi] at hinp'; cases hinp'
                exact hckM
              · exact hrest j (by omega) u inp' hu hinp'
    rw [checkFuel_succ_apply] at hrun
    let vars := Block.vars n (some (ty.inputs (.vars n none)))
    have hvarsLt : vars.BlockIdsLt (n + 1) :=
      Block.freshVars_blockIdsLt (ty := some ty) fun _ h ↦ by cases h; exact hty
    have ⟨w, happly, hP, hle⟩ := applyFuel_sound (fuel + 1) hext
      (fun w _ ↦ GroundApplyH ρ' (fuel + 1) t vars w → GroundCheckH ρ' (fuel + 1) n t ty)
      (fun ρ₁ hext₁ w m m' a a' hnm h1 hsat1 ↦ by
        dsimp only at h1
        cases hwt : w.type with
        | none => rw [hwt] at h1; cases h1
        | some hty0 =>
          rw [hwt] at h1
          dsimp only at h1
          by_cases hsz : w.args.size = hty0.mvar.inputs.size
          · simp only [Typ.inputs_size, hsz, ↓reduceIte] at h1
            cases hca : checkArgs fuel w.args (hty0.inputs (.terms w.args)) 0 (m, a) ρ₁ with
            | none => rw [hca] at h1; cases h1
            | some r1 =>
              rcases r1 with ⟨⟨⟩, m1, a1⟩
              rw [hca] at h1
              have ⟨hm1, _, _⟩ := checkArgs_append hca
              have ⟨hm2, cs2, ha2⟩ := applyFuel_append (fuel + 1) (fun w1 m2 m3 b b' h2 ↦
                applyFuel_append (fuel + 1) (fun w2 m4 m5 c c' h3 ↦ whnfEqFuel_append h3) h2) h1
              have hsatA1 : ∀ c ∈ a1, Constraint.Satisfied ρ' c :=
                fun c hc' ↦ hsat1 c (ha2 ▸ Array.mem_append.mpr (Or.inl hc'))
              have ⟨w1, hout1, hP1, _⟩ := applyFuel_sound (fuel + 1) hext₁
                (fun w1 _ ↦ GroundApplyH ρ' (fuel + 1) t vars w →
                  GroundApplyH ρ' (fuel + 1) hty0.output (.terms w.args) w1 →
                  ∃ w2, GroundApplyH ρ' (fuel + 1) ty.output vars w2 ∧
                    GroundWHNFEqH ρ' fuel (n + 1) w1 w2)
                (fun ρ₂ hext₂ w1 m2 m3 b b' hm2' h2 hsat2 ↦ by
                  have ⟨w2, hout2, hP2, hle2⟩ := applyFuel_sound (fuel + 1) hext₂
                    (fun w2 _ ↦ GroundApplyH ρ' (fuel + 1) t vars w →
                      GroundApplyH ρ' (fuel + 1) hty0.output (.terms w.args) w1 →
                      GroundApplyH ρ' (fuel + 1) ty.output vars w2 →
                      GroundWHNFEqH ρ' fuel (n + 1) w1 w2)
                    (fun ρ₃ hext₃ w2 m4 m5 c c' hm4 h3 hsat3 ↦ by
                      have ⟨hleW, _⟩ := whnfEqFuel_append h3
                      refine ⟨fun hga hgo1 hgo2 ↦ ?_, hleW⟩
                      have hwLt := hga.blockIdsLt (ht.mono (Nat.le_succ n)) hvarsLt
                      have hhtyLt : hty0.BlockIdsLt (n + 1) := hwLt.type_lt hty0 hwt
                      have hw1Lt : w1.BlockIdsLt (n + 1) :=
                        hgo1.blockIdsLt hhtyLt.output
                          ((Block.blockIdsLt_terms (n + 1) w.args).mpr hwLt.args_lt)
                      have hw2Lt : w2.BlockIdsLt (n + 1) :=
                        hgo2.blockIdsLt (hty.mono (Nat.le_succ n)).output hvarsLt
                      have hnM4 : n + 1 ≤ m4 := by omega
                      have ⟨heqM4, _⟩ := whnfEqFuel_sound hext₃
                        (hw1Lt.mono hnM4) (hw2Lt.mono hnM4) h3 hsat3
                      exact (GroundWHNFEqH.fresh_invariant hw1Lt hw2Lt
                        (Nat.le_refl (n + 1)) hnM4).mpr heqM4) h2 hsat2
                  exact ⟨fun hga hgo1 ↦ ⟨w2, hout2, hP2 hga hgo1 hout2⟩, hle2⟩) h1 hsat1
              refine ⟨fun hga ↦ ?_, Nat.le_trans hm1 hm2⟩
              have hwLt := hga.blockIdsLt (ht.mono (Nat.le_succ n)) hvarsLt
              have hhtyLt : hty0.BlockIdsLt (n + 1) := hwLt.type_lt hty0 hwt
              have hinpLt : (hty0.inputs (.terms w.args)).BlockIdsLt (n + 1) :=
                hhtyLt.inputs ((Block.blockIdsLt_terms (n + 1) w.args).mpr hwLt.args_lt)
              have ⟨hArgsOk, _⟩ := hArgs w.args (hty0.inputs (.terms w.args)) 0 hext₁
                hwLt.args_lt hinpLt hnm hsz hca hsatA1
              rcases hP1 hga hout1 with ⟨w2, hout2, heq⟩
              exact .mk hga hwt hsz
                (fun i a inp ha hinp ↦ hArgsOk i (Nat.zero_le i) a inp ha hinp)
                hout1 hout2 heq
          · simp only [Typ.inputs_size, hsz, ↓reduceIte] at h1; cases h1) hrun hsat
    exact ⟨hP happly, Nat.le_trans (Nat.le_succ n) hle⟩

/-! ### Monadic Constraint Suspension Completeness (`Constraint.ValidUnder`, Section 4 & 7) -/

private theorem applyFuel_complete :
    ∀ {ρ_ext : Env} {fuel : Nat} {t : Term} {args : Block} {w : WHNF},
      GroundApplyH ρ_ext fuel t args w →
      ∀ {isRigid : ConstraintM Bool} {k : WHNF → Judgment} {n : Nat},
        (∀ ρ : Env, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
          ∃ n' cs, k w (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
            ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c) →
        ∀ ρ : Env, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
          ∃ n' cs, (t.applyFuel fuel args isRigid).run k (n, l) ρ = some ((), n', l ++ cs) ∧
            n ≤ n' ∧ ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c
  | ρ_ext, _, t, args, _, .vars hassn hblk, isRigid, k, n, hk, ρ, hext, l => by
    simp only [Term.applyFuel, ContT.run_bind]
    cases hm : Env.lookup ρ t.mvar with
    | some assn =>
      have hEq : assn = _ := Option.some.inj ((hext.lookup hm).symm.trans hassn)
      subst hEq
      rw [mvar_assignment_some hm]
      simp only [hblk, ContT.run_pure]
      exact hk ρ hext l
    | none =>
      rw [mvar_assignment_none hm, Array.push_eq_append]
      refine ⟨n, #[_], rfl, Nat.le_refl n, fun c hc ↦ ?_⟩
      simp only [Array.mem_singleton] at hc
      subst hc
      refine ⟨hm, .mk ?_ ?_⟩
      · intro ρ₁ hext₁ hsome₁
        have hm₁ : Env.lookup ρ₁ t.mvar = some _ :=
          (hext₁.lookup_eq_of_isSome hsome₁).trans hassn
        dsimp only
        rw [hm₁]
        simp only [hblk, ContT.run_pure]
        rcases hk ρ₁ hext₁ #[] with ⟨n', cs, hrun', _, hsub'⟩
        simp only [Array.empty_append] at hrun'
        exact ⟨cs, by rw [hrun']; rfl, fun c' hc' ↦ (hsub' c' hc').1⟩
      · intro ρ₁ cs hext₁ hsome₁ hcont c' hc'
        have hm₁ : Env.lookup ρ₁ t.mvar = some _ :=
          (hext₁.lookup_eq_of_isSome hsome₁).trans hassn
        dsimp only at hcont
        rw [hm₁] at hcont
        simp only [hblk, ContT.run_pure] at hcont
        rcases hk ρ₁ hext₁ #[] with ⟨n', cs', hrun', _, hsub'⟩
        simp only [Array.empty_append] at hrun'
        rw [hrun'] at hcont
        simp only [Option.map_some, Option.some.injEq] at hcont
        subst hcont
        exact (hsub' c' hc').2
  | ρ_ext, _, t, args, w, .terms hassn hblk hget hred, isRigid, k, n, hk, ρ, hext, l => by
    rw [Term.applyFuel_succ]
    simp only [ContT.run_bind]
    cases hm : Env.lookup ρ t.mvar with
    | some assn =>
      have hEq : assn = _ := Option.some.inj ((hext.lookup hm).symm.trans hassn)
      subst hEq
      rw [mvar_assignment_some hm]
      simp only [hblk, hget]
      exact applyFuel_complete hred hk ρ hext l
    | none =>
      rw [mvar_assignment_none hm, Array.push_eq_append]
      refine ⟨n, #[_], rfl, Nat.le_refl n, fun c hc ↦ ?_⟩
      simp only [Array.mem_singleton] at hc
      subst hc
      refine ⟨hm, .mk ?_ ?_⟩
      · intro ρ₁ hext₁ hsome₁
        have hm₁ : Env.lookup ρ₁ t.mvar = some _ :=
          (hext₁.lookup_eq_of_isSome hsome₁).trans hassn
        dsimp only
        rw [hm₁]
        simp only [hblk, hget]
        rcases applyFuel_complete hred hk ρ₁ hext₁ #[] with ⟨n', cs, hrun', _, hsub'⟩
        simp only [Array.empty_append] at hrun'
        exact ⟨cs, by rw [hrun']; rfl, fun c' hc' ↦ (hsub' c' hc').1⟩
      · intro ρ₁ cs hext₁ hsome₁ hcont c' hc'
        have hm₁ : Env.lookup ρ₁ t.mvar = some _ :=
          (hext₁.lookup_eq_of_isSome hsome₁).trans hassn
        dsimp only at hcont
        rw [hm₁] at hcont
        simp only [hblk, hget] at hcont
        rcases applyFuel_complete hred hk ρ₁ hext₁ #[] with ⟨n', cs', hrun', _, hsub'⟩
        simp only [Array.empty_append] at hrun'
        rw [hrun'] at hcont
        simp only [Option.map_some, Option.some.injEq] at hcont
        subst hcont
        exact (hsub' c' hc').2

private theorem eqFuel_complete_aux :
    ∀ (fuel : Nat),
      (∀ {ρ_ext : Env} {n : Nat} {t1 t2 : Term},
        GroundTermEqH ρ_ext fuel n t1 t2 →
        t1.BlockIdsLt n → t2.BlockIdsLt n →
        ∀ ρ : Env, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
          ∃ n' cs, termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
            ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c) ∧
      (∀ {ρ_ext : Env} {n : Nat} {w1 w2 : WHNF},
        GroundWHNFEqH ρ_ext fuel n w1 w2 →
        w1.BlockIdsLt n → w2.BlockIdsLt n →
        ∀ ρ : Env, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
          ∃ n' cs, whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
            ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c)
  | 0 => ⟨fun h _ _ _ _ _ ↦ (by cases h), fun h _ _ _ _ _ ↦ (by cases h)⟩
  | fuel + 1 => by
    have ⟨ihT, ihW⟩ := eqFuel_complete_aux fuel
    have hArgs : ∀ {ρ_ext : Env} {m : Nat} (a1 a2 : Terms) (i : Nat),
        a1.BlockIdsLt m → a2.BlockIdsLt m → a1.size = a2.size →
        (∀ j ≥ i, ∀ t1 t2, a1.get? j = some t1 → a2.get? j = some t2 →
          GroundTermEqH ρ_ext fuel m t1 t2) →
        ∀ (n : Nat), m ≤ n →
        ∀ ρ : Env, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
          ∃ n' cs, whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
            ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c := by
      intro ρ_ext m a1 a2 i ha1 ha2 hsz hall
      suffices ∀ k (i : Nat), a1.size - i = k →
          (∀ j ≥ i, ∀ t1 t2, a1.get? j = some t1 → a2.get? j = some t2 →
            GroundTermEqH ρ_ext fuel m t1 t2) →
          ∀ (n : Nat), m ≤ n →
          ∀ ρ : Env, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
            ∃ n' cs, whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
              ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c from
        this (a1.size - i) i rfl hall
      intro k
      induction k with
      | zero =>
        intro i hi _ n _ ρ _ l
        unfold whnfEqArgs
        have hnot : ¬(i < a1.size) := by omega
        simp only [hnot, ↓reduceDIte, pure_judgment_apply]
        exact ⟨n, #[], by simp, Nat.le_refl n, fun c hc ↦ by simp at hc⟩
      | succ k ihk =>
        intro i hi hall' n hmn ρ hext l
        unfold whnfEqArgs
        have hlt : i < a1.size := by omega
        simp only [hlt, ↓reduceDIte]
        have hsome1 := Terms.get?_isSome_iff.mpr hlt
        have hsome2 := Terms.get?_isSome_iff.mpr (hsz ▸ hlt)
        cases h1 : a1.get? i with
        | none => rw [h1] at hsome1; cases hsome1
        | some t1 =>
          cases h2 : a2.get? i with
          | none => rw [h2] at hsome2; cases hsome2
          | some t2 =>
            dsimp only
            have htEqN := (GroundTermEqH.fresh_invariant (ha1.get? h1) (ha2.get? h2)
              (Nat.le_refl m) hmn).mp (hall' i (Nat.le_refl i) t1 t2 h1 h2)
            rcases ihT htEqN ((ha1.get? h1).mono hmn) ((ha2.get? h2).mono hmn) ρ hext l with
              ⟨n1, cs1, hr1, hn1, hsub1⟩
            rcases ihk (i + 1) (by omega) (fun j hj ↦ hall' j (by omega)) n1 (Nat.le_trans hmn hn1)
              ρ hext (l ++ cs1) with ⟨n2, cs2, hr2, hn2, hsub2⟩
            refine ⟨n2, cs1 ++ cs2, judgment_seq_independent hr1 hr2, Nat.le_trans hn1 hn2,
              fun c hc ↦ ?_⟩
            rcases Array.mem_append.mp hc with hL | hR
            · exact hsub1 c hL
            · exact hsub2 c hR
    constructor
    · intro ρ_ext n t1 t2 heq ht1 ht2 ρ hext l
      cases heq with
      | @mk _ _ _ _ w1 w2 ha1 ha2 hwEq =>
        have hvarsLt : (Block.vars n none).BlockIdsLt (n + 1) :=
          (Block.blockIdsLt_vars_none (n + 1) n).mpr (Nat.lt_succ_self n)
        have hw1Lt : w1.BlockIdsLt (n + 1) := ha1.blockIdsLt (ht1.mono (Nat.le_succ n)) hvarsLt
        have hw2Lt : w2.BlockIdsLt (n + 1) := ha2.blockIdsLt (ht2.mono (Nat.le_succ n)) hvarsLt
        rw [termEqFuel_succ_apply]
        rcases applyFuel_complete ha1 (isRigid := other (fuel + 1) t2 (.vars n none))
          (k := fun w1 ↦ (t2.applyFuel (fuel + 1) (.vars n none) rigid).run
            (fun w2 s' ρ' ↦ whnfEqFuel fuel w1 w2 s' ρ'))
          (n := n + 1) (fun ρ₁ hext₁ a₁ ↦
            applyFuel_complete ha2 (isRigid := rigid)
              (k := fun w2 s' ρ' ↦ whnfEqFuel fuel w1 w2 s' ρ')
              (n := n + 1) (fun ρ₂ hext₂ a₂ ↦ ihW hwEq hw1Lt hw2Lt ρ₂ hext₂ a₂) ρ₁ hext₁ a₁)
          ρ hext l with ⟨n', cs, hr, hle, hsub⟩
        exact ⟨n', cs, hr, Nat.le_trans (Nat.le_succ n) hle, hsub⟩
    · intro ρ_ext n w1 w2 heq hw1 hw2 ρ hext l
      cases heq with
      | mk hh hs hargsEq =>
        simp only [whnfEqFuel, hh, hs, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact hArgs w1.args w2.args 0 hw1.args_lt hw2.args_lt hs
          (fun j _ t1 t2 ht1 ht2 ↦ hargsEq j t1 t2 ht1 ht2) n (Nat.le_refl n) ρ hext l

/-- Completeness of `termEqFuel` (`main.tex:103-106, 610`): any grounded equality derivation of
height `fuel` under `ρ_ext` succeeds monadically under every partial `ρ ⊆ ρ_ext`, emitting only
constraints satisfying `Constraint.ValidUnder ρ_ext`. -/
theorem termEqFuel_complete {fuel : Nat} {ρ_ext : Env} {n : Nat} {t1 t2 : Term}
    (heq : GroundTermEqH ρ_ext fuel n t1 t2) (ht1 : t1.BlockIdsLt n) (ht2 : t2.BlockIdsLt n)
    {ρ : Env} (hext : Env.Extends ρ ρ_ext) (l : Array Constraint) :
    ∃ n' cs, termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
      ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c :=
  (eqFuel_complete_aux fuel).1 heq ht1 ht2 ρ hext l

/-- Completeness of `whnfEqFuel` (`main.tex:111-116, 610`). -/
theorem whnfEqFuel_complete {fuel : Nat} {ρ_ext : Env} {n : Nat} {w1 w2 : WHNF}
    (heq : GroundWHNFEqH ρ_ext fuel n w1 w2) (hw1 : w1.BlockIdsLt n) (hw2 : w2.BlockIdsLt n)
    {ρ : Env} (hext : Env.Extends ρ ρ_ext) (l : Array Constraint) :
    ∃ n' cs, whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
      ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c :=
  (eqFuel_complete_aux fuel).2 heq hw1 hw2 ρ hext l

/-- Completeness of `checkFuel` (`main.tex:131-139, 610`): any grounded typing derivation of
height `fuel` under `ρ_ext` succeeds monadically under every partial `ρ ⊆ ρ_ext`, emitting only
constraints satisfying `Constraint.ValidUnder ρ_ext`. -/
theorem checkFuel_complete :
    ∀ {ρ_ext : Env} {fuel n : Nat} {t : Term} {ty : Typ},
      GroundCheckH ρ_ext fuel n t ty →
      t.BlockIdsLt n → ty.BlockIdsLt n →
      ∀ {ρ : Env}, Env.Extends ρ ρ_ext → ∀ l : Array Constraint,
        ∃ n' cs, checkFuel fuel t ty (n, l) ρ = some ((), n', l ++ cs) ∧ n ≤ n' ∧
          ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c
  | ρ_ext, _, n, t, ty, .mk (h := h) (w := w) (hty := hty0)
      happly htype hsize hargs hout1 hout2 heq, ht, hty, ρ, hext, l => by
    let vars := Block.vars n (some (ty.inputs (.vars n none)))
    have hvarsLt : vars.BlockIdsLt (n + 1) :=
      Block.freshVars_blockIdsLt (ty := some ty) fun _ h ↦ by cases h; exact hty
    have hwLt := happly.blockIdsLt (ht.mono (Nat.le_succ n)) hvarsLt
    have hhtyLt : hty0.BlockIdsLt (n + 1) := hwLt.type_lt hty0 htype
    have hinpLt : (hty0.inputs (.terms w.args)).BlockIdsLt (n + 1) :=
      hhtyLt.inputs ((Block.blockIdsLt_terms (n + 1) w.args).mpr hwLt.args_lt)
    have hw1Lt := hout1.blockIdsLt hhtyLt.output
      ((Block.blockIdsLt_terms (n + 1) w.args).mpr hwLt.args_lt)
    have hw2Lt := hout2.blockIdsLt (hty.mono (Nat.le_succ n)).output hvarsLt
    have hCheckArgs : ∀ (i : Nat) (m : Nat), n + 1 ≤ m →
        ∀ ρ₁ : Env, Env.Extends ρ₁ ρ_ext → ∀ a₁ : Array Constraint,
          ∃ m' cs, checkArgs h w.args (hty0.inputs (.terms w.args)) i (m, a₁) ρ₁ =
              some ((), m', a₁ ++ cs) ∧ m ≤ m' ∧
            ∀ c ∈ cs, Env.lookup ρ₁ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c := by
      intro i
      suffices ∀ k (i : Nat), w.args.size - i = k →
          ∀ (m : Nat), n + 1 ≤ m →
          ∀ ρ₁ : Env, Env.Extends ρ₁ ρ_ext → ∀ a₁ : Array Constraint,
            ∃ m' cs, checkArgs h w.args (hty0.inputs (.terms w.args)) i (m, a₁) ρ₁ =
                some ((), m', a₁ ++ cs) ∧ m ≤ m' ∧
              ∀ c ∈ cs, Env.lookup ρ₁ c.stuck = none ∧ Constraint.ValidUnder ρ_ext c from
        this (w.args.size - i) i rfl
      intro k
      induction k with
      | zero =>
        intro i hi m _ ρ₁ _ a₁
        unfold checkArgs
        have hnot : ¬(i < w.args.size) := by omega
        simp only [hnot, ↓reduceDIte, pure_judgment_apply]
        exact ⟨m, #[], by simp, Nat.le_refl m, fun c hc ↦ by simp at hc⟩
      | succ k ihk =>
        intro i hi m hnm ρ₁ hext₁ a₁
        unfold checkArgs
        have hlt : i < w.args.size := by omega
        simp only [hlt, ↓reduceDIte]
        have hsome1 := Terms.get?_isSome_iff.mpr hlt
        have hsome2 := Types.get?_isSome_iff.mpr (hsize ▸ hlt)
        cases hga : w.args.get? i with
        | none => rw [hga] at hsome1; cases hsome1
        | some arg =>
          cases hgi : (hty0.inputs (.terms w.args)).get? i with
          | none => rw [hgi] at hsome2; cases hsome2
          | some inp =>
            dsimp only
            have hckM := (GroundCheckH.fresh_invariant (hwLt.args_lt.get? hga) (hinpLt.get? hgi)
              (Nat.le_refl (n + 1)) hnm).mp (hargs i arg inp hga hgi)
            rcases checkFuel_complete hckM ((hwLt.args_lt.get? hga).mono hnm)
              ((hinpLt.get? hgi).mono hnm) hext₁ a₁ with ⟨m1, cs1, hr1, hm1, hsub1⟩
            rcases ihk (i + 1) (by omega) m1 (Nat.le_trans hnm hm1) ρ₁ hext₁ (a₁ ++ cs1) with
              ⟨m2, cs2, hr2, hm2, hsub2⟩
            refine ⟨m2, cs1 ++ cs2, judgment_seq_independent hr1 hr2, Nat.le_trans hm1 hm2,
              fun c hc ↦ ?_⟩
            rcases Array.mem_append.mp hc with hL | hR
            · exact hsub1 c hL
            · exact hsub2 c hR
    rw [checkFuel_succ_apply]
    rcases applyFuel_complete happly (isRigid := fun _ ↦ some false)
      (k := fun w s ρ' ↦
        match w.type with
        | none => none
        | some hty =>
          let inputs := hty.inputs (.terms w.args)
          if w.args.size = inputs.size then
            checkArgs h w.args inputs 0 s ρ' >>= fun (_, s₁) ↦
              (hty.output.applyFuel (h + 1) (.terms w.args)
                (other (h + 1) ty.output vars)).run
                (fun w1 ↦ (ty.output.applyFuel (h + 1) vars rigid).run
                  (fun w2 s₂ ρ₂ ↦ whnfEqFuel h w1 w2 s₂ ρ₂))
                s₁ ρ'
          else none)
      (n := n + 1) (fun ρ₁ hext₁ a₁ ↦ by
      dsimp only
      simp only [htype, hsize, ↓reduceIte]
      rcases hCheckArgs 0 (n + 1) (Nat.le_refl (n + 1)) ρ₁ hext₁ a₁ with ⟨m1, cs1, hr1, hm1, hsub1⟩
      rw [hr1]
      rcases applyFuel_complete hout1 (isRigid := other (h + 1) ty.output vars)
        (k := fun w1 ↦ (ty.output.applyFuel (h + 1) vars rigid).run
          (fun w2 s₂ ρ₂ ↦ whnfEqFuel h w1 w2 s₂ ρ₂))
        (n := m1) (fun ρ₂ hext₂ a₂ ↦
          applyFuel_complete hout2 (isRigid := rigid)
            (k := fun w2 s₂ ρ₂ ↦ whnfEqFuel h _ w2 s₂ ρ₂)
            (n := m1) (fun ρ₃ hext₃ a₃ ↦ by
              have heqM1 := (GroundWHNFEqH.fresh_invariant hw1Lt hw2Lt (Nat.le_refl (n + 1)) hm1).mp
                heq
              exact whnfEqFuel_complete heqM1 (hw1Lt.mono hm1) (hw2Lt.mono hm1) hext₃ a₃)
            ρ₂ hext₂ a₂) ρ₁ hext₁ (a₁ ++ cs1) with ⟨m2, cs2, hr2, hm2, hsub2⟩
      refine ⟨m2, cs1 ++ cs2, ?_, Nat.le_trans hm1 hm2, fun c hc ↦ ?_⟩
      · change (hty0.output.applyFuel (h + 1) (.terms w.args)
          (other (h + 1) ty.output vars)).run _ (m1, a₁ ++ cs1) ρ₁ = _
        simpa only [Array.append_assoc] using hr2
      · rcases Array.mem_append.mp hc with hL | hR
        · exact hsub1 c hL
        · exact hsub2 c hR) ρ hext l with ⟨n', cs, hr, hle, hsub⟩
    exact ⟨n', cs, hr, Nat.le_trans (Nat.le_succ n) hle, hsub⟩

/-! ### Stuck-Metavariable Locality (`Constraint.Localized`, Section 5 & 7) -/

private theorem applyFuel_localized :
    ∀ (fuel : Nat) {root : MVar} {ρ : Env} {t : Term} {args : Block}
      {isRigid : ConstraintM Bool} {k : WHNF → Judgment} {n n' : Nat} {l cs : Array Constraint},
      t.AllMVars (MVar.ClosedOrReachable ρ root) →
      args.AllMVars (MVar.ClosedOrReachable ρ root) →
      (∀ (ρ₁ : Env), Env.Extends ρ ρ₁ → ∀ w m m' a cs₁,
        w.AllMVars (MVar.ClosedOrReachable ρ₁ root) →
        k w (m, a) ρ₁ = some ((), m', a ++ cs₁) →
        ∀ c ∈ cs₁, Env.lookup ρ₁ c.stuck = none ∧ MVar.Reachable ρ₁ root c.stuck ∧
          Constraint.Localized root ρ₁ c) →
      (t.applyFuel fuel args isRigid).run k (n, l) ρ = some ((), n', l ++ cs) →
      ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
        Constraint.Localized root ρ c
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hrun, _, _ => by
    simp [Term.applyFuel, failSearch] at hrun
  | fuel + 1, root, ρ, t, args, isRigid, k, n, n', l, cs, ht, hargs, hk, hrun, c, hc => by
    simp only [Term.applyFuel, ContT.run_bind] at hrun
    cases hm : Env.lookup ρ t.mvar with
    | none =>
      rw [mvar_assignment_none hm] at hrun
      injection hrun with hEq
      have hlEq := congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
      dsimp only at hlEq
      rw [Array.push_eq_append] at hlEq
      have hcsEq := array_append_left_cancel hlEq
      rw [← hcsEq, Array.mem_singleton] at hc
      subst hc
      have hreach : MVar.Reachable ρ root t.mvar := ht.mvar_ok.reachable_of_none hm
      have hContOk : ∀ (ρ₁ : Env) (cs₁ : Array Constraint),
          Env.Extends ρ ρ₁ → (Env.lookup ρ₁ t.mvar).isSome →
          (match Env.lookup ρ₁ t.mvar with
            | some assn =>
              Option.map (fun x : Unit × Nat × Array Constraint ↦ x.snd.snd)
                ((match (args :: t.es)[assn.debruijn]? with
                  | none => failSearch
                  | some (.vars bid types) =>
                    pure ({ head := { blockId := bid, index := assn.index }
                            type := types >>= (·.get? assn.index)
                            args := .mk assn.args (args :: t.es) } : WHNF)
                  | some (.terms ts) =>
                    match ts.get? assn.index with
                    | none => failSearch
                    | some headTerm =>
                      headTerm.applyFuel fuel (.terms (.mk assn.args (args :: t.es))) isRigid).run
                  k (n, #[]) ρ₁)
            | none => none) = some cs₁ →
          ∀ c' ∈ cs₁, Env.lookup ρ₁ c'.stuck = none ∧ MVar.Reachable ρ₁ root c'.stuck ∧
            Constraint.Localized root ρ₁ c' := by
        intro ρ₁ cs₁ hext₁ hsome₁ hcont c' hc'
        cases hm₁ : Env.lookup ρ₁ t.mvar with
        | none => rw [hm₁] at hsome₁; cases hsome₁
        | some assn =>
          rw [hm₁] at hcont
          simp only [Option.map_eq_some_iff] at hcont
          rcases hcont with ⟨⟨⟨⟩, n₁, cs₁'⟩, hbody, rfl⟩
          have ht₁ := ht.mono (fun _ h ↦ h.mono hext₁)
          have hargs₁ := hargs.mono (fun _ h ↦ h.mono hext₁)
          have hes₁ : BlockList.AllMVars (MVar.ClosedOrReachable ρ₁ root) (args :: t.es) :=
            (BlockList.allMVars_cons_iff _ args t.es).mpr ⟨hargs₁, ht₁.es_ok⟩
          have hargsM : ∀ x ∈ assn.args, MVar.ClosedOrReachable ρ₁ root x :=
            fun x hx ↦ ht₁.mvar_ok.child hm₁ hx
          have htsOk : (Terms.mk assn.args (args :: t.es)).AllMVars
              (MVar.ClosedOrReachable ρ₁ root) :=
            (Terms.allMVars_mk_iff _ assn.args (args :: t.es)).mpr ⟨hargsM, hes₁⟩
          cases hblk : (args :: t.es)[assn.debruijn]? with
          | none => simp [hblk, failSearch_run] at hbody
          | some blk =>
            simp only [hblk] at hbody
            have hbv := BlockList.AllMVars.getElem? hes₁ hblk
            cases blk with
            | vars bid types =>
              simp only [ContT.run_pure] at hbody
              have hwOk : WHNF.AllMVars (MVar.ClosedOrReachable ρ₁ root)
                  { head := { blockId := bid, index := assn.index }
                    type := types >>= (·.get? assn.index)
                    args := .mk assn.args (args :: t.es) } := by
                cases types with
                | none => exact ⟨fun _ hty ↦ by simp at hty, htsOk⟩
                | some ts =>
                  exact ⟨fun ty hty ↦
                    Types.AllMVars.get? ((Block.allMVars_vars_some _ bid ts).mp hbv) hty, htsOk⟩
              exact hk ρ₁ hext₁ _ n n₁ #[] cs₁' hwOk (by simpa using hbody) c' hc'
            | terms ts =>
              cases hget : ts.get? assn.index with
              | none => simp [hget, failSearch_run] at hbody
              | some headTerm =>
                simp only [hget] at hbody
                have hhtOk := Terms.AllMVars.get? ((Block.allMVars_terms _ ts).mp hbv) hget
                exact applyFuel_localized fuel (l := #[]) hhtOk
                  ((Block.allMVars_terms _ _).mpr htsOk)
                  (fun ρ₂ hext₂ ↦ hk ρ₂ (hext₁.trans hext₂))
                  (by simpa only [Array.empty_append] using hbody) c' hc'
      exact ⟨hm, hreach, .mk
        (fun ρ₁ cs₁ hext₁ hsome₁ hcont c' hc' ↦
          let ⟨h1, h2, _⟩ := hContOk ρ₁ cs₁ hext₁ hsome₁ hcont c' hc'; ⟨h1, h2⟩)
        (fun ρ₁ cs₁ hext₁ hsome₁ hcont c' hc' ↦
          (hContOk ρ₁ cs₁ hext₁ hsome₁ hcont c' hc').2.2)⟩
    | some assn =>
      rw [mvar_assignment_some hm] at hrun
      have hes : BlockList.AllMVars (MVar.ClosedOrReachable ρ root) (args :: t.es) :=
        (BlockList.allMVars_cons_iff _ args t.es).mpr ⟨hargs, ht.es_ok⟩
      have hargsM : ∀ x ∈ assn.args, MVar.ClosedOrReachable ρ root x :=
        fun x hx ↦ ht.mvar_ok.child hm hx
      have htsOk : (Terms.mk assn.args (args :: t.es)).AllMVars (MVar.ClosedOrReachable ρ root) :=
        (Terms.allMVars_mk_iff _ assn.args (args :: t.es)).mpr ⟨hargsM, hes⟩
      cases hblk : (args :: t.es)[assn.debruijn]? with
      | none => simp [hblk, failSearch_run] at hrun
      | some blk =>
        simp only [hblk] at hrun
        have hbv := BlockList.AllMVars.getElem? hes hblk
        cases blk with
        | vars bid types =>
          simp only [ContT.run_pure] at hrun
          have hwOk : WHNF.AllMVars (MVar.ClosedOrReachable ρ root)
              { head := { blockId := bid, index := assn.index }
                type := types >>= (·.get? assn.index)
                args := .mk assn.args (args :: t.es) } := by
            cases types with
            | none => exact ⟨fun _ hty ↦ by simp at hty, htsOk⟩
            | some ts =>
              exact ⟨fun ty hty ↦
                Types.AllMVars.get? ((Block.allMVars_vars_some _ bid ts).mp hbv) hty, htsOk⟩
          exact hk ρ (Env.Extends.refl ρ) _ n n' l cs hwOk hrun c hc
        | terms ts =>
          cases hget : ts.get? assn.index with
          | none => simp [hget, failSearch_run] at hrun
          | some headTerm =>
            simp only [hget] at hrun
            have hhtOk := Terms.AllMVars.get? ((Block.allMVars_terms _ ts).mp hbv) hget
            exact applyFuel_localized fuel hhtOk ((Block.allMVars_terms _ _).mpr htsOk) hk hrun c hc

private theorem eqFuel_localized_aux :
    ∀ (fuel : Nat) {root : MVar},
      (∀ {ρ : Env} {t1 t2 : Term} {n n' : Nat} {l cs : Array Constraint},
        t1.AllMVars (MVar.ClosedOrReachable ρ root) →
        t2.AllMVars (MVar.ClosedOrReachable ρ root) →
        termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l ++ cs) →
        ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
          Constraint.Localized root ρ c) ∧
      (∀ {ρ : Env} {w1 w2 : WHNF} {n n' : Nat} {l cs : Array Constraint},
        w1.AllMVars (MVar.ClosedOrReachable ρ root) →
        w2.AllMVars (MVar.ClosedOrReachable ρ root) →
        whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l ++ cs) →
        ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
          Constraint.Localized root ρ c)
  | 0, _ => ⟨fun _ _ h _ _ ↦ by simp [termEqFuel, failJudgment] at h,
             fun _ _ h _ _ ↦ by simp [whnfEqFuel, failJudgment] at h⟩
  | fuel + 1, root => by
    have ⟨ihT, ihW⟩ := eqFuel_localized_aux fuel (root := root)
    have hArgs : ∀ (a1 a2 : Terms) (i : Nat) {ρ : Env} {n n' : Nat} {l cs : Array Constraint},
        a1.AllMVars (MVar.ClosedOrReachable ρ root) →
        a2.AllMVars (MVar.ClosedOrReachable ρ root) →
        whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l ++ cs) →
        ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
          Constraint.Localized root ρ c := by
      intro a1 a2 i ρ
      suffices ∀ k (i : Nat), a1.size - i = k →
          ∀ {n n' : Nat} {l cs : Array Constraint},
            a1.AllMVars (MVar.ClosedOrReachable ρ root) →
            a2.AllMVars (MVar.ClosedOrReachable ρ root) →
            whnfEqArgs fuel a1 a2 i (n, l) ρ = some ((), n', l ++ cs) →
            ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
              Constraint.Localized root ρ c from
        @this (a1.size - i) i rfl
      intro k
      induction k with
      | zero =>
        intro i hi n n' l cs _ _ hrun c hc
        unfold whnfEqArgs at hrun
        have hnot : ¬(i < a1.size) := by omega
        simp only [hnot, ↓reduceDIte, pure_judgment_apply] at hrun
        injection hrun with hEq
        have hlEq : l ++ #[] = l ++ cs := by
          simpa using congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
        have hcs : #[] = cs := array_append_left_cancel hlEq
        rw [← hcs] at hc; simp at hc
      | succ k ihk =>
        intro i hi n n' l cs ha1 ha2 hrun c hc
        unfold whnfEqArgs at hrun
        have hlt : i < a1.size := by omega
        simp only [hlt, ↓reduceDIte] at hrun
        cases h1 : a1.get? i with
        | none => simp [h1, failJudgment_run] at hrun
        | some t1 =>
          cases h2 : a2.get? i with
          | none => simp [h1, h2, failJudgment_run] at hrun
          | some t2 =>
            simp only [h1, h2, seqRight_judgment_apply] at hrun
            cases ht : termEqFuel fuel t1 t2 (n, l) ρ with
            | none => simp [ht] at hrun
            | some r1 =>
              rcases r1 with ⟨⟨⟩, n1, l1⟩
              rw [ht] at hrun
              have ⟨_, cs1, hl1⟩ := termEqFuel_append ht
              have ⟨_, cs2, hl2⟩ := whnfEqArgs_append hrun
              subst hl1
              have hcsEq : cs = cs1 ++ cs2 := by
                have h := hl2
                rw [Array.append_assoc] at h
                exact array_append_left_cancel h
              subst hcsEq
              rcases Array.mem_append.mp hc with hc1 | hc2
              · exact ihT (ha1.get? h1) (ha2.get? h2) ht c hc1
              · exact ihk (i + 1) (by omega) ha1 ha2 (hl2 ▸ hrun) c hc2
    constructor
    · intro ρ t1 t2 n n' l cs ht1 ht2 hrun c hc
      rw [termEqFuel_succ_apply] at hrun
      exact applyFuel_localized (fuel + 1) ht1 (Block.allMVars_vars_none _ n)
        (fun ρ₁ hext₁ w1 m m' a cs₁ hw1 h1 c' hc' ↦
          applyFuel_localized (fuel + 1) (ht2.mono (fun _ h ↦ h.mono hext₁))
            (Block.allMVars_vars_none _ n)
            (fun ρ₂ hext₂ w2 m1 m2 b cs₂ hw2 h2 c'' hc'' ↦ by
              have hw1' : w1.AllMVars (MVar.ClosedOrReachable ρ₂ root) :=
                ⟨fun ty hty ↦ (hw1.type_ok ty hty).mono (fun _ h ↦ h.mono hext₂),
                 hw1.args_ok.mono (fun _ h ↦ h.mono hext₂)⟩
              exact ihW hw1' hw2 h2 c'' hc'') h1 c' hc') hrun c hc
    · intro ρ w1 w2 n n' l cs hw1 hw2 hrun c hc
      simp only [whnfEqFuel] at hrun
      by_cases hcond : (w1.head == w2.head && w1.args.size == w2.args.size) = true
      · simp only [hcond, ↓reduceIte] at hrun
        exact hArgs w1.args w2.args 0 hw1.args_ok hw2.args_ok hrun c hc
      · simp [hcond, failJudgment_run] at hrun

/-- Locality of constraints emitted by `termEqFuel`. -/
theorem termEqFuel_localized {fuel : Nat} {root : MVar} {ρ : Env} {t1 t2 : Term}
    {n n' : Nat} {l cs : Array Constraint}
    (ht1 : t1.AllMVars (MVar.ClosedOrReachable ρ root))
    (ht2 : t2.AllMVars (MVar.ClosedOrReachable ρ root))
    (hrun : termEqFuel fuel t1 t2 (n, l) ρ = some ((), n', l ++ cs)) :
    ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
      Constraint.Localized root ρ c :=
  (eqFuel_localized_aux fuel).1 ht1 ht2 hrun

/-- Locality of constraints emitted by `whnfEqFuel`. -/
theorem whnfEqFuel_localized {fuel : Nat} {root : MVar} {ρ : Env} {w1 w2 : WHNF}
    {n n' : Nat} {l cs : Array Constraint}
    (hw1 : w1.AllMVars (MVar.ClosedOrReachable ρ root))
    (hw2 : w2.AllMVars (MVar.ClosedOrReachable ρ root))
    (hrun : whnfEqFuel fuel w1 w2 (n, l) ρ = some ((), n', l ++ cs)) :
    ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
      Constraint.Localized root ρ c :=
  (eqFuel_localized_aux fuel).2 hw1 hw2 hrun

/-- Locality of constraints emitted by `checkFuel`. -/
theorem checkFuel_localized :
    ∀ (fuel : Nat) {root : MVar} {ρ : Env} {t : Term} {ty : Typ}
      {n n' : Nat} {l cs : Array Constraint},
      t.AllMVars (MVar.ClosedOrReachable ρ root) →
      ty.AllMVars (MVar.ClosedOrReachable ρ root) →
      checkFuel fuel t ty (n, l) ρ = some ((), n', l ++ cs) →
      ∀ c ∈ cs, Env.lookup ρ c.stuck = none ∧ MVar.Reachable ρ root c.stuck ∧
        Constraint.Localized root ρ c
  | 0, _, _, _, _, _, _, _, _, _, _, hrun, _, _ => by
    simp [checkFuel, failJudgment] at hrun
  | fuel + 1, root, ρ, t, ty, n, n', l, cs, ht, hty, hrun, c, hc => by
    have hArgs : ∀ (args : Terms) (inputs : Types) (i : Nat) {ρ₁ : Env}
        {m m' : Nat} {a cs₁ : Array Constraint},
        args.AllMVars (MVar.ClosedOrReachable ρ₁ root) →
        inputs.AllMVars (MVar.ClosedOrReachable ρ₁ root) →
        checkArgs fuel args inputs i (m, a) ρ₁ = some ((), m', a ++ cs₁) →
        ∀ c' ∈ cs₁, Env.lookup ρ₁ c'.stuck = none ∧ MVar.Reachable ρ₁ root c'.stuck ∧
          Constraint.Localized root ρ₁ c' := by
      intro args inputs i ρ₁
      suffices ∀ k (i : Nat), args.size - i = k →
          ∀ {m m' : Nat} {a cs₁ : Array Constraint},
            args.AllMVars (MVar.ClosedOrReachable ρ₁ root) →
            inputs.AllMVars (MVar.ClosedOrReachable ρ₁ root) →
            checkArgs fuel args inputs i (m, a) ρ₁ = some ((), m', a ++ cs₁) →
            ∀ c' ∈ cs₁, Env.lookup ρ₁ c'.stuck = none ∧ MVar.Reachable ρ₁ root c'.stuck ∧
              Constraint.Localized root ρ₁ c' from
        @this (args.size - i) i rfl
      intro k
      induction k with
      | zero =>
        intro i hi m m' a cs₁ _ _ hr c' hc'
        unfold checkArgs at hr
        have hnot : ¬(i < args.size) := by omega
        simp only [hnot, ↓reduceDIte, pure_judgment_apply] at hr
        injection hr with hEq
        have haEq : a ++ #[] = a ++ cs₁ := by
          simpa using congrArg (fun x : Unit × Nat × Array Constraint ↦ x.2.2) hEq
        have hcs : #[] = cs₁ := array_append_left_cancel haEq
        rw [← hcs] at hc'; simp at hc'
      | succ k ihk =>
        intro i hi m m' a cs₁ haOk hiOk hr c' hc'
        unfold checkArgs at hr
        have hlt : i < args.size := by omega
        simp only [hlt, ↓reduceDIte] at hr
        cases hga : args.get? i with
        | none => simp [hga, failJudgment_run] at hr
        | some arg =>
          cases hgi : inputs.get? i with
          | none => simp [hga, hgi, failJudgment_run] at hr
          | some inp =>
            simp only [hga, hgi, seqRight_judgment_apply] at hr
            cases hck : checkFuel fuel arg inp (m, a) ρ₁ with
            | none => simp [hck] at hr
            | some r1 =>
              rcases r1 with ⟨⟨⟩, m1, a1⟩
              rw [hck] at hr
              have ⟨_, csA, ha1⟩ := checkFuel_append fuel hck
              have ⟨_, csB, ha2⟩ := checkArgs_append hr
              subst ha1
              have hcsEq : cs₁ = csA ++ csB := by
                have h := ha2
                rw [Array.append_assoc] at h
                exact array_append_left_cancel h
              subst hcsEq
              rcases Array.mem_append.mp hc' with hcA | hcB
              · exact checkFuel_localized fuel (haOk.get? hga) (hiOk.get? hgi) hck c' hcA
              · exact ihk (i + 1) (by omega) haOk hiOk (ha2 ▸ hr) c' hcB
    rw [checkFuel_succ_apply] at hrun
    have hvarsOk : (Block.vars n (some (ty.inputs (.vars n none)))).AllMVars
        (MVar.ClosedOrReachable ρ root) :=
      (Block.allMVars_vars_some _ n _).mpr (hty.inputs (Block.allMVars_vars_none _ n))
    exact applyFuel_localized (fuel + 1) ht hvarsOk
      (fun ρ₁ hext₁ w m m' a cs₁ hw h1 c' hc' ↦ by
        dsimp only at h1
        cases hwt : w.type with
        | none => rw [hwt] at h1; cases h1
        | some hty0 =>
          rw [hwt] at h1
          dsimp only at h1
          by_cases hsz : w.args.size = hty0.mvar.inputs.size
          · simp only [Typ.inputs_size, hsz, ↓reduceIte] at h1
            cases hca : checkArgs fuel w.args (hty0.inputs (.terms w.args)) 0 (m, a) ρ₁ with
            | none => rw [hca] at h1; cases h1
            | some r1 =>
              rcases r1 with ⟨⟨⟩, m1, a1⟩
              rw [hca] at h1
              have ⟨_, csA, ha1⟩ := checkArgs_append hca
              have ⟨_, csB, ha2⟩ := applyFuel_append (fuel + 1) (fun w1 m2 m3 b b' h2 ↦
                applyFuel_append (fuel + 1) (fun w2 m4 m5 d d' h3 ↦ whnfEqFuel_append h3) h2) h1
              subst ha1
              have hcsEq : cs₁ = csA ++ csB := by
                have h := ha2
                rw [Array.append_assoc] at h
                exact array_append_left_cancel h
              subst hcsEq
              have hhty0Ok : hty0.AllMVars (MVar.ClosedOrReachable ρ₁ root) := hw.type_ok hty0 hwt
              have hinpOk : (hty0.inputs (.terms w.args)).AllMVars
                  (MVar.ClosedOrReachable ρ₁ root) :=
                hhty0Ok.inputs ((Block.allMVars_terms _ w.args).mpr hw.args_ok)
              rcases Array.mem_append.mp hc' with hcA | hcB
              · exact hArgs w.args (hty0.inputs (.terms w.args)) 0 hw.args_ok hinpOk hca c' hcA
              · have hty₁ := hty.mono (fun _ h ↦ h.mono hext₁)
                have hvars₁ : (Block.vars n (some (ty.inputs (.vars n none)))).AllMVars
                    (MVar.ClosedOrReachable ρ₁ root) :=
                  (Block.allMVars_vars_some _ n _).mpr (hty₁.inputs (Block.allMVars_vars_none _ n))
                exact applyFuel_localized (fuel + 1) hhty0Ok.output
                  ((Block.allMVars_terms _ w.args).mpr hw.args_ok)
                  (fun ρ₂ hext₂ w1 m2 m3 b cs₂ hw1 h2 c'' hc'' ↦
                    applyFuel_localized (fuel + 1) (hty₁.mono (fun _ h ↦ h.mono hext₂)).output
                      (hvars₁.mono (fun _ h ↦ h.mono hext₂))
                      (fun ρ₃ hext₃ w2 m4 m5 d cs₃ hw2 h3 c''' hc''' ↦ by
                        have hw1' : w1.AllMVars (MVar.ClosedOrReachable ρ₃ root) :=
                          ⟨fun ty' hty' ↦ (hw1.type_ok ty' hty').mono (fun _ h ↦ h.mono hext₃),
                           hw1.args_ok.mono (fun _ h ↦ h.mono hext₃)⟩
                        exact whnfEqFuel_localized hw1' hw2 h3 c''' hc''') h2 c'' hc'')
                  (ha2 ▸ h1) c' hcB
          · simp only [Typ.inputs_size, hsz, ↓reduceIte] at h1; cases h1) hrun c hc

end Papers.arxiv_2603_01463

end
