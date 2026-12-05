module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Schulz, "Parallel Communicating Finite
   Automata: The Non-Forgetting Model", arXiv:2606.26684, https://arxiv.org/abs/2606.26684, DOI:
   https://doi.org/10.4204/EPTCS.446.6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_26684.WitnessLrccDefs

import Mathlib.Tactic.FinCases

/-!
# Theorem 7 Positive Part: `L_rcc ∈ ℒ(DRPCFA(k))` for `k ≥ 3`

Formalization of the sharp membership half of Theorem 7 (`main.tex:547-554`) of Jana Schulz,
*"Parallel Communicating Finite Automata: The Non-Forgetting Model"* (`arXiv:2606.26684`):
for every `k ≥ 3`, `L_rcc ∈ ℒ(DRPCFA(k))` (and hence `L_rcc ∈ ℒ(k-DFA)` and
`L_rcc ∈ ℒ(nfDRPCFA(k))`). The counterexamples for `k = 1, 2` are proved in `LowerBounds.lean`.

## Main results

* `drpcfaLrcc_language`: `drpcfaLrcc.language true = langLrcc`.
* `lrcc_mem_drpcfa`, `lrcc_mem_kDFA`, `lrcc_mem_nfDRPCFA`: for all `k ≥ 3`,
  `L_rcc ∈ ℒ(DRPCFA(k))`, `L_rcc ∈ ℒ(k-DFA)`, and `L_rcc ∈ ℒ(nfDRPCFA(k))`.
-/

public section

namespace Papers.arxiv_2606_26684

section Theorem7Positive

/-- Explicit Phase-1 runner for `A_2` on formatted words. -/
private def a2LrccStep (st : LrccState) (t : List Sym5) : Option (LrccState × List Sym5) :=
  match st with
  | .s1P1U =>
    match headSym t with
    | .sym .a | .sym .b => some (.s1P1U, advanceTape t .right)
    | .sym .hash => some (.s2C, advanceTape t .right)
    | _ => none
  | .s2C =>
    match headSym t with
    | .sym .c => some (.s2C, advanceTape t .right)
    | .sym .a | .sym .b => some (.s2V, advanceTape t .right)
    | .sym .dollar => some (.s2Wait, advanceTape t .right)
    | _ => none
  | .s2V =>
    match headSym t with
    | .sym .a | .sym .b => some (.s2V, advanceTape t .right)
    | .sym .dollar => some (.s2Wait, advanceTape t .right)
    | _ => none
  | .s2Wait => some (.s2Wait, t)
  | _ => none

private theorem a2LrccStep_to_δ {s2 t2 s2' t2'}
    (h : a2LrccStep s2 t2 = some (s2', t2')) :
    (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 .eps ∧ t2' = t2) ∨
    (PCFAState.state s2' ∈ drpcfaLrcc.δ lrccIdx2 s2 (.sym (headSym t2)) ∧
      t2' = advanceTape t2 .right) := by
  cases s2 with
  | s2Wait =>
    simp only [a2LrccStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; left; exact ⟨rfl, rfl⟩
  | s1P1U | s2C | s2V =>
    right
    cases hhd : headSym t2 with
    | eoi => simp [a2LrccStep, hhd] at h
    | sym sym =>
      dsimp only [a2LrccStep] at h
      rw [hhd] at h
      cases sym <;> simp only at h <;> try contradiction
      all_goals
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
  | _ => simp [a2LrccStep] at h

private def a2LrccIter : ℕ → LrccState × List Sym5 → Option (LrccState × List Sym5)
  | 0, p => some p
  | n + 1, p => (a2LrccStep p.1 p.2).bind (a2LrccIter n)

private theorem a2LrccIter_add (m n : ℕ) (p : LrccState × List Sym5) :
    a2LrccIter (m + n) p = (a2LrccIter m p).bind (a2LrccIter n) := by
  induction m generalizing p with
  | zero => simp [a2LrccIter]
  | succ m ih =>
    simp only [Nat.succ_add, a2LrccIter]
    cases h : a2LrccStep p.1 p.2 with
    | none => rfl
    | some q => simp [ih]

private theorem a2LrccIter_wait (n : ℕ) (t : List Sym5) :
    a2LrccIter n (.s2Wait, t) = some (.s2Wait, t) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [a2LrccIter, a2LrccStep] using ih

private theorem a2LrccIter_scanAB {st : LrccState} (hst : st = .s1P1U ∨ st = .s2V)
    {u r : List Sym5} (hu : IsABWord u) :
    a2LrccIter u.length (st, u ++ r) = some (st, r) := by
  induction u with
  | nil => rfl
  | cons s t ih =>
    rcases isABWord_cons.1 hu with ⟨hs, ht⟩
    rcases hs with rfl | rfl
    · simp only [List.length_cons, List.cons_append]
      rw [a2LrccIter]
      have h1 : a2LrccStep st (.a :: (t ++ r)) = some (st, t ++ r) := by
        rcases hst with rfl | rfl <;> rfl
      rw [h1, Option.bind_some]; exact ih ht
    · simp only [List.length_cons, List.cons_append]
      rw [a2LrccIter]
      have h1 : a2LrccStep st (.b :: (t ++ r)) = some (st, t ++ r) := by
        rcases hst with rfl | rfl <;> rfl
      rw [h1, Option.bind_some]; exact ih ht

private theorem a2LrccIter_scanC (x : ℕ) (r : List Sym5) :
    a2LrccIter x (.s2C, List.replicate x .c ++ r) = some (.s2C, r) := by
  induction x with
  | zero => rfl
  | succ x ih =>
    simp [a2LrccIter, List.replicate_succ, a2LrccStep, ih]

private theorem a2LrccIter_wordLrccGen {u v v' u' : List Sym5} {x y : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) :
    let w := wordLrccGen u v x v' y u'
    let tail2 := v' ++ List.replicate y .c ++ [.hash] ++ u'
    let t2 := u.length + 1 + x + v.length + 1
    (∀ n, t2 ≤ n → a2LrccIter n (.s1P1U, w) = some (.s2Wait, tail2)) ∧
    (∀ n, (a2LrccIter n (.s1P1U, w)).isSome) := by
  intro w tail2 t2
  have hw : w = u ++ (.hash :: (List.replicate x .c ++ (v ++ (.dollar :: tail2)))) := by
    simp [w, tail2, wordLrccGen_eq_append_u, List.append_assoc]
  have h1 : a2LrccIter (u.length + 1) (.s1P1U, w) =
      some (.s2C, List.replicate x .c ++ (v ++ (.dollar :: tail2))) := by
    rw [hw, a2LrccIter_add, a2LrccIter_scanAB (Or.inl rfl) hu]
    simp [a2LrccIter, a2LrccStep]
  have h2 : a2LrccIter (u.length + 1 + x) (.s1P1U, w) = some (.s2C, v ++ (.dollar :: tail2)) := by
    rw [a2LrccIter_add, h1, Option.bind_some, a2LrccIter_scanC]
  have ht2 : a2LrccIter t2 (.s1P1U, w) = some (.s2Wait, tail2) := by
    dsimp only [t2]
    rw [show u.length + 1 + x + v.length + 1 = (u.length + 1 + x) + (v.length + 1) by omega,
      a2LrccIter_add, h2, Option.bind_some]
    cases hvc : v with
    | nil => simp [a2LrccIter, a2LrccStep]
    | cons sv tv =>
      rcases isABWord_cons.1 (hvc ▸ hv) with ⟨hsv, htv⟩
      rw [show (sv :: tv).length + 1 = 1 + (tv.length + 1) by simp; omega, a2LrccIter_add]
      have hfirst : a2LrccIter 1 (.s2C, (sv :: tv) ++ .dollar :: tail2) =
          some (.s2V, tv ++ .dollar :: tail2) := by
        rcases hsv with rfl | rfl <;> rfl
      rw [hfirst, Option.bind_some, a2LrccIter_add, a2LrccIter_scanAB (Or.inr rfl) htv]
      simp [a2LrccIter, a2LrccStep]
  have hge : ∀ n, t2 ≤ n → a2LrccIter n (.s1P1U, w) = some (.s2Wait, tail2) := by
    intro n hn
    rw [show n = t2 + (n - t2) by omega, a2LrccIter_add, ht2, Option.bind_some, a2LrccIter_wait]
  refine ⟨hge, fun n => ?_⟩
  by_cases hn : t2 ≤ n
  · rw [hge n hn]; rfl
  · have hsp : a2LrccIter t2 (.s1P1U, w) =
        (a2LrccIter n (.s1P1U, w)).bind (a2LrccIter (t2 - n)) := by
      rw [← a2LrccIter_add, Nat.add_sub_of_le (by omega)]
    rw [ht2] at hsp
    cases hp : a2LrccIter n (.s1P1U, w) with
    | none => simp [hp] at hsp
    | some _ => rfl

/-- Phase 1a: advance `A_1` to the second `#` (state `.s1Hash2`, tape `u'`) while `A_2` reaches
`(.s2Wait, tail2)`. -/
private theorem drpcfaLrcc_phase1_reach_hash2 {u v v' u' : List Sym5} {x y : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hv' : IsABWord v') :
    let w := wordLrccGen u v x v' y u'
    let tail2 := v' ++ List.replicate y .c ++ [.hash] ++ u'
    Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg (.s0Sym (headSym w)) .s1Hash2 .s2Wait (advanceTape w .right) u' tail2) := by
  intro w tail2
  let t2 := u.length + 1 + x + v.length + 1
  rcases a2LrccIter_wordLrccGen (y := y) (v' := v') (u' := u') hu hv with ⟨h2_ge, h2_def⟩
  have hinit : drpcfaLrcc.initConfig w = mkLrccCfg .s0Init .s1Init .s2Init w w w := by
    apply PCFAConfig.ext <;> funext i <;> fin_cases i <;> rfl
  have hst1 : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg (.s0Sym (headSym w)) .s1Init .s1P1U (advanceTape w .right) w w) := by
    rw [hinit]
    exact drpcfaLrcc_macro_q21 (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
  rcases Option.isSome_iff_exists.1 (h2_def 1) with ⟨⟨s2_1, t2_1⟩, h2_1⟩
  have hs2_1 : a2LrccStep .s1P1U w = some (s2_1, t2_1) := by simpa [a2LrccIter] using h2_1
  have hst2 : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg (.s0Sym (headSym w)) .s1P1U s2_1 (advanceTape w .right) w t2_1) :=
    hst1.tail (drpcfaLrcc_step_innate (Or.inl ⟨rfl, rfl⟩)
      (Or.inl ⟨rfl, rfl⟩) (a2LrccStep_to_δ hs2_1))
  have hscan1_ab : ∀ (st : LrccState), (st = .s1P1U ∨ st = .s1P1V ∨ st = .s1P1V2) →
      ∀ (p r : List Sym5) (n : ℕ) (s2 : LrccState) (t2p : List Sym5),
        IsABWord p → a2LrccIter n (.s1P1U, w) = some (s2, t2p) →
        ∃ s2' t2', a2LrccIter (n + p.length) (.s1P1U, w) = some (s2', t2') ∧
          Relation.ReflTransGen (drpcfaLrcc.Step true)
            (mkLrccCfg (.s0Sym (headSym w)) st s2 (advanceTape w .right) (p ++ r) t2p)
            (mkLrccCfg (.s0Sym (headSym w)) st s2' (advanceTape w .right) r t2') := by
    intro st hst p
    induction p with
    | nil => intro r n s2 t2p _ h2n; exact ⟨s2, t2p, h2n, .refl⟩
    | cons sym rest ih =>
      intro r n s2 t2p hp h2n
      rcases Option.isSome_iff_exists.1 (h2_def (n + 1)) with ⟨⟨s2m, t2m⟩, h2m⟩
      have hstep2 : a2LrccStep s2 t2p = some (s2m, t2m) := by
        rw [a2LrccIter_add n 1, h2n, Option.bind_some] at h2m
        simpa [a2LrccIter] using h2m
      rcases isABWord_cons.1 hp with ⟨hsym, hrest⟩
      have h1δ : PCFAState.state st ∈ drpcfaLrcc.δ lrccIdx1 st
          (.sym (headSym ((sym :: rest) ++ r))) := by
        rcases hsym with rfl | rfl <;> rcases hst with rfl | rfl | rfl <;> rfl
      have hs := drpcfaLrcc_step_innate (s0 := .s0Sym (headSym w)) (s0' := .s0Sym (headSym w))
        (t0 := advanceTape w .right) (t0' := advanceTape w .right)
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h1δ, rfl⟩) (a2LrccStep_to_δ hstep2)
      rcases ih r (n + 1) s2m t2m hrest h2m with ⟨s2', t2', h2', hr'⟩
      exact ⟨s2', t2', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2',
        .head hs hr'⟩
  have hscan1_c : ∀ (st : LrccState), (st = .s1P1C ∨ st = .s1P1C2) →
      ∀ (k : ℕ) (r : List Sym5) (n : ℕ) (s2 : LrccState) (t2p : List Sym5),
        a2LrccIter n (.s1P1U, w) = some (s2, t2p) →
        ∃ s2' t2', a2LrccIter (n + k) (.s1P1U, w) = some (s2', t2') ∧
          Relation.ReflTransGen (drpcfaLrcc.Step true)
            (mkLrccCfg (.s0Sym (headSym w)) st s2 (advanceTape w .right)
              (List.replicate k .c ++ r) t2p)
            (mkLrccCfg (.s0Sym (headSym w)) st s2' (advanceTape w .right) r t2') := by
    intro st hst k
    induction k with
    | zero => intro r n s2 t2p h2n; exact ⟨s2, t2p, h2n, .refl⟩
    | succ k ih =>
      intro r n s2 t2p h2n
      rcases Option.isSome_iff_exists.1 (h2_def (n + 1)) with ⟨⟨s2m, t2m⟩, h2m⟩
      have hstep2 : a2LrccStep s2 t2p = some (s2m, t2m) := by
        rw [a2LrccIter_add n 1, h2n, Option.bind_some] at h2m
        simpa [a2LrccIter] using h2m
      have h1δ : PCFAState.state st ∈ drpcfaLrcc.δ lrccIdx1 st
          (.sym (headSym (List.replicate (k + 1) .c ++ r))) := by
        rcases hst with rfl | rfl <;>
          (simp only [List.replicate_succ, List.cons_append]; rfl)
      have h1t : List.replicate k .c ++ r =
          advanceTape (List.replicate (k + 1) .c ++ r) .right := by
        simp [List.replicate_succ, List.cons_append]
      have hs := drpcfaLrcc_step_innate (s0 := .s0Sym (headSym w)) (s0' := .s0Sym (headSym w))
        (t0 := advanceTape w .right) (t0' := advanceTape w .right)
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨h1δ, h1t⟩) (a2LrccStep_to_δ hstep2)
      rcases ih r (n + 1) s2m t2m h2m with ⟨s2', t2', h2', hr'⟩
      exact ⟨s2', t2', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2',
        .head hs hr'⟩
  have h1step : ∀ (st st' : LrccState) (t1 t1' : List Sym5) (n : ℕ) (s2 : LrccState)
      (t2p : List Sym5),
      PCFAState.state st' ∈ drpcfaLrcc.δ lrccIdx1 st (.sym (headSym t1)) →
      t1' = advanceTape t1 .right →
      a2LrccIter n (.s1P1U, w) = some (s2, t2p) →
      ∃ s2' t2', a2LrccIter (n + 1) (.s1P1U, w) = some (s2', t2') ∧
        drpcfaLrcc.Step true
          (mkLrccCfg (.s0Sym (headSym w)) st s2 (advanceTape w .right) t1 t2p)
          (mkLrccCfg (.s0Sym (headSym w)) st' s2' (advanceTape w .right) t1' t2') := by
    intro st st' t1 t1' n s2 t2p h1δ ht1' h2n
    rcases Option.isSome_iff_exists.1 (h2_def (n + 1)) with ⟨⟨s2', t2'⟩, h2'⟩
    have hstep2 : a2LrccStep s2 t2p = some (s2', t2') := by
      rw [a2LrccIter_add n 1, h2n, Option.bind_some] at h2'
      simpa [a2LrccIter] using h2'
    exact ⟨s2', t2', h2', drpcfaLrcc_step_innate (Or.inl ⟨rfl, rfl⟩)
      (Or.inr ⟨h1δ, ht1'⟩) (a2LrccStep_to_δ hstep2)⟩
  let rHash2 : List Sym5 := .hash :: u'
  let rC2 : List Sym5 := List.replicate y .c ++ rHash2
  let rV2 : List Sym5 := v' ++ rC2
  let rDol : List Sym5 := .dollar :: rV2
  let rV1 : List Sym5 := v ++ rDol
  let rC1 : List Sym5 := List.replicate x .c ++ rV1
  let rHash1 : List Sym5 := .hash :: rC1
  have hw_eq : w = u ++ rHash1 := by
    simp [w, rHash1, rC1, rV1, rDol, rV2, rC2, rHash2, wordLrccGen_eq_append_u]
  rcases hscan1_ab .s1P1U (Or.inl rfl) u rHash1 1 s2_1 t2_1 hu h2_1 with ⟨s2a, t2a, h2a, hra⟩
  rcases h1step .s1P1U .s1P1C rHash1 rC1 _ s2a t2a rfl rfl h2a with ⟨s2b, t2b, h2b, hrb⟩
  rcases hscan1_c .s1P1C (Or.inl rfl) x rV1 _ s2b t2b h2b with ⟨s2c, t2c, h2c, hrc⟩
  have htoV2 : ∃ s2d t2d,
      a2LrccIter (1 + u.length + 1 + x + v.length + 1) (.s1P1U, w) = some (s2d, t2d) ∧
      Relation.ReflTransGen (drpcfaLrcc.Step true)
        (mkLrccCfg (.s0Sym (headSym w)) .s1P1C s2c (advanceTape w .right) rV1 t2c)
        (mkLrccCfg (.s0Sym (headSym w)) .s1P1V2 s2d (advanceTape w .right) rV2 t2d) := by
    cases hvc : v with
    | nil =>
      rcases h1step .s1P1C .s1P1V2 rDol rV2 _ s2c t2c rfl rfl h2c with ⟨s2d, t2d, h2d, hrd⟩
      exact ⟨s2d, t2d, by simpa [hvc] using h2d,
        by simpa [rV1, hvc] using Relation.ReflTransGen.head hrd .refl⟩
    | cons sv tv =>
      rcases isABWord_cons.1 (hvc ▸ hv) with ⟨hsv, htv⟩
      have h1v : PCFAState.state .s1P1V ∈ drpcfaLrcc.δ lrccIdx1 .s1P1C
          (.sym (headSym ((sv :: tv) ++ rDol))) := by
        rcases hsv with rfl | rfl <;> rfl
      rcases h1step .s1P1C .s1P1V ((sv :: tv) ++ rDol) (tv ++ rDol) _ s2c t2c h1v rfl h2c with
        ⟨s2v0, t2v0, h2v0, hrv0⟩
      rcases hscan1_ab .s1P1V (Or.inr (Or.inl rfl)) tv rDol _ s2v0 t2v0 htv h2v0 with
        ⟨s2v1, t2v1, h2v1, hrv1⟩
      rcases h1step .s1P1V .s1P1V2 rDol rV2 _ s2v1 t2v1 rfl rfl h2v1 with ⟨s2d, t2d, h2d, hrd⟩
      exact ⟨s2d, t2d, by simpa [hvc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2d,
        by simpa [rV1, hvc] using (Relation.ReflTransGen.head hrv0 hrv1).tail hrd⟩
  rcases htoV2 with ⟨s2d, t2d, h2d, hrd⟩
  rcases hscan1_ab .s1P1V2 (Or.inr (Or.inr rfl)) v' rC2 _ s2d t2d hv' h2d with
    ⟨s2e, t2e, h2e, hre⟩
  have htoHash2 : ∃ nH s2h t2h, t2 ≤ nH ∧
      a2LrccIter nH (.s1P1U, w) = some (s2h, t2h) ∧
      Relation.ReflTransGen (drpcfaLrcc.Step true)
        (mkLrccCfg (.s0Sym (headSym w)) .s1P1V2 s2e (advanceTape w .right) rC2 t2e)
        (mkLrccCfg (.s0Sym (headSym w)) .s1Hash2 s2h (advanceTape w .right) u' t2h) := by
    cases hy : y with
    | zero =>
      rcases h1step .s1P1V2 .s1Hash2 rHash2 u' _ s2e t2e rfl rfl h2e with ⟨s2h, t2h, h2h, hrh⟩
      exact ⟨_, s2h, t2h, by dsimp only [t2]; omega, h2h,
        by simpa [rC2, hy] using Relation.ReflTransGen.head hrh .refl⟩
    | succ y' =>
      rcases h1step .s1P1V2 .s1P1C2 (List.replicate (y' + 1) .c ++ rHash2)
          (List.replicate y' .c ++ rHash2) _ s2e t2e
          (by simp only [List.replicate_succ, List.cons_append]; rfl)
          (by simp [List.replicate_succ, List.cons_append]) h2e with
        ⟨s2c1, t2c1, h2c1, hrc1⟩
      rcases hscan1_c .s1P1C2 (Or.inr rfl) y' rHash2 _ s2c1 t2c1 h2c1 with
        ⟨s2c2, t2c2, h2c2, hrc2⟩
      rcases h1step .s1P1C2 .s1Hash2 rHash2 u' _ s2c2 t2c2 rfl rfl h2c2 with ⟨s2h, t2h, h2h, hrh⟩
      exact ⟨_, s2h, t2h, by dsimp only [t2]; omega, h2h,
        by simpa [rC2, hy] using (Relation.ReflTransGen.head hrc1 hrc2).tail hrh⟩
  rcases htoHash2 with ⟨nH, s2h, t2h, hge, h2h, hrh⟩
  rw [h2_ge nH hge] at h2h
  rcases Prod.mk.inj (Option.some.inj h2h) with ⟨rfl, rfl⟩
  have hst2' : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg (.s0Sym (headSym w)) .s1P1U s2_1 (advanceTape w .right) (u ++ rHash1) t2_1) := by
    simpa [← hw_eq] using hst2
  exact (((((hst2'.trans hra).tail hrb).trans hrc).trans hrd).trans hre).trans hrh

/-- Phase 1b: compare `u₁` (carried by `A_0`) against `u₂` (carried by `A_1`). -/
private theorem drpcfaLrcc_phase1_cmp_u {w afterHash1 tail2 : List Sym5}
    (u1 u2 : List Sym5) (hu1 : IsABWord u1) (hu2 : IsABWord u2)
    (hrn : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg .s0Init (.s0Sym (headSym (u1 ++ (.hash :: afterHash1)))) .s2Wait
        (advanceTape (u1 ++ (.hash :: afterHash1)) .right) u2 tail2)) :
    (u1 ≠ u2 → ¬ drpcfaLrcc.Accepts true w) ∧
    (u1 = u2 → Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg .s0Init (.s0Sym (.sym .hash)) .s2Wait afterHash1 [] tail2)) := by
  induction u1 generalizing u2 with
  | nil =>
    cases u2 with
    | nil =>
      exact ⟨fun h => False.elim (h rfl), fun _ => by simpa using hrn⟩
    | cons s2 t2 =>
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      simp only [List.nil_append, headSym_cons, advanceTape_cons_right] at hrn
      have hh := drpcfaLrcc_halt_a1 (s0 := .s0Init) (s1 := .s0Sym (.sym .hash)) (s2 := .s2Wait)
        (t0 := afterHash1) (t1 := s2 :: t2) (t2 := tail2) (fun h => by cases h) rfl
        (by rcases (isABWord_cons.1 hu2).1 with rfl | rfl <;> rfl)
      rw [PCFA.accepts_iff_of_reach_halt drpcfaLrcc_isDeterministic true hrn hh.1]
      exact hh.2
  | cons s1 t1 ih =>
    rcases isABWord_cons.1 hu1 with ⟨hs1, ht1⟩
    simp only [List.cons_append, headSym_cons, advanceTape_cons_right] at hrn
    cases u2 with
    | nil =>
      refine ⟨fun _ => ?_, fun h => by cases h⟩
      have hh := drpcfaLrcc_halt_a1 (s0 := .s0Init) (s1 := .s0Sym (.sym s1)) (s2 := .s2Wait)
        (t0 := t1 ++ .hash :: afterHash1) (t1 := []) (t2 := tail2) (fun h => by cases h)
        (by rcases hs1 with rfl | rfl <;> rfl)
        (by rcases hs1 with rfl | rfl <;> rfl)
      rw [PCFA.accepts_iff_of_reach_halt drpcfaLrcc_isDeterministic true hrn hh.1]
      exact hh.2
    | cons s2 t2 =>
      rcases isABWord_cons.1 hu2 with ⟨hs2, ht2⟩
      by_cases heq : s1 = s2
      · subst heq
        have h1q : lrccQ10 ∈ drpcfaLrcc.δ lrccIdx1 (.s0Sym (.sym s1))
            (.sym (headSym (s1 :: t2))) := by
          rcases hs1 with rfl | rfl <;> rfl
        have hrn' : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
            (mkLrccCfg .s0Init (.s0Sym (headSym (t1 ++ .hash :: afterHash1))) .s2Wait
              (advanceTape (t1 ++ .hash :: afterHash1) .right) t2 tail2) :=
          hrn.trans (drpcfaLrcc_macro_q10 (Or.inr ⟨rfl, rfl⟩)
            (Or.inr ⟨h1q, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        rcases ih t2 ht1 ht2 hrn' with ⟨hne_ih, heq_ih⟩
        exact ⟨fun hne => hne_ih (fun ht => hne (congrArg _ ht)),
          fun heq' => heq_ih (List.cons.inj heq').2⟩
      · refine ⟨fun _ => ?_, fun h => False.elim (heq (List.cons.inj h).1)⟩
        have h1e : drpcfaLrcc.δ lrccIdx1 (.s0Sym (.sym s1))
            (.sym (headSym (s2 :: t2))) = ∅ := by
          rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl
          · exact False.elim (heq rfl)
          · rfl
          · rfl
          · exact False.elim (heq rfl)
        have hh := drpcfaLrcc_halt_a1 (s0 := .s0Init) (s1 := .s0Sym (.sym s1)) (s2 := .s2Wait)
          (t0 := t1 ++ .hash :: afterHash1) (t1 := s2 :: t2) (t2 := tail2) (fun h => by cases h)
          (by rcases hs1 with rfl | rfl <;> rfl) h1e
        rw [PCFA.accepts_iff_of_reach_halt drpcfaLrcc_isDeterministic true hrn hh.1]
        exact hh.2

private theorem drpcfaLrcc_a1_idle {s1 : LrccState} (hs1 : s1 = .s1P1U ∨ s1 = .s1Idle) :
    PCFAState.state .s1Idle ∈ drpcfaLrcc.δ lrccIdx1 s1 (.sym (headSym ([] : List Sym5))) := by
  rcases hs1 with rfl | rfl <;> rfl

/-- Phase 2b: compare `v₁` (carried by `A_0`) against `v₂` (carried by `A_2`), halting accepting
iff `v₁ = v₂`. -/
private theorem drpcfaLrcc_phase2_cmp_v {w u tail2 : List Sym5} {y : ℕ}
    (v1 v2 : List Sym5) (s1 : LrccState) (hv1 : IsABWord v1) (hv2 : IsABWord v2)
    (hs1 : s1 = .s1P1U ∨ s1 = .s1Idle)
    (hrn : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg .s0Init s1 (.s0Sym (headSym (v1 ++ (.dollar :: tail2))))
        (advanceTape (v1 ++ (.dollar :: tail2)) .right) []
        (v2 ++ (List.replicate y .c ++ [.hash] ++ u)))) :
    drpcfaLrcc.Accepts true w ↔ v1 = v2 := by
  let afterV2 := List.replicate y .c ++ [.hash] ++ u
  induction v1 generalizing v2 s1 with
  | nil =>
    simp only [List.nil_append, headSym_cons, advanceTape_cons_right] at hrn
    cases v2 with
    | nil =>
      simp only [List.nil_append, iff_true] at hrn ⊢
      have h2acc : PCFAState.state .s2Accept ∈ drpcfaLrcc.δ lrccIdx2
          (.s0Sym (.sym .dollar)) (.sym (headSym afterV2)) := by
        cases y <;>
          (dsimp only [afterV2]; simp only [List.replicate_zero, List.replicate_succ,
            List.nil_append, List.cons_append]; rfl)
      have hstep := drpcfaLrcc_step_innate (s0 := .s0Init)
        (s0' := .s0Sym (headSym tail2)) (s1 := s1) (s1' := .s1Idle)
        (s2 := .s0Sym (.sym .dollar)) (s2' := .s2Accept)
        (t0 := tail2) (t0' := advanceTape tail2 .right) (t1 := []) (t1' := [])
        (t2 := afterV2) (t2' := advanceTape afterV2 .right)
        (Or.inr ⟨rfl, rfl⟩)
        (Or.inr ⟨drpcfaLrcc_a1_idle hs1, rfl⟩)
        (Or.inr ⟨h2acc, rfl⟩)
      refine (PCFA.accepts_iff _ _ _).2 ⟨_, hrn.tail hstep,
        (PCFA.isAcceptingConfig_iff _ _).2 ⟨fun j => by fin_cases j <;> exact ⟨_, rfl⟩,
          lrccIdx2, .s2Accept, rfl, rfl, rfl, ?_⟩⟩
      cases headSym (advanceTape afterV2 .right) with
      | eoi => rfl
      | sym s => cases s <;> rfl
    | cons s2 t2 =>
      simp only [reduceCtorEq, iff_false]
      have h2e : drpcfaLrcc.δ lrccIdx2 (.s0Sym (.sym .dollar))
          (.sym (headSym ((s2 :: t2) ++ afterV2))) = ∅ := by
        rcases (isABWord_cons.1 hv2).1 with rfl | rfl <;> rfl
      have hh := drpcfaLrcc_halt_a2 (s0 := .s0Init) (s1 := s1) (s2 := .s0Sym (.sym .dollar))
        (t0 := tail2) (t1 := []) (t2 := (s2 :: t2) ++ afterV2) (fun h => by cases h) rfl h2e
      rw [PCFA.accepts_iff_of_reach_halt drpcfaLrcc_isDeterministic true hrn hh.1]
      exact hh.2
  | cons s1v t1v ih =>
    rcases isABWord_cons.1 hv1 with ⟨hs1v, ht1v⟩
    simp only [List.cons_append, headSym_cons, advanceTape_cons_right] at hrn
    cases v2 with
    | nil =>
      simp only [List.nil_append, reduceCtorEq, iff_false] at hrn ⊢
      have h2e : drpcfaLrcc.δ lrccIdx2 (.s0Sym (.sym s1v)) (.sym (headSym afterV2)) = ∅ := by
        cases y with
        | zero =>
          rcases hs1v with rfl | rfl <;> rfl
        | succ y' =>
          rcases hs1v with rfl | rfl <;> rfl
      have hh := drpcfaLrcc_halt_a2 (s0 := .s0Init) (s1 := s1) (s2 := .s0Sym (.sym s1v))
        (t0 := t1v ++ .dollar :: tail2) (t1 := []) (t2 := afterV2) (fun h => by cases h)
        (by rcases hs1v with rfl | rfl <;> rfl) h2e
      rw [PCFA.accepts_iff_of_reach_halt drpcfaLrcc_isDeterministic true hrn hh.1]
      exact hh.2
    | cons s2v t2v =>
      rcases isABWord_cons.1 hv2 with ⟨hs2v, ht2v⟩
      by_cases hveq : s1v = s2v
      · subst hveq
        have h2q : lrccQ20 ∈ drpcfaLrcc.δ lrccIdx2 (.s0Sym (.sym s1v))
            (.sym (headSym ((s1v :: t2v) ++ afterV2))) := by
          rcases hs1v with rfl | rfl <;> rfl
        have hrn' : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
            (mkLrccCfg .s0Init .s1Idle
              (.s0Sym (headSym (t1v ++ (.dollar :: tail2))))
              (advanceTape (t1v ++ (.dollar :: tail2)) .right) [] (t2v ++ afterV2)) :=
          hrn.trans (drpcfaLrcc_macro_q20 (Or.inr ⟨rfl, rfl⟩)
            (Or.inr ⟨drpcfaLrcc_a1_idle hs1, rfl⟩) (Or.inr ⟨h2q, rfl⟩))
        have hih := ih t2v .s1Idle ht1v ht2v (Or.inr rfl) hrn'
        simp [hih]
      · simp only [List.cons.injEq, hveq, false_and, iff_false]
        have h2e : drpcfaLrcc.δ lrccIdx2 (.s0Sym (.sym s1v))
            (.sym (headSym ((s2v :: t2v) ++ afterV2))) = ∅ := by
          rcases hs1v with rfl | rfl <;> rcases hs2v with rfl | rfl
          · exact False.elim (hveq rfl)
          · rfl
          · rfl
          · exact False.elim (hveq rfl)
        have hh := drpcfaLrcc_halt_a2 (s0 := .s0Init) (s1 := s1) (s2 := .s0Sym (.sym s1v))
          (t0 := t1v ++ .dollar :: tail2) (t1 := []) (t2 := (s2v :: t2v) ++ afterV2)
          (fun h => by cases h) (by rcases hs1v with rfl | rfl <;> rfl) h2e
        rw [PCFA.accepts_iff_of_reach_halt drpcfaLrcc_isDeterministic true hrn hh.1]
        exact hh.2

/-- Exact acceptance characterization on every formatted word `w = u # c^x v $ v' c^y # u'`:
`drpcfaLrcc` deterministically halts accepting iff `u = u' ∧ v = v'`. -/
private theorem drpcfaLrcc_accepts_formatted_iff {u v v' u' : List Sym5} {x y : ℕ}
    (hu : IsABWord u) (hv : IsABWord v) (hv' : IsABWord v') (hu' : IsABWord u') :
    drpcfaLrcc.Accepts true (wordLrccGen u v x v' y u') ↔ u = u' ∧ v = v' := by
  let w := wordLrccGen u v x v' y u'
  let tail2 := v' ++ List.replicate y .c ++ [.hash] ++ u'
  let afterHash1 := List.replicate x .c ++ v ++ [.dollar] ++ tail2
  have hReachHash2 := drpcfaLrcc_phase1_reach_hash2 (x := x) (y := y) (u' := u') hu hv hv'
  have hw_u : w = u ++ (.hash :: afterHash1) := by
    simp [w, afterHash1, tail2, wordLrccGen_eq_append_u, List.append_assoc]
  have hPrimeU : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
      (mkLrccCfg .s0Init (.s0Sym (headSym (u ++ (.hash :: afterHash1)))) .s2Wait
        (advanceTape (u ++ (.hash :: afterHash1)) .right) u' tail2) := by
    rw [← hw_u]
    exact hReachHash2.trans (drpcfaLrcc_macro_q10 (s0 := .s0Sym (headSym w))
      (s0' := .s0Sym (headSym w)) (s1 := .s1Hash2) (s2 := .s2Wait) (s2' := .s2Wait)
      (t0 := advanceTape w .right) (t0' := advanceTape w .right) (t1 := u') (t1' := u')
      (t2 := tail2) (t2' := tail2)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
  rcases drpcfaLrcc_phase1_cmp_u u u' hu hu' hPrimeU with ⟨hu_ne, hu_eq⟩
  by_cases hueq : u = u'
  · subst hueq
    simp only [true_and]
    have hUDone0 := hu_eq rfl
    let σ0 := headSym afterHash1
    let t0_1 := advanceTape afterHash1 .right
    have hH0 : drpcfaLrcc.Step true
        (mkLrccCfg .s0Init (.s0Sym (.sym .hash)) .s2Wait afterHash1 [] tail2)
        (mkLrccCfg (.s0Sym σ0) .s1UDone .s2Wait t0_1 [] tail2) :=
      drpcfaLrcc_step_innate (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hH1 := drpcfaLrcc_macro_q12 (s0 := .s0Sym σ0) (s0' := .s0Sym σ0) (s1 := .s1UDone)
      (s2 := .s2Wait) (s2' := .s2Wait) (t0 := t0_1) (t0' := t0_1) (t1 := []) (t1' := [])
      (t2 := tail2) (t2' := tail2)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hH2 := drpcfaLrcc_macro_q21 (s0 := .s0Sym σ0) (s0' := .s0Sym σ0) (s1 := .s2Wait)
      (s1' := .s1GoP2) (s2 := .s2Init) (t0 := t0_1) (t0' := t0_1) (t1 := []) (t1' := [])
      (t2 := tail2) (t2' := tail2)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hP21 := drpcfaLrcc_macro_q20 (s0 := .s0Sym σ0) (s0' := .s0Sym σ0) (s1 := .s1Init)
      (s1' := .s1P1U) (s2 := .s1GoP2) (t0 := t0_1) (t0' := t0_1) (t1 := []) (t1' := [])
      (t2 := tail2) (t2' := tail2)
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    have hStartP2 : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
        (mkLrccCfg .s0Init .s1P1U
          (.s0Sym (headSym (List.replicate x .c ++ (v ++ (.dollar :: tail2)))))
          (advanceTape (List.replicate x .c ++ (v ++ (.dollar :: tail2))) .right) [] tail2) := by
      have ha_eq : afterHash1 = List.replicate x .c ++ (v ++ (.dollar :: tail2)) := by
        simp [afterHash1, List.append_assoc]
      simpa [σ0, t0_1, ha_eq] using (((hUDone0.tail hH0).trans hH1).trans hH2).trans hP21
    have hSkipC : ∀ k s1, (s1 = .s1P1U ∨ s1 = .s1Idle) →
        Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
          (mkLrccCfg .s0Init s1
            (.s0Sym (headSym (List.replicate k .c ++ (v ++ (.dollar :: tail2)))))
            (advanceTape (List.replicate k .c ++ (v ++ (.dollar :: tail2))) .right) [] tail2) →
        ∃ s1', (s1' = .s1P1U ∨ s1' = .s1Idle) ∧
          Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
            (mkLrccCfg .s0Init s1' (.s0Sym (headSym (v ++ (.dollar :: tail2))))
              (advanceTape (v ++ (.dollar :: tail2)) .right) [] tail2) := by
      intro k
      induction k with
      | zero => intro s1 hs1 hr; exact ⟨s1, hs1, by simpa using hr⟩
      | succ k ih =>
        intro s1 hs1 hr
        simp only [List.replicate_succ, List.cons_append, headSym_cons,
          advanceTape_cons_right] at hr
        have hr' : Relation.ReflTransGen (drpcfaLrcc.Step true) (drpcfaLrcc.initConfig w)
            (mkLrccCfg .s0Init .s1Idle
              (.s0Sym (headSym (List.replicate k .c ++ (v ++ (.dollar :: tail2)))))
              (advanceTape (List.replicate k .c ++ (v ++ (.dollar :: tail2))) .right) [] tail2) :=
          hr.trans (drpcfaLrcc_macro_q20 (Or.inr ⟨rfl, rfl⟩)
            (Or.inr ⟨drpcfaLrcc_a1_idle hs1, rfl⟩) (Or.inl ⟨rfl, rfl⟩))
        exact ih .s1Idle (Or.inr rfl) hr'
    rcases hSkipC x .s1P1U (Or.inl rfl) hStartP2 with ⟨s1v, hs1v, hrStartV⟩
    have ht2_eq : tail2 = v' ++ (List.replicate y .c ++ [.hash] ++ u) := by
      simp [tail2, List.append_assoc]
    exact drpcfaLrcc_phase2_cmp_v v v' s1v hv hv' hs1v (by simpa [ht2_eq] using hrStartV)
  · simp only [hueq, false_and, iff_false]
    exact hu_ne hueq

/-- Exact language recognition of `drpcfaLrcc`: `drpcfaLrcc.language true = langLrcc`. -/
theorem drpcfaLrcc_language : drpcfaLrcc.language true = langLrcc := by
  ext w
  rw [PCFA.mem_language_iff, mem_langLrcc_iff]
  constructor
  · intro hacc
    rcases drpcfaLrcc_sound_format hacc with ⟨u, v, x, v', y, u', hu, hv, hv', hu', rfl⟩
    rcases (drpcfaLrcc_accepts_formatted_iff hu hv hv' hu').1 hacc with ⟨rfl, rfl⟩
    exact ⟨u, v, x, y, hu, hv, rfl⟩
  · rintro ⟨u, v, x, y, hu, hv, rfl⟩
    exact (drpcfaLrcc_accepts_formatted_iff hu hv hv hu).2 ⟨rfl, rfl⟩

/-- **Theorem 7 positive part (sharp bound `k ≥ 3`)** (`main.tex:547-554`):
for every `k ≥ 3`, `L_rcc ∈ ℒ(DRPCFA(k))`. -/
theorem lrcc_mem_drpcfa {k : ℕ} (hk : 3 ≤ k) : langLrcc ∈ drpcfaLang k Sym5 := by
  have h3 : langLrcc ∈ drpcfaLang 3 Sym5 := by
    rw [mem_pcfaFamily_iff]
    exact ⟨LrccState, inferInstance, drpcfaLrcc, fun _ => drpcfaLrcc_isDeterministic,
      fun h => Bool.noConfusion h, drpcfaLrcc_language⟩
  exact pcfaFamily_mono_degree (by decide) hk Sym5 h3

/-- **Theorem 7 positive part (`k-DFA` corollary, `k ≥ 3`)** (`main.tex:548`):
for every `k ≥ 3`, `L_rcc ∈ ℒ(k-DFA)`. -/
theorem lrcc_mem_kDFA {k : ℕ} (hk : 3 ≤ k) : langLrcc ∈ kDFALang k Sym5 :=
  pcfaFamily_det_subset_kDFALang false true k Sym5 (lrcc_mem_drpcfa hk)

/-- **Theorem 7 positive part (`nfDRPCFA` corollary, `k ≥ 3`)** (`main.tex:548`):
for every `k ≥ 3`, `L_rcc ∈ ℒ(nfDRPCFA(k))`. -/
theorem lrcc_mem_nfDRPCFA {k : ℕ} (hk : 3 ≤ k) : langLrcc ∈ nfDRPCFALang k Sym5 := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  rw [(nfPCFA_family_equalities hk1 Sym5).2.2]
  exact lrcc_mem_kDFA hk

end Theorem7Positive

end Papers.arxiv_2606_26684
