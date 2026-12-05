module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22998.Ambiguity
public import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Order.WellFounded
import Mathlib.Tactic.IntervalCases

/-!
# Termination Proof Methods and Ordinal Standardisation of Axiomatic Semantics

Sections 10, 11, 12, and 15 (`sec:Termination:Proof:Methods`, `sect:logic:standardisation`,
`sec:no:nonstandard:forward:traces`, `sec:StandardHoareLogics`, `main.tex:287-379`) of Patrick
Cousot, *Nonstandard Axiomatic Semantics* (`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.ForwardOrdinalObligation`: ordinal counter proof obligation
  preventing nonstandard infinite forward traces (`eq:no:nonstandard:forward:traces`,
  `main.tex:328-331`).
- `Papers.arxiv_2608_22998.BackwardOrdinalObligation`: antitone ordinal counter proof
  obligation preventing nonstandard infinite backward and backward/forward traces
  (`eq:no:nonstandard:backward:traces`, `main.tex:343-348`).
- `Papers.arxiv_2608_22998.FiniteBackwardObligation`: remaining-step ordinal counter on a
  finite loop execution of `m` iterations (`main.tex:353`).

## Main results

- `Papers.arxiv_2608_22998.turing_floyd_termination`: well-founded variant termination theorem
  (`main.tex:289`).
- `Papers.arxiv_2608_22998.knuth_rule_sound` and `knuth_incompleteness_unbounded_nondet`:
  soundness of Knuth's bounded-counter termination rule (`eq:Knuth:rule`, `main.tex:298-301`)
  and incompleteness for unbounded nondeterminism (`main.tex:292`).
- `Papers.arxiv_2608_22998.strongest_invariant_not_excluding_nonstd_fwd`: strongest loop
  invariant `x = 0` on `x := 0; while true do skip` does not exclude nonstandard forward traces
  (`main.tex:307`).
- `Papers.arxiv_2608_22998.no_step_incrementing_ordinal_of_pos`,
  `no_monotone_lt_omega0_of_pos`, and `forwardOrdinalObligation_iff_zero`: the forward ordinal
  obligation is satisfiable on `ℕ^{+δ}` if and only if `δ = 0` (`main.tex:328-338`).
- `Papers.arxiv_2608_22998.no_transfinite_ordinal_counter`: the forward ordinal bound `< ω`
  also excludes transfinite `Ordinal`-indexed forward traces (`main.tex:370-371`).
- `Papers.arxiv_2608_22998.backwardOrdinalObligation_impossible` and
  `bidir_backward_obligation_impossible`: the backward ordinal obligation excludes ALL infinite
  backward (`ℕ^{-δ}`) and backward/forward (`ℕ^{-δ+δ'}`) traces for every `δ, δ' : ℕ`
  (`main.tex:343-353`).
- `Papers.arxiv_2608_22998.finite_trace_backward_obligation_satisfied` and
  `standard_hoare_obligations_automatic`: on standard trace semantics (`δ = 0`, finite and
  standard infinite traces), both standardisation proof obligations hold automatically, leaving
  Hoare logic proofs unchanged (`main.tex:356-362, 376`).
- `Papers.arxiv_2608_22998.joint_nonvacuity_witness`: concrete non-degenerate intended-domain
  witness inhabiting the main hypotheses and theorems simultaneously.
-/

public section

namespace Papers.arxiv_2608_22998

universe u v w

/-! ### Section 10: Turing–Floyd and Knuth termination proof methods (`main.tex:287-301`) -/

section TerminationMethods

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Turing–Floyd termination proof method (`main.tex:289`): if `v : Env → W` maps environments
into a well-founded relation `(W, r)`, every finite execution of the loop body `body` from
`P ∩ cond` preserves `P` and strictly decreases `v`, and `body` has no infinite executions
starting in `P ∩ cond`, then `while cond do body` has no infinite execution starting in `P`. -/
theorem turing_floyd_termination [DecidableEq Var] {W : Type*} {r : W → W → Prop}
    (hwf : WellFounded r) (v : Env Var Val → W)
    {l l' l'' : L} {cond P : Set (Env Var Val)} {body : Stmt L Var Val}
    (hbody_term : ∀ tb ∈ semInf body, (tb 0).1 = l' → (tb 0).2 ∈ P ∩ cond → False)
    (hstep : ∀ tb ∈ semFin body, tb.head.1 = l' → tb.last.1 = l →
      tb.head.2 ∈ P ∩ cond → tb.last.2 ∈ P ∧ r (v tb.last.2) (v tb.head.2)) :
    ∀ t ∈ semInf (.loop l l' l'' cond body), (t 0).2 ∉ P := by
  intro t ht hP
  have hmain : ∀ w : W, ∀ t ∈ semInf (.loop l l' l'' cond body),
      (t 0).2 ∈ P → v (t 0).2 = w → False := by
    intro w
    induction w using hwf.induction with
    | h w ih =>
      intro t ht hP hw
      have hu : t ∈ whileInfStep l l' cond (semFin body) (semInf body)
          (semInf (.loop l l' l'' cond body)) := by
        rwa [semInf_loop_unfold]
      rcases mem_whileInfStep_iff.mp hu with
        ⟨ρ, hcond, tb, htb, tr, htr, hbh, hbl, hjoin, rfl⟩ |
        ⟨ρ, hcond, tb, htb, hbh, rfl⟩
      · simp only [InfTrace.cons_zero] at hP hw
        have hhead_in : tb.head.2 ∈ P ∩ cond := by
          rw [hbh]; exact ⟨hP, hcond⟩
        rcases hstep tb htb (congrArg Prod.fst hbh) hbl hhead_in with ⟨hP', hdec⟩
        have hρ_eq : tb.head.2 = ρ := congrArg Prod.snd hbh
        rw [hρ_eq, hw] at hdec
        exact ih (v tb.last.2) hdec tr htr (by rw [hjoin]; exact hP') (by rw [hjoin])
      · simp only [InfTrace.cons_zero] at hP
        exact hbody_term tb htb (congrArg Prod.fst hbh) (by rw [hbh]; exact ⟨hP, hcond⟩)
  exact hmain (v (t 0).2) t ht hP rfl

/-- Soundness of Knuth's bounded-counter termination rule (`eq:Knuth:rule`, `main.tex:296-301`):
given an invariant `P` relating environments to an auxiliary iteration counter `t : ℕ` bounded by
`M : ℕ` whenever `B` holds (`P ∧ B → t < M`), such that each iteration of `Sb` preserves `P` and
increments `t` by `1` (`{P ∧ B ∧ t = α} Sb {P ∧ t = α + 1}`), and `Sb` terminates on `P ∧ B`:
1. Partial correctness: every terminating execution starting with `(ρ, 0) ∈ P` ends in `P ∧ ¬B`
   with final counter `≤ M`.
2. Termination: the loop has no infinite execution starting from `(ρ, 0) ∈ P`. -/
theorem knuth_rule_sound [DecidableEq Var]
    {l l' l'' : L} {cond : Set (Env Var Val)} {body : Stmt L Var Val}
    (P : Set (Env Var Val × ℕ)) (M : ℕ)
    (hbound : ∀ ρ c, (ρ, c) ∈ P → ρ ∈ cond → c < M)
    (hstep : ∀ α : ℕ, ∀ tb ∈ semFin body, tb.head.1 = l' → tb.last.1 = l →
      (tb.head.2, α) ∈ P → tb.head.2 ∈ cond → (tb.last.2, α + 1) ∈ P)
    (hbody_term : ∀ tb ∈ semInf body, (tb 0).1 = l' →
      ∀ c : ℕ, ((tb 0).2, c) ∈ P → (tb 0).2 ∈ cond → False) :
    (∀ t ∈ semFin (.loop l l' l'' cond body), (t.head.2, 0) ∈ P →
        (∃ c ≤ M, (t.last.2, c) ∈ P) ∧ t.last.2 ∉ cond) ∧
    (∀ t ∈ semInf (.loop l l' l'' cond body), ((t 0).2, 0) ∉ P) := by
  constructor
  · -- Part 1: partial correctness with counter bound `c ≤ M` by least-fixpoint induction
    set X : Set (FinTrace (State L Var Val)) :=
      { t | ∀ c : ℕ, c ≤ M → (t.head.2, c) ∈ P →
          (∃ c' ≤ M, (t.last.2, c') ∈ P) ∧ t.last.2 ∉ cond }
    have hX : whileFinStep l l' l'' cond (semFin body) X ⊆ X := by
      intro t ht c hc hPc
      rcases mem_whileFinStep_iff.mp ht with
        ⟨ρ, hnot, rfl⟩ | ⟨ρ, hcond, tb, htb, tr, htr, hbh, hbl, hjoin, rfl⟩
      · rw [FinTrace.pair_head] at hPc
        rw [FinTrace.pair_last]
        exact ⟨⟨c, hc, hPc⟩, hnot⟩
      · rw [FinTrace.cons_head] at hPc
        have hlt : c < M := hbound ρ c hPc hcond
        have hP_next : (tb.last.2, c + 1) ∈ P :=
          hstep c tb htb (congrArg Prod.fst hbh) hbl
            (by rw [hbh]; exact hPc) (by rw [hbh]; exact hcond)
        have hres := htr (c + 1) (Nat.succ_le_of_lt hlt) (by rw [hjoin]; exact hP_next)
        simpa only [FinTrace.cons_last, FinTrace.coalesce_last hjoin.symm] using hres
    intro t ht hP0
    rw [semFin_loop_eq_lfp] at ht
    exact OrderHom.lfp_le _ hX ht 0 (Nat.zero_le M) hP0
  · -- Part 2: termination by induction on remaining budget `M - c`
    have hgen : ∀ k : ℕ, ∀ t ∈ semInf (.loop l l' l'' cond body),
        ∀ c : ℕ, ((t 0).2, c) ∈ P → M - c = k → False := by
      intro k
      induction k with
      | zero =>
        intro t ht c hPc hrem
        have hu : t ∈ whileInfStep l l' cond (semFin body) (semInf body)
            (semInf (.loop l l' l'' cond body)) := by
          rwa [semInf_loop_unfold]
        rcases mem_whileInfStep_iff.mp hu with
          ⟨ρ, hcond, _, _, _, _, _, _, _, rfl⟩ | ⟨ρ, hcond, _, _, _, rfl⟩
        · simp only [InfTrace.cons_zero] at hPc
          have hlt := hbound ρ c hPc hcond
          omega
        · simp only [InfTrace.cons_zero] at hPc
          have hlt := hbound ρ c hPc hcond
          omega
      | succ k' ih =>
        intro t ht c hPc hrem
        have hu : t ∈ whileInfStep l l' cond (semFin body) (semInf body)
            (semInf (.loop l l' l'' cond body)) := by
          rwa [semInf_loop_unfold]
        rcases mem_whileInfStep_iff.mp hu with
          ⟨ρ, hcond, tb, htb, tr, htr, hbh, hbl, hjoin, rfl⟩ |
          ⟨ρ, hcond, tb, htb, hbh, rfl⟩
        · simp only [InfTrace.cons_zero] at hPc
          have hP_next : (tb.last.2, c + 1) ∈ P :=
            hstep c tb htb (congrArg Prod.fst hbh) hbl
              (by rw [hbh]; exact hPc) (by rw [hbh]; exact hcond)
          exact ih tr htr (c + 1) (by rw [hjoin]; exact hP_next) (by omega)
        · simp only [InfTrace.cons_zero] at hPc
          exact hbody_term tb htb (congrArg Prod.fst hbh) c (by rw [hbh]; exact hPc)
            (by rw [hbh]; exact hcond)
    intro t ht hP0
    exact hgen M t ht 0 hP0 (Nat.sub_zero M)

/-- Incompleteness of Knuth's bounded-counter rule for unbounded nondeterminism
(`main.tex:292`): the nondeterministic transition relation on `Option ℕ` that jumps from `none`
to any `some n` and counts down `some (n + 1) ↦ some n` is terminating (well-founded), yet has no
uniform finite bound `M : ℕ` on execution length. -/
theorem knuth_incompleteness_unbounded_nondet :
    let step : Option ℕ → Option ℕ → Prop := fun s s' =>
      (s = none ∧ ∃ n : ℕ, s' = some n) ∨ (∃ n : ℕ, s = some (n + 1) ∧ s' = some n)
    WellFounded (fun s' s => step s s') ∧
    ∀ M : ℕ, ∃ f : Fin (M + 2) → Option ℕ,
      f 0 = none ∧ ∀ i : Fin (M + 1), step (f i.castSucc) (f i.succ) := by
  intro step
  constructor
  · refine ⟨fun s => ?_⟩
    cases s with
    | some n =>
      induction n with
      | zero =>
        refine Acc.intro (some 0) fun s' hs => ?_
        rcases hs with ⟨h, _⟩ | ⟨k, hk, _⟩
        · cases h
        · cases hk
      | succ k ih =>
        refine Acc.intro (some (k + 1)) fun s' hs => ?_
        rcases hs with ⟨h, _⟩ | ⟨j, hj, rfl⟩
        · cases h
        · cases hj
          exact ih
    | none =>
      refine Acc.intro none fun s' hs => ?_
      rcases hs with ⟨_, n, rfl⟩ | ⟨k, hk, _⟩
      · induction n with
        | zero =>
          refine Acc.intro (some 0) fun s'' hs'' => ?_
          rcases hs'' with ⟨h, _⟩ | ⟨k, hk, _⟩
          · cases h
          · cases hk
        | succ k ih =>
          refine Acc.intro (some (k + 1)) fun s'' hs'' => ?_
          rcases hs'' with ⟨h, _⟩ | ⟨j, hj, rfl⟩
          · cases h
          · cases hj
            exact ih
      · cases hk
  · intro M
    refine ⟨fun i => if i.val = 0 then none else some (M + 1 - i.val), rfl, fun i => ?_⟩
    cases h0 : i.val with
    | zero =>
      left
      refine ⟨by simp [h0], M, ?_⟩
      simp [Fin.succ, h0]
    | succ k =>
      right
      have hi := i.isLt
      refine ⟨M - (k + 1), ?_, ?_⟩
      · simp only [Fin.val_castSucc, h0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        congr 1; omega
      · simp only [Fin.val_succ, h0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        congr 1; omega

end TerminationMethods

/-! ### Section 11 (opening): Strongest loop invariant does not exclude nonstandard forward traces
(`main.tex:307`) -/

section StrongestInvariant

/-- Opening remark of Section 11 (`main.tex:307`): for `x := 0; while true do skip`, the
predicate `P₀ = { ρ | ρ () = 0 }` is the strongest inductive invariant holding after `x := 0`
(it is derivable after `x := 0`, is an inductive loop invariant of `while true do skip`, and is
contained in every postcondition derivable after `x := 0`), yet for every `δ : ℕ`, `while true do
skip` still admits a forward trace `τ ∈ semFwd δ` (hence a nonstandard forward trace for `δ > 0`)
whose states all satisfy `ρ () = 0`. -/
theorem strongest_invariant_not_excluding_nonstd_fwd (δ : ℕ) :
    let init : Stmt ℕ Unit ℤ := .assign 3 0 () (fun _ => 0)
    let body : Stmt ℕ Unit ℤ := .skip 1 0
    let loop : Stmt ℕ Unit ℤ := .loop 0 1 2 Set.univ body
    let P₀ : Set (Env Unit ℤ) := { ρ | ρ () = 0 }
    HoareDerivable Set.univ init P₀ ∧
    HoareDerivable (P₀ ∩ Set.univ) body P₀ ∧
    (∀ I : Set (Env Unit ℤ), HoareDerivable Set.univ init I → P₀ ⊆ I) ∧
    ∃ τ ∈ semFwd δ loop, ∀ x : NatPlus δ, (τ x).2 ∈ P₀ := by
  intro init body loop P₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine HoareDerivable.conseq_right (HoareDerivable.assign Set.univ 3 0 () (fun _ => 0)) ?_
    rintro ρ' ⟨ρ, _, rfl⟩
    change Function.update ρ () (0 : ℤ) () = 0
    simp [Function.update_self]
  · refine HoareDerivable.conseq_left (HoareDerivable.skip P₀ 1 0) ?_
    exact Set.inter_subset_left
  · intro I hI ρ hρ
    have hwl : init.WellLabeled := Stmt.wellLabeled_assign_iff.mpr (by decide)
    have hsound := mem_alphaStd_iff.mp (hoareDerivable_sound hwl hI)
    have hfin : FinTrace.pair (3, ρ) (0, ρ) ∈ semFin init := by
      rw [mem_semFin_assign_iff]
      refine ⟨ρ, ?_⟩
      apply FinTrace.ext
      · rfl
      · simp only [FinTrace.pair_tail]
        congr 1
        apply Prod.ext
        · rfl
        · funext u; cases u; simp only [Function.update_self]; exact hρ
    simpa [FinTrace.pair_last] using hsound (FinTrace.pair (3, ρ) (0, ρ)) (by rwa [finSet_semStd])
      rfl (by rw [FinTrace.pair_last]; rfl) trivial
  · let z0 : Env Unit ℤ := fun _ => 0
    let stepInf : InfTrace (State ℕ Unit ℤ) := fun n => (n % 2, z0)
    let stepBi : BiSeq (State ℕ Unit ℤ) := fun z => (Int.toNat (z % 2), z0)
    have hfin_body : FinTrace.pair (1, z0) (0, z0) ∈ semFin body :=
      mem_semFin_skip_iff.mpr ⟨z0, rfl⟩
    have hinf_sub : ({stepInf} : Set (InfTrace (State ℕ Unit ℤ))) ⊆
        whileInfStep 0 1 Set.univ (semFin body) (semInf body) {stepInf} := by
      rintro _ rfl
      rw [mem_whileInfStep_iff]
      refine Or.inl ⟨z0, trivial, FinTrace.pair (1, z0) (0, z0), hfin_body, stepInf, rfl,
        rfl, by simp [FinTrace.pair_last], by simp [stepInf, FinTrace.pair_last], ?_⟩
      funext k
      cases k with
      | zero => simp [stepInf]
      | succ k' =>
        rw [InfTrace.cons_succ]
        cases k' with
        | zero => simp [stepInf]
        | succ k'' =>
          rw [FinTrace.coalesceInf_pair_succ]
          cases k'' with
          | zero => simp [stepInf]
          | succ k''' =>
            rw [InfTrace.cons_succ, InfTrace.tail_apply]
            simp only [stepInf]
            exact Prod.ext (by omega) rfl
    have hinf : stepInf ∈ semInf loop := by
      rw [semInf_loop_eq_gfp]
      exact OrderHom.le_gfp _ hinf_sub rfl
    have hbi_sub : ({stepBi} : Set (BiSeq (State ℕ Unit ℤ))) ⊆
        whileBiInfStep 0 1 Set.univ (semFin body) {stepBi} := by
      rintro _ rfl
      rw [mem_whileBiInfStep_iff]
      refine ⟨z0, trivial, z0, trivial, z0, trivial,
        FinTrace.pair (1, z0) (0, z0), hfin_body, FinTrace.pair (1, z0) (0, z0), hfin_body,
        rfl, by simp [FinTrace.pair_last], rfl, by simp [FinTrace.pair_last], ?_, ?_, ?_, ?_⟩
      · intro i
        rcases i with ⟨k, hk⟩
        have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
        interval_cases k
        · rw [FinTrace.get_zero]; simp [stepBi]
        · rw [FinTrace.get_succ _ 0 (by simp)]; simp [stepBi]
        · rw [FinTrace.get_succ _ 1 (by simp)]; simp [stepBi]
      · intro i
        rcases i with ⟨k, hk⟩
        have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
        interval_cases k
        · rw [FinTrace.get_zero]; simp [stepBi]
        · rw [FinTrace.get_succ _ 0 (by simp)]; simp [stepBi]
        · rw [FinTrace.get_succ _ 1 (by simp)]; simp [stepBi]
      · funext z
        simp only [BiSeq.shift_apply, FinTrace.pair_tail, List.length_singleton,
          Nat.cast_one, stepBi]
        exact Prod.ext (congrArg Int.toNat (by omega)) rfl
      · funext z
        simp only [BiSeq.shift_apply, FinTrace.pair_tail, List.length_singleton,
          Nat.cast_one, stepBi]
        exact Prod.ext (congrArg Int.toNat (by omega)) rfl
    have hbi : stepBi ∈ (whileBiInfStep 0 1 Set.univ (semFin body)).gfp :=
      OrderHom.le_gfp _ hbi_sub rfl
    let τ : NatPlus δ → State ℕ Unit ℤ := fun
      | .std n => stepInf n
      | .nonstd _ z => stepBi z
    refine ⟨τ, ?_, fun x => by cases x <;> rfl⟩
    rw [mem_semFwd_loop_iff]
    exact ⟨hinf, fun _ => mem_whileNonstdPartFwd_of_gfp hbi⟩

end StrongestInvariant

/-! ### Section 11.1: Preventing nonstandard infinite forward traces (`main.tex:323-339`) -/

section ForwardStandardisation

/-- Ordinal forward-counter obligation (`eq:no:nonstandard:forward:traces`, `main.tex:328-331`):
a monotone function `K : ℕ^{+δ} → 𝕆` strictly bounded by `ω` that increments by `1` at every step
`n ↦ n.succ`. -/
def ForwardOrdinalObligation (δ : ℕ) (K : NatPlus δ → Ordinal.{0}) : Prop :=
  Monotone K ∧ (∀ n : NatPlus δ, K n < Ordinal.omega0) ∧
    (∀ n : NatPlus δ, K n.succ = K n + 1)

/-- Well-foundedness obstruction (`main.tex:337-338`): for `δ > 0`, NO function
`K : ℕ^{+δ} → Ordinal` (even without monotonicity or `< ω`) can satisfy `K (succ n) = K n + 1`,
because the nonstandard integer copy yields an infinite strictly descending chain of ordinals. -/
theorem no_step_incrementing_ordinal_of_pos {δ : ℕ} (hδ : 0 < δ) :
    ¬ ∃ K : NatPlus δ → Ordinal.{u}, ∀ n : NatPlus δ, K n.succ = K n + 1 := by
  rintro ⟨K, hstep⟩
  let i0 : Fin δ := ⟨0, hδ⟩
  let f : ℕ → Ordinal.{u} := fun k => K (.nonstd i0 (-(k : ℤ)))
  have hdesc : ∀ k : ℕ, f (k + 1) < f k := by
    intro k
    have hsucc : NatPlus.succ (.nonstd i0 (-((k + 1 : ℕ) : ℤ))) = .nonstd i0 (-(k : ℤ)) := by
      rw [NatPlus.succ_nonstd]
      congr 1; omega
    have heq : f k = f (k + 1) + 1 := by
      dsimp only [f]
      rw [← hsucc, hstep]
    rw [heq]
    exact Order.lt_succ (f (k + 1))
  have hwf : WellFounded (· < · : Ordinal.{u} → Ordinal.{u} → Prop) := wellFounded_lt
  have hno : ∀ α : Ordinal.{u}, ∀ k : ℕ, f k = α → False := by
    intro α
    induction α using hwf.induction with
    | h α ih =>
      intro k hk
      exact ih (f (k + 1)) (hk ▸ hdesc k) (k + 1) rfl
  exact hno (f 0) 0 rfl

/-- `ω`-bound obstruction (`main.tex:325, 337-338`): for `δ > 0`, NO monotone function
`K : ℕ^{+δ} → Ordinal` incrementing on standard points can remain strictly below `ω` on
nonstandard points. -/
theorem no_monotone_lt_omega0_of_pos {δ : ℕ} (hδ : 0 < δ) :
    ¬ ∃ K : NatPlus δ → Ordinal.{u},
      Monotone K ∧ (∀ n : ℕ, K (.std (n + 1)) = K (.std n) + 1) ∧
      (∀ x : NatPlus δ, K x < Ordinal.omega0) := by
  rintro ⟨K, hmono, hstd, hlt⟩
  have hge_nat : ∀ n : ℕ, (n : Ordinal.{u}) ≤ K (.std n) := by
    intro n
    induction n with
    | zero => exact zero_le
    | succ k ih =>
      rw [hstd k, Nat.cast_add, Nat.cast_one]
      exact Order.succ_le_succ ih
  let x0 : NatPlus δ := .nonstd ⟨0, hδ⟩ 0
  have homega_le : Ordinal.omega0 ≤ K x0 := by
    rw [Ordinal.omega0_le]
    intro n
    exact (hge_nat n).trans (hmono (le_of_lt (NatPlus.std_lt_nonstd n ⟨0, hδ⟩ 0)))
  exact not_lt_of_ge homega_le (hlt x0)

/-- Exact characterization of the forward ordinal obligation (`main.tex:328-338`):
`ForwardOrdinalObligation δ` is satisfiable if and only if `δ = 0`. -/
theorem forwardOrdinalObligation_iff_zero (δ : ℕ) :
    (∃ K : NatPlus δ → Ordinal.{0}, ForwardOrdinalObligation δ K) ↔ δ = 0 := by
  constructor
  · rintro ⟨K, _, _, hstep⟩
    by_contra hne
    exact no_step_incrementing_ordinal_of_pos (Nat.pos_of_ne_zero hne) ⟨K, hstep⟩
  · rintro rfl
    let K : NatPlus 0 → Ordinal.{0} := fun
      | .std n => (n : Ordinal.{0})
      | .nonstd i _ => i.elim0
    refine ⟨K, ?_, ?_, ?_⟩
    · intro a b hab
      cases a with
      | std n =>
        cases b with
        | std m =>
          exact Nat.cast_le.mpr ((NatPlus.std_strictMono (δ := 0)).le_iff_le.mp hab)
        | nonstd j _ => exact j.elim0
      | nonstd i _ => exact i.elim0
    · intro x
      cases x with
      | std n => exact Ordinal.natCast_lt_omega0 n
      | nonstd i _ => exact i.elim0
    · intro x
      cases x with
      | std n => simp [K, NatPlus.succ_std]
      | nonstd i _ => exact i.elim0

/-- On standard forward traces (`δ = 0`), the canonical counter `K (.std n) = n` satisfies
`ForwardOrdinalObligation 0 K` and `⨆ n, K n = ω ≤ ω` (`main.tex:338`). -/
theorem standard_forward_counter_sup :
    let K : NatPlus 0 → Ordinal.{0} := fun
      | .std n => (n : Ordinal.{0})
      | .nonstd i _ => i.elim0
    ForwardOrdinalObligation 0 K ∧ (⨆ n : NatPlus 0, K n) ≤ Ordinal.omega0 := by
  intro K
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      cases a with
      | std n =>
        cases b with
        | std m =>
          exact Nat.cast_le.mpr ((NatPlus.std_strictMono (δ := 0)).le_iff_le.mp hab)
        | nonstd j _ => exact j.elim0
      | nonstd i _ => exact i.elim0
    · intro x
      cases x with
      | std n => exact Ordinal.natCast_lt_omega0 n
      | nonstd i _ => exact i.elim0
    · intro x
      cases x with
      | std n => simp [K, NatPlus.succ_std]
      | nonstd i _ => exact i.elim0
  · have : Nonempty (NatPlus 0) := ⟨.std 0⟩
    apply ciSup_le
    intro x
    cases x with
    | std n => exact le_of_lt (Ordinal.natCast_lt_omega0 n)
    | nonstd i _ => exact i.elim0

/-- Related work theorem (Section 15, `main.tex:370-371`): Knuth's ordinal forward-counter
requirement `K(n) < ω` with `K(α + 1) = K(α) + 1` and monotonicity also eliminates transfinite
ordinal-indexed forward traces `Ordinal → Σ` beyond `ω`. -/
theorem no_transfinite_ordinal_counter :
    ¬ ∃ K : Ordinal.{u} → Ordinal.{u},
      Monotone K ∧ (∀ α : Ordinal.{u}, K (α + 1) = K α + 1) ∧
      (∀ α : Ordinal.{u}, K α < Ordinal.omega0) := by
  rintro ⟨K, hmono, hsucc, hlt⟩
  have hge_nat : ∀ n : ℕ, (n : Ordinal.{u}) ≤ K (n : Ordinal.{u}) := by
    intro n
    induction n with
    | zero => exact zero_le
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, hsucc]
      exact Order.succ_le_succ ih
  have homega : Ordinal.omega0 ≤ K Ordinal.omega0 := by
    rw [Ordinal.omega0_le]
    intro n
    exact (hge_nat n).trans (hmono (le_of_lt (Ordinal.natCast_lt_omega0 n)))
  exact not_lt_of_ge homega (hlt Ordinal.omega0)

end ForwardStandardisation

/-! ### Section 11.2: Preventing nonstandard backward and backward/forward traces
(`main.tex:341-354`) -/

section BackwardStandardisation

/-- Ordinal backward-counter obligation (`eq:no:nonstandard:backward:traces`, `main.tex:343-348`):
an antitone function `K : ℕ^{-δ} → 𝕆` decrementing by `1` at every forward step `n ↦ n.step`
(`n ≠ std 0`) whose standard-part supremum is strictly bounded by `ω`. -/
def BackwardOrdinalObligation (δ : ℕ) (K : NatMinus δ → Ordinal.{0}) : Prop :=
  Antitone K ∧
  (∀ n : NatMinus δ, n ≠ .std 0 → K n = K n.step + 1) ∧
  (⨆ n : ℕ, K (.std n)) < Ordinal.omega0

/-- For `δ > 0`, no function `K : ℕ^{-δ} → Ordinal` can satisfy `K (nonstd i z) =
K (nonstd i (z + 1)) + 1` on a nonstandard integer part (`main.tex:351`). -/
theorem no_backward_nonstd_ordinal_of_pos {δ : ℕ} (hδ : 0 < δ) :
    ¬ ∃ K : NatMinus δ → Ordinal.{u},
      ∀ (i : Fin δ) (z : ℤ), K (.nonstd i z) = K (.nonstd i (z + 1)) + 1 := by
  rintro ⟨K, hstep⟩
  let i0 : Fin δ := ⟨0, hδ⟩
  let f : ℕ → Ordinal.{u} := fun k => K (.nonstd i0 (k : ℤ))
  have hdesc : ∀ k : ℕ, f (k + 1) < f k := by
    intro k
    have heq : f k = f (k + 1) + 1 := by
      dsimp only [f]
      push_cast
      exact hstep i0 (k : ℤ)
    rw [heq]
    exact Order.lt_succ (f (k + 1))
  have hwf : WellFounded (· < · : Ordinal.{u} → Ordinal.{u} → Prop) := wellFounded_lt
  have hno : ∀ α : Ordinal.{u}, ∀ k : ℕ, f k = α → False := by
    intro α
    induction α using hwf.induction with
    | h α ih =>
      intro k hk
      exact ih (f (k + 1)) (hk ▸ hdesc k) (k + 1) rfl
  exact hno (f 0) 0 rfl

/-- Even for `δ = 0`, no function `K : ℕ^{-δ} → Ordinal` decrementing along the standard
backward part `ℕ^{-0}` has supremum strictly below `ω` (`main.tex:351`). -/
theorem no_backward_std_ordinal_bounded (δ : ℕ) :
    ¬ ∃ K : NatMinus δ → Ordinal.{0},
      (∀ k : ℕ, K (.std (k + 1)) = K (.std k) + 1) ∧
      (⨆ k : ℕ, K (.std k)) < Ordinal.omega0 := by
  rintro ⟨K, hstep, hlt⟩
  have hge : ∀ k : ℕ, (k : Ordinal.{0}) ≤ K (.std k) := by
    intro k
    induction k with
    | zero => exact zero_le
    | succ m ih =>
      rw [hstep m, Nat.cast_add, Nat.cast_one]
      exact Order.succ_le_succ ih
  have hbdd : BddAbove (Set.range fun k : ℕ => K (.std k)) := Ordinal.bddAbove_of_small
  have homega : Ordinal.omega0 ≤ ⨆ k : ℕ, K (.std k) := by
    rw [Ordinal.omega0_le]
    intro k
    exact (hge k).trans (le_ciSup hbdd k)
  exact not_lt_of_ge homega hlt

/-- Impossibility of `BackwardOrdinalObligation δ` for EVERY `δ : ℕ` (`main.tex:343-353`):
the backward ordinal proof obligation excludes ALL infinite backward traces `ℕ^{-δ} → Σ`
(both `δ = 0` and `δ > 0`). -/
theorem backwardOrdinalObligation_impossible (δ : ℕ) :
    ¬ ∃ K : NatMinus δ → Ordinal.{0}, BackwardOrdinalObligation δ K := by
  rintro ⟨K, _, hstep, hlt⟩
  refine no_backward_std_ordinal_bounded δ ⟨K, fun k => ?_, hlt⟩
  have hne : (NatMinus.std (δ := δ) (k + 1)) ≠ NatMinus.std 0 := by
    intro h; cases h
  simpa only [NatMinus.step_std_succ] using hstep (.std (k + 1)) hne

/-- Exclusion of backward/forward traces `ℕ^{-δ+δ'}` (`main.tex:353`): no function
`K : ℕ^{-δ+δ'} → Ordinal` can satisfy the backward ordinal obligation on the embedded backward
domain `NatBidir.ofMinus δ δ'`. -/
theorem bidir_backward_obligation_impossible (δ δ' : ℕ) :
    ¬ ∃ K : NatBidir δ δ' → Ordinal.{0},
      Antitone K ∧
      (∀ n : NatMinus δ, n ≠ .std 0 →
        K (NatBidir.ofMinus δ δ' n) = K (NatBidir.ofMinus δ δ' n.step) + 1) ∧
      (⨆ k : ℕ, K (.center (-(k : ℤ)))) < Ordinal.omega0 := by
  rintro ⟨K, hanti, hstep, hlt⟩
  refine backwardOrdinalObligation_impossible δ ⟨K ∘ NatBidir.ofMinus δ δ', ?_, ?_, ?_⟩
  · intro a b hab
    exact hanti ((NatBidir.ofMinus δ δ').monotone hab)
  · intro n hn
    exact hstep n hn
  · simpa only [Function.comp_apply, NatBidir.ofMinus_std] using hlt

/-- Remaining-step ordinal counter on a finite execution of `m` loop iterations (`main.tex:353`). -/
def FiniteBackwardObligation (m : ℕ) (K : Fin (m + 1) → Ordinal.{0}) : Prop :=
  Antitone K ∧
  (∀ k : Fin (m + 1), (hk : k.val < m) → K k = K ⟨k.val + 1, by omega⟩ + 1) ∧
  K ⟨m, Nat.lt_succ_self m⟩ = 0 ∧
  (⨆ k : Fin (m + 1), K k) < Ordinal.omega0

/-- On every finite loop execution of `m` iterations, the remaining-step counter
`K(k) = m - k` satisfies `FiniteBackwardObligation m` (`main.tex:353`). -/
theorem finite_trace_backward_obligation_satisfied (m : ℕ) :
    let K : Fin (m + 1) → Ordinal.{0} := fun k => ((m - k.val : ℕ) : Ordinal.{0})
    FiniteBackwardObligation m K ∧ (⨆ k : Fin (m + 1), K k) = (m : Ordinal.{0}) := by
  intro K
  have hsup : (⨆ k : Fin (m + 1), K k) = (m : Ordinal.{0}) := by
    apply le_antisymm
    · apply ciSup_le
      intro k
      exact Nat.cast_le.mpr (Nat.sub_le m k.val)
    · have h0 : K ⟨0, Nat.succ_pos m⟩ = (m : Ordinal.{0}) := by simp [K]
      rw [← h0]
      exact le_ciSup (f := K) Ordinal.bddAbove_of_small ⟨0, Nat.succ_pos m⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hsup⟩
  · intro a b hab
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left hab m)
  · intro k hk
    dsimp only [K]
    have hsub : m - k.val = (m - (k.val + 1)) + 1 := by omega
    rw [hsub, Nat.cast_add, Nat.cast_one]
  · simp [K]
  · rw [hsup]
    exact Ordinal.natCast_lt_omega0 m

end BackwardStandardisation

/-! ### Section 12: Standard Hoare Logics (`sec:StandardHoareLogics`, `main.tex:356-362`) -/

section StandardHoareLogics

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Main theorem of Section 12 (`sec:StandardHoareLogics`, `main.tex:356-362, 376`): under the
standard trace semantics (`δ = 0`, finite traces and standard infinite traces only), BOTH
standardisation obligations are automatically satisfied for every valid Hoare loop invariant `P`:
1. The forward ordinal obligation holds with `K (.std n) = n` (`⨆ K ≤ ω`), and for every
   `n : NatPlus 0`, `α : Ordinal.{0}`, and body execution `tb ∈ ⟦body⟧*` starting in `P ∩ cond`
   with `K n = α`, the resulting state satisfies `P` and `K n.succ = α + 1`.
2. For every terminating execution length `m : ℕ`, the finite backward ordinal obligation holds
   with `K k = m - k` (`⨆ K = m < ω`). -/
theorem standard_hoare_obligations_automatic [DecidableEq Var]
    {l l' l'' : L} {cond P : Set (Env Var Val)} {body : Stmt L Var Val}
    (hs : (Stmt.loop l l' l'' cond body).WellLabeled)
    (hinv : HoareDerivable (P ∩ cond) body P) :
    (∃ K : NatPlus 0 → Ordinal.{0},
      ForwardOrdinalObligation 0 K ∧ (⨆ n : NatPlus 0, K n) ≤ Ordinal.omega0 ∧
      ∀ (n : NatPlus 0) (α : Ordinal.{0}) (tb : FinTrace (State L Var Val)),
        tb ∈ semFin body → tb.head.1 = l' → tb.last.1 = l →
        tb.head.2 ∈ P ∩ cond → K n = α → tb.last.2 ∈ P ∧ K n.succ = α + 1) ∧
    (∀ m : ℕ, ∃ K : Fin (m + 1) → Ordinal.{0}, FiniteBackwardObligation m K) := by
  rcases Stmt.wellLabeled_loop_iff.mp hs with ⟨hsb, hbat, hbafter, _, _, _, _, _⟩
  have hsound := hoareDerivable_sound hsb hinv
  constructor
  · rcases standard_forward_counter_sup with ⟨hfwd, hsup⟩
    refine ⟨_, hfwd, hsup, fun n α tb htb hbh hbl hpre hK => ?_⟩
    refine ⟨mem_alphaStd_iff.mp hsound tb (by rwa [finSet_semStd])
      (by rw [hbh, hbat]) (by rw [hbl, hbafter]) hpre, ?_⟩
    exact (hfwd.2.2 n).trans (congrArg (· + 1) hK)
  · intro m
    exact ⟨fun k => ((m - k.val : ℕ) : Ordinal.{0}),
      (finite_trace_backward_obligation_satisfied m).1⟩

end StandardHoareLogics

/-! ### Intended-domain joint non-vacuity witness -/

/-- Joint intended-domain non-vacuity witness instantiating the core semantics, Hoare logic,
ambiguity theorem, and standardisation theorems on the concrete `ℤ`-valued loop
`while x < 0 do x := x + 1`. -/
theorem joint_nonvacuity_witness :
    example1Loop.WellLabeled ∧
    HoareDerivable { ρ : Env Unit ℤ | ρ () ≤ 0 } example1Loop { ρ : Env Unit ℤ | ρ () = 0 } ∧
    (semFin example1Loop).Nonempty ∧
    (semBack 0 example1Loop).Nonempty ∧
    alphaNonstd 0 0 example1Loop (semNonstd 0 0 example1Loop) =
      alphaStd example1Loop (semStd example1Loop) ∧
    (∃ K : NatPlus 0 → Ordinal.{0}, ForwardOrdinalObligation 0 K) ∧
    (¬ ∃ K : NatPlus 1 → Ordinal.{0}, ForwardOrdinalObligation 1 K) ∧
    (¬ ∃ K : NatMinus 0 → Ordinal.{0}, BackwardOrdinalObligation 0 K) := by
  refine ⟨example1Loop_wellLabeled, example1_hoare_nonpos,
    ⟨example1FinTraceNeg 3, example1FinTraceNeg_mem_semFin 3⟩,
    ⟨example1BackTrace, example1BackTrace_mem_semBack⟩,
    alphaNonstd_semNonstd_eq_alphaStd_semStd 0 0 example1Loop_wellLabeled,
    (forwardOrdinalObligation_iff_zero 0).mpr rfl,
    fun h => by exact absurd ((forwardOrdinalObligation_iff_zero 1).mp h) (by decide),
    backwardOrdinalObligation_impossible 0⟩

end Papers.arxiv_2608_22998
