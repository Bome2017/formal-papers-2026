module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22998.HoareLogic
public import Papers.arxiv_2608_22998.NonstandardTraces
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Nonstandard Interpretation and Ambiguity of Axiomatic Semantics

Sections 8 and 9 (`sec:Nonstandard:Interpretation`, `sec:Ambiguity:Axiomatic:Semantics`,
`main.tex:236-285`) and the reviewer's Skolem-trace example (`main.tex:138-142`) of Patrick
Cousot, *Nonstandard Axiomatic Semantics* (`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.alphaNonstdLit`, `nonstdHoareTheoryLit`: literal disjunction (`∨`)
  form of `\tilde{α}_S` from `main.tex:241-247`.
- `Papers.arxiv_2608_22998.alphaNonstd`, `nonstdHoareTheory`: repaired conjunction (`∧`) form
  of `\tilde{α}_S` and `\tilde{ℋ}(ℒ)` matching the prose of `main.tex:248-254`.
- `Papers.arxiv_2608_22998.example1Loop`, `example1BackTrace`: `while x < 0 do x := x + 1;`
  and its backward nonstandard trace `… -2 -1 0` (`main.tex:265-281`).
- `Papers.arxiv_2608_22998.example2Loop`, `example2BidirTrace`: `while true do x := x + 1;`
  and its bi-infinite trace `… -2 -1 0 1 2 …` (`main.tex:282-285`).
- `Papers.arxiv_2608_22998.reviewerLoop`, `reviewerNonstdTrace`:
  `y := 0; while y = 0 do x := x + 1;` on `ℕ^{+1}` (`main.tex:138-142`).

## Main results

- `Papers.arxiv_2608_22998.nonstdHoareTheoryLit_ne_standardHoareTheory`: counterexample
  showing that the literal disjunction (`∨`) in `main.tex:244` falsifies Theorem 1 whenever
  `⟦S⟧^{-δ} = ∅` (see `README.md` `## Formalization Notes`).
- `Papers.arxiv_2608_22998.alphaNonstd_semNonstd_eq_alphaStd_semStd` and
  `nonstdHoareTheory_eq_standardHoareTheory` (Theorem 1, `th:same:theories`, `main.tex:258-262`):
  under the repaired conjunction `\tilde{α}_S` and coinductive `⟦S⟧^{\tilde{∞}}`, the standard
  and nonstandard Hoare theories coincide on all well-labeled programs.
- `Papers.arxiv_2608_22998.example1_ambiguity`, `example2_ambiguity`: concrete witnesses that
  Hoare logic cannot distinguish standard trace semantics from nonstandard trace semantics
  (`main.tex:265-285`).
-/

public section

namespace Papers.arxiv_2608_22998

universe u v w

/-! ### Literal (`∨`) vs. repaired (`∧`) nonstandard abstraction (`main.tex:236-263`) -/

section NonstandardInterpretation

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Literal nonstandard abstraction `\tilde{α}_S^{lit}(T)` from `main.tex:241-247`, where the
finite-trace and backward-trace clauses are joined by disjunction (`∨`). -/
def alphaNonstdLit (δ δ' : ℕ) (s : Stmt L Var Val)
    (T : Set (NonstdTrace δ δ' (State L Var Val))) : Set (HoareTriple Var Val) :=
  { tr | (∀ t : FinTrace (State L Var Val), NonstdTrace.fin t ∈ T →
            t.head.1 = s.atLabel → t.last.1 = s.afterLabel →
            t.head.2 ∈ tr.pre → t.last.2 ∈ tr.post) ∨
         (∀ τ : NatMinus δ → State L Var Val, NonstdTrace.back τ ∈ T →
            (τ (.std 0)).1 = s.afterLabel →
            ∀ k : ℕ, (τ (.std k)).1 = s.atLabel →
              (τ (.std k)).2 ∈ tr.pre → (τ (.std 0)).2 ∈ tr.post) }

/-- Literal nonstandard Hoare theory built from `alphaNonstdLit`. -/
def nonstdHoareTheoryLit [DecidableEq Var] (δ δ' : ℕ) : Set (HoareStmtTriple L Var Val) :=
  { t | ⟨t.pre, t.post⟩ ∈ alphaNonstdLit δ δ' t.stmt (semNonstd δ δ' t.stmt) }

/-- Counterexample showing that the literal disjunction (`∨`) at `main.tex:244` falsifies
`\tilde{ℋ}(ℒ) = ℋ(ℒ)`: for any terminating statement with no backward traces (such as `skip`
or `while false do skip`), the second disjunct is vacuous, so `{Set.univ} S {∅}` belongs to
`nonstdHoareTheoryLit` but not to `standardHoareTheory`. -/
theorem nonstdHoareTheoryLit_ne_standardHoareTheory (δ δ' : ℕ) :
    nonstdHoareTheoryLit (L := ℕ) (Var := Unit) (Val := ℤ) δ δ' ≠ standardHoareTheory := by
  intro heq
  let s : Stmt ℕ Unit ℤ := .loop 0 1 2 ∅ (.skip 1 0)
  let tr : HoareStmtTriple ℕ Unit ℤ := ⟨Set.univ, s, ∅⟩
  have hmem_lit : tr ∈ nonstdHoareTheoryLit δ δ' := by
    refine Or.inr ?_
    intro τ hτ
    rw [back_mem_semNonstd, mem_semBack_loop_iff] at hτ
    rcases hτ with ⟨_, _, _, hback, _⟩ | ⟨_, hτb, _, _, _, _, _, _⟩
    · have hstep := mem_whileBackLoop_unfold.mp hback
      rcases mem_whileBackLoopStep_iff.mp hstep with ⟨_, hcond, _⟩
      exact False.elim hcond
    · rw [semBack_skip] at hτb
      exact False.elim hτb
  rw [heq, mem_standardHoareTheory_iff, mem_alphaStd_iff] at hmem_lit
  have hfin : FinTrace.pair (0, fun _ : Unit => (0 : ℤ)) (2, fun _ : Unit => (0 : ℤ)) ∈
      semFin s := by
    rw [← semFin_loop_unfold, mem_whileFinStep_iff]
    exact Or.inl ⟨fun _ => 0, fun h => h, rfl⟩
  exact hmem_lit _ (by rwa [finSet_semStd]) rfl (by rw [FinTrace.pair_last]; rfl) trivial

/-- Repaired nonstandard abstraction `\tilde{α}_S(T)` using conjunction (`∧`), faithfully matching
the intended semantics described in prose at `main.tex:248-249`: both finite traces and standard
parts of backward nonstandard traces must satisfy `{P} S {Q}`. -/
def alphaNonstd (δ δ' : ℕ) (s : Stmt L Var Val)
    (T : Set (NonstdTrace δ δ' (State L Var Val))) : Set (HoareTriple Var Val) :=
  { tr | (∀ t : FinTrace (State L Var Val), NonstdTrace.fin t ∈ T →
            t.head.1 = s.atLabel → t.last.1 = s.afterLabel →
            t.head.2 ∈ tr.pre → t.last.2 ∈ tr.post) ∧
         (∀ τ : NatMinus δ → State L Var Val, NonstdTrace.back τ ∈ T →
            (τ (.std 0)).1 = s.afterLabel →
            ∀ k : ℕ, (τ (.std k)).1 = s.atLabel →
              (τ (.std k)).2 ∈ tr.pre → (τ (.std 0)).2 ∈ tr.post) }

/-- Repaired nonstandard Hoare logic theory
`\tilde{ℋ}(ℒ) ≜ ⋃ { \tilde{α}_S(⟦S⟧^{\tilde{∞}}) | S ∈ ℒ }`
(`def:nonstandard:Hoare:logic:theory`, `main.tex:251-254`). -/
def nonstdHoareTheory [DecidableEq Var] (δ δ' : ℕ) : Set (HoareStmtTriple L Var Val) :=
  { t | ⟨t.pre, t.post⟩ ∈ alphaNonstd δ δ' t.stmt (semNonstd δ δ' t.stmt) }

/-- Membership characterization of `alphaNonstd`. -/
theorem mem_alphaNonstd_iff {δ δ' : ℕ} {s : Stmt L Var Val}
    {T : Set (NonstdTrace δ δ' (State L Var Val))} {tr : HoareTriple Var Val} :
    tr ∈ alphaNonstd δ δ' s T ↔
      (∀ t : FinTrace (State L Var Val), NonstdTrace.fin t ∈ T →
        t.head.1 = s.atLabel → t.last.1 = s.afterLabel →
        t.head.2 ∈ tr.pre → t.last.2 ∈ tr.post) ∧
      (∀ τ : NatMinus δ → State L Var Val, NonstdTrace.back τ ∈ T →
        (τ (.std 0)).1 = s.afterLabel →
        ∀ k : ℕ, (τ (.std k)).1 = s.atLabel →
          (τ (.std k)).2 ∈ tr.pre → (τ (.std 0)).2 ∈ tr.post) := by
  rfl

/-- Per-statement equality of standard and nonstandard Hoare abstractions
(`th:same:theories`, `main.tex:258-262`): for every well-labeled statement `s`,
`\tilde{α}_s(⟦s⟧^{\tilde{∞}}) = α_s(⟦s⟧^{*∞})`. -/
theorem alphaNonstd_semNonstd_eq_alphaStd_semStd [DecidableEq Var] (δ δ' : ℕ)
    {s : Stmt L Var Val} (hs : s.WellLabeled) :
    alphaNonstd δ δ' s (semNonstd δ δ' s) = alphaStd s (semStd s) := by
  ext tr
  rw [mem_alphaNonstd_iff, mem_alphaStd_iff]
  constructor
  · intro ⟨hfin, _⟩ t ht hat hafter hpre
    rw [finSet_semStd] at ht
    exact hfin t (fin_mem_semNonstd.mpr ht) hat hafter hpre
  · intro hstd
    refine ⟨fun t ht hat hafter hpre =>
        hstd t (by rw [finSet_semStd]; exact fin_mem_semNonstd.mp ht) hat hafter hpre,
      fun τ hτ hafter k hat hpre => ?_⟩
    have hτ_back : τ ∈ semBack δ s := back_mem_semNonstd.mp hτ
    have hslice_mem : BackSeq.sliceFin (fun n => τ (.std n)) k ∈ semFin s :=
      semBack_wellLabeled_suffix hs τ hτ_back k hat
    have hres := hstd (BackSeq.sliceFin (fun n => τ (.std n)) k)
      (by rwa [finSet_semStd])
      (by rw [BackSeq.sliceFin_head]; exact hat)
      (by rw [BackSeq.sliceFin_last]; exact hafter)
      (by rw [BackSeq.sliceFin_head]; exact hpre)
    rwa [BackSeq.sliceFin_last] at hres

/-- Theorem 1 (`th:same:theories`, `main.tex:258-262`): the standard and nonstandard Hoare logic
theories coincide on all well-labeled statements of `ℒ`:
`{ t ∈ \tilde{ℋ}(ℒ) | t.stmt.WellLabeled } = { t ∈ ℋ(ℒ) | t.stmt.WellLabeled }`. -/
theorem nonstdHoareTheory_eq_standardHoareTheory [DecidableEq Var] (δ δ' : ℕ) :
    { t : HoareStmtTriple L Var Val | t ∈ nonstdHoareTheory δ δ' ∧ t.stmt.WellLabeled } =
    { t : HoareStmtTriple L Var Val | t ∈ standardHoareTheory ∧ t.stmt.WellLabeled } := by
  ext t
  simp only [Set.mem_ofPred_eq, nonstdHoareTheory, mem_standardHoareTheory_iff]
  constructor
  · rintro ⟨hmem, hwl⟩
    rw [alphaNonstd_semNonstd_eq_alphaStd_semStd δ δ' hwl] at hmem
    exact ⟨hmem, hwl⟩
  · rintro ⟨hmem, hwl⟩
    rw [← alphaNonstd_semNonstd_eq_alphaStd_semStd δ δ' hwl] at hmem
    exact ⟨hmem, hwl⟩

end NonstandardInterpretation

/-! ### Example 1: `while x < 0 do x := x + 1;` (`main.tex:265-281`) -/

/-- The loop `while^0 (x < 0) do^1 (x := x + 1) ^2` from Example 1 (`main.tex:265-281`). -/
def example1Loop : Stmt ℕ Unit ℤ :=
  .loop 0 1 2 { ρ | ρ () < 0 } (.assign 1 0 () (fun ρ => ρ () + 1))

/-- `example1Loop` is well-labeled. -/
theorem example1Loop_wellLabeled : example1Loop.WellLabeled := by
  rw [example1Loop, Stmt.wellLabeled_loop_iff]
  refine ⟨Stmt.wellLabeled_assign_iff.mpr (by decide), rfl, rfl,
    by decide, by decide, by decide, ?_, ?_⟩
  · simp [Stmt.nonExitLabels_assign]
  · simp [Stmt.mem_allLabels_iff, Stmt.nonExitLabels_assign, Stmt.afterLabel_assign]

/-- Finite trace of `example1Loop` starting at `x = -n` and terminating at `x = 0`
(`main.tex:266, 271`). -/
def example1FinTraceNeg : ℕ → FinTrace (State ℕ Unit ℤ)
  | 0 => FinTrace.pair (0, fun _ => 0) (2, fun _ => 0)
  | n + 1 =>
      FinTrace.cons (0, fun _ => -((n + 1 : ℕ) : ℤ))
        ((FinTrace.pair (1, fun _ => -((n + 1 : ℕ) : ℤ)) (0, fun _ => -(n : ℤ))).coalesce
          (example1FinTraceNeg n))

@[simp]
theorem example1FinTraceNeg_head (n : ℕ) :
    (example1FinTraceNeg n).head = (0, fun _ => -(n : ℤ)) := by
  cases n <;> simp [example1FinTraceNeg]

/-- `example1FinTraceNeg n` belongs to `⟦example1Loop⟧*` for every `n : ℕ`. -/
theorem example1FinTraceNeg_mem_semFin (n : ℕ) :
    example1FinTraceNeg n ∈ semFin example1Loop := by
  induction n with
  | zero =>
    rw [example1Loop, ← semFin_loop_unfold, mem_whileFinStep_iff]
    exact Or.inl ⟨fun _ => 0, by change ¬ ((0 : ℤ) < 0); omega, rfl⟩
  | succ k ih =>
    rw [example1Loop, ← semFin_loop_unfold, mem_whileFinStep_iff]
    refine Or.inr ⟨fun _ => -((k + 1 : ℕ) : ℤ), by change -((k + 1 : ℕ) : ℤ) < 0; omega,
      FinTrace.pair (1, fun _ => -((k + 1 : ℕ) : ℤ)) (0, fun _ => -(k : ℤ)), ?_,
      example1FinTraceNeg k, ih, rfl, by simp [FinTrace.pair_last], ?_, rfl⟩
    · rw [mem_semFin_assign_iff]
      refine ⟨fun _ => -((k + 1 : ℕ) : ℤ), ?_⟩
      apply FinTrace.ext
      · rfl
      · simp only [FinTrace.pair_tail]
        congr 1
        apply Prod.ext
        · rfl
        · funext u; cases u; simp only [Function.update_self]; push_cast; omega
    · rw [FinTrace.pair_last, example1FinTraceNeg_head]

/-- For every `n : ℕ`, the immediate-exit trace starting at `x = n` belongs to
`⟦example1Loop⟧*` (`main.tex:266, 273`). -/
theorem example1FinTraceNonneg_mem_semFin (n : ℕ) :
    FinTrace.pair (0, fun _ : Unit => (n : ℤ)) (2, fun _ : Unit => (n : ℤ)) ∈
      semFin example1Loop := by
  rw [example1Loop, ← semFin_loop_unfold, mem_whileFinStep_iff]
  exact Or.inl ⟨fun _ => (n : ℤ), by change ¬ (((n : ℤ)) < 0); omega, rfl⟩

/-- `example1Loop` always terminates on `ℤ` (`⟦example1Loop⟧^∞ = ∅`, `main.tex:266`). -/
theorem example1Loop_semInf_empty : semInf example1Loop = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  have hstep_gen : ∀ m : ℕ, ∀ t ∈ semInf example1Loop,
      (t 0).2 () < 0 → (-(t 0).2 ()).toNat = m → False := by
    intro m
    induction m with
    | zero =>
      intro t _ hneg h0
      omega
    | succ k ih =>
      intro t ht hneg hval
      have hu : t ∈ whileInfStep 0 1 { ρ | ρ () < 0 }
          (semFin (.assign 1 0 () (fun ρ => ρ () + 1)))
          (semInf (.assign 1 0 () (fun ρ => ρ () + 1))) (semInf example1Loop) := by
        rw [example1Loop] at ht ⊢
        rwa [semInf_loop_unfold]
      rcases mem_whileInfStep_iff.mp hu with
        ⟨ρ, hcond, tb, htb, tr, htr, hbh, _, hjoin, rfl⟩ | ⟨_, _, _, htb, _, _⟩
      · rw [mem_semFin_assign_iff] at htb
        rcases htb with ⟨ρb, rfl⟩
        have hρb : ρb = ρ := congrArg Prod.snd hbh
        subst hρb
        have htr0 : (tr 0).2 () = ρb () + 1 := by
          rw [hjoin, FinTrace.pair_last]
          simp [Function.update_self]
        have htr_u : tr ∈ whileInfStep 0 1 { ρ | ρ () < 0 }
            (semFin (.assign 1 0 () (fun ρ => ρ () + 1)))
            (semInf (.assign 1 0 () (fun ρ => ρ () + 1))) (semInf example1Loop) := by
          rw [example1Loop] at htr ⊢
          rwa [semInf_loop_unfold]
        have htr_neg : (tr 0).2 () < 0 := by
          rcases mem_whileInfStep_iff.mp htr_u with
            ⟨ρ', hcond', _, _, _, _, _, _, _, heq'⟩ | ⟨_, _, _, htb', _, _⟩
          · rw [heq', InfTrace.cons_zero]
            exact hcond'
          · rw [semInf_assign] at htb'; exact False.elim htb'
        simp only [InfTrace.cons_zero] at hval hneg
        exact ih tr htr htr_neg (by rw [htr0]; omega)
      · rw [semInf_assign] at htb; exact htb
  have hu : t ∈ whileInfStep 0 1 { ρ | ρ () < 0 }
      (semFin (.assign 1 0 () (fun ρ => ρ () + 1)))
      (semInf (.assign 1 0 () (fun ρ => ρ () + 1))) (semInf example1Loop) := by
    rw [example1Loop] at ht ⊢
    rwa [semInf_loop_unfold]
  rcases mem_whileInfStep_iff.mp hu with
    ⟨ρ, hcond, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, htb, _, _⟩
  · exact hstep_gen (-(ρ ())).toNat _ ht (by rwa [InfTrace.cons_zero])
      (by rw [InfTrace.cons_zero])
  · rw [semInf_assign] at htb; exact htb

/-- Hoare derivation for the interval invariant `[-n, 0]` (`main.tex:272-273`). -/
theorem example1_hoare_interval (n : ℕ) :
    HoareDerivable { ρ : Env Unit ℤ | -(n : ℤ) ≤ ρ () ∧ ρ () ≤ 0 } example1Loop
      { ρ : Env Unit ℤ | ρ () = 0 } := by
  have hbody : HoareDerivable
      ({ ρ : Env Unit ℤ | -(n : ℤ) ≤ ρ () ∧ ρ () ≤ 0 } ∩ { ρ | ρ () < 0 })
      (.assign 1 0 () (fun ρ => ρ () + 1))
      { ρ : Env Unit ℤ | -(n : ℤ) ≤ ρ () ∧ ρ () ≤ 0 } := by
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ 1 0 () _) ?_
    rintro ρ' ⟨ρ, ⟨⟨hlo, _⟩, hneg⟩, rfl⟩
    change -(n : ℤ) ≤ Function.update ρ () (ρ () + 1) () ∧
      Function.update ρ () (ρ () + 1) () ≤ 0
    simp only [Function.update_self]
    change ρ () < 0 at hneg
    omega
  refine HoareDerivable.conseq_right (HoareDerivable.loop hbody) ?_
  rintro ρ ⟨hnot, _, hhi⟩
  change ¬ (ρ () < 0) at hnot
  change ρ () = 0
  omega

/-- Hoare derivation `{x = n} while x < 0 do x := x + 1 {x = n}` for `n : ℕ` (`main.tex:273`). -/
theorem example1_hoare_nonneg (n : ℕ) :
    HoareDerivable { ρ : Env Unit ℤ | ρ () = (n : ℤ) } example1Loop
      { ρ : Env Unit ℤ | ρ () = (n : ℤ) } := by
  have hbody : HoareDerivable
      ({ ρ : Env Unit ℤ | ρ () = (n : ℤ) } ∩ { ρ | ρ () < 0 })
      (.assign 1 0 () (fun ρ => ρ () + 1))
      { ρ : Env Unit ℤ | ρ () = (n : ℤ) } := by
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ 1 0 () _) ?_
    rintro ρ' ⟨ρ, ⟨heq, hneg⟩, rfl⟩
    change ρ () = (n : ℤ) at heq
    change ρ () < 0 at hneg
    omega
  refine HoareDerivable.conseq_right (HoareDerivable.loop hbody) ?_
  rintro ρ ⟨_, heq⟩
  exact heq

/-- Hoare derivation `{x ≤ 0} while x < 0 do x := x + 1 {x = 0}` corresponding to the nonstandard
backward trace `… -2 -1 0` (`main.tex:275`). -/
theorem example1_hoare_nonpos :
    HoareDerivable { ρ : Env Unit ℤ | ρ () ≤ 0 } example1Loop
      { ρ : Env Unit ℤ | ρ () = 0 } := by
  have hbody : HoareDerivable
      ({ ρ : Env Unit ℤ | ρ () ≤ 0 } ∩ { ρ | ρ () < 0 })
      (.assign 1 0 () (fun ρ => ρ () + 1))
      { ρ : Env Unit ℤ | ρ () ≤ 0 } := by
    refine HoareDerivable.conseq_right (HoareDerivable.assign _ 1 0 () _) ?_
    rintro ρ' ⟨ρ, ⟨_, hneg⟩, rfl⟩
    change Function.update ρ () (ρ () + 1) () ≤ 0
    simp only [Function.update_self]
    change ρ () < 0 at hneg
    omega
  refine HoareDerivable.conseq_right (HoareDerivable.loop hbody) ?_
  rintro ρ ⟨hnot, hhi⟩
  change ¬ (ρ () < 0) at hnot
  change ρ () ≤ 0 at hhi
  change ρ () = 0
  omega

/-- Backward nonstandard trace `… ⟨0, -2⟩ ⟨1, -2⟩ ⟨0, -1⟩ ⟨1, -1⟩ ⟨0, 0⟩ ⟨2, 0⟩` on `ℕ^{-0}`
that never starts and terminates at `x = 0` (`main.tex:275`). -/
def example1BackTrace : NatMinus 0 → State ℕ Unit ℤ
  | .nonstd i _ => i.elim0
  | .std 0 => (2, fun _ => 0)
  | .std (n + 1) => (n % 2, fun _ => -(((n + 1) / 2 : ℕ) : ℤ))

/-- Helper backward loop prefix ending at `(0, m)` for `m ≤ 0`. -/
private def example1BackLoopSeq (m : ℤ) : BackSeq (State ℕ Unit ℤ) :=
  fun n => (n % 2, fun _ => m - (((n + 1) / 2 : ℕ) : ℤ))

/-- `example1BackTrace` belongs to `⟦example1Loop⟧^{-0}` (`main.tex:275-277`). -/
theorem example1BackTrace_mem_semBack :
    example1BackTrace ∈ semBack 0 example1Loop := by
  rw [example1Loop, mem_semBack_loop_iff]
  refine Or.inl ⟨fun _ => 0, by change ¬ ((0 : ℤ) < 0); omega, ?_, ?_, fun i => i.elim0⟩
  · intro i
    rcases i with ⟨k, hk⟩
    have hk2 : k < 2 := by simpa [FinTrace.pair_length] using hk
    interval_cases k
    · rw [FinTrace.get_zero]; simp [example1BackTrace]
    · rw [FinTrace.get_succ _ 0 (by simp)]; simp [example1BackTrace]
  · set X : Set (BackSeq (State ℕ Unit ℤ)) :=
      { τ | ∃ m : ℤ, m ≤ 0 ∧ τ = example1BackLoopSeq m }
    have hX : X ⊆ whileBackLoopStep 0 1 { ρ | ρ () < 0 }
        (semFin (.assign 1 0 () (fun ρ => ρ () + 1))) X := by
      rintro τ ⟨m, hm, rfl⟩
      rw [mem_whileBackLoopStep_iff]
      refine ⟨fun _ => m - 1, by change m - 1 < 0; omega,
        FinTrace.pair (1, fun _ => m - 1) (0, fun _ => m), ?_,
        rfl, by simp [FinTrace.pair_last], ?_, ?_⟩
      · rw [mem_semFin_assign_iff]
        refine ⟨fun _ => m - 1, ?_⟩
        apply FinTrace.ext
        · rfl
        · simp only [FinTrace.pair_tail]
          congr 1
          apply Prod.ext
          · rfl
          · funext u; cases u; simp only [Function.update_self]; omega
      · intro i
        rcases i with ⟨k, hk⟩
        have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
        interval_cases k
        · rw [FinTrace.get_zero]
          simp only [FinTrace.cons_tail, FinTrace.pair_tail, List.length_cons, List.length_nil,
            Nat.sub_zero, FinTrace.cons_head, example1BackLoopSeq]
          exact Prod.ext rfl (funext fun _ => by dsimp only; omega)
        · rw [FinTrace.get_succ _ 0 (by simp)]
          simp only [FinTrace.cons_tail, FinTrace.pair_tail, List.length_cons, List.length_nil,
            FinTrace.pair_head, List.getElem_cons_zero, example1BackLoopSeq]
          exact Prod.ext rfl (funext fun _ => by dsimp only; omega)
        · rw [FinTrace.get_succ _ 1 (by simp)]
          simp only [FinTrace.cons_tail, FinTrace.pair_tail, List.length_cons, List.length_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, example1BackLoopSeq]
          exact Prod.ext rfl (funext fun _ => by dsimp only; omega)
      · refine ⟨m - 1, by omega, ?_⟩
        funext n
        simp only [BackSeq.dropBack_apply, FinTrace.pair_tail, List.length_singleton,
          example1BackLoopSeq]
        apply Prod.ext
        · omega
        · funext u
          have hdiv : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
          rw [hdiv]
          push_cast
          omega
    have hdrop_eq : BackSeq.dropBack 1 (fun n => example1BackTrace (.std n)) =
        example1BackLoopSeq 0 := by
      funext n
      simp only [BackSeq.dropBack_apply, example1BackTrace, example1BackLoopSeq]
      apply Prod.ext
      · rfl
      · funext u
        simp
    rw [hdrop_eq]
    exact le_whileBackLoop hX ⟨0, le_rfl, rfl⟩

/-- Ambiguity summary for Example 1 (`main.tex:277`): `example1Loop` has no standard infinite
traces (`semInf = ∅`), yet possesses a genuine nonstandard backward trace (`example1BackTrace ∈
semBack 0`), while its standard and nonstandard Hoare theories are identical. -/
theorem example1_ambiguity :
    semInf example1Loop = ∅ ∧
    (semBack 0 example1Loop).Nonempty ∧
    alphaNonstd 0 0 example1Loop (semNonstd 0 0 example1Loop) =
      alphaStd example1Loop (semStd example1Loop) :=
  ⟨example1Loop_semInf_empty,
   ⟨example1BackTrace, example1BackTrace_mem_semBack⟩,
   alphaNonstd_semNonstd_eq_alphaStd_semStd 0 0 example1Loop_wellLabeled⟩

/-! ### Example 2: `while true do x := x + 1;` (`main.tex:282-285`) -/

/-- The loop `while^0 true do^1 (x := x + 1) ^2` from Example 2 (`main.tex:282-285`). -/
def example2Loop : Stmt ℕ Unit ℤ :=
  .loop 0 1 2 Set.univ (.assign 1 0 () (fun ρ => ρ () + 1))

/-- `example2Loop` is well-labeled. -/
theorem example2Loop_wellLabeled : example2Loop.WellLabeled := by
  rw [example2Loop, Stmt.wellLabeled_loop_iff]
  refine ⟨Stmt.wellLabeled_assign_iff.mpr (by decide), rfl, rfl,
    by decide, by decide, by decide, ?_, ?_⟩
  · simp [Stmt.nonExitLabels_assign]
  · simp [Stmt.mem_allLabels_iff, Stmt.nonExitLabels_assign, Stmt.afterLabel_assign]

/-- `example2Loop` never terminates (`⟦example2Loop⟧* = ∅`). -/
theorem example2Loop_semFin_empty : semFin example2Loop = ∅ := by
  ext t
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ht
  suffices ∀ n : ℕ, ∀ t : FinTrace (State ℕ Unit ℤ),
      t.length = n → t ∉ semFin example2Loop from
    this t.length t rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hlen hmem
    rw [example2Loop, ← semFin_loop_unfold, mem_whileFinStep_iff] at hmem
    rcases hmem with ⟨_, hnot, _⟩ | ⟨_, _, tb, _, tr, htr, _, _, _, rfl⟩
    · exact hnot trivial
    · have hlt : tr.length < n := by
        rw [← hlen, FinTrace.cons_length, FinTrace.coalesce_length,
          FinTrace.length_eq_succ, FinTrace.length_eq_succ]
        omega
      exact ih tr.length hlt tr rfl htr

/-- Standard infinite trace `n, n+1, n+2, …` of `example2Loop` (`main.tex:283`). -/
def example2InfTrace (n : ℤ) : InfTrace (State ℕ Unit ℤ) :=
  fun k => (k % 2, fun _ => n + (k / 2 : ℕ))

/-- `example2InfTrace n` belongs to `⟦example2Loop⟧^∞` for every `n : ℤ`. -/
theorem example2InfTrace_mem_semInf (n : ℤ) :
    example2InfTrace n ∈ semInf example2Loop := by
  set S : Set (InfTrace (State ℕ Unit ℤ)) := { t | ∃ m : ℤ, t = example2InfTrace m }
  have hS : S ⊆ whileInfStep 0 1 Set.univ
      (semFin (.assign 1 0 () (fun ρ => ρ () + 1)))
      (semInf (.assign 1 0 () (fun ρ => ρ () + 1))) S := by
    rintro t ⟨m, rfl⟩
    rw [mem_whileInfStep_iff]
    refine Or.inl ⟨fun _ => m, trivial, FinTrace.pair (1, fun _ => m) (0, fun _ => m + 1), ?_,
      example2InfTrace (m + 1), ⟨m + 1, rfl⟩, rfl, by simp [FinTrace.pair_last], ?_, ?_⟩
    · rw [mem_semFin_assign_iff]
      refine ⟨fun _ => m, ?_⟩
      apply FinTrace.ext
      · rfl
      · simp only [FinTrace.pair_tail]
        congr 1
    · rw [FinTrace.pair_last]
      exact Prod.ext rfl (funext fun _ => by simp [example2InfTrace])
    · funext k
      cases k with
      | zero =>
        rw [InfTrace.cons_zero]
        exact Prod.ext rfl (funext fun _ => by simp [example2InfTrace])
      | succ k' =>
        rw [InfTrace.cons_succ]
        cases k' with
        | zero =>
          rw [FinTrace.coalesceInf_zero]
          exact Prod.ext rfl (funext fun _ => by simp [example2InfTrace])
        | succ k'' =>
          rw [FinTrace.coalesceInf_pair_succ]
          cases k'' with
          | zero =>
            rw [InfTrace.cons_zero]
            exact Prod.ext rfl (funext fun _ => by simp [example2InfTrace])
          | succ k''' =>
            rw [InfTrace.cons_succ, InfTrace.tail_apply]
            apply Prod.ext
            · simp only [example2InfTrace]; omega
            · funext u
              simp only [example2InfTrace]
              have hdiv : (k''' + 3) / 2 = (k''' + 1) / 2 + 1 := by omega
              rw [hdiv]
              push_cast
              omega
  rw [example2Loop, semInf_loop_eq_gfp]
  exact OrderHom.le_gfp _ hS ⟨n, rfl⟩

/-- Nonstandard backward/forward trace `… -2 -1 0 1 2 …` on `ℕ^{-0+0}` (`main.tex:283`). -/
def example2BidirTrace : NatBidir 0 0 → State ℕ Unit ℤ :=
  NatBidir.glue
    (fun
      | .nonstd i _ => i.elim0
      | .std n => example1BackLoopSeq 0 n)
    (fun
      | .nonstd i _ => i.elim0
      | .std n => example2InfTrace 0 n)

/-- `example2BidirTrace` belongs to `⟦example2Loop⟧^{-0+0}` (`main.tex:283`). -/
theorem example2BidirTrace_mem_semBidir :
    example2BidirTrace ∈ semBidir 0 0 example2Loop := by
  rw [example2Loop, mem_semBidir_loop_iff]
  right
  let τ₁ : NatMinus 0 → State ℕ Unit ℤ := fun
    | .nonstd i _ => i.elim0
    | .std n => example1BackLoopSeq 0 n
  let τ₂ : NatPlus 0 → State ℕ Unit ℤ := fun
    | .nonstd i _ => i.elim0
    | .std n => example2InfTrace 0 n
  have hτ₁ : τ₁ ∈ semBackLoop 0 0 1 Set.univ (.assign 1 0 () (fun ρ => ρ () + 1)) := by
    rw [mem_semBackLoop_iff]
    refine ⟨?_, fun i => i.elim0⟩
    set X : Set (BackSeq (State ℕ Unit ℤ)) := { τ | ∃ m : ℤ, τ = example1BackLoopSeq m }
    have hX : X ⊆ whileBackLoopStep 0 1 Set.univ
        (semFin (.assign 1 0 () (fun ρ => ρ () + 1))) X := by
      rintro τ ⟨m, rfl⟩
      rw [mem_whileBackLoopStep_iff]
      refine ⟨fun _ => m - 1, trivial,
        FinTrace.pair (1, fun _ => m - 1) (0, fun _ => m), ?_,
        rfl, by simp [FinTrace.pair_last], ?_, ?_⟩
      · rw [mem_semFin_assign_iff]
        refine ⟨fun _ => m - 1, ?_⟩
        apply FinTrace.ext
        · rfl
        · simp only [FinTrace.pair_tail]
          congr 1
          apply Prod.ext
          · rfl
          · funext u; cases u; simp only [Function.update_self]; omega
      · intro i
        rcases i with ⟨k, hk⟩
        have hk3 : k < 3 := by simpa [FinTrace.cons_length, FinTrace.pair_length] using hk
        interval_cases k
        · rw [FinTrace.get_zero]
          simp only [FinTrace.cons_tail, FinTrace.pair_tail, List.length_cons, List.length_nil,
            Nat.sub_zero, FinTrace.cons_head, example1BackLoopSeq]
          exact Prod.ext rfl (funext fun _ => by dsimp only; omega)
        · rw [FinTrace.get_succ _ 0 (by simp)]
          simp only [FinTrace.cons_tail, FinTrace.pair_tail, List.length_cons, List.length_nil,
            FinTrace.pair_head, List.getElem_cons_zero, example1BackLoopSeq]
          exact Prod.ext rfl (funext fun _ => by dsimp only; omega)
        · rw [FinTrace.get_succ _ 1 (by simp)]
          simp only [FinTrace.cons_tail, FinTrace.pair_tail, List.length_cons, List.length_nil,
            List.getElem_cons_succ, List.getElem_cons_zero, example1BackLoopSeq]
          exact Prod.ext rfl (funext fun _ => by dsimp only; omega)
      · refine ⟨m - 1, ?_⟩
        funext n
        simp only [BackSeq.dropBack_apply, FinTrace.pair_tail, List.length_singleton,
          example1BackLoopSeq]
        apply Prod.ext
        · omega
        · funext u
          have hdiv : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
          rw [hdiv]
          push_cast
          omega
    exact le_whileBackLoop hX ⟨0, rfl⟩
  have hτ₂ : τ₂ ∈ semFwd 0 example2Loop := by
    rw [semFwd_zero_iff_semInf]
    exact example2InfTrace_mem_semInf 0
  refine ⟨τ₁, hτ₁, τ₂, hτ₂, fun _ => 0, ?_, ?_, rfl⟩
  · exact Prod.ext rfl (funext fun _ => by simp [τ₁, example1BackLoopSeq])
  · exact Prod.ext rfl (funext fun _ => by simp [τ₂, example2InfTrace])

/-- Ambiguity summary for Example 2 (`main.tex:282-285`): `example2Loop` has standard infinite
traces and nonstandard bi-infinite traces (`example2BidirTrace`), both satisfying the Hoare
invariants, while its standard and nonstandard Hoare theories are identical. -/
theorem example2_ambiguity :
    (semInf example2Loop).Nonempty ∧
    (semBidir 0 0 example2Loop).Nonempty ∧
    alphaNonstd 0 0 example2Loop (semNonstd 0 0 example2Loop) =
      alphaStd example2Loop (semStd example2Loop) :=
  ⟨⟨example2InfTrace 0, example2InfTrace_mem_semInf 0⟩,
   ⟨example2BidirTrace, example2BidirTrace_mem_semBidir⟩,
   alphaNonstd_semNonstd_eq_alphaStd_semStd 0 0 example2Loop_wellLabeled⟩

/-! ### Reviewer's Skolem-domain example (`main.tex:138-142`) -/

/-- The loop `while^0 (y = 0) do^1 (x := x + 1) ^2` from the reviewer's example
(`main.tex:138-142`), where `false` is variable `x` and `true` is variable `y`. -/
def reviewerLoop : Stmt ℕ Bool ℤ :=
  .loop 0 1 2 { ρ | ρ true = 0 } (.assign 1 0 false (fun ρ => ρ false + 1))

/-- Skolem-domain trace (`ℕ^{+1} → State`) where `y = 0` and `x` increments on standard points
`0, 1, 2, …`, while on the nonstandard copy `y` takes an arbitrary positive constant `c > 0`
(`main.tex:138-142`). -/
def reviewerNonstdTrace (c : ℤ) : NatPlus 1 → State ℕ Bool ℤ
  | .std k => (k % 2, fun b => if b then 0 else (k / 2 : ℕ))
  | .nonstd _ z => (0, fun b => if b then c else z)

/-- On every standard index `std k`, `reviewerNonstdTrace c` has `y = 0` and forms a valid
standard infinite trace of `reviewerLoop`, while on every nonstandard index `nonstd 0 z` it has
`y = c` (`main.tex:138-142`). -/
theorem reviewerNonstdTrace_spec (c : ℤ) :
    (fun k => reviewerNonstdTrace c (.std k)) ∈ semInf reviewerLoop ∧
    (∀ k : ℕ, (reviewerNonstdTrace c (.std k)).2 true = 0) ∧
    (∀ z : ℤ, (reviewerNonstdTrace c (.nonstd 0 z)).2 true = c) := by
  refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
  let tr : ℕ → InfTrace (State ℕ Bool ℤ) :=
    fun m k => (k % 2, fun b => if b then 0 else ((m + k / 2 : ℕ) : ℤ))
  set S : Set (InfTrace (State ℕ Bool ℤ)) := { t | ∃ m : ℕ, t = tr m }
  have hS : S ⊆ whileInfStep 0 1 { ρ | ρ true = 0 }
      (semFin (.assign 1 0 false (fun ρ => ρ false + 1)))
      (semInf (.assign 1 0 false (fun ρ => ρ false + 1))) S := by
    rintro t ⟨m, rfl⟩
    rw [mem_whileInfStep_iff]
    let ρm : Env Bool ℤ := fun b => if b then 0 else (m : ℤ)
    let ρm' : Env Bool ℤ := fun b => if b then 0 else ((m + 1 : ℕ) : ℤ)
    refine Or.inl ⟨ρm, rfl, FinTrace.pair (1, ρm) (0, ρm'), ?_, tr (m + 1), ⟨m + 1, rfl⟩,
      rfl, by simp [FinTrace.pair_last], ?_, ?_⟩
    · rw [mem_semFin_assign_iff]
      refine ⟨ρm, ?_⟩
      apply FinTrace.ext
      · rfl
      · simp only [FinTrace.pair_tail]
        congr 1
        apply Prod.ext
        · rfl
        · funext b
          cases b <;> simp [ρm, ρm']
    · rw [FinTrace.pair_last]
    · funext k
      cases k with
      | zero =>
        rw [InfTrace.cons_zero]
        exact Prod.ext rfl (funext fun b => by cases b <;> simp [tr, ρm])
      | succ k' =>
        rw [InfTrace.cons_succ]
        cases k' with
        | zero =>
          rw [FinTrace.coalesceInf_zero]
          exact Prod.ext rfl (funext fun b => by cases b <;> simp [tr, ρm])
        | succ k'' =>
          rw [FinTrace.coalesceInf_pair_succ]
          cases k'' with
          | zero =>
            rw [InfTrace.cons_zero]
          | succ k''' =>
            rw [InfTrace.cons_succ, InfTrace.tail_apply]
            apply Prod.ext
            · simp only [tr]; omega
            · funext b
              cases b with
              | true => rfl
              | false =>
                simp only [tr]
                have hdiv : (k''' + 3) / 2 = (k''' + 1) / 2 + 1 := by omega
                rw [hdiv]
                push_cast
                omega
  have htr0 : (fun k => reviewerNonstdTrace c (.std k)) = tr 0 := by
    funext k
    exact Prod.ext rfl (funext fun b => by cases b <;> simp [reviewerNonstdTrace, tr])
  rw [htr0, reviewerLoop, semInf_loop_eq_gfp]
  exact OrderHom.le_gfp _ hS ⟨0, rfl⟩

end Papers.arxiv_2608_22998
