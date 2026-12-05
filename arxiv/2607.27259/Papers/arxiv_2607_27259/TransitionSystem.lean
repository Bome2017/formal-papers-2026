module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Yang, Wenji Fang, Chen Chen, Zhiyao
   Xie, Hongce Zhang, "CircuitProver: Agentic Lean 4 Theorem Proving with Reusable Circuit Proof
   Library for Hardware Verification", arXiv:2607.27259, https://arxiv.org/abs/2607.27259.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic

/-!
# Parameterized Hardware Transition Systems

This module formalizes the parameterized hardware transition-system representation
`D = (P, I, O, R, T)` from Section `Methodology` (`main.tex:372-386`) of `arXiv:2607.27259`
together with the combinational and sequential inductive-invariant verification principles
(`main.tex:478-483`), connected directly to `Cslib.LTS`.

## Main definitions

- `Papers.arxiv_2607_27259.ParameterizedHardware`: parameterized deterministic synchronous
  hardware design `D = (P, I, O, R, T)` with explicit initial register state.
- `Papers.arxiv_2607_27259.ParameterizedHardware.toLTS`: induced `Cslib.LTS` over register
  states and input-output pairs.
- `Papers.arxiv_2607_27259.ParameterizedHardware.combinational`: stateless specialization for
  combinational circuits.
- `Papers.arxiv_2607_27259.ParameterizedHardware.IsInductiveInvariant`: one-step inductive
  invariant predicate over register states.

## Main results

- `Papers.arxiv_2607_27259.ParameterizedHardware.toLTS_deterministic`: synchronous hardware
  transitions yield a `Cslib.LTS.Deterministic` labelled transition system.
- `Papers.arxiv_2607_27259.ParameterizedHardware.canReach_iff_exists_runReg`: reachable states
  in `toLTS` coincide with states reached by finite input sequences.
- `Papers.arxiv_2607_27259.ParameterizedHardware.inductive_invariant_reachable`: one-step
  inductive invariants hold on all reachable states via `Cslib.LTS.mtrInv_of_trInv`.
- `Papers.arxiv_2607_27259.ParameterizedHardware.temporal_safety_of_inductive`: combining an
  inductive invariant with a local one-step output proof yields global cycle-level safety.
-/

public section

namespace Papers.arxiv_2607_27259

universe u v w x

/-- A parameterized synchronous hardware design `D = (P, I, O, R, T)` (`main.tex:374`) with
design parameter type `P`, parameter-indexed input/output interfaces `I`/`O`, register state
space `R`, initial register state `init`, and deterministic one-cycle transition `step`. -/
@[ext]
structure ParameterizedHardware {P : Type u} (I : P → Type v) (O : P → Type w)
    (R : P → Type x) where
  /-- Initial register valuation at cycle `0`. -/
  init : (p : P) → R p
  /-- Deterministic one-cycle transition function `T` mapping current registers and inputs to
  current-cycle outputs and next-cycle registers. -/
  step : (p : P) → R p → I p → O p × R p

namespace ParameterizedHardware

section General

variable {P : Type u} {I : P → Type v} {O : P → Type w} {R : P → Type x}

/-- The `Cslib.LTS` induced by fixing a design parameter `p : P`, with register states `R p` as
states and input-output pairs `(i, o)` as transition labels. -/
def toLTS (D : ParameterizedHardware I O R) (p : P) : Cslib.LTS (R p) (I p × O p) where
  Tr r io r' := D.step p r io.1 = (io.2, r')

/-- Characterization of single-step transitions in `D.toLTS p`. -/
theorem toLTS_tr_iff (D : ParameterizedHardware I O R) (p : P)
    (r r' : R p) (i : I p) (o : O p) :
    (D.toLTS p).Tr r (i, o) r' ↔ D.step p r i = (o, r') := by
  rfl

/-- Every instantiated `ParameterizedHardware` transition system is deterministic in the sense of
`Cslib.LTS.Deterministic`. -/
theorem toLTS_deterministic (D : ParameterizedHardware I O R) (p : P) :
    (D.toLTS p).Deterministic := by
  refine ⟨fun r io r₁ r₂ h₁ h₂ ↦ ?_⟩
  rw [toLTS_tr_iff] at h₁ h₂
  have hEq : (io.2, r₁) = (io.2, r₂) := h₁.symm.trans h₂
  exact (Prod.mk.inj hEq).2

/-- Multi-cycle register state reached from an arbitrary starting register state `r` along a finite
list of inputs `inputs`. -/
def runRegFrom (D : ParameterizedHardware I O R) (p : P)
    (r : R p) (inputs : List (I p)) : R p :=
  inputs.foldl (fun st i ↦ (D.step p st i).2) r

/-- Multi-cycle register state reached from `D.init p` along a finite list of inputs `inputs`. -/
def runReg (D : ParameterizedHardware I O R) (p : P) (inputs : List (I p)) : R p :=
  D.runRegFrom p (D.init p) inputs

/-- Input-output trace emitted when running `D` from register state `r` over `inputs`. -/
def runTraceFrom (D : ParameterizedHardware I O R) (p : P) :
    R p → List (I p) → List (I p × O p)
  | _, [] => []
  | r, i :: is =>
    let res := D.step p r i
    (i, res.1) :: D.runTraceFrom p res.2 is

/-- Input-output trace emitted when running `D` from `D.init p` over `inputs`. -/
def runTrace (D : ParameterizedHardware I O R) (p : P) (inputs : List (I p)) :
    List (I p × O p) :=
  D.runTraceFrom p (D.init p) inputs

/-- Running `runRegFrom` on an empty input list leaves the register state unchanged. -/
@[simp]
theorem runRegFrom_nil (D : ParameterizedHardware I O R) (p : P) (r : R p) :
    D.runRegFrom p r [] = r := by
  rfl

/-- Running `runRegFrom` on a cons list advances one cycle then continues. -/
@[simp]
theorem runRegFrom_cons (D : ParameterizedHardware I O R) (p : P)
    (r : R p) (i : I p) (is : List (I p)) :
    D.runRegFrom p r (i :: is) = D.runRegFrom p (D.step p r i).2 is := by
  rfl

/-- Running `runReg` on an empty input list stays at `D.init p`. -/
@[simp]
theorem runReg_nil (D : ParameterizedHardware I O R) (p : P) :
    D.runReg p [] = D.init p := by
  rfl

/-- Multi-cycle register execution composes over concatenated input lists. -/
theorem runRegFrom_append (D : ParameterizedHardware I O R) (p : P)
    (r : R p) (is₁ is₂ : List (I p)) :
    D.runRegFrom p r (is₁ ++ is₂) = D.runRegFrom p (D.runRegFrom p r is₁) is₂ := by
  simp only [runRegFrom, List.foldl_append]

/-- Running `runTraceFrom` on an empty input list produces an empty trace. -/
@[simp]
theorem runTraceFrom_nil (D : ParameterizedHardware I O R) (p : P) (r : R p) :
    D.runTraceFrom p r [] = [] := by
  rfl

/-- Running `runTraceFrom` on a cons list emits the first cycle's I/O pair and recurses. -/
@[simp]
theorem runTraceFrom_cons (D : ParameterizedHardware I O R) (p : P)
    (r : R p) (i : I p) (is : List (I p)) :
    D.runTraceFrom p r (i :: is) =
      (i, (D.step p r i).1) :: D.runTraceFrom p (D.step p r i).2 is := by
  rfl

/-- Executing `inputs` from register state `r` witnesses a multi-step transition in `D.toLTS p`. -/
theorem mtr_runTraceFrom (D : ParameterizedHardware I O R) (p : P)
    (r : R p) (inputs : List (I p)) :
    (D.toLTS p).MTr r (D.runTraceFrom p r inputs) (D.runRegFrom p r inputs) := by
  induction inputs generalizing r with
  | nil =>
    exact Cslib.LTS.MTr.refl
  | cons i is ih =>
    simp only [runTraceFrom_cons, runRegFrom_cons]
    exact Cslib.LTS.MTr.stepL (Prod.mk.eta.symm) (ih (D.step p r i).2)

/-- Executing `inputs` from `D.init p` witnesses a multi-step transition in `D.toLTS p`. -/
theorem mtr_runTrace (D : ParameterizedHardware I O R) (p : P) (inputs : List (I p)) :
    (D.toLTS p).MTr (D.init p) (D.runTrace p inputs) (D.runReg p inputs) :=
  D.mtr_runTraceFrom p (D.init p) inputs

/-- Every multi-step transition in `D.toLTS p` follows `runRegFrom` along its projected inputs. -/
theorem runRegFrom_eq_of_mtr (D : ParameterizedHardware I O R) (p : P)
    {r r' : R p} {tr : List (I p × O p)} (h : (D.toLTS p).MTr r tr r') :
    D.runRegFrom p r (tr.map Prod.fst) = r' := by
  induction h with
  | refl =>
    rfl
  | @stepL r₁ io r₂ tr' r₃ htr _ ih =>
    rw [toLTS_tr_iff] at htr
    simp only [List.map_cons, runRegFrom_cons, htr]
    exact ih

/-- Every register state reached by `runReg` is reachable from `D.init p` in `D.toLTS p`. -/
theorem canReach_runReg (D : ParameterizedHardware I O R) (p : P) (inputs : List (I p)) :
    (D.toLTS p).CanReach (D.init p) (D.runReg p inputs) :=
  ⟨D.runTrace p inputs, D.mtr_runTrace p inputs⟩

/-- Reachability from `D.init p` in `D.toLTS p` is equivalent to reachability by a finite input
sequence under `runReg`. -/
theorem canReach_iff_exists_runReg (D : ParameterizedHardware I O R) (p : P) (r : R p) :
    (D.toLTS p).CanReach (D.init p) r ↔ ∃ inputs : List (I p), D.runReg p inputs = r := by
  constructor
  · rintro ⟨tr, hmtr⟩
    exact ⟨tr.map Prod.fst, D.runRegFrom_eq_of_mtr p hmtr⟩
  · rintro ⟨inputs, rfl⟩
    exact D.canReach_runReg p inputs

/-- Register state at clock cycle `t` under an infinite input stream `inputs : ℕ → I p`. -/
def regAt (D : ParameterizedHardware I O R) (p : P) (inputs : ℕ → I p) : ℕ → R p
  | 0 => D.init p
  | t + 1 => (D.step p (D.regAt p inputs t) (inputs t)).2

/-- Observable output at clock cycle `t` under an infinite input stream `inputs`. -/
def outputAt (D : ParameterizedHardware I O R) (p : P) (inputs : ℕ → I p) (t : ℕ) : O p :=
  (D.step p (D.regAt p inputs t) (inputs t)).1

/-- At cycle `0`, `regAt` is the initial register state `D.init p`. -/
@[simp]
theorem regAt_zero (D : ParameterizedHardware I O R) (p : P) (inputs : ℕ → I p) :
    D.regAt p inputs 0 = D.init p := by
  rfl

/-- At cycle `t + 1`, `regAt` advances one transition step from cycle `t`. -/
@[simp]
theorem regAt_succ (D : ParameterizedHardware I O R) (p : P) (inputs : ℕ → I p) (t : ℕ) :
    D.regAt p inputs (t + 1) = (D.step p (D.regAt p inputs t) (inputs t)).2 := by
  rfl

/-- Stream execution at cycle `t` agrees with `runReg` on the first `t` inputs. -/
theorem regAt_eq_runReg (D : ParameterizedHardware I O R) (p : P)
    (inputs : ℕ → I p) (t : ℕ) :
    D.regAt p inputs t = D.runReg p (List.ofFn (fun k : Fin t ↦ inputs k.val)) := by
  induction t with
  | zero =>
    rfl
  | succ t ih =>
    have hSnoc :
        List.ofFn (fun k : Fin (t + 1) ↦ inputs k.val) =
          List.ofFn (fun k : Fin t ↦ inputs k.val) ++ [inputs t] := by
      rw [List.ofFn_succ', List.concat_eq_append]
      simp only [Fin.val_castSucc, Fin.val_last]
    rw [hSnoc, runReg, runRegFrom_append, ← runReg, ← ih]
    rfl

/-- Every register state visited along an input stream is reachable in `D.toLTS p`. -/
theorem canReach_regAt (D : ParameterizedHardware I O R) (p : P)
    (inputs : ℕ → I p) (t : ℕ) :
    (D.toLTS p).CanReach (D.init p) (D.regAt p inputs t) := by
  rw [D.regAt_eq_runReg p inputs t]
  exact D.canReach_runReg p _

/-- A state predicate `Inv` is an inductive invariant of `D` at parameter `p` when it holds on
`D.init p` and is preserved by every one-cycle transition (`main.tex:481-483`). -/
def IsInductiveInvariant (D : ParameterizedHardware I O R) (p : P)
    (Inv : R p → Prop) : Prop :=
  Inv (D.init p) ∧ ∀ (r : R p) (i : I p), Inv r → Inv (D.step p r i).2

/-- Characterization of `IsInductiveInvariant` by base and preservation obligations. -/
theorem isInductiveInvariant_iff (D : ParameterizedHardware I O R) (p : P)
    (Inv : R p → Prop) :
    D.IsInductiveInvariant p Inv ↔
      Inv (D.init p) ∧ ∀ (r : R p) (i : I p), Inv r → Inv (D.step p r i).2 := by
  rfl

/-- Any inductive invariant induces a single-step transition invariant `Cslib.LTS.TrInv`. -/
theorem trInv_of_inductive (D : ParameterizedHardware I O R) (p : P)
    {Inv : R p → Prop} (hInv : D.IsInductiveInvariant p Inv) :
    (D.toLTS p).TrInv Inv := by
  intro r io r' htr hr
  rw [toLTS_tr_iff] at htr
  have hNext : (D.step p r io.1).2 = r' := by
    rw [htr]
  rw [← hNext]
  exact hInv.2 r io.1 hr

/-- Sequential inductive-invariant soundness (`main.tex:481-483`): an inductive invariant holds on
every reachable register state of `D.toLTS p`, proved via `Cslib.LTS.mtrInv_of_trInv`. -/
theorem inductive_invariant_reachable (D : ParameterizedHardware I O R) (p : P)
    {Inv : R p → Prop} (hInv : D.IsInductiveInvariant p Inv)
    {r : R p} (hReach : (D.toLTS p).CanReach (D.init p) r) :
    Inv r := by
  rcases hReach with ⟨tr, hmtr⟩
  exact Cslib.LTS.mtrInv_of_trInv (D.trInv_of_inductive p hInv) (D.init p) tr r hmtr hInv.1

/-- An inductive invariant holds at every clock cycle `t` under every input stream. -/
theorem inductive_invariant_regAt (D : ParameterizedHardware I O R) (p : P)
    {Inv : R p → Prop} (hInv : D.IsInductiveInvariant p Inv)
    (inputs : ℕ → I p) (t : ℕ) :
    Inv (D.regAt p inputs t) :=
  D.inductive_invariant_reachable p hInv (D.canReach_regAt p inputs t)

/-- Global temporal safety from one-step transition correctness and an inductive invariant
(`main.tex:481-483`): if `Inv` is inductive and guarantees a cycle-level safety relation `Safe`
on `(r, i, o)`, then `Safe` holds at every cycle `t` along every input stream. -/
theorem temporal_safety_of_inductive (D : ParameterizedHardware I O R) (p : P)
    {Inv : R p → Prop} {Safe : R p → I p → O p → Prop}
    (hInv : D.IsInductiveInvariant p Inv)
    (hStep : ∀ (r : R p) (i : I p), Inv r → Safe r i (D.step p r i).1)
    (inputs : ℕ → I p) (t : ℕ) :
    Safe (D.regAt p inputs t) (inputs t) (D.outputAt p inputs t) :=
  hStep (D.regAt p inputs t) (inputs t) (D.inductive_invariant_regAt p hInv inputs t)

end General

/-- A combinational hardware design (`main.tex:478-479`) embedded as a stateless (`PUnit`)
`ParameterizedHardware` transition system. -/
def combinational {P : Type u} (I : P → Type v) (O : P → Type w)
    (eval : (p : P) → I p → O p) : ParameterizedHardware I O (fun _ ↦ PUnit.{1}) where
  init _ := PUnit.unit
  step p _ i := (eval p i, PUnit.unit)

/-- Combinational designs evaluate purely from the current-cycle input without state evolution
(`main.tex:478-479`). -/
@[simp]
theorem combinational_outputAt {P : Type u} (I : P → Type v) (O : P → Type w)
    (eval : (p : P) → I p → O p) (p : P) (inputs : ℕ → I p) (t : ℕ) :
    (combinational I O eval).outputAt p inputs t = eval p (inputs t) := by
  rfl

end ParameterizedHardware

/-- Parameter record for the non-vacuity bounded-counter sequential witness. -/
@[ext]
structure CounterLimit where
  /-- Strict upper bound on the counter value. -/
  limit : ℕ
  /-- Positivity of the bound so the counter state space `{0, ..., limit - 1}` is nonempty. -/
  limit_pos : 0 < limit

/-- Non-degenerate bounded-counter witness demonstrating joint satisfiability of
`ParameterizedHardware`, `IsInductiveInvariant`, `inductive_invariant_reachable`, and
`temporal_safety_of_inductive` on an unbounded-cycle sequential design. -/
def boundedCounterHardware :
    ParameterizedHardware (P := CounterLimit) (fun _ ↦ Bool) (fun _ ↦ ℕ) (fun _ ↦ ℕ) where
  init _ := 0
  step p r inc :=
    let next := if inc then (if r + 1 < p.limit then r + 1 else 0) else r
    (r, next)

/-- Non-vacuity theorem: the parameterized bounded counter maintains the nontrivial inductive
invariant `r < p.limit` across all reachable states and cycles for every `limit > 0`. -/
theorem nonvacuity_sequential_inductive_invariant (limit : ℕ) (hLimit : 0 < limit)
    (inputs : ℕ → Bool) (t : ℕ) :
    boundedCounterHardware.outputAt ⟨limit, hLimit⟩ inputs t < limit := by
  let p : CounterLimit := ⟨limit, hLimit⟩
  have hInv : boundedCounterHardware.IsInductiveInvariant p (fun r ↦ r < limit) := by
    refine ⟨hLimit, fun r inc hr ↦ ?_⟩
    cases inc with
    | false => exact hr
    | true =>
      change (if r + 1 < limit then r + 1 else 0) < limit
      by_cases hlt : r + 1 < limit
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte]
        exact hLimit
  exact boundedCounterHardware.temporal_safety_of_inductive p
    (Safe := fun _ _ o ↦ o < limit) hInv (fun _ _ hr ↦ hr) inputs t

end Papers.arxiv_2607_27259
