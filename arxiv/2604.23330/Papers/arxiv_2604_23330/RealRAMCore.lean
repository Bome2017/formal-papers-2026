module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.GenericRAM.Algebraic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-RAM Reduction Infrastructure (`Cslib.GenericRAM.Algebraic.real`)

Provides foundational infrastructure on top of `Cslib.GenericRAM.Algebraic.real` for the
fine-grained 3SUM-hardness reductions in Section 5 (`ThreeSumHardness.lean`):

* **Word-width monotonicity** (`realRAM_executes_mono`): any valid execution at word width `w₁`
  remains identical at any wider word width `w₂ ≥ w₁`.
* **Program lifting and relocation** (`relocProg`, `realRAM_executes_append_reloc`):
  zero-overhead sequential composition of a reduction prefix `P_pre` with an arbitrary target
  decider `Q`, preserving exact step counts (`T_pre + T_Q`).
* **Structured real-RAM assembler** (`RCode`, `RCode.assemble`, `RRuns`): structured `skip`, `op`,
  `seq`, `branch`, and `whileLoop` combinators with exact step-counted big-step rules directly
  targeting `Cslib.GenericRAM.Runs`.
* **Memory and register utilities** (`rZeroRegs`, `rZeroRange`, `rCopyRange`): verified
  zero-overhead register clearing, range zeroing, and disjoint block copying.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib.GenericRAM

/-- Shorthand for the upstream exact real RAM model `Cslib.GenericRAM.Algebraic.real`. -/
noncomputable abbrev realRAM : Model := Cslib.GenericRAM.Algebraic.real

/-! ### Part 1: Word-width monotonicity for `realRAM` -/

theorem realRAM_admissible_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) {v : ℕ ⊕ ℝ}
    (h : Algebraic.admissible w₁ v = true) : Algebraic.admissible w₂ v = true := by
  cases v with
  | inl n =>
    simp only [Algebraic.admissible, decide_eq_true_eq] at h ⊢
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw)
  | inr _ => rfl

theorem realRAM_address_mono {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) {v : ℕ ⊕ ℝ} {a : ℕ}
    (h : Algebraic.address w₁ v = some a) : Algebraic.address w₂ v = some a := by
  cases v with
  | inl n =>
    simp only [Algebraic.address] at h ⊢
    by_cases h1 : n < 2 ^ w₁
    · have h2 : n < 2 ^ w₂ := lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hw)
      simp only [h1, ↓reduceIte] at h; simp only [h2, ↓reduceIte]; exact h
    · simp only [h1, ↓reduceIte] at h; cases h
  | inr _ => simp [Algebraic.address] at h

theorem realRAM_validPC_mono {w₁ w₂ pc : ℕ} (hw : w₁ ≤ w₂)
    (h : decide (pc < 2 ^ w₁) = true) : decide (pc < 2 ^ w₂) = true := by
  simp only [decide_eq_true_eq] at h ⊢
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hw)

private theorem realRAM_opEval_mono {r w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (o : Op realRAM r)
    {x y : Data realRAM r} (h : o.eval w₁ x = some y) : o.eval w₂ x = some y := by
  cases o with
  | const d c =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hc, hp⟩ := h
    refine ⟨v, hc, ?_⟩
    simp only [Data.put] at hp ⊢
    by_cases ha : Algebraic.admissible w₁ v = true
    · simp only [ha, ↓reduceIte] at hp
      simp only [realRAM_admissible_mono hw ha, ↓reduceIte]; exact hp
    · simp only [ha] at hp; cases hp
  | copy d s =>
    simp only [Op.eval, Data.move] at h ⊢
    by_cases ha : Algebraic.admissible w₁ (x.regs s) = true
    · simp only [ha, ↓reduceIte] at h
      simp only [realRAM_admissible_mono hw ha, ↓reduceIte]; exact h
    · simp only [ha] at h; cases h
  | alu f d args =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨v, hv, hp⟩ := h
    by_cases ha : ∀ i, Algebraic.admissible w₁ ((x.regs ∘ args) i) = true
    · have ha2 : ∀ i, Algebraic.admissible w₂ ((x.regs ∘ args) i) = true :=
        fun i ↦ realRAM_admissible_mono hw (ha i)
      simp only [ha] at hv
      refine ⟨v, ?_, ?_⟩
      · change (if ∀ i, Algebraic.admissible w₂ ((x.regs ∘ args) i) = true then
          Algebraic.evalOp f (x.regs ∘ args) else none) = some v
        simp only [ha2]; exact hv
      · simp only [Data.put] at hp ⊢
        by_cases hv1 : Algebraic.admissible w₁ v = true
        · simp only [hv1, ↓reduceIte] at hp
          simp only [realRAM_admissible_mono hw hv1, ↓reduceIte]; exact hp
        · simp only [hv1] at hp; cases hp
    · simp only [ha, ↓reduceIte] at hv; cases hv
  | load d a =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨addr, ha, hm⟩ := h
    refine ⟨addr, realRAM_address_mono hw ha, ?_⟩
    simp only [Data.move] at hm ⊢
    by_cases hv1 : Algebraic.admissible w₁ (x.mem addr) = true
    · simp only [hv1, ↓reduceIte] at hm
      simp only [realRAM_admissible_mono hw hv1, ↓reduceIte]; exact hm
    · simp only [hv1] at hm; cases hm
  | store a s =>
    simp only [Op.eval, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨addr, ha, hm⟩ := h
    refine ⟨addr, realRAM_address_mono hw ha, ?_⟩
    by_cases hv1 : Algebraic.admissible w₁ (x.regs s) = true
    · simp only [hv1, ↓reduceIte] at hm
      simp only [realRAM_admissible_mono hw hv1, ↓reduceIte]; exact hm
    · simp only [hv1] at hm; cases hm

private theorem realRAM_condEval_mono {r w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (c : Cond realRAM r)
    {x : Data realRAM r} {b : Bool} (h : c.eval w₁ x = some b) : c.eval w₂ x = some b := by
  cases c with
  | test f args =>
    simp only [Cond.eval] at h ⊢
    by_cases ha : ∀ i, Algebraic.admissible w₁ ((x.regs ∘ args) i) = true
    · have ha2 : ∀ i, Algebraic.admissible w₂ ((x.regs ∘ args) i) = true :=
        fun i ↦ realRAM_admissible_mono hw (ha i)
      simp only [ha] at h
      change (if ∀ i, Algebraic.admissible w₂ ((x.regs ∘ args) i) = true then
        Algebraic.evalTest _ f (x.regs ∘ args) else none) = some b
      simp only [ha2]; exact h
    · simp only [ha, ↓reduceIte] at h; cases h

theorem realRAM_step_mono_next {r w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (p : Program realRAM r)
    {s t : State realRAM r} (h : step w₁ p s = .next t) : step w₂ p s = .next t := by
  simp only [step] at h ⊢
  by_cases hpc : decide (s.pc < 2 ^ w₁) = true
  · simp only [hpc, ↓reduceIte] at h
    simp only [realRAM_validPC_mono hw hpc, ↓reduceIte]
    cases hp : p[s.pc]? with
    | none => rw [hp] at h; cases h
    | some ins =>
      rw [hp] at h
      cases ins with
      | op o =>
        dsimp only at h ⊢
        cases ho : o.eval w₁ s.data with
        | none => rw [ho] at h; cases h
        | some x =>
          rw [ho] at h; rw [realRAM_opEval_mono hw o ho]; dsimp only at h ⊢
          simp only [Outcome.continue] at h ⊢
          by_cases hpc' : decide (s.pc + 1 < 2 ^ w₁) = true
          · simp only [hpc', ↓reduceIte] at h
            simp only [realRAM_validPC_mono hw hpc', ↓reduceIte]; exact h
          · simp only [hpc'] at h; cases h
      | jump tgt =>
        dsimp only at h ⊢
        simp only [Outcome.continue] at h ⊢
        by_cases hpc' : decide (tgt < 2 ^ w₁) = true
        · simp only [hpc', ↓reduceIte] at h
          simp only [realRAM_validPC_mono hw hpc', ↓reduceIte]; exact h
        · simp only [hpc'] at h; cases h
      | branch c tgt =>
        dsimp only at h ⊢
        cases hc : c.eval w₁ s.data with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h; rw [realRAM_condEval_mono hw c hc]; dsimp only at h ⊢
          simp only [Outcome.continue] at h ⊢
          by_cases hpc' : decide ((if b = true then tgt else s.pc + 1) < 2 ^ w₁) = true
          · simp only [hpc', ↓reduceIte] at h
            simp only [realRAM_validPC_mono hw hpc', ↓reduceIte]; exact h
          · simp only [hpc'] at h; cases h
      | halt i =>
        dsimp only at h ⊢
        by_cases hm : Algebraic.admissible w₁ (s.data.regs i) = true
        · simp only [hm, ↓reduceIte] at h; cases h
        · simp only [hm] at h; cases h
  · simp only [hpc] at h; cases h

theorem realRAM_step_mono_halt {r w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (p : Program realRAM r)
    {s : State realRAM r} {v : ℕ ⊕ ℝ} (h : step w₁ p s = .halt v) : step w₂ p s = .halt v := by
  simp only [step] at h ⊢
  by_cases hpc : decide (s.pc < 2 ^ w₁) = true
  · simp only [hpc, ↓reduceIte] at h
    simp only [realRAM_validPC_mono hw hpc, ↓reduceIte]
    cases hp : p[s.pc]? with
    | none => rw [hp] at h; cases h
    | some ins =>
      rw [hp] at h
      cases ins with
      | op o =>
        dsimp only at h
        cases ho : o.eval w₁ s.data with
        | none => rw [ho] at h; cases h
        | some x =>
          rw [ho] at h; dsimp only at h; simp only [Outcome.continue] at h
          by_cases hpc' : decide (s.pc + 1 < 2 ^ w₁) = true
          · simp only [hpc', ↓reduceIte] at h; cases h
          · simp only [hpc'] at h; cases h
      | jump tgt =>
        dsimp only at h
        simp only [Outcome.continue] at h
        by_cases hpc' : decide (tgt < 2 ^ w₁) = true
        · simp only [hpc', ↓reduceIte] at h; cases h
        · simp only [hpc'] at h; cases h
      | branch c tgt =>
        dsimp only at h
        cases hc : c.eval w₁ s.data with
        | none => rw [hc] at h; cases h
        | some b =>
          rw [hc] at h; dsimp only at h; simp only [Outcome.continue] at h
          by_cases hpc' : decide ((if b = true then tgt else s.pc + 1) < 2 ^ w₁) = true
          · simp only [hpc', ↓reduceIte] at h; cases h
          · simp only [hpc'] at h; cases h
      | halt i =>
        dsimp only at h ⊢
        by_cases hm : Algebraic.admissible w₁ (s.data.regs i) = true
        · simp only [hm, ↓reduceIte] at h
          simp only [realRAM_admissible_mono hw hm, ↓reduceIte]; exact h
        · simp only [hm] at h; cases h
  · simp only [hpc] at h; cases h

theorem realRAM_runs_mono {r w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (p : Program realRAM r)
    {s t : State realRAM r} {n : ℕ} (h : Runs w₁ p s t n) : Runs w₂ p s t n := by
  induction h with
  | refl => exact .refl _
  | tail _ _ _ _ hstep ih => exact .tail _ _ _ _ ih (realRAM_step_mono_next hw p hstep)

theorem realRAM_executes_mono {r w₁ w₂ : ℕ} (hw : w₁ ≤ w₂) (p : Program realRAM r)
    {s : State realRAM r} {v : ℕ ⊕ ℝ} {n : ℕ} (h : Executes w₁ p s v n) :
    Executes w₂ p s v n := by
  obtain ⟨t, m, hr, hh, rfl⟩ := h
  exact ⟨t, m, realRAM_runs_mono hw p hr, realRAM_step_mono_halt hw p hh, rfl⟩

/-! ### Part 2: Register lifting and program relocation -/

/-- Lift register indices inside an `Op`. -/
def liftOp {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : Op M r₁ → Op M r₂
  | .const d c => .const (Fin.castLE h d) c
  | .copy d s => .copy (Fin.castLE h d) (Fin.castLE h s)
  | .alu f d args => .alu f (Fin.castLE h d) (fun i ↦ Fin.castLE h (args i))
  | .load d a => .load (Fin.castLE h d) (Fin.castLE h a)
  | .store a s => .store (Fin.castLE h a) (Fin.castLE h s)

/-- Lift register indices inside a `Cond`. -/
def liftCond {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : Cond M r₁ → Cond M r₂
  | .test f args => .test f (fun i ↦ Fin.castLE h (args i))

/-- Shift all jump/branch targets in an instruction by `off`. -/
def shiftInstr {M : Model} {r : ℕ} (off : ℕ) : Instr M r → Instr M r
  | .op o => .op o
  | .jump t => .jump (t + off)
  | .branch c t => .branch c (t + off)
  | .halt i => .halt i

/-- Lift register indices inside an instruction. -/
def liftInstr {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : Instr M r₁ → Instr M r₂
  | .op o => .op (liftOp h o)
  | .jump t => .jump t
  | .branch c t => .branch (liftCond h c) t
  | .halt i => .halt (Fin.castLE h i)

/-- Lift registers and relocate jump targets of a program by `off`. -/
def relocProg {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (off : ℕ) (p : Program M r₁) : Program M r₂ :=
  p.map fun ins ↦ shiftInstr off (liftInstr h ins)

theorem relocProg_length {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (off : ℕ) (p : Program M r₁) :
    (relocProg h off p).length = p.length := List.length_map _

/-- Project a larger register file back to `Fin r₁`. -/
@[expose] def projData {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (x : Data M r₂) : Data M r₁ :=
  ⟨fun i ↦ x.regs (Fin.castLE h i), x.mem⟩

private theorem projData_set {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (x : Data M r₂)
    (d : Fin r₁) (v : M.Value) :
    projData h (x.set (Fin.castLE h d) v) = (projData h x).set d v := by
  ext i
  · simp only [projData, Data.set, Function.update]
    by_cases hi : i = d
    · subst hi; simp
    · have hne : Fin.castLE h i ≠ Fin.castLE h d := fun heq ↦
        hi (Fin.ext (by simpa using congrArg Fin.val heq))
      simp [hi, hne]
  · rfl

private theorem set_castLE_high {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (x : Data M r₂)
    (d : Fin r₁) (v : M.Value) {j : Fin r₂} (hj : r₁ ≤ j.val) :
    (x.set (Fin.castLE h d) v).regs j = x.regs j := by
  simp only [Data.set, Function.update]
  have hne : j ≠ Fin.castLE h d := by
    intro heq; have := congrArg Fin.val heq; simp at this; omega
  simp [hne]

private theorem liftCond_eval {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : M.Config)
    (c : Cond M r₁) (x : Data M r₂) :
    (liftCond h c).eval k x = c.eval k (projData h x) := by
  cases c; rfl

private theorem liftOp_eval {M : Model} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : M.Config)
    (o : Op M r₁) (x : Data M r₂) {y₁ : Data M r₁}
    (ho : o.eval k (projData h x) = some y₁) :
    ∃ y₂ : Data M r₂, (liftOp h o).eval k x = some y₂ ∧
      projData h y₂ = y₁ ∧ ∀ j : Fin r₂, r₁ ≤ j.val → y₂.regs j = x.regs j := by
  cases o with
  | const d c =>
    simp only [Op.eval, Option.bind_eq_some_iff, Data.put] at ho
    obtain ⟨v, hc, hp⟩ := ho
    by_cases ha : M.admissible k v = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at hp; subst hp
      refine ⟨x.set (Fin.castLE h d) v, ?_, projData_set h x d v,
        fun j hj ↦ set_castLE_high h x d v hj⟩
      simp [liftOp, Op.eval, hc, Data.put, ha]
    · simp only [ha] at hp; cases hp
  | copy d s =>
    simp only [Op.eval, Data.move, projData] at ho
    by_cases ha : M.validMove k (x.regs (Fin.castLE h s)) = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at ho; subst ho
      refine ⟨x.set (Fin.castLE h d) (x.regs (Fin.castLE h s)), ?_,
        projData_set h x d _, fun j hj ↦ set_castLE_high h x d _ hj⟩
      simp [liftOp, Op.eval, Data.move, ha]
    · simp only [ha] at ho; cases ho
  | alu f d args =>
    simp only [Op.eval, Option.bind_eq_some_iff, Data.put] at ho
    obtain ⟨v, hv, hp⟩ := ho
    by_cases ha : M.admissible k v = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at hp; subst hp
      refine ⟨x.set (Fin.castLE h d) v, ?_, projData_set h x d v,
        fun j hj ↦ set_castLE_high h x d v hj⟩
      have harg : (x.regs ∘ fun i ↦ Fin.castLE h (args i)) = ((projData h x).regs ∘ args) := rfl
      simp [liftOp, Op.eval, harg, hv, Data.put, ha]
    · simp only [ha] at hp; cases hp
  | load d a =>
    simp only [Op.eval, Option.bind_eq_some_iff, Data.move, projData] at ho
    obtain ⟨addr, ha, hm⟩ := ho
    by_cases hv : M.validMove k (x.mem addr) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hm; subst hm
      refine ⟨x.set (Fin.castLE h d) (x.mem addr), ?_, projData_set h x d _,
        fun j hj ↦ set_castLE_high h x d _ hj⟩
      simp [liftOp, Op.eval, ha, Data.move, hv]
    · simp only [hv] at hm; cases hm
  | store a s =>
    simp only [Op.eval, Option.bind_eq_some_iff, projData] at ho
    obtain ⟨addr, ha, hm⟩ := ho
    by_cases hv : M.validMove k (x.regs (Fin.castLE h s)) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hm; subst hm
      refine ⟨x.write addr (x.regs (Fin.castLE h s)), ?_, by rfl, fun _ _ ↦ rfl⟩
      simp [liftOp, Op.eval, ha, hv]
    · simp only [hv] at hm; cases hm

private theorem runs_head_pc_le {r w : ℕ} {Q : Program realRAM r} {s t : State realRAM r} {m : ℕ}
    (hr : Runs w Q s t m) (ht : t.pc ≤ Q.length) : s.pc ≤ Q.length := by
  induction hr using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact ht
  | @hhead s₁ _ _ hstep _ _ =>
    simp only [Next, step] at hstep
    by_cases hpc : decide (s₁.pc < 2 ^ w) = true
    · simp only [hpc, ↓reduceIte] at hstep
      cases hq : Q[s₁.pc]? with
      | none => rw [hq] at hstep; cases hstep
      | some _ => exact (List.getElem?_eq_some_iff.1 hq).1.le
    · simp only [hpc] at hstep; cases hstep

/-- Relocating and register-lifting a `realRAM` run ending at `t.pc ≤ Q.length` inside a larger
program `P` preserves exact step counts, memory, low registers (`< r₁`), and leaves high registers
(`≥ r₁`) untouched. -/
theorem realRAM_runs_reloc {r₁ r₂ w : ℕ} (h : r₁ ≤ r₂) (off : ℕ)
    (Q : Program realRAM r₁) (P : Program realRAM r₂)
    (hSlice : ∀ i < Q.length, P[off + i]? = (relocProg h off Q)[i]?)
    (hPC : off + Q.length < 2 ^ w) :
    ∀ {s t : State realRAM r₁} {n : ℕ}, Runs w Q s t n → t.pc ≤ Q.length →
      ∀ x₂ : Data realRAM r₂, projData h x₂ = s.data →
      ∃ y₂ : Data realRAM r₂,
        Runs w P ⟨s.pc + off, x₂⟩ ⟨t.pc + off, y₂⟩ n ∧
        projData h y₂ = t.data ∧
        (∀ j : Fin r₂, r₁ ≤ j.val → y₂.regs j = x₂.regs j) := by
  intro s t n hruns htpc
  induction hruns using Relation.RelatesInSteps.head_induction_on with
  | hrefl =>
    intro x₂ hpr
    exact ⟨x₂, .refl _, hpr, fun _ _ ↦ rfl⟩
  | @hhead s₁ s₂ m hstep hrest ih =>
    intro x₂ hpr
    have hs₂_le : s₂.pc ≤ Q.length := runs_head_pc_le hrest htpc
    have hpc1_lt : s₁.pc < Q.length := by
      simp only [Next, step] at hstep
      by_cases hpc : decide (s₁.pc < 2 ^ w) = true
      · simp only [hpc, ↓reduceIte] at hstep
        cases hq : Q[s₁.pc]? with
        | none => rw [hq] at hstep; cases hstep
        | some _ => exact (List.getElem?_eq_some_iff.1 hq).1
      · simp only [hpc] at hstep; cases hstep
    have hP_at : P[s₁.pc + off]? = (Q[s₁.pc]?).map fun ins ↦ shiftInstr off (liftInstr h ins) := by
      have h1 := hSlice s₁.pc hpc1_lt
      rw [Nat.add_comm] at h1
      rw [h1, relocProg, List.getElem?_map]
    have hpc1_v : s₁.pc + off < 2 ^ w := by omega
    have hpc2_v : s₂.pc + off < 2 ^ w := by omega
    have hstep2 : ∃ z₂ : Data realRAM r₂,
        Next w P ⟨s₁.pc + off, x₂⟩ ⟨s₂.pc + off, z₂⟩ ∧
        projData h z₂ = s₂.data ∧ ∀ j : Fin r₂, r₁ ≤ j.val → z₂.regs j = x₂.regs j := by
      simp only [Next, step] at hstep ⊢
      by_cases hpc1 : decide (s₁.pc < 2 ^ w) = true
      · simp only [hpc1, ↓reduceIte] at hstep
        cases hq : Q[s₁.pc]? with
        | none => rw [hq] at hstep; cases hstep
        | some ins =>
          rw [hq] at hstep hP_at
          simp only [Option.map_some] at hP_at
          cases ins with
          | op o =>
            dsimp only at hstep
            cases ho : o.eval w s₁.data with
            | none => rw [ho] at hstep; cases hstep
            | some x' =>
              rw [ho] at hstep; dsimp only at hstep; simp only [Outcome.continue] at hstep
              by_cases hpc' : decide (s₁.pc + 1 < 2 ^ w) = true
              · simp only [hpc', ↓reduceIte, Outcome.next.injEq] at hstep
                subst hstep
                obtain ⟨z₂, ho2, hpr2, hhi2⟩ := liftOp_eval h w o x₂ (hpr ▸ ho)
                refine ⟨z₂, ?_, hpr2, hhi2⟩
                have hpc2' : s₁.pc + 1 + off < 2 ^ w := by omega
                simp only [hpc1_v, decide_true, ↓reduceIte, hP_at, shiftInstr, liftInstr, ho2,
                  Outcome.continue, show s₁.pc + off + 1 = s₁.pc + 1 + off by omega, hpc2']
              · simp only [hpc'] at hstep; cases hstep
          | jump tgt =>
            dsimp only at hstep
            simp only [Outcome.continue] at hstep
            by_cases hpc' : decide (tgt < 2 ^ w) = true
            · simp only [hpc', ↓reduceIte, Outcome.next.injEq] at hstep
              subst hstep
              refine ⟨x₂, ?_, hpr, fun _ _ ↦ rfl⟩
              simp only [hpc1_v, decide_true, ↓reduceIte, hP_at, shiftInstr, liftInstr,
                Outcome.continue, hpc2_v]
            · simp only [hpc'] at hstep; cases hstep
          | branch c tgt =>
            dsimp only at hstep
            cases hc : c.eval w s₁.data with
            | none => rw [hc] at hstep; cases hstep
            | some b =>
              rw [hc] at hstep; dsimp only at hstep; simp only [Outcome.continue] at hstep
              by_cases hpc' : decide ((if b = true then tgt else s₁.pc + 1) < 2 ^ w) = true
              · simp only [hpc', ↓reduceIte, Outcome.next.injEq] at hstep
                subst hstep
                have hc2 : (liftCond h c).eval w x₂ = some b := by
                  rw [liftCond_eval, hpr]; exact hc
                cases b
                · have hpc2' : s₁.pc + 1 + off < 2 ^ w := by omega
                  refine ⟨x₂, ?_, hpr, fun _ _ ↦ rfl⟩
                  simp only [hpc1_v, decide_true, ↓reduceIte, hP_at, shiftInstr, liftInstr, hc2,
                    Bool.false_eq_true, Outcome.continue,
                    show s₁.pc + off + 1 = s₁.pc + 1 + off by omega, hpc2']
                · have hpc2' : tgt + off < 2 ^ w := by simpa using hpc2_v
                  refine ⟨x₂, ?_, hpr, fun _ _ ↦ rfl⟩
                  simp only [hpc1_v, decide_true, ↓reduceIte, hP_at, shiftInstr, liftInstr, hc2,
                    Outcome.continue, hpc2']
              · simp only [hpc'] at hstep; cases hstep
          | halt i =>
            dsimp only at hstep
            by_cases hm : Algebraic.admissible w (s₁.data.regs i) = true
            · simp only [hm, ↓reduceIte] at hstep; cases hstep
            · simp only [hm] at hstep; cases hstep
      · simp only [hpc1] at hstep; cases hstep
    obtain ⟨z₂, hst2, hprz, hhiz⟩ := hstep2
    obtain ⟨y₂, hr2, hpry, hhiy⟩ := ih z₂ hprz
    exact ⟨y₂, .head _ _ _ _ hst2 hr2, hpry, fun j hj ↦ (hhiy j hj).trans (hhiz j hj)⟩

/-- Zero-overhead composition of a reduction prefix `P_pre` (running from `pc = 0` to
`pc = P_pre.length` and zeroing its own registers) with an arbitrary target decider `Q`. -/
theorem realRAM_executes_append_reloc {r₁ r₂ w₁ w₂ : ℕ}
    (P_pre : Program realRAM r₁) (Q : Program realRAM r₂)
    {memIn memOut : ℕ → ℕ ⊕ ℝ} {v : ℕ ⊕ ℝ} {tPre tQ : ℕ}
    (hPre : Runs w₁ P_pre ⟨0, Data.init (.inl 0) memIn⟩
      ⟨P_pre.length, Data.init (.inl 0) memOut⟩ tPre)
    (hQ : Executes w₂ Q ⟨0, Data.init (.inl 0) memOut⟩ v tQ)
    {w : ℕ} (hw1 : w₁ ≤ w) (hw2 : w₂ ≤ w) (hPC : P_pre.length + Q.length < 2 ^ w) :
    let r := max r₁ r₂
    let P_full : Program realRAM r :=
      relocProg (le_max_left r₁ r₂) 0 P_pre ++ relocProg (le_max_right r₁ r₂) P_pre.length Q
    Executes w P_full ⟨0, Data.init (.inl 0) memIn⟩ v (tPre + tQ) := by
  intro r P_full
  have hPre_w : Runs w P_pre ⟨0, Data.init (.inl 0) memIn⟩
      ⟨P_pre.length, Data.init (.inl 0) memOut⟩ tPre := realRAM_runs_mono hw1 P_pre hPre
  have hQ_w : Executes w Q ⟨0, Data.init (.inl 0) memOut⟩ v tQ := realRAM_executes_mono hw2 Q hQ
  have hSlicePre : ∀ i < P_pre.length,
      P_full[0 + i]? = (relocProg (le_max_left r₁ r₂) 0 P_pre)[i]? := by
    intro i hi
    simp only [Nat.zero_add, P_full]
    rw [List.getElem?_append_left (by rw [relocProg_length]; exact hi)]
  have hSliceQ : ∀ i < Q.length,
      P_full[P_pre.length + i]? = (relocProg (le_max_right r₁ r₂) P_pre.length Q)[i]? := by
    intro i hi
    simp only [P_full]
    have hlen : (relocProg (le_max_left r₁ r₂) 0 P_pre).length = P_pre.length :=
      relocProg_length _ _ _
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
  obtain ⟨y₂, hrPre, hprY, hhiY⟩ := realRAM_runs_reloc (le_max_left r₁ r₂) 0 P_pre P_full
    hSlicePre (by omega) hPre_w le_rfl (Data.init (Sum.inl 0 : ℕ ⊕ ℝ) memIn) rfl
  have hy₂_eq : y₂ = Data.init (Sum.inl 0 : ℕ ⊕ ℝ) memOut := by
    ext j
    · by_cases hj : j.val < r₁
      · have h1 := congrFun (congrArg Data.regs hprY) ⟨j.val, hj⟩
        simpa [projData, Data.init] using h1
      · rw [hhiY j (by omega)]; rfl
    · exact congrFun (congrArg Data.mem hprY) j
  rw [hy₂_eq, Nat.zero_add, Nat.add_zero] at hrPre
  obtain ⟨tEnd, mQ, hrQ, hhQ, rfl⟩ := hQ_w
  have htEnd_lt : tEnd.pc < Q.length := by
    simp only [step] at hhQ
    by_cases hpc : decide (tEnd.pc < 2 ^ w) = true
    · simp only [hpc, ↓reduceIte] at hhQ
      cases hq : Q[tEnd.pc]? with
      | none => rw [hq] at hhQ; cases hhQ
      | some _ => exact (List.getElem?_eq_some_iff.1 hq).1
    · simp only [hpc] at hhQ; cases hhQ
  obtain ⟨z₂, hrQ2, hprZ, _⟩ := realRAM_runs_reloc (le_max_right r₁ r₂) P_pre.length Q P_full
    hSliceQ hPC hrQ htEnd_lt.le (Data.init (Sum.inl 0 : ℕ ⊕ ℝ) memOut) rfl
  rw [Nat.zero_add] at hrQ2
  have hhQ2 : step w P_full ⟨tEnd.pc + P_pre.length, z₂⟩ = .halt v := by
    simp only [step] at hhQ ⊢
    by_cases hpcE : decide (tEnd.pc < 2 ^ w) = true
    · simp only [hpcE, ↓reduceIte] at hhQ
      have hpc2 : tEnd.pc + P_pre.length < 2 ^ w := by omega
      simp only [hpc2, decide_true, ↓reduceIte]
      have hP_at : P_full[tEnd.pc + P_pre.length]? =
          (Q[tEnd.pc]?).map fun ins ↦ shiftInstr P_pre.length (liftInstr (le_max_right r₁ r₂) ins)
            := by
        have h1 := hSliceQ tEnd.pc htEnd_lt
        rw [Nat.add_comm] at h1; rw [h1, relocProg, List.getElem?_map]
      cases hq : Q[tEnd.pc]? with
      | none => rw [hq] at hhQ; cases hhQ
      | some ins =>
        rw [hq] at hhQ hP_at; simp only [Option.map_some] at hP_at; rw [hP_at]
        cases ins with
        | op o =>
          dsimp only at hhQ
          cases ho : o.eval w tEnd.data with
          | none => rw [ho] at hhQ; cases hhQ
          | some _ =>
            rw [ho] at hhQ; dsimp only at hhQ; simp only [Outcome.continue] at hhQ
            by_cases h1 : decide (tEnd.pc + 1 < 2 ^ w) = true
            · simp only [h1, ↓reduceIte] at hhQ; cases hhQ
            · simp only [h1] at hhQ; cases hhQ
        | jump tgt =>
          dsimp only at hhQ
          simp only [Outcome.continue] at hhQ
          by_cases h1 : decide (tgt < 2 ^ w) = true
          · simp only [h1, ↓reduceIte] at hhQ; cases hhQ
          · simp only [h1] at hhQ; cases hhQ
        | branch c tgt =>
          dsimp only at hhQ
          cases hc : c.eval w tEnd.data with
          | none => rw [hc] at hhQ; cases hhQ
          | some b =>
            rw [hc] at hhQ; dsimp only at hhQ; simp only [Outcome.continue] at hhQ
            by_cases h1 : decide ((if b = true then tgt else tEnd.pc + 1) < 2 ^ w) = true
            · simp only [h1, ↓reduceIte] at hhQ; cases hhQ
            · simp only [h1] at hhQ; cases hhQ
        | halt i =>
          dsimp only at hhQ ⊢
          have hreg : z₂.regs (Fin.castLE (le_max_right r₁ r₂) i) = tEnd.data.regs i :=
            congrFun (congrArg Data.regs hprZ) i
          simp only [shiftInstr, liftInstr, hreg]
          by_cases hm : Algebraic.admissible w (tEnd.data.regs i) = true
          · simp only [hm, ↓reduceIte, Outcome.halt.injEq] at hhQ
            rw [hm]; simp only [↓reduceIte, hhQ]
          · simp only [hm] at hhQ; cases hhQ
    · simp only [hpcE] at hhQ; cases hhQ
  exact ⟨⟨tEnd.pc + P_pre.length, z₂⟩, tPre + mQ, hrPre.trans hrQ2, hhQ2, by omega⟩

/-! ### Part 3: Structured Real-RAM Assembler (`RCode`) and Big-Step Rules (`RRuns`) -/

/-- Structured real-RAM code combinators assembling directly to `Program realRAM r`. -/
inductive RCode (r : ℕ) where
  | skip
  | op (o : Op realRAM r)
  | seq (c₁ c₂ : RCode r)
  | branch (c : Cond realRAM r) (tBranch fBranch : RCode r)
  | whileLoop (c : Cond realRAM r) (body : RCode r)

/-- Exact flat instruction count of a structured `RCode` block. -/
@[expose] def RCode.size {r : ℕ} : RCode r → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq c₁ c₂ => c₁.size + c₂.size
  | .branch _ tB fB => 2 + fB.size + tB.size
  | .whileLoop _ body => 3 + body.size

@[simp] theorem RCode.size_skip {r : ℕ} : (RCode.skip : RCode r).size = 0 := rfl
@[simp] theorem RCode.size_op {r : ℕ} (o : Op realRAM r) : (RCode.op o).size = 1 := rfl
@[simp] theorem RCode.size_seq {r : ℕ} (c₁ c₂ : RCode r) :
    (c₁.seq c₂).size = c₁.size + c₂.size := rfl
@[simp] theorem RCode.size_branch {r : ℕ} (c : Cond realRAM r) (tB fB : RCode r) :
    (RCode.branch c tB fB).size = 2 + fB.size + tB.size := rfl
@[simp] theorem RCode.size_whileLoop {r : ℕ} (c : Cond realRAM r) (body : RCode r) :
    (RCode.whileLoop c body).size = 3 + body.size := rfl

/-- Assemble `c` starting at program counter `base`. -/
def RCode.assemble {r : ℕ} (base : ℕ) : RCode r → Program realRAM r
  | .skip => []
  | .op o => [.op o]
  | .seq c₁ c₂ => c₁.assemble base ++ c₂.assemble (base + c₁.size)
  | .branch c tB fB =>
      [.branch c (base + 2 + fB.size)] ++ fB.assemble (base + 1) ++
      [.jump (base + 2 + fB.size + tB.size)] ++ tB.assemble (base + 2 + fB.size)
  | .whileLoop c body =>
      [.branch c (base + 2), .jump (base + 3 + body.size)] ++
      body.assemble (base + 2) ++ [.jump base]

theorem RCode.assemble_length {r : ℕ} (base : ℕ) (c : RCode r) :
    (c.assemble base).length = c.size := by
  induction c generalizing base with
  | skip => rfl
  | op _ => rfl
  | seq c₁ c₂ ih1 ih2 => simp [assemble, size, ih1, ih2]
  | branch c tB fB ihT ihF => simp [assemble, size, ihT, ihF]; omega
  | whileLoop c body ih => simp [assemble, size, ih]; omega

/-- Predicate asserting that flat program `p` contains `c.assemble base` at offset `base`. -/
@[expose] def CodeAt {r : ℕ} (p : Program realRAM r) (base : ℕ) (c : RCode r) : Prop :=
  ∀ i < c.size, p[base + i]? = (c.assemble base)[i]?

theorem codeAt_self {r : ℕ} (c : RCode r) : CodeAt (c.assemble 0) 0 c := by
  intro i _; simp

/-- Big-step step-counted execution of `c` inside `p` starting at `base`. -/
@[expose] def RRuns {r : ℕ} (w : ℕ) (p : Program realRAM r) (base : ℕ) (c : RCode r)
    (x y : Data realRAM r) (t : ℕ) : Prop :=
  Runs w p ⟨base, x⟩ ⟨base + c.size, y⟩ t

theorem RRuns.toRuns_assemble {r w : ℕ} {c : RCode r} {x y : Data realRAM r} {t : ℕ}
    (h : RRuns w (c.assemble 0) 0 c x y t) :
    Runs w (c.assemble 0) ⟨0, x⟩ ⟨(c.assemble 0).length, y⟩ t := by
  simpa only [RRuns, RCode.assemble_length, Nat.zero_add] using h

theorem codeAt_seq_left {r : ℕ} {p : Program realRAM r} {base : ℕ} {c₁ c₂ : RCode r}
    (h : CodeAt p base (.seq c₁ c₂)) : CodeAt p base c₁ := by
  intro i hi
  have h1 := h i (by simp only [RCode.size]; omega)
  simp only [RCode.assemble] at h1
  rwa [List.getElem?_append_left (by rw [RCode.assemble_length]; exact hi)] at h1

theorem codeAt_seq_right {r : ℕ} {p : Program realRAM r} {base : ℕ} {c₁ c₂ : RCode r}
    (h : CodeAt p base (.seq c₁ c₂)) : CodeAt p (base + c₁.size) c₂ := by
  intro i hi
  have h1 := h (c₁.size + i) (by simp only [RCode.size]; omega)
  simp only [RCode.assemble] at h1
  rw [Nat.add_assoc]
  rw [h1, List.getElem?_append_right (by rw [RCode.assemble_length]; omega),
    RCode.assemble_length, Nat.add_sub_cancel_left]

theorem codeAt_branch_false {r : ℕ} {p : Program realRAM r} {base : ℕ} {c : Cond realRAM r}
    {tB fB : RCode r} (h : CodeAt p base (.branch c tB fB)) : CodeAt p (base + 1) fB := by
  intro i hi
  have h1 := h (i + 1) (by simp only [RCode.size]; omega)
  rw [show base + 1 + i = base + (i + 1) by omega, h1]
  simp only [RCode.assemble, List.append_assoc, List.cons_append, List.nil_append,
    List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [RCode.assemble_length]; exact hi)]

theorem codeAt_branch_true {r : ℕ} {p : Program realRAM r} {base : ℕ} {c : Cond realRAM r}
    {tB fB : RCode r} (h : CodeAt p base (.branch c tB fB)) :
    CodeAt p (base + 2 + fB.size) tB := by
  intro i hi
  have h1 := h (2 + fB.size + i) (by simp only [RCode.size]; omega)
  rw [show base + 2 + fB.size + i = base + (2 + fB.size + i) by omega, h1]
  simp only [RCode.assemble, List.append_assoc, List.cons_append, List.nil_append]
  rw [show 2 + fB.size + i = (1 + fB.size + i) + 1 by omega, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [RCode.assemble_length]; omega), RCode.assemble_length]
  rw [show 1 + fB.size + i - fB.size = i + 1 by omega, List.getElem?_cons_succ]

theorem codeAt_while_body {r : ℕ} {p : Program realRAM r} {base : ℕ} {c : Cond realRAM r}
    {body : RCode r} (h : CodeAt p base (.whileLoop c body)) : CodeAt p (base + 2) body := by
  intro i hi
  have h1 := h (2 + i) (by simp only [RCode.size]; omega)
  rw [show base + 2 + i = base + (2 + i) by omega, h1]
  simp only [RCode.assemble, List.cons_append, List.nil_append]
  rw [show 2 + i = (i + 1) + 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [RCode.assemble_length]; exact hi)]

theorem RRuns.skip {r w base : ℕ} {p : Program realRAM r} {x : Data realRAM r} :
    RRuns w p base .skip x x 0 := by
  simp only [RRuns, RCode.size, Nat.add_zero]; exact .refl _

theorem RRuns.op {r w base : ℕ} {p : Program realRAM r} {o : Op realRAM r}
    {x y : Data realRAM r} (hAt : CodeAt p base (.op o)) (hPC : base + 1 < 2 ^ w)
    (ho : o.eval w x = some y) : RRuns w p base (.op o) x y 1 := by
  have h0 : p[base]? = some (.op o) := by
    simpa [RCode.assemble] using hAt 0 (by simp [RCode.size])
  have hv0 : base < 2 ^ w := by omega
  have hst : Next w p ⟨base, x⟩ ⟨base + 1, y⟩ := by
    simp only [Next, step, hv0, hPC, decide_true, ↓reduceIte, h0, ho, Outcome.continue]
  exact .head _ _ _ _ hst (.refl _)

theorem RRuns.seq {r w base : ℕ} {p : Program realRAM r} {c₁ c₂ : RCode r}
    {x y z : Data realRAM r} {t₁ t₂ : ℕ}
    (h1 : RRuns w p base c₁ x y t₁) (h2 : RRuns w p (base + c₁.size) c₂ y z t₂) :
    RRuns w p base (.seq c₁ c₂) x z (t₁ + t₂) := by
  simp only [RRuns, RCode.size] at h1 h2 ⊢
  rw [← Nat.add_assoc]
  exact h1.trans h2

theorem RRuns.branch_true {r w base : ℕ} {p : Program realRAM r} {c : Cond realRAM r}
    {tB fB : RCode r} {x y : Data realRAM r} {t : ℕ}
    (hAt : CodeAt p base (.branch c tB fB)) (hPC : base + (RCode.branch c tB fB).size < 2 ^ w)
    (hc : c.eval w x = some true) (ht : RRuns w p (base + 2 + fB.size) tB x y t) :
    RRuns w p base (.branch c tB fB) x y (1 + t) := by
  have h0 : p[base]? = some (.branch c (base + 2 + fB.size)) := by
    simpa [RCode.assemble] using hAt 0 (by simp [RCode.size])
  have hv0 : base < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hv1 : base + 2 + fB.size < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hst : Next w p ⟨base, x⟩ ⟨base + 2 + fB.size, x⟩ := by
    simp only [Next, step, hv0, hv1, decide_true, ↓reduceIte, h0, hc, Outcome.continue]
  simp only [RRuns, RCode.size] at ht ⊢
  rw [show 1 + t = t + 1 by omega, show base + (2 + fB.size + tB.size) =
    base + 2 + fB.size + tB.size by omega]
  exact .head _ _ _ _ hst ht

theorem RRuns.branch_false {r w base : ℕ} {p : Program realRAM r} {c : Cond realRAM r}
    {tB fB : RCode r} {x y : Data realRAM r} {t : ℕ}
    (hAt : CodeAt p base (.branch c tB fB)) (hPC : base + (RCode.branch c tB fB).size < 2 ^ w)
    (hc : c.eval w x = some false) (hf : RRuns w p (base + 1) fB x y t) :
    RRuns w p base (.branch c tB fB) x y (t + 2) := by
  have h0 : p[base]? = some (.branch c (base + 2 + fB.size)) := by
    simpa [RCode.assemble] using hAt 0 (by simp [RCode.size])
  have hjmp : p[base + 1 + fB.size]? = some (.jump (base + 2 + fB.size + tB.size)) := by
    have h1 := hAt (fB.size + 1) (by simp [RCode.size]; omega)
    rw [show base + 1 + fB.size = base + (fB.size + 1) by omega, h1]
    simp only [RCode.assemble, List.append_assoc, List.cons_append, List.nil_append,
      List.getElem?_cons_succ]
    rw [List.getElem?_append_right (by rw [RCode.assemble_length]), RCode.assemble_length,
      Nat.sub_self, List.getElem?_cons_zero]
  have hv0 : base < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hv1 : base + 1 < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hvJ : base + 1 + fB.size < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hvE : base + 2 + fB.size + tB.size < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hst1 : Next w p ⟨base, x⟩ ⟨base + 1, x⟩ := by
    simp only [Next, step, hv0, hv1, decide_true, ↓reduceIte, h0, hc, Bool.false_eq_true,
      Outcome.continue]
  have hst2 : Next w p ⟨base + 1 + fB.size, y⟩ ⟨base + 2 + fB.size + tB.size, y⟩ := by
    simp only [Next, step, hvJ, hvE, decide_true, ↓reduceIte, hjmp, Outcome.continue]
  simp only [RRuns, RCode.size] at hf ⊢
  rw [show base + (2 + fB.size + tB.size) = base + 2 + fB.size + tB.size by omega]
  have htail : Runs w p ⟨base + 1, x⟩ ⟨base + 2 + fB.size + tB.size, y⟩ (t + 1) :=
    hf.trans (.head _ _ _ _ hst2 (.refl _))
  exact .head _ _ _ _ hst1 htail

theorem RRuns.while_false {r w base : ℕ} {p : Program realRAM r} {c : Cond realRAM r}
    {body : RCode r} {x : Data realRAM r}
    (hAt : CodeAt p base (.whileLoop c body)) (hPC : base + (RCode.whileLoop c body).size < 2 ^ w)
    (hc : c.eval w x = some false) :
    RRuns w p base (.whileLoop c body) x x 2 := by
  have h0 : p[base]? = some (.branch c (base + 2)) := by
    simpa [RCode.assemble] using hAt 0 (by simp [RCode.size])
  have h1 : p[base + 1]? = some (.jump (base + 3 + body.size)) := by
    simpa [RCode.assemble] using hAt 1 (by simp [RCode.size]; omega)
  have hv0 : base < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hv1 : base + 1 < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hvE : base + 3 + body.size < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hst1 : Next w p ⟨base, x⟩ ⟨base + 1, x⟩ := by
    simp only [Next, step, hv0, hv1, decide_true, ↓reduceIte, h0, hc, Bool.false_eq_true,
      Outcome.continue]
  have hst2 : Next w p ⟨base + 1, x⟩ ⟨base + 3 + body.size, x⟩ := by
    simp only [Next, step, hv1, hvE, decide_true, ↓reduceIte, h1, Outcome.continue]
  simp only [RRuns, RCode.size]
  rw [show base + (3 + body.size) = base + 3 + body.size by omega]
  exact .head _ _ _ _ hst1 (.head _ _ _ _ hst2 (.refl _))

theorem RRuns.while_step {r w base : ℕ} {p : Program realRAM r} {c : Cond realRAM r}
    {body : RCode r} {x y z : Data realRAM r} {t₁ t₂ : ℕ}
    (hAt : CodeAt p base (.whileLoop c body)) (hPC : base + (RCode.whileLoop c body).size < 2 ^ w)
    (hc : c.eval w x = some true) (hb : RRuns w p (base + 2) body x y t₁)
    (hrest : RRuns w p base (.whileLoop c body) y z t₂) :
    RRuns w p base (.whileLoop c body) x z (t₁ + 2 + t₂) := by
  have h0 : p[base]? = some (.branch c (base + 2)) := by
    simpa [RCode.assemble] using hAt 0 (by simp [RCode.size])
  have hback : p[base + 2 + body.size]? = some (.jump base) := by
    have h1 := hAt (2 + body.size) (by simp only [RCode.size]; omega)
    rw [show base + 2 + body.size = base + (2 + body.size) by omega, h1]
    simp only [RCode.assemble, List.cons_append, List.nil_append]
    rw [show 2 + body.size = (body.size + 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_append_right (by rw [RCode.assemble_length]),
      RCode.assemble_length, Nat.sub_self, List.getElem?_cons_zero]
  have hv0 : base < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hv2 : base + 2 < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hvB : base + 2 + body.size < 2 ^ w := by simp only [RCode.size] at hPC; omega
  have hst1 : Next w p ⟨base, x⟩ ⟨base + 2, x⟩ := by
    simp only [Next, step, hv0, hv2, decide_true, ↓reduceIte, h0, hc, Outcome.continue]
  have hst2 : Next w p ⟨base + 2 + body.size, y⟩ ⟨base, y⟩ := by
    simp only [Next, step, hvB, hv0, decide_true, ↓reduceIte, hback, Outcome.continue]
  have hone : Runs w p ⟨base, x⟩ ⟨base, y⟩ (t₁ + 2) := by
    have ht := hb.trans (.head _ _ _ _ hst2 (.refl _))
    exact .head _ _ _ _ hst1 ht
  exact hone.trans hrest

/-! ### Part 4: Convenience `RCode` combinators and memory/register utilities -/

/-- Convenience helper to build a 2-argument register tuple. -/
@[expose] def args2 {r : ℕ} (a b : Fin r) : Fin 2 → Fin r :=
  fun i ↦ if i.val = 0 then a else b

/-- Convenience helper to build a 1-argument register tuple. -/
@[expose] def args1 {r : ℕ} (a : Fin r) : Fin 1 → Fin r :=
  fun _ ↦ a

/-- Load word constant `k` into register `d`. -/
@[expose] def rConstW {r : ℕ} (d : Fin r) (k : ℕ) : RCode r := .op (.const d (.word k))
/-- Load rational constant `q` into register `d`. -/
@[expose] def rConstQ {r : ℕ} (d : Fin r) (q : ℚ) : RCode r := .op (.const d (.rational q))
/-- Copy register `s` into register `d`. -/
@[expose] def rCopy {r : ℕ} (d s : Fin r) : RCode r := .op (.copy d s)
/-- Load memory cell at address in register `a` into register `d`. -/
@[expose] def rLoad {r : ℕ} (d a : Fin r) : RCode r := .op (.load d a)
/-- Store register `s` into memory cell at address in register `a`. -/
@[expose] def rStore {r : ℕ} (a s : Fin r) : RCode r := .op (.store a s)
/-- Word addition `d := a + b`. -/
@[expose] def rWordAdd {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .wordAdd d (args2 a b))
/-- Word subtraction `d := a - b`. -/
@[expose] def rWordSub {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .wordSub d (args2 a b))
/-- Word multiplication `d := a * b`. -/
@[expose] def rWordMul {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .wordMul d (args2 a b))
/-- Real addition `d := a + b`. -/
@[expose] def rAdd {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .add d (args2 a b))
/-- Real subtraction `d := a - b`. -/
@[expose] def rSub {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .sub d (args2 a b))
/-- Real multiplication `d := a * b`. -/
@[expose] def rMul {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .mul d (args2 a b))
/-- Real division `d := a / b`. -/
@[expose] def rDiv {r : ℕ} (d a b : Fin r) : RCode r := .op (.alu .div d (args2 a b))
/-- Real negation `d := -a`. -/
@[expose] def rNeg {r : ℕ} (d a : Fin r) : RCode r := .op (.alu .neg d (args1 a))
/-- Cast word register `a` to a real scalar in register `d`. -/
@[expose] def rToField {r : ℕ} (d a : Fin r) : RCode r := .op (.alu .toField d (args1 a))

/-- Word equality condition `a == b`. -/
@[expose] def cWordEq {r : ℕ} (a b : Fin r) : Cond realRAM r := .test .wordEq (args2 a b)
/-- Word strict-less condition `a < b`. -/
@[expose] def cWordLt {r : ℕ} (a b : Fin r) : Cond realRAM r := .test .wordLt (args2 a b)
/-- Real equality condition `a == b`. -/
@[expose] def cRealEq {r : ℕ} (a b : Fin r) : Cond realRAM r := .test .eq (args2 a b)
/-- Real strict-less condition `a < b`. -/
@[expose] def cRealLt {r : ℕ} (a b : Fin r) : Cond realRAM r := .test .lt (args2 a b)

/-- Sequential composition of a list of `RCode` blocks. -/
@[expose] def rSeqList {r : ℕ} : List (RCode r) → RCode r
  | [] => .skip
  | [c] => c
  | c :: rest => .seq c (rSeqList rest)

@[simp] theorem rConstW_size {r : ℕ} (d : Fin r) (k : ℕ) : (rConstW d k).size = 1 := rfl
@[simp] theorem rConstQ_size {r : ℕ} (d : Fin r) (q : ℚ) : (rConstQ d q).size = 1 := rfl
@[simp] theorem rCopy_size {r : ℕ} (d s : Fin r) : (rCopy d s).size = 1 := rfl
@[simp] theorem rLoad_size {r : ℕ} (d a : Fin r) : (rLoad d a).size = 1 := rfl
@[simp] theorem rStore_size {r : ℕ} (a s : Fin r) : (rStore a s).size = 1 := rfl
@[simp] theorem rWordAdd_size {r : ℕ} (d a b : Fin r) : (rWordAdd d a b).size = 1 := rfl
@[simp] theorem rWordSub_size {r : ℕ} (d a b : Fin r) : (rWordSub d a b).size = 1 := rfl
@[simp] theorem rWordMul_size {r : ℕ} (d a b : Fin r) : (rWordMul d a b).size = 1 := rfl
@[simp] theorem rAdd_size {r : ℕ} (d a b : Fin r) : (rAdd d a b).size = 1 := rfl
@[simp] theorem rSub_size {r : ℕ} (d a b : Fin r) : (rSub d a b).size = 1 := rfl
@[simp] theorem rMul_size {r : ℕ} (d a b : Fin r) : (rMul d a b).size = 1 := rfl
@[simp] theorem rDiv_size {r : ℕ} (d a b : Fin r) : (rDiv d a b).size = 1 := rfl
@[simp] theorem rNeg_size {r : ℕ} (d a : Fin r) : (rNeg d a).size = 1 := rfl
@[simp] theorem rToField_size {r : ℕ} (d a : Fin r) : (rToField d a).size = 1 := rfl

@[simp] theorem rSeqList_nil_size {r : ℕ} : (rSeqList ([] : List (RCode r))).size = 0 := rfl
@[simp] theorem rSeqList_singleton_size {r : ℕ} (c : RCode r) : (rSeqList [c]).size = c.size := rfl
@[simp] theorem rSeqList_cons_cons_size {r : ℕ} (c₁ c₂ : RCode r) (cs : List (RCode r)) :
    (rSeqList (c₁ :: c₂ :: cs)).size = c₁.size + (rSeqList (c₂ :: cs)).size := rfl

theorem rSeqList_nil {r : ℕ} : rSeqList ([] : List (RCode r)) = .skip := rfl
theorem rSeqList_singleton {r : ℕ} (c : RCode r) : rSeqList [c] = c := rfl
theorem rSeqList_cons_cons {r : ℕ} (c₁ c₂ : RCode r) (cs : List (RCode r)) :
    rSeqList (c₁ :: c₂ :: cs) = .seq c₁ (rSeqList (c₂ :: cs)) := rfl

/-- Evaluation helpers for single `realRAM` ops and tests. -/
theorem eval_constW {r w : ℕ} {d : Fin r} {k : ℕ} {x : Data realRAM r} (hk : k < 2 ^ w) :
    (Op.const d (.word k) : Op realRAM r).eval w x = some (x.set d (.inl k)) := by
  simp [Op.eval, realRAM, Algebraic.constant, Data.put, Algebraic.admissible, hk]

theorem eval_constQ {r w : ℕ} {d : Fin r} {q : ℚ} {x : Data realRAM r} :
    (Op.const d (.rational q) : Op realRAM r).eval w x = some (x.set d (.inr (q : ℝ))) := by
  have hden : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  simp [Op.eval, realRAM, Algebraic.constant, Data.put, Algebraic.admissible, hden, Rat.cast_def]

theorem eval_copy_word {r w : ℕ} {d s : Fin r} {k : ℕ} {x : Data realRAM r}
    (hs : x.regs s = .inl k) (hk : k < 2 ^ w) :
    (Op.copy d s : Op realRAM r).eval w x = some (x.set d (.inl k)) := by
  simp [Op.eval, Data.move, realRAM, Algebraic.admissible, hs, hk]

theorem eval_copy_real {r w : ℕ} {d s : Fin r} {v : ℝ} {x : Data realRAM r}
    (hs : x.regs s = .inr v) :
    (Op.copy d s : Op realRAM r).eval w x = some (x.set d (.inr v)) := by
  simp [Op.eval, Data.move, realRAM, Algebraic.admissible, hs]

theorem eval_load_word {r w : ℕ} {d a : Fin r} {addr k : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl addr) (haddr : addr < 2 ^ w) (hm : x.mem addr = .inl k)
    (hk : k < 2 ^ w) :
    (Op.load d a : Op realRAM r).eval w x = some (x.set d (.inl k)) := by
  simp [Op.eval, realRAM, Algebraic.address, Data.move, Algebraic.admissible, ha, haddr, hm, hk]

theorem eval_load_real {r w : ℕ} {d a : Fin r} {addr : ℕ} {v : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inl addr) (haddr : addr < 2 ^ w) (hm : x.mem addr = .inr v) :
    (Op.load d a : Op realRAM r).eval w x = some (x.set d (.inr v)) := by
  simp [Op.eval, realRAM, Algebraic.address, Data.move, Algebraic.admissible, ha, haddr, hm]

theorem eval_load_any {r w : ℕ} {d a : Fin r} {addr : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl addr) (haddr : addr < 2 ^ w)
    (hv : realRAM.admissible w (x.mem addr) = true) :
    (Op.load d a : Op realRAM r).eval w x = some (x.set d (x.mem addr)) := by
  simp [Op.eval, realRAM, Algebraic.address, Data.move, ha, haddr]
  simpa [realRAM] using hv

theorem eval_store_word {r w : ℕ} {a s : Fin r} {addr k : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl addr) (haddr : addr < 2 ^ w) (hs : x.regs s = .inl k) (hk : k < 2 ^ w) :
    (Op.store a s : Op realRAM r).eval w x = some (x.write addr (.inl k)) := by
  simp [Op.eval, realRAM, Algebraic.address, Algebraic.admissible, ha, haddr, hs, hk]

theorem eval_store_real {r w : ℕ} {a s : Fin r} {addr : ℕ} {v : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inl addr) (haddr : addr < 2 ^ w) (hs : x.regs s = .inr v) :
    (Op.store a s : Op realRAM r).eval w x = some (x.write addr (.inr v)) := by
  simp [Op.eval, realRAM, Algebraic.address, Algebraic.admissible, ha, haddr, hs]

theorem eval_store_any {r w : ℕ} {a s : Fin r} {addr : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl addr) (haddr : addr < 2 ^ w)
    (hv : realRAM.admissible w (x.regs s) = true) :
    (Op.store a s : Op realRAM r).eval w x = some (x.write addr (x.regs s)) := by
  simp [Op.eval, realRAM, Algebraic.address, ha, haddr]
  simpa [realRAM] using hv

theorem eval_wordAdd {r w : ℕ} {d a b : Fin r} {na nb : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl na) (hb : x.regs b = .inl nb) (hsum : na + nb < 2 ^ w) :
    (Op.alu .wordAdd d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inl (na + nb))) := by
  have hna : na < 2 ^ w := by omega
  have hnb : nb < 2 ^ w := by omega
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, Data.put, Algebraic.admissible,
    hna, hnb, hsum]

theorem eval_wordSub {r w : ℕ} {d a b : Fin r} {na nb : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl na) (hb : x.regs b = .inl nb) (hle : nb ≤ na) (hna : na < 2 ^ w) :
    (Op.alu .wordSub d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inl (na - nb))) := by
  have hnb : nb < 2 ^ w := by omega
  have hsub : na - nb < 2 ^ w := by omega
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, hle, Data.put, Algebraic.admissible,
    hna, hnb, hsub]

theorem eval_wordMul {r w : ℕ} {d a b : Fin r} {na nb : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl na) (hb : x.regs b = .inl nb)
    (hna : na < 2 ^ w) (hnb : nb < 2 ^ w) (hprod : na * nb < 2 ^ w) :
    (Op.alu .wordMul d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inl (na * nb))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, Data.put, Algebraic.admissible,
    hna, hnb, hprod]

theorem eval_add {r w : ℕ} {d a b : Fin r} {va vb : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (Op.alu .add d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inr (va + vb))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, Data.put, Algebraic.admissible]

theorem eval_sub {r w : ℕ} {d a b : Fin r} {va vb : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (Op.alu .sub d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inr (va - vb))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, Data.put, Algebraic.admissible]

theorem eval_mul {r w : ℕ} {d a b : Fin r} {va vb : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (Op.alu .mul d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inr (va * vb))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, Data.put, Algebraic.admissible]

theorem eval_div {r w : ℕ} {d a b : Fin r} {va vb : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) (hvb : vb ≠ 0) :
    (Op.alu .div d (args2 a b) : Op realRAM r).eval w x = some (x.set d (.inr (va / vb))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args2, ha, hb, hvb, Data.put, Algebraic.admissible]

theorem eval_neg {r w : ℕ} {d a : Fin r} {va : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) :
    (Op.alu .neg d (args1 a) : Op realRAM r).eval w x = some (x.set d (.inr (-va))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args1, ha, Data.put, Algebraic.admissible]

theorem eval_toField {r w : ℕ} {d a : Fin r} {na : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl na) (hna : na < 2 ^ w) :
    (Op.alu .toField d (args1 a) : Op realRAM r).eval w x = some (x.set d (.inr (na : ℝ))) := by
  simp [Op.eval, realRAM, Algebraic.evalOp, args1, ha, Data.put, Algebraic.admissible, hna]

theorem eval_cWordLt {r w : ℕ} {a b : Fin r} {na nb : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl na) (hb : x.regs b = .inl nb) (hna : na < 2 ^ w) (hnb : nb < 2 ^ w) :
    (cWordLt a b).eval w x = some (decide (na < nb)) := by
  simp [cWordLt, Cond.eval, realRAM, Algebraic.evalTest, Algebraic.admissible, args2, ha, hb,
    hna, hnb]

theorem eval_cWordEq {r w : ℕ} {a b : Fin r} {na nb : ℕ} {x : Data realRAM r}
    (ha : x.regs a = .inl na) (hb : x.regs b = .inl nb) (hna : na < 2 ^ w) (hnb : nb < 2 ^ w) :
    (cWordEq a b).eval w x = some (decide (na = nb)) := by
  simp [cWordEq, Cond.eval, realRAM, Algebraic.evalTest, Algebraic.admissible, args2, ha, hb,
    hna, hnb]

theorem eval_cRealLt {r w : ℕ} {a b : Fin r} {va vb : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (cRealLt a b).eval w x = some (decide (va < vb)) := by
  simp [cRealLt, Cond.eval, realRAM, Algebraic.evalTest, Algebraic.admissible, args2, ha, hb]

theorem eval_cRealEq {r w : ℕ} {a b : Fin r} {va vb : ℝ} {x : Data realRAM r}
    (ha : x.regs a = .inr va) (hb : x.regs b = .inr vb) :
    (cRealEq a b).eval w x = some (decide (va = vb)) := by
  simp [cRealEq, Cond.eval, realRAM, Algebraic.evalTest, Algebraic.admissible, args2, ha, hb]

/-- Zero all registers `0 .. k - 1` of a `Fin r` machine in `k` instructions. -/
def rZeroRegsAux (r : ℕ) : (k : ℕ) → k ≤ r → RCode r
  | 0, _ => .skip
  | k + 1, hk => .seq (rZeroRegsAux r k (by omega)) (rConstW ⟨k, hk⟩ 0)

/-- Zero all `r` registers of a `Fin r` machine in `r` instructions without touching memory. -/
def rZeroRegs (r : ℕ) : RCode r := rZeroRegsAux r r le_rfl

theorem rZeroRegs_size (r : ℕ) : (rZeroRegs r).size = r := by
  have haux : ∀ (k : ℕ) (hk : k ≤ r), (rZeroRegsAux r k hk).size = k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp [rZeroRegsAux, rConstW, RCode.size, ih]
  exact haux r le_rfl

theorem rZeroRegs_spec {r w base : ℕ} {p : Program realRAM r}
    (hAt : CodeAt p base (rZeroRegs r)) (hPC : base + (rZeroRegs r).size < 2 ^ w)
    (x : Data realRAM r) :
    RRuns w p base (rZeroRegs r) x (Data.init (.inl 0) x.mem) r := by
  have haux : ∀ (k : ℕ) (hk : k ≤ r), CodeAt p base (rZeroRegsAux r k hk) →
      base + (rZeroRegsAux r k hk).size < 2 ^ w →
      ∃ y : Data realRAM r,
        RRuns w p base (rZeroRegsAux r k hk) x y k ∧
        y.mem = x.mem ∧ ∀ j : Fin r, j.val < k → y.regs j = .inl 0 := by
    intro k
    induction k with
    | zero =>
      intro _ _ _
      exact ⟨x, RRuns.skip, rfl, fun _ h ↦ by omega⟩
    | succ k ih =>
      intro hk hA hP
      have hsz : (rZeroRegsAux r (k + 1) hk).size = (rZeroRegsAux r k (by omega)).size + 1 := rfl
      obtain ⟨y, hyR, hyM, hyRegs⟩ := ih (by omega) (codeAt_seq_left hA) (by omega)
      have hw0 : (0 : ℕ) < 2 ^ w := Nat.two_pow_pos w
      have hop := RRuns.op (codeAt_seq_right hA) (by omega)
        (eval_constW (x := y) (d := ⟨k, hk⟩) hw0)
      refine ⟨y.set ⟨k, hk⟩ (.inl 0), hyR.seq hop, hyM, fun j hj ↦ ?_⟩
      by_cases hjk : j.val = k
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hjeq; simp [Data.set]
      · simp only [Data.set, Function.update]
        have hne : j ≠ ⟨k, hk⟩ := fun heq ↦ hjk (congrArg Fin.val heq)
        simp [hne, hyRegs j (by omega)]
  obtain ⟨y, hyR, hyM, hyRegs⟩ := haux r le_rfl hAt hPC
  have hyEq : y = Data.init (Sum.inl 0 : ℕ ⊕ ℝ) x.mem := by
    ext j
    · exact hyRegs j j.isLt
    · exact congrFun hyM _
  exact hyEq ▸ hyR

/-- Zero memory addresses `[rIdx, rEnd)` with `.inl 0`
(assumes `rOne = .inl 1`, `rZero = .inl 0`). -/
def rZeroRange {r : ℕ} (rIdx rEnd rZero rOne : Fin r) : RCode r :=
  .whileLoop (cWordLt rIdx rEnd)
    (.seq (rStore rIdx rZero) (rWordAdd rIdx rIdx rOne))

theorem rZeroRange_size {r : ℕ} (rIdx rEnd rZero rOne : Fin r) :
    (rZeroRange rIdx rEnd rZero rOne).size = 5 := by rfl

theorem rZeroRange_spec {r w base : ℕ} {p : Program realRAM r}
    {rIdx rEnd rZero rOne : Fin r}
    (hne1 : rIdx ≠ rEnd) (hne2 : rIdx ≠ rZero) (hne3 : rIdx ≠ rOne)
    (hAt : CodeAt p base (rZeroRange rIdx rEnd rZero rOne))
    (hPC : base + (rZeroRange rIdx rEnd rZero rOne).size < 2 ^ w) :
    ∀ (k : ℕ) (lo hi : ℕ) (x : Data realRAM r),
      lo ≤ hi → hi - lo = k → hi < 2 ^ w →
      x.regs rIdx = .inl lo → x.regs rEnd = .inl hi →
      x.regs rZero = .inl 0 → x.regs rOne = .inl 1 →
      ∃ y : Data realRAM r,
        RRuns w p base (rZeroRange rIdx rEnd rZero rOne) x y (4 * k + 2) ∧
        (∀ a, lo ≤ a → a < hi → y.mem a = .inl 0) ∧
        (∀ a, (a < lo ∨ hi ≤ a) → y.mem a = x.mem a) ∧
        (∀ j, j ≠ rIdx → y.regs j = x.regs j) ∧ y.regs rIdx = .inl hi := by
  intro k
  induction k with
  | zero =>
    intro lo hi x hle hdiff hhi hI hE hZ hO
    have heq : lo = hi := by omega
    subst heq
    have hc := eval_cWordLt (w := w) hI hE hhi hhi
    simp only [lt_self_iff_false, decide_false] at hc
    exact ⟨x, RRuns.while_false hAt hPC hc, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl,
      fun _ _ ↦ rfl, hI⟩
  | succ k ih =>
    intro lo hi x hle hdiff hhi hI hE hZ hO
    have hlt : lo < hi := by omega
    have hlo : lo < 2 ^ w := hlt.trans hhi
    have hc := eval_cWordLt (w := w) hI hE hlo hhi
    simp only [hlt, decide_true] at hc
    have hBody := codeAt_while_body hAt
    have hPCs : base + 5 < 2 ^ w := by
      simp [rZeroRange, rStore, rWordAdd, RCode.size] at hPC; omega
    have hst := RRuns.op (w := w) (codeAt_seq_left hBody) (by omega)
      (eval_store_word hI hlo hZ (Nat.two_pow_pos w))
    set x1 := x.write lo (.inl 0)
    have hadd := RRuns.op (w := w) (codeAt_seq_right hBody)
      (by simp [rStore]; omega)
      (eval_wordAdd (x := x1) (d := rIdx) hI hO (by omega))
    set x2 := x1.set rIdx (.inl (lo + 1))
    have h2I : x2.regs rIdx = .inl (lo + 1) := by simp [x2, Data.set]
    have h2E : x2.regs rEnd = .inl hi := by simp [x2, x1, Data.set, Data.write, hne1.symm, hE]
    have h2Z : x2.regs rZero = .inl 0 := by simp [x2, x1, Data.set, Data.write, hne2.symm, hZ]
    have h2O : x2.regs rOne = .inl 1 := by simp [x2, x1, Data.set, Data.write, hne3.symm, hO]
    obtain ⟨y, hyR, hyZ, hyPres, hyRegs, hyIdx⟩ := ih (lo + 1) hi x2 (by omega) (by omega) hhi
      h2I h2E h2Z h2O
    refine ⟨y, ?_, fun a ha1 ha2 ↦ ?_, fun a ha ↦ ?_, fun j hj ↦ ?_, hyIdx⟩
    · have hrun := RRuns.while_step hAt hPC hc (hst.seq hadd) hyR
      exact (show 1 + 1 + 2 + (4 * k + 2) = 4 * (k + 1) + 2 by omega) ▸ hrun
    · by_cases hal : a = lo
      · subst hal
        rw [hyPres a (Or.inl (by omega))]; simp [x2, x1, Data.set, Data.write]
      · exact hyZ a (by omega) ha2
    · rw [hyPres a (by rcases ha with h | h <;> [left; right] <;> omega)]
      simp only [x2, x1, Data.set, Data.write, Function.update]
      have hne : a ≠ lo := by rcases ha with h | h <;> omega
      simp [hne]
    · rw [hyRegs j hj]; simp [x2, x1, Data.set, Data.write, hj]

/-- Copy `rN` memory cells from `[rSrc, rSrc + rN)` to `[rDst, rDst + rN)` using scratch registers
`rI, rA1, rA2, rTmpVal` (assumes `rOne = .inl 1`). -/
def rCopyRange {r : ℕ} (rSrc rDst rN rI rA1 rA2 rVal rOne : Fin r) : RCode r :=
  .seq (rConstW rI 0)
    (.whileLoop (cWordLt rI rN)
      (rSeqList [rWordAdd rA1 rSrc rI, rLoad rVal rA1, rWordAdd rA2 rDst rI,
        rStore rA2 rVal, rWordAdd rI rI rOne]))

theorem rCopyRange_size {r : ℕ} (rSrc rDst rN rI rA1 rA2 rVal rOne : Fin r) :
    (rCopyRange rSrc rDst rN rI rA1 rA2 rVal rOne).size = 9 := by rfl

theorem rCopyRange_spec {r w base : ℕ} {p : Program realRAM r}
    {rSrc rDst rN rI rA1 rA2 rVal rOne : Fin r}
    (hdisj : ∀ a ∈ ([rI, rA1, rA2, rVal] : List (Fin r)),
      ∀ b ∈ ([rSrc, rDst, rN, rOne] : List (Fin r)), a ≠ b)
    (hnd : ([rI, rA1, rA2, rVal] : List (Fin r)).Nodup)
    (hAt : CodeAt p base (rCopyRange rSrc rDst rN rI rA1 rA2 rVal rOne))
    (hPC : base + (rCopyRange rSrc rDst rN rI rA1 rA2 rVal rOne).size < 2 ^ w)
    {src dst n : ℕ} {x : Data realRAM r}
    (hSrc : x.regs rSrc = .inl src) (hDst : x.regs rDst = .inl dst)
    (hN : x.regs rN = .inl n) (hOne : x.regs rOne = .inl 1)
    (hSrcW : src + n < 2 ^ w) (hDstW : dst + n < 2 ^ w)
    (hDisjMem : src + n ≤ dst ∨ dst + n ≤ src)
    (hAdm : ∀ t < n, realRAM.admissible w (x.mem (src + t)) = true) :
    ∃ y : Data realRAM r,
      RRuns w p base (rCopyRange rSrc rDst rN rI rA1 rA2 rVal rOne) x y (7 * n + 3) ∧
      (∀ t < n, y.mem (dst + t) = x.mem (src + t)) ∧
      (∀ a, (a < dst ∨ dst + n ≤ a) → y.mem a = x.mem a) ∧
      (∀ j, j ∉ ([rI, rA1, rA2, rVal] : List (Fin r)) → y.regs j = x.regs j) := by
  have hI_S : rI ≠ rSrc := hdisj _ (by simp) _ (by simp)
  have hI_D : rI ≠ rDst := hdisj _ (by simp) _ (by simp)
  have hI_N : rI ≠ rN := hdisj _ (by simp) _ (by simp)
  have hI_O : rI ≠ rOne := hdisj _ (by simp) _ (by simp)
  have hA1_S : rA1 ≠ rSrc := hdisj _ (by simp) _ (by simp)
  have hA1_D : rA1 ≠ rDst := hdisj _ (by simp) _ (by simp)
  have hA1_N : rA1 ≠ rN := hdisj _ (by simp) _ (by simp)
  have hA1_O : rA1 ≠ rOne := hdisj _ (by simp) _ (by simp)
  have hA2_S : rA2 ≠ rSrc := hdisj _ (by simp) _ (by simp)
  have hA2_D : rA2 ≠ rDst := hdisj _ (by simp) _ (by simp)
  have hA2_N : rA2 ≠ rN := hdisj _ (by simp) _ (by simp)
  have hA2_O : rA2 ≠ rOne := hdisj _ (by simp) _ (by simp)
  have hV_S : rVal ≠ rSrc := hdisj _ (by simp) _ (by simp)
  have hV_D : rVal ≠ rDst := hdisj _ (by simp) _ (by simp)
  have hV_N : rVal ≠ rN := hdisj _ (by simp) _ (by simp)
  have hV_O : rVal ≠ rOne := hdisj _ (by simp) _ (by simp)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd
  have hI_A1 : rI ≠ rA1 := fun h ↦ hnd.1 (Or.inl h)
  have hI_A2 : rI ≠ rA2 := fun h ↦ hnd.1 (Or.inr (Or.inl h))
  have hI_V : rI ≠ rVal := fun h ↦ hnd.1 (Or.inr (Or.inr h))
  have hA1_A2 : rA1 ≠ rA2 := fun h ↦ hnd.2.1 (Or.inl h)
  have hA1_V : rA1 ≠ rVal := fun h ↦ hnd.2.1 (Or.inr h)
  have hA2_V : rA2 ≠ rVal := hnd.2.2.1
  have hPC9 : base + 9 < 2 ^ w := by
    simp [rCopyRange, rConstW, rSeqList, rWordAdd, rLoad, rStore, RCode.size] at hPC; omega
  have hinit := RRuns.op (w := w) (codeAt_seq_left hAt) (by omega)
    (eval_constW (x := x) (d := rI) (Nat.two_pow_pos w))
  set x0 := x.set rI (.inl 0)
  have hLoopAt : CodeAt p (base + 1)
      (.whileLoop (cWordLt rI rN)
        (rSeqList [rWordAdd rA1 rSrc rI, rLoad rVal rA1, rWordAdd rA2 rDst rI,
          rStore rA2 rVal, rWordAdd rI rI rOne])) := by
    simpa [rConstW, RCode.size] using codeAt_seq_right hAt
  have hLoopPC : base + 1 + (RCode.whileLoop (cWordLt rI rN)
      (rSeqList [rWordAdd rA1 rSrc rI, rLoad rVal rA1, rWordAdd rA2 rDst rI,
        rStore rA2 rVal, rWordAdd rI rI rOne])).size < 2 ^ w := by
    simp [rSeqList, rWordAdd, rLoad, rStore, RCode.size]; omega
  have hloop : ∀ (rem i : ℕ) (z : Data realRAM r),
      i + rem = n → z.regs rI = .inl i →
      z.regs rSrc = .inl src → z.regs rDst = .inl dst →
      z.regs rN = .inl n → z.regs rOne = .inl 1 →
      (∀ t < n, z.mem (src + t) = x.mem (src + t)) →
      ∃ y : Data realRAM r,
        RRuns w p (base + 1)
          (.whileLoop (cWordLt rI rN)
            (rSeqList [rWordAdd rA1 rSrc rI, rLoad rVal rA1, rWordAdd rA2 rDst rI,
              rStore rA2 rVal, rWordAdd rI rI rOne])) z y (7 * rem + 2) ∧
        (∀ t, i ≤ t → t < n → y.mem (dst + t) = x.mem (src + t)) ∧
        (∀ a, (a < dst + i ∨ dst + n ≤ a) → y.mem a = z.mem a) ∧
        (∀ j, j ∉ ([rI, rA1, rA2, rVal] : List (Fin r)) → y.regs j = z.regs j) := by
    intro rem
    induction rem with
    | zero =>
      intro i z hi zI zS zD zN zO _
      have heq : i = n := by omega
      subst heq
      have hc := eval_cWordLt (w := w) zI zN (by omega) (by omega)
      simp only [lt_self_iff_false, decide_false] at hc
      exact ⟨z, RRuns.while_false hLoopAt hLoopPC hc, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl,
        fun _ _ ↦ rfl⟩
    | succ rem ih =>
      intro i z hi zI zS zD zN zO zSrc
      have hilt : i < n := by omega
      have hc := eval_cWordLt (w := w) zI zN (by omega) (by omega)
      simp only [hilt, decide_true] at hc
      have hB := codeAt_while_body hLoopAt
      have hs1 := RRuns.op (w := w) (codeAt_seq_left hB) (by omega)
        (eval_wordAdd (x := z) (d := rA1) zS zI (by omega))
      set z1 := z.set rA1 (.inl (src + i))
      have hB2 := codeAt_seq_right hB
      have hz1_A1 : z1.regs rA1 = .inl (src + i) := by simp [z1, Data.set]
      have hz1_mem : z1.mem (src + i) = x.mem (src + i) := zSrc i hilt
      have hs2 := RRuns.op (w := w) (codeAt_seq_left hB2)
        (by simp [rWordAdd]; omega)
        (eval_load_any (x := z1) (d := rVal) hz1_A1 (by omega) (hz1_mem ▸ hAdm i hilt))
      set z2 := z1.set rVal (x.mem (src + i))
      have hB3 := codeAt_seq_right hB2
      have hz2_D : z2.regs rDst = .inl dst := by
        simp [z2, z1, Data.set, hV_D.symm, hA1_D.symm, zD]
      have hz2_I : z2.regs rI = .inl i := by
        simp [z2, z1, Data.set, hI_V, hI_A1, zI]
      have hs3 := RRuns.op (w := w) (codeAt_seq_left hB3)
        (by simp [rWordAdd, rLoad]; omega)
        (eval_wordAdd (x := z2) (d := rA2) hz2_D hz2_I (by omega))
      set z3 := z2.set rA2 (.inl (dst + i))
      have hB4 := codeAt_seq_right hB3
      have hz3_A2 : z3.regs rA2 = .inl (dst + i) := by simp [z3, Data.set]
      have hz3_V : z3.regs rVal = x.mem (src + i) := by
        simp [z3, z2, Data.set, hA2_V.symm]
      have hs4 := RRuns.op (w := w) (codeAt_seq_left hB4)
        (by simp [rWordAdd, rLoad]; omega)
        (eval_store_any (x := z3) hz3_A2 (by omega) (hz3_V ▸ hAdm i hilt))
      set z4 := z3.write (dst + i) (x.mem (src + i))
      have hB5 := codeAt_seq_right hB4
      have hz4_I : z4.regs rI = .inl i := by
        simp [z4, z3, z2, z1, Data.write, Data.set, hI_A2, hI_V, hI_A1, zI]
      have hz4_O : z4.regs rOne = .inl 1 := by
        simp [z4, z3, z2, z1, Data.write, Data.set, hA2_O.symm, hV_O.symm, hA1_O.symm, zO]
      have hs5 := RRuns.op (w := w) hB5
        (by simp [rWordAdd, rLoad, rStore]; omega)
        (eval_wordAdd (x := z4) (d := rI) hz4_I hz4_O (by omega))
      set z5 := z4.set rI (.inl (i + 1))
      have hs2' : RRuns w p (base + 1 + 2 + (rWordAdd rA1 rSrc rI).size)
          (rLoad rVal rA1) z1 z2 1 := by
        simpa [rLoad, z2, hz1_mem] using hs2
      have hs4' : RRuns w p
          (base + 1 + 2 + (rWordAdd rA1 rSrc rI).size + (rLoad rVal rA1).size +
            (rWordAdd rA2 rDst rI).size) (rStore rA2 rVal) z3 z4 1 := by
        simpa [rStore, z4, hz3_V] using hs4
      have hbodyR : RRuns w p (base + 1 + 2)
          (rSeqList [rWordAdd rA1 rSrc rI, rLoad rVal rA1, rWordAdd rA2 rDst rI,
            rStore rA2 rVal, rWordAdd rI rI rOne]) z z5 5 :=
        hs1.seq (hs2'.seq (hs3.seq (hs4'.seq hs5)))
      have hz5_src : ∀ t < n, z5.mem (src + t) = x.mem (src + t) := by
        intro t ht
        have hne : src + t ≠ dst + i := by rcases hDisjMem with h | h <;> omega
        simp only [z5, z4, z3, z2, z1, Data.set, Data.write, Function.update, hne]
        exact zSrc t ht
      obtain ⟨y, hyR, hyC, hyP, hyRegs⟩ := ih (i + 1) z5 (by omega)
        (by simp [z5, Data.set])
        (by simp [z5, z4, z3, z2, z1, Data.set, Data.write, hI_S.symm, hA2_S.symm, hV_S.symm,
          hA1_S.symm, zS])
        (by simp [z5, z4, z3, z2, z1, Data.set, Data.write, hI_D.symm, hA2_D.symm, hV_D.symm,
          hA1_D.symm, zD])
        (by simp [z5, z4, z3, z2, z1, Data.set, Data.write, hI_N.symm, hA2_N.symm, hV_N.symm,
          hA1_N.symm, zN])
        (by simp [z5, z4, z3, z2, z1, Data.set, Data.write, hI_O.symm, hA2_O.symm, hV_O.symm,
          hA1_O.symm, zO])
        hz5_src
      refine ⟨y, ?_, fun t ht1 ht2 ↦ ?_, fun a ha ↦ ?_, fun j hj ↦ ?_⟩
      · have hrun := RRuns.while_step hLoopAt hLoopPC hc hbodyR hyR
        exact (show 5 + 2 + (7 * rem + 2) = 7 * (rem + 1) + 2 by omega) ▸ hrun
      · by_cases hti : t = i
        · subst hti
          rw [hyP (dst + t) (Or.inl (by omega))]
          simp [z5, z4, Data.set, Data.write]
        · exact hyC t (by omega) ht2
      · rw [hyP a (by rcases ha with h | h <;> [left; right] <;> omega)]
        have hne : a ≠ dst + i := by rcases ha with h | h <;> omega
        simp [z5, z4, z3, z2, z1, Data.set, Data.write, Function.update, hne]
      · rw [hyRegs j hj]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        simp [z5, z4, z3, z2, z1, Data.set, Data.write, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  obtain ⟨y, hyR, hyC, hyP, hyRegs⟩ := hloop n 0 x0 (by omega)
    (by simp [x0, Data.set]) (by simp [x0, Data.set, hI_S.symm, hSrc])
    (by simp [x0, Data.set, hI_D.symm, hDst]) (by simp [x0, Data.set, hI_N.symm, hN])
    (by simp [x0, Data.set, hI_O.symm, hOne]) (fun _ _ ↦ rfl)
  refine ⟨y, ?_, fun t ht ↦ hyC t (Nat.zero_le _) ht, fun a ha ↦ ?_, fun j hj ↦ ?_⟩
  · have hrun := hinit.seq hyR
    exact (show 1 + (7 * n + 2) = 7 * n + 3 by omega) ▸ hrun
  · exact hyP a (by simpa using ha)
  · rw [hyRegs j hj]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    simp [x0, Data.set, hj.1]

end Papers.arxiv_2604_23330

end
