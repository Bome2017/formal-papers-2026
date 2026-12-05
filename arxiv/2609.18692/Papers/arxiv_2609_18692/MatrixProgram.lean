module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Vinciguerra, "An Operator Approach
   to Register Programs for Catalytic Computing", arXiv:2609.18692,
   https://arxiv.org/abs/2609.18692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18692.SequentialPowering
public import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Matrix-Input Register Programs and Non-Commutative Cook–Mertz Identity

This module defines executable matrix-input register programs (`MatrixRegInstr`, `MatrixRegProg`),
program inversion, output scaling, reindexing, clean composition (`matComposeClean`), the
non-commutative Cook–Mertz finite-difference identity (`noncomm_cook_mertz`), and finite-difference
matrix powering (`matFiniteDiffProg`).
-/

public section

namespace Papers.arxiv_2609_18692

open Matrix MvPolynomial

/-! ### Executable matrix-input register programs -/

/-- A single instruction of a matrix-input register program on `s` scalar registers over `K`,
taking an `m × m` input matrix `A : Matrix (Fin m) (Fin m) K`:
* `.basic i p hvar`: adds `p(registers)` into scalar register `i` (`i ∉ p.vars`);
* `.matInput block c`: performs one input access to `A`, adding `c * A uv.1 uv.2` into scalar
  register `block uv` for all `uv : Fin m × Fin m`. -/
inductive MatrixRegInstr (K : Type*) [CommRing K] (m s : ℕ) where
  | basic (i : Fin s) (p : MvPolynomial (Fin s) K) (hvar : i ∉ p.vars)
  | matInput (block : Fin m × Fin m ↪ Fin s) (c : K)

/-- A matrix-input register program on `s` scalar registers over `K`. -/
abbrev MatrixRegProg (K : Type*) [CommRing K] (m s : ℕ) := List (MatrixRegInstr K m s)

/-- Whether an instruction accesses the input matrix `A`. -/
def MatrixRegInstr.isInput {K : Type*} [CommRing K] {m s : ℕ} : MatrixRegInstr K m s → Bool
  | .basic _ _ _ => false
  | .matInput _ _ => true

@[simp] theorem MatrixRegInstr.isInput_basic {K : Type*} [CommRing K] {m s : ℕ}
    (i : Fin s) (p : MvPolynomial (Fin s) K) (hvar : i ∉ p.vars) :
    (MatrixRegInstr.basic (m := m) i p hvar).isInput = false := by
  simp [MatrixRegInstr.isInput]

@[simp] theorem MatrixRegInstr.isInput_matInput {K : Type*} [CommRing K] {m s : ℕ}
    (block : Fin m × Fin m ↪ Fin s) (c : K) :
    (MatrixRegInstr.matInput block c).isInput = true := by
  simp [MatrixRegInstr.isInput]

/-- Total number of input accesses to `A` in a matrix register program. -/
def MatrixRegProg.inputCount {K : Type*} [CommRing K] {m s : ℕ} : MatrixRegProg K m s → ℕ
  | [] => 0
  | instr :: P => (if instr.isInput then 1 else 0) + MatrixRegProg.inputCount P

@[simp] theorem MatrixRegProg.inputCount_nil {K : Type*} [CommRing K] {m s : ℕ} :
    MatrixRegProg.inputCount ([] : MatrixRegProg K m s) = 0 := by
  simp [MatrixRegProg.inputCount]

@[simp] theorem MatrixRegProg.inputCount_cons {K : Type*} [CommRing K] {m s : ℕ}
    (instr : MatrixRegInstr K m s) (P : MatrixRegProg K m s) :
    MatrixRegProg.inputCount (instr :: P) =
      (if instr.isInput then 1 else 0) + MatrixRegProg.inputCount P := by
  simp [MatrixRegProg.inputCount]

theorem MatrixRegProg.inputCount_append {K : Type*} [CommRing K] {m s : ℕ}
    (P Q : MatrixRegProg K m s) :
    MatrixRegProg.inputCount (P ++ Q) =
      MatrixRegProg.inputCount P + MatrixRegProg.inputCount Q := by
  induction P with
  | nil => simp
  | cons instr P ih =>
    simp only [List.cons_append, MatrixRegProg.inputCount_cons, ih, Nat.add_assoc]

/-- Execute a single matrix-input register instruction on a scalar register state `st`. -/
noncomputable def MatrixRegInstr.eval {K : Type*} [CommRing K] {m s : ℕ}
    (instr : MatrixRegInstr K m s) (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) : Fin s → K :=
  match instr with
  | .basic i p _ => Function.update st i (st i + MvPolynomial.aeval st p)
  | .matInput block c => fun idx =>
      if h : ∃ uv, block uv = idx then st idx + c * A h.choose.1 h.choose.2 else st idx

@[simp] theorem MatrixRegInstr.eval_basic {K : Type*} [CommRing K] {m s : ℕ}
    (i : Fin s) (p : MvPolynomial (Fin s) K) (hvar : i ∉ p.vars)
    (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    (MatrixRegInstr.basic (m := m) i p hvar).eval A st =
      Function.update st i (st i + MvPolynomial.aeval st p) := by
  simp [MatrixRegInstr.eval]

/-- Execute a matrix-input register program sequentially on a scalar register state `st`. -/
noncomputable def MatrixRegProg.eval {K : Type*} [CommRing K] {m s : ℕ} :
    MatrixRegProg K m s → Matrix (Fin m) (Fin m) K → (Fin s → K) → (Fin s → K)
  | [], _, st => st
  | instr :: P, A, st => MatrixRegProg.eval P A (instr.eval A st)

@[simp] theorem MatrixRegProg.eval_nil {K : Type*} [CommRing K] {m s : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    MatrixRegProg.eval ([] : MatrixRegProg K m s) A st = st := by
  simp [MatrixRegProg.eval]

@[simp] theorem MatrixRegProg.eval_cons {K : Type*} [CommRing K] {m s : ℕ}
    (instr : MatrixRegInstr K m s) (P : MatrixRegProg K m s)
    (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    MatrixRegProg.eval (instr :: P) A st = MatrixRegProg.eval P A (instr.eval A st) := by
  simp [MatrixRegProg.eval]

theorem MatrixRegProg.eval_append {K : Type*} [CommRing K] {m s : ℕ}
    (P Q : MatrixRegProg K m s) (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    MatrixRegProg.eval (P ++ Q) A st =
      MatrixRegProg.eval Q A (MatrixRegProg.eval P A st) := by
  induction P generalizing st with
  | nil => simp
  | cons instr P ih =>
    simp only [List.cons_append, MatrixRegProg.eval_cons]
    exact ih (instr.eval A st)

theorem MatrixRegInstr.eval_matInput_apply {K : Type*} [CommRing K] {m s : ℕ}
    (block : Fin m × Fin m ↪ Fin s) (c : K) (A : Matrix (Fin m) (Fin m) K)
    (st : Fin s → K) (uv : Fin m × Fin m) :
    (MatrixRegInstr.matInput block c).eval A st (block uv) = st (block uv) + c * A uv.1 uv.2 := by
  simp only [MatrixRegInstr.eval]
  have h : ∃ uv', block uv' = block uv := ⟨uv, rfl⟩
  simp only [h, ↓reduceDIte]
  have heq : h.choose = uv := block.injective h.choose_spec
  rw [heq]

theorem MatrixRegInstr.eval_matInput_of_notMem {K : Type*} [CommRing K] {m s : ℕ}
    (block : Fin m × Fin m ↪ Fin s) (c : K) (A : Matrix (Fin m) (Fin m) K)
    (st : Fin s → K) {idx : Fin s} (hidx : idx ∉ Set.range block) :
    (MatrixRegInstr.matInput block c).eval A st idx = st idx := by
  simp only [MatrixRegInstr.eval]
  have h : ¬ ∃ uv, block uv = idx := hidx
  simp only [h, ↓reduceDIte]

/-- An instruction is passive with respect to the `m × m` output block `outBlock` if it never
reads any scalar register in `Set.range outBlock`. -/
def MatrixRegInstr.IsPassive {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) : MatrixRegInstr K m s → Prop
  | .basic _ p _ => ∀ uv, outBlock uv ∉ p.vars
  | .matInput _ _ => True

@[simp] theorem MatrixRegInstr.isPassive_basic {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (i : Fin s) (p : MvPolynomial (Fin s) K)
    (hvar : i ∉ p.vars) :
    (MatrixRegInstr.basic i p hvar).IsPassive outBlock ↔ ∀ uv, outBlock uv ∉ p.vars := by
  simp [MatrixRegInstr.IsPassive]

@[simp] theorem MatrixRegInstr.isPassive_matInput {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (block : Fin m × Fin m ↪ Fin s) (c : K) :
    (MatrixRegInstr.matInput block c).IsPassive outBlock ↔ True := by
  simp [MatrixRegInstr.IsPassive]

/-- A program is passive with respect to `outBlock` if every instruction is passive. -/
def MatrixRegProg.IsPassive {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s) : Prop :=
  ∀ instr ∈ P, instr.IsPassive outBlock

theorem MatrixRegProg.isPassive_iff {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s) :
    P.IsPassive outBlock ↔ ∀ instr ∈ P, instr.IsPassive outBlock :=
  Iff.rfl

/-- A program cleanly computes a matrix function `F` into the `m × m` output block `outBlock` if
for every input matrix `A` and every initial scalar state `st`, every register `outBlock uv`
receives `+ F A uv.1 uv.2` and every register outside `Set.range outBlock` is restored. -/
def MatrixRegProg.CleanlyComputes {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s)
    (F : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K),
    (∀ uv : Fin m × Fin m, P.eval A st (outBlock uv) = st (outBlock uv) + F A uv.1 uv.2) ∧
    (∀ idx : Fin s, idx ∉ Set.range outBlock → P.eval A st idx = st idx)

theorem MatrixRegProg.cleanlyComputes_iff {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s)
    (F : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K) :
    P.CleanlyComputes outBlock F ↔
      ∀ (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K),
        (∀ uv : Fin m × Fin m, P.eval A st (outBlock uv) = st (outBlock uv) + F A uv.1 uv.2) ∧
        (∀ idx : Fin s, idx ∉ Set.range outBlock → P.eval A st idx = st idx) :=
  Iff.rfl

/-- No `.matInput` instruction writes into `Set.range outBlock`. -/
def MatrixRegProg.InputDisjoint {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s) : Prop :=
  ∀ block c, MatrixRegInstr.matInput block c ∈ P → Disjoint (Set.range block) (Set.range outBlock)

theorem MatrixRegProg.inputDisjoint_iff {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (P : MatrixRegProg K m s) :
    P.InputDisjoint outBlock ↔
      ∀ block c, MatrixRegInstr.matInput block c ∈ P →
        Disjoint (Set.range block) (Set.range outBlock) :=
  Iff.rfl

/-! ### Inversion, output scaling, reindexing, and clean composition for matrix programs -/

/-- Exact inverse of a single matrix-input register instruction (negating the additive update). -/
noncomputable def MatrixRegInstr.inv {K : Type*} [CommRing K] {m s : ℕ} :
    MatrixRegInstr K m s → MatrixRegInstr K m s
  | .basic i p h => .basic i (-p) (by simpa [MvPolynomial.vars_neg] using h)
  | .matInput block c => .matInput block (-c)

/-- Exact inverse of a matrix-input register program (reversing and inverting each instruction). -/
noncomputable def MatrixRegProg.inv {K : Type*} [CommRing K] {m s : ℕ}
    (P : MatrixRegProg K m s) : MatrixRegProg K m s :=
  P.reverse.map MatrixRegInstr.inv

private theorem MatrixRegInstr.eval_inv_left {K : Type*} [CommRing K] {m s : ℕ}
    (instr : MatrixRegInstr K m s) (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    instr.inv.eval A (instr.eval A st) = st := by
  cases instr with
  | basic i p h =>
    simp only [MatrixRegInstr.inv, MatrixRegInstr.eval, map_neg]
    have haev : MvPolynomial.aeval (Function.update st i (st i + MvPolynomial.aeval st p)) p =
        MvPolynomial.aeval st p :=
      RegInstr.aeval_eq_of_eq_on_vars_aux p fun k hk =>
        Function.update_of_ne (by rintro rfl; exact h hk) _ _
    rw [haev]
    funext j
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji]
  | matInput block c =>
    funext idx
    by_cases h : idx ∈ Set.range block
    · rcases h with ⟨uv, rfl⟩
      rw [MatrixRegInstr.inv, MatrixRegInstr.eval_matInput_apply,
        MatrixRegInstr.eval_matInput_apply]
      ring
    · rw [MatrixRegInstr.inv, MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ h,
        MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ h]

private theorem MatrixRegProg.eval_inv_left {K : Type*} [CommRing K] {m s : ℕ}
    (P : MatrixRegProg K m s) (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    P.inv.eval A (P.eval A st) = st := by
  induction P generalizing st with
  | nil => simp [MatrixRegProg.inv]
  | cons instr P ih =>
    simp only [MatrixRegProg.inv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      MatrixRegProg.eval_cons, MatrixRegProg.eval_append]
    rw [show MatrixRegProg.eval (P.reverse.map MatrixRegInstr.inv) A
        (MatrixRegProg.eval P A (instr.eval A st)) =
        instr.eval A st from ih _,
      MatrixRegProg.eval_nil, MatrixRegInstr.eval_inv_left]

theorem MatrixRegProg.inputCount_inv {K : Type*} [CommRing K] {m s : ℕ}
    (P : MatrixRegProg K m s) : P.inv.inputCount = P.inputCount := by
  induction P with
  | nil => simp [MatrixRegProg.inv]
  | cons instr P ih =>
    simp only [MatrixRegProg.inv, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      MatrixRegProg.inputCount_append, MatrixRegProg.inputCount_cons,
      MatrixRegProg.inputCount_nil, add_zero]
    change MatrixRegProg.inputCount (MatrixRegProg.inv P) + (if instr.inv.isInput then 1 else 0) = _
    rw [ih]
    cases instr <;> simp [MatrixRegInstr.inv, MatrixRegInstr.isInput, Nat.add_comm]

theorem MatrixRegProg.clean_inv {K : Type*} [CommRing K] {m s : ℕ}
    {outBlock : Fin m × Fin m ↪ Fin s} {P : MatrixRegProg K m s}
    {F : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K}
    (hc : P.CleanlyComputes outBlock F) :
    P.inv.CleanlyComputes outBlock (fun A => -F A) := by
  intro A st
  let st' : Fin s → K := fun idx =>
    if h : ∃ uv, outBlock uv = idx then st idx - F A h.choose.1 h.choose.2 else st idx
  have hPst' : P.eval A st' = st := by
    obtain ⟨h1, h2⟩ := hc A st'
    funext idx
    by_cases hr : idx ∈ Set.range outBlock
    · rcases hr with ⟨uv, rfl⟩
      rw [h1 uv]
      dsimp only [st']
      have hex : ∃ uv', outBlock uv' = outBlock uv := ⟨uv, rfl⟩
      simp only [hex, ↓reduceDIte, outBlock.injective hex.choose_spec]; ring
    · rw [h2 idx hr]
      dsimp only [st']
      have hne : ¬ ∃ uv', outBlock uv' = idx := hr
      simp only [hne, ↓reduceDIte]
  have hinv : P.inv.eval A st = st' := by
    rw [← hPst', MatrixRegProg.eval_inv_left]
  rw [hinv]
  refine ⟨fun uv => ?_, fun idx hidx => ?_⟩
  · dsimp only [st']
    have hex : ∃ uv', outBlock uv' = outBlock uv := ⟨uv, rfl⟩
    simp only [hex, ↓reduceDIte, outBlock.injective hex.choose_spec, Matrix.neg_apply,
      sub_eq_add_neg]
  · dsimp only [st']
    have hne : ¬ ∃ uv', outBlock uv' = idx := hidx
    simp only [hne, ↓reduceDIte]

/-- Scales every `basic` update targeting `outBlock` by the constant `lam : K`. -/
noncomputable def MatrixRegInstr.scaleOutput {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (lam : K) :
    MatrixRegInstr K m s → MatrixRegInstr K m s
  | .basic i p h =>
      if i ∈ Set.range outBlock then
        .basic i (MvPolynomial.C lam * p)
          (fun hm => h (by
            have := MvPolynomial.vars_mul (MvPolynomial.C lam) p hm
            simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or]
              at this
            exact this))
      else .basic i p h
  | .matInput block c => .matInput block c

/-- Scales every output-block update in a matrix-input register program by `lam : K`. -/
noncomputable def MatrixRegProg.scaleOutput {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (lam : K) (P : MatrixRegProg K m s) :
    MatrixRegProg K m s :=
  P.map (MatrixRegInstr.scaleOutput outBlock lam)

private theorem MatrixRegProg.inputCount_scaleOutput {K : Type*} [CommRing K] {m s : ℕ}
    (outBlock : Fin m × Fin m ↪ Fin s) (lam : K) (P : MatrixRegProg K m s) :
    (P.scaleOutput outBlock lam).inputCount = P.inputCount := by
  induction P with
  | nil => rfl
  | cons instr P ih =>
    simp only [MatrixRegProg.scaleOutput, List.map_cons, MatrixRegProg.inputCount_cons]
    have hi : (instr.scaleOutput outBlock lam).isInput = instr.isInput := by
      cases instr with
      | basic i p h =>
        dsimp only [MatrixRegInstr.scaleOutput]; split_ifs <;> rfl
      | matInput block c => rfl
    rw [hi]; exact congrArg _ ih

private theorem MatrixRegProg.eval_scaleOutput {K : Type*} [CommRing K] {m s : ℕ}
    {outBlock : Fin m × Fin m ↪ Fin s} {P : MatrixRegProg K m s}
    (hp : P.IsPassive outBlock) (hd : P.InputDisjoint outBlock) (lam : K)
    (A : Matrix (Fin m) (Fin m) K) (st₀ : Fin s → K) :
    let stOut := fun st (idx : Fin s) =>
      if idx ∈ Set.range outBlock then st₀ idx + lam * (st idx - st₀ idx) else st idx
    ∀ st : Fin s → K,
      (P.scaleOutput outBlock lam).eval A (stOut st) = stOut (P.eval A st) := by
  intro stOut
  induction P with
  | nil => intro st; rfl
  | cons instr P ih =>
    intro st
    simp only [MatrixRegProg.scaleOutput, List.map_cons, MatrixRegProg.eval_cons]
    have hp_i := hp instr (List.mem_cons_self ..)
    have hp_P : MatrixRegProg.IsPassive outBlock P := fun j hj => hp j (List.mem_cons_of_mem _ hj)
    have hd_P : MatrixRegProg.InputDisjoint outBlock P :=
      fun b c h => hd b c (List.mem_cons_of_mem _ h)
    have hstep : (instr.scaleOutput outBlock lam).eval A (stOut st) = stOut (instr.eval A st) := by
      cases instr with
      | basic i p hvar =>
        have haev : MvPolynomial.aeval (stOut st) p = MvPolynomial.aeval st p :=
          RegInstr.aeval_eq_of_eq_on_vars_aux p fun k hk => by
            dsimp only [stOut]
            have hkn : k ∉ Set.range outBlock := by
              rintro ⟨uv, rfl⟩; exact hp_i uv hk
            simp only [hkn, ↓reduceIte]
        dsimp only [MatrixRegInstr.scaleOutput]
        by_cases hi : i ∈ Set.range outBlock
        · simp only [hi, ↓reduceIte]
          funext j
          simp only [MatrixRegInstr.eval, map_mul, MvPolynomial.aeval_C, haev]
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, stOut, hi, ↓reduceIte, Algebra.algebraMap_self,
              RingHom.id_apply]
            ring
          · simp only [Function.update_of_ne hji, stOut]
        · simp only [hi, ↓reduceIte]
          funext j
          simp only [MatrixRegInstr.eval, haev]
          by_cases hji : j = i
          · subst hji; simp only [Function.update_self, stOut, hi, ↓reduceIte]
          · simp only [Function.update_of_ne hji, stOut]
      | matInput block c =>
        have hdisj := hd block c (List.mem_cons_self ..)
        dsimp only [MatrixRegInstr.scaleOutput]
        funext j
        by_cases hj : j ∈ Set.range block
        · rcases hj with ⟨uv, rfl⟩
          have hno : block uv ∉ Set.range outBlock :=
            Set.disjoint_left.mp hdisj (Set.mem_range_self uv)
          rw [MatrixRegInstr.eval_matInput_apply]
          dsimp only [stOut]
          simp only [hno, ↓reduceIte, MatrixRegInstr.eval_matInput_apply]
        · rw [MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hj]
          dsimp only [stOut]
          rw [MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hj]
    rw [hstep]
    exact ih hp_P hd_P (instr.eval A st)

private theorem MatrixRegProg.clean_scaleOutput {K : Type*} [CommRing K] {m s : ℕ}
    {outBlock : Fin m × Fin m ↪ Fin s} {P : MatrixRegProg K m s}
    {F : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K}
    (hp : P.IsPassive outBlock) (hd : P.InputDisjoint outBlock)
    (hc : P.CleanlyComputes outBlock F) (lam : K) :
    (P.scaleOutput outBlock lam).CleanlyComputes outBlock (fun A => lam • F A) := by
  intro A st₀
  have hev := MatrixRegProg.eval_scaleOutput hp hd lam A st₀ st₀
  dsimp only at hev
  have hinit : (fun idx : Fin s =>
      if idx ∈ Set.range outBlock then st₀ idx + lam * (st₀ idx - st₀ idx) else st₀ idx) = st₀ := by
    funext idx; split_ifs <;> ring
  rw [hinit] at hev
  rw [hev]
  obtain ⟨h1, h2⟩ := hc A st₀
  refine ⟨fun uv => ?_, fun idx hidx => ?_⟩
  · simp only [Set.mem_range_self, ↓reduceIte, h1 uv, Matrix.smul_apply, smul_eq_mul]; ring
  · simp only [hidx, ↓reduceIte, h2 idx hidx]

/-- Reindexes a matrix-input register instruction along a register embedding
`e : Fin s₁ ↪ Fin s₂`. -/
noncomputable def MatrixRegInstr.reindex {K : Type*} [CommRing K] {m s₁ s₂ : ℕ}
    (e : Fin s₁ ↪ Fin s₂) : MatrixRegInstr K m s₁ → MatrixRegInstr K m s₂
  | .basic i p h => .basic (e i) (MvPolynomial.rename e p) (by
      intro hm
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename e p hm) with ⟨k, hk, hke⟩
      exact h (e.injective hke ▸ hk))
  | .matInput block c => .matInput (block.trans e) c

/-- Reindexes a matrix-input register program along a register embedding `e : Fin s₁ ↪ Fin s₂`. -/
noncomputable def MatrixRegProg.reindex {K : Type*} [CommRing K] {m s₁ s₂ : ℕ}
    (e : Fin s₁ ↪ Fin s₂) (P : MatrixRegProg K m s₁) : MatrixRegProg K m s₂ :=
  P.map (MatrixRegInstr.reindex e)

theorem MatrixRegProg.inputCount_reindex {K : Type*} [CommRing K] {m s₁ s₂ : ℕ}
    (e : Fin s₁ ↪ Fin s₂) (P : MatrixRegProg K m s₁) :
    (P.reindex e).inputCount = P.inputCount := by
  induction P with
  | nil => rfl
  | cons instr P ih =>
    simp only [MatrixRegProg.reindex, List.map_cons, MatrixRegProg.inputCount_cons]
    cases instr <;> exact congrArg _ ih

private theorem MatrixRegProg.eval_reindex {K : Type*} [CommRing K] {m s₁ s₂ : ℕ}
    (e : Fin s₁ ↪ Fin s₂) (P : MatrixRegProg K m s₁)
    (A : Matrix (Fin m) (Fin m) K) (st : Fin s₂ → K) :
    (∀ i : Fin s₁, (P.reindex e).eval A st (e i) = P.eval A (st ∘ e) i) ∧
    (∀ j : Fin s₂, j ∉ Set.range e → (P.reindex e).eval A st j = st j) := by
  induction P generalizing st with
  | nil =>
    exact ⟨fun _ => by simp [MatrixRegProg.reindex], fun _ _ => by simp [MatrixRegProg.reindex]⟩
  | cons instr P ih =>
    simp only [MatrixRegProg.reindex, List.map_cons, MatrixRegProg.eval_cons]
    have hstep1 : ((instr.reindex e).eval A st) ∘ e = instr.eval A (st ∘ e) := by
      cases instr with
      | basic i p h =>
        funext k
        simp only [MatrixRegInstr.reindex, MatrixRegInstr.eval, Function.comp_apply,
          MvPolynomial.aeval_rename]
        by_cases hki : k = i
        · subst hki; simp
        · simp [Function.update_of_ne hki, Function.update_of_ne (e.injective.ne hki)]
      | matInput block c =>
        funext k
        simp only [MatrixRegInstr.reindex, Function.comp_apply]
        by_cases hk : k ∈ Set.range block
        · rcases hk with ⟨uv, rfl⟩
          change (MatrixRegInstr.matInput (block.trans e) c).eval A st ((block.trans e) uv) = _
          rw [MatrixRegInstr.eval_matInput_apply, MatrixRegInstr.eval_matInput_apply]; rfl
        · have hne : e k ∉ Set.range (block.trans e) := by
            rintro ⟨uv, huv⟩; exact hk ⟨uv, e.injective huv⟩
          rw [MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hne,
            MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hk]; rfl
    have hstep2 : ∀ j, j ∉ Set.range e → (instr.reindex e).eval A st j = st j := by
      intro j hj
      cases instr with
      | basic i p h =>
        simp only [MatrixRegInstr.reindex, MatrixRegInstr.eval]
        exact Function.update_of_ne (fun hje => hj ⟨i, hje.symm⟩) _ _
      | matInput block c =>
        have hne : j ∉ Set.range (block.trans e) := by
          rintro ⟨uv, rfl⟩; exact hj ⟨block uv, rfl⟩
        exact MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hne
    obtain ⟨ih1, ih2⟩ := ih ((instr.reindex e).eval A st)
    refine ⟨fun i => ?_, fun j hj => ?_⟩
    · change (MatrixRegProg.reindex e P).eval A ((instr.reindex e).eval A st) (e i) = _
      rw [ih1 i, hstep1]
    · change (MatrixRegProg.reindex e P).eval A ((instr.reindex e).eval A st) j = _
      rw [ih2 j hj, hstep2 j hj]

theorem MatrixRegProg.clean_reindex {K : Type*} [CommRing K] {m s₁ s₂ : ℕ}
    (e : Fin s₁ ↪ Fin s₂) {outBlock : Fin m × Fin m ↪ Fin s₁} {P : MatrixRegProg K m s₁}
    {F : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K}
    (hc : P.CleanlyComputes outBlock F) :
    (P.reindex e).CleanlyComputes (outBlock.trans e) F := by
  intro A st
  obtain ⟨hr1, hr2⟩ := MatrixRegProg.eval_reindex e P A st
  obtain ⟨hc1, hc2⟩ := hc A (st ∘ e)
  refine ⟨fun uv => ?_, fun j hj => ?_⟩
  · change (P.reindex e).eval A st (e (outBlock uv)) = _
    rw [hr1 (outBlock uv), hc1 uv]; rfl
  · by_cases hje : j ∈ Set.range e
    · rcases hje with ⟨i, rfl⟩
      have hi : i ∉ Set.range outBlock := fun ⟨uv, huv⟩ => hj ⟨uv, by simp [huv]⟩
      rw [hr1 i, hc2 i hi]; rfl
    · exact hr2 j hje

theorem MatrixRegProg.isPassive_reindex {K : Type*} [CommRing K] {m s₁ s₂ : ℕ}
    (e : Fin s₁ ↪ Fin s₂) (outV : Fin m × Fin m ↪ Fin s₂)
    (hdisj : Disjoint (Set.range e) (Set.range outV)) (P : MatrixRegProg K m s₁) :
    (P.reindex e).IsPassive outV := by
  intro instr hm
  rcases List.mem_map.mp hm with ⟨i₀, _, rfl⟩
  cases i₀ with
  | basic i p hvar =>
    intro uv hmv
    rcases Finset.mem_image.mp (MvPolynomial.vars_rename e p hmv) with ⟨k, _, hke⟩
    exact Set.disjoint_left.mp hdisj ⟨k, hke⟩ ⟨uv, rfl⟩
  | matInput b c => trivial

/-- Given two embeddings of `Fin m × Fin m` into `Fin s`, there exists a bijection
`e : Fin s ≃ Fin s` sending `f a ↦ g a` for all `a`. -/
private theorem exists_equiv_comp_eq {m s : ℕ} (f g : Fin m × Fin m ↪ Fin s) :
    ∃ e : Fin s ≃ Fin s, ∀ a : Fin m × Fin m, e (f a) = g a := by
  classical
  let sf : Finset (Fin s) := Finset.univ.image f
  let sg : Finset (Fin s) := Finset.univ.image g
  have hcard : sf.card = sg.card := by
    rw [Finset.card_image_of_injective _ f.injective,
      Finset.card_image_of_injective _ g.injective]
  have hcard_compl :
      Fintype.card {x : Fin s // x ∉ sf} = Fintype.card {x : Fin s // x ∉ sg} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard]
  let eCompl : {x : Fin s // x ∉ sf} ≃ {x : Fin s // x ∉ sg} := Fintype.equivOfCardEq hcard_compl
  let eRange : {x : Fin s // x ∈ sf} ≃ {x : Fin s // x ∈ sg} :=
    { toFun := fun x =>
        ⟨g (Finset.mem_image.mp x.2).choose,
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      invFun := fun y =>
        ⟨f (Finset.mem_image.mp y.2).choose,
          Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        dsimp only
        have hx := (Finset.mem_image.mp x.2).choose_spec.2
        have h2 := (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨(Finset.mem_image.mp x.2).choose,
            Finset.mem_univ _, rfl⟩ : g _ ∈ sg)).choose_spec.2
        rw [g.injective h2, hx]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        have hy := (Finset.mem_image.mp y.2).choose_spec.2
        have h2 := (Finset.mem_image.mp
          (Finset.mem_image.mpr ⟨(Finset.mem_image.mp y.2).choose,
            Finset.mem_univ _, rfl⟩ : f _ ∈ sf)).choose_spec.2
        rw [f.injective h2, hy] }
  let e : Fin s ≃ Fin s :=
    (Equiv.sumCompl (· ∈ sf)).symm.trans ((Equiv.sumCongr eRange eCompl).trans
      (Equiv.sumCompl (· ∈ sg)))
  refine ⟨e, fun a => ?_⟩
  have hfa : f a ∈ sf := Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
  change (Equiv.sumCompl (· ∈ sg)) (Equiv.sumCongr eRange eCompl
    ((Equiv.sumCompl (· ∈ sf)).symm (f a))) = g a
  have hsymm : (Equiv.sumCompl (· ∈ sf)).symm (f a) = Sum.inl ⟨f a, hfa⟩ := by
    apply (Equiv.sumCompl (· ∈ sf)).injective; simp
  rw [hsymm]
  change g (Finset.mem_image.mp hfa).choose = g a
  rw [f.injective (Finset.mem_image.mp hfa).choose_spec.2]

/-- Clean composition of matrix register programs on `s` registers: each `.matInput block lam`
of `P_f` is replaced by `P_g.scaleOutput out_g lam` reindexed to target `block`. -/
noncomputable def matComposeClean {K : Type*} [CommRing K] {m s : ℕ}
    (out_g : Fin m × Fin m ↪ Fin s) (P_f P_g : MatrixRegProg K m s) : MatrixRegProg K m s :=
  (P_f.map fun instr =>
    match instr with
    | .basic i p h => [.basic i p h]
    | .matInput block lam =>
      let e : Fin s ≃ Fin s := (exists_equiv_comp_eq out_g block).choose
      (P_g.scaleOutput out_g lam).reindex e.toEmbedding).flatten

theorem matComposeClean_inputCount {K : Type*} [CommRing K] {m s : ℕ}
    (out_g : Fin m × Fin m ↪ Fin s) (P_f P_g : MatrixRegProg K m s) :
    (matComposeClean out_g P_f P_g).inputCount = P_f.inputCount * P_g.inputCount := by
  induction P_f with
  | nil => simp [matComposeClean]
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      unfold matComposeClean
      simp only [List.map_cons, List.flatten_cons, List.singleton_append,
        MatrixRegProg.inputCount_cons, MatrixRegInstr.isInput, Bool.false_eq_true, ↓reduceIte,
        zero_add]
      exact ih
    | matInput block lam =>
      unfold matComposeClean
      simp only [List.map_cons, List.flatten_cons, MatrixRegProg.inputCount_cons,
        MatrixRegInstr.isInput, ↓reduceIte]
      rw [MatrixRegProg.inputCount_append, MatrixRegProg.inputCount_reindex,
        MatrixRegProg.inputCount_scaleOutput]
      change P_g.inputCount + (matComposeClean out_g P_f P_g).inputCount = _
      rw [ih]; ring

theorem matComposeClean_eval {K : Type*} [CommRing K] {m s : ℕ}
    (out_g : Fin m × Fin m ↪ Fin s) (P_f P_g : MatrixRegProg K m s)
    {G : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K}
    (hpg : P_g.IsPassive out_g) (hdg : P_g.InputDisjoint out_g)
    (hcg : P_g.CleanlyComputes out_g G)
    (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    (matComposeClean out_g P_f P_g).eval A st = P_f.eval (G A) st := by
  induction P_f generalizing st with
  | nil => simp [matComposeClean]
  | cons instr P_f ih =>
    cases instr with
    | basic i p h =>
      simp only [matComposeClean, List.map_cons, List.flatten_cons, List.singleton_append,
        MatrixRegProg.eval_cons, MatrixRegInstr.eval] at ih ⊢
      exact ih _
    | matInput block lam =>
      simp only [matComposeClean, List.map_cons, List.flatten_cons, MatrixRegProg.eval_append,
        MatrixRegProg.eval_cons] at ih ⊢
      let e : Fin s ≃ Fin s := (exists_equiv_comp_eq out_g block).choose
      have he : ∀ uv, e (out_g uv) = block uv := (exists_equiv_comp_eq out_g block).choose_spec
      have hsc := MatrixRegProg.clean_scaleOutput hpg hdg hcg lam
      have hr := MatrixRegProg.clean_reindex e.toEmbedding hsc A st
      have hstep :
          ((P_g.scaleOutput out_g lam).reindex e.toEmbedding).eval A st =
          (MatrixRegInstr.matInput block lam).eval (G A) st := by
        funext idx
        by_cases h : idx ∈ Set.range block
        · rcases h with ⟨uv, rfl⟩
          have h1 := hr.1 uv
          change ((P_g.scaleOutput out_g lam).reindex e.toEmbedding).eval A st (e (out_g uv)) = _
            at h1
          rw [he uv] at h1
          rw [h1, MatrixRegInstr.eval_matInput_apply, Matrix.smul_apply, smul_eq_mul]
          simp [Function.Embedding.trans_apply, he uv]
        · have hno : idx ∉ Set.range (out_g.trans e.toEmbedding) := by
            rintro ⟨uv, rfl⟩; exact h ⟨uv, (he uv).symm⟩
          rw [hr.2 idx hno, MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ h]
      rw [hstep]
      exact ih _

theorem matComposeClean_clean {K : Type*} [CommRing K] {m s : ℕ}
    {out_f out_g : Fin m × Fin m ↪ Fin s} {P_f P_g : MatrixRegProg K m s}
    {F G : Matrix (Fin m) (Fin m) K → Matrix (Fin m) (Fin m) K}
    (hcf : P_f.CleanlyComputes out_f F)
    (hpg : P_g.IsPassive out_g) (hdg : P_g.InputDisjoint out_g)
    (hcg : P_g.CleanlyComputes out_g G) :
    (matComposeClean out_g P_f P_g).CleanlyComputes out_f (fun A => F (G A)) := by
  intro A st
  rw [matComposeClean_eval out_g P_f P_g hpg hdg hcg A st]
  exact hcf (G A) st

/-! ### Non-commutative Cook–Mertz identity and finite-difference matrix powering -/

/-- Expand a power of a finite sum in any (possibly non-commutative) semiring as a sum over
words `w : Fin n → α`. -/
theorem sum_pow_eq_sum_words {R α : Type*} [Semiring R] [Fintype α]
    (f : α → R) :
    ∀ n : ℕ, (∑ a : α, f a) ^ n =
      ∑ w : Fin n → α, ((List.finRange n).map fun k => f (w k)).prod := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, List.finRange_zero, List.map_nil, List.prod_nil, Finset.sum_const,
      Finset.card_univ, Fintype.card_unique, one_smul]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    let e : (Fin n → α) × α ≃ (Fin (n + 1) → α) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun w => (Fin.init w, w (Fin.last n))
        left_inv := fun ⟨w, a⟩ => by ext k <;> simp [Fin.init]
        right_inv := fun w => by
          funext k
          refine Fin.lastCases ?_ ?_ k
          · simp
          · intro j; simp [Fin.init] }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨w, a⟩ _ => ?_
    have hfr : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases h : i < n
        · rw [List.getElem_append_left (by simpa using h)]
          simp [List.getElem_finRange]
        · have hi_eq : i = n := by simp at hi1; omega
          subst hi_eq
          rw [List.getElem_append_right (by simp)]
          simp [Fin.ext_iff]
    rw [hfr, List.map_append, List.prod_append, List.map_map, List.map_singleton,
      List.prod_singleton]
    congr 1
    · congr 1; ext k; simp [e]
    · simp [e]

/-- Non-commutative Cook–Mertz finite-difference identity for commuting powers of `A` with an
arbitrary (possibly non-commuting) catalytic shift `W`:
`∑_{S ⊆ Fin k} (-1)^{k - |S|} (W + ∑_{i ∈ S} A^{e i})^k = k! * A^{∑ i, e i}`. -/
theorem noncomm_cook_mertz {R : Type*} [Ring R] (k : ℕ) (W A : R) (e : Fin k → ℕ) :
    ∑ S : Finset (Fin k),
        (-1 : R) ^ (k - S.card) * (W + ∑ i ∈ S, A ^ e i) ^ k =
      (k.factorial : R) * A ^ (∑ i : Fin k, e i) := by
  let term : Option (Fin k) → R := fun o =>
    match o with
    | none => W
    | some i => A ^ e i
  have hinner : ∀ S : Finset (Fin k),
      (W + ∑ i ∈ S, A ^ e i) ^ k =
        ∑ w : Fin k → Option (Fin k),
          if (∀ j : Fin k, ∀ i : Fin k, w j = some i → i ∈ S) then
            ((List.finRange k).map fun j => term (w j)).prod
          else 0 := by
    intro S
    have hsum : W + ∑ i ∈ S, A ^ e i =
        ∑ o : Option (Fin k), if o.elim true (fun i => decide (i ∈ S)) then term o else 0 := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, ↓reduceIte, term, Option.elim_some, decide_eq_true_eq,
        ← Finset.sum_filter]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i; simp
    rw [hsum, sum_pow_eq_sum_words]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ j : Fin k, ∀ i : Fin k, w j = some i → i ∈ S
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
      congr 1; apply List.map_congr_left
      intro j _
      cases h : w j with
      | none => rfl
      | some i =>
        have hi : i ∈ S := hw j i h
        simp only [Option.elim_some, decide_eq_true hi, ↓reduceIte]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
      push Not at hw
      rcases hw with ⟨j, i, hwj, hiS⟩
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
      simp only [hwj, Option.elim_some, decide_eq_false hiS, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  let supp : (Fin k → Option (Fin k)) → Finset (Fin k) :=
    fun w => Finset.univ.filter fun i => ∃ j, w j = some i
  have hcond : ∀ w S, (∀ j i, w j = some i → i ∈ S) ↔ supp w ⊆ S := by
    intro w S
    simp only [Finset.subset_iff, supp, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h i ⟨j, hj⟩ => h j i hj, fun h j i hj => h ⟨j, hj⟩⟩
  have hcoeff : ∀ w : Fin k → Option (Fin k),
      (∑ S : Finset (Fin k),
          (-1 : R) ^ (k - S.card) *
            if (∀ j i, w j = some i → i ∈ S) then
              ((List.finRange k).map fun j => term (w j)).prod
            else 0) =
      if supp w = Finset.univ then ((List.finRange k).map fun j => term (w j)).prod else 0 := by
    intro w
    have hre : (∑ S : Finset (Fin k),
        (-1 : R) ^ (k - S.card) *
          if (∀ j i, w j = some i → i ∈ S) then
            ((List.finRange k).map fun j => term (w j)).prod
          else 0) =
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => supp w ⊆ S),
          (-1 : R) ^ (k - S.card)) * ((List.finRange k).map fun j => term (w j)).prod := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hs : supp w ⊆ S
      · have hs' : ∀ j i, w j = some i → i ∈ S := (hcond w S).mpr hs
        simp only [hs, ↓reduceIte]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hs')]
      · have hs' : ¬ ∀ j i, w j = some i → i ∈ S := mt (hcond w S).mp hs
        simp only [hs, ↓reduceIte]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hs'), mul_zero]
    rw [hre]
    let C : Finset (Fin k) := (supp w)ᶜ
    have hbij : ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => supp w ⊆ S),
          (-1 : R) ^ (k - S.card) =
        ∑ T ∈ C.powerset, (-1 : R) ^ (C.card - T.card) := by
      refine Finset.sum_bij (fun S _ => S \ supp w) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro x hx; rw [Finset.mem_sdiff] at hx
        exact Finset.mem_compl.mpr hx.2
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : supp w ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : supp w ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro T hT
        refine ⟨supp w ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint (supp w) T := by
          rw [Finset.disjoint_left]
          intro x hx hxt
          exact Finset.mem_compl.mp (Finset.mem_powerset.mp hT hxt) hx
        exact Finset.union_sdiff_cancel_left hdisj
      · intro S hS
        have hsub : supp w ⊆ S := (Finset.mem_filter.mp hS).2
        have hcardC : C.card = k - (supp w).card := by
          simp [C, Finset.card_compl, Fintype.card_fin]
        have hcardDiff : (S \ supp w).card = S.card - (supp w).card :=
          Finset.card_sdiff_of_subset hsub
        have hle1 : (supp w).card ≤ S.card := Finset.card_le_card hsub
        have hle2 : S.card ≤ k := by
          have := Finset.card_le_univ S; simpa [Fintype.card_fin] using this
        congr 1; omega
    rw [hbij]
    have hpow0 : ∑ T ∈ C.powerset, (-1 : R) ^ (C.card - T.card) = if C.card = 0 then 1 else 0 := by
      have hbin : ∑ T ∈ C.powerset, (1 : R) ^ T.card * (-1 : R) ^ (C.card - T.card) =
          ((1 : R) + (-1 : R)) ^ C.card := by
        rw [(Commute.one_left (-1 : R)).add_pow C.card]
        have := Finset.sum_powerset_apply_card (x := C)
          (f := fun j => (1 : R) ^ j * (-1 : R) ^ (C.card - j))
        rw [this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [nsmul_eq_mul, (Nat.cast_commute (C.card.choose j) _).eq]
      simp only [one_pow, one_mul, add_neg_cancel] at hbin
      rw [hbin]
      by_cases hc0 : C.card = 0
      · simp [hc0]
      · simp [hc0, zero_pow hc0]
    rw [hpow0]
    have hC0 : C.card = 0 ↔ supp w = Finset.univ := by
      rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff]
    by_cases hu : supp w = Finset.univ
    · have h0 : C.card = 0 := hC0.mpr hu
      simp only [h0, hu, ↓reduceIte, one_mul]
    · have h0 : C.card ≠ 0 := mt hC0.mp hu
      simp only [h0, hu, ↓reduceIte, zero_mul]
  simp_rw [hcoeff, ← Finset.sum_filter]
  have hbijP : ∑ σ : Equiv.Perm (Fin k), A ^ (∑ i : Fin k, e i) =
      ∑ w ∈ (Finset.univ : Finset (Fin k → Option (Fin k))).filter
        (fun w => supp w = Finset.univ),
      ((List.finRange k).map fun j => term (w j)).prod := by
    refine Finset.sum_bij (fun σ _ => fun j => some (σ j)) ?_ ?_ ?_ ?_
    · intro σ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      ext i
      simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨σ.symm i, by simp⟩
    · intro σ₁ _ σ₂ _ heq
      apply Equiv.ext; intro j
      exact Option.some.inj (congr_fun heq j)
    · intro w hw
      have hu : supp w = Finset.univ := (Finset.mem_filter.mp hw).2
      have hsurj : ∀ i : Fin k, ∃ j : Fin k, w j = some i := fun i => by
        have hi : i ∈ supp w := hu ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      have hsome : ∀ j : Fin k, (w j).isSome := by
        by_contra h
        push Not at h
        rcases h with ⟨j₀, hj₀⟩
        have hnone : w j₀ = none := Option.eq_none_iff_forall_ne_some.mpr fun a ha => by
          simp [ha] at hj₀
        have hlt : (Finset.univ.erase j₀).card < k := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          have : 0 < k := Fin.pos j₀; omega
        let g : Fin k → Fin k := fun i => (hsurj i).choose
        have hg_mem : ∀ i, g i ∈ Finset.univ.erase j₀ := fun i => by
          rw [Finset.mem_erase]
          refine ⟨fun h => ?_, Finset.mem_univ _⟩
          have hspec := (hsurj i).choose_spec
          change w (g i) = some i at hspec
          rw [h, hnone] at hspec; cases hspec
        have hg_inj : Function.Injective g := fun i₁ i₂ heq => by
          have h1 : w (g i₁) = some i₁ := (hsurj i₁).choose_spec
          have h2 : w (g i₂) = some i₂ := (hsurj i₂).choose_spec
          rw [heq] at h1; exact Option.some.inj (h1.symm.trans h2)
        have hle := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k))) g
          (fun i _ => hg_mem i) (fun _ _ _ _ h => hg_inj h)
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      let f : Fin k → Fin k := fun j => (w j).get (hsome j)
      have hf_surj : Function.Surjective f := fun i => by
        rcases hsurj i with ⟨j, hj⟩
        exact ⟨j, by simp [f, hj]⟩
      refine ⟨Equiv.ofBijective f
        ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, rfl⟩),
        Finset.mem_univ _, ?_⟩
      funext j
      exact Option.some_get (hsome j)
    · intro σ _
      have hprod_pow : ∀ (l : List (Fin k)) (g : Fin k → ℕ),
          (l.map fun j => A ^ g j).prod = A ^ (l.map g).sum := by
        intro l g
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih, pow_add]
      change _ = ((List.finRange k).map fun j => A ^ e (σ j)).prod
      rw [hprod_pow]
      congr 1
      have hsum_fr : ((List.finRange k).map fun j => e (σ j)).sum = ∑ j : Fin k, e (σ j) := by
        rw [← List.sum_toFinset _ (List.nodup_finRange k), List.toFinset_finRange]
      rw [hsum_fr, Equiv.sum_comp σ e]
  rw [← hbijP, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Non-commutative finite-difference identity for a single matrix power `A ^ d`:
`∑_{j = 0}^d (-1)^{d - j} (d choose j) * (W + j • A)^d = d! * A^d`. -/
private theorem noncomm_finite_diff_pow {R : Type*} [Ring R] (d : ℕ) (W A : R) :
    ∑ j ∈ Finset.range (d + 1),
        (-1 : R) ^ (d - j) * (d.choose j : R) * (W + (j : R) * A) ^ d =
      (d.factorial : R) * A ^ d := by
  have h := noncomm_cook_mertz d W A (fun _ => 1)
  have hsum1 : (∑ _i : Fin d, (1 : ℕ)) = d := by simp
  rw [hsum1] at h
  simp only [pow_one, Finset.sum_const, nsmul_eq_mul] at h
  rw [← h]
  have hpow : (Finset.univ : Finset (Finset (Fin d))) =
      (Finset.univ : Finset (Fin d)).powerset := by ext S; simp
  rw [hpow]
  have hgrp := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin d)))
    (f := fun j => (-1 : R) ^ (d - j) * (W + (j : R) * A) ^ d)
  simp only [Finset.card_univ, Fintype.card_fin] at hgrp
  rw [hgrp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nsmul_eq_mul]
  have hcomm : (d.choose j : R) * (-1 : R) ^ (d - j) = (-1 : R) ^ (d - j) * (d.choose j : R) := by
    exact (Nat.cast_commute (d.choose j) _).eq
  rw [← mul_assoc, hcomm]

/-! ### Polynomial matrix power `W ^ d` and finite-difference matrix program -/

/-- Symbolic `m × m` matrix whose `(u, v)` entry is `MvPolynomial.X (block (u, v))`. -/
private noncomputable def blockMatrix {K : Type*} [CommRing K] {m s : ℕ}
    (block : Fin m × Fin m ↪ Fin s) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin s) K) :=
  Matrix.of fun u v => MvPolynomial.X (block (u, v))

private theorem vars_blockMatrix_pow_subset {K : Type*} [CommRing K] {m s : ℕ}
    (block : Fin m × Fin m ↪ Fin s) (d : ℕ) (u v : Fin m) :
    ((blockMatrix (K := K) block ^ d) u v).vars ⊆ Finset.univ.image block := by
  induction d generalizing u v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ d ih =>
    rw [pow_succ, Matrix.mul_apply]
    intro x hx
    have h1 := MvPolynomial.vars_sum_subset _ _ hx
    rw [Finset.mem_biUnion] at h1
    rcases h1 with ⟨w, _, hxw⟩
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hxw) with h1' | h2'
    · exact ih u w h1'
    · by_cases hnt : Nontrivial K
      · simp only [blockMatrix, Matrix.of_apply, MvPolynomial.vars_X, Finset.mem_singleton] at h2'
        subst h2'
        exact Finset.mem_image.mpr ⟨(w, v), Finset.mem_univ _, rfl⟩
      · rw [not_nontrivial_iff_subsingleton] at hnt
        rw [Subsingleton.elim (blockMatrix (K := K) block w v) 0] at h2'
        simp at h2'

private theorem eval_blockMatrix_pow {K : Type*} [CommRing K] {m s : ℕ}
    (block : Fin m × Fin m ↪ Fin s) (st : Fin s → K) (d : ℕ) (u v : Fin m) :
    MvPolynomial.aeval st ((blockMatrix (K := K) block ^ d) u v) =
      ((Matrix.of fun i j => st (block (i, j))) ^ d) u v := by
  let ev : MvPolynomial (Fin s) K →+* K := (MvPolynomial.aeval st).toRingHom
  have h : (blockMatrix (K := K) block ^ d).map ev =
      (Matrix.of fun i j => st (block (i, j))) ^ d := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    congr 1; ext i j; simp [ev, blockMatrix]
  exact congr_fun (congr_fun h u) v

/-- Add `c • W ^ d` (where `W` sits in `workBlock`) into the disjoint `outBlock` using `0` input
accesses. -/
noncomputable def addMatPowProg {K : Type*} [CommRing K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock))
    (c : K) (d : ℕ) : MatrixRegProg K m s :=
  (Finset.univ : Finset (Fin m × Fin m)).toList.map fun uv =>
    MatrixRegInstr.basic (outBlock uv)
      (MvPolynomial.C c * (blockMatrix (K := K) workBlock ^ d) uv.1 uv.2)
      (fun hm => by
        have h1 := MvPolynomial.vars_mul _ _ hm
        simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or] at h1
        have h2 := vars_blockMatrix_pow_subset workBlock d uv.1 uv.2 h1
        rcases Finset.mem_image.mp h2 with ⟨uv', _, heq⟩
        exact Set.disjoint_left.mp hdisj ⟨uv', heq⟩ ⟨uv, rfl⟩)

theorem addMatPowProg_inputCount {K : Type*} [CommRing K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock))
    (c : K) (d : ℕ) :
    (addMatPowProg workBlock outBlock hdisj c d).inputCount = 0 := by
  unfold addMatPowProg
  generalize (Finset.univ : Finset (Fin m × Fin m)).toList = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, MatrixRegProg.inputCount_cons, MatrixRegInstr.isInput,
      Bool.false_eq_true, ↓reduceIte, zero_add]
    exact ih

theorem addMatPowProg_isPassive {K : Type*} [CommRing K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock))
    (c : K) (d : ℕ) :
    (addMatPowProg workBlock outBlock hdisj c d).IsPassive outBlock := by
  intro instr hmem
  rcases List.mem_map.mp hmem with ⟨uv, _, rfl⟩
  intro uv' hm
  have h1 := MvPolynomial.vars_mul _ _ hm
  simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or] at h1
  have h2 := vars_blockMatrix_pow_subset workBlock d uv.1 uv.2 h1
  rcases Finset.mem_image.mp h2 with ⟨uv'', _, heq⟩
  exact Set.disjoint_left.mp hdisj ⟨uv'', heq⟩ ⟨uv', rfl⟩

theorem addMatPowProg_inputDisjoint {K : Type*} [CommRing K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock))
    (c : K) (d : ℕ) :
    (addMatPowProg workBlock outBlock hdisj c d).InputDisjoint outBlock := by
  intro b lam hmem
  rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
  cases heq

theorem addMatPowProg_eval {K : Type*} [CommRing K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock))
    (c : K) (d : ℕ) (A : Matrix (Fin m) (Fin m) K) (st : Fin s → K) :
    (∀ uv : Fin m × Fin m,
      (addMatPowProg workBlock outBlock hdisj c d).eval A st (outBlock uv) =
        st (outBlock uv) + c * ((Matrix.of fun i j => st (workBlock (i, j))) ^ d) uv.1 uv.2) ∧
    (∀ idx : Fin s, idx ∉ Set.range outBlock →
      (addMatPowProg workBlock outBlock hdisj c d).eval A st idx = st idx) := by
  let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => st (workBlock (i, j))
  have hlist : ∀ (l : List (Fin m × Fin m)), l.Nodup →
      ∀ (st' : Fin s → K), (∀ uv, st' (workBlock uv) = st (workBlock uv)) →
      let P : MatrixRegProg K m s := l.map fun uv =>
        MatrixRegInstr.basic (outBlock uv)
          (MvPolynomial.C c * (blockMatrix (K := K) workBlock ^ d) uv.1 uv.2)
          (fun hm => by
            have h1 := MvPolynomial.vars_mul _ _ hm
            simp only [Finset.mem_union, MvPolynomial.vars_C, Finset.notMem_empty, false_or] at h1
            have h2 := vars_blockMatrix_pow_subset workBlock d uv.1 uv.2 h1
            rcases Finset.mem_image.mp h2 with ⟨uv', _, heq⟩
            exact Set.disjoint_left.mp hdisj ⟨uv', heq⟩ ⟨uv, rfl⟩)
      (∀ uv, P.eval A st' (outBlock uv) =
        if uv ∈ l then st' (outBlock uv) + c * (W ^ d) uv.1 uv.2 else st' (outBlock uv)) ∧
      (∀ idx, idx ∉ Set.range outBlock → P.eval A st' idx = st' idx) := by
    intro l hl
    induction l with
    | nil => intro st' _; exact ⟨fun _ => by simp, fun _ _ => rfl⟩
    | cons uv l ih =>
      intro st' hst'
      rw [List.nodup_cons] at hl
      let st1 := Function.update st' (outBlock uv)
        (st' (outBlock uv) +
          MvPolynomial.aeval st'
            (MvPolynomial.C c * (blockMatrix (K := K) workBlock ^ d) uv.1 uv.2))
      have hst1_w : ∀ uv', st1 (workBlock uv') = st (workBlock uv') := fun uv' => by
        have hne : workBlock uv' ≠ outBlock uv := fun h =>
          Set.disjoint_left.mp hdisj ⟨uv', h⟩ ⟨uv, rfl⟩
        simp [st1, Function.update_of_ne hne, hst' uv']
      have haev : MvPolynomial.aeval st'
          (MvPolynomial.C c * (blockMatrix (K := K) workBlock ^ d) uv.1 uv.2) =
          c * (W ^ d) uv.1 uv.2 := by
        rw [map_mul, MvPolynomial.aeval_C, eval_blockMatrix_pow, Algebra.algebraMap_self,
          RingHom.id_apply]
        have hM : (Matrix.of fun i j => st' (workBlock (i, j))) = W := by
          ext i j; exact hst' (i, j)
        rw [hM]
      obtain ⟨ih1, ih2⟩ := ih hl.2 st1 hst1_w
      refine ⟨fun uv' => ?_, fun idx hidx => ?_⟩
      · rw [List.map_cons, MatrixRegProg.eval_cons,
          show (MatrixRegInstr.basic (outBlock uv) _ _).eval A st' = st1 from rfl, ih1 uv']
        by_cases heq : uv' = uv
        · subst heq
          simp only [List.mem_cons, true_or, ↓reduceIte, hl.1, st1, Function.update_self, haev]
        · have hne : outBlock uv' ≠ outBlock uv := outBlock.injective.ne heq
          simp only [List.mem_cons, heq, false_or, st1, Function.update_of_ne hne]
      · rw [List.map_cons, MatrixRegProg.eval_cons,
          show (MatrixRegInstr.basic (outBlock uv) _ _).eval A st' = st1 from rfl, ih2 idx hidx]
        exact Function.update_of_ne (fun h => hidx ⟨uv, h.symm⟩) _ _
  have h := hlist (Finset.univ : Finset (Fin m × Fin m)).toList (Finset.nodup_toList _) st
    (fun _ => rfl)
  refine ⟨fun uv => ?_, h.2⟩
  simpa [addMatPowProg, W] using h.1 uv

/-- Clean passive finite-difference matrix program computing `A ↦ A ^ d` on two disjoint `m × m`
blocks (`workBlock` and `outBlock`), using `0` calls when `d = 0` and `d + 1` calls when `d ≥ 1`,
assuming `(d.factorial : K) ≠ 0`. -/
noncomputable def matFiniteDiffProg {K : Type*} [Field K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock)) (d : ℕ) :
    MatrixRegProg K m s :=
  if d = 0 then
    addMatPowProg workBlock outBlock hdisj 1 0
  else
    let rec loop : ℕ → MatrixRegProg K m s
      | 0 => addMatPowProg workBlock outBlock hdisj
          ((d.factorial : K)⁻¹ * (-1 : K) ^ d * (d.choose 0 : K)) d
      | k + 1 =>
          loop k ++
          [MatrixRegInstr.matInput workBlock 1] ++
          addMatPowProg workBlock outBlock hdisj
            ((d.factorial : K)⁻¹ * (-1 : K) ^ (d - (k + 1)) * (d.choose (k + 1) : K)) d
    loop d ++ [MatrixRegInstr.matInput workBlock (-(d : K))]

theorem matFiniteDiffProg_inputCount {K : Type*} [Field K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock)) (d : ℕ) :
    (matFiniteDiffProg (K := K) workBlock outBlock hdisj d).inputCount =
      if d = 0 then 0 else d + 1 := by
  unfold matFiniteDiffProg
  split_ifs with hd0
  · exact addMatPowProg_inputCount workBlock outBlock hdisj 1 0
  · have hloop : ∀ k, (matFiniteDiffProg.loop (K := K) workBlock outBlock hdisj d k).inputCount =
        k := by
      intro k
      induction k with
      | zero => exact addMatPowProg_inputCount _ _ _ _ _
      | succ k ih =>
        simp only [matFiniteDiffProg.loop, MatrixRegProg.inputCount_append, ih,
          MatrixRegProg.inputCount_cons, MatrixRegProg.inputCount_nil, MatrixRegInstr.isInput,
          ↓reduceIte, addMatPowProg_inputCount, add_zero]
    simp [MatrixRegProg.inputCount_append, hloop, MatrixRegInstr.isInput]

theorem matFiniteDiffProg_isPassive {K : Type*} [Field K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock)) (d : ℕ) :
    (matFiniteDiffProg (K := K) workBlock outBlock hdisj d).IsPassive outBlock := by
  unfold matFiniteDiffProg
  split_ifs with hd0
  · exact addMatPowProg_isPassive workBlock outBlock hdisj 1 0
  · have hloop : ∀ k,
        (matFiniteDiffProg.loop (K := K) workBlock outBlock hdisj d k).IsPassive outBlock := by
      intro k
      induction k with
      | zero => exact addMatPowProg_isPassive _ _ _ _ _
      | succ k ih =>
        intro instr hm
        simp only [matFiniteDiffProg.loop, List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | rfl) | hm
        · exact ih instr hm
        · trivial
        · exact addMatPowProg_isPassive _ _ _ _ _ instr hm
    intro instr hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | rfl
    · exact hloop d instr hm
    · trivial

theorem matFiniteDiffProg_inputDisjoint {K : Type*} [Field K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock)) (d : ℕ) :
    (matFiniteDiffProg (K := K) workBlock outBlock hdisj d).InputDisjoint outBlock := by
  unfold matFiniteDiffProg
  split_ifs with hd0
  · exact addMatPowProg_inputDisjoint workBlock outBlock hdisj 1 0
  · have hloop : ∀ k,
        (matFiniteDiffProg.loop (K := K) workBlock outBlock hdisj d k).InputDisjoint outBlock := by
      intro k
      induction k with
      | zero => exact addMatPowProg_inputDisjoint _ _ _ _ _
      | succ k ih =>
        intro b c hm
        simp only [matFiniteDiffProg.loop, List.mem_append, List.mem_singleton] at hm
        rcases hm with (hm | heq) | hm
        · exact ih b c hm
        · cases heq; exact hdisj
        · exact addMatPowProg_inputDisjoint _ _ _ _ _ b c hm
    intro b c hm
    simp only [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | heq
    · exact hloop d b c hm
    · cases heq; exact hdisj

theorem matFiniteDiffProg_clean {K : Type*} [Field K] {m s : ℕ}
    (workBlock outBlock : Fin m × Fin m ↪ Fin s)
    (hdisj : Disjoint (Set.range workBlock) (Set.range outBlock)) (d : ℕ)
    (hchar : ringChar K = 0 ∨ d < ringChar K) :
    (matFiniteDiffProg (K := K) workBlock outBlock hdisj d).CleanlyComputes outBlock
      (fun A => A ^ d) := by
  intro A st
  unfold matFiniteDiffProg
  split_ifs with hd0
  · subst hd0
    obtain ⟨h1, h2⟩ := addMatPowProg_eval workBlock outBlock hdisj 1 0 A st
    exact ⟨fun uv => by simpa using h1 uv, h2⟩
  · let W : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => st (workBlock (i, j))
    have hloop : ∀ k : ℕ,
        let st' := (matFiniteDiffProg.loop (K := K) workBlock outBlock hdisj d k).eval A st
        (∀ uv, st' (outBlock uv) = st (outBlock uv) +
          ∑ j ∈ Finset.range (k + 1),
            ((d.factorial : K)⁻¹ * (-1 : K) ^ (d - j) * (d.choose j : K)) *
              ((W + (j : K) • A) ^ d) uv.1 uv.2) ∧
        (∀ uv, st' (workBlock uv) = st (workBlock uv) + (k : K) * A uv.1 uv.2) ∧
        (∀ idx, idx ∉ Set.range outBlock → idx ∉ Set.range workBlock → st' idx = st idx) := by
      intro k
      induction k with
      | zero =>
        obtain ⟨h1, h2⟩ := addMatPowProg_eval workBlock outBlock hdisj
          ((d.factorial : K)⁻¹ * (-1 : K) ^ d * (d.choose 0 : K)) d A st
        refine ⟨fun uv => ?_, fun uv => ?_, fun idx ho _ => h2 idx ho⟩
        · simpa only [matFiniteDiffProg.loop, zero_add, Finset.range_one, Finset.sum_singleton,
            Nat.sub_zero, Nat.cast_zero, zero_smul, add_zero, W] using h1 uv
        · have hno : workBlock uv ∉ Set.range outBlock := fun h =>
            Set.disjoint_left.mp hdisj ⟨uv, rfl⟩ h
          simpa only [matFiniteDiffProg.loop, Nat.cast_zero, zero_mul, add_zero] using
            h2 (workBlock uv) hno
      | succ k ih =>
        obtain ⟨ih_out, ih_w, ih_rest⟩ := ih
        simp only [matFiniteDiffProg.loop, MatrixRegProg.eval_append, MatrixRegProg.eval_cons,
          MatrixRegProg.eval_nil]
        set st1 := (matFiniteDiffProg.loop (K := K) workBlock outBlock hdisj d k).eval A st
        set st2 := (MatrixRegInstr.matInput workBlock 1).eval A st1
        have hst2_out : ∀ uv, st2 (outBlock uv) = st1 (outBlock uv) := fun uv =>
          MatrixRegInstr.eval_matInput_of_notMem _ _ _ _
            (fun h => Set.disjoint_left.mp hdisj h ⟨uv, rfl⟩)
        have hst2_w : ∀ uv, st2 (workBlock uv) = st (workBlock uv) + ((k + 1 : ℕ) : K) *
            A uv.1 uv.2 := fun uv => by
          dsimp only [st2]
          rw [MatrixRegInstr.eval_matInput_apply, ih_w uv]
          push_cast; ring
        have hst2_rest : ∀ idx, idx ∉ Set.range outBlock → idx ∉ Set.range workBlock →
            st2 idx = st idx := fun idx ho hw => by
          dsimp only [st2]
          rw [MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hw, ih_rest idx ho hw]
        have hW2 : (Matrix.of fun i j => st2 (workBlock (i, j))) =
            W + ((k + 1 : ℕ) : K) • A := by
          ext i j; simp [W, hst2_w (i, j)]
        obtain ⟨ha1, ha2⟩ := addMatPowProg_eval workBlock outBlock hdisj
          ((d.factorial : K)⁻¹ * (-1 : K) ^ (d - (k + 1)) * (d.choose (k + 1) : K)) d A st2
        refine ⟨fun uv => ?_, fun uv => ?_, fun idx ho hw => ?_⟩
        · rw [ha1 uv, hst2_out uv, ih_out uv, hW2, Finset.sum_range_succ (n := k + 1), add_assoc]
        · have hno : workBlock uv ∉ Set.range outBlock := fun h =>
            Set.disjoint_left.mp hdisj ⟨uv, rfl⟩ h
          rw [ha2 (workBlock uv) hno, hst2_w uv]
        · rw [ha2 idx ho, hst2_rest idx ho hw]
    obtain ⟨hl_out, hl_w, hl_rest⟩ := hloop d
    rw [MatrixRegProg.eval_append, MatrixRegProg.eval_cons, MatrixRegProg.eval_nil]
    set st1 := (matFiniteDiffProg.loop (K := K) workBlock outBlock hdisj d d).eval A st
    have hfac_ne : (d.factorial : K) ≠ 0 := by
      rcases hchar with h0 | hgt
      · intro hzero
        have hdvd := (ringChar.spec K d.factorial).mp hzero
        rw [h0, zero_dvd_iff] at hdvd
        exact Nat.factorial_ne_zero d hdvd
      · intro hzero
        have hdvd : ringChar K ∣ d.factorial := (ringChar.spec K d.factorial).mp hzero
        have hp : Nat.Prime (ringChar K) := by
          rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
          · exact hp
          · omega
        have hle := (Nat.Prime.dvd_factorial hp).mp hdvd
        omega
    refine ⟨fun uv => ?_, fun idx hidx => ?_⟩
    · rw [MatrixRegInstr.eval_matInput_of_notMem _ _ _ _
          (fun h => Set.disjoint_left.mp hdisj h ⟨uv, rfl⟩), hl_out uv]
      have hfd := noncomm_finite_diff_pow (R := Matrix (Fin m) (Fin m) K) d W A
      have hsum_eq :
          ∑ j ∈ Finset.range (d + 1),
            ((d.factorial : K)⁻¹ * (-1 : K) ^ (d - j) * (d.choose j : K)) *
              ((W + (j : K) • A) ^ d) uv.1 uv.2 =
          (d.factorial : K)⁻¹ * ((d.factorial : K) * (A ^ d) uv.1 uv.2) := by
        have h1 : (∑ j ∈ Finset.range (d + 1),
            ((-1 : K) ^ (d - j) * (d.choose j : K)) • (W + (j : K) • A) ^ d) =
            (d.factorial : K) • (A ^ d) := by
          have hcast : ∀ j : ℕ,
              ((-1 : Matrix (Fin m) (Fin m) K) ^ (d - j) * (d.choose j : Matrix (Fin m) (Fin m) K) *
                (W + (j : Matrix (Fin m) (Fin m) K) * A) ^ d) =
              ((-1 : K) ^ (d - j) * (d.choose j : K)) • (W + (j : K) • A) ^ d := by
            intro j
            have hneg : (-1 : Matrix (Fin m) (Fin m) K) ^ (d - j) =
                algebraMap K (Matrix (Fin m) (Fin m) K) ((-1 : K) ^ (d - j)) := by
              rw [map_pow, map_neg, map_one]
            have hch : (d.choose j : Matrix (Fin m) (Fin m) K) =
                algebraMap K (Matrix (Fin m) (Fin m) K) (d.choose j : K) := by rw [map_natCast]
            have hj : (j : Matrix (Fin m) (Fin m) K) =
                algebraMap K (Matrix (Fin m) (Fin m) K) (j : K) := by rw [map_natCast]
            rw [hneg, hch, hj, ← map_mul, Algebra.smul_def, Algebra.smul_def]
          have hfac : (d.factorial : Matrix (Fin m) (Fin m) K) * A ^ d =
              (d.factorial : K) • (A ^ d) := by
            rw [← map_natCast (algebraMap K (Matrix (Fin m) (Fin m) K)), Algebra.smul_def]
          simpa only [hcast, hfac] using hfd
        have h1_uv := congr_fun (congr_fun h1 uv.1) uv.2
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1_uv
        rw [← h1_uv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsum_eq, ← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
    · by_cases hw : idx ∈ Set.range workBlock
      · rcases hw with ⟨uv, rfl⟩
        rw [MatrixRegInstr.eval_matInput_apply, hl_w uv]; ring
      · rw [MatrixRegInstr.eval_matInput_of_notMem _ _ _ _ hw, hl_rest idx hidx hw]

end Papers.arxiv_2609_18692
