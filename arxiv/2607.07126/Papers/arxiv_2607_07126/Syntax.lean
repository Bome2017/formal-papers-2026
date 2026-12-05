module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeonseok Lee, "Separation Logic for Memory
   Conflict Detection in High-Level Synthesis", arXiv:2607.07126,
   https://arxiv.org/abs/2607.07126. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finmap
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Basic

/-!
# HLS Separation Logic Syntax and Dual-State Semantics

Formalizes Section 3 and Section 3.1 of Yeonseok Lee, *Separation Logic for Memory Conflict
Detection in High-Level Synthesis* (`arXiv:2607.07126`, `main.tex:238-415`):

- Core BNF syntax of flat LLVM IR index expressions (`Expr`), pure path conditions (`Pure`),
  and spatial heap assertions (`Spatial`).
- Dual-state hardware memory architecture: monotonic SSA register store (`Store`) and finite
  partial physical SRAM heap (`Heap := Finmap (fun _ : Loc ↦ Val)`), with the strict subset
  distinction `𝕃 ⊂ Val` (`addrSet_ssubset_univ`).
- Semantic separation-logic connectives (`empPred`, `pointsToPred`, `pointsToAnyPred`, `sepPred`,
  and iterated separating conjunction `bigSep`), together with algebraic laws, non-aliasing,
  self-separation collapse for fixed non-empty domains, and monotonicity under SSA store extension.
-/

public section

namespace Papers.arxiv_2607_07126

universe u v w

/-! ## Physical Addresses, Storable Values, and Partitioning Metadata -/

/-- Physical 1D SRAM memory address (`𝕃`, `main.tex:268`). -/
abbrev Loc : Type := ℕ

/-- Storable hardware values (`Val`, `main.tex:262, 381-403`), containing physical memory addresses
`𝕃` as a strict subset alongside integer scalars and booleans. -/
inductive Val : Type where
  /-- Physical SRAM address (`l ∈ 𝕃`). -/
  | addr (l : Loc)
  /-- Integer scalar value (loop counters, arithmetic offsets, constants). -/
  | int (z : ℤ)
  /-- Boolean scalar value. -/
  | bool (b : Bool)
  deriving DecidableEq, Repr

/-- The set of storable values that are valid physical memory addresses (`𝕃 ⊂ Val`). -/
def Val.addrSet : Set Val := Set.range Val.addr

/-- Address injection `Loc → Val` is injective. -/
theorem Val.addr_injective : Function.Injective Val.addr := by
  intro a b h
  cases h
  rfl

/-- Physical memory addresses form a strict subset of all storable hardware values
(`𝕃 ⊂ Val`, `main.tex:400`). -/
theorem Val.addrSet_ssubset_univ : Val.addrSet ⊂ (Set.univ : Set Val) := by
  refine ⟨Set.subset_univ _, ?_⟩
  intro h
  have hmem : Val.bool true ∈ Val.addrSet := h (Set.mem_univ _)
  rcases hmem with ⟨l, hl⟩
  cases hl

/-- Extract a natural-number value from a non-negative integer hardware value. -/
def Val.toNat? : Val → Option ℕ
  | .int z => if 0 ≤ z then some z.toNat else none
  | .addr _ => none
  | .bool _ => none

@[simp]
theorem Val.toNat?_int_nat (n : ℕ) : Val.toNat? (.int (n : ℤ)) = some n := by
  simp [Val.toNat?]

/-- HLS array partitioning strategy (`P ∈ {Cyclic, Block, Complete}`, `main.tex:425`). -/
inductive PartitionScheme : Type where
  /-- Round-robin cyclic interleaving across `N` banks. -/
  | cyclic
  /-- Contiguous block chunking of size `B = ⌈M / N⌉` across `N` banks. -/
  | block
  /-- Complete partitioning into `N = M` independent scalar registers. -/
  | complete
  deriving DecidableEq, Repr

/-- Static hardware allocation metadata `(α, M, P)` for an array in `Γ` (`main.tex:425-428`). -/
@[ext]
structure ArrayMeta : Type where
  /-- Physical SRAM base address `α ∈ 𝕃`. -/
  base : Loc
  /-- Total element capacity `M ∈ ℕ`. -/
  capacity : ℕ
  /-- Partitioning directive `P`. -/
  scheme : PartitionScheme
  deriving DecidableEq, Repr

/-- Static hardware environment `Γ : ArrID → 𝕃 × ℕ × {Cyclic, Block, Complete}`
(`main.tex:425`). -/
abbrev HardwareEnv (ArrID : Type w) : Type w := ArrID → ArrayMeta

/-! ## Formal Syntax (`main.tex:243-249`) -/

/-- Flat LLVM IR arithmetic expressions (`Expr`, `main.tex:246`). -/
inductive Expr (Reg : Type u) (Reg' : Type v) : Type (max u v) where
  /-- Constant natural number `c ∈ Const`. -/
  | const (c : ℕ)
  /-- Immutable LLVM virtual register `x ∈ Reg`. -/
  | reg (x : Reg)
  /-- Auxiliary primed variable `x' ∈ Reg'`. -/
  | primed (x' : Reg')
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : Expr Reg Reg')
  /-- Subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : Expr Reg Reg')
  /-- Symbolic multiplication `e₁ · e₂` (supports non-affine index expressions). -/
  | mul (e₁ e₂ : Expr Reg Reg')
  /-- Modulo operation `e₁ mod e₂`. -/
  | mod (e₁ e₂ : Expr Reg Reg')
  /-- Floor division `⌊e₁ / e₂⌋`. -/
  | div (e₁ e₂ : Expr Reg Reg')
  deriving DecidableEq, Repr

/-- Pure first-order path-condition formulas (`Pure`, `main.tex:247`). -/
inductive Pure (Reg : Type u) (Reg' : Type v) : Type (max u v) where
  /-- Logical truth `true`. -/
  | tt
  /-- Logical falsehood `false`. -/
  | ff
  /-- Equality predicate `e₁ = e₂`. -/
  | eq (e₁ e₂ : Expr Reg Reg')
  /-- Disequality predicate `e₁ ≠ e₂`. -/
  | ne (e₁ e₂ : Expr Reg Reg')
  /-- Logical conjunction `Π₁ ∧ Π₂`. -/
  | and (π₁ π₂ : Pure Reg Reg')
  deriving DecidableEq, Repr

/-- Spatial heap assertions (`Spatial`, `main.tex:248`). -/
inductive Spatial (Reg : Type u) (Reg' : Type v) (ArrID : Type w) : Type (max u v w) where
  /-- Empty heap assertion `emp`. -/
  | emp
  /-- Exclusive single-location points-to assertion `e₁ ↦ e₂`. -/
  | pointsTo (e₁ e₂ : Expr Reg Reg')
  /-- Polymorphic memory bank ownership predicate `bank(e₁, A, e₂)`. -/
  | bank (bankIdx : Expr Reg Reg') (arrId : ArrID) (numBanks : Expr Reg Reg')
  /-- Complete partitioned array ownership assertion `arr(A)`. -/
  | arr (arrId : ArrID)
  /-- Separating conjunction `Σ₁ * Σ₂`. -/
  | sep (σ₁ σ₂ : Spatial Reg Reg' ArrID)
  deriving DecidableEq, Repr

/-! ## Monotonic Store and Expression / Pure Semantics (`main.tex:260-266`) -/

/-- Monotonic SSA store mapping virtual registers `Reg` and auxiliary primed registers `Reg'`
to optional storable values (`s : Reg ⇀ Val`, `main.tex:263`). -/
@[ext]
structure Store (Reg : Type u) (Reg' : Type v) : Type (max u v) where
  /-- Partial assignment for LLVM virtual registers `Reg`. -/
  reg : Reg → Option Val
  /-- Partial assignment for auxiliary primed registers `Reg'`. -/
  primed : Reg' → Option Val

/-- The empty store with no bound registers. -/
def Store.empty {Reg : Type u} {Reg' : Type v} : Store Reg Reg' :=
  ⟨fun _ ↦ none, fun _ ↦ none⟩

/-- Monotonic SSA store extension (`s₁ ⊑ s₂`): no already-bound register is overwritten
(`main.tex:265, 345-350`). -/
def Store.Extends {Reg : Type u} {Reg' : Type v} (s₁ s₂ : Store Reg Reg') : Prop :=
  (∀ x v, s₁.reg x = some v → s₂.reg x = some v) ∧
  (∀ x' v, s₁.primed x' = some v → s₂.primed x' = some v)

/-- Store extension is reflexive. -/
theorem Store.Extends.refl {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') :
    s.Extends s :=
  ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-- Store extension is transitive. -/
theorem Store.Extends.trans {Reg : Type u} {Reg' : Type v} {s₁ s₂ s₃ : Store Reg Reg'}
    (h₁₂ : s₁.Extends s₂) (h₂₃ : s₂.Extends s₃) : s₁.Extends s₃ :=
  ⟨fun x v h ↦ h₂₃.1 x v (h₁₂.1 x v h), fun x' v h ↦ h₂₃.2 x' v (h₁₂.2 x' v h)⟩

/-- Every store monotonically extends the empty store. -/
theorem Store.empty_extends {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') :
    Store.empty.Extends s := by
  refine ⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩ <;> cases h

/-- Partial evaluation of an expression in a monotonic SSA store (`main.tex:246, 265`).
Division and modulo are guarded by a strictly positive divisor (`0 < b`) to avoid totalized
division-by-zero artifacts. -/
def Expr.eval {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') :
    Expr Reg Reg' → Option Val
  | .const c => some (.int (c : ℤ))
  | .reg x => s.reg x
  | .primed x' => s.primed x'
  | .add e₁ e₂ =>
    match e₁.eval s, e₂.eval s with
    | some (.int a), some (.int b) => some (.int (a + b))
    | some (.addr l), some (.int k) =>
      if 0 ≤ k then some (.addr (l + k.toNat)) else none
    | some (.int k), some (.addr l) =>
      if 0 ≤ k then some (.addr (l + k.toNat)) else none
    | _, _ => none
  | .sub e₁ e₂ =>
    match e₁.eval s, e₂.eval s with
    | some (.int a), some (.int b) => some (.int (a - b))
    | some (.addr l), some (.int k) =>
      if 0 ≤ k ∧ k.toNat ≤ l then some (.addr (l - k.toNat)) else none
    | _, _ => none
  | .mul e₁ e₂ =>
    match e₁.eval s, e₂.eval s with
    | some (.int a), some (.int b) => some (.int (a * b))
    | _, _ => none
  | .mod e₁ e₂ =>
    match e₁.eval s, e₂.eval s with
    | some (.int a), some (.int b) => if 0 < b then some (.int (a % b)) else none
    | _, _ => none
  | .div e₁ e₂ =>
    match e₁.eval s, e₂.eval s with
    | some (.int a), some (.int b) => if 0 < b then some (.int (a / b)) else none
    | _, _ => none

/-- Evaluate an expression as a non-negative natural number (used for offsets and bank indices). -/
def Expr.evalNat {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') (e : Expr Reg Reg') :
    Option ℕ :=
  (e.eval s).bind Val.toNat?

@[simp]
theorem Expr.eval_const {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') (c : ℕ) :
    (Expr.const c).eval s = some (.int (c : ℤ)) := by
  rfl

@[simp]
theorem Expr.evalNat_const {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') (c : ℕ) :
    (Expr.const c).evalNat s = some c := by
  simp [Expr.evalNat, Expr.eval]

/-- Evaluating an expression to `some n` via `evalNat` implies `eval` yields `some (.int n)`. -/
theorem Expr.eval_of_evalNat {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e : Expr Reg Reg'} {n : ℕ} (h : e.evalNat s = some n) :
    e.eval s = some (.int (n : ℤ)) := by
  unfold Expr.evalNat at h
  cases he : e.eval s with
  | none => simp [he] at h
  | some v =>
    rw [he] at h
    cases v with
    | addr l => simp [Val.toNat?] at h
    | bool b => simp [Val.toNat?] at h
    | int z =>
      simp only [Option.bind_some, Val.toNat?] at h
      split_ifs at h with hz
      cases h
      exact congrArg (some ∘ Val.int) (Int.toNat_of_nonneg hz).symm

/-- If `e.eval s = some (.int (n : ℤ))`, then `e.evalNat s = some n`. -/
theorem Expr.evalNat_of_eval_nat {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e : Expr Reg Reg'} {n : ℕ} (h : e.eval s = some (.int (n : ℤ))) :
    e.evalNat s = some n := by
  simp [Expr.evalNat, h]

/-- Evaluating a register expression looks up the register in `s`. -/
theorem Expr.eval_reg {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') (x : Reg) :
    (Expr.reg x : Expr Reg Reg').eval s = s.reg x := by
  rfl

/-- Evaluating a primed register expression looks up the primed register in `s`. -/
theorem Expr.eval_primed {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') (x' : Reg') :
    (Expr.primed x' : Expr Reg Reg').eval s = s.primed x' := by
  rfl

/-- Evaluating integer addition of two expressions. -/
theorem Expr.eval_add_int {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {a b : ℤ}
    (h₁ : e₁.eval s = some (.int a)) (h₂ : e₂.eval s = some (.int b)) :
    (e₁.add e₂).eval s = some (.int (a + b)) := by
  simp [Expr.eval, h₁, h₂]

/-- Evaluating natural-number addition via `evalNat`. -/
theorem Expr.evalNat_add {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {a b : ℕ}
    (h₁ : e₁.evalNat s = some a) (h₂ : e₂.evalNat s = some b) :
    (e₁.add e₂).evalNat s = some (a + b) := by
  apply Expr.evalNat_of_eval_nat
  have h := Expr.eval_add_int (Expr.eval_of_evalNat h₁) (Expr.eval_of_evalNat h₂)
  simpa using h

/-- Evaluating integer multiplication of two expressions. -/
theorem Expr.eval_mul_int {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {a b : ℤ}
    (h₁ : e₁.eval s = some (.int a)) (h₂ : e₂.eval s = some (.int b)) :
    (e₁.mul e₂).eval s = some (.int (a * b)) := by
  simp [Expr.eval, h₁, h₂]

/-- Multiplication evaluates to `some v` iff both operands evaluate to integer values whose
product is `v`. -/
theorem Expr.eval_mul_eq_some_iff {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {v : Val} :
    (e₁.mul e₂).eval s = some v ↔
      ∃ a b : ℤ, e₁.eval s = some (.int a) ∧ e₂.eval s = some (.int b) ∧ v = .int (a * b) := by
  constructor
  · intro h
    simp only [Expr.eval] at h
    cases h₁ : e₁.eval s with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval s with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        cases v₁ with
        | addr _ => simp [h₁, h₂] at h
        | bool _ => simp [h₁, h₂] at h
        | int a =>
          cases v₂ with
          | addr _ => simp [h₁, h₂] at h
          | bool _ => simp [h₁, h₂] at h
          | int b =>
            simp only [h₁, h₂, Option.some.injEq] at h
            exact ⟨a, b, rfl, rfl, h.symm⟩
  · rintro ⟨a, b, h₁, h₂, rfl⟩
    exact Expr.eval_mul_int h₁ h₂

/-- Evaluating natural-number multiplication via `evalNat`. -/
theorem Expr.evalNat_mul {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {a b : ℕ}
    (h₁ : e₁.evalNat s = some a) (h₂ : e₂.evalNat s = some b) :
    (e₁.mul e₂).evalNat s = some (a * b) := by
  apply Expr.evalNat_of_eval_nat
  have h := Expr.eval_mul_int (Expr.eval_of_evalNat h₁) (Expr.eval_of_evalNat h₂)
  simpa using h

/-- Evaluating natural-number modulo with positive divisor via `evalNat`. -/
theorem Expr.evalNat_mod {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {a b : ℕ}
    (h₁ : e₁.evalNat s = some a) (h₂ : e₂.evalNat s = some b) (hb : 0 < b) :
    (e₁.mod e₂).evalNat s = some (a % b) := by
  apply Expr.evalNat_of_eval_nat
  have he₁ := Expr.eval_of_evalNat h₁
  have he₂ := Expr.eval_of_evalNat h₂
  simp [Expr.eval, he₁, he₂, Nat.ne_of_gt hb]

/-- Evaluating natural-number floor division with positive divisor via `evalNat`. -/
theorem Expr.evalNat_div {Reg : Type u} {Reg' : Type v} {s : Store Reg Reg'}
    {e₁ e₂ : Expr Reg Reg'} {a b : ℕ}
    (h₁ : e₁.evalNat s = some a) (h₂ : e₂.evalNat s = some b) (hb : 0 < b) :
    (e₁.div e₂).evalNat s = some (a / b) := by
  apply Expr.evalNat_of_eval_nat
  have he₁ := Expr.eval_of_evalNat h₁
  have he₂ := Expr.eval_of_evalNat h₂
  simp [Expr.eval, he₁, he₂, Nat.ne_of_gt hb]

/-- Expression evaluation is monotonic under SSA store extension. -/
theorem Expr.eval_mono {Reg : Type u} {Reg' : Type v} {s₁ s₂ : Store Reg Reg'}
    (hs : s₁.Extends s₂) : ∀ (e : Expr Reg Reg') {v : Val}, e.eval s₁ = some v →
    e.eval s₂ = some v
  | .const c, _, h => h
  | .reg x, v, h => hs.1 x v h
  | .primed x', v, h => hs.2 x' v h
  | .add e₁ e₂, v, h => by
    simp only [Expr.eval] at h ⊢
    cases h₁ : e₁.eval s₁ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval s₁ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        rw [Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂]
        simpa [h₁, h₂] using h
  | .sub e₁ e₂, v, h => by
    simp only [Expr.eval] at h ⊢
    cases h₁ : e₁.eval s₁ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval s₁ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        rw [Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂]
        simpa [h₁, h₂] using h
  | .mul e₁ e₂, v, h => by
    simp only [Expr.eval] at h ⊢
    cases h₁ : e₁.eval s₁ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval s₁ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        rw [Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂]
        simpa [h₁, h₂] using h
  | .mod e₁ e₂, v, h => by
    simp only [Expr.eval] at h ⊢
    cases h₁ : e₁.eval s₁ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval s₁ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        rw [Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂]
        simpa [h₁, h₂] using h
  | .div e₁ e₂, v, h => by
    simp only [Expr.eval] at h ⊢
    cases h₁ : e₁.eval s₁ with
    | none => simp [h₁] at h
    | some v₁ =>
      cases h₂ : e₂.eval s₁ with
      | none => simp [h₁, h₂] at h
      | some v₂ =>
        rw [Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂]
        simpa [h₁, h₂] using h

/-- Natural-number expression evaluation is monotonic under SSA store extension. -/
theorem Expr.evalNat_mono {Reg : Type u} {Reg' : Type v} {s₁ s₂ : Store Reg Reg'}
    (hs : s₁.Extends s₂) {e : Expr Reg Reg'} {n : ℕ} (h : e.evalNat s₁ = some n) :
    e.evalNat s₂ = some n :=
  Expr.evalNat_of_eval_nat (Expr.eval_mono hs e (Expr.eval_of_evalNat h))

/-- Satisfaction of a pure formula `Π` in a monotonic store `s` (`s ⊨ Π`). -/
def Pure.Sat {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') : Pure Reg Reg' → Prop
  | .tt => True
  | .ff => False
  | .eq e₁ e₂ => ∃ v, e₁.eval s = some v ∧ e₂.eval s = some v
  | .ne e₁ e₂ => ∃ v₁ v₂, e₁.eval s = some v₁ ∧ e₂.eval s = some v₂ ∧ v₁ ≠ v₂
  | .and π₁ π₂ => π₁.Sat s ∧ π₂.Sat s

@[simp]
theorem Pure.sat_tt {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') :
    (Pure.tt : Pure Reg Reg').Sat s := trivial

@[simp]
theorem Pure.sat_ff {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg') :
    ¬ (Pure.ff : Pure Reg Reg').Sat s := id

/-- Characterization of equality satisfaction in `Pure.Sat`. -/
theorem Pure.sat_eq_iff {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg')
    (e₁ e₂ : Expr Reg Reg') :
    (Pure.eq e₁ e₂).Sat s ↔ ∃ v, e₁.eval s = some v ∧ e₂.eval s = some v := Iff.rfl

/-- Characterization of disequality satisfaction in `Pure.Sat`. -/
theorem Pure.sat_ne_iff {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg')
    (e₁ e₂ : Expr Reg Reg') :
    (Pure.ne e₁ e₂).Sat s ↔ ∃ v₁ v₂, e₁.eval s = some v₁ ∧ e₂.eval s = some v₂ ∧ v₁ ≠ v₂ := Iff.rfl

/-- Characterization of conjunction satisfaction in `Pure.Sat`. -/
theorem Pure.sat_and_iff {Reg : Type u} {Reg' : Type v} (s : Store Reg Reg')
    (π₁ π₂ : Pure Reg Reg') :
    (Pure.and π₁ π₂).Sat s ↔ π₁.Sat s ∧ π₂.Sat s := Iff.rfl

/-- Pure formula satisfaction is monotonic under SSA store extension. -/
theorem Pure.sat_mono {Reg : Type u} {Reg' : Type v} {s₁ s₂ : Store Reg Reg'}
    (hs : s₁.Extends s₂) : ∀ {π : Pure Reg Reg'}, π.Sat s₁ → π.Sat s₂
  | .tt, _ => trivial
  | .ff, h => h
  | .eq e₁ e₂, ⟨v, h₁, h₂⟩ => ⟨v, Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂⟩
  | .ne e₁ e₂, ⟨v₁, v₂, h₁, h₂, hne⟩ =>
    ⟨v₁, v₂, Expr.eval_mono hs e₁ h₁, Expr.eval_mono hs e₂ h₂, hne⟩
  | .and _ _, ⟨h₁, h₂⟩ => ⟨Pure.sat_mono hs h₁, Pure.sat_mono hs h₂⟩

/-! ## Spatial Heap and Separation Logic Connectives (`main.tex:267-415`) -/

/-- Spatial memory heap: a finite partial function `h : 𝕃 ⇀ Val` modeled canonically via
Mathlib's `Finmap` (`main.tex:268-269`). -/
abbrev Heap : Type := Finmap (fun _ : Loc ↦ Val)

/-- Semantic heap predicate (`Heap → Prop`). -/
abbrev HeapPred : Type := Heap → Prop

/-- Heap disjointness agrees with disjointness of physical address domains
(`h₁ ⊥ h₂ ⇔ dom(h₁) ∩ dom(h₂) = ∅`, `main.tex:408`). -/
theorem heap_disjoint_iff_keys (h₁ h₂ : Heap) :
    h₁.Disjoint h₂ ↔ Disjoint h₁.keys h₂.keys := by
  rw [Finset.disjoint_left]
  constructor
  · intro h a ha₁ ha₂
    exact h a (Finmap.mem_keys.mp ha₁) (Finmap.mem_keys.mp ha₂)
  · intro h a ha₁ ha₂
    exact h (Finmap.mem_keys.mpr ha₁) (Finmap.mem_keys.mpr ha₂)

/-- Empty heap predicate (`emp`, `main.tex:413`). -/
def empPred : HeapPred := fun h ↦ h = ∅

/-- Exclusive single-location points-to predicate (`l ↦ v`, `main.tex:405`). -/
def pointsToPred (l : Loc) (v : Val) : HeapPred :=
  fun h ↦ h = Finmap.singleton l v

/-- Existential points-to predicate (`∃ v, l ↦ v`): asserts exclusive ownership of physical
address `l` storing some hardware value `v ∈ Val`. -/
def pointsToAnyPred (l : Loc) : HeapPred :=
  fun h ↦ ∃ v : Val, pointsToPred l v h

/-- A heap satisfies `pointsToAnyPred l` iff its domain is the singleton `{l}`. -/
theorem pointsToAnyPred_iff_keys (l : Loc) (h : Heap) :
    pointsToAnyPred l h ↔ h.keys = {l} := by
  constructor
  · rintro ⟨v, rfl⟩
    exact Finmap.keys_singleton l v
  · intro hkeys
    have hmem : l ∈ h := Finmap.mem_keys.mp (by rw [hkeys]; exact Finset.mem_singleton_self l)
    cases hlu : h.lookup l with
    | none => exact absurd hlu (Finmap.lookup_eq_none.not.mpr (not_not.mpr hmem))
    | some v =>
      refine ⟨v, ?_⟩
      apply Finmap.ext_lookup
      intro a
      by_cases ha : a = l
      · subst ha
        rw [hlu, Finmap.lookup_singleton_eq]
      · have hanot : a ∉ h := by
          intro hmem'
          have hmemk : a ∈ h.keys := Finmap.mem_keys.mpr hmem'
          rw [hkeys, Finset.mem_singleton] at hmemk
          exact ha hmemk
        have hanot' : a ∉ (Finmap.singleton l v : Heap) := by
          rw [Finmap.mem_singleton]
          exact ha
        rw [Finmap.lookup_eq_none.mpr hanot, Finmap.lookup_eq_none.mpr hanot']

/-- Separating conjunction on semantic heap predicates (`Σ₁ * Σ₂`, `main.tex:411`). -/
def sepPred (P Q : HeapPred) : HeapPred :=
  fun h ↦ ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁ ∪ h₂ ∧ P h₁ ∧ Q h₂

/-- Characterization of separating conjunction `sepPred`. -/
theorem sepPred_iff (P Q : HeapPred) (h : Heap) :
    sepPred P Q h ↔ ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁ ∪ h₂ ∧ P h₁ ∧ Q h₂ := Iff.rfl

/-- Monotonicity of separating conjunction under implication. -/
theorem sepPred_mono {P₁ P₂ Q₁ Q₂ : HeapPred}
    (hP : ∀ h, P₁ h → P₂ h) (hQ : ∀ h, Q₁ h → Q₂ h) {h : Heap}
    (hs : sepPred P₁ Q₁ h) : sepPred P₂ Q₂ h := by
  rcases hs with ⟨h₁, h₂, hdisj, rfl, hp, hq⟩
  exact ⟨h₁, h₂, hdisj, rfl, hP h₁ hp, hQ h₂ hq⟩

/-- Commutativity of separating conjunction. -/
theorem sepPred_comm (P Q : HeapPred) (h : Heap) :
    sepPred P Q h ↔ sepPred Q P h := by
  constructor
  · rintro ⟨h₁, h₂, hdisj, rfl, hP, hQ⟩
    exact ⟨h₂, h₁, hdisj.symm, Finmap.union_comm_of_disjoint hdisj, hQ, hP⟩
  · rintro ⟨h₁, h₂, hdisj, rfl, hQ, hP⟩
    exact ⟨h₂, h₁, hdisj.symm, Finmap.union_comm_of_disjoint hdisj, hP, hQ⟩

/-- Associativity of separating conjunction. -/
theorem sepPred_assoc (P Q R : HeapPred) (h : Heap) :
    sepPred (sepPred P Q) R h ↔ sepPred P (sepPred Q R) h := by
  constructor
  · rintro ⟨h₁₂, h₃, hdisj, rfl, ⟨h₁, h₂, hdisj₁₂, rfl, hP, hQ⟩, hR⟩
    have hdisj' := (Finmap.disjoint_union_left h₁ h₂ h₃).mp hdisj
    refine ⟨h₁, h₂ ∪ h₃, (Finmap.disjoint_union_right h₁ h₂ h₃).mpr ⟨hdisj₁₂, hdisj'.1⟩,
      Finmap.union_assoc, hP, ⟨h₂, h₃, hdisj'.2, rfl, hQ, hR⟩⟩
  · rintro ⟨h₁, h₂₃, hdisj, rfl, hP, ⟨h₂, h₃, hdisj₂₃, rfl, hQ, hR⟩⟩
    have hdisj' := (Finmap.disjoint_union_right h₁ h₂ h₃).mp hdisj
    refine ⟨h₁ ∪ h₂, h₃, (Finmap.disjoint_union_left h₁ h₂ h₃).mpr ⟨hdisj'.2, hdisj₂₃⟩,
      Finmap.union_assoc.symm, ⟨h₁, h₂, hdisj'.1, rfl, hP, hQ⟩, hR⟩

/-- Left unit law for `empPred`. -/
theorem empPred_sep (P : HeapPred) (h : Heap) :
    sepPred empPred P h ↔ P h := by
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hP⟩
    simpa [Finmap.empty_union] using hP
  · intro hP
    exact ⟨∅, h, Finmap.disjoint_empty h, (Finmap.empty_union).symm, rfl, hP⟩

/-- Right unit law for `empPred`. -/
theorem sep_empPred (P : HeapPred) (h : Heap) :
    sepPred P empPred h ↔ P h := by
  rw [sepPred_comm, empPred_sep]

/-- Left absorption of logical falsehood (`⊥ * Σ ⇒ ⊥`, `main.tex:628`). -/
theorem false_sepPred (P : HeapPred) (h : Heap) :
    ¬ sepPred (fun _ ↦ False) P h := by
  rintro ⟨_, _, _, _, hF, _⟩
  exact hF

/-- Right absorption of logical falsehood (`Σ * ⊥ ⇒ ⊥`, `main.tex:628`). -/
theorem sepPred_false (P : HeapPred) (h : Heap) :
    ¬ sepPred P (fun _ ↦ False) h := by
  rintro ⟨_, _, _, _, _, hF⟩
  exact hF

/-- Congruence of `sepPred` with respect to pointwise equivalence of heap predicates. -/
theorem sepPred_congr {P₁ P₂ Q₁ Q₂ : HeapPred}
    (hP : ∀ h, P₁ h ↔ P₂ h) (hQ : ∀ h, Q₁ h ↔ Q₂ h) (h : Heap) :
    sepPred P₁ Q₁ h ↔ sepPred P₂ Q₂ h := by
  constructor
  · rintro ⟨h₁, h₂, hdisj, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hdisj, rfl, (hP h₁).mp hp, (hQ h₂).mp hq⟩
  · rintro ⟨h₁, h₂, hdisj, rfl, hp, hq⟩
    exact ⟨h₁, h₂, hdisj, rfl, (hP h₁).mpr hp, (hQ h₂).mpr hq⟩

/-- Self-separation contradiction (`P * P ⇒ ⊥`, `main.tex:616`): any heap predicate whose models
all contain a common physical address `l` cannot be separated from itself. -/
theorem sepPred_self_false_of_mem {P : HeapPred} {l : Loc}
    (hl : ∀ h, P h → l ∈ h) (h : Heap) : ¬ sepPred P P h := by
  rintro ⟨h₁, h₂, hdisj, _, hP₁, hP₂⟩
  exact hdisj l (hl h₁ hP₁) (hl h₂ hP₂)

/-- Non-aliasing of points-to assertions (`l₁ ↦ v₁ * l₂ ↦ v₂ ⇒ l₁ ≠ l₂`, `main.tex:413`). -/
theorem pointsToPred_sep_ne {l₁ l₂ : Loc} {v₁ v₂ : Val} {h : Heap}
    (hs : sepPred (pointsToPred l₁ v₁) (pointsToPred l₂ v₂) h) : l₁ ≠ l₂ := by
  rcases hs with ⟨h₁, h₂, hdisj, _, rfl, rfl⟩
  intro heq
  subst heq
  exact hdisj l₁ ((Finmap.mem_singleton l₁ l₁ v₁).mpr rfl)
    ((Finmap.mem_singleton l₁ l₁ v₂).mpr rfl)

/-- Iterated separating conjunction (`⊛_{i ∈ s} P i`, `main.tex:434, 439, 467, 602`) over a finite
index set, defined via existence of pairwise disjoint witness heaplets covering `h`. -/
def bigSep {ι : Type*} (s : Finset ι) (P : ι → HeapPred) : HeapPred :=
  fun h ↦
    ∃ f : ι → Heap,
      (∀ i ∈ s, P i (f i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Disjoint (f j)) ∧
      (∀ l : Loc, l ∈ h ↔ ∃ i ∈ s, l ∈ f i) ∧
      (∀ i ∈ s, ∀ l : Loc, l ∈ f i → h.lookup l = (f i).lookup l)

private theorem dlookup_filterMap_lookup (h : Heap) :
    ∀ (xs : List Loc) (l : Loc), xs.Nodup →
      (xs.filterMap fun a ↦ (h.lookup a).map fun v ↦ (⟨a, v⟩ : Σ _ : Loc, Val)).dlookup l =
        if l ∈ xs then h.lookup l else none
  | [], _, _ => by simp
  | a :: tl, l, hnd => by
    have ⟨ha, htl⟩ := List.nodup_cons.mp hnd
    cases hlu : h.lookup a with
    | none =>
      simp only [List.filterMap_cons, hlu, Option.map_none]
      rw [dlookup_filterMap_lookup h tl l htl]
      by_cases hl : l = a
      · subst hl
        simp [ha, hlu]
      · simp [hl]
    | some v =>
      simp only [List.filterMap_cons, hlu, Option.map_some]
      by_cases hl : l = a
      · subst hl
        simp [List.dlookup, hlu]
      · rw [List.dlookup_cons_ne _ _ hl]
        simp only [List.mem_cons, hl, false_or]
        exact dlookup_filterMap_lookup h tl l htl

/-- Restrict a heap `h` to a finite subset `d : Finset Loc` of physical addresses. -/
noncomputable def Heap.restrict (h : Heap) (d : Finset Loc) : Heap :=
  (d.toList.filterMap fun l ↦ (h.lookup l).map fun v ↦ (⟨l, v⟩ : Σ _ : Loc, Val)).toFinmap

/-- Lookup in a restricted heap. -/
theorem Heap.lookup_restrict (h : Heap) (d : Finset Loc) (l : Loc) :
    (h.restrict d).lookup l = if l ∈ d then h.lookup l else none := by
  unfold Heap.restrict
  rw [Finmap.dlookup_list_toFinmap]
  simpa [Finset.mem_toList] using dlookup_filterMap_lookup h d.toList l d.nodup_toList

/-- Membership in a restricted heap. -/
theorem Heap.mem_restrict (h : Heap) (d : Finset Loc) (l : Loc) :
    l ∈ h.restrict d ↔ l ∈ d ∧ l ∈ h := by
  rw [← Finmap.lookup_isSome, Heap.lookup_restrict]
  by_cases hl : l ∈ d
  · simp [hl, Finmap.lookup_isSome]
  · simp [hl]

/-- Domain of a restricted heap is the intersection with `d`. -/
theorem Heap.keys_restrict (h : Heap) (d : Finset Loc) :
    (h.restrict d).keys = h.keys ∩ d := by
  ext l
  simp [Finmap.mem_keys, Heap.mem_restrict, and_comm]

/-- Restrictions to disjoint address sets yield disjoint heaps. -/
theorem Heap.disjoint_restrict (h : Heap) {d₁ d₂ : Finset Loc} (hd : Disjoint d₁ d₂) :
    (h.restrict d₁).Disjoint (h.restrict d₂) := by
  rw [heap_disjoint_iff_keys, Heap.keys_restrict, Heap.keys_restrict]
  exact Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd

/-- A heap splits into the disjoint union of its restriction to `d` and to `h.keys \ d`. -/
theorem Heap.restrict_union_sdiff (h : Heap) (d : Finset Loc) :
    (h.restrict d).Disjoint (h.restrict (h.keys \ d)) ∧
    h = h.restrict d ∪ h.restrict (h.keys \ d) := by
  refine ⟨Heap.disjoint_restrict h Finset.disjoint_sdiff, ?_⟩
  apply Finmap.ext_lookup
  intro l
  by_cases hmem : l ∈ h.restrict d
  · rw [Finmap.lookup_union_left hmem]
    have hd : l ∈ d := (Heap.mem_restrict h d l).mp hmem |>.1
    simp [Heap.lookup_restrict, hd]
  · rw [Finmap.lookup_union_right hmem, Heap.lookup_restrict]
    by_cases hl : l ∈ h
    · have hnd : l ∉ d := fun hd ↦ hmem ((Heap.mem_restrict h d l).mpr ⟨hd, hl⟩)
      have hs : l ∈ h.keys \ d := Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr hl, hnd⟩
      simp [hs]
    · have hns : l ∉ h.keys \ d := fun hs ↦ hl (Finmap.mem_keys.mp (Finset.mem_sdiff.mp hs).1)
      simp [hns, Finmap.lookup_eq_none.mpr hl]

private theorem dlookup_map_const (v : Val) :
    ∀ (xs : List Loc) (l : Loc), xs.Nodup →
      (xs.map fun a ↦ (⟨a, v⟩ : Σ _ : Loc, Val)).dlookup l =
        if l ∈ xs then some v else none
  | [], _, _ => by simp
  | a :: tl, l, hnd => by
    have ⟨_, htl⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons]
    by_cases hl : l = a
    · subst hl
      simp [List.dlookup]
    · rw [List.dlookup_cons_ne _ _ hl]
      simp only [List.mem_cons, hl, false_or]
      exact dlookup_map_const v tl l htl

/-- Construct a concrete heap mapping every address in `d` to a constant value `v`. -/
noncomputable def Heap.constOn (d : Finset Loc) (v : Val) : Heap :=
  (d.toList.map fun l ↦ (⟨l, v⟩ : Σ _ : Loc, Val)).toFinmap

/-- Lookup in a constant heap on domain `d`. -/
theorem Heap.lookup_constOn (d : Finset Loc) (v : Val) (l : Loc) :
    (Heap.constOn d v).lookup l = if l ∈ d then some v else none := by
  unfold Heap.constOn
  rw [Finmap.dlookup_list_toFinmap]
  simpa [Finset.mem_toList] using dlookup_map_const v d.toList l d.nodup_toList

/-- The domain of `Heap.constOn d v` is exactly `d`. -/
theorem Heap.keys_constOn (d : Finset Loc) (v : Val) :
    (Heap.constOn d v).keys = d := by
  ext l
  rw [Finmap.mem_keys, ← Finmap.lookup_isSome, Heap.lookup_constOn]
  by_cases hl : l ∈ d <;> simp [hl]

/-- Empty iterated separating conjunction is `empPred`. -/
theorem bigSep_empty {ι : Type*} (P : ι → HeapPred) (h : Heap) :
    bigSep (∅ : Finset ι) P h ↔ empPred h := by
  constructor
  · rintro ⟨_, _, _, hdom, _⟩
    apply Finmap.ext_lookup
    intro l
    rw [Finmap.lookup_empty, Finmap.lookup_eq_none]
    intro hmem
    rcases (hdom l).mp hmem with ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi
  · rintro rfl
    refine ⟨fun _ ↦ ∅, ?_, ?_, ?_, ?_⟩
    · intro i hi; exact absurd hi (Finset.notMem_empty i)
    · intro i hi; exact absurd hi (Finset.notMem_empty i)
    · intro l; simp [Finmap.notMem_empty]
    · intro i hi; exact absurd hi (Finset.notMem_empty i)

/-- Inductive decomposition of `bigSep` on `insert a s` (`a ∉ s`). -/
theorem bigSep_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (P : ι → HeapPred) (h : Heap) :
    bigSep (insert a s) P h ↔ sepPred (P a) (bigSep s P) h := by
  constructor
  · rintro ⟨f, hP, hdisj, hdom, hlu⟩
    let hRest : Heap := h.restrict (h.keys \ (f a).keys)
    have hfa_eq : h.restrict (f a).keys = f a := by
      apply Finmap.ext_lookup
      intro l
      rw [Heap.lookup_restrict]
      by_cases hl : l ∈ (f a).keys
      · simp only [hl, ↓reduceIte]
        exact hlu a (Finset.mem_insert_self a s) l (Finmap.mem_keys.mp hl)
      · simp only [hl, ↓reduceIte]
        exact (Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using hl)).symm
    have hsplit := Heap.restrict_union_sdiff h (f a).keys
    rw [hfa_eq] at hsplit
    refine ⟨f a, hRest, hsplit.1, hsplit.2, hP a (Finset.mem_insert_self a s), ?_⟩
    refine ⟨f, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact hP i (Finset.mem_insert_of_mem hi)
    · intro i hi j hj hij
      exact hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    · intro l
      simp only [hRest, Heap.mem_restrict, Finset.mem_sdiff, Finmap.mem_keys]
      constructor
      · rintro ⟨⟨hlh, hlna⟩, _⟩
        rcases (hdom l).mp hlh with ⟨i, hi, hli⟩
        rcases Finset.mem_insert.mp hi with hi' | his
        · exact absurd (hi' ▸ hli) hlna
        · exact ⟨i, his, hli⟩
      · rintro ⟨i, his, hli⟩
        have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
        have hli' : l ∈ h := (hdom l).mpr ⟨i, Finset.mem_insert_of_mem his, hli⟩
        have hlna : l ∉ f a :=
          hdisj i (Finset.mem_insert_of_mem his) a (Finset.mem_insert_self a s) hia l hli
        exact ⟨⟨hli', hlna⟩, hli'⟩
    · intro i his l hli
      have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
      have hli' : l ∈ h := (hdom l).mpr ⟨i, Finset.mem_insert_of_mem his, hli⟩
      have hlna : l ∉ f a :=
        hdisj i (Finset.mem_insert_of_mem his) a (Finset.mem_insert_self a s) hia l hli
      simp only [hRest, Heap.lookup_restrict, Finset.mem_sdiff, Finmap.mem_keys, hli', hlna,
        not_false_eq_true, and_self, ↓reduceIte]
      exact hlu i (Finset.mem_insert_of_mem his) l hli
  · rintro ⟨h₁, h₂, hdisj₁₂, rfl, hPa, ⟨f, hP, hdisj, hdom, hlu⟩⟩
    let g : ι → Heap := fun i ↦ if i = a then h₁ else f i
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with hi' | his
      · simpa [g, hi'] using hPa
      · have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
        simpa [g, hia] using hP i his
    · intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with hi' | his <;>
      rcases Finset.mem_insert.mp hj with hj' | hjs
      · exact absurd (hi'.trans hj'.symm) hij
      · have hja : j ≠ a := fun h' ↦ ha (h' ▸ hjs)
        simp only [g, hi', ↓reduceIte, hja]
        intro l hl₁ hlj
        exact hdisj₁₂ l hl₁ ((hdom l).mpr ⟨j, hjs, hlj⟩)
      · have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
        simp only [g, hj', ↓reduceIte, hia]
        intro l hli hl₁
        exact hdisj₁₂ l hl₁ ((hdom l).mpr ⟨i, his, hli⟩)
      · have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
        have hja : j ≠ a := fun h' ↦ ha (h' ▸ hjs)
        simpa [g, hia, hja] using hdisj i his j hjs hij
    · intro l
      rw [Finmap.mem_union, hdom l]
      constructor
      · rintro (hl₁ | ⟨i, his, hli⟩)
        · exact ⟨a, Finset.mem_insert_self a s, by simpa [g] using hl₁⟩
        · have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
          exact ⟨i, Finset.mem_insert_of_mem his, by simpa [g, hia] using hli⟩
      · rintro ⟨i, hi, hli⟩
        rcases Finset.mem_insert.mp hi with hi' | his
        · exact Or.inl (by simpa [g, hi'] using hli)
        · have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
          exact Or.inr ⟨i, his, by simpa [g, hia] using hli⟩
    · intro i hi l hli
      rcases Finset.mem_insert.mp hi with hi' | his
      · simp only [g, hi', ↓reduceIte] at hli ⊢
        exact Finmap.lookup_union_left hli
      · have hia : i ≠ a := fun h' ↦ ha (h' ▸ his)
        simp only [g, hia, ↓reduceIte] at hli ⊢
        have hl₂ : l ∈ h₂ := (hdom l).mpr ⟨i, his, hli⟩
        have hnl₁ : l ∉ h₁ := fun hl₁ ↦ hdisj₁₂ l hl₁ hl₂
        rw [Finmap.lookup_union_right hnl₁]
        exact hlu i his l hli

/-- Singleton iterated separating conjunction simplifies to the single predicate. -/
theorem bigSep_singleton {ι : Type*} (a : ι) (P : ι → HeapPred) (h : Heap) :
    bigSep ({a} : Finset ι) P h ↔ P a h := by
  classical
  have hsing : ({a} : Finset ι) = insert a ∅ := rfl
  rw [hsing, bigSep_insert (Finset.notMem_empty a)]
  refine (sepPred_congr (fun _ ↦ Iff.rfl) (bigSep_empty P) h).trans ?_
  exact sep_empPred (P a) h

/-- Congruence of `bigSep` under pointwise equivalence of predicates on `s`. -/
theorem bigSep_congr {ι : Type*} {s : Finset ι} {P Q : ι → HeapPred}
    (hPQ : ∀ i ∈ s, ∀ h, P i h ↔ Q i h) (h : Heap) :
    bigSep s P h ↔ bigSep s Q h := by
  constructor
  · rintro ⟨f, hP, hdisj, hdom, hlu⟩
    exact ⟨f, fun i hi ↦ (hPQ i hi (f i)).mp (hP i hi), hdisj, hdom, hlu⟩
  · rintro ⟨f, hQ, hdisj, hdom, hlu⟩
    exact ⟨f, fun i hi ↦ (hPQ i hi (f i)).mpr (hQ i hi), hdisj, hdom, hlu⟩

/-- Key characterization of `bigSep` when each component predicate fixes an exact domain `D i`:
`bigSep s P h` holds iff the domains `D i` are pairwise disjoint on `s` and `h.keys` equals their
union `s.biUnion D`. -/
theorem bigSep_iff_of_keys {ι : Type*} {s : Finset ι} {P : ι → HeapPred} {D : ι → Finset Loc}
    (hPD : ∀ i ∈ s, ∀ h : Heap, P i h ↔ h.keys = D i) (h : Heap) :
    bigSep s P h ↔ (s : Set ι).PairwiseDisjoint D ∧ h.keys = s.biUnion D := by
  constructor
  · rintro ⟨f, hP, hdisj, hdom, _⟩
    have hfk : ∀ i ∈ s, (f i).keys = D i := fun i hi ↦ (hPD i hi (f i)).mp (hP i hi)
    refine ⟨?_, ?_⟩
    · intro i hi j hj hij
      have hd := (heap_disjoint_iff_keys (f i) (f j)).mp (hdisj i hi j hj hij)
      simpa [hfk i hi, hfk j hj] using hd
    · ext l
      simp only [Finmap.mem_keys, Finset.mem_biUnion, hdom l]
      constructor
      · rintro ⟨i, hi, hli⟩
        exact ⟨i, hi, hfk i hi ▸ Finmap.mem_keys.mpr hli⟩
      · rintro ⟨i, hi, hli⟩
        exact ⟨i, hi, Finmap.mem_keys.mp (hfk i hi ▸ hli)⟩
  · rintro ⟨hpw, hkeys⟩
    refine ⟨fun i ↦ h.restrict (D i), ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hPD i hi, Heap.keys_restrict, hkeys, Finset.inter_eq_right]
      exact Finset.subset_biUnion_of_mem D hi
    · intro i hi j hj hij
      exact Heap.disjoint_restrict h (hpw hi hj hij)
    · intro l
      constructor
      · intro hl
        have hlk : l ∈ s.biUnion D := hkeys ▸ Finmap.mem_keys.mpr hl
        rcases Finset.mem_biUnion.mp hlk with ⟨i, hi, hli⟩
        exact ⟨i, hi, (Heap.mem_restrict h (D i) l).mpr ⟨hli, hl⟩⟩
      · rintro ⟨i, _, hli⟩
        exact ((Heap.mem_restrict h (D i) l).mp hli).2
    · intro i _ l hli
      have hld : l ∈ D i := ((Heap.mem_restrict h (D i) l).mp hli).1
      simp [Heap.lookup_restrict, hld]

/-- Iterated separating conjunction of existential points-to assertions over `S : Finset Loc`
characterizes heaps with exact domain `S`. -/
theorem bigSep_pointsToAny_iff_keys (S : Finset Loc) (h : Heap) :
    bigSep S pointsToAnyPred h ↔ h.keys = S := by
  have hchar : ∀ l ∈ S, ∀ h' : Heap, pointsToAnyPred l h' ↔ h'.keys = ({l} : Finset Loc) :=
    fun l _ h' ↦ pointsToAnyPred_iff_keys l h'
  rw [bigSep_iff_of_keys hchar h]
  have hpw : (S : Set Loc).PairwiseDisjoint (fun l : Loc ↦ ({l} : Finset Loc)) := by
    intro a _ b _ hab
    exact Finset.disjoint_singleton.mpr hab
  have hbi : S.biUnion (fun l : Loc ↦ ({l} : Finset Loc)) = S := by
    ext l
    simp
  simp [hpw, hbi]

/-- Syntactic iterated separating conjunction over a list of `Spatial` assertions. -/
def Spatial.bigSepList {Reg : Type u} {Reg' : Type v} {ArrID : Type w} :
    List (Spatial Reg Reg' ArrID) → Spatial Reg Reg' ArrID
  | [] => .emp
  | σ :: σs => .sep σ (Spatial.bigSepList σs)

/-- Syntactic iterated separating conjunction over `Fin U`. -/
def Spatial.bigSepFin {Reg : Type u} {Reg' : Type v} {ArrID : Type w} {U : ℕ}
    (f : Fin U → Spatial Reg Reg' ArrID) : Spatial Reg Reg' ArrID :=
  Spatial.bigSepList (List.ofFn f)

/-- Empty syntactic iterated separating conjunction simplifies to `Spatial.emp`. -/
theorem Spatial.bigSepFin_zero {Reg : Type u} {Reg' : Type v} {ArrID : Type w}
    (f : Fin 0 → Spatial Reg Reg' ArrID) :
    Spatial.bigSepFin f = .emp := by
  simp [Spatial.bigSepFin, Spatial.bigSepList]

/-- Inductive step of syntactic iterated separating conjunction on `Fin (U + 1)`. -/
theorem Spatial.bigSepFin_succ {Reg : Type u} {Reg' : Type v} {ArrID : Type w} {U : ℕ}
    (f : Fin (U + 1) → Spatial Reg Reg' ArrID) :
    Spatial.bigSepFin f = .sep (f 0) (Spatial.bigSepFin fun i ↦ f i.succ) := by
  simp [Spatial.bigSepFin, Spatial.bigSepList, List.ofFn_succ]

/-- Characterization of `bigSep` in terms of disjoint witness heaplets. -/
theorem bigSep_iff {ι : Type*} (s : Finset ι) (P : ι → HeapPred) (h : Heap) :
    bigSep s P h ↔
      ∃ f : ι → Heap,
        (∀ i ∈ s, P i (f i)) ∧
        (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Disjoint (f j)) ∧
        (∀ l : Loc, l ∈ h ↔ ∃ i ∈ s, l ∈ f i) ∧
        (∀ i ∈ s, ∀ l : Loc, l ∈ f i → h.lookup l = (f i).lookup l) := Iff.rfl

end Papers.arxiv_2607_07126
