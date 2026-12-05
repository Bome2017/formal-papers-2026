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

import Mathlib.Init

/-!
# Canonical-min Data Structures and Explicit Substitutions

Formalizes the data structures of Canonical-min from Section 3 (`\label{Data}`, `main.tex:142-323`)
and Section 5 (`main.tex:463-469`) of Chase Norman and Jeremy Avigad, *Implementing Dependent Type
Theory Inhabitation and Unification* (`arXiv:2603.01463`).

## Main definitions

- `Papers.arxiv_2603_01463.Var`: head variable identified by block ID and index within the block.
- `Papers.arxiv_2603_01463.TypeMVar`, `Papers.arxiv_2603_01463.MVar`: mutually inductive
  dependent type metavariables and term metavariables.
- `Papers.arxiv_2603_01463.Assignment`: de Bruijn head index and argument metavariable spine.
- `Papers.arxiv_2603_01463.Block`, `Papers.arxiv_2603_01463.Terms`,
  `Papers.arxiv_2603_01463.Types`: explicit substitution blocks and shared-ES term/type arrays.
- `Papers.arxiv_2603_01463.Term`, `Papers.arxiv_2603_01463.Typ`,
  `Papers.arxiv_2603_01463.WHNF`: terms, types, and weak head normal forms.
- `Papers.arxiv_2603_01463.Env`, `Papers.arxiv_2603_01463.Env.Extends`: assignment environments
  and the monotonic extension partial order.
- `Papers.arxiv_2603_01463.Block.BlockIdsLt`, `Papers.arxiv_2603_01463.Block.renameVar`:
  freshness bounds and block-ID renaming for α-invariance.
- `Papers.arxiv_2603_01463.SyntaxTree`, `Papers.arxiv_2603_01463.Env.Realizes`,
  `Papers.arxiv_2603_01463.Env.TreeEq`: metavariable-ID-independent syntax trees and bisimulation.
- `Papers.arxiv_2603_01463.compressLctx`, `Papers.arxiv_2603_01463.compressIndex`:
  empty-block compression from Section 5.1 (`main.tex:528-535`).
-/

public section

namespace Papers.arxiv_2603_01463

/-- A variable uniquely identified by its block identifier and position within that block
(`main.tex:243-245`). -/
@[ext]
structure Var where
  /-- Identifier of the variable block containing this variable. -/
  blockId : Nat
  /-- Index of this variable inside its block. -/
  index : Nat
  deriving DecidableEq, Repr, Inhabited

mutual
  /-- A de Bruijn indexed dependent function type metavariable storing input types, an output term
  metavariable, and preferred binding names (`main.tex:302-305`). -/
  inductive TypeMVar where
    /-- Construct a `TypeMVar` from input types, output metavariable, and preferred names. -/
    | mk (inputs : Array TypeMVar) (output : MVar) (preferredNames : Array String)

  /-- A term metavariable carrying a slot identifier, local context of enclosing `TypeMVar` blocks,
  and preferred binding names (`main.tex:465-468`). -/
  inductive MVar where
    /-- Construct an `MVar` from its identifier, local context, and preferred names. -/
    | mk (id : Nat) (lctx : List TypeMVar) (preferredNames : Array String)
end

/-- Input dependent types of a `TypeMVar`. -/
@[expose] def TypeMVar.inputs : TypeMVar → Array TypeMVar
  | .mk inputs _ _ => inputs

/-- Output term metavariable of a `TypeMVar`. -/
@[expose] def TypeMVar.output : TypeMVar → MVar
  | .mk _ output _ => output

/-- Preferred binding names of a `TypeMVar`. -/
@[expose] def TypeMVar.preferredNames : TypeMVar → Array String
  | .mk _ _ names => names

/-- Slot identifier of an `MVar` in the assignment array. -/
@[expose] def MVar.id : MVar → Nat
  | .mk id _ _ => id

/-- Local context of enclosing `TypeMVar` blocks for an `MVar`. -/
@[expose] def MVar.lctx : MVar → List TypeMVar
  | .mk _ lctx _ => lctx

/-- Preferred binding names of an `MVar`. -/
@[expose] def MVar.preferredNames : MVar → Array String
  | .mk _ _ names => names

instance : Inhabited MVar := ⟨.mk 0 [] #[]⟩
instance : Inhabited TypeMVar := ⟨.mk #[] default #[]⟩

@[ext]
theorem TypeMVar.ext {t₁ t₂ : TypeMVar}
    (h1 : t₁.inputs = t₂.inputs) (h2 : t₁.output = t₂.output)
    (h3 : t₁.preferredNames = t₂.preferredNames) : t₁ = t₂ := by
  cases t₁; cases t₂
  simp only [TypeMVar.inputs, TypeMVar.output, TypeMVar.preferredNames] at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

@[ext]
theorem MVar.ext {m₁ m₂ : MVar}
    (h1 : m₁.id = m₂.id) (h2 : m₁.lctx = m₂.lctx)
    (h3 : m₁.preferredNames = m₂.preferredNames) : m₁ = m₂ := by
  cases m₁; cases m₂
  simp only [MVar.id, MVar.lctx, MVar.preferredNames] at h1 h2 h3
  subst h1; subst h2; subst h3; rfl

/-- An assignment to a metavariable, giving the head's de Bruijn block index, position within that
block, and spine of argument metavariables (`main.tex:171-174`). -/
@[ext]
structure Assignment where
  /-- Position of the head's block in the explicit substitution. -/
  debruijn : Nat
  /-- Position of the head inside its block. -/
  index : Nat
  /-- Argument metavariables applied to the head. -/
  args : Array MVar
  deriving Inhabited

mutual
  /-- A block in an explicit substitution: either a block of fresh variables (with block ID and
  optional types) or a block of terms (`main.tex:202-204`). -/
  inductive Block where
    /-- A variable block with unique `blockId` and optional argument types. -/
    | vars (blockId : Nat) (types : Option Types)
    /-- A block of argument terms sharing an explicit substitution. -/
    | terms (ts : Terms)

  /-- An array of terms sharing a single explicit substitution (`main.tex:220-222`). -/
  inductive Terms where
    /-- Construct `Terms` from an array of metavariables and a shared explicit substitution. -/
    | mk (mvars : Array MVar) (es : List Block)

  /-- An array of types sharing a single explicit substitution (`main.tex:288-290`). -/
  inductive Types where
    /-- Construct `Types` from an array of type metavariables and a shared explicit substitution. -/
    | mk (mvars : Array TypeMVar) (es : List Block)
end

/-- The array of metavariables in a `Terms` block. -/
@[expose] def Terms.mvars : Terms → Array MVar
  | .mk mvars _ => mvars

/-- The shared explicit substitution of a `Terms` block. -/
@[expose] def Terms.es : Terms → List Block
  | .mk _ es => es

/-- The array of type metavariables in a `Types` block. -/
@[expose] def Types.mvars : Types → Array TypeMVar
  | .mk mvars _ => mvars

/-- The shared explicit substitution of a `Types` block. -/
@[expose] def Types.es : Types → List Block
  | .mk _ es => es

instance : Inhabited Terms := ⟨.mk #[] []⟩
instance : Inhabited Types := ⟨.mk #[] []⟩
instance : Inhabited Block := ⟨.vars 0 none⟩

@[ext]
theorem Terms.ext {a b : Terms} (h1 : a.mvars = b.mvars) (h2 : a.es = b.es) : a = b := by
  cases a; cases b
  simp only [Terms.mvars, Terms.es] at h1 h2
  subst h1; subst h2; rfl

@[ext]
theorem Types.ext {a b : Types} (h1 : a.mvars = b.mvars) (h2 : a.es = b.es) : a = b := by
  cases a; cases b
  simp only [Types.mvars, Types.es] at h1 h2
  subst h1; subst h2; rfl

/-- Number of terms in a `Terms` block (`main.tex:224`). -/
@[expose] def Terms.size (ts : Terms) : Nat := ts.mvars.size

/-- Number of types in a `Types` block (`main.tex:297`). -/
@[expose] def Types.size (ts : Types) : Nat := ts.mvars.size

/-- A term paired with its explicit substitution (`main.tex:193-195`). -/
@[ext]
structure Term where
  /-- Metavariable representing the body of the term. -/
  mvar : MVar
  /-- Explicit substitution mapping de Bruijn indices to blocks. -/
  es : List Block
  deriving Inhabited

/-- A type paired with its explicit substitution (`main.tex:279-281`). -/
@[ext]
structure Typ where
  /-- Type metavariable representing the dependent function type. -/
  mvar : TypeMVar
  /-- Explicit substitution mapping de Bruijn indices to blocks. -/
  es : List Block
  deriving Inhabited

/-- A term in weak head normal form: head variable, optional head type, and argument spine
(`main.tex:233-236`). -/
@[ext]
structure WHNF where
  /-- Head variable symbol. -/
  head : Var
  /-- Optional type of the head variable. -/
  type : Option Typ
  /-- Spine of argument terms applied to `head`. -/
  args : Terms
  deriving Inhabited

/-- Safe lookup of the `i`-th term in `ts`, pairing `ts.mvars[i]` with `ts.es` (`main.tex:218`). -/
@[expose] def Terms.get? (ts : Terms) (i : Nat) : Option Term :=
  (ts.mvars[i]?).map fun m ↦ { mvar := m, es := ts.es }

/-- Safe lookup of the `i`-th type in `ts`, pairing `ts.mvars[i]` with `ts.es` (`main.tex:272`). -/
@[expose] def Types.get? (ts : Types) (i : Nat) : Option Typ :=
  (ts.mvars[i]?).map fun m ↦ { mvar := m, es := ts.es }

theorem Terms.get?_eq_some_iff {ts : Terms} {i : Nat} {t : Term} :
    ts.get? i = some t ↔ ∃ m, ts.mvars[i]? = some m ∧ t = { mvar := m, es := ts.es } := by
  simp only [Terms.get?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem Types.get?_eq_some_iff {ts : Types} {i : Nat} {ty : Typ} :
    ts.get? i = some ty ↔ ∃ m, ts.mvars[i]? = some m ∧ ty = { mvar := m, es := ts.es } := by
  simp only [Types.get?, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem Terms.get?_isSome_iff {ts : Terms} {i : Nat} :
    (ts.get? i).isSome ↔ i < ts.size := by
  simp only [Terms.get?, Terms.size, Option.isSome_map]
  constructor
  · intro h
    cases hget : ts.mvars[i]? with
    | none => simp [hget] at h
    | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
  · intro hi
    simp [Array.getElem?_eq_getElem hi]

theorem Types.get?_isSome_iff {ts : Types} {i : Nat} :
    (ts.get? i).isSome ↔ i < ts.size := by
  simp only [Types.get?, Types.size, Option.isSome_map]
  constructor
  · intro h
    cases hget : ts.mvars[i]? with
    | none => simp [hget] at h
    | some _ => exact (Array.getElem?_eq_some_iff.mp hget).1
  · intro hi
    simp [Array.getElem?_eq_getElem hi]

/-- Input types of `ty` instantiated with argument block `args` at de Bruijn index 0
(`main.tex:311-312`). -/
@[expose] def Typ.inputs (ty : Typ) (args : Block) : Types :=
  .mk ty.mvar.inputs (args :: ty.es)

/-- Output term of `ty`, represented as a lambda term sharing `ty.es` (`main.tex:318-319`). -/
@[expose] def Typ.output (ty : Typ) : Term :=
  { mvar := ty.mvar.output, es := ty.es }

@[simp]
theorem Typ.inputs_size (ty : Typ) (args : Block) :
    (ty.inputs args).size = ty.mvar.inputs.size := rfl

@[simp]
theorem Typ.inputs_es (ty : Typ) (args : Block) :
    (ty.inputs args).es = args :: ty.es := rfl

theorem Typ.inputs_get? (ty : Typ) (args : Block) (i : Nat) :
    (ty.inputs args).get? i = (ty.mvar.inputs[i]?).map fun m ↦ { mvar := m, es := args :: ty.es } :=
  rfl

@[simp]
theorem Typ.output_mvar (ty : Typ) : ty.output.mvar = ty.mvar.output := rfl

@[simp]
theorem Typ.output_es (ty : Typ) : ty.output.es = ty.es := rfl

/-! ### Assignment Environments and Monotonic Extension -/

/-- The assignment environment mapping metavariable slot IDs to optional assignments
(`main.tex:332`). -/
public abbrev Env := Array (Option Assignment)

/-- Look up the assignment at raw slot index `i` in environment `ρ`. -/
@[expose] def Env.lookupId (ρ : Env) (i : Nat) : Option Assignment :=
  (ρ[i]?).join

/-- Look up the assignment of metavariable `m` in environment `ρ`. -/
@[expose] def Env.lookup (ρ : Env) (m : MVar) : Option Assignment :=
  Env.lookupId ρ m.id

theorem Env.lookup_eq_lookupId (ρ : Env) (m : MVar) :
    Env.lookup ρ m = Env.lookupId ρ m.id := rfl

theorem Env.lookupId_of_getElem? {ρ : Env} {i : Nat} {opt : Option Assignment}
    (h : ρ[i]? = some opt) : Env.lookupId ρ i = opt := by
  simp only [Env.lookupId, h, Option.join_some]

theorem Env.lookupId_eq_none_of_ge {ρ : Env} {i : Nat} (h : ρ.size ≤ i) :
    Env.lookupId ρ i = none := by
  simp only [Env.lookupId, Array.getElem?_eq_none h, Option.join_none]

theorem Env.lookupId_append_left {ρ₁ ρ₂ : Env} {i : Nat} (h : i < ρ₁.size) :
    Env.lookupId (ρ₁ ++ ρ₂) i = Env.lookupId ρ₁ i := by
  simp only [Env.lookupId, Array.getElem?_append_left h]

theorem Env.lookupId_append_right {ρ₁ ρ₂ : Env} {i : Nat} (h : ρ₁.size ≤ i) :
    Env.lookupId (ρ₁ ++ ρ₂) i = Env.lookupId ρ₂ (i - ρ₁.size) := by
  simp only [Env.lookupId, Array.getElem?_append_right h]

theorem Env.lookupId_replicate_none (k i : Nat) :
    Env.lookupId (Array.replicate k none) i = none := by
  by_cases hi : i < k
  · exact Env.lookupId_of_getElem? (by simp [hi])
  · exact Env.lookupId_eq_none_of_ge (by simp; omega)

theorem Env.lookupId_eq_some_iff {ρ : Env} {i : Nat} {a : Assignment} :
    Env.lookupId ρ i = some a ↔ ρ[i]? = some (some a) := by
  simp only [Env.lookupId]
  cases h : ρ[i]? with
  | none => simp
  | some opt => cases opt <;> simp

theorem Env.lookup_eq_some_iff {ρ : Env} {m : MVar} {a : Assignment} :
    Env.lookup ρ m = some a ↔ ρ[m.id]? = some (some a) :=
  Env.lookupId_eq_some_iff

/-- Environment `ρ'` extends `ρ` if every metavariable assigned in `ρ` keeps the same assignment
in `ρ'`. -/
def Env.Extends (ρ ρ' : Env) : Prop :=
  ∀ i a, Env.lookupId ρ i = some a → Env.lookupId ρ' i = some a

theorem Env.Extends.refl (ρ : Env) : Env.Extends ρ ρ := fun _ _ h ↦ h

theorem Env.Extends.trans {ρ₁ ρ₂ ρ₃ : Env} (h12 : Env.Extends ρ₁ ρ₂)
    (h23 : Env.Extends ρ₂ ρ₃) : Env.Extends ρ₁ ρ₃ :=
  fun i a h ↦ h23 i a (h12 i a h)

theorem Env.Extends.lookup {ρ ρ' : Env} (h : Env.Extends ρ ρ') {m : MVar} {a : Assignment}
    (hm : Env.lookup ρ m = some a) : Env.lookup ρ' m = some a :=
  h m.id a hm

theorem Env.Extends.lookup_eq_of_isSome {ρ ρ' : Env} (h : Env.Extends ρ ρ') {m : MVar}
    (h1 : (Env.lookup ρ m).isSome) : Env.lookup ρ m = Env.lookup ρ' m := by
  cases hm : Env.lookup ρ m with
  | none =>
    rw [hm] at h1
    cases h1
  | some a => exact (h.lookup hm).symm

theorem Env.lookupId_setIfInBounds_self {ρ : Env} {i : Nat} (hi : i < ρ.size)
    (v : Option Assignment) :
    Env.lookupId (ρ.setIfInBounds i v) i = v := by
  simp only [Env.lookupId, Array.getElem?_setIfInBounds, hi, ↓reduceIte, Option.join_some]

theorem Env.lookupId_setIfInBounds_ne {ρ : Env} {i j : Nat} (hne : j ≠ i)
    (v : Option Assignment) :
    Env.lookupId (ρ.setIfInBounds i v) j = Env.lookupId ρ j := by
  simp only [Env.lookupId, Array.getElem?_setIfInBounds, Ne.symm hne, ↓reduceIte]

theorem Env.extends_setIfInBounds_of_none {ρ : Env} {i : Nat} {a : Assignment}
    (hnone : Env.lookupId ρ i = none) :
    Env.Extends ρ (ρ.setIfInBounds i (some a)) := by
  intro j b hj
  by_cases hji : j = i
  · subst hji
    rw [hnone] at hj
    cases hj
  · rw [Env.lookupId_setIfInBounds_ne hji]
    exact hj

theorem Env.extends_append_replicate_none (ρ : Env) (k : Nat) :
    Env.Extends ρ (ρ ++ Array.replicate k none) := by
  intro i a hi
  have hi' : ρ[i]? = some (some a) := Env.lookupId_eq_some_iff.mp hi
  have hlt : i < ρ.size := (Array.getElem?_eq_some_iff.mp hi').1
  rw [Env.lookupId_eq_some_iff, Array.getElem?_append_left hlt]
  exact hi'

/-! ### Block-ID Freshness Bounds and Renaming -/

mutual
  /-- All `Block.vars` identifiers occurring anywhere in `b` are strictly less than `n`. -/
  def Block.BlockIdsLt (n : Nat) : Block → Prop
    | .vars bid none => bid < n
    | .vars bid (some ts) => bid < n ∧ ts.BlockIdsLt n
    | .terms ts => ts.BlockIdsLt n

  /-- All `Block.vars` identifiers occurring anywhere in `es` are strictly less than `n`. -/
  def BlockList.BlockIdsLt (n : Nat) : List Block → Prop
    | [] => True
    | b :: bs => b.BlockIdsLt n ∧ BlockList.BlockIdsLt n bs

  /-- All `Block.vars` identifiers occurring in `ts.es` are strictly less than `n`. -/
  def Terms.BlockIdsLt (n : Nat) : Terms → Prop
    | .mk _ es => BlockList.BlockIdsLt n es

  /-- All `Block.vars` identifiers occurring in `ts.es` are strictly less than `n`. -/
  def Types.BlockIdsLt (n : Nat) : Types → Prop
    | .mk _ es => BlockList.BlockIdsLt n es
end

/-- All `Block.vars` identifiers occurring in `t.es` are strictly less than `n`. -/
@[expose] def Term.BlockIdsLt (n : Nat) (t : Term) : Prop := BlockList.BlockIdsLt n t.es

/-- All `Block.vars` identifiers occurring in `ty.es` are strictly less than `n`. -/
@[expose] def Typ.BlockIdsLt (n : Nat) (ty : Typ) : Prop := BlockList.BlockIdsLt n ty.es

/-- All `Block.vars` identifiers occurring in `w` (head, optional type, and args) are `< n`. -/
structure WHNF.BlockIdsLt (n : Nat) (w : WHNF) : Prop where
  /-- Head block ID is `< n`. -/
  head_lt : w.head.blockId < n
  /-- Optional head type block IDs are `< n`. -/
  type_lt : ∀ ty, w.type = some ty → ty.BlockIdsLt n
  /-- Argument spine block IDs are `< n`. -/
  args_lt : w.args.BlockIdsLt n

@[simp] theorem Block.blockIdsLt_vars_none (n bid : Nat) :
    Block.BlockIdsLt n (.vars bid none) ↔ bid < n := Iff.rfl

@[simp] theorem Block.blockIdsLt_terms (n : Nat) (ts : Terms) :
    Block.BlockIdsLt n (.terms ts) ↔ ts.BlockIdsLt n := Iff.rfl

@[simp] theorem Terms.blockIdsLt_mk (n : Nat) (mvars : Array MVar) (es : List Block) :
    Terms.BlockIdsLt n (.mk mvars es) ↔ BlockList.BlockIdsLt n es := Iff.rfl

@[simp] theorem Types.blockIdsLt_mk (n : Nat) (mvars : Array TypeMVar) (es : List Block) :
    Types.BlockIdsLt n (.mk mvars es) ↔ BlockList.BlockIdsLt n es := Iff.rfl

theorem Block.blockIdsLt_vars_some_iff (n bid : Nat) (ts : Types) :
    Block.BlockIdsLt n (.vars bid (some ts)) ↔ bid < n ∧ ts.BlockIdsLt n := Iff.rfl

theorem BlockList.blockIdsLt_cons_iff (n : Nat) (b : Block) (bs : List Block) :
    BlockList.BlockIdsLt n (b :: bs) ↔ b.BlockIdsLt n ∧ BlockList.BlockIdsLt n bs := Iff.rfl

@[simp] theorem BlockList.blockIdsLt_nil (n : Nat) :
    BlockList.BlockIdsLt n [] := trivial

mutual
  theorem Block.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) :
      ∀ {b : Block}, Block.BlockIdsLt m b → Block.BlockIdsLt n b
    | .vars _ none, h => Nat.lt_of_lt_of_le h hmn
    | .vars _ (some _), ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hmn, Types.BlockIdsLt.mono hmn h2⟩
    | .terms _, h => Terms.BlockIdsLt.mono hmn h

  theorem BlockList.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) :
      ∀ {es : List Block}, BlockList.BlockIdsLt m es → BlockList.BlockIdsLt n es
    | [], _ => trivial
    | _ :: _, ⟨h1, h2⟩ => ⟨Block.BlockIdsLt.mono hmn h1, BlockList.BlockIdsLt.mono hmn h2⟩

  theorem Terms.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) :
      ∀ {ts : Terms}, Terms.BlockIdsLt m ts → Terms.BlockIdsLt n ts
    | .mk _ _, h => BlockList.BlockIdsLt.mono hmn h

  theorem Types.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) :
      ∀ {ts : Types}, Types.BlockIdsLt m ts → Types.BlockIdsLt n ts
    | .mk _ _, h => BlockList.BlockIdsLt.mono hmn h
end

theorem Term.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) {t : Term} (h : t.BlockIdsLt m) :
    t.BlockIdsLt n :=
  BlockList.BlockIdsLt.mono hmn h

theorem Typ.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) {ty : Typ} (h : ty.BlockIdsLt m) :
    ty.BlockIdsLt n :=
  BlockList.BlockIdsLt.mono hmn h

theorem WHNF.BlockIdsLt.mono {m n : Nat} (hmn : m ≤ n) {w : WHNF} (h : w.BlockIdsLt m) :
    w.BlockIdsLt n :=
  ⟨Nat.lt_of_lt_of_le h.head_lt hmn, fun ty hty ↦ (h.type_lt ty hty).mono hmn, h.args_lt.mono hmn⟩

theorem BlockList.BlockIdsLt.getElem? {n : Nat} :
    ∀ {es : List Block} {i : Nat} {b : Block},
      BlockList.BlockIdsLt n es → es[i]? = some b → b.BlockIdsLt n
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, ⟨h1, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact h1
  | _ :: _, i + 1, _, ⟨_, h2⟩, h => BlockList.BlockIdsLt.getElem? h2 h

theorem Terms.BlockIdsLt.get? {n : Nat} {ts : Terms} {i : Nat} {t : Term}
    (hts : ts.BlockIdsLt n) (ht : ts.get? i = some t) : t.BlockIdsLt n := by
  cases ts with
  | mk mvars es =>
    rw [Terms.get?_eq_some_iff] at ht
    rcases ht with ⟨m, _, rfl⟩
    exact hts

theorem Types.BlockIdsLt.get? {n : Nat} {ts : Types} {i : Nat} {ty : Typ}
    (hts : ts.BlockIdsLt n) (hty : ts.get? i = some ty) : ty.BlockIdsLt n := by
  cases ts with
  | mk mvars es =>
    rw [Types.get?_eq_some_iff] at hty
    rcases hty with ⟨m, _, rfl⟩
    exact hts

theorem Typ.BlockIdsLt.inputs {n : Nat} {ty : Typ} {args : Block}
    (hty : ty.BlockIdsLt n) (hargs : args.BlockIdsLt n) :
    (ty.inputs args).BlockIdsLt n :=
  ⟨hargs, hty⟩

theorem Typ.BlockIdsLt.output {n : Nat} {ty : Typ} (hty : ty.BlockIdsLt n) :
    ty.output.BlockIdsLt n := hty

theorem Block.freshVars_blockIdsLt {n : Nat} {ty : Option Typ}
    (hty : ∀ t, ty = some t → t.BlockIdsLt n) :
    (Block.vars n (ty >>= (·.inputs (.vars n none)))).BlockIdsLt (n + 1) := by
  cases ty with
  | none => exact Nat.lt_succ_self n
  | some t =>
    refine ⟨Nat.lt_succ_self n, ?_⟩
    exact ⟨Nat.lt_succ_self n, (hty t rfl).mono (Nat.le_succ n)⟩

/-- Rename block identifiers in a `Var`. -/
@[expose] def Var.renameVar (f : Nat → Nat) (v : Var) : Var :=
  { blockId := f v.blockId, index := v.index }

mutual
  /-- Rename all `Block.vars` identifiers inside a `Block` by `f`. -/
  def Block.renameVar (f : Nat → Nat) : Block → Block
    | .vars bid none => .vars (f bid) none
    | .vars bid (some ts) => .vars (f bid) (some (ts.renameVar f))
    | .terms ts => .terms (ts.renameVar f)

  /-- Rename all `Block.vars` identifiers inside a list of blocks by `f`. -/
  def BlockList.renameVar (f : Nat → Nat) : List Block → List Block
    | [] => []
    | b :: bs => b.renameVar f :: BlockList.renameVar f bs

  /-- Rename all `Block.vars` identifiers inside `Terms` by `f`. -/
  def Terms.renameVar (f : Nat → Nat) : Terms → Terms
    | .mk mvars es => .mk mvars (BlockList.renameVar f es)

  /-- Rename all `Block.vars` identifiers inside `Types` by `f`. -/
  def Types.renameVar (f : Nat → Nat) : Types → Types
    | .mk mvars es => .mk mvars (BlockList.renameVar f es)
end

@[simp] theorem Block.renameVar_vars_none (f : Nat → Nat) (bid : Nat) :
    Block.renameVar f (.vars bid none) = .vars (f bid) none := by rfl

@[simp] theorem Block.renameVar_vars_some (f : Nat → Nat) (bid : Nat) (ts : Types) :
    Block.renameVar f (.vars bid (some ts)) = .vars (f bid) (some (ts.renameVar f)) := by rfl

@[simp] theorem Block.renameVar_terms (f : Nat → Nat) (ts : Terms) :
    Block.renameVar f (.terms ts) = .terms (ts.renameVar f) := by rfl

@[simp] theorem BlockList.renameVar_nil (f : Nat → Nat) :
    BlockList.renameVar f [] = [] := by rfl

@[simp] theorem BlockList.renameVar_cons (f : Nat → Nat) (b : Block) (bs : List Block) :
    BlockList.renameVar f (b :: bs) = b.renameVar f :: BlockList.renameVar f bs := by rfl

@[simp] theorem Terms.renameVar_mk (f : Nat → Nat) (mvars : Array MVar) (es : List Block) :
    Terms.renameVar f (.mk mvars es) = .mk mvars (BlockList.renameVar f es) := by rfl

@[simp] theorem Types.renameVar_mk (f : Nat → Nat) (mvars : Array TypeMVar) (es : List Block) :
    Types.renameVar f (.mk mvars es) = .mk mvars (BlockList.renameVar f es) := by rfl

/-- Rename all `Block.vars` identifiers inside a `Term` by `f`. -/
@[expose] def Term.renameVar (f : Nat → Nat) (t : Term) : Term :=
  { mvar := t.mvar, es := BlockList.renameVar f t.es }

theorem Term.renameVar_mvar (f : Nat → Nat) (t : Term) :
    (t.renameVar f).mvar = t.mvar := rfl

theorem Term.renameVar_es (f : Nat → Nat) (t : Term) :
    (t.renameVar f).es = BlockList.renameVar f t.es := rfl

/-- Rename all `Block.vars` identifiers inside a `Typ` by `f`. -/
@[expose] def Typ.renameVar (f : Nat → Nat) (ty : Typ) : Typ :=
  { mvar := ty.mvar, es := BlockList.renameVar f ty.es }

theorem Typ.renameVar_mvar (f : Nat → Nat) (ty : Typ) :
    (ty.renameVar f).mvar = ty.mvar := rfl

theorem Typ.renameVar_es (f : Nat → Nat) (ty : Typ) :
    (ty.renameVar f).es = BlockList.renameVar f ty.es := rfl

/-- Rename all `Block.vars` identifiers inside a `WHNF` by `f`. -/
@[expose] def WHNF.renameVar (f : Nat → Nat) (w : WHNF) : WHNF :=
  { head := w.head.renameVar f
    type := w.type.map (Typ.renameVar f)
    args := w.args.renameVar f }

theorem WHNF.renameVar_head (f : Nat → Nat) (w : WHNF) :
    (w.renameVar f).head = w.head.renameVar f := rfl

theorem WHNF.renameVar_type (f : Nat → Nat) (w : WHNF) :
    (w.renameVar f).type = w.type.map (Typ.renameVar f) := rfl

theorem WHNF.renameVar_args (f : Nat → Nat) (w : WHNF) :
    (w.renameVar f).args = w.args.renameVar f := rfl

theorem WHNF.renameVar_mk (f : Nat → Nat) (h : Var) (ty : Option Typ) (args : Terms) :
    (WHNF.mk h ty args).renameVar f =
      WHNF.mk (h.renameVar f) (ty.map (Typ.renameVar f)) (args.renameVar f) := rfl

theorem Var.renameVar_mk (f : Nat → Nat) (bid idx : Nat) :
    (Var.mk bid idx).renameVar f = Var.mk (f bid) idx := rfl

@[simp]
theorem Terms.renameVar_size (f : Nat → Nat) (ts : Terms) :
    (ts.renameVar f).size = ts.size := by
  cases ts; rfl

@[simp]
theorem Types.renameVar_size (f : Nat → Nat) (ts : Types) :
    (ts.renameVar f).size = ts.size := by
  cases ts; rfl

theorem Terms.renameVar_get? (f : Nat → Nat) (ts : Terms) (i : Nat) :
    (ts.renameVar f).get? i = (ts.get? i).map (Term.renameVar f) := by
  cases ts with
  | mk mvars es =>
    simp only [Terms.renameVar, Terms.get?, Option.map_map]
    rfl

theorem Types.renameVar_get? (f : Nat → Nat) (ts : Types) (i : Nat) :
    (ts.renameVar f).get? i = (ts.get? i).map (Typ.renameVar f) := by
  cases ts with
  | mk mvars es =>
    simp only [Types.renameVar, Types.get?, Option.map_map]
    rfl

theorem BlockList.renameVar_getElem? (f : Nat → Nat) :
    ∀ (es : List Block) (i : Nat),
      (BlockList.renameVar f es)[i]? = (es[i]?).map (Block.renameVar f)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: bs, i + 1 => BlockList.renameVar_getElem? f bs i

theorem Typ.renameVar_inputs (f : Nat → Nat) (ty : Typ) (args : Block) :
    (ty.inputs args).renameVar f = (ty.renameVar f).inputs (args.renameVar f) := by
  simp only [Typ.inputs, Types.renameVar, BlockList.renameVar, Typ.renameVar]

theorem Typ.renameVar_output (f : Nat → Nat) (ty : Typ) :
    ty.output.renameVar f = (ty.renameVar f).output := rfl

mutual
  theorem Block.renameVar_eq_self {n : Nat} {f : Nat → Nat} (hf : ∀ k < n, f k = k) :
      ∀ {b : Block}, Block.BlockIdsLt n b → b.renameVar f = b
    | .vars bid none, h => by simp [Block.renameVar, hf bid h]
    | .vars bid (some ts), ⟨h1, h2⟩ => by
      simp [Block.renameVar, hf bid h1, Types.renameVar_eq_self hf h2]
    | .terms ts, h => by simp [Block.renameVar, Terms.renameVar_eq_self hf h]

  theorem BlockList.renameVar_eq_self {n : Nat} {f : Nat → Nat} (hf : ∀ k < n, f k = k) :
      ∀ {es : List Block}, BlockList.BlockIdsLt n es → BlockList.renameVar f es = es
    | [], _ => rfl
    | b :: bs, ⟨h1, h2⟩ => by
      simp [BlockList.renameVar, Block.renameVar_eq_self hf h1, BlockList.renameVar_eq_self hf h2]

  theorem Terms.renameVar_eq_self {n : Nat} {f : Nat → Nat} (hf : ∀ k < n, f k = k) :
      ∀ {ts : Terms}, Terms.BlockIdsLt n ts → ts.renameVar f = ts
    | .mk _ es, h => by simp [Terms.renameVar, BlockList.renameVar_eq_self hf h]

  theorem Types.renameVar_eq_self {n : Nat} {f : Nat → Nat} (hf : ∀ k < n, f k = k) :
      ∀ {ts : Types}, Types.BlockIdsLt n ts → ts.renameVar f = ts
    | .mk _ es, h => by simp [Types.renameVar, BlockList.renameVar_eq_self hf h]
end

theorem Term.renameVar_eq_self {n : Nat} {f : Nat → Nat} (hf : ∀ k < n, f k = k)
    {t : Term} (h : t.BlockIdsLt n) : t.renameVar f = t := by
  cases t with
  | mk m es =>
    simp [Term.renameVar, BlockList.renameVar_eq_self hf h]

theorem Typ.renameVar_eq_self {n : Nat} {f : Nat → Nat} (hf : ∀ k < n, f k = k)
    {ty : Typ} (h : ty.BlockIdsLt n) : ty.renameVar f = ty := by
  cases ty with
  | mk m es =>
    simp [Typ.renameVar, BlockList.renameVar_eq_self hf h]

/-! ### Metavariable Reachability, Acyclicity, Syntax Trees, and Bisimulation -/

/-- Metavariable `m` is reachable from `root` in environment `ρ`. -/
inductive MVar.Reachable (ρ : Env) (root : MVar) : MVar → Prop
  | refl : MVar.Reachable ρ root root
  | child {m c : MVar} {assn : Assignment}
      (hm : MVar.Reachable ρ root m)
      (hassn : Env.lookup ρ m = some assn)
      (hmem : c ∈ assn.args) :
      MVar.Reachable ρ root c

theorem MVar.Reachable.mono {ρ ρ' : Env} (h : Env.Extends ρ ρ') {root m : MVar}
    (hr : MVar.Reachable ρ root m) : MVar.Reachable ρ' root m := by
  induction hr with
  | refl => exact .refl
  | child _ hassn hmem ih => exact .child ih (h.lookup hassn) hmem

/-- Every metavariable reachable from `m` in `ρ` is assigned, forming a finite complete tree. -/
inductive MVar.AllAssigned (ρ : Env) : MVar → Prop
  | node {m : MVar} {assn : Assignment}
      (hassn : Env.lookup ρ m = some assn)
      (hargs : ∀ c ∈ assn.args, MVar.AllAssigned ρ c) :
      MVar.AllAssigned ρ m

theorem MVar.AllAssigned.mono {ρ ρ' : Env} (h : Env.Extends ρ ρ') {m : MVar}
    (ha : MVar.AllAssigned ρ m) : MVar.AllAssigned ρ' m := by
  induction ha with
  | node hassn _ ih => exact .node (h.lookup hassn) ih

theorem MVar.AllAssigned.isSome {ρ : Env} {m : MVar} (ha : MVar.AllAssigned ρ m) :
    (Env.lookup ρ m).isSome := by
  cases ha with
  | node hassn _ => rw [hassn]; rfl

theorem MVar.AllAssigned.of_reachable {ρ : Env} {root m : MVar}
    (ha : MVar.AllAssigned ρ root) (hr : MVar.Reachable ρ root m) :
    MVar.AllAssigned ρ m := by
  induction hr with
  | refl => exact ha
  | child _ hassn hmem ih =>
    cases ih with
    | node hassn' hargs =>
      rw [hassn] at hassn'
      cases hassn'
      exact hargs _ hmem

/-- A metavariable is either completely assigned in `ρ` or reachable from `root`. -/
@[expose] def MVar.ClosedOrReachable (ρ : Env) (root m : MVar) : Prop :=
  MVar.AllAssigned ρ m ∨ MVar.Reachable ρ root m

theorem MVar.ClosedOrReachable.mono {ρ ρ' : Env} (h : Env.Extends ρ ρ') {root m : MVar}
    (hc : MVar.ClosedOrReachable ρ root m) : MVar.ClosedOrReachable ρ' root m :=
  hc.imp (MVar.AllAssigned.mono h) (MVar.Reachable.mono h)

theorem MVar.ClosedOrReachable.child {ρ : Env} {root m c : MVar} {assn : Assignment}
    (hc : MVar.ClosedOrReachable ρ root m) (hassn : Env.lookup ρ m = some assn)
    (hmem : c ∈ assn.args) : MVar.ClosedOrReachable ρ root c := by
  rcases hc with ha | hr
  · cases ha with
    | node hassn' hargs =>
      rw [hassn] at hassn'
      cases hassn'
      exact Or.inl (hargs c hmem)
  · exact Or.inr (.child hr hassn hmem)

theorem MVar.ClosedOrReachable.reachable_of_none {ρ : Env} {root m : MVar}
    (hc : MVar.ClosedOrReachable ρ root m) (hnone : Env.lookup ρ m = none) :
    MVar.Reachable ρ root m := by
  rcases hc with ha | hr
  · have hsome := ha.isSome
    rw [hnone] at hsome
    cases hsome
  · exact hr

mutual
  /-- Every metavariable occurring anywhere inside `TypeMVar` satisfies `P`. -/
  def TypeMVar.AllMVars (P : MVar → Prop) : TypeMVar → Prop
    | .mk inputs output _ => TypeMVarArray.AllMVars P inputs.toList ∧ P output

  /-- Helper for `TypeMVar.AllMVars` over a list of `TypeMVar`s. -/
  def TypeMVarArray.AllMVars (P : MVar → Prop) : List TypeMVar → Prop
    | [] => True
    | t :: ts => t.AllMVars P ∧ TypeMVarArray.AllMVars P ts
end

theorem TypeMVar.allMVars_mk_iff (P : MVar → Prop) (inputs : Array TypeMVar) (output : MVar)
    (names : Array String) :
    TypeMVar.AllMVars P (.mk inputs output names) ↔
      TypeMVarArray.AllMVars P inputs.toList ∧ P output := Iff.rfl

@[simp] theorem TypeMVarArray.allMVars_nil (P : MVar → Prop) :
    TypeMVarArray.AllMVars P [] := trivial

theorem TypeMVarArray.allMVars_cons_iff (P : MVar → Prop) (t : TypeMVar) (ts : List TypeMVar) :
    TypeMVarArray.AllMVars P (t :: ts) ↔ t.AllMVars P ∧ TypeMVarArray.AllMVars P ts := Iff.rfl

theorem TypeMVarArray.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) :
    ∀ {ts : List TypeMVar}, TypeMVarArray.AllMVars P ts → TypeMVarArray.AllMVars Q ts
  | [], _ => trivial
  | .mk inputs output _ :: ts, ⟨⟨hi, ho⟩, hts⟩ =>
    ⟨⟨TypeMVarArray.AllMVars.mono h hi, h output ho⟩, TypeMVarArray.AllMVars.mono h hts⟩
termination_by ts => sizeOf ts
decreasing_by
  · cases inputs with
    | mk l =>
      simp only [List.cons.sizeOf_spec, TypeMVar.mk.sizeOf_spec, Array.mk.sizeOf_spec]
      omega
  · simp only [List.cons.sizeOf_spec]
    omega

theorem TypeMVar.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m)
    {t : TypeMVar} (ht : t.AllMVars P) : t.AllMVars Q := by
  cases t with
  | mk inputs output names =>
    exact ⟨TypeMVarArray.AllMVars.mono h ht.1, h output ht.2⟩

theorem TypeMVarArray.AllMVars.getElem? {P : MVar → Prop} :
    ∀ {ts : List TypeMVar} {i : Nat} {t : TypeMVar},
      TypeMVarArray.AllMVars P ts → ts[i]? = some t → t.AllMVars P
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, ⟨h1, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact h1
  | _ :: _, i + 1, _, ⟨_, h2⟩, h => TypeMVarArray.AllMVars.getElem? h2 h

mutual
  /-- Every metavariable occurring anywhere inside a `Block` satisfies `P`. -/
  def Block.AllMVars (P : MVar → Prop) : Block → Prop
    | .vars _ none => True
    | .vars _ (some ts) => ts.AllMVars P
    | .terms ts => ts.AllMVars P

  /-- Every metavariable occurring anywhere inside a list of blocks satisfies `P`. -/
  def BlockList.AllMVars (P : MVar → Prop) : List Block → Prop
    | [] => True
    | b :: bs => b.AllMVars P ∧ BlockList.AllMVars P bs

  /-- Every metavariable occurring in `Terms` satisfies `P`. -/
  def Terms.AllMVars (P : MVar → Prop) : Terms → Prop
    | .mk mvars es => (∀ m ∈ mvars, P m) ∧ BlockList.AllMVars P es

  /-- Every metavariable occurring in `Types` satisfies `P`. -/
  def Types.AllMVars (P : MVar → Prop) : Types → Prop
    | .mk mvars es => TypeMVarArray.AllMVars P mvars.toList ∧ BlockList.AllMVars P es
end

/-- Every metavariable occurring in a `Term` satisfies `P`. -/
structure Term.AllMVars (P : MVar → Prop) (t : Term) : Prop where
  /-- Head metavariable satisfies `P`. -/
  mvar_ok : P t.mvar
  /-- Explicit substitution satisfies `P`. -/
  es_ok : BlockList.AllMVars P t.es

/-- Every metavariable occurring in a `Typ` satisfies `P`. -/
structure Typ.AllMVars (P : MVar → Prop) (ty : Typ) : Prop where
  /-- Head type metavariable satisfies `P`. -/
  mvar_ok : ty.mvar.AllMVars P
  /-- Explicit substitution satisfies `P`. -/
  es_ok : BlockList.AllMVars P ty.es

/-- Every metavariable occurring in a `WHNF` satisfies `P`. -/
structure WHNF.AllMVars (P : MVar → Prop) (w : WHNF) : Prop where
  /-- Optional head type satisfies `P`. -/
  type_ok : ∀ ty, w.type = some ty → ty.AllMVars P
  /-- Argument spine satisfies `P`. -/
  args_ok : w.args.AllMVars P

@[simp] theorem Block.allMVars_vars_none (P : MVar → Prop) (bid : Nat) :
    Block.AllMVars P (.vars bid none) := trivial

@[simp] theorem Block.allMVars_vars_some (P : MVar → Prop) (bid : Nat) (ts : Types) :
    Block.AllMVars P (.vars bid (some ts)) ↔ ts.AllMVars P := Iff.rfl

@[simp] theorem Block.allMVars_terms (P : MVar → Prop) (ts : Terms) :
    Block.AllMVars P (.terms ts) ↔ ts.AllMVars P := Iff.rfl

@[simp] theorem BlockList.allMVars_nil (P : MVar → Prop) :
    BlockList.AllMVars P [] := trivial

theorem BlockList.allMVars_cons_iff (P : MVar → Prop) (b : Block) (bs : List Block) :
    BlockList.AllMVars P (b :: bs) ↔ b.AllMVars P ∧ BlockList.AllMVars P bs := Iff.rfl

theorem Terms.allMVars_mk_iff (P : MVar → Prop) (mvars : Array MVar) (es : List Block) :
    Terms.AllMVars P (.mk mvars es) ↔ (∀ m ∈ mvars, P m) ∧ BlockList.AllMVars P es := Iff.rfl

theorem Types.allMVars_mk_iff (P : MVar → Prop) (mvars : Array TypeMVar) (es : List Block) :
    Types.AllMVars P (.mk mvars es) ↔
      TypeMVarArray.AllMVars P mvars.toList ∧ BlockList.AllMVars P es := Iff.rfl

mutual
  theorem Block.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) :
      ∀ {b : Block}, Block.AllMVars P b → Block.AllMVars Q b
    | .vars _ none, _ => trivial
    | .vars _ (some _), ht => Types.AllMVars.mono h ht
    | .terms _, ht => Terms.AllMVars.mono h ht

  theorem BlockList.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) :
      ∀ {es : List Block}, BlockList.AllMVars P es → BlockList.AllMVars Q es
    | [], _ => trivial
    | _ :: _, ⟨h1, h2⟩ => ⟨Block.AllMVars.mono h h1, BlockList.AllMVars.mono h h2⟩

  theorem Terms.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) :
      ∀ {ts : Terms}, Terms.AllMVars P ts → Terms.AllMVars Q ts
    | .mk _ _, ⟨hm, he⟩ => ⟨fun m hmem ↦ h m (hm m hmem), BlockList.AllMVars.mono h he⟩

  theorem Types.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) :
      ∀ {ts : Types}, Types.AllMVars P ts → Types.AllMVars Q ts
    | .mk _ _, ⟨hm, he⟩ => ⟨TypeMVarArray.AllMVars.mono h hm, BlockList.AllMVars.mono h he⟩
end

theorem Term.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) {t : Term}
    (ht : t.AllMVars P) : t.AllMVars Q :=
  ⟨h t.mvar ht.mvar_ok, BlockList.AllMVars.mono h ht.es_ok⟩

theorem Typ.AllMVars.mono {P Q : MVar → Prop} (h : ∀ m, P m → Q m) {ty : Typ}
    (hty : ty.AllMVars P) : ty.AllMVars Q :=
  ⟨hty.mvar_ok.mono h, BlockList.AllMVars.mono h hty.es_ok⟩

theorem BlockList.AllMVars.getElem? {P : MVar → Prop} :
    ∀ {es : List Block} {i : Nat} {b : Block},
      BlockList.AllMVars P es → es[i]? = some b → b.AllMVars P
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, ⟨h1, _⟩, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact h1
  | _ :: _, i + 1, _, ⟨_, h2⟩, h => BlockList.AllMVars.getElem? h2 h

theorem Terms.AllMVars.get? {P : MVar → Prop} {ts : Terms} {i : Nat} {t : Term}
    (hts : ts.AllMVars P) (ht : ts.get? i = some t) : t.AllMVars P := by
  cases ts with
  | mk mvars es =>
    rw [Terms.get?_eq_some_iff] at ht
    rcases ht with ⟨m, hm, rfl⟩
    exact ⟨hts.1 m (Array.mem_of_getElem? hm), hts.2⟩

theorem Types.AllMVars.get? {P : MVar → Prop} {ts : Types} {i : Nat} {ty : Typ}
    (hts : ts.AllMVars P) (hty : ts.get? i = some ty) : ty.AllMVars P := by
  cases ts with
  | mk mvars es =>
    rw [Types.get?_eq_some_iff] at hty
    rcases hty with ⟨m, hm, rfl⟩
    simp only [Types.mvars] at hm
    have hmList : mvars.toList[i]? = some m := by simpa using hm
    exact ⟨TypeMVarArray.AllMVars.getElem? hts.1 hmList, hts.2⟩

theorem Typ.AllMVars.inputs {P : MVar → Prop} {ty : Typ} {args : Block}
    (hty : ty.AllMVars P) (hargs : args.AllMVars P) :
    (ty.inputs args).AllMVars P := by
  cases ty with
  | mk m es =>
    cases m with
    | mk inputs output names =>
      exact ⟨hty.mvar_ok.1, hargs, hty.es_ok⟩

theorem Typ.AllMVars.output {P : MVar → Prop} {ty : Typ} (hty : ty.AllMVars P) :
    ty.output.AllMVars P := by
  cases ty with
  | mk m es =>
    cases m with
    | mk inputs output names =>
      exact ⟨hty.mvar_ok.2, hty.es_ok⟩

/-! ### Finite Syntax Trees and Assignment Bisimulation -/

/-- A finite complete term syntax tree of `(debruijn, index)` head choices and argument subtrees,
independent of `MVar.id` allocation order. -/
inductive SyntaxTree where
  /-- A node applying head `(debruijn, index)` to child subtrees `args`. -/
  | node (debruijn index : Nat) (args : Array SyntaxTree)

mutual
  /-- Total number of nodes in a `SyntaxTree`. -/
  @[expose] def SyntaxTree.size : SyntaxTree → Nat
    | .node _ _ args => 1 + SyntaxTree.listSize args.toList

  /-- Sum of node counts over a list of syntax trees. -/
  @[expose] def SyntaxTree.listSize : List SyntaxTree → Nat
    | [] => 0
    | t :: ts => t.size + SyntaxTree.listSize ts
end

theorem SyntaxTree.size_pos (τ : SyntaxTree) : 0 < τ.size := by
  cases τ
  simp only [SyntaxTree.size]
  omega

/-- Number of candidate `(debruijn, index)` slots offered by a local context `lctx`. -/
@[expose] def lctxSlots (lctx : List TypeMVar) : Nat :=
  (lctx.map fun bt ↦ bt.inputs.size).sum

theorem lctxSlots_nil : lctxSlots [] = 0 := rfl

theorem lctxSlots_cons (bt : TypeMVar) (rest : List TypeMVar) :
    lctxSlots (bt :: rest) = bt.inputs.size + lctxSlots rest := rfl

mutual
  /-- Worst-case multiplicative branching factor along a finite `SyntaxTree` relative to `lctx`. -/
  @[expose] def SyntaxTree.entropyBound (lctx : List TypeMVar) : SyntaxTree → Nat
    | .node d idx args =>
      let here := max 1 (lctxSlots lctx)
      match lctx[d]? with
      | some bt =>
        match bt.inputs[idx]? with
        | some ht => here * SyntaxTree.listEntropyBound lctx ht.inputs.toList args.toList
        | none => here
      | none => here

  /-- Product of entropy bounds across child subtrees and their corresponding input types. -/
  @[expose] def SyntaxTree.listEntropyBound (lctx : List TypeMVar) :
      List TypeMVar → List SyntaxTree → Nat
    | [], _ => 1
    | _, [] => 1
    | inp :: inps, t :: ts =>
      t.entropyBound (inp :: lctx) * SyntaxTree.listEntropyBound lctx inps ts
end

mutual
  theorem SyntaxTree.entropyBound_pos (lctx : List TypeMVar) :
      ∀ (t : SyntaxTree), 0 < t.entropyBound lctx
    | .node d idx args => by
      simp only [SyntaxTree.entropyBound]
      have hhere : 0 < max 1 (lctxSlots lctx) :=
        Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)
      split
      · split
        · exact Nat.mul_pos hhere (SyntaxTree.listEntropyBound_pos lctx _ _)
        · exact hhere
      · exact hhere

  theorem SyntaxTree.listEntropyBound_pos (lctx : List TypeMVar) :
      ∀ (inps : List TypeMVar) (ts : List SyntaxTree),
        0 < SyntaxTree.listEntropyBound lctx inps ts
    | [], _ => by simp only [SyntaxTree.listEntropyBound]; exact Nat.zero_lt_one
    | _ :: _, [] => by simp only [SyntaxTree.listEntropyBound]; exact Nat.zero_lt_one
    | inp :: inps, t :: ts => by
      simp only [SyntaxTree.listEntropyBound]
      exact Nat.mul_pos (SyntaxTree.entropyBound_pos (inp :: lctx) t)
        (SyntaxTree.listEntropyBound_pos lctx inps ts)
end

/-- A syntax tree `τ` is well-scoped in local context `lctx` when every node chooses a valid
`(debruijn, index)` in `lctx` matching the arity of that head's `TypeMVar.inputs`. -/
inductive SyntaxTree.WellScoped : List TypeMVar → SyntaxTree → Prop
  | node {lctx : List TypeMVar} {debruijn index : Nat} {args : Array SyntaxTree}
      {blockType headType : TypeMVar}
      (hbt : lctx[debruijn]? = some blockType)
      (hht : blockType.inputs[index]? = some headType)
      (hsize : args.size = headType.inputs.size)
      (hargs : ∀ (i : Nat) (arg : SyntaxTree) (inp : TypeMVar),
        args[i]? = some arg → headType.inputs[i]? = some inp →
        SyntaxTree.WellScoped (inp :: lctx) arg) :
      SyntaxTree.WellScoped lctx (.node debruijn index args)

/-- Environment `ρ` completely realizes syntax tree `τ` at metavariable `m`. -/
inductive Env.Realizes (ρ : Env) : MVar → SyntaxTree → Prop
  | node {m : MVar} {assn : Assignment} {args : Array SyntaxTree}
      (hassn : Env.lookup ρ m = some assn)
      (hsize : assn.args.size = args.size)
      (hargs : ∀ (i : Nat) (c : MVar) (t : SyntaxTree),
        assn.args[i]? = some c → args[i]? = some t →
        Env.Realizes ρ c t) :
      Env.Realizes ρ m (.node assn.debruijn assn.index args)

theorem Env.Realizes.mono {ρ ρ' : Env} (h : Env.Extends ρ ρ') {m : MVar} {τ : SyntaxTree}
    (hr : Env.Realizes ρ m τ) : Env.Realizes ρ' m τ := by
  induction hr with
  | node hassn hsize _ ih => exact .node (h.lookup hassn) hsize ih

theorem Env.Realizes.allAssigned {ρ : Env} {m : MVar} {τ : SyntaxTree}
    (hr : Env.Realizes ρ m τ) : MVar.AllAssigned ρ m := by
  induction hr with
  | @node m assn args hassn hsize _ ih =>
    refine .node hassn fun c hc ↦ ?_
    rcases Array.getElem_of_mem hc with ⟨i, hi, rfl⟩
    have hi' : i < args.size := hsize ▸ hi
    exact ih i assn.args[i] args[i] (Array.getElem?_eq_getElem hi) (Array.getElem?_eq_getElem hi')

/-- Two metavariables `m₁` (in `ρ₁`) and `m₂` (in `ρ₂`) unroll to the exact same finite syntax tree,
ignoring metavariable slot IDs and preferred names. -/
inductive Env.TreeEq (ρ₁ ρ₂ : Env) : MVar → MVar → Prop
  | node {m₁ m₂ : MVar} {a₁ a₂ : Assignment}
      (h1 : Env.lookup ρ₁ m₁ = some a₁)
      (h2 : Env.lookup ρ₂ m₂ = some a₂)
      (hdb : a₁.debruijn = a₂.debruijn)
      (hidx : a₁.index = a₂.index)
      (hsize : a₁.args.size = a₂.args.size)
      (hargs : ∀ (i : Nat) (c₁ c₂ : MVar),
        a₁.args[i]? = some c₁ → a₂.args[i]? = some c₂ →
        Env.TreeEq ρ₁ ρ₂ c₁ c₂) :
      Env.TreeEq ρ₁ ρ₂ m₁ m₂

theorem Env.TreeEq.symm {ρ₁ ρ₂ : Env} {m₁ m₂ : MVar} (h : Env.TreeEq ρ₁ ρ₂ m₁ m₂) :
    Env.TreeEq ρ₂ ρ₁ m₂ m₁ := by
  induction h with
  | node h1 h2 hdb hidx hsize _ ih =>
    exact .node h2 h1 hdb.symm hidx.symm hsize.symm fun i c₂ c₁ hc₂ hc₁ ↦ ih i c₁ c₂ hc₁ hc₂

theorem Env.TreeEq.trans {ρ₁ ρ₂ ρ₃ : Env} {m₁ m₂ m₃ : MVar}
    (h12 : Env.TreeEq ρ₁ ρ₂ m₁ m₂) (h23 : Env.TreeEq ρ₂ ρ₃ m₂ m₃) :
    Env.TreeEq ρ₁ ρ₃ m₁ m₃ := by
  induction h12 generalizing m₃ with
  | @node m₁ m₂ a₁ a₂ h1 h2 hdb1 hidx1 hsize1 _ ih =>
    cases h23 with
    | @node _ _ a₂' a₃ h2' h3 hdb2 hidx2 hsize2 hargs2 =>
      rw [h2] at h2'
      cases h2'
      refine .node h1 h3 (hdb1.trans hdb2) (hidx1.trans hidx2) (hsize1.trans hsize2) ?_
      intro i c₁ c₃ hc₁ hc₃
      have hi1 : i < a₁.args.size := (Array.getElem?_eq_some_iff.mp hc₁).1
      have hi2 : i < a₂.args.size := hsize1 ▸ hi1
      exact ih i c₁ a₂.args[i] hc₁ (Array.getElem?_eq_getElem hi2)
        (hargs2 i a₂.args[i] c₃ (Array.getElem?_eq_getElem hi2) hc₃)

theorem Env.TreeEq.of_realizes {ρ₁ ρ₂ : Env} {m₁ m₂ : MVar} {τ : SyntaxTree}
    (h1 : Env.Realizes ρ₁ m₁ τ) (h2 : Env.Realizes ρ₂ m₂ τ) :
    Env.TreeEq ρ₁ ρ₂ m₁ m₂ := by
  induction h1 generalizing m₂ with
  | @node m₁ a₁ args h1 hsize1 _ ih =>
    generalize hτ : SyntaxTree.node a₁.debruijn a₁.index args = τ' at h2
    cases h2 with
    | @node _ a₂ args₂ h2 hsize2 hargs2 =>
      injection hτ with hdb hidx hargs_eq
      subst hargs_eq
      refine .node h1 h2 hdb hidx (hsize1.trans hsize2.symm) ?_
      intro i c₁ c₂ hc₁ hc₂
      have hi1 : i < a₁.args.size := (Array.getElem?_eq_some_iff.mp hc₁).1
      have hiargs : i < args.size := hsize1 ▸ hi1
      exact ih i c₁ args[i] hc₁ (Array.getElem?_eq_getElem hiargs)
        (hargs2 i c₂ args[i] hc₂ (Array.getElem?_eq_getElem hiargs))

theorem Env.TreeEq.of_allAssigned_eq {ρ₁ ρ₂ : Env} {m : MVar}
    (ha : MVar.AllAssigned ρ₁ m)
    (heq : ∀ m', MVar.Reachable ρ₁ m m' → Env.lookup ρ₁ m' = Env.lookup ρ₂ m') :
    Env.TreeEq ρ₁ ρ₂ m m := by
  induction ha with
  | @node m assn hassn _ ih =>
    have h2 : Env.lookup ρ₂ m = some assn := (heq m .refl).symm.trans hassn
    refine .node hassn h2 rfl rfl rfl ?_
    intro i c₁ c₂ hc₁ hc₂
    rw [hc₁] at hc₂
    cases hc₂
    have hmem : c₁ ∈ assn.args := Array.mem_of_getElem? hc₁
    exact ih c₁ hmem fun m' hr ↦ heq m' (by
      clear ih
      induction hr with
      | refl => exact .child .refl hassn hmem
      | child _ hassn' hmem' ihr => exact .child ihr hassn' hmem')

theorem Env.TreeEq.of_allAssigned_extends {ρ₁ ρ₂ : Env} (hext : Env.Extends ρ₁ ρ₂) {m : MVar}
    (ha : MVar.AllAssigned ρ₁ m) : Env.TreeEq ρ₁ ρ₂ m m := by
  refine Env.TreeEq.of_allAssigned_eq ha fun m' hr ↦ ?_
  have ha' := MVar.AllAssigned.of_reachable ha hr
  exact hext.lookup_eq_of_isSome ha'.isSome

/-! ### Lift of `Env.TreeEq` to Types, Blocks, Terms, and WHNFs -/

/-- Tree-equivalence of `TypeMVar`s under `ρ₁` and `ρ₂` (ignoring `preferredNames`). -/
inductive TypeMVar.TreeEq (ρ₁ ρ₂ : Env) : TypeMVar → TypeMVar → Prop
  | mk {i₁ i₂ : Array TypeMVar} {o₁ o₂ : MVar} {n₁ n₂ : Array String}
      (hsize : i₁.size = i₂.size)
      (hinputs : ∀ (k : Nat) (t₁ t₂ : TypeMVar),
        i₁[k]? = some t₁ → i₂[k]? = some t₂ → TypeMVar.TreeEq ρ₁ ρ₂ t₁ t₂)
      (houtput : Env.TreeEq ρ₁ ρ₂ o₁ o₂) :
      TypeMVar.TreeEq ρ₁ ρ₂ (.mk i₁ o₁ n₁) (.mk i₂ o₂ n₂)

mutual
  /-- Tree-equivalence of `Block`s under `ρ₁` and `ρ₂`. -/
  inductive Block.TreeEq (ρ₁ ρ₂ : Env) : Block → Block → Prop
    | varsNone {bid : Nat} : Block.TreeEq ρ₁ ρ₂ (.vars bid none) (.vars bid none)
    | varsSome {bid : Nat} {ts₁ ts₂ : Types} (hts : Types.TreeEq ρ₁ ρ₂ ts₁ ts₂) :
        Block.TreeEq ρ₁ ρ₂ (.vars bid (some ts₁)) (.vars bid (some ts₂))
    | terms {ts₁ ts₂ : Terms} (hts : Terms.TreeEq ρ₁ ρ₂ ts₁ ts₂) :
        Block.TreeEq ρ₁ ρ₂ (.terms ts₁) (.terms ts₂)

  /-- Tree-equivalence of explicit substitution lists under `ρ₁` and `ρ₂`. -/
  inductive BlockList.TreeEq (ρ₁ ρ₂ : Env) : List Block → List Block → Prop
    | nil : BlockList.TreeEq ρ₁ ρ₂ [] []
    | cons {b₁ b₂ : Block} {es₁ es₂ : List Block}
        (hb : Block.TreeEq ρ₁ ρ₂ b₁ b₂) (hes : BlockList.TreeEq ρ₁ ρ₂ es₁ es₂) :
        BlockList.TreeEq ρ₁ ρ₂ (b₁ :: es₁) (b₂ :: es₂)

  /-- Tree-equivalence of `Terms` under `ρ₁` and `ρ₂`. -/
  inductive Terms.TreeEq (ρ₁ ρ₂ : Env) : Terms → Terms → Prop
    | mk {m₁ m₂ : Array MVar} {es₁ es₂ : List Block}
        (hsize : m₁.size = m₂.size)
        (hmvars : ∀ (i : Nat) (x₁ x₂ : MVar),
          m₁[i]? = some x₁ → m₂[i]? = some x₂ → Env.TreeEq ρ₁ ρ₂ x₁ x₂)
        (hes : BlockList.TreeEq ρ₁ ρ₂ es₁ es₂) :
        Terms.TreeEq ρ₁ ρ₂ (.mk m₁ es₁) (.mk m₂ es₂)

  /-- Tree-equivalence of `Types` under `ρ₁` and `ρ₂`. -/
  inductive Types.TreeEq (ρ₁ ρ₂ : Env) : Types → Types → Prop
    | mk {m₁ m₂ : Array TypeMVar} {es₁ es₂ : List Block}
        (hsize : m₁.size = m₂.size)
        (hmvars : ∀ (i : Nat) (x₁ x₂ : TypeMVar),
          m₁[i]? = some x₁ → m₂[i]? = some x₂ → TypeMVar.TreeEq ρ₁ ρ₂ x₁ x₂)
        (hes : BlockList.TreeEq ρ₁ ρ₂ es₁ es₂) :
        Types.TreeEq ρ₁ ρ₂ (.mk m₁ es₁) (.mk m₂ es₂)
end

/-- Tree-equivalence of `Term`s under `ρ₁` and `ρ₂`. -/
structure Term.TreeEq (ρ₁ ρ₂ : Env) (t₁ t₂ : Term) : Prop where
  /-- Head metavariables are tree-equivalent. -/
  mvar_eq : Env.TreeEq ρ₁ ρ₂ t₁.mvar t₂.mvar
  /-- Explicit substitutions are tree-equivalent. -/
  es_eq : BlockList.TreeEq ρ₁ ρ₂ t₁.es t₂.es

/-- Tree-equivalence of `Typ`s under `ρ₁` and `ρ₂`. -/
structure Typ.TreeEq (ρ₁ ρ₂ : Env) (t₁ t₂ : Typ) : Prop where
  /-- Head type metavariables are tree-equivalent. -/
  mvar_eq : TypeMVar.TreeEq ρ₁ ρ₂ t₁.mvar t₂.mvar
  /-- Explicit substitutions are tree-equivalent. -/
  es_eq : BlockList.TreeEq ρ₁ ρ₂ t₁.es t₂.es

/-- Tree-equivalence of `WHNF`s under `ρ₁` and `ρ₂`. -/
structure WHNF.TreeEq (ρ₁ ρ₂ : Env) (w₁ w₂ : WHNF) : Prop where
  /-- Head variables are equal. -/
  head_eq : w₁.head = w₂.head
  /-- Optional head types match and are tree-equivalent. -/
  type_eq : match w₁.type, w₂.type with
    | none, none => True
    | some ty₁, some ty₂ => Typ.TreeEq ρ₁ ρ₂ ty₁ ty₂
    | _, _ => False
  /-- Argument spines are tree-equivalent. -/
  args_eq : Terms.TreeEq ρ₁ ρ₂ w₁.args w₂.args

theorem BlockList.TreeEq.getElem? {ρ₁ ρ₂ : Env} :
    ∀ {es₁ es₂ : List Block} {i : Nat},
      BlockList.TreeEq ρ₁ ρ₂ es₁ es₂ →
      (es₁[i]? = none ∧ es₂[i]? = none) ∨
      (∃ b₁ b₂, es₁[i]? = some b₁ ∧ es₂[i]? = some b₂ ∧ Block.TreeEq ρ₁ ρ₂ b₁ b₂)
  | [], [], _, .nil => Or.inl ⟨rfl, rfl⟩
  | _ :: _, _ :: _, 0, .cons hb _ => Or.inr ⟨_, _, rfl, rfl, hb⟩
  | _ :: _, _ :: _, i + 1, .cons _ hes => BlockList.TreeEq.getElem? (i := i) hes

theorem Terms.TreeEq.size_eq {ρ₁ ρ₂ : Env} {ts₁ ts₂ : Terms}
    (h : Terms.TreeEq ρ₁ ρ₂ ts₁ ts₂) : ts₁.size = ts₂.size := by
  cases h with
  | mk hsize _ _ => exact hsize

theorem Types.TreeEq.size_eq {ρ₁ ρ₂ : Env} {ts₁ ts₂ : Types}
    (h : Types.TreeEq ρ₁ ρ₂ ts₁ ts₂) : ts₁.size = ts₂.size := by
  cases h with
  | mk hsize _ _ => exact hsize

theorem Terms.TreeEq.get? {ρ₁ ρ₂ : Env} {ts₁ ts₂ : Terms} (h : Terms.TreeEq ρ₁ ρ₂ ts₁ ts₂)
    {i : Nat} {t₁ t₂ : Term} (h1 : ts₁.get? i = some t₁) (h2 : ts₂.get? i = some t₂) :
    Term.TreeEq ρ₁ ρ₂ t₁ t₂ := by
  cases h with
  | mk _ hmvars hes =>
    rw [Terms.get?_eq_some_iff] at h1 h2
    rcases h1 with ⟨x₁, hx₁, rfl⟩
    rcases h2 with ⟨x₂, hx₂, rfl⟩
    exact ⟨hmvars i x₁ x₂ hx₁ hx₂, hes⟩

theorem Types.TreeEq.get? {ρ₁ ρ₂ : Env} {ts₁ ts₂ : Types} (h : Types.TreeEq ρ₁ ρ₂ ts₁ ts₂)
    {i : Nat} {t₁ t₂ : Typ} (h1 : ts₁.get? i = some t₁) (h2 : ts₂.get? i = some t₂) :
    Typ.TreeEq ρ₁ ρ₂ t₁ t₂ := by
  cases h with
  | mk _ hmvars hes =>
    rw [Types.get?_eq_some_iff] at h1 h2
    rcases h1 with ⟨x₁, hx₁, rfl⟩
    rcases h2 with ⟨x₂, hx₂, rfl⟩
    exact ⟨hmvars i x₁ x₂ hx₁ hx₂, hes⟩

theorem Typ.TreeEq.inputs {ρ₁ ρ₂ : Env} {ty₁ ty₂ : Typ} {b₁ b₂ : Block}
    (hty : Typ.TreeEq ρ₁ ρ₂ ty₁ ty₂) (hb : Block.TreeEq ρ₁ ρ₂ b₁ b₂) :
    Types.TreeEq ρ₁ ρ₂ (ty₁.inputs b₁) (ty₂.inputs b₂) := by
  cases ty₁; cases ty₂
  rcases hty with ⟨hm, hes⟩
  cases hm with
  | mk hsize hinputs _ =>
    exact .mk hsize hinputs (.cons hb hes)

theorem Typ.TreeEq.output {ρ₁ ρ₂ : Env} {ty₁ ty₂ : Typ} (hty : Typ.TreeEq ρ₁ ρ₂ ty₁ ty₂) :
    Term.TreeEq ρ₁ ρ₂ ty₁.output ty₂.output := by
  cases ty₁; cases ty₂
  rcases hty with ⟨hm, hes⟩
  cases hm with
  | mk _ _ hout =>
    exact ⟨hout, hes⟩

theorem TypeMVar.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
    (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) :
    ∀ {t : TypeMVar}, t.AllMVars P → TypeMVar.TreeEq ρ₁ ρ₂ t t
  | .mk inputs output names, ⟨hi, ho⟩ => by
    refine .mk rfl ?_ (h output ho)
    intro k t₁ t₂ ht₁ ht₂
    rw [ht₁] at ht₂
    cases ht₂
    have ht₁List : inputs.toList[k]? = some t₁ := by simpa using ht₁
    exact TypeMVar.TreeEq.of_allMVars h (TypeMVarArray.AllMVars.getElem? hi ht₁List)
termination_by t => sizeOf t
decreasing_by
  have hmem : t₁ ∈ inputs := Array.mem_of_getElem? ht₁
  have h1 : sizeOf t₁ < sizeOf inputs := Array.sizeOf_lt_of_mem hmem
  simp only [TypeMVar.mk.sizeOf_spec]
  omega

mutual
  theorem Block.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
      (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) :
      ∀ {b : Block}, Block.AllMVars P b → Block.TreeEq ρ₁ ρ₂ b b
    | .vars _ none, _ => .varsNone
    | .vars _ (some _), ht => .varsSome (Types.TreeEq.of_allMVars h ht)
    | .terms _, ht => .terms (Terms.TreeEq.of_allMVars h ht)

  theorem BlockList.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
      (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) :
      ∀ {es : List Block}, BlockList.AllMVars P es →
        BlockList.TreeEq ρ₁ ρ₂ es es
    | [], _ => .nil
    | _ :: _, ⟨h1, h2⟩ => .cons (Block.TreeEq.of_allMVars h h1) (BlockList.TreeEq.of_allMVars h h2)

  theorem Terms.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
      (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) :
      ∀ {ts : Terms}, Terms.AllMVars P ts → Terms.TreeEq ρ₁ ρ₂ ts ts
    | .mk mvars es, ⟨hm, he⟩ => by
      refine .mk rfl ?_ (BlockList.TreeEq.of_allMVars h he)
      intro i x₁ x₂ hx₁ hx₂
      rw [hx₁] at hx₂
      cases hx₂
      exact h x₁ (hm x₁ (Array.mem_of_getElem? hx₁))

  theorem Types.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
      (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) :
      ∀ {ts : Types}, Types.AllMVars P ts → Types.TreeEq ρ₁ ρ₂ ts ts
    | .mk mvars es, ⟨hm, he⟩ => by
      refine .mk rfl ?_ (BlockList.TreeEq.of_allMVars h he)
      intro i x₁ x₂ hx₁ hx₂
      rw [hx₁] at hx₂
      cases hx₂
      have hx₁List : mvars.toList[i]? = some x₁ := by simpa using hx₁
      exact TypeMVar.TreeEq.of_allMVars h (TypeMVarArray.AllMVars.getElem? hm hx₁List)
end

theorem Term.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
    (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) {t : Term} (ht : t.AllMVars P) :
    Term.TreeEq ρ₁ ρ₂ t t :=
  ⟨h t.mvar ht.mvar_ok, BlockList.TreeEq.of_allMVars h ht.es_ok⟩

theorem Typ.TreeEq.of_allMVars {ρ₁ ρ₂ : Env} {P : MVar → Prop}
    (h : ∀ m, P m → Env.TreeEq ρ₁ ρ₂ m m) {ty : Typ} (hty : ty.AllMVars P) :
    Typ.TreeEq ρ₁ ρ₂ ty ty :=
  ⟨TypeMVar.TreeEq.of_allMVars h hty.mvar_ok, BlockList.TreeEq.of_allMVars h hty.es_ok⟩

/-! ### Empty-Block Compression (Section 5.1, `main.tex:528-535`) -/

/-- Compress a local context by dropping `TypeMVar` blocks with zero inputs (`main.tex:534`). -/
def compressLctx (lctx : List TypeMVar) : List TypeMVar :=
  lctx.filter fun bt ↦ !bt.inputs.isEmpty

/-- Map a de Bruijn index in `lctx` to its compressed index in `compressLctx lctx` (when the
target block is non-empty). -/
def compressIndex : List TypeMVar → Nat → Option Nat
  | [], _ => none
  | bt :: _rest, 0 => if bt.inputs.isEmpty then none else some 0
  | bt :: rest, d + 1 =>
    if bt.inputs.isEmpty then compressIndex rest d
    else (compressIndex rest d).map (· + 1)

/-- Soundness of empty-block compression (`main.tex:528-535`): every reachable head slot
`(debruijn, index)` in `lctx` (necessarily residing in a non-empty block since `index < size`)
corresponds bijectively to a slot `(d', index)` in `compressLctx lctx` with the identical
`blockType`. -/
theorem compressLctx_lookup_equiv :
    ∀ (lctx : List TypeMVar) (d : Nat) (bt : TypeMVar),
      lctx[d]? = some bt →
      ¬bt.inputs.isEmpty →
      ∃ d', compressIndex lctx d = some d' ∧ (compressLctx lctx)[d']? = some bt
  | [], _, _, h, _ => by simp at h
  | b :: rest, 0, bt, h, hne => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    refine ⟨0, ?_, ?_⟩
    · simp [compressIndex, hne]
    · simp [compressLctx, hne]
  | b :: rest, d + 1, bt, h, hne => by
    simp only [List.getElem?_cons_succ] at h
    rcases compressLctx_lookup_equiv rest d bt h hne with ⟨d', hidx, hget⟩
    by_cases hb : b.inputs.isEmpty
    · refine ⟨d', ?_, ?_⟩
      · simp [compressIndex, hb, hidx]
      · simp only [compressLctx, List.filter_cons, hb, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
        exact hget
    · refine ⟨d' + 1, ?_, ?_⟩
      · simp [compressIndex, hb, hidx]
      · simp only [compressLctx, List.filter_cons, hb, Bool.not_false, ↓reduceIte,
          List.getElem?_cons_succ]
        exact hget

/-- Empty-block compression leaves the total number of `(debruijn, index)` candidate slots
invariant. -/
theorem lctxSlots_compressLctx (lctx : List TypeMVar) :
    lctxSlots (compressLctx lctx) = lctxSlots lctx := by
  induction lctx with
  | nil => rfl
  | cons b rest ih =>
    by_cases hb : b.inputs.isEmpty
    · have hsz : b.inputs.size = 0 := by simpa [Array.isEmpty_iff] using hb
      simp only [compressLctx, List.filter_cons, hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        lctxSlots, List.map_cons, List.sum_cons, hsz, Nat.zero_add]
      exact ih
    · simp only [compressLctx, List.filter_cons, hb, Bool.not_false, ↓reduceIte,
        lctxSlots, List.map_cons, List.sum_cons]
      exact congrArg (b.inputs.size + ·) ih

/-! ### Running Example from Section 3.2 (`main.tex:122, 321-322`) -/

/-- The type metavariable for the universe `Type` (zero inputs, head at ambient slot `(0, 0)`). -/
def typeUnivMVar : MVar := .mk 0 [] #[]

/-- The type metavariable for `T : Type` (zero inputs, output `T`). -/
def typeUnivTMVar : TypeMVar := .mk #[] typeUnivMVar #[]

/-- The metavariable representing the bound variable `T` inside `(T : Type) → (t : T) → T`. -/
def boundTMVar : MVar := .mk 1 [] #[]

/-- The input `TypeMVar` for `t : T`. -/
def elemOfTTMVar : TypeMVar := .mk #[] boundTMVar #[]

/-- The polymorphic identity dependent function type `(T : Type) → (t : T) → T`
(`main.tex:122, 322`). -/
def polyIdTypeMVar : TypeMVar :=
  .mk #[typeUnivTMVar, elemOfTTMVar] boundTMVar #["T", "t"]

/-- Closed `Typ` encoding `(T : Type) → (t : T) → T` in an ambient explicit substitution `es`. -/
def polyIdTyp (es : List Block) : Typ :=
  { mvar := polyIdTypeMVar, es := es }

/-- Verification of the Section 3.2 example (`main.tex:321-322`): `Typ.output` on
`(T : Type) → (t : T) → T` yields the lambda term `λ T t ↦ T` sharing `es`. -/
theorem typOutput_polyId_example (es : List Block) :
    (polyIdTyp es).output = { mvar := boundTMVar, es := es } := by
  simp only [polyIdTyp, Typ.output, polyIdTypeMVar, TypeMVar.output]

end Papers.arxiv_2603_01463

end
