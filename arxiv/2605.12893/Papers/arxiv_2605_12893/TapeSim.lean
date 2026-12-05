module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Glover, Jan Hoffmann, "LFPL:
   Revisited and Mechanized", arXiv:2605.12893, https://arxiv.org/abs/2605.12893. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Machines.Turing.SingleTape.Deterministic
public import Papers.arxiv_2605_12893.Iterators
import Mathlib.Tactic

/-!
# LFPL Turing-Machine Tape Representation and Step Simulation (Section 3.4)

This module provides the bounded-stack tape representation and polynomially iterated transition
simulation used in the completeness proofs of Subsection 3.4 (`sec:completeness-general-thm`) of
Glover and Hoffmann, *"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), directly targeting
`Cslib.Turing.SingleTapeTM` under standard Lean axioms:

* Finite-type encoding `finTy` (`DiamFree (finTy m)`) and bijection `finEquivSem` embedding any
  nonempty finite machine state type `tm.State` into `LFPL`.
* Normalized stack operations (`normPopUnary`, `normPushUnary`) faithfully simulating
  `Cslib.Turing.StackTape` head/tail/cons (including trailing-blank normalization) on bounded
  stacks of tape symbols `1 + A`.
* Chunked input loading (`pushTupleInrUnary`, `pushChunksUnary`, `pushRemUnary`,
  `initTapeFromStackUnary`) producing the initial `Cslib.Turing.BiTape.mk₁ xs`.
* Single-step and polynomially iterated `SingleTapeTM` simulation (`applyStmtUnary`, `totalStep`,
  `tmStepLiftTyped`, `polyIter_tmStepLiftTyped_spec`).
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPL

open Polynomial

/-! ## Section 1: Tape Alphabet, Movement, and Finite State Encodings -/

/-- Tape alphabet type `1 + A` (`{blank} ⊔ ⟦A⟧`, `sections/completeness.tex:222`). -/
@[reducible, expose] def TapeSym (A : Ty) : Ty := .sum .unit A

/-- Optional head-movement type `1 + (1 + 1)` encoding `Option Turing.Dir`
(`none`, `some .left`, `some .right`). -/
@[reducible, expose] def MoveTy : Ty := .sum .unit (.sum .unit .unit)

/-- Diamond-free witness for `MoveTy`. -/
theorem diamFree_moveTy : DiamFree MoveTy :=
  .sum .unit (.sum .unit .unit)

/-- Diamond-free witness for `TapeSym A` when `DiamFree A`. -/
theorem diamFree_tapeSym {A : Ty} (hA : DiamFree A) : DiamFree (TapeSym A) :=
  .sum .unit hA

/-- Canonical encoding of `Option α` into `Unit ⊕ α`. -/
@[expose] def optToSum {α : Type*} : Option α → Unit ⊕ α
  | none => Sum.inl ()
  | some a => Sum.inr a

/-- Inverse decoding from `Unit ⊕ α` to `Option α`. -/
@[expose] def sumToOpt {α : Type*} : Unit ⊕ α → Option α
  | Sum.inl () => none
  | Sum.inr a => some a

@[simp]
theorem sumToOpt_optToSum {α : Type*} (o : Option α) : sumToOpt (optToSum o) = o := by
  cases o <;> rfl

@[simp]
theorem optToSum_sumToOpt {α : Type*} (s : Unit ⊕ α) : optToSum (sumToOpt s) = s := by
  rcases s with ⟨⟩ | a <;> rfl

/-- Encoding `Option Turing.Dir` into `tpSem MoveTy`. -/
@[expose] def optDirToSem : Option Turing.Dir → tpSem MoveTy
  | none => Sum.inl ()
  | some .left => Sum.inr (Sum.inl ())
  | some .right => Sum.inr (Sum.inr ())

/-- Semantic encoding of a `Cslib.Turing.StackTape Symbol` as a list of `Unit ⊕ Symbol`. -/
@[expose] def encodeStackTape {Symbol : Type*} (st : Cslib.Turing.StackTape Symbol) :
    List (Unit ⊕ Symbol) :=
  st.toList.map optToSum

@[simp]
theorem encodeStackTape_length {Symbol : Type*} (st : Cslib.Turing.StackTape Symbol) :
    (encodeStackTape st).length = st.length := by
  simp [encodeStackTape, Cslib.Turing.StackTape.length]

@[simp]
theorem encodeStackTape_nil {Symbol : Type*} :
    encodeStackTape (Cslib.Turing.StackTape.nil : Cslib.Turing.StackTape Symbol) = [] := rfl

@[simp]
theorem encodeStackTape_empty {Symbol : Type*} :
    encodeStackTape (∅ : Cslib.Turing.StackTape Symbol) = [] := rfl

@[simp]
theorem encodeStackTape_mapSome {Symbol : Type*} (xs : List Symbol) :
    encodeStackTape (Cslib.Turing.StackTape.mapSome xs) = xs.map Sum.inr := by
  simp [encodeStackTape, Cslib.Turing.StackTape.mapSome, List.map_map, Function.comp_def, optToSum]

/-- Output tape contents (head prepended to right `StackTape`) as `List (Unit ⊕ Symbol)`. -/
@[expose] def biTapeOutput {Symbol : Type*} (t : Cslib.Turing.BiTape Symbol) :
    List (Unit ⊕ Symbol) :=
  encodeStackTape (Cslib.Turing.StackTape.cons t.head t.right)

@[simp]
theorem biTapeOutput_mk₁ {Symbol : Type*} (ys : List Symbol) :
    biTapeOutput (Cslib.Turing.BiTape.mk₁ ys) = ys.map Sum.inr := by
  cases ys with
  | nil =>
    simp [biTapeOutput, Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.nil, encodeStackTape]
  | cons y yt =>
    simp [biTapeOutput, Cslib.Turing.BiTape.mk₁, encodeStackTape, Cslib.Turing.StackTape.mapSome,
      List.map_map, Function.comp_def, optToSum]

/-- `(m + 1)`-element diamond-free sum type `1 + ⋯ + 1`. -/
@[reducible, expose] def finTy : ℕ → Ty
  | 0 => .unit
  | m + 1 => .sum .unit (finTy m)

/-- Every `finTy m` is diamond-free. -/
theorem diamFree_finTy : ∀ m : ℕ, DiamFree (finTy m)
  | 0 => .unit
  | m + 1 => .sum .unit (diamFree_finTy m)

/-- Bijection between `Fin (m + 1)` and `tpSem (finTy m)`. -/
@[expose] def finEquivSem : ∀ m : ℕ, Fin (m + 1) ≃ tpSem (finTy m)
  | 0 =>
      { toFun := fun _ => ()
        invFun := fun _ => 0
        left_inv := fun i => Fin.ext (by omega)
        right_inv := fun () => rfl }
  | m + 1 =>
      { toFun := Fin.cases (Sum.inl ()) (fun i => Sum.inr (finEquivSem m i))
        invFun := fun
          | Sum.inl () => 0
          | Sum.inr y => ((finEquivSem m).symm y).succ
        left_inv := fun i => by
          refine Fin.cases ?_ ?_ i
          · rfl
          · intro j
            simp
        right_inv := fun
          | Sum.inl () => rfl
          | Sum.inr y => by simp }

/-- Encoding `Option State` via an equivalence `e : State ≃ tpSem StateTy`. -/
@[expose] def encodeOptState {State : Type} {StateTy : Ty} (e : State ≃ tpSem StateTy) :
    Option State → tpSem (.sum .unit StateTy)
  | none => Sum.inl ()
  | some q => Sum.inr (e q)

@[simp]
theorem encodeOptState_none {State : Type} {StateTy : Ty} (e : State ≃ tpSem StateTy) :
    encodeOptState e none = Sum.inl () := rfl

@[simp]
theorem encodeOptState_some {State : Type} {StateTy : Ty} (e : State ≃ tpSem StateTy) (q : State) :
    encodeOptState e (some q) = Sum.inr (e q) := rfl

/-! ## Section 2: Padded Pop Algebra & Normalized Stack Operations -/

/-- Head element of a tape-symbol list, defaulting to blank `Sum.inl ()` on empty lists. -/
@[expose] def headOrBlank {α : Type*} : List (Unit ⊕ α) → Unit ⊕ α
  | [] => Sum.inl ()
  | x :: _ => x

/-- Semantic model of popping `m` elements from a stack item list `L`, padding with blanks
`Sum.inl ()` once `L` becomes empty. -/
@[expose] def padPop {α : Type*} (m : ℕ) (L : List (Unit ⊕ α)) :
    List (Unit ⊕ α) × List (Unit ⊕ α) :=
  (L.take m ++ List.replicate (m - L.length) (Sum.inl ()), L.drop m)

@[simp]
theorem padPop_zero {α : Type*} (L : List (Unit ⊕ α)) :
    padPop 0 L = ([], L) := by
  simp [padPop]

theorem padPop_fst {α : Type*} (m : ℕ) (L : List (Unit ⊕ α)) :
    (padPop m L).1 = L.take m ++ List.replicate (m - L.length) (Sum.inl ()) := rfl

theorem padPop_one {α : Type*} (L : List (Unit ⊕ α)) :
    padPop 1 L = ([headOrBlank L], L.tail) := by
  cases L <;> simp [padPop, headOrBlank]

theorem padPop_fst_length {α : Type*} (m : ℕ) (L : List (Unit ⊕ α)) :
    (padPop m L).1.length = m := by
  simp [padPop]
  omega

theorem padPop_add {α : Type*} (a b : ℕ) (L : List (Unit ⊕ α)) :
    let p₁ := padPop a L
    let p₂ := padPop b p₁.2
    (p₁.1 ++ p₂.1, p₂.2) = padPop (a + b) L := by
  simp only [padPop, List.drop_drop]
  refine Prod.ext ?_ (by rw [Nat.add_comm])
  by_cases ha : a ≤ L.length
  · have hSub0 : a - L.length = 0 := by omega
    have hLenDrop : (L.drop a).length = L.length - a := List.length_drop
    have hSubAdd : b - (L.length - a) = a + b - L.length := by omega
    rw [hSub0, List.replicate_zero, List.append_nil, hLenDrop, hSubAdd, ← List.append_assoc,
      List.take_add]
  · have hle : L.length ≤ a := by omega
    have hTakeA : L.take a = L := List.take_of_length_le hle
    have hTakeAB : L.take (a + b) = L := List.take_of_length_le (by omega)
    have hDropA : L.drop a = [] := List.drop_eq_nil_of_le hle
    rw [hTakeA, hTakeAB, hDropA]
    simp only [List.take_nil, List.length_nil, Nat.sub_zero, List.nil_append, List.append_assoc,
      ← List.replicate_add]
    have hSubEq : a - L.length + b = a + b - L.length := by omega
    rw [hSubEq]

theorem padPop_add_fst {α : Type*} (a b : ℕ) (L : List (Unit ⊕ α)) :
    (padPop a L).1 ++ (padPop b (padPop a L).2).1 = (padPop (a + b) L).1 := by
  have h := congrArg Prod.fst (padPop_add a b L)
  exact h

theorem padPop_add_snd {α : Type*} (a b : ℕ) (L : List (Unit ⊕ α)) :
    (padPop b (padPop a L).2).2 = (padPop (a + b) L).2 := by
  have h := congrArg Prod.snd (padPop_add a b L)
  exact h

/-- Normalized pop `(unitListPow d ⊗ S) ⊸ (unitListPow d ⊗ (S ⊗ TapeSym A))` mapping an empty-stack
signal `Sum.inl ()` to the blank symbol `Sum.inl () : tpSem (TapeSym A)`. -/
noncomputable def normPopUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) impl.S)
      (.tensor (unitListPow d) (.tensor impl.S (TapeSym A)))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  TypedTerm.lam (.tensor M S) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M S])
      (TypedTerm.var0 (.tensor M S) [])
      (TypedTerm.letp (SplitBy.allLeft [M, S])
        (TypedTerm.app (.keepLeft (.keepRight .nil))
          (TypedTerm.appClosed impl.popTyped (TypedTerm.var0 M []))
          (TypedTerm.var0 S []))
        (TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.tensor S (.sum .unit TS)) [])
          (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (.keepLeft (.keepRight .nil))
              (TypedTerm.var0 S [])
              (TypedTerm.case (SplitBy.allLeft [Ty.sum .unit TS])
                (TypedTerm.var0 (.sum .unit TS) [])
                (TypedTerm.inj1 A (TypedTerm.var0 .unit []))
                (TypedTerm.var0 TS []))))))

theorem normPopUnary_list_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (s : tpSem impl.S) (hv : Vq s) :
    ∃ s' : tpSem impl.S,
      (normPopUnary impl).sem () (mVal q d, s) = (mVal q d, (s', headOrBlank (Iq s))) ∧
      Vq s' ∧ Iq s' = (Iq s).tail := by
  cases hItems : Iq s with
  | nil =>
    have hp := hSpec.pop_nil s hv hItems
    refine ⟨s, ?_, hv, by simp [hItems]⟩
    simp [normPopUnary, headOrBlank, hp]
  | cons x ℓ =>
    obtain ⟨s', hp, hv', hi'⟩ := hSpec.pop_cons s x ℓ hv hItems
    refine ⟨s', ?_, hv', by simp [hi']⟩
    simp [normPopUnary, headOrBlank, hp]

theorem normPopUnary_stackTape_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (s : tpSem impl.S) (st : Cslib.Turing.StackTape (tpSem A))
    (hv : Vq s) (hi : Iq s = encodeStackTape st) :
    ∃ s' : tpSem impl.S,
      (normPopUnary impl).sem () (mVal q d, s) = (mVal q d, (s', optToSum st.head)) ∧
      Vq s' ∧ Iq s' = encodeStackTape st.tail := by
  obtain ⟨s', hsem, hv', hi'⟩ := normPopUnary_list_spec hSpec s hv
  refine ⟨s', ?_, hv', ?_⟩
  · rw [hsem, hi]
    rcases st with ⟨_ | ⟨o, tl⟩, hlast⟩ <;> rfl
  · rw [hi', hi]
    rcases st with ⟨_ | ⟨o, tl⟩, hlast⟩ <;> simp [encodeStackTape, Cslib.Turing.StackTape.tail]

/-- Pushing onto `impl` and discarding the overflow flag `(Elem + 1)` via affine weakening. -/
noncomputable def pushIgnoreUnary {d : ℕ} {Elem : Ty} (impl : BoundedStackImpl d Elem) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor Elem impl.S))
      (.tensor (unitListPow d) impl.S)) :=
  let M := unitListPow d
  let S := impl.S
  TypedTerm.lam (.tensor M (.tensor Elem S)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor Elem S)])
      (TypedTerm.var0 (.tensor M (.tensor Elem S)) [])
      (TypedTerm.letp (SplitBy.allLeft [M, Ty.tensor Elem S])
        (TypedTerm.app (.keepLeft (.keepRight .nil))
          (TypedTerm.appClosed impl.pushTyped (TypedTerm.var0 M []))
          (TypedTerm.var0 (.tensor Elem S) []))
        (TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.tensor S (.sum Elem .unit)) [])
          (TypedTerm.weakenSplit (.keepRight (.keepLeft (.keepRight .nil)))
            (TypedTerm.pair (.keepRight (.keepLeft .nil))
              (TypedTerm.var0 M [])
              (TypedTerm.var0 S [])))))

theorem pushIgnoreUnary_spec {d : ℕ} {Elem : Ty} {impl : BoundedStackImpl d Elem}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem Elem)}
    (hSpec : impl.SpecAt Bq q Vq Iq) (x : tpSem Elem) (s : tpSem impl.S)
    (hv : Vq s) (hlt : (Iq s).length < Bq) :
    ∃ s' : tpSem impl.S,
      (pushIgnoreUnary impl).sem () (mVal q d, (x, s)) = (mVal q d, s') ∧
      Vq s' ∧ Iq s' = x :: Iq s := by
  obtain ⟨s', hp, hv', hi'⟩ := hSpec.push_lt x s hv hlt
  refine ⟨s', ?_, hv', hi'⟩
  simp [pushIgnoreUnary, hp]

/-- Normalized blank push `(unitListPow d ⊗ S) ⊸ (unitListPow d ⊗ S)`: leaves an empty stack
empty (`StackTape.cons none nil = nil`), and pushes `Sum.inl ()` onto a nonempty stack. -/
private noncomputable def normPushBlankUnary {d : ℕ} {A : Ty}
    (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) impl.S) (.tensor (unitListPow d) impl.S)) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  TypedTerm.lam (.tensor M S) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M S])
      (TypedTerm.var0 (.tensor M S) [])
      (TypedTerm.letp (SplitBy.allLeft [M, S])
        (TypedTerm.app (.keepLeft (.keepRight .nil))
          (TypedTerm.appClosed impl.popTyped (TypedTerm.var0 M []))
          (TypedTerm.var0 S []))
        (TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.tensor S (.sum .unit TS)) [])
          (TypedTerm.case (.keepRight (.keepLeft (.keepRight .nil)))
            (TypedTerm.var0 (.sum .unit TS) [])
            (TypedTerm.dropHead .unit
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 M [])
                (TypedTerm.var0 S [])))
            (TypedTerm.letp (SplitBy.allLeft [TS, S, M])
              (TypedTerm.appClosed (pushIgnoreUnary impl)
                (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepLeft (.keepRight .nil))
                    (TypedTerm.var0 TS [])
                    (TypedTerm.var0 S []))))
              (TypedTerm.appClosed (pushIgnoreUnary impl)
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (SplitBy.allRight [S])
                    (TypedTerm.inj1 A (TypedTerm.null []))
                    (TypedTerm.var0 S []))))))))

/-- Normalized `StackTape.cons` combinator
`(unitListPow d ⊗ (TapeSym A ⊗ S)) ⊸ (unitListPow d ⊗ S)`. -/
noncomputable def normPushUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor (TapeSym A) impl.S))
      (.tensor (unitListPow d) impl.S)) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  TypedTerm.lam (.tensor M (.tensor TS S)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor TS S)])
      (TypedTerm.var0 (.tensor M (.tensor TS S)) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor TS S) [])
        (TypedTerm.case (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.var0 TS [])
          (TypedTerm.dropHead .unit
            (TypedTerm.appClosed (normPushBlankUnary impl)
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 M [])
                (TypedTerm.var0 S []))))
          (TypedTerm.appClosed (pushIgnoreUnary impl)
            (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.var0 M [])
              (TypedTerm.pair (.keepLeft (.keepRight .nil))
                (TypedTerm.inj2 .unit (TypedTerm.var0 A []))
                (TypedTerm.var0 S []))))))

theorem normPushUnary_stackTape_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (o : Option (tpSem A))
    (s : tpSem impl.S) (st : Cslib.Turing.StackTape (tpSem A))
    (hv : Vq s) (hi : Iq s = encodeStackTape st) (hlt : st.length < Bq) :
    ∃ s' : tpSem impl.S,
      (normPushUnary impl).sem () (mVal q d, (optToSum o, s)) = (mVal q d, s') ∧
      Vq s' ∧ Iq s' = encodeStackTape (Cslib.Turing.StackTape.cons o st) := by
  have hLenIq : (Iq s).length < Bq := by
    rw [hi, encodeStackTape_length]
    exact hlt
  cases o with
  | some a =>
    obtain ⟨s', hp, hv', hi'⟩ := pushIgnoreUnary_spec hSpec (Sum.inr a) s hv hLenIq
    refine ⟨s', ?_, hv', ?_⟩
    · simp [normPushUnary, optToSum, hp]
    · rw [hi', hi]
      simp [encodeStackTape, optToSum]
  | none =>
    rcases st with ⟨_ | ⟨hd, tl⟩, hlast⟩
    · have hNil : Iq s = [] := by simpa [encodeStackTape] using hi
      have hPop := hSpec.pop_nil s hv hNil
      refine ⟨s, ?_, hv, ?_⟩
      · simp [normPushUnary, normPushBlankUnary, optToSum, hPop]
      · simpa [encodeStackTape, Cslib.Turing.StackTape.cons] using hNil
    · have hCons : Iq s = optToSum hd :: tl.map optToSum := by
        simpa [encodeStackTape] using hi
      obtain ⟨s₁, hPop, hv₁, hi₁⟩ := hSpec.pop_cons s (optToSum hd) (tl.map optToSum) hv hCons
      have hlt₁ : (Iq s₁).length < Bq := by
        rw [hi₁]
        simp only [List.length_map, hCons, List.length_cons] at hLenIq ⊢
        omega
      obtain ⟨s₂, hp₁, hv₂, hi₂⟩ := pushIgnoreUnary_spec hSpec (optToSum hd) s₁ hv₁ hlt₁
      have hlt₂ : (Iq s₂).length < Bq := by
        rw [hi₂, hi₁, ← hCons]
        exact hLenIq
      obtain ⟨s₃, hp₂, hv₃, hi₃⟩ := pushIgnoreUnary_spec hSpec (Sum.inl ()) s₂ hv₂ hlt₂
      refine ⟨s₃, ?_, hv₃, ?_⟩
      · have hNone : (optToSum (none : Option (tpSem A))) = Sum.inl () := rfl
        rw [hNone]
        simp only [normPushUnary, normPushBlankUnary, TypedTerm.sem_lam, TypedTerm.sem_letp,
          TypedTerm.sem_case, TypedTerm.sem_dropHead, TypedTerm.sem_appClosed, TypedTerm.sem_app,
          TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_inj1, TypedTerm.sem_null,
          BoundedStackImpl.popTyped_sem, ctxSemSplit_cons_false, ctxSemSplit_cons_true,
          ctxSemSplit_empty, hPop, hp₁, hp₂]
      · rw [hi₃, hi₂, hi₁]
        simp [encodeStackTape, Cslib.Turing.StackTape.cons, optToSum]

/-! ## Section 3: Chunked Initial Tape Loading -/

/-- LFPL carrier `S ⊗ (TapeSym A ⊗ S)` encoding `(left, head, right)` of a `BiTape`. -/
@[reducible, expose] def TapeCarrier (A S : Ty) : Ty :=
  .tensor S (.tensor (TapeSym A) S)

/-- Representation invariant linking `tv : tpSem (TapeCarrier A impl.S)` to
`t : Cslib.Turing.BiTape (tpSem A)`. -/
@[expose] def ValidBiTape {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    (Vq : tpSem impl.S → Prop) (Iq : tpSem impl.S → List (tpSem (TapeSym A)))
    (t : Cslib.Turing.BiTape (tpSem A)) (tv : tpSem (TapeCarrier A impl.S)) : Prop :=
  Vq tv.1 ∧ Iq tv.1 = encodeStackTape t.left ∧
  tv.2.1 = optToSum t.head ∧
  Vq tv.2.2 ∧ Iq tv.2.2 = encodeStackTape t.right

/-- Pushing all `j` elements of `tuplePow j A` (wrapped in `Sum.inr`) onto `impl.S` in forward
list order. -/
noncomputable def pushTupleInrUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    ∀ j : ℕ, TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor (tuplePow j A) impl.S))
      (.tensor (unitListPow d) impl.S))
  | 0 =>
      let M := unitListPow d
      let S := impl.S
      TypedTerm.lam (.tensor M (.tensor .unit S)) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor .unit S)])
          (TypedTerm.var0 (.tensor M (.tensor .unit S)) [])
          (TypedTerm.letp (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 (.tensor .unit S) [])
            (TypedTerm.dropHead .unit
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 M [])
                (TypedTerm.var0 S []))))
  | j + 1 =>
      let M := unitListPow d
      let S := impl.S
      let Tup := tuplePow (j + 1) A
      let recPush := pushTupleInrUnary impl j
      TypedTerm.lam (.tensor M (.tensor Tup S)) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor Tup S)])
          (TypedTerm.var0 (.tensor M (.tensor Tup S)) [])
          (TypedTerm.letp (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 (.tensor Tup S) [])
            (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
              (TypedTerm.var0 Tup [])
              (TypedTerm.letp (.keepRight (.keepLeft (.keepLeft (.keepLeft .nil))))
                (TypedTerm.appClosed recPush
                  (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 (tuplePow j A) [])
                      (TypedTerm.var0 S []))))
                (TypedTerm.appClosed (pushIgnoreUnary impl)
                  (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (.keepRight (.keepLeft .nil))
                      (TypedTerm.inj2 .unit (TypedTerm.var0 A []))
                      (TypedTerm.var0 S [])))))))

theorem pushTupleInrUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) :
    ∀ (j : ℕ) (tup : tpSem (tuplePow j A)) (s : tpSem impl.S),
      Vq s → j + (Iq s).length ≤ Bq →
      ∃ s' : tpSem impl.S,
        (pushTupleInrUnary impl j).sem () (mVal q d, (tup, s)) = (mVal q d, s') ∧
        Vq s' ∧ Iq s' = (tupleToList tup).map Sum.inr ++ Iq s
  | 0, (), s, hv, _ =>
      ⟨s, by simp [pushTupleInrUnary], hv, by simp [tupleToList]⟩
  | j + 1, (a, rest), s, hv, hle => by
      have hRestLe : j + (Iq s).length ≤ Bq := by omega
      obtain ⟨s₁, hpRest, hv₁, hi₁⟩ := pushTupleInrUnary_spec hSpec j rest s hv hRestLe
      have hLt : (Iq s₁).length < Bq := by
        rw [hi₁]
        simp only [List.length_append, List.length_map, tupleToList_length]
        omega
      obtain ⟨s₂, hpHead, hv₂, hi₂⟩ := pushIgnoreUnary_spec hSpec (Sum.inr a) s₁ hv₁ hLt
      refine ⟨s₂, ?_, hv₂, ?_⟩
      · simp [pushTupleInrUnary, hpRest, hpHead]
      · rw [hi₂, hi₁]
        rfl

/-- Flattened length of a list of `(d + 1)`-tuples. -/
private theorem flatten_map_tupleToList_length {d : ℕ} {A : Ty}
    (cs : List (tpSem (tuplePow (d + 1) A))) :
    (cs.map tupleToList).flatten.length = cs.length * (d + 1) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, tupleToList_length,
      ih, List.length_cons]
    ring

/-- Pushing a list of `(d + 1)`-tuples onto `impl.empty`, harvesting one diamond per chunk into
`q_diam : L(1)`. -/
noncomputable def pushChunksUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.list (tuplePow (d + 1) A)))
      (.tensor (unitListPow d) (.tensor impl.S (.list .unit)))) :=
  let M := unitListPow d
  let S := impl.S
  let Tup := tuplePow (d + 1) A
  let Acc := Ty.tensor M (.tensor S (.list .unit))
  have hsp3 : Split3By ⟨[true, false], [true]⟩
      ([Ty.list .unit, Ty.diam] : Ctx) [Ty.diam] [] [Ty.list .unit] :=
    ⟨[Ty.list .unit], .keepRight (.keepLeft .nil), .keepRight .nil⟩
  let stepChunks : TypedTerm [.diam, Tup, Acc] Acc :=
    TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 Acc [])
      (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
        (TypedTerm.var0 (.tensor S (.list .unit)) [])
        (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft (.keepRight (.keepLeft .nil)))))
          (TypedTerm.appClosed (pushTupleInrUnary impl (d + 1))
            (TypedTerm.pair (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.var0 M [])
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 Tup [])
                (TypedTerm.var0 S []))))
          (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
              (TypedTerm.var0 S [])
              (TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.null [])
                (TypedTerm.var0 (.list .unit) []))))))
  TypedTerm.lam (.tensor M (.list Tup)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.list Tup)])
      (TypedTerm.var0 (.tensor M (.list Tup)) [])
      (TypedTerm.lrec (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.list Tup) [])
        (TypedTerm.pair (SplitBy.allLeft [M])
          (TypedTerm.var0 M [])
          (TypedTerm.pair .nil impl.emptyTyped (TypedTerm.nil .unit [])))
        stepChunks)

theorem pushChunksUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (chunks : List (tpSem (tuplePow (d + 1) A)))
    (hCap : chunks.length * (d + 1) ≤ Bq) :
    ∃ s' : tpSem impl.S,
      (pushChunksUnary impl).sem () (mVal q d, chunks) =
        (mVal q d, (s', List.replicate chunks.length ())) ∧
      Vq s' ∧ Iq s' = ((chunks.map tupleToList).flatten).map Sum.inr := by
  let M := unitListPow d
  let Tup := tuplePow (d + 1) A
  let AccSem := tpSem M × (tpSem impl.S × List Unit)
  let stepFn : tpSem Tup → AccSem → AccSem := fun tup acc =>
    let res := (pushTupleInrUnary impl (d + 1)).sem () (acc.1, (tup, acc.2.1))
    (res.1, (res.2, () :: acc.2.2))
  have hSem : ∀ cs : List (tpSem Tup),
      (pushChunksUnary impl).sem () (mVal q d, cs) =
        listIter cs (mVal q d, (impl.emptySem, [])) stepFn := by
    intro cs
    simp only [pushChunksUnary, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_lrec,
      TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_nil, TypedTerm.sem_appClosed,
      TypedTerm.sem_cons, TypedTerm.sem_null, BoundedStackImpl.emptyTyped_sem,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
      ctxSemSplit3_mk_simp]
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [listIter_cons, ih, stepFn]
  rw [hSem chunks]
  induction chunks with
  | nil =>
    exact ⟨impl.emptySem, rfl, hSpec.empty_valid, by simp [hSpec.empty_items]⟩
  | cons c cs ih =>
    simp only [List.length_cons] at hCap
    have hCapCs : cs.length * (d + 1) ≤ Bq := by
      have : cs.length * (d + 1) ≤ (cs.length + 1) * (d + 1) :=
        Nat.mul_le_mul_right (d + 1) (Nat.le_succ _)
      omega
    obtain ⟨s₁, hIterCs, hv₁, hi₁⟩ := ih hCapCs
    have hLeOne : (d + 1) + (Iq s₁).length ≤ Bq := by
      rw [hi₁, List.length_map, flatten_map_tupleToList_length]
      have hMul : (cs.length + 1) * (d + 1) = (d + 1) + cs.length * (d + 1) := by ring
      omega
    obtain ⟨s₂, hp, hv₂, hi₂⟩ := pushTupleInrUnary_spec hSpec (d + 1) c s₁ hv₁ hLeOne
    refine ⟨s₂, ?_, hv₂, ?_⟩
    · rw [listIter_cons, hIterCs]
      simp [stepFn, hp, List.replicate_succ]
    · rw [hi₂, hi₁]
      simp [List.map_append]

/-- Pushing remainder elements `rem : L(A)` onto an existing stack `s₀`, harvesting one diamond per
element into `rem_diam : L(1)`. -/
noncomputable def pushRemUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor impl.S (.list A)))
      (.tensor (unitListPow d) (.tensor impl.S (.list .unit)))) :=
  let M := unitListPow d
  let S := impl.S
  let Acc := Ty.tensor M (.tensor S (.list .unit))
  have hsp3 : Split3By ⟨[true, false], [true]⟩
      ([Ty.list .unit, Ty.diam] : Ctx) [Ty.diam] [] [Ty.list .unit] :=
    ⟨[Ty.list .unit], .keepRight (.keepLeft .nil), .keepRight .nil⟩
  let stepRem : TypedTerm [.diam, A, Acc] Acc :=
    TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 Acc [])
      (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
        (TypedTerm.var0 (.tensor S (.list .unit)) [])
        (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft (.keepRight (.keepLeft .nil)))))
          (TypedTerm.appClosed (pushIgnoreUnary impl)
            (TypedTerm.pair (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.var0 M [])
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.inj2 .unit (TypedTerm.var0 A []))
                (TypedTerm.var0 S []))))
          (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
              (TypedTerm.var0 S [])
              (TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.null [])
                (TypedTerm.var0 (.list .unit) []))))))
  TypedTerm.lam (.tensor M (.tensor S (.list A))) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor S (.list A))])
      (TypedTerm.var0 (.tensor M (.tensor S (.list A))) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor S (.list A)) [])
        (TypedTerm.lrec (.keepRight (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (.list A) [])
          (TypedTerm.pair (.keepRight (.keepLeft .nil))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (SplitBy.allLeft [S])
              (TypedTerm.var0 S [])
              (TypedTerm.nil .unit [])))
          stepRem))

theorem pushRemUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (s₀ : tpSem impl.S) (hv₀ : Vq s₀)
    (rem : List (tpSem A)) (hCap : rem.length + (Iq s₀).length ≤ Bq) :
    ∃ s' : tpSem impl.S,
      (pushRemUnary impl).sem () (mVal q d, (s₀, rem)) =
        (mVal q d, (s', List.replicate rem.length ())) ∧
      Vq s' ∧ Iq s' = rem.map Sum.inr ++ Iq s₀ := by
  let M := unitListPow d
  let AccSem := tpSem M × (tpSem impl.S × List Unit)
  let stepFn : tpSem A → AccSem → AccSem := fun a acc =>
    let res := (pushIgnoreUnary impl).sem () (acc.1, (Sum.inr a, acc.2.1))
    (res.1, (res.2, () :: acc.2.2))
  have hSem : ∀ rs : List (tpSem A),
      (pushRemUnary impl).sem () (mVal q d, (s₀, rs)) =
        listIter rs (mVal q d, (s₀, [])) stepFn := by
    intro rs
    simp only [pushRemUnary, TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_lrec,
      TypedTerm.sem_pair, TypedTerm.sem_var0, TypedTerm.sem_nil, TypedTerm.sem_appClosed,
      TypedTerm.sem_inj2, TypedTerm.sem_cons, TypedTerm.sem_null,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
      ctxSemSplit3_mk_simp]
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      simp only [listIter_cons, ih, stepFn]
  rw [hSem rem]
  induction rem with
  | nil =>
    exact ⟨s₀, rfl, hv₀, by simp⟩
  | cons a rs ih =>
    simp only [List.length_cons] at hCap
    obtain ⟨s₁, hIterRs, hv₁, hi₁⟩ := ih (by omega)
    have hLt : (Iq s₁).length < Bq := by
      rw [hi₁, List.length_append, List.length_map]
      omega
    obtain ⟨s₂, hp, hv₂, hi₂⟩ := pushIgnoreUnary_spec hSpec (Sum.inr a) s₁ hv₁ hLt
    refine ⟨s₂, ?_, hv₂, ?_⟩
    · rw [listIter_cons, hIterRs]
      simp [stepFn, hp, List.replicate_succ]
    · rw [hi₂, hi₁]
      rfl

/-- Converting a loaded input stack `s_all` (`Iq s_all = xs.map Sum.inr`) into the initial
`TapeCarrier` `(impl.empty, (head₀, s_right₀))` representing `BiTape.mk₁ xs`. -/
noncomputable def initTapeFromStackUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) impl.S)
      (.tensor (unitListPow d) (TapeCarrier A impl.S))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  TypedTerm.lam (.tensor M S) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M S])
      (TypedTerm.appClosed (normPopUnary impl) (TypedTerm.var0 (.tensor M S) []))
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor S TS) [])
        (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
          (TypedTerm.var0 M [])
          (TypedTerm.pair (SplitBy.allRight [S, TS])
            impl.emptyTyped
            (TypedTerm.pair (.keepRight (.keepLeft .nil))
              (TypedTerm.var0 TS [])
              (TypedTerm.var0 S [])))))

theorem initTapeFromStackUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (xs : List (tpSem A))
    (sAll : tpSem impl.S) (hv : Vq sAll) (hi : Iq sAll = xs.map Sum.inr) :
    ∃ tv₀ : tpSem (TapeCarrier A impl.S),
      (initTapeFromStackUnary impl).sem () (mVal q d, sAll) = (mVal q d, tv₀) ∧
      ValidBiTape Vq Iq (Cslib.Turing.BiTape.mk₁ xs) tv₀ := by
  obtain ⟨sR, hPop, hvR, hiR⟩ := normPopUnary_list_spec hSpec sAll hv
  refine ⟨(impl.emptySem, (headOrBlank (Iq sAll), sR)), ?_, ?_⟩
  · simp [initTapeFromStackUnary, hPop]
  · cases xs with
    | nil =>
      simp only [List.map_nil] at hi
      refine ⟨hSpec.empty_valid, ?_, ?_, hvR, ?_⟩
      · simp [hSpec.empty_items, Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.nil]
      · simp [hi, headOrBlank, Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.nil, optToSum]
      · simp [hiR, hi, Cslib.Turing.BiTape.mk₁, Cslib.Turing.BiTape.nil]
    | cons x xt =>
      simp only [List.map_cons] at hi
      refine ⟨hSpec.empty_valid, ?_, ?_, hvR, ?_⟩
      · simp [hSpec.empty_items, Cslib.Turing.BiTape.mk₁]
      · simp [hi, headOrBlank, Cslib.Turing.BiTape.mk₁, optToSum]
      · simp [hiR, hi, Cslib.Turing.BiTape.mk₁]

/-! ## Section 4: One-Step and Polynomially Iterated Turing Machine Simulation -/

/-- Applying a stay action (`dir = none`): `(m, (wr, (sL, sR))) ↦ (m, (sL, (wr, sR)))`. -/
private def applyStayUnary {d : ℕ} {A S : Ty} :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor (TapeSym A) (.tensor S S)))
      (.tensor (unitListPow d) (TapeCarrier A S))) :=
  let M := unitListPow d
  let TS := TapeSym A
  TypedTerm.lam (.tensor M (.tensor TS (.tensor S S))) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor TS (.tensor S S))])
      (TypedTerm.var0 (.tensor M (.tensor TS (.tensor S S))) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor TS (.tensor S S)) [])
        (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (.tensor S S) [])
          (TypedTerm.pair (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
              (TypedTerm.var0 S [])
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 TS [])
                (TypedTerm.var0 S []))))))

/-- Applying a left move (`dir = some .left`): pushes `wr` onto `sR`, pops `(sL', h')` from `sL`,
and returns `(m, (sL', (h', sR')))`. -/
private noncomputable def applyMoveLeftUnary {d : ℕ} {A : Ty}
    (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor (TapeSym A) (.tensor impl.S impl.S)))
      (.tensor (unitListPow d) (TapeCarrier A impl.S))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  TypedTerm.lam (.tensor M (.tensor TS (.tensor S S))) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor TS (.tensor S S))])
      (TypedTerm.var0 (.tensor M (.tensor TS (.tensor S S))) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor TS (.tensor S S)) [])
        (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (.tensor S S) [])
          (TypedTerm.letp (.keepRight (.keepLeft (.keepLeft (.keepLeft .nil))))
            (TypedTerm.appClosed (normPushUnary impl)
              (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
                (TypedTerm.var0 M [])
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 TS [])
                  (TypedTerm.var0 S []))))
            (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed (normPopUnary impl)
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 S [])))
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                (TypedTerm.var0 (.tensor S TS) [])
                (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                    (TypedTerm.var0 S [])
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 TS [])
                      (TypedTerm.var0 S [])))))))))

/-- Applying a right move (`dir = some .right`): pushes `wr` onto `sL`, pops `(sR', h')` from
`sR`, and returns `(m, (sL', (h', sR')))`. -/
private noncomputable def applyMoveRightUnary {d : ℕ} {A : Ty}
    (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow (.tensor (unitListPow d) (.tensor (TapeSym A) (.tensor impl.S impl.S)))
      (.tensor (unitListPow d) (TapeCarrier A impl.S))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  TypedTerm.lam (.tensor M (.tensor TS (.tensor S S))) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor TS (.tensor S S))])
      (TypedTerm.var0 (.tensor M (.tensor TS (.tensor S S))) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor TS (.tensor S S)) [])
        (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (.tensor S S) [])
          (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft (.keepLeft .nil))))
            (TypedTerm.appClosed (normPushUnary impl)
              (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
                (TypedTerm.var0 M [])
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 TS [])
                  (TypedTerm.var0 S []))))
            (TypedTerm.letp (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed (normPopUnary impl)
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.var0 S [])))
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                (TypedTerm.var0 (.tensor S TS) [])
                (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight .nil))))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
                    (TypedTerm.var0 S [])
                    (TypedTerm.pair (.keepRight (.keepLeft .nil))
                      (TypedTerm.var0 TS [])
                      (TypedTerm.var0 S [])))))))))

/-- Dispatching `(wr, dir)` across stay, left-move, and right-move on `(sL, sR)`. -/
noncomputable def applyStmtUnary {d : ℕ} {A : Ty} (impl : BoundedStackImpl d (TapeSym A)) :
    TypedTerm [] (.arrow
      (.tensor (unitListPow d) (.tensor (.tensor (TapeSym A) MoveTy) (.tensor impl.S impl.S)))
      (.tensor (unitListPow d) (TapeCarrier A impl.S))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  let Payload := Ty.tensor M (.tensor TS (.tensor S S))
  let mkPayload : TypedTerm [TS, .tensor S S, M] Payload :=
    TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 M [])
      (TypedTerm.pair (.keepLeft (.keepRight .nil))
        (TypedTerm.var0 TS [])
        (TypedTerm.var0 (.tensor S S) []))
  TypedTerm.lam (.tensor M (.tensor (.tensor TS MoveTy) (.tensor S S))) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor (.tensor TS MoveTy) (.tensor S S))])
      (TypedTerm.var0 (.tensor M (.tensor (.tensor TS MoveTy) (.tensor S S))) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor (.tensor TS MoveTy) (.tensor S S)) [])
        (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.var0 (.tensor TS MoveTy) [])
          (TypedTerm.case (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 MoveTy [])
            (TypedTerm.dropHead .unit (TypedTerm.appClosed applyStayUnary mkPayload))
            (TypedTerm.case (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
              (TypedTerm.var0 (.sum .unit .unit) [])
              (TypedTerm.dropHead .unit
                (TypedTerm.appClosed (applyMoveLeftUnary impl) mkPayload))
              (TypedTerm.dropHead .unit
                (TypedTerm.appClosed (applyMoveRightUnary impl) mkPayload))))))

theorem applyStmtUnary_spec {d : ℕ} {A : Ty} {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq) (t : Cslib.Turing.BiTape (tpSem A))
    (tv : tpSem (TapeCarrier A impl.S)) (hValid : ValidBiTape Vq Iq t tv)
    (hSpace : t.spaceUsed < Bq) (wr : Option (tpSem A)) (dir : Option Turing.Dir) :
    ∃ tv' : tpSem (TapeCarrier A impl.S),
      (applyStmtUnary impl).sem () (mVal q d, ((optToSum wr, optDirToSem dir), (tv.1, tv.2.2))) =
        (mVal q d, tv') ∧
      ValidBiTape Vq Iq ((t.write wr).optionMove dir) tv' := by
  rcases hValid with ⟨hvL, hiL, _, hvR, hiR⟩
  have hLeftLt : t.left.length < Bq := by
    simp only [Cslib.Turing.BiTape.spaceUsed] at hSpace
    omega
  have hRightLt : t.right.length < Bq := by
    simp only [Cslib.Turing.BiTape.spaceUsed] at hSpace
    omega
  cases dir with
  | none =>
    refine ⟨(tv.1, (optToSum wr, tv.2.2)), ?_, ?_⟩
    · simp [applyStmtUnary, applyStayUnary, optDirToSem]
    · exact ⟨hvL, hiL, rfl, hvR, hiR⟩
  | some mv =>
    cases mv with
    | left =>
      obtain ⟨sR', hPushR, hvR', hiR'⟩ :=
        normPushUnary_stackTape_spec hSpec wr tv.2.2 t.right hvR hiR hRightLt
      obtain ⟨sL', hPopL, hvL', hiL'⟩ :=
        normPopUnary_stackTape_spec hSpec tv.1 t.left hvL hiL
      refine ⟨(sL', (optToSum t.left.head, sR')), ?_, ?_⟩
      · simp [applyStmtUnary, applyMoveLeftUnary, optDirToSem, hPushR, hPopL]
      · exact ⟨hvL', hiL', rfl, hvR', hiR'⟩
    | right =>
      obtain ⟨sL', hPushL, hvL', hiL'⟩ :=
        normPushUnary_stackTape_spec hSpec wr tv.1 t.left hvL hiL hLeftLt
      obtain ⟨sR', hPopR, hvR', hiR'⟩ :=
        normPopUnary_stackTape_spec hSpec tv.2.2 t.right hvR hiR
      refine ⟨(sL', (optToSum t.right.head, sR')), ?_, ?_⟩
      · simp [applyStmtUnary, applyMoveRightUnary, optDirToSem, hPushL, hPopR]
      · exact ⟨hvL', hiL', rfl, hvR', hiR'⟩

/-- Totalized transition step on `tm.Cfg`: once in `state = none`, remains stationary. -/
@[expose] def totalStep {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (cfg : tm.Cfg) : tm.Cfg :=
  (tm.step cfg).getD cfg

@[simp]
theorem totalStep_halt {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (t : Cslib.Turing.BiTape Symbol) :
    totalStep tm ⟨none, t⟩ = ⟨none, t⟩ := rfl

theorem totalStep_of_step_some {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    {tm : Cslib.Turing.SingleTapeTM Symbol} {c₁ c₂ : tm.Cfg}
    (h : tm.TransitionRelation c₁ c₂) : totalStep tm c₁ = c₂ := by
  change tm.step c₁ = some c₂ at h
  simp only [totalStep, h, Option.getD_some]

theorem totalStep_some_eq {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (q : tm.State) (t : Cslib.Turing.BiTape Symbol)
    (wr : Option Symbol) (dir : Option Turing.Dir) (nextQ : Option tm.State)
    (h : tm.tr q t.head = (⟨wr, dir⟩, nextQ)) :
    totalStep tm ⟨some q, t⟩ = ⟨nextQ, (t.write wr).optionMove dir⟩ := by
  have hstep : tm.step ⟨some q, t⟩ = some ⟨nextQ, (t.write wr).optionMove dir⟩ := by
    change (match tm.tr q t.head with
      | ⟨⟨wr', dir'⟩, q''⟩ =>
        some (Cslib.Turing.SingleTapeTM.Cfg.mk q'' ((t.write wr').optionMove dir'))) = _
    rw [h]
  simp only [totalStep, hstep, Option.getD_some]

theorem totalStep_spaceUsed_le {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (cfg : tm.Cfg) :
    (totalStep tm cfg).spaceUsed ≤ cfg.spaceUsed + 1 := by
  unfold totalStep
  cases h : tm.step cfg with
  | none =>
    simp
  | some cfg' =>
    exact Cslib.Turing.SingleTapeTM.Cfg.spaceUsed_step cfg cfg' h

theorem iterate_totalStep_spaceUsed_le {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (cfg : tm.Cfg) (i : ℕ) :
    ((totalStep tm)^[i] cfg).spaceUsed ≤ cfg.spaceUsed + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hstep := totalStep_spaceUsed_le tm ((totalStep tm)^[i] cfg)
    omega

theorem iterate_totalStep_halt {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : Cslib.Turing.SingleTapeTM Symbol) (t : Cslib.Turing.BiTape Symbol) (i : ℕ) :
    (totalStep tm)^[i] ⟨none, t⟩ = ⟨none, t⟩ := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Function.iterate_succ_apply', ih]

theorem iterate_totalStep_of_relatesInSteps {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    {tm : Cslib.Turing.SingleTapeTM Symbol} {c₁ c₂ : tm.Cfg} {m : ℕ}
    (h : Relation.RelatesInSteps tm.TransitionRelation c₁ c₂ m) :
    (totalStep tm)^[m] c₁ = c₂ := by
  induction h with
  | refl => rfl
  | tail c' c'' k _ hstep ih =>
    rw [Function.iterate_succ_apply', ih, totalStep_of_step_some hstep]

theorem iterate_totalStep_eq_of_relatesWithinSteps {Symbol : Type} [Inhabited Symbol]
    [Fintype Symbol] {tm : Cslib.Turing.SingleTapeTM Symbol} {c₀ : tm.Cfg}
    {tHalt : Cslib.Turing.BiTape Symbol} {B T : ℕ}
    (hRel : Relation.RelatesWithinSteps tm.TransitionRelation c₀ ⟨none, tHalt⟩ B)
    (hBT : B ≤ T) :
    (totalStep tm)^[T] c₀ = ⟨none, tHalt⟩ := by
  obtain ⟨m, hmB, hmSteps⟩ := hRel
  have hSplit : T = (T - m) + m := by omega
  rw [hSplit, Function.iterate_add_apply, iterate_totalStep_of_relatesInSteps hmSteps,
    iterate_totalStep_halt]

/-- Active-state TM step `(m, (q, (sL, (h, sR)))) ↦ (m, (optQ', tv'))`. -/
private noncomputable def tmStepActiveUnary {d : ℕ} {A StateTy : Ty}
    (impl : BoundedStackImpl d (TapeSym A))
    (trTyped : TypedTerm [] (.arrow (.tensor StateTy (TapeSym A))
      (.tensor (.sum .unit StateTy) (.tensor (TapeSym A) MoveTy)))) :
    TypedTerm [] (.arrow
      (.tensor (unitListPow d) (.tensor StateTy (TapeCarrier A impl.S)))
      (.tensor (unitListPow d) (.tensor (.sum .unit StateTy) (TapeCarrier A impl.S)))) :=
  let M := unitListPow d
  let S := impl.S
  let TS := TapeSym A
  let OptQ := Ty.sum .unit StateTy
  let StmtTy := Ty.tensor TS MoveTy
  TypedTerm.lam (.tensor M (.tensor StateTy (TapeCarrier A S))) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor M (.tensor StateTy (TapeCarrier A S))])
      (TypedTerm.var0 (.tensor M (.tensor StateTy (TapeCarrier A S))) [])
      (TypedTerm.letp (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.tensor StateTy (TapeCarrier A S)) [])
        (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
          (TypedTerm.var0 (TapeCarrier A S) [])
          (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
            (TypedTerm.var0 (.tensor TS S) [])
            (TypedTerm.letp
              (.keepLeft (.keepRight (.keepRight (.keepLeft (.keepRight .nil)))))
              (TypedTerm.appClosed trTyped
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 StateTy [])
                  (TypedTerm.var0 TS [])))
              (TypedTerm.letp
                (.keepRight (.keepLeft (.keepLeft (.keepLeft (.keepLeft .nil)))))
                (TypedTerm.appClosed (applyStmtUnary impl)
                  (TypedTerm.pair (.keepRight (.keepRight (.keepRight (.keepLeft .nil))))
                    (TypedTerm.var0 M [])
                    (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                      (TypedTerm.var0 StmtTy [])
                      (TypedTerm.pair (.keepRight (.keepLeft .nil))
                        (TypedTerm.var0 S [])
                        (TypedTerm.var0 S [])))))
                (TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepRight (.keepLeft .nil))
                    (TypedTerm.var0 OptQ [])
                    (TypedTerm.var0 (TapeCarrier A S) []))))))))

/-- Totalized 1-step TM combinator on `SimState = unitListPow d ⊗ ((1 + StateTy) ⊗ TapeCarrier)`,
lifted to `(SimState ⊗ L(1)) ⊸ (SimState ⊗ L(1))` for `polyIterTyped`. -/
noncomputable def tmStepLiftTyped {d : ℕ} {A StateTy : Ty}
    (impl : BoundedStackImpl d (TapeSym A))
    (trTyped : TypedTerm [] (.arrow (.tensor StateTy (TapeSym A))
      (.tensor (.sum .unit StateTy) (.tensor (TapeSym A) MoveTy)))) :
    TypedTerm [] (.arrow
      (.tensor (.tensor (unitListPow d) (.tensor (.sum .unit StateTy) (TapeCarrier A impl.S)))
        (.list .unit))
      (.tensor (.tensor (unitListPow d) (.tensor (.sum .unit StateTy) (TapeCarrier A impl.S)))
        (.list .unit))) :=
  let M := unitListPow d
  let OptQ := Ty.sum .unit StateTy
  let TC := TapeCarrier A impl.S
  let SimState := Ty.tensor M (.tensor OptQ TC)
  let stepSim : TypedTerm [] (.arrow SimState SimState) :=
    TypedTerm.lam SimState <|
      TypedTerm.letp (SplitBy.allLeft [SimState])
        (TypedTerm.var0 SimState [])
        (TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.tensor OptQ TC) [])
          (TypedTerm.case (.keepLeft (.keepRight (.keepRight .nil)))
            (TypedTerm.var0 OptQ [])
            (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.var0 M [])
              (TypedTerm.pair (.keepLeft (.keepRight .nil))
                (TypedTerm.inj1 StateTy (TypedTerm.var0 .unit []))
                (TypedTerm.var0 TC [])))
            (TypedTerm.appClosed (tmStepActiveUnary impl trTyped)
              (TypedTerm.pair (.keepRight (.keepRight (.keepLeft .nil)))
                (TypedTerm.var0 M [])
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 StateTy [])
                  (TypedTerm.var0 TC []))))))
  TypedTerm.lam (.tensor SimState (.list .unit)) <|
    TypedTerm.letp (SplitBy.allLeft [Ty.tensor SimState (.list .unit)])
      (TypedTerm.var0 (.tensor SimState (.list .unit)) [])
      (TypedTerm.pair (.keepLeft (.keepRight .nil))
        (TypedTerm.appClosed stepSim (TypedTerm.var0 SimState []))
        (TypedTerm.var0 (.list .unit) []))

theorem tmStepLiftTyped_spec {d : ℕ} {A : Ty} (hA : DiamFree A)
    {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq)
    [Inhabited (tpSem A)] [Fintype (tpSem A)]
    (tm : Cslib.Turing.SingleTapeTM (tpSem A))
    {mState : ℕ} (eState : tm.State ≃ tpSem (finTy mState)) :
    let StateTy := finTy mState
    let TrIn := Ty.tensor StateTy (TapeSym A)
    let TrOut := Ty.tensor (.sum .unit StateTy) (.tensor (TapeSym A) MoveTy)
    let hTrIn : DiamFree TrIn := .tensor (diamFree_finTy mState) (diamFree_tapeSym hA)
    let hTrOut : DiamFree TrOut :=
      .tensor (.sum .unit (diamFree_finTy mState)) (.tensor (diamFree_tapeSym hA) diamFree_moveTy)
    let trSem : tpSem TrIn → tpSem TrOut := fun ⟨qSem, symSem⟩ =>
      let res := tm.tr (eState.symm qSem) (sumToOpt symSem)
      (encodeOptState eState res.2, (optToSum res.1.symbol, optDirToSem res.1.movement))
    let trTyped := diamFreeFunTyped hTrIn (diamFreeValTyped hTrOut) trSem
    ∀ (cfg : tm.Cfg) (tv : tpSem (TapeCarrier A impl.S)) (u : List Unit),
      ValidBiTape Vq Iq cfg.BiTape tv →
      cfg.spaceUsed < Bq →
      ∃ tv' : tpSem (TapeCarrier A impl.S),
        (tmStepLiftTyped impl trTyped).sem ()
            ((mVal q d, (encodeOptState eState cfg.state, tv)), u) =
          ((mVal q d, (encodeOptState eState (totalStep tm cfg).state, tv')), u) ∧
        ValidBiTape Vq Iq (totalStep tm cfg).BiTape tv' := by
  intro StateTy TrIn TrOut hTrIn hTrOut trSem trTyped cfg tv u hValid hSpace
  have hTrSem : trTyped.sem () = trSem :=
    diamFreeFunTyped_sem hTrIn (diamFreeValTyped hTrOut) (diamFreeValTyped_sem hTrOut) trSem
  rcases cfg with ⟨_ | qCurr, t⟩
  · refine ⟨tv, ?_, hValid⟩
    simp [tmStepLiftTyped, encodeOptState, totalStep]
  · have hHeadEq : tv.2.1 = optToSum t.head := hValid.2.2.1
    generalize hTrCall : tm.tr qCurr t.head = res
    rcases res with ⟨⟨wr, dir⟩, nextQ⟩
    obtain ⟨tv', hApply, hValid'⟩ := applyStmtUnary_spec hSpec t tv hValid hSpace wr dir
    have hStepEq := totalStep_some_eq tm qCurr t wr dir nextQ hTrCall
    refine ⟨tv', ?_, ?_⟩
    · rw [hStepEq]
      simp only [tmStepLiftTyped, tmStepActiveUnary, encodeOptState,
        TypedTerm.sem_lam, TypedTerm.sem_letp, TypedTerm.sem_pair, TypedTerm.sem_var0,
        TypedTerm.sem_case, TypedTerm.sem_appClosed,
        ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty]
      rw [hTrSem]
      simp only [trSem, Equiv.symm_apply_apply, hHeadEq, sumToOpt_optToSum, hTrCall]
      rw [hApply]
      rfl
    · rw [hStepEq]
      exact hValid'

theorem polyIter_tmStepLiftTyped_spec {d : ℕ} {A : Ty} (hA : DiamFree A)
    {impl : BoundedStackImpl d (TapeSym A)}
    {Bq q : ℕ} {Vq : tpSem impl.S → Prop} {Iq : tpSem impl.S → List (tpSem (TapeSym A))}
    (hSpec : impl.SpecAt Bq q Vq Iq)
    [Inhabited (tpSem A)] [Fintype (tpSem A)]
    (tm : Cslib.Turing.SingleTapeTM (tpSem A))
    {mState : ℕ} (eState : tm.State ≃ tpSem (finTy mState))
    (Q : Polynomial ℕ) (cfg₀ : tm.Cfg) (tv₀ : tpSem (TapeCarrier A impl.S))
    (hValid₀ : ValidBiTape Vq Iq cfg₀.BiTape tv₀)
    (hSpaceAll : cfg₀.spaceUsed + Q.eval q < Bq) :
    let StateTy := finTy mState
    let TrIn := Ty.tensor StateTy (TapeSym A)
    let TrOut := Ty.tensor (.sum .unit StateTy) (.tensor (TapeSym A) MoveTy)
    let hTrIn : DiamFree TrIn := .tensor (diamFree_finTy mState) (diamFree_tapeSym hA)
    let hTrOut : DiamFree TrOut :=
      .tensor (.sum .unit (diamFree_finTy mState)) (.tensor (diamFree_tapeSym hA) diamFree_moveTy)
    let trSem : tpSem TrIn → tpSem TrOut := fun ⟨qSem, symSem⟩ =>
      let res := tm.tr (eState.symm qSem) (sumToOpt symSem)
      (encodeOptState eState res.2, (optToSum res.1.symbol, optDirToSem res.1.movement))
    let trTyped := diamFreeFunTyped hTrIn (diamFreeValTyped hTrOut) trSem
    let u := List.replicate q ()
    ∃ tvEnd : tpSem (TapeCarrier A impl.S),
      (polyIterTyped (tmStepLiftTyped impl trTyped) Q).sem ()
          ((mVal q d, (encodeOptState eState cfg₀.state, tv₀)), u) =
        ((mVal q d, (encodeOptState eState ((totalStep tm)^[Q.eval q] cfg₀).state, tvEnd)), u) ∧
      ValidBiTape Vq Iq ((totalStep tm)^[Q.eval q] cfg₀).BiTape tvEnd := by
  intro StateTy TrIn TrOut hTrIn hTrOut trSem trTyped u
  have hLenU : u.length = q := List.length_replicate
  rw [polyIterTyped_sem, hLenU]
  suffices ∀ i : ℕ, i ≤ Q.eval q →
      ∃ tv_i : tpSem (TapeCarrier A impl.S),
        ((tmStepLiftTyped impl trTyped).sem ())^[i]
            ((mVal q d, (encodeOptState eState cfg₀.state, tv₀)), u) =
          ((mVal q d, (encodeOptState eState ((totalStep tm)^[i] cfg₀).state, tv_i)), u) ∧
        ValidBiTape Vq Iq ((totalStep tm)^[i] cfg₀).BiTape tv_i by
    exact this (Q.eval q) le_rfl
  intro i hi
  induction i with
  | zero =>
    exact ⟨tv₀, rfl, hValid₀⟩
  | succ i ih =>
    obtain ⟨tv_i, hIter_i, hValid_i⟩ := ih (by omega)
    have hSp_i : ((totalStep tm)^[i] cfg₀).spaceUsed < Bq := by
      have hBound := iterate_totalStep_spaceUsed_le tm cfg₀ i
      omega
    obtain ⟨tv_next, hOne, hValid_next⟩ :=
      tmStepLiftTyped_spec hA hSpec tm eState ((totalStep tm)^[i] cfg₀) tv_i u hValid_i hSp_i
    refine ⟨tv_next, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hIter_i, hOne, Function.iterate_succ_apply']
    · simpa only [Function.iterate_succ_apply'] using hValid_next

end LFPL

end Papers.arxiv_2605_12893
