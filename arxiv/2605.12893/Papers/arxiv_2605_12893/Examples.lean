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

public import Papers.arxiv_2605_12893.Syntax
import Mathlib.Tactic

/-!
# LFPL Example Programs and Contraction (Section 2.4 & Section 2.5)

This module formalizes Subsections 2.4 (`sec:lfpl-examples`) and 2.5 (`Contraction`) of
Glover and Hoffmann, *"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), under standard
Lean axioms:

* Example 2.1 (`example:reverse`): linear-time `revAppend` and `reverse`.
* List `append` (`sections/lfpl.tex:20-22`).
* Example 2.2 (`example:list-case`): list folding/unfolding `lfold` and `lunfold`.
* Example 2.3 (`example:susp`): diamond-extracting list suspension `susp` (and padded suspension
  `suspPad` used in the inductive bounded-stack construction).
* Section 2.5: contraction `dup` on diamond-free types.
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPL

/-- Example 2.1 (`sections/lfpl.tex:87-145`):
Closed linear-time reverse-append term `revAppend : L(A) ⊸ L(A) ⊸ L(A)`. -/
def revAppendTyped (A : Ty) : TypedTerm [] (.arrow (.list A) (.arrow (.list A) (.list A))) :=
  TypedTerm.lam (.list A) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list A])
      (TypedTerm.var0 (.list A) [])
      (TypedTerm.lam (.list A) (TypedTerm.var0 (.list A) []))
      (TypedTerm.lam (.list A) <|
        have hspApp : SplitBy [true, true, true, false]
            ([Ty.list A, Ty.diam, A, Ty.arrow (.list A) (.list A)] : Ctx)
            [Ty.arrow (.list A) (.list A)] [Ty.list A, Ty.diam, A] :=
          .keepRight (.keepRight (.keepRight (.keepLeft .nil)))
        have hspCons : Split3By ⟨[true, false, true], [true, false]⟩
            ([Ty.list A, Ty.diam, A] : Ctx) [Ty.diam] [A] [Ty.list A] :=
          ⟨[Ty.list A, A],
            .keepRight (.keepLeft (.keepRight .nil)),
            .keepRight (.keepLeft .nil)⟩
        TypedTerm.app hspApp
          (TypedTerm.var0 (.arrow (.list A) (.list A)) [])
          (TypedTerm.cons hspCons
            (TypedTerm.var0 .diam [])
            (TypedTerm.var0 A [])
            (TypedTerm.var0 (.list A) [])))

/-- Underlying syntax of `revAppend` (`sections/lfpl.tex:101`). -/
abbrev revAppendTerm (A : Ty) : Term := (revAppendTyped A).term

@[simp]
theorem revAppendTerm_eq (A : Ty) :
    revAppendTerm A =
      .lam (.list A)
        (.lrec [false] (.var 0)
          (.lam (.list A) (.var 0))
          (.lam (.list A)
            (.app [true, true, true, false] (.var 0)
              (.cons ⟨[true, false, true], [true, false]⟩ (.var 0) (.var 0) (.var 0))))) := by
  simp [revAppendTerm, revAppendTyped]

/-- Typing derivation `· ⊢ revAppend : L(A) ⊸ L(A) ⊸ L(A)`. -/
theorem revAppend_hasType (A : Ty) :
    HasType [] (revAppendTerm A) (.arrow (.list A) (.arrow (.list A) (.list A))) :=
  (revAppendTyped A).hasType

/-- Semantic evaluation of `revAppendTyped`. -/
theorem revAppendTyped_sem (A : Ty) (xs ys : List (tpSem A)) :
    (revAppendTyped A).sem () xs ys = xs.reverse ++ ys := by
  have h : (revAppendTyped A).sem () xs = fun zs => xs.reverse ++ zs := by
    simp only [revAppendTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_allLeft,
      TypedTerm.sem_var0]
    induction xs with
    | nil =>
      funext zs
      simp
    | cons x xs ih =>
      funext zs
      rw [listIter_cons, ih]
      simp [List.reverse_cons, List.append_assoc]
  exact congrFun h ys

/-- Semantic evaluation of `revAppend` (`sections/lfpl.tex:91-94`):
`⟦revAppend⟧(·) xs ys = xs.reverse ++ ys`. -/
@[simp]
theorem revAppend_sem (A : Ty) (xs ys : List (tpSem A)) :
    termSem (revAppend_hasType A) () xs ys = xs.reverse ++ ys := by
  have hEq : termSem (revAppend_hasType A) () = (revAppendTyped A).sem () :=
    TypedTerm.termSem_eq (revAppendTyped A) ()
  rw [hEq]
  exact revAppendTyped_sem A xs ys

/-- Example 2.1 (`sections/lfpl.tex:96-97`):
Closed linear-time list reversal `reverse : L(A) ⊸ L(A)`. -/
def reverseTyped (A : Ty) : TypedTerm [] (.arrow (.list A) (.list A)) :=
  TypedTerm.lam (.list A) <|
    TypedTerm.app (SplitBy.allLeft [Ty.list A])
      (TypedTerm.appClosed (revAppendTyped A) (TypedTerm.var0 (.list A) []))
      (TypedTerm.nil A [])

/-- Underlying syntax of `reverse`. -/
abbrev reverseTerm (A : Ty) : Term := (reverseTyped A).term

@[simp]
theorem reverseTerm_eq (A : Ty) :
    reverseTerm A =
      .lam (.list A)
        (.app [false]
          (.app [true] (revAppendTerm A) (.var 0))
          (.nil A)) := by
  simp [reverseTerm, reverseTyped]

/-- Typing derivation `· ⊢ reverse : L(A) ⊸ L(A)` (`sections/lfpl.tex:144`). -/
theorem reverse_hasType (A : Ty) :
    HasType [] (reverseTerm A) (.arrow (.list A) (.list A)) :=
  (reverseTyped A).hasType

/-- Semantic evaluation of `reverseTyped`. -/
theorem reverseTyped_sem (A : Ty) (xs : List (tpSem A)) :
    (reverseTyped A).sem () xs = xs.reverse := by
  simp [reverseTyped, revAppendTyped_sem]

/-- Semantic correctness of `reverse` (`sections/lfpl.tex:144`):
`⟦reverse⟧(·) xs = xs.reverse`. -/
@[simp]
theorem reverse_sem (A : Ty) (xs : List (tpSem A)) :
    termSem (reverse_hasType A) () xs = xs.reverse := by
  have hEq : termSem (reverse_hasType A) () = (reverseTyped A).sem () :=
    TypedTerm.termSem_eq (reverseTyped A) ()
  rw [hEq]
  exact reverseTyped_sem A xs

/-- Closed list-append combinator `append : L(A) ⊸ L(A) ⊸ L(A)` (`sections/lfpl.tex:20-22`). -/
def appendTyped (A : Ty) : TypedTerm [] (.arrow (.list A) (.arrow (.list A) (.list A))) :=
  TypedTerm.lam (.list A) <|
    TypedTerm.lam (.list A) <|
      TypedTerm.lrec (.keepRight (.keepLeft .nil))
        (TypedTerm.var0 (.list A) [])
        (TypedTerm.var0 (.list A) [])
        (TypedTerm.cons (Split3By.append [Ty.diam] [A] [Ty.list A])
          (TypedTerm.var0 .diam [])
          (TypedTerm.var0 A [])
          (TypedTerm.var0 (.list A) []))

@[simp]
theorem append_sem (A : Ty) (xs ys : List (tpSem A)) :
    (appendTyped A).sem () xs ys = xs ++ ys := by
  simp only [appendTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_cons_true,
    ctxSemSplit_cons_false, ctxSemSplit_empty, TypedTerm.sem_var0]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [listIter_cons, ih]
    simp

/-- Example 2.2 (`sections/lfpl.tex:151-155`):
`lfold : 1 + (⋄ ⊗ (A ⊗ L(A))) ⊸ L(A)`. -/
def lfoldTyped (A : Ty) :
    TypedTerm [] (.arrow (.sum .unit (.tensor .diam (.tensor A (.list A)))) (.list A)) :=
  let unrollTy := Ty.sum .unit (.tensor .diam (.tensor A (.list A)))
  TypedTerm.lam unrollTy <|
    TypedTerm.case (SplitBy.allLeft [unrollTy])
      (TypedTerm.var0 unrollTy [])
      (TypedTerm.nil A [Ty.unit])
      (TypedTerm.letp (SplitBy.allLeft [Ty.tensor .diam (.tensor A (.list A))])
        (TypedTerm.var0 (.tensor .diam (.tensor A (.list A))) [])
        (TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 (.tensor A (.list A)) [])
          (have hsp3 : Split3By ⟨[true, true, false], [false, true]⟩
              ([A, Ty.list A, Ty.diam] : Ctx) [Ty.diam] [A] [Ty.list A] :=
            ⟨[A, Ty.list A], .keepRight (.keepRight (.keepLeft .nil)), .keepLeft (.keepRight .nil)⟩
          TypedTerm.cons hsp3
            (TypedTerm.var0 .diam [])
            (TypedTerm.var0 A [])
            (TypedTerm.var0 (.list A) []))))

/-- Underlying syntax of `lfold`. -/
abbrev lfoldTerm (A : Ty) : Term := (lfoldTyped A).term

/-- Typing derivation `· ⊢ lfold : 1 + (⋄ ⊗ (A ⊗ L(A))) ⊸ L(A)`. -/
theorem lfold_hasType (A : Ty) :
    HasType [] (lfoldTerm A)
      (.arrow (.sum .unit (.tensor .diam (.tensor A (.list A)))) (.list A)) :=
  (lfoldTyped A).hasType

theorem lfoldTyped_sem_inl (A : Ty) (u : Unit) :
    (lfoldTyped A).sem () (Sum.inl u) = [] := by
  simp [lfoldTyped]

theorem lfoldTyped_sem_inr (A : Ty) (d : Unit) (x : tpSem A) (xs : List (tpSem A)) :
    (lfoldTyped A).sem () (Sum.inr (d, (x, xs))) = x :: xs := by
  simp [lfoldTyped]

theorem lfold_sem_inl (A : Ty) (u : Unit) :
    termSem (lfold_hasType A) () (Sum.inl u) = [] := by
  have hEq : termSem (lfold_hasType A) () = (lfoldTyped A).sem () :=
    TypedTerm.termSem_eq (lfoldTyped A) ()
  rw [hEq]
  exact lfoldTyped_sem_inl A u

theorem lfold_sem_inr (A : Ty) (d : Unit) (x : tpSem A) (xs : List (tpSem A)) :
    termSem (lfold_hasType A) () (Sum.inr (d, (x, xs))) = x :: xs := by
  have hEq : termSem (lfold_hasType A) () = (lfoldTyped A).sem () :=
    TypedTerm.termSem_eq (lfoldTyped A) ()
  rw [hEq]
  exact lfoldTyped_sem_inr A d x xs

/-- Example 2.2 (`sections/lfpl.tex:156-160`):
`lunfold : L(A) ⊸ 1 + (⋄ ⊗ (A ⊗ L(A)))`. -/
def lunfoldTyped (A : Ty) :
    TypedTerm [] (.arrow (.list A) (.sum .unit (.tensor .diam (.tensor A (.list A))))) :=
  let unrollTy := Ty.sum .unit (.tensor .diam (.tensor A (.list A)))
  TypedTerm.lam (.list A) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list A])
      (TypedTerm.var0 (.list A) [])
      (TypedTerm.inj1 (.tensor .diam (.tensor A (.list A))) (TypedTerm.null []))
      (TypedTerm.inj2 .unit <|
        TypedTerm.pair (.keepLeft (.keepRight (.keepRight .nil)))
          (TypedTerm.var0 .diam [])
          (TypedTerm.pair (.keepLeft (.keepRight .nil))
            (TypedTerm.var0 A [])
            (TypedTerm.appClosed (lfoldTyped A) (TypedTerm.var0 unrollTy []))))

/-- Underlying syntax of `lunfold`. -/
abbrev lunfoldTerm (A : Ty) : Term := (lunfoldTyped A).term

/-- Typing derivation `· ⊢ lunfold : L(A) ⊸ 1 + (⋄ ⊗ (A ⊗ L(A)))`. -/
theorem lunfold_hasType (A : Ty) :
    HasType [] (lunfoldTerm A)
      (.arrow (.list A) (.sum .unit (.tensor .diam (.tensor A (.list A))))) :=
  (lunfoldTyped A).hasType

theorem lunfoldTyped_sem_nil (A : Ty) :
    (lunfoldTyped A).sem () [] = Sum.inl () := by
  simp [lunfoldTyped]

theorem lunfoldTyped_sem_cons (A : Ty) (x : tpSem A) (xs : List (tpSem A)) :
    (lunfoldTyped A).sem () (x :: xs) = Sum.inr ((), (x, xs)) := by
  induction xs generalizing x with
  | nil =>
    simp only [lunfoldTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_allLeft,
      TypedTerm.sem_var0, listIter_cons, listIter_nil, TypedTerm.sem_inj1, TypedTerm.sem_null,
      TypedTerm.sem_inj2, TypedTerm.sem_pair, ctxSemSplit_cons_false, ctxSemSplit_cons_true,
      TypedTerm.sem_appClosed]
    rw [lfoldTyped_sem_inl A ()]
  | cons y ys ih =>
    have ih' : (lunfoldTyped A).sem () (y :: ys) = Sum.inr ((), (y, ys)) := ih y
    simp only [lunfoldTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_allLeft,
      TypedTerm.sem_var0] at ih' ⊢
    rw [listIter_cons, ih']
    simp only [TypedTerm.sem_inj2, TypedTerm.sem_pair, ctxSemSplit_cons_false,
      ctxSemSplit_cons_true, TypedTerm.sem_var0, TypedTerm.sem_appClosed]
    rw [lfoldTyped_sem_inr A () y ys]

@[simp]
theorem lunfold_sem_nil (A : Ty) :
    termSem (lunfold_hasType A) () [] = Sum.inl () := by
  have hEq : termSem (lunfold_hasType A) () = (lunfoldTyped A).sem () :=
    TypedTerm.termSem_eq (lunfoldTyped A) ()
  rw [hEq]
  exact lunfoldTyped_sem_nil A

@[simp]
theorem lunfold_sem_cons (A : Ty) (x : tpSem A) (xs : List (tpSem A)) :
    termSem (lunfold_hasType A) () (x :: xs) = Sum.inr ((), (x, xs)) := by
  have hEq : termSem (lunfold_hasType A) () = (lunfoldTyped A).sem () :=
    TypedTerm.termSem_eq (lunfoldTyped A) ()
  rw [hEq]
  exact lunfoldTyped_sem_cons A x xs

/-- Helper recursion describing the un-suspension function produced by `suspWithBaseTyped`. -/
@[expose] def suspUnroll {α : Type*} (base : List Unit → List α) : List α → List Unit → List α
  | [], ns => base ns
  | _ :: _, [] => []
  | x :: xs, () :: ns => x :: suspUnroll base xs ns

@[simp]
theorem suspUnroll_nil {α : Type*} (base : List Unit → List α) (ns : List Unit) :
    suspUnroll base [] ns = base ns := rfl

@[simp]
theorem suspUnroll_cons_nil {α : Type*} (base : List Unit → List α) (x : α) (xs : List α) :
    suspUnroll base (x :: xs) [] = [] := rfl

@[simp]
theorem suspUnroll_cons_cons {α : Type*} (base : List Unit → List α) (x : α) (xs : List α)
    (ns : List Unit) :
    suspUnroll base (x :: xs) (() :: ns) = x :: suspUnroll base xs ns := rfl

/-- Generalized list suspension `suspWithBase baseF : L(A) ⊸ ((L(1) ⊸ L(A)) ⊗ L(1))` using a
closed base function `baseF : L(1) ⊸ L(A)` when the suspended list ends. -/
def suspWithBaseTyped {A : Ty} (baseF : TypedTerm [] (.arrow (.list .unit) (.list A))) :
    TypedTerm [] (.arrow (.list A) (.tensor (.arrow (.list .unit) (.list A)) (.list .unit))) :=
  let resTy := Ty.tensor (.arrow (.list .unit) (.list A)) (.list .unit)
  TypedTerm.lam (.list A) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list A])
      (TypedTerm.var0 (.list A) [])
      (TypedTerm.pair .nil baseF (TypedTerm.nil .unit []))
      (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
        (TypedTerm.var0 resTy [])
        (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepLeft .nil))))
          (TypedTerm.lam (.list .unit) <|
            TypedTerm.case (.keepLeft (.keepRight (.keepRight .nil)))
              (TypedTerm.appClosed (lunfoldTyped .unit) (TypedTerm.var0 (.list .unit) []))
              (TypedTerm.nil A [Ty.unit, Ty.arrow (.list .unit) (.list A), A])
              (TypedTerm.letp (.keepLeft (.keepRight (.keepRight .nil)))
                (TypedTerm.var0 (.tensor .diam (.tensor .unit (.list .unit))) [])
                (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
                  (TypedTerm.var0 (.tensor .unit (.list .unit)) [])
                  (TypedTerm.dropHead .unit <|
                    have hsp3 : Split3By ⟨[true, false, true, true], [true, true, false]⟩
                        ([Ty.list .unit, Ty.diam, Ty.arrow (.list .unit) (.list A), A] : Ctx)
                        [Ty.diam] [A] [Ty.list .unit, Ty.arrow (.list .unit) (.list A)] :=
                      ⟨[Ty.list .unit, Ty.arrow (.list .unit) (.list A), A],
                        .keepRight (.keepLeft (.keepRight (.keepRight .nil))),
                        .keepRight (.keepRight (.keepLeft .nil))⟩
                    TypedTerm.cons hsp3
                      (TypedTerm.var0 .diam [])
                      (TypedTerm.var0 A [])
                      (TypedTerm.app (.keepRight (.keepLeft .nil))
                        (TypedTerm.var0 (.arrow (.list .unit) (.list A)) [])
                        (TypedTerm.var0 (.list .unit) []))))))
          (have hspR : Split3By ⟨[true, false], [true]⟩
              ([Ty.list .unit, Ty.diam] : Ctx) [Ty.diam] [] [Ty.list .unit] :=
            ⟨[Ty.list .unit], .keepRight (.keepLeft .nil), .keepRight .nil⟩
          TypedTerm.cons hspR
            (TypedTerm.var0 .diam [])
            (TypedTerm.null [])
            (TypedTerm.var0 (.list .unit) []))))

/-- Semantic characterization of `suspWithBaseTyped`. -/
theorem suspWithBase_sem {A : Ty} (baseF : TypedTerm [] (.arrow (.list .unit) (.list A)))
    (xs : List (tpSem A)) :
    (suspWithBaseTyped baseF).sem () xs =
      (suspUnroll (baseF.sem ()) xs, List.replicate xs.length ()) := by
  simp only [suspWithBaseTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_allLeft,
    TypedTerm.sem_var0]
  induction xs with
  | nil =>
    ext1
    · funext ns; simp
    · simp
  | cons x xs ih =>
    rw [listIter_cons, ih]
    ext1
    · funext ns
      cases ns with
      | nil =>
        simp only [TypedTerm.sem_letp, ctxSemSplit_cons_true, ctxSemSplit_cons_false,
          ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_pair, TypedTerm.sem_cons,
          ctxSemSplit3_mk_simp, TypedTerm.sem_null, TypedTerm.sem_lam, TypedTerm.sem_case,
          TypedTerm.sem_appClosed, TypedTerm.sem_nil, TypedTerm.sem_dropHead, TypedTerm.sem_app,
          suspUnroll_cons_nil]
        rw [lunfoldTyped_sem_nil Ty.unit]
      | cons u ns' =>
        cases u
        simp only [TypedTerm.sem_letp, ctxSemSplit_cons_true, ctxSemSplit_cons_false,
          ctxSemSplit_empty, TypedTerm.sem_var0, TypedTerm.sem_pair, TypedTerm.sem_cons,
          ctxSemSplit3_mk_simp, TypedTerm.sem_null, TypedTerm.sem_lam, TypedTerm.sem_case,
          TypedTerm.sem_appClosed, TypedTerm.sem_nil, TypedTerm.sem_dropHead, TypedTerm.sem_app,
          suspUnroll_cons_cons]
        rw [lunfoldTyped_sem_cons Ty.unit () ns']
    · simp [List.replicate_succ]

/-- Example 2.3 (`sections/lfpl.tex:163-176`):
Closed list-suspension term `susp : L(A) ⊸ ((L(1) ⊸ L(A)) ⊗ L(1))`. -/
def suspTyped (A : Ty) :
    TypedTerm [] (.arrow (.list A) (.tensor (.arrow (.list .unit) (.list A)) (.list .unit))) :=
  suspWithBaseTyped (TypedTerm.lam (.list .unit) (TypedTerm.nil A [Ty.list .unit]))

/-- Underlying syntax of `susp`. -/
abbrev suspTerm (A : Ty) : Term := (suspTyped A).term

/-- Typing derivation `· ⊢ susp : L(A) ⊸ ((L(1) ⊸ L(A)) ⊗ L(1))`. -/
theorem susp_hasType (A : Ty) :
    HasType [] (suspTerm A)
      (.arrow (.list A) (.tensor (.arrow (.list .unit) (.list A)) (.list .unit))) :=
  (suspTyped A).hasType

/-- Semantic correctness of `susp` (`sections/lfpl.tex:175`):
if `(f, m) = ⟦susp⟧(·)(xs)`, then `m = List.replicate xs.length ()` and `f(m) = xs`. -/
theorem susp_sem_spec (A : Ty) (xs : List (tpSem A)) :
    let p := termSem (susp_hasType A) () xs
    p.2 = List.replicate xs.length () ∧
      (∀ n : List Unit, xs.length ≤ n.length → p.1 n = xs) ∧
      p.1 p.2 = xs := by
  have hbase : (TypedTerm.lam (.list .unit) (TypedTerm.nil A [Ty.list .unit])).sem () =
      fun _ => [] := by
    funext ns; simp
  have hEq : termSem (susp_hasType A) () xs =
      (suspUnroll (fun _ => []) xs, List.replicate xs.length ()) := by
    have h1 : termSem (susp_hasType A) () = (suspTyped A).sem () :=
      TypedTerm.termSem_eq (suspTyped A) ()
    rw [h1, suspTyped, suspWithBase_sem, hbase]
  dsimp only
  rw [hEq]
  have hge : ∀ (ys : List (tpSem A)) (n : List Unit),
      ys.length ≤ n.length → suspUnroll (fun _ => []) ys n = ys := by
    intro ys
    induction ys with
    | nil => intro _ _; rfl
    | cons y ys ih =>
      intro n hn
      cases n with
      | nil => simp at hn
      | cons u ns =>
        cases u
        simp only [List.length_cons, Nat.add_le_add_iff_right] at hn
        exact congrArg (y :: ·) (ih ns hn)
  exact ⟨rfl, hge xs, hge xs _ (by simp)⟩

/-- Constant-fill map `replicateConst pad : L(1) ⊸ L(A)` mapping `r : L(1)` to
`List.replicate r.length ⟦pad⟧` for any closed `[] ⊢ pad : A`. -/
def replicateConstTyped {A : Ty} (pad : TypedTerm [] A) :
    TypedTerm [] (.arrow (.list .unit) (.list A)) :=
  TypedTerm.lam (.list .unit) <|
    TypedTerm.lrec (SplitBy.allLeft [Ty.list .unit])
      (TypedTerm.var0 (.list .unit) [])
      (TypedTerm.nil A [])
      (TypedTerm.cons (Split3By.append [Ty.diam] [Ty.unit] [Ty.list A])
        (TypedTerm.var0 .diam [])
        (TypedTerm.ofClosed pad [Ty.unit])
        (TypedTerm.var0 (.list A) []))

@[simp]
theorem replicateConst_sem {A : Ty} (pad : TypedTerm [] A) (r : List Unit) :
    (replicateConstTyped pad).sem () r = List.replicate r.length (pad.sem ()) := by
  simp only [replicateConstTyped, TypedTerm.sem_lam, TypedTerm.sem_lrec, ctxSemSplit_allLeft,
    TypedTerm.sem_var0, TypedTerm.sem_nil]
  induction r with
  | nil => simp
  | cons u rs ih =>
    cases u
    rw [listIter_cons, ih]
    simp [List.replicate_succ]

/-- Padded suspension `suspPad pad : L(A) ⊸ ((L(1) ⊸ L(A)) ⊗ L(1))` using `replicateConst pad`
as base, ensuring `(suspPad pad (replicate k ⟦pad⟧)).1 = replicateConst pad` as functions for
every `k : ℕ` simultaneously. -/
def suspPadTyped {A : Ty} (pad : TypedTerm [] A) :
    TypedTerm [] (.arrow (.list A) (.tensor (.arrow (.list .unit) (.list A)) (.list .unit))) :=
  suspWithBaseTyped (replicateConstTyped pad)

theorem suspPad_snd {A : Ty} (pad : TypedTerm [] A) (xs : List (tpSem A)) :
    ((suspPadTyped pad).sem () xs).2 = List.replicate xs.length () := by
  unfold suspPadTyped
  rw [suspWithBase_sem]

theorem suspPad_apply_replicate {A : Ty} (pad : TypedTerm [] A) (xs : List (tpSem A)) :
    ((suspPadTyped pad).sem () xs).1 (List.replicate xs.length ()) = xs := by
  unfold suspPadTyped
  rw [suspWithBase_sem]
  dsimp only
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ, suspUnroll_cons_cons, ih]

theorem suspPad_replicate_fst {A : Ty} (pad : TypedTerm [] A) (k : ℕ) :
    ((suspPadTyped pad).sem () (List.replicate k (pad.sem ()))).1 =
      (replicateConstTyped pad).sem () := by
  unfold suspPadTyped
  rw [suspWithBase_sem]
  dsimp only
  induction k with
  | zero => rfl
  | succ k ih =>
    funext ns
    cases ns with
    | nil =>
      rw [List.replicate_succ, suspUnroll_cons_nil, replicateConst_sem]
      rfl
    | cons u ns' =>
      cases u
      have ih' := congrFun ih ns'
      rw [List.replicate_succ, suspUnroll_cons_cons, ih', replicateConst_sem, replicateConst_sem,
        List.length_cons, List.replicate_succ]

/-- Section 2.5 (`sections/lfpl.tex:190`): contraction combinator `dup : A ⊸ A ⊗ A` for any
diamond-free type `A`. -/
def dupTyped : ∀ {A : Ty}, DiamFree A → TypedTerm [] (.arrow A (.tensor A A))
  | .diam, h => nomatch h
  | .unit, _ =>
      TypedTerm.lam .unit <|
        TypedTerm.pair (SplitBy.allLeft [Ty.unit])
          (TypedTerm.null [Ty.unit])
          (TypedTerm.null [])
  | .sum A₁ A₂, h =>
      let d₁ := dupTyped h.sum_inv.1
      let d₂ := dupTyped h.sum_inv.2
      TypedTerm.lam (.sum A₁ A₂) <|
        TypedTerm.case (SplitBy.allLeft [Ty.sum A₁ A₂])
          (TypedTerm.var0 (.sum A₁ A₂) [])
          (TypedTerm.letp (SplitBy.allLeft [A₁])
            (TypedTerm.appClosed d₁ (TypedTerm.var0 A₁ []))
            (TypedTerm.pair (.keepLeft (.keepRight .nil))
              (TypedTerm.inj1 A₂ (TypedTerm.var0 A₁ []))
              (TypedTerm.inj1 A₂ (TypedTerm.var0 A₁ []))))
          (TypedTerm.letp (SplitBy.allLeft [A₂])
            (TypedTerm.appClosed d₂ (TypedTerm.var0 A₂ []))
            (TypedTerm.pair (.keepLeft (.keepRight .nil))
              (TypedTerm.inj2 A₁ (TypedTerm.var0 A₂ []))
              (TypedTerm.inj2 A₁ (TypedTerm.var0 A₂ []))))
  | .tensor A₁ A₂, h =>
      let d₁ := dupTyped h.tensor_inv.1
      let d₂ := dupTyped h.tensor_inv.2
      TypedTerm.lam (.tensor A₁ A₂) <|
        TypedTerm.letp (SplitBy.allLeft [Ty.tensor A₁ A₂])
          (TypedTerm.var0 (.tensor A₁ A₂) [])
          (TypedTerm.letp (.keepLeft (.keepRight .nil))
            (TypedTerm.appClosed d₁ (TypedTerm.var0 A₁ []))
            (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed d₂ (TypedTerm.var0 A₂ []))
              (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft (.keepRight .nil))))
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 A₁ [])
                  (TypedTerm.var0 A₂ []))
                (TypedTerm.pair (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 A₁ [])
                  (TypedTerm.var0 A₂ [])))))
  | .arrow _ _, h => nomatch h
  | .list _, h => nomatch h

/-- Underlying syntax of `dup` (`sections/lfpl.tex:190`). -/
abbrev dupTerm {A : Ty} (hA : DiamFree A) : Term := (dupTyped hA).term

/-- Typing derivation `· ⊢ dup_A : A ⊸ A ⊗ A`. -/
theorem dup_hasType {A : Ty} (hA : DiamFree A) :
    HasType [] (dupTerm hA) (.arrow A (.tensor A A)) :=
  (dupTyped hA).hasType

theorem dupTyped_sem {A : Ty} (hA : DiamFree A) (x : tpSem A) :
    (dupTyped hA).sem () x = (x, x) := by
  induction hA with
  | unit =>
    cases x
    simp [dupTyped]
  | sum h₁ h₂ ih₁ ih₂ =>
    cases x with
    | inl x₁ => simp [dupTyped, ih₁]
    | inr x₂ => simp [dupTyped, ih₂]
  | tensor h₁ h₂ ih₁ ih₂ =>
    rcases x with ⟨x₁, x₂⟩
    simp [dupTyped, ih₁, ih₂]

/-- Semantic correctness of `dup` (`sections/lfpl.tex:190`): `⟦dup_A⟧(·)(x) = (x, x)`. -/
@[simp]
theorem dup_sem {A : Ty} (hA : DiamFree A) (x : tpSem A) :
    termSem (dup_hasType hA) () x = (x, x) := by
  have hEq : termSem (dup_hasType hA) () = (dupTyped hA).sem () :=
    TypedTerm.termSem_eq (dupTyped hA) ()
  rw [hEq]
  exact dupTyped_sem hA x

end LFPL

end Papers.arxiv_2605_12893
