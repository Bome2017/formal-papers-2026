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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Papers.arxiv_2605_12893.BoundedStack
import Mathlib.Tactic

/-!
# LFPL Inductive, Monomial, Weakened, and Polynomial Bounded Stacks (Section 3.2)

This module formalizes the inductive and polynomial stack constructions of Subsection 3.2
(`sec:completeness-bounded-stack-implementation`) of Glover and Hoffmann,
*"LFPL: Revisited and Mechanized"* (`arXiv:2605.12893`), under standard Lean axioms:

* Lemma 3.4 (`stack_inductive`): `(k + 1)`-stack on
  `L(1) ⊸ L(S)` with `B'(n) = n * B(n)`.
* Lemma 3.5 (`stack_monomial`): monomial `k`-stack with
  `B(n) = c * n ^ k`.
* Lemma 3.6 (`stack_weakened`): weakened `(k + 1)`-stack with
  unchanged bound `B`.
* Lemma 3.8 (`stack_polynomial`): polynomial `k`-stack bounded by
  `P : Polynomial ℕ` of degree `k` (and `natDegree ≤ k`).
-/

public section

namespace Papers.arxiv_2605_12893

namespace LFPL

/-- Sub-stack list validity invariant for Lemma 3.4 (`sections/completeness.tex:138`):
`ss = E ++ M ++ F` of length `n`, where every stack in `E` is valid and empty, `M` has length
at most `1` and valid elements, and every stack in `F` is valid and full (`|I s| = B n`). -/
def ValidSubstackList {S : Ty} {α : Type*} (Vn : tpSem S → Prop)
    (In : tpSem S → List α) (Bn n : ℕ) (ss : List (tpSem S)) : Prop :=
  ss.length = n ∧
    ∃ E M F : List (tpSem S),
      ss = E ++ M ++ F ∧
      M.length ≤ 1 ∧
      (∀ s ∈ E, Vn s ∧ In s = []) ∧
      (∀ s ∈ M, Vn s ∧ (In s).length ≤ Bn) ∧
      (∀ s ∈ F, Vn s ∧ (In s).length = Bn)

/-- Right-to-left sub-stack push helper mirroring the `lrec` body of `inductiveStackImpl.push`. -/
@[expose] def pushSubstackRight {M S A : Type*}
    (pushFn : M → A × S → M × (S × (A ⊕ Unit))) :
    List S → M × ((A ⊕ Unit) × List S) → M × ((A ⊕ Unit) × List S) :=
  fun ss base =>
    listIter ss base fun h acc =>
      match acc.2.1 with
      | Sum.inl x =>
        let q := pushFn acc.1 (x, h)
        (q.1, (q.2.2, q.2.1 :: acc.2.2))
      | Sum.inr u =>
        (acc.1, (Sum.inr u, h :: acc.2.2))

@[simp]
theorem pushSubstackRight_nil {M S A : Type*}
    (pushFn : M → A × S → M × (S × (A ⊕ Unit))) (base : M × ((A ⊕ Unit) × List S)) :
    pushSubstackRight pushFn [] base = base := by
  rfl

@[simp]
theorem pushSubstackRight_cons {M S A : Type*}
    (pushFn : M → A × S → M × (S × (A ⊕ Unit))) (h : S) (ss : List S)
    (base : M × ((A ⊕ Unit) × List S)) :
    pushSubstackRight pushFn (h :: ss) base =
      match (pushSubstackRight pushFn ss base).2.1 with
      | Sum.inl x =>
        let q := pushFn (pushSubstackRight pushFn ss base).1 (x, h)
        (q.1, (q.2.2, q.2.1 :: (pushSubstackRight pushFn ss base).2.2))
      | Sum.inr u =>
        ((pushSubstackRight pushFn ss base).1,
          (Sum.inr u, h :: (pushSubstackRight pushFn ss base).2.2)) := by
  rfl

/-- Right-to-left pop helper over reversed sub-stacks mirroring `inductiveStackImpl.pop`. -/
@[expose] def popSubstackRev {M S A : Type*}
    (popFn : M → S → M × (S × (Unit ⊕ A))) :
    List S → M × ((Unit ⊕ A) × List S) → M × ((Unit ⊕ A) × List S) :=
  fun revSs base =>
    listIter revSs base fun h acc =>
      match acc.2.1 with
      | Sum.inl _ =>
        let q := popFn acc.1 h
        (q.1, (q.2.2, q.2.1 :: acc.2.2))
      | Sum.inr a =>
        (acc.1, (Sum.inr a, h :: acc.2.2))

@[simp]
theorem popSubstackRev_nil {M S A : Type*}
    (popFn : M → S → M × (S × (Unit ⊕ A))) (base : M × ((Unit ⊕ A) × List S)) :
    popSubstackRev popFn [] base = base := by
  rfl

@[simp]
theorem popSubstackRev_cons {M S A : Type*}
    (popFn : M → S → M × (S × (Unit ⊕ A))) (h : S) (revSs : List S)
    (base : M × ((Unit ⊕ A) × List S)) :
    popSubstackRev popFn (h :: revSs) base =
      match (popSubstackRev popFn revSs base).2.1 with
      | Sum.inl _ =>
        let q := popFn (popSubstackRev popFn revSs base).1 h
        (q.1, (q.2.2, q.2.1 :: (popSubstackRev popFn revSs base).2.2))
      | Sum.inr a =>
        ((popSubstackRev popFn revSs base).1,
          (Sum.inr a, h :: (popSubstackRev popFn revSs base).2.2)) := by
  rfl

/-- Lemma 3.4 (`sections/completeness.tex:133-136`):
Inductive `(k + 1)`-stack implementation on `S' = L(1) ⊸ L(S)` with bound `B'(n) = n * B(n)`. -/
@[reducible, expose] noncomputable def inductiveStackImpl {k : ℕ} {A : Ty}
    (impl : BoundedStackImpl k A) : BoundedStackImpl (k + 1) A :=
  let S := impl.S
  let S' := Ty.arrow (.list .unit) (.list S)
  let M := unitListPow k
  let M' := unitListPow (k + 1)
  let emptyT : TypedTerm [] S' := replicateConstTyped impl.emptyTyped
  let suspPadT := suspPadTyped impl.emptyTyped
  let AccPush := Ty.tensor M (.tensor (.sum A .unit) (.list S))
  let stepPush : TypedTerm [.diam, S, AccPush] AccPush :=
    TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 AccPush [])
      (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
        (TypedTerm.var0 (.tensor (.sum A .unit) (.list S)) [])
        (TypedTerm.case (.keepLeft (.keepRight (.keepRight (.keepRight (.keepRight .nil)))))
          (TypedTerm.var0 (.sum A .unit) [])
          (have hspPush : SplitBy [false, true, false, true, false]
              ([A, Ty.list S, M, Ty.diam, S] : Ctx) [A, M, S] [Ty.list S, Ty.diam] :=
            .keepLeft (.keepRight (.keepLeft (.keepRight (.keepLeft .nil))))
          TypedTerm.letp hspPush
            (TypedTerm.app (.keepRight (.keepLeft (.keepRight .nil)))
              (TypedTerm.appClosed impl.pushTyped (TypedTerm.var0 M []))
              (TypedTerm.pair (.keepLeft (.keepRight .nil))
                (TypedTerm.var0 A [])
                (TypedTerm.var0 S [])))
            (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
              (TypedTerm.var0 (.tensor S (.sum A .unit)) [])
              (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight (.keepRight .nil)))))
                (TypedTerm.var0 M [])
                (TypedTerm.pair (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
                  (TypedTerm.var0 (.sum A .unit) [])
                  (have hsp3 : Split3By ⟨[true, true, false], [false, true]⟩
                      ([S, Ty.list S, Ty.diam] : Ctx) [Ty.diam] [S] [Ty.list S] :=
                    ⟨[S, Ty.list S],
                      .keepRight (.keepRight (.keepLeft .nil)),
                      .keepLeft (.keepRight .nil)⟩
                  TypedTerm.cons hsp3
                    (TypedTerm.var0 .diam [])
                    (TypedTerm.var0 S [])
                    (TypedTerm.var0 (.list S) []))))))
          (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight (.keepRight .nil)))))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
              (TypedTerm.inj2 A (TypedTerm.var0 .unit []))
              (have hsp3 : Split3By ⟨[true, false, true], [true, false]⟩
                  ([Ty.list S, Ty.diam, S] : Ctx) [Ty.diam] [S] [Ty.list S] :=
                ⟨[Ty.list S, S],
                  .keepRight (.keepLeft (.keepRight .nil)),
                  .keepRight (.keepLeft .nil)⟩
              TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.var0 S [])
                (TypedTerm.var0 (.list S) []))))))
  let pushT : TypedTerm [] (pushSig (k + 1) A S') :=
    TypedTerm.lam M' <|
      TypedTerm.lam (.tensor A S') <|
        TypedTerm.letp (.keepLeft (.keepRight .nil))
          (TypedTerm.var0 (.tensor A S') [])
          (TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
            (TypedTerm.var0 M' [])
            (TypedTerm.letp (SplitBy.allLeft [Ty.list .unit, M, A, S'])
              (TypedTerm.lrec (.keepLeft (.keepRight (.keepRight (.keepLeft .nil))))
                (TypedTerm.app (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 S' [])
                  (TypedTerm.var0 (.list .unit) []))
                (TypedTerm.pair (.keepLeft (.keepRight .nil))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepLeft .nil)
                    (TypedTerm.inj1 .unit (TypedTerm.var0 A []))
                    (TypedTerm.nil S [])))
                stepPush)
              (TypedTerm.letp (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 (.tensor (.sum A .unit) (.list S)) [])
                (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                  (TypedTerm.appClosed suspPadT (TypedTerm.var0 (.list S) []))
                  (TypedTerm.pair (.keepRight (.keepLeft (.keepRight (.keepLeft .nil))))
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 (.list .unit) [])
                      (TypedTerm.var0 M []))
                    (TypedTerm.pair (.keepLeft (.keepRight .nil))
                      (TypedTerm.var0 S' [])
                      (TypedTerm.var0 (.sum A .unit) [])))))))
  let AccPop := Ty.tensor M (.tensor (.sum .unit A) (.list S))
  let stepPop : TypedTerm [.diam, S, AccPop] AccPop :=
    TypedTerm.letp (.keepRight (.keepRight (.keepLeft .nil)))
      (TypedTerm.var0 AccPop [])
      (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
        (TypedTerm.var0 (.tensor (.sum .unit A) (.list S)) [])
        (TypedTerm.case (.keepLeft (.keepRight (.keepRight (.keepRight (.keepRight .nil)))))
          (TypedTerm.var0 (.sum .unit A) [])
          (TypedTerm.dropHead .unit <|
            have hspPop : SplitBy [true, false, true, false]
                ([Ty.list S, M, Ty.diam, S] : Ctx) [M, S] [Ty.list S, Ty.diam] :=
              .keepRight (.keepLeft (.keepRight (.keepLeft .nil)))
            TypedTerm.letp hspPop
              (TypedTerm.app (.keepLeft (.keepRight .nil))
                (TypedTerm.appClosed impl.popTyped (TypedTerm.var0 M []))
                (TypedTerm.var0 S []))
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
                (TypedTerm.var0 (.tensor S (.sum .unit A)) [])
                (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight (.keepRight .nil)))))
                  (TypedTerm.var0 M [])
                  (TypedTerm.pair (.keepRight (.keepLeft (.keepRight (.keepRight .nil))))
                    (TypedTerm.var0 (.sum .unit A) [])
                    (have hsp3 : Split3By ⟨[true, true, false], [false, true]⟩
                        ([S, Ty.list S, Ty.diam] : Ctx) [Ty.diam] [S] [Ty.list S] :=
                      ⟨[S, Ty.list S],
                        .keepRight (.keepRight (.keepLeft .nil)),
                        .keepLeft (.keepRight .nil)⟩
                    TypedTerm.cons hsp3
                      (TypedTerm.var0 .diam [])
                      (TypedTerm.var0 S [])
                      (TypedTerm.var0 (.list S) []))))))
          (TypedTerm.pair (.keepRight (.keepRight (.keepLeft (.keepRight (.keepRight .nil)))))
            (TypedTerm.var0 M [])
            (TypedTerm.pair (.keepLeft (.keepRight (.keepRight (.keepRight .nil))))
              (TypedTerm.inj2 .unit (TypedTerm.var0 A []))
              (have hsp3 : Split3By ⟨[true, false, true], [true, false]⟩
                  ([Ty.list S, Ty.diam, S] : Ctx) [Ty.diam] [S] [Ty.list S] :=
                ⟨[Ty.list S, S],
                  .keepRight (.keepLeft (.keepRight .nil)),
                  .keepRight (.keepLeft .nil)⟩
              TypedTerm.cons hsp3
                (TypedTerm.var0 .diam [])
                (TypedTerm.var0 S [])
                (TypedTerm.var0 (.list S) []))))))
  let popT : TypedTerm [] (popSig (k + 1) A S') :=
    TypedTerm.lam M' <|
      TypedTerm.lam S' <|
        TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 M' [])
          (TypedTerm.letp (SplitBy.allLeft [Ty.list .unit, M, S'])
            (TypedTerm.lrec (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.appClosed (reverseTyped S)
                (TypedTerm.app (.keepRight (.keepLeft .nil))
                  (TypedTerm.var0 S' [])
                  (TypedTerm.var0 (.list .unit) [])))
              (TypedTerm.pair (SplitBy.allLeft [M])
                (TypedTerm.var0 M [])
                (TypedTerm.pair .nil
                  (TypedTerm.inj1 A (TypedTerm.null []))
                  (TypedTerm.nil S [])))
              stepPop)
            (TypedTerm.letp (.keepRight (.keepLeft .nil))
              (TypedTerm.var0 (.tensor (.sum .unit A) (.list S)) [])
              (TypedTerm.letp (.keepRight (.keepLeft (.keepRight .nil)))
                (TypedTerm.appClosed suspPadT
                  (TypedTerm.appClosed (reverseTyped S) (TypedTerm.var0 (.list S) [])))
                (TypedTerm.pair (.keepRight (.keepLeft (.keepRight (.keepLeft .nil))))
                  (TypedTerm.pair (.keepLeft (.keepRight .nil))
                    (TypedTerm.var0 (.list .unit) [])
                    (TypedTerm.var0 M []))
                  (TypedTerm.pair (.keepLeft (.keepRight .nil))
                    (TypedTerm.var0 S' [])
                    (TypedTerm.var0 (.sum .unit A) []))))))
  BoundedStackImpl.ofTyped emptyT pushT popT

/-- Full sub-stack list push lemma: if every element in `F` is valid and full (`|In s| = Bn`),
`pushSubstackRight` leaves `F` untouched and keeps `Sum.inl x`. -/
private theorem pushSubstackRight_allFull {k : ℕ} {A : Ty} {impl : BoundedStackImpl k A}
    {Bn n : ℕ} {Vn : tpSem impl.S → Prop} {In : tpSem impl.S → List (tpSem A)}
    (hSpec : impl.SpecAt Bn n Vn In) (x : tpSem A) (F : List (tpSem impl.S))
    (hF : ∀ s ∈ F, Vn s ∧ (In s).length = Bn) :
    pushSubstackRight impl.pushSem F (mVal n k, (Sum.inl x, [])) =
      (mVal n k, (Sum.inl x, F)) := by
  induction F with
  | nil => rfl
  | cons f fs ih =>
    have hf := hF f List.mem_cons_self
    have hfs : ∀ s ∈ fs, Vn s ∧ (In s).length = Bn :=
      fun s hs => hF s (List.mem_cons_of_mem f hs)
    rw [pushSubstackRight_cons, ih hfs]
    dsimp only
    rw [hSpec.push_full x f hf.1 hf.2]

/-- Once `status = Sum.inr ()`, `pushSubstackRight` prepends `E` untouched. -/
private theorem pushSubstackRight_done {M S A : Type*}
    (pushFn : M → A × S → M × (S × (A ⊕ Unit)))
    (E : List S) (m : M) (u : Unit) (accL : List S) :
    pushSubstackRight pushFn E (m, (Sum.inr u, accL)) =
      (m, (Sum.inr u, E ++ accL)) := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    rw [pushSubstackRight_cons, ih]
    rfl

/-- Appending lemma for `pushSubstackRight`. -/
private theorem pushSubstackRight_append {M S A : Type*}
    (pushFn : M → A × S → M × (S × (A ⊕ Unit)))
    (xs ys : List S) (base : M × ((A ⊕ Unit) × List S)) :
    pushSubstackRight pushFn (xs ++ ys) base =
      pushSubstackRight pushFn xs (pushSubstackRight pushFn ys base) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, pushSubstackRight_cons, ih]

/-- Appending lemma for `popSubstackRev`. -/
private theorem popSubstackRev_append {M S A : Type*}
    (popFn : M → S → M × (S × (Unit ⊕ A)))
    (xs ys : List S) (base : M × ((Unit ⊕ A) × List S)) :
    popSubstackRev popFn (xs ++ ys) base =
      popSubstackRev popFn xs (popSubstackRev popFn ys base) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, popSubstackRev_cons, ih]

/-- Empty sub-stacks at the front (`E.reverse` at the right of `ss.reverse`) leave `Sum.inl ()`
and accumulate `E.reverse`. -/
private theorem popSubstackRev_allEmpty {k : ℕ} {A : Ty} {impl : BoundedStackImpl k A}
    {Bn n : ℕ} {Vn : tpSem impl.S → Prop} {In : tpSem impl.S → List (tpSem A)}
    (hSpec : impl.SpecAt Bn n Vn In) (E : List (tpSem impl.S))
    (hE : ∀ s ∈ E, Vn s ∧ In s = []) :
    popSubstackRev impl.popSem E.reverse (mVal n k, (Sum.inl (), [])) =
      (mVal n k, (Sum.inl (), E.reverse)) := by
  induction E using List.reverseRecOn with
  | nil => rfl
  | append_singleton es e ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    have he := hE e (by simp)
    have hes : ∀ s ∈ es, Vn s ∧ In s = [] := fun s hs => hE s (by simp [hs])
    rw [popSubstackRev_cons, ih hes]
    dsimp only
    rw [hSpec.pop_nil e he.1 he.2]

/-- Once `status = Sum.inr a`, `popSubstackRev` prepends remaining elements untouched. -/
private theorem popSubstackRev_done {M S A : Type*}
    (popFn : M → S → M × (S × (Unit ⊕ A)))
    (xs : List S) (m : M) (a : A) (accL : List S) :
    popSubstackRev popFn xs (m, (Sum.inr a, accL)) =
      (m, (Sum.inr a, xs ++ accL)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [popSubstackRev_cons, ih]
    rfl

/-- Total item count of a full list `F` of sub-stacks each of capacity `Bn`. -/
private theorem flatten_map_length_eq_mul {α β : Type*} (In : α → List β) (Bn : ℕ)
    (F : List α) (hF : ∀ s ∈ F, (In s).length = Bn) :
    ((F.map In).flatten).length = F.length * Bn := by
  induction F with
  | nil => simp
  | cons f fs ih =>
    have hf := hF f List.mem_cons_self
    have hfs := fun s hs => hF s (List.mem_cons_of_mem f hs)
    simp [List.map_cons, List.flatten_cons, hf, ih hfs, Nat.succ_mul, Nat.add_comm]

/-- Total item count of an empty list `E` of sub-stacks is `[]`. -/
private theorem flatten_map_eq_nil {α β : Type*} (In : α → List β)
    (E : List α) (hE : ∀ s ∈ E, In s = []) :
    (E.map In).flatten = [] := by
  induction E with
  | nil => rfl
  | cons e es ih =>
    simp [hE e List.mem_cons_self, ih (fun s hs => hE s (List.mem_cons_of_mem e hs))]

/-- Upper bound on total item count of any `ValidSubstackList`. -/
private theorem validSubstackList_length_le {S : Ty} {α : Type*}
    {Vn : tpSem S → Prop} {In : tpSem S → List α} {Bn n : ℕ} {ss : List (tpSem S)}
    (hv : ValidSubstackList Vn In Bn n ss) :
    ((ss.map In).flatten).length ≤ n * Bn := by
  rcases hv with ⟨hlen, E, M, F, rfl, hMlen, hE, hM, hF⟩
  have hE0 := flatten_map_eq_nil In E (fun s hs => (hE s hs).2)
  have hF0 := flatten_map_length_eq_mul In Bn F (fun s hs => (hF s hs).2)
  cases M with
  | nil =>
    simp only [List.append_nil, List.map_append, List.flatten_append, hE0, List.nil_append]
    rw [hF0]
    have hFl : F.length ≤ n := by
      simp only [List.append_nil, List.length_append] at hlen; omega
    exact Nat.mul_le_mul_right Bn hFl
  | cons m ms =>
    cases ms with
    | nil =>
      have hm := (hM m List.mem_cons_self).2
      simp only [List.map_append, List.flatten_append, hE0, List.nil_append, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
        hF0]
      have hFl : F.length + 1 ≤ n := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
      calc
        (In m).length + F.length * Bn ≤ Bn + F.length * Bn := Nat.add_le_add_right hm _
        _ = (F.length + 1) * Bn := by ring
        _ ≤ n * Bn := Nat.mul_le_mul_right Bn hFl
    | cons _ _ => simp at hMlen

/-- Lemma 3.4 (`sections/completeness.tex:133-136`):
Inductive Stack Construction — from a correct `k`-stack bounded by `B`, constructs a correct
`(k + 1)`-stack bounded by `fun n => n * B n`. -/
theorem stack_inductive {k : ℕ} {A : Ty} {impl : BoundedStackImpl k A}
    {B : ℕ → ℕ} (h : impl.IsCorrect B) :
    ∃ impl' : BoundedStackImpl (k + 1) A, impl'.IsCorrect (fun n => n * B n) := by
  refine ⟨inductiveStackImpl impl, fun n => ?_⟩
  obtain ⟨Vn₀, In, hSpec₀⟩ := h n
  have hSpec := hSpec₀.refineBounded
  let Vn := fun s => Vn₀ s ∧ (In s).length ≤ B n
  let suspPadT := suspPadTyped impl.emptyTyped
  let V' : tpSem (inductiveStackImpl impl).S → Prop :=
    fun s => ∃ ss : List (tpSem impl.S),
      ValidSubstackList Vn In (B n) n ss ∧ s = (suspPadT.sem () ss).1
  let I' : tpSem (inductiveStackImpl impl).S → List (tpSem A) :=
    fun s => ((s (List.replicate n ())).map In).flatten
  refine ⟨V', I', ?_⟩
  have hPushSem : ∀ ℓ m x s,
      (inductiveStackImpl impl).pushSem (ℓ, m) (x, s) =
        let res := pushSubstackRight impl.pushSem (s ℓ) (m, (Sum.inl x, []))
        let sp := suspPadT.sem () res.2.2
        ((sp.2, res.1), (sp.1, res.2.1)) := by
    intro ℓ m x s
    simp only [inductiveStackImpl, BoundedStackImpl.ofTyped_pushSem, TypedTerm.sem_lam,
      TypedTerm.sem_letp, TypedTerm.sem_case, TypedTerm.sem_cons, TypedTerm.sem_inj2,
      ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty, ctxSemSplit3_mk_simp,
      TypedTerm.sem_var0, TypedTerm.sem_lrec, TypedTerm.sem_app,
      TypedTerm.sem_pair, TypedTerm.sem_inj1, TypedTerm.sem_nil, TypedTerm.sem_appClosed,
      BoundedStackImpl.pushTyped_sem]
    refine congrArg
      (fun res : tpSem (unitListPow k) × ((tpSem A ⊕ Unit) × List (tpSem impl.S)) =>
        let sp := (suspPadTyped impl.emptyTyped).sem () res.2.2
        ((sp.2, res.1), (sp.1, res.2.1))) ?_
    induction (s ℓ) with
    | nil => rfl
    | cons hd tl ih =>
      simp only [listIter_cons, pushSubstackRight_cons, ih]
      cases (pushSubstackRight impl.pushSem tl (m, (Sum.inl x, []))).2.1 <;> rfl
  have hPopSem : ∀ ℓ m s,
      (inductiveStackImpl impl).popSem (ℓ, m) s =
        let res := popSubstackRev impl.popSem (s ℓ).reverse (m, (Sum.inl (), []))
        let sp := suspPadT.sem () res.2.2.reverse
        ((sp.2, res.1), (sp.1, res.2.1)) := by
    intro ℓ m s
    simp only [inductiveStackImpl, BoundedStackImpl.ofTyped_popSem, TypedTerm.sem_lam,
      TypedTerm.sem_letp, TypedTerm.sem_case, TypedTerm.sem_cons, TypedTerm.sem_inj2,
      TypedTerm.sem_dropHead, ctxSemSplit_cons_false, ctxSemSplit_cons_true, ctxSemSplit_empty,
      ctxSemSplit3_mk_simp, TypedTerm.sem_var0, TypedTerm.sem_lrec,
      TypedTerm.sem_app, TypedTerm.sem_pair, TypedTerm.sem_inj1, TypedTerm.sem_null,
      TypedTerm.sem_nil, TypedTerm.sem_appClosed, BoundedStackImpl.popTyped_sem, reverseTyped_sem]
    refine congrArg
      (fun res : tpSem (unitListPow k) × ((Unit ⊕ tpSem A) × List (tpSem impl.S)) =>
        let sp := (suspPadTyped impl.emptyTyped).sem () res.2.2.reverse
        ((sp.2, res.1), (sp.1, res.2.1))) ?_
    induction (s ℓ).reverse with
    | nil => rfl
    | cons hd tl ih =>
      simp only [listIter_cons, popSubstackRev_cons, ih]
      cases (popSubstackRev impl.popSem tl (m, (Sum.inl (), []))).2.1 <;> rfl
  refine
    { empty_valid := ?_
      empty_items := ?_
      push_full := ?_
      push_lt := ?_
      pop_nil := ?_
      pop_cons := ?_ }
  · refine ⟨List.replicate n impl.emptySem, ?_, ?_⟩
    · refine ⟨by simp, List.replicate n impl.emptySem, [], [], by simp, by simp, ?_, by simp,
        by simp⟩
      intro s hs
      rw [List.mem_replicate] at hs
      rcases hs with ⟨_, rfl⟩
      exact ⟨hSpec.empty_valid, hSpec.empty_items⟩
    · simp only [inductiveStackImpl, BoundedStackImpl.ofTyped_emptySem]
      have hrep := suspPad_replicate_fst impl.emptyTyped n
      simpa [suspPadT] using hrep.symm
  · simp only [I', inductiveStackImpl, BoundedStackImpl.ofTyped_emptySem, replicateConst_sem,
      BoundedStackImpl.emptyTyped_sem, List.length_replicate]
    exact flatten_map_eq_nil In _ (fun s hs => by
      rw [List.mem_replicate] at hs
      rw [hs.2, hSpec.empty_items])
  · intro x s ⟨ss, hv, hsEq⟩ hfull
    subst hsEq
    have hssEq : (suspPadT.sem () ss).1 (List.replicate n ()) = ss := by
      have h1 := suspPad_apply_replicate impl.emptyTyped ss
      simpa [hv.1, suspPadT] using h1
    simp only [I', hssEq] at hfull
    have hallFull : ∀ si ∈ ss, Vn si ∧ (In si).length = B n := by
      rcases hv with ⟨hlen, E, M, F, rfl, hMlen, hE, hM, hF⟩
      have hE0 := flatten_map_eq_nil In E (fun u hu => (hE u hu).2)
      have hF0 := flatten_map_length_eq_mul In (B n) F (fun u hu => (hF u hu).2)
      by_cases hBn0 : B n = 0
      · intro si hsi
        rw [List.mem_append, List.mem_append] at hsi
        rcases hsi with (hEi | hMi) | hFi
        · exact ⟨(hE si hEi).1, by simp [(hE si hEi).2, hBn0]⟩
        · exact ⟨(hM si hMi).1, by have := (hM si hMi).2; omega⟩
        · exact hF si hFi
      · have hMlenLe : ((M.map In).flatten).length ≤ M.length * B n := by
          cases M with
          | nil => simp
          | cons m ms =>
            cases ms with
            | nil => simpa using (hM m List.mem_cons_self).2
            | cons _ _ => simp at hMlen
        have hTot : ((E ++ M ++ F).map In).flatten.length =
            ((M.map In).flatten).length + F.length * B n := by
          simp [List.map_append, List.flatten_append, hE0, hF0]
        rw [hTot] at hfull
        have hSumLen : E.length + M.length + F.length = n := by
          simpa [List.length_append, Nat.add_assoc] using hlen
        have hMulSum : E.length * B n + M.length * B n + F.length * B n = n * B n := by
          calc
            E.length * B n + M.length * B n + F.length * B n =
                (E.length + M.length + F.length) * B n := by ring
            _ = n * B n := congrArg (· * B n) hSumLen
        have hEB0 : E.length * B n = 0 := by omega
        have hElen0 : E.length = 0 :=
          (Nat.mul_eq_zero.mp hEB0).resolve_right hBn0
        have hEnil : E = [] := List.eq_nil_of_length_eq_zero hElen0
        subst hEnil
        intro si hsi
        simp only [List.nil_append, List.mem_append] at hsi
        rcases hsi with hMi | hFi
        · cases M with
          | nil => simp at hMi
          | cons m ms =>
            cases ms with
            | nil =>
              simp only [List.mem_singleton] at hMi
              subst hMi
              refine ⟨(hM si List.mem_cons_self).1, ?_⟩
              simp only [List.length_cons, List.length_nil] at hSumLen
              simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
                List.append_nil] at hfull
              have hMulSum' : (1 + F.length) * B n = n * B n := by
                have h1 : 1 + F.length = n := by simpa using hSumLen
                rw [h1]
              rw [Nat.add_mul, Nat.one_mul] at hMulSum'
              omega
            | cons _ _ => simp at hMlen
        · exact hF si hFi
    simp only [mVal_succ, hPushSem, hssEq]
    rw [pushSubstackRight_allFull hSpec x ss hallFull]
    dsimp only
    have hsnd := suspPad_snd impl.emptyTyped ss
    rw [show suspPadT = suspPadTyped impl.emptyTyped from rfl, hsnd, hv.1]
  · intro x s ⟨ss, hv, hsEq⟩ hlt
    subst hsEq
    have hssEq : (suspPadT.sem () ss).1 (List.replicate n ()) = ss := by
      have h1 := suspPad_apply_replicate impl.emptyTyped ss
      simpa [hv.1, suspPadT] using h1
    simp only [I', hssEq] at hlt
    rcases hv with ⟨hlen, E, M, F, hdecomp, hMlen, hE, hM, hF⟩
    subst hdecomp
    have hBnPos : 0 < B n := by
      by_contra h0
      have hB0 : B n = 0 := by omega
      rw [hB0, Nat.mul_zero] at hlt
      exact Nat.not_lt_zero _ hlt
    by_cases hMlt : ∃ m, M = [m] ∧ (In m).length < B n
    · rcases hMlt with ⟨m, rfl, hmlt⟩
      have hmV := (hM m List.mem_cons_self).1
      obtain ⟨m', heqm, hvm', him'⟩ := hSpec.push_lt x m hmV hmlt
      let ss' := E ++ [m'] ++ F
      have hlen' : ss'.length = n := by simpa [ss', List.length_append] using hlen
      refine ⟨(suspPadT.sem () ss').1, ?_, ?_, ?_⟩
      · simp only [mVal_succ, hPushSem, hssEq]
        rw [List.append_assoc, pushSubstackRight_append, pushSubstackRight_append]
        rw [pushSubstackRight_allFull hSpec x F hF]
        simp only [pushSubstackRight_cons, pushSubstackRight_nil, heqm, pushSubstackRight_done]
        have hsnd := suspPad_snd impl.emptyTyped ss'
        have hassoc : E ++ (m' :: F) = ss' := by simp [ss', List.append_assoc]
        rw [hassoc]
        rw [show suspPadT = suspPadTyped impl.emptyTyped from rfl, hsnd, hlen']
      · refine ⟨ss', ⟨hlen', E, [m'], F, rfl, by simp, hE, ?_, hF⟩, rfl⟩
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨hvm', by rw [him', List.length_cons]; omega⟩
      · have hss'Eq : (suspPadT.sem () ss').1 (List.replicate n ()) = ss' := by
          have h1 := suspPad_apply_replicate impl.emptyTyped ss'
          simpa [hlen', suspPadT] using h1
        have hE0 := flatten_map_eq_nil In E (fun u hu => (hE u hu).2)
        simp only [I', hss'Eq, hssEq]
        simp [ss', List.map_append, List.flatten_append, hE0, him']
    · let F₁ := M ++ F
      have hF₁ : ∀ u ∈ F₁, Vn u ∧ (In u).length = B n := by
        intro u hu
        rw [List.mem_append] at hu
        rcases hu with hMu | hFu
        · cases M with
          | nil => simp at hMu
          | cons m ms =>
            cases ms with
            | nil =>
              simp only [List.mem_singleton] at hMu
              subst hMu
              have hmV := hM u List.mem_cons_self
              have hge : ¬ (In u).length < B n := fun hc => hMlt ⟨u, rfl, hc⟩
              exact ⟨hmV.1, by omega⟩
            | cons _ _ => simp at hMlen
        · exact hF u hFu
      have hEne : E ≠ [] := by
        intro hEnil
        subst hEnil
        have hF₁len : F₁.length = n := by simpa [F₁] using hlen
        have htot := flatten_map_length_eq_mul In (B n) F₁ (fun u hu => (hF₁ u hu).2)
        simp only [List.nil_append] at hlt
        change ((F₁.map In).flatten).length < n * B n at hlt
        rw [htot, hF₁len] at hlt
        exact Nat.lt_irrefl _ hlt
      rcases List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hEne) with ⟨e, revE', hrev⟩
      let E' := revE'.reverse
      have hEeq : E = E' ++ [e] := by
        have := congrArg List.reverse hrev
        simpa [E'] using this
      subst hEeq
      have he := hE e (by simp)
      have hE' : ∀ u ∈ E', Vn u ∧ In u = [] := fun u hu => hE u (by simp [hu])
      have helen : (In e).length < B n := by simpa [he.2] using hBnPos
      obtain ⟨e', heqe, hve', hie'⟩ := hSpec.push_lt x e he.1 helen
      let ss' := E' ++ [e'] ++ F₁
      have hlen' : ss'.length = n := by
        simpa [ss', F₁, List.length_append, Nat.add_assoc] using hlen
      refine ⟨(suspPadT.sem () ss').1, ?_, ?_, ?_⟩
      · have hssDecomp : E' ++ [e] ++ M ++ F = E' ++ ([e] ++ F₁) := by
          simp [F₁, List.append_assoc]
        simp only [mVal_succ, hPushSem, hssEq]
        rw [hssDecomp, pushSubstackRight_append, pushSubstackRight_append]
        rw [pushSubstackRight_allFull hSpec x F₁ hF₁]
        simp only [pushSubstackRight_cons, pushSubstackRight_nil, heqe, pushSubstackRight_done]
        have hsnd := suspPad_snd impl.emptyTyped ss'
        have hassoc : E' ++ (e' :: F₁) = ss' := by simp [ss', List.append_assoc]
        rw [hassoc, show suspPadT = suspPadTyped impl.emptyTyped from rfl, hsnd, hlen']
      · refine ⟨ss', ⟨hlen', E', [e'], F₁, rfl, by simp, hE', ?_, hF₁⟩, rfl⟩
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        exact ⟨hve', by rw [hie', he.2, List.length_singleton]; omega⟩
      · have hss'Eq : (suspPadT.sem () ss').1 (List.replicate n ()) = ss' := by
          have h1 := suspPad_apply_replicate impl.emptyTyped ss'
          simpa [hlen', suspPadT] using h1
        have hE'0 := flatten_map_eq_nil In E' (fun u hu => (hE' u hu).2)
        have hssF₁ : E' ++ [e] ++ M ++ F = E' ++ [e] ++ F₁ := by simp [F₁, List.append_assoc]
        simp only [I', hss'Eq, hssEq]
        rw [hssF₁]
        simp [ss', List.map_append, List.flatten_append, hE'0, hie', he.2]
  · intro s ⟨ss, hv, hsEq⟩ hnil
    subst hsEq
    have hssEq : (suspPadT.sem () ss).1 (List.replicate n ()) = ss := by
      have h1 := suspPad_apply_replicate impl.emptyTyped ss
      simpa [hv.1, suspPadT] using h1
    simp only [I', hssEq] at hnil
    have hallEmpty : ∀ si ∈ ss, Vn si ∧ In si = [] := by
      intro si hsi
      have hmemV : Vn si := by
        rcases hv with ⟨_, E, M, F, rfl, _, hE, hM, hF⟩
        rw [List.mem_append, List.mem_append] at hsi
        rcases hsi with (hEi | hMi) | hFi
        · exact (hE si hEi).1
        · exact (hM si hMi).1
        · exact (hF si hFi).1
      have hsub : In si = [] := by
        by_contra hne
        obtain ⟨a, _, ha⟩ := List.exists_cons_of_ne_nil hne
        have hmemA : a ∈ ((ss.map In).flatten) :=
          List.mem_flatten.mpr ⟨In si, List.mem_map_of_mem hsi, by simp [ha]⟩
        rw [hnil] at hmemA
        cases hmemA
      exact ⟨hmemV, hsub⟩
    simp only [mVal_succ, hPopSem, hssEq]
    rw [popSubstackRev_allEmpty hSpec ss hallEmpty, List.reverse_reverse]
    have hsnd := suspPad_snd impl.emptyTyped ss
    rw [show suspPadT = suspPadTyped impl.emptyTyped from rfl, hsnd, hv.1]
  · intro s x ℓ ⟨ss, hv, hsEq⟩ hcons
    subst hsEq
    have hssEq : (suspPadT.sem () ss).1 (List.replicate n ()) = ss := by
      have h1 := suspPad_apply_replicate impl.emptyTyped ss
      simpa [hv.1, suspPadT] using h1
    simp only [I', hssEq] at hcons
    rcases hv with ⟨hlen, E, M, F, hdecomp, hMlen, hE, hM, hF⟩
    subst hdecomp
    have hE0 := flatten_map_eq_nil In E (fun u hu => (hE u hu).2)
    by_cases hMne : ∃ m ℓm, M = [m] ∧ In m = x :: ℓm
    · rcases hMne with ⟨m, ℓm, rfl, hmcons⟩
      have hmV := (hM m List.mem_cons_self).1
      obtain ⟨m', heqm, hvm', him'⟩ := hSpec.pop_cons m x ℓm hmV hmcons
      have hℓeq : ℓ = ℓm ++ ((F.map In).flatten) := by
        simp only [List.map_append, List.flatten_append, hE0, List.nil_append, List.map_cons,
          List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hmcons,
          List.cons_append, List.cons.injEq] at hcons
        exact hcons.2.symm
      let ss' := E ++ [m'] ++ F
      have hlen' : ss'.length = n := by simpa [ss', List.length_append] using hlen
      refine ⟨(suspPadT.sem () ss').1, ?_, ?_, ?_⟩
      · have hrev : (E ++ [m] ++ F).reverse = F.reverse ++ ([m] ++ E.reverse) := by
          simp [List.reverse_append, List.append_assoc]
        simp only [mVal_succ, hPopSem, hssEq, hrev]
        rw [popSubstackRev_append, popSubstackRev_append]
        rw [popSubstackRev_allEmpty hSpec E hE]
        simp only [popSubstackRev_cons, popSubstackRev_nil, heqm, popSubstackRev_done]
        have hrevOut : (F.reverse ++ (m' :: E.reverse)).reverse = ss' := by
          simp [ss', List.reverse_append, List.append_assoc]
        rw [hrevOut]
        have hsnd := suspPad_snd impl.emptyTyped ss'
        rw [show suspPadT = suspPadTyped impl.emptyTyped from rfl, hsnd, hlen']
      · refine ⟨ss', ⟨hlen', E, [m'], F, rfl, by simp, hE, ?_, hF⟩, rfl⟩
        intro u hu
        simp only [List.mem_singleton] at hu
        subst hu
        have hmle := (hM m List.mem_cons_self).2
        rw [hmcons, List.length_cons] at hmle
        exact ⟨hvm', by rw [him']; omega⟩
      · have hss'Eq : (suspPadT.sem () ss').1 (List.replicate n ()) = ss' := by
          have h1 := suspPad_apply_replicate impl.emptyTyped ss'
          simpa [hlen', suspPadT] using h1
        simp only [I', hss'Eq]
        simp [ss', List.map_append, List.flatten_append, hE0, him', hℓeq]
    · have hM0 : ∀ u ∈ M, Vn u ∧ In u = [] := by
        intro u hu
        cases M with
        | nil => simp at hu
        | cons m ms =>
          cases ms with
          | nil =>
            simp only [List.mem_singleton] at hu
            subst hu
            have hmV := (hM u List.mem_cons_self).1
            cases hIu : In u with
            | nil => exact ⟨hmV, rfl⟩
            | cons a ℓm =>
              simp only [List.map_append, List.flatten_append, hE0, List.nil_append, List.map_cons,
                List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hIu,
                List.cons_append, List.cons.injEq] at hcons
              rcases hcons with ⟨rfl, _⟩
              exact False.elim (hMne ⟨u, ℓm, rfl, hIu⟩)
          | cons _ _ => simp at hMlen
      let E₁ := E ++ M
      have hE₁ : ∀ u ∈ E₁, Vn u ∧ In u = [] := by
        intro u hu
        rw [List.mem_append] at hu
        exact hu.elim (hE u) (hM0 u)
      have hE₁0 := flatten_map_eq_nil In E₁ (fun u hu => (hE₁ u hu).2)
      cases F with
      | nil =>
        have : ((E ++ M ++ []).map In).flatten = [] := by simpa [E₁] using hE₁0
        rw [this] at hcons
        cases hcons
      | cons f F' =>
        have hf := hF f List.mem_cons_self
        have hF' : ∀ u ∈ F', Vn u ∧ (In u).length = B n :=
          fun u hu => hF u (List.mem_cons_of_mem f hu)
        cases hIf : In f with
        | nil =>
          have hBn0 : B n = 0 := by simpa [hIf] using hf.2.symm
          have hF'0 : (F'.map In).flatten = [] :=
            flatten_map_eq_nil In F' fun u hu =>
              List.eq_nil_of_length_eq_zero (by rw [(hF' u hu).2, hBn0])
          have htot0 : ((E ++ M ++ (f :: F')).map In).flatten = [] := by
            change ((E₁ ++ (f :: F')).map In).flatten = []
            simp [List.map_append, List.flatten_append, hE₁0, hIf, hF'0]
          rw [htot0] at hcons
          cases hcons
        | cons a ℓf =>
          have hcons' : a :: (ℓf ++ (F'.map In).flatten) = x :: ℓ := by
            change ((E₁ ++ (f :: F')).map In).flatten = x :: ℓ at hcons
            simpa [List.map_append, List.flatten_append, hE₁0, hIf] using hcons
          rw [List.cons.injEq] at hcons'
          rcases hcons' with ⟨rfl, hℓeq⟩
          obtain ⟨f', heqf, hvf', hif'⟩ := hSpec.pop_cons f a ℓf hf.1 hIf
          let ss' := E₁ ++ [f'] ++ F'
          have hlen' : ss'.length = n := by
            simpa [ss', E₁, List.length_append, Nat.add_assoc] using hlen
          refine ⟨(suspPadT.sem () ss').1, ?_, ?_, ?_⟩
          · have hrev : (E ++ M ++ (f :: F')).reverse = F'.reverse ++ ([f] ++ E₁.reverse) := by
              change (E₁ ++ ([f] ++ F')).reverse = _
              simp [List.reverse_append, List.append_assoc]
            simp only [mVal_succ, hPopSem, hssEq, hrev]
            rw [popSubstackRev_append, popSubstackRev_append]
            rw [popSubstackRev_allEmpty hSpec E₁ hE₁]
            simp only [popSubstackRev_cons, popSubstackRev_nil, heqf, popSubstackRev_done]
            have hrevOut : (F'.reverse ++ (f' :: E₁.reverse)).reverse = ss' := by
              simp [ss', List.reverse_append, List.append_assoc]
            rw [hrevOut]
            have hsnd := suspPad_snd impl.emptyTyped ss'
            rw [show suspPadT = suspPadTyped impl.emptyTyped from rfl, hsnd, hlen']
          · refine ⟨ss', ⟨hlen', E₁, [f'], F', rfl, by simp, hE₁, ?_, hF'⟩, rfl⟩
            intro u hu
            simp only [List.mem_singleton] at hu
            subst hu
            have hfle := hf.2
            rw [hIf, List.length_cons] at hfle
            exact ⟨hvf', by rw [hif']; omega⟩
          · have hss'Eq : (suspPadT.sem () ss').1 (List.replicate n ()) = ss' := by
              have h1 := suspPad_apply_replicate impl.emptyTyped ss'
              simpa [hlen', suspPadT] using h1
            simp only [I', hss'Eq]
            simp [ss', List.map_append, List.flatten_append, hE₁0, hif', ← hℓeq]

/-- Lemma 3.5 (`sections/completeness.tex:154-157`):
Monomial Stack Construction — for any `c, k ∈ ℕ`, there exists a `k`-stack implementation with
element type `A` that is correct and bounded by `B(n) = c * n ^ k`. -/
theorem stack_monomial (A : Ty) (c k : ℕ) :
    ∃ impl : BoundedStackImpl k A, impl.IsCorrect (fun n => c * n ^ k) := by
  induction k with
  | zero =>
    obtain ⟨impl, h⟩ := stack_constant A c
    exact ⟨impl, by simpa using h⟩
  | succ k ih =>
    obtain ⟨impl, h⟩ := ih
    obtain ⟨impl', h'⟩ := stack_inductive h
    refine ⟨impl', ?_⟩
    have hEq : (fun n => n * (c * n ^ k)) = (fun n => c * n ^ (k + 1)) := by
      funext n; ring
    exact hEq ▸ h'

/-- Lemma 3.6 (`sections/completeness.tex:161-164`):
Weakened `(k + 1)`-stack implementation reusing carrier `impl.S` and `impl.empty`. -/
@[reducible, expose] noncomputable def weakenedStackImpl {k : ℕ} {A : Ty}
    (impl : BoundedStackImpl k A) : BoundedStackImpl (k + 1) A :=
  let S := impl.S
  let M := unitListPow k
  let M' := unitListPow (k + 1)
  let pushT : TypedTerm [] (pushSig (k + 1) A S) :=
    TypedTerm.lam M' <|
      TypedTerm.lam (.tensor A S) <|
        TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 M' [])
          (TypedTerm.letp (.keepRight (.keepLeft (.keepLeft .nil)))
            (TypedTerm.app (.keepLeft (.keepRight .nil))
              (TypedTerm.appClosed impl.pushTyped (TypedTerm.var0 M []))
              (TypedTerm.var0 (.tensor A S) []))
            (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 (.list .unit) [])
                (TypedTerm.var0 M []))
              (TypedTerm.var0 (.tensor S (.sum A .unit)) [])))
  let popT : TypedTerm [] (popSig (k + 1) A S) :=
    TypedTerm.lam M' <|
      TypedTerm.lam S <|
        TypedTerm.letp (.keepRight (.keepLeft .nil))
          (TypedTerm.var0 M' [])
          (TypedTerm.letp (.keepRight (.keepLeft (.keepLeft .nil)))
            (TypedTerm.app (.keepLeft (.keepRight .nil))
              (TypedTerm.appClosed impl.popTyped (TypedTerm.var0 M []))
              (TypedTerm.var0 S []))
            (TypedTerm.pair (.keepLeft (.keepRight (.keepLeft .nil)))
              (TypedTerm.pair (.keepRight (.keepLeft .nil))
                (TypedTerm.var0 (.list .unit) [])
                (TypedTerm.var0 M []))
              (TypedTerm.var0 (.tensor S (.sum .unit A)) [])))
  BoundedStackImpl.ofTyped impl.emptyTyped pushT popT

/-- Lemma 3.6 (`sections/completeness.tex:161-164`):
Weakened Stack Construction — a correct `k`-stack bounded by `B` lifts to a correct `(k + 1)`-stack
bounded by `B`. -/
theorem stack_weakened {k : ℕ} {A : Ty} {impl : BoundedStackImpl k A}
    {B : ℕ → ℕ} (h : impl.IsCorrect B) :
    ∃ impl' : BoundedStackImpl (k + 1) A, impl'.IsCorrect B := by
  refine ⟨weakenedStackImpl impl, fun n => ?_⟩
  obtain ⟨Vn, In, hSpec⟩ := h n
  refine ⟨Vn, In, ?_⟩
  refine
    { empty_valid := by simpa [weakenedStackImpl] using hSpec.empty_valid
      empty_items := by simpa [weakenedStackImpl] using hSpec.empty_items
      push_full := fun x s hv hlen => by
        have hp := hSpec.push_full x s hv hlen
        simp [weakenedStackImpl, mVal_succ, hp]
      push_lt := fun x s hv hlt => by
        obtain ⟨s', hp, hv', hi'⟩ := hSpec.push_lt x s hv hlt
        exact ⟨s', by simp [weakenedStackImpl, mVal_succ, hp], hv', hi'⟩
      pop_nil := fun s hv hnil => by
        have hp := hSpec.pop_nil s hv hnil
        simp [weakenedStackImpl, mVal_succ, hp]
      pop_cons := fun s x ℓ hv hcons => by
        obtain ⟨s', hp, hv', hi'⟩ := hSpec.pop_cons s x ℓ hv hcons
        exact ⟨s', by simp [weakenedStackImpl, mVal_succ, hp], hv', hi'⟩ }

/-- Iterated weakening from `i` to any `k ≥ i`. -/
theorem stack_weakened_le {i k : ℕ} (hik : i ≤ k) {A : Ty} {impl : BoundedStackImpl i A}
    {B : ℕ → ℕ} (h : impl.IsCorrect B) :
    ∃ impl' : BoundedStackImpl k A, impl'.IsCorrect B := by
  induction k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    exact ⟨impl, h⟩
  | succ k ih =>
    by_cases hEq : i = k + 1
    · subst hEq
      exact ⟨impl, h⟩
    · obtain ⟨impl₁, h₁⟩ := ih (by omega)
      exact stack_weakened h₁

/-- Lemma 3.8 (`sections/completeness.tex:180-186`):
For any polynomial `P : Polynomial ℕ` and any `k ∈ ℕ` with `P.natDegree ≤ k`, there exists a
correct `k`-stack implementation with element type `A` bounded by `fun n => P.eval n`. -/
theorem stack_polynomial_of_natDegree_le (A : Ty) (P : Polynomial ℕ) (k : ℕ)
    (hdeg : P.natDegree ≤ k) :
    ∃ impl : BoundedStackImpl k A, impl.IsCorrect (fun n => P.eval n) := by
  suffices ∀ j : ℕ, ∃ impl : BoundedStackImpl k A,
      impl.IsCorrect (fun n => ∑ i ∈ Finset.range (j + 1), P.coeff i * n ^ i) by
    obtain ⟨impl, h⟩ := this k
    refine ⟨impl, ?_⟩
    have hEq : (fun n => ∑ i ∈ Finset.range (k + 1), P.coeff i * n ^ i) =
        (fun n => P.eval n) := by
      funext n
      symm
      exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) n
    exact hEq ▸ h
  intro j
  induction j with
  | zero =>
    obtain ⟨impl₀, h₀⟩ := stack_monomial A (P.coeff 0) 0
    obtain ⟨implW, hW⟩ := stack_weakened_le (Nat.zero_le k) h₀
    refine ⟨implW, ?_⟩
    simpa using hW
  | succ j ih =>
    by_cases hjk : j + 1 ≤ k
    · obtain ⟨implPrev, hPrev⟩ := ih
      obtain ⟨implMon, hMon⟩ := stack_monomial A (P.coeff (j + 1)) (j + 1)
      obtain ⟨implMonK, hMonK⟩ := stack_weakened_le hjk hMon
      obtain ⟨implSum, hSum⟩ := stack_additive hPrev hMonK
      refine ⟨implSum, ?_⟩
      have hEq : (fun n => (∑ i ∈ Finset.range (j + 1), P.coeff i * n ^ i) +
            P.coeff (j + 1) * n ^ (j + 1)) =
          (fun n => ∑ i ∈ Finset.range (j + 2), P.coeff i * n ^ i) := by
        funext n
        rw [Finset.sum_range_succ _ (j + 1)]
      exact hEq ▸ hSum
    · obtain ⟨implPrev, hPrev⟩ := ih
      have hcoeff0 : P.coeff (j + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      refine ⟨implPrev, ?_⟩
      have hEq : (fun n => ∑ i ∈ Finset.range (j + 1), P.coeff i * n ^ i) =
          (fun n => ∑ i ∈ Finset.range (j + 2), P.coeff i * n ^ i) := by
        funext n
        rw [Finset.sum_range_succ _ (j + 1), hcoeff0, zero_mul, add_zero]
      exact hEq ▸ hPrev

/-- Lemma 3.8 (`sections/completeness.tex:180-183`):
Given a polynomial `P : Polynomial ℕ` with degree `k`, there exists a `k`-stack implementation
with element type `A` that is correct and bounded by `fun n => P.eval n`. -/
theorem stack_polynomial (A : Ty) (P : Polynomial ℕ) (k : ℕ) (hdeg : P.natDegree = k) :
    ∃ impl : BoundedStackImpl k A, impl.IsCorrect (fun n => P.eval n) :=
  stack_polynomial_of_natDegree_le A P k (le_of_eq hdeg)

end LFPL

end Papers.arxiv_2605_12893
