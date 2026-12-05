module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Marmsoler, "Isabelle/STARK: A
   Formalization of zk-STARK in Isabelle/HOL", arXiv:2608.01965,
   https://arxiv.org/abs/2608.01965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.EventBind
public import Mathlib.Probability.ProbabilityMassFunction.Monad
import CslibFrontier.Probability.PMF.Event
import Mathlib.Data.Finset.Basic
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-!
# Finite Probabilistic State Monad and Weakest-Precondition Calculus

Formalizes the finite probabilistic state monad with explicit failure (`Option (α × S)`
distributions) and its weakest-precondition (`wpEvent`, `wpError`, `wpSuccess`) calculus
from `Core/Prob_Monad.thy`, `Core/Prob_Dist.thy`, and `Core/NNReal.thy` of
`arXiv:2608.01965` (Section 3.2 and Appendix E.1–E.3).

Built directly on Mathlib's `PMF` and `Cslib.Probability.PMF` (`CslibFrontier.Probability.PMF`),
with probabilities valued in `ℝ≥0∞`.

## Main definitions

* `Papers.arxiv_2608_01965.ProbStateM`: stateful probabilistic computations with failure.
* `Papers.arxiv_2608_01965.ProbStateM.ret`, `fail`, `bind`, `assert`, `assertBool`, `get`,
  `put`, `modify`, `sample`, `mapM`, `foldM`, `repeatM`, `forRangeM`.
* `Papers.arxiv_2608_01965.wpEvent`, `wpError`, `wpSuccess`: weakest-precondition operators.

## Main results

* `wpEvent_ret`, `wpEvent_fail`, `wpEvent_bind`, `wpEvent_assert`, `wpEvent_sample`:
  weakest-precondition normalization rules (`wp_return`, `wp_bind`, `assert`).
* `wpEvent_eq_zero_of_support`, `wpError_eq_zero_of_support`, `wpError_le_zero_iff`:
  support-to-probability reasoning.
* `wpEvent_mono`, `wpEvent_union_le`, `wpEvent_finset_biUnion_le`, `wpEvent_bind_failure_le`:
  event inclusion, union bounds, and sequential error composition.
* Support characterization lemmas for `ret`, `bind`, `assert`, `sample`, `mapM`, `foldM`,
  `repeatM`, and `forRangeM`.
-/

public section

namespace Papers.arxiv_2608_01965

open scoped ENNReal
open Cslib.Probability

/-! ### Probabilistic state monad with explicit failure -/

/-- A probabilistic state computation over state `S` returning `α` with explicit failure (`none`),
represented as a function from initial states to discrete distributions (`PMF`) over
`Option (α × S)`. -/
abbrev ProbStateM (S : Type*) (α : Type*) : Type _ :=
  S → PMF (Option (α × S))

namespace ProbStateM

variable {S α β γ : Type*}

/-- Pure return without modifying state. -/
@[expose] noncomputable def ret (a : α) : ProbStateM S α :=
  fun s ↦ PMF.pure (some (a, s))

/-- Explicit failure (`none`). -/
@[expose] noncomputable def fail : ProbStateM S α :=
  fun _ ↦ PMF.pure none

/-- Sequential composition propagating failure (`none`). -/
@[expose] noncomputable def bind (m : ProbStateM S α) (f : α → ProbStateM S β) :
    ProbStateM S β :=
  fun s ↦ (m s).bind fun
    | none => PMF.pure none
    | some (a, s') => f a s'

/-- Sequence two computations, discarding the first result. -/
@[expose] noncomputable def seq (m : ProbStateM S α) (n : ProbStateM S β) : ProbStateM S β :=
  bind m fun _ ↦ n

/-- Map a pure function over the result of a computation. -/
@[expose] noncomputable def map (f : α → β) (m : ProbStateM S α) : ProbStateM S β :=
  bind m fun a ↦ ret (f a)

/-- Read the current state. -/
@[expose] noncomputable def get : ProbStateM S S :=
  fun s ↦ PMF.pure (some (s, s))

/-- Overwrite the current state. -/
@[expose] noncomputable def put (s : S) : ProbStateM S Unit :=
  fun _ ↦ PMF.pure (some ((), s))

/-- Transform the current state by a pure function. -/
@[expose] noncomputable def modify (f : S → S) : ProbStateM S Unit :=
  fun s ↦ PMF.pure (some ((), f s))

/-- Assert a decidable proposition; succeeds with `()` when `p` holds and fails otherwise. -/
@[expose] noncomputable def assert (p : Prop) [Decidable p] : ProbStateM S Unit :=
  if p then ret () else fail

/-- Assert a Boolean condition; succeeds with `()` when `b = true` and fails otherwise. -/
@[expose] noncomputable def assertBool (b : Bool) : ProbStateM S Unit :=
  if b then ret () else fail

/-- Sample from a discrete probability distribution `d : PMF α` without changing state. -/
@[expose] noncomputable def sample (d : PMF α) : ProbStateM S α :=
  fun s ↦ d.map fun a ↦ some (a, s)

/-- Monadic list traversal (`mapM`). -/
@[expose] noncomputable def mapM (f : α → ProbStateM S β) : List α → ProbStateM S (List β)
  | [] => ret []
  | x :: xs => bind (f x) fun y ↦ bind (mapM f xs) fun ys ↦ ret (y :: ys)

/-- Monadic left fold (`foldM`). -/
@[expose] noncomputable def foldM (f : β → α → ProbStateM S β) :
    β → List α → ProbStateM S β
  | acc, [] => ret acc
  | acc, x :: xs => bind (f acc x) fun acc' ↦ foldM f acc' xs

/-- Execute a computation `n` times and collect the results in order. -/
@[expose] noncomputable def repeatM : ℕ → ProbStateM S α → ProbStateM S (List α)
  | 0, _ => ret []
  | n + 1, m => bind m fun x ↦ bind (repeatM n m) fun xs ↦ ret (x :: xs)

/-- Execute a `Unit`-valued computation for indices `0, 1, ..., n - 1` in order. -/
@[expose] noncomputable def forRangeM (n : ℕ) (f : ℕ → ProbStateM S Unit) : ProbStateM S Unit :=
  foldM (fun _ i ↦ f i) () (List.range n)

/-! ### Evaluation and monad laws -/

theorem ret_apply (a : α) (s : S) : ret a s = PMF.pure (some (a, s)) := rfl

theorem fail_apply (s : S) : fail (S := S) (α := α) s = PMF.pure none := rfl

theorem get_apply (s : S) : get s = PMF.pure (some (s, s)) := rfl

theorem put_apply (s₁ s : S) : put s₁ s = PMF.pure (some ((), s₁)) := rfl

theorem modify_apply (f : S → S) (s : S) : modify f s = PMF.pure (some ((), f s)) := rfl

theorem bind_apply (m : ProbStateM S α) (f : α → ProbStateM S β) (s : S) :
    bind m f s =
      (m s).bind (fun o ↦ match o with | none => PMF.pure none | some (a, s') => f a s') :=
  rfl

theorem assert_eq_ret_of_true {p : Prop} [Decidable p] (hp : p) :
    assert (S := S) p = ret () := by
  simp [assert, hp]

theorem assert_eq_fail_of_false {p : Prop} [Decidable p] (hp : ¬ p) :
    assert (S := S) p = fail := by
  simp [assert, hp]

theorem assert_of_true {p : Prop} [Decidable p] (hp : p) (s : S) :
    assert p s = PMF.pure (some ((), s)) := by
  simp [assert, hp, ret]

theorem assert_of_false {p : Prop} [Decidable p] (hp : ¬ p) (s : S) :
    assert p s = PMF.pure none := by
  simp [assert, hp, fail]

@[simp]
theorem ret_bind (a : α) (f : α → ProbStateM S β) (s : S) :
    bind (ret a) f s = f a s := by
  simp [bind, ret]

@[simp]
theorem fail_bind (f : α → ProbStateM S β) (s : S) :
    bind fail f s = fail s := by
  simp [bind, fail]

@[simp]
theorem bind_ret (m : ProbStateM S α) (s : S) :
    bind m ret s = m s := by
  unfold bind ret
  conv_rhs => rw [← PMF.bind_pure (m s)]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some p => rfl

theorem bind_assoc (m : ProbStateM S α) (f : α → ProbStateM S β)
    (g : β → ProbStateM S γ) (s : S) :
    bind (bind m f) g s = bind m (fun a ↦ bind (f a) g) s := by
  simp only [bind, PMF.bind_bind]
  congr 1
  funext o
  cases o with
  | none => simp
  | some p => rfl

/-! ### Support characterization lemmas -/

theorem mem_support_ret_iff (a : α) (s : S) (o : Option (α × S)) :
    o ∈ (ret a s).support ↔ o = some (a, s) := by
  simp [ret]

theorem mem_support_fail_iff (s : S) (o : Option (α × S)) :
    o ∈ (fail (S := S) (α := α) s).support ↔ o = none := by
  simp [fail]

theorem mem_support_get_iff (s : S) (o : Option (S × S)) :
    o ∈ (get s).support ↔ o = some (s, s) := by
  simp [get]

theorem mem_support_put_iff (s₁ s : S) (o : Option (Unit × S)) :
    o ∈ (put s₁ s).support ↔ o = some ((), s₁) := by
  simp [put]

theorem mem_support_modify_iff (f : S → S) (s : S) (o : Option (Unit × S)) :
    o ∈ (modify f s).support ↔ o = some ((), f s) := by
  simp [modify]

theorem mem_support_assert_iff (p : Prop) [Decidable p] (s : S) (o : Option (Unit × S)) :
    o ∈ (assert p s).support ↔ (p ∧ o = some ((), s)) ∨ (¬ p ∧ o = none) := by
  by_cases hp : p <;> simp [assert, ret, fail, hp]

theorem mem_support_assertBool_iff (b : Bool) (s : S) (o : Option (Unit × S)) :
    o ∈ (assertBool b s).support ↔ (b = true ∧ o = some ((), s)) ∨ (b = false ∧ o = none) := by
  cases b <;> simp [assertBool, ret, fail]

theorem mem_support_sample_iff (d : PMF α) (s : S) (o : Option (α × S)) :
    o ∈ (sample d s).support ↔ ∃ a ∈ d.support, o = some (a, s) := by
  simp [sample, eq_comm]

theorem mem_support_bind_some_iff (m : ProbStateM S α) (f : α → ProbStateM S β)
    (s : S) (b : β) (s'' : S) :
    some (b, s'') ∈ (bind m f s).support ↔
      ∃ a s', some (a, s') ∈ (m s).support ∧ some (b, s'') ∈ (f a s').support := by
  simp only [bind, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨o, ho, hfo⟩
    cases o with
    | none => simp at hfo
    | some p => exact ⟨p.1, p.2, ho, hfo⟩
  · rintro ⟨a, s', hm, hf⟩
    exact ⟨some (a, s'), hm, hf⟩

theorem mem_support_bind_none_iff (m : ProbStateM S α) (f : α → ProbStateM S β) (s : S) :
    none ∈ (bind m f s).support ↔
      none ∈ (m s).support ∨
        ∃ a s', some (a, s') ∈ (m s).support ∧ none ∈ (f a s').support := by
  simp only [bind, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨o, ho, hfo⟩
    cases o with
    | none => exact Or.inl ho
    | some p => exact Or.inr ⟨p.1, p.2, ho, hfo⟩
  · rintro (hnone | ⟨a, s', hm, hf⟩)
    · exact ⟨none, hnone, by simp⟩
    · exact ⟨some (a, s'), hm, hf⟩

theorem none_not_mem_support_bind {m : ProbStateM S α} {f : α → ProbStateM S β} {s : S}
    (hm : none ∉ (m s).support)
    (hf : ∀ a s', some (a, s') ∈ (m s).support → none ∉ (f a s').support) :
    none ∉ (bind m f s).support := by
  rw [mem_support_bind_none_iff]
  rintro (h | ⟨a, s', hm', hf'⟩)
  · exact hm h
  · exact hf a s' hm' hf'

theorem none_not_mem_support_mapM {f : α → ProbStateM S β} {P : S → Prop}
    (hstep : ∀ x s, P s →
      none ∉ (f x s).support ∧ ∀ y s', some (y, s') ∈ (f x s).support → P s') :
    ∀ (xs : List α) (s : S), P s →
      none ∉ (mapM f xs s).support ∧
        ∀ ys s', some (ys, s') ∈ (mapM f xs s).support → P s'
  | [], s, hs => by
      refine ⟨by simp [mapM, ret], fun ys s' h ↦ ?_⟩
      simp only [mapM, mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ hs
  | x :: xs, s, hs => by
      obtain ⟨hx_ok, hx_inv⟩ := hstep x s hs
      have hrec := fun y s₁ (h₁ : some (y, s₁) ∈ (f x s).support) ↦
        none_not_mem_support_mapM hstep xs s₁ (hx_inv y s₁ h₁)
      refine ⟨?_, ?_⟩
      · refine none_not_mem_support_bind hx_ok fun y s₁ h₁ ↦ ?_
        exact none_not_mem_support_bind (hrec y s₁ h₁).1 fun ys s₂ _ ↦ by simp [ret]
      · intro ys s' hmem
        rw [mapM, mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨y, s₁, h₁, hmem₂⟩
        rw [mem_support_bind_some_iff] at hmem₂
        rcases hmem₂ with ⟨ys', s₂, h₂, h₃⟩
        simp only [mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at h₃
        exact h₃.2 ▸ (hrec y s₁ h₁).2 ys' s₂ h₂

theorem none_not_mem_support_foldM {f : β → α → ProbStateM S β} {P : β → S → Prop}
    (hstep : ∀ acc x s, P acc s →
      none ∉ (f acc x s).support ∧
        ∀ acc' s', some (acc', s') ∈ (f acc x s).support → P acc' s') :
    ∀ (xs : List α) (acc : β) (s : S), P acc s →
      none ∉ (foldM f acc xs s).support ∧
        ∀ acc' s', some (acc', s') ∈ (foldM f acc xs s).support → P acc' s'
  | [], acc, s, hs => by
      refine ⟨by simp [foldM, ret], fun acc' s' h ↦ ?_⟩
      simp only [foldM, mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ h.2 ▸ hs
  | x :: xs, acc, s, hs => by
      obtain ⟨hx_ok, hx_inv⟩ := hstep acc x s hs
      have hrec := fun acc₁ s₁ (h₁ : some (acc₁, s₁) ∈ (f acc x s).support) ↦
        none_not_mem_support_foldM hstep xs acc₁ s₁ (hx_inv acc₁ s₁ h₁)
      refine ⟨none_not_mem_support_bind hx_ok fun acc₁ s₁ h₁ ↦ (hrec acc₁ s₁ h₁).1, ?_⟩
      intro acc' s' hmem
      rw [foldM, mem_support_bind_some_iff] at hmem
      rcases hmem with ⟨acc₁, s₁, h₁, h₂⟩
      exact (hrec acc₁ s₁ h₁).2 acc' s' h₂

theorem none_not_mem_support_repeatM {m : ProbStateM S α} {P : S → Prop}
    (hstep : ∀ s, P s →
      none ∉ (m s).support ∧ ∀ x s', some (x, s') ∈ (m s).support → P s') :
    ∀ (n : ℕ) (s : S), P s →
      none ∉ (repeatM n m s).support ∧
        ∀ xs s', some (xs, s') ∈ (repeatM n m s).support → P s'
  | 0, s, hs => by
      refine ⟨by simp [repeatM, ret], fun xs s' h ↦ ?_⟩
      simp only [repeatM, mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ hs
  | n + 1, s, hs => by
      obtain ⟨hm_ok, hm_inv⟩ := hstep s hs
      have hrec := fun x s₁ (h₁ : some (x, s₁) ∈ (m s).support) ↦
        none_not_mem_support_repeatM hstep n s₁ (hm_inv x s₁ h₁)
      refine ⟨?_, ?_⟩
      · refine none_not_mem_support_bind hm_ok fun x s₁ h₁ ↦ ?_
        exact none_not_mem_support_bind (hrec x s₁ h₁).1 fun xs s₂ _ ↦ by simp [ret]
      · intro xs s' hmem
        rw [repeatM, mem_support_bind_some_iff] at hmem
        rcases hmem with ⟨x, s₁, h₁, hmem₂⟩
        rw [mem_support_bind_some_iff] at hmem₂
        rcases hmem₂ with ⟨xs', s₂, h₂, h₃⟩
        simp only [mem_support_ret_iff, Option.some.injEq, Prod.mk.injEq] at h₃
        exact h₃.2 ▸ (hrec x s₁ h₁).2 xs' s₂ h₂

end ProbStateM

/-! ### Weakest-precondition calculus (`wpEvent`, `wpError`, `wpSuccess`) -/

section WPCalculus

variable {S α β : Type*}

/-- Weakest-precondition event probability `wp_event m P s`: probability that executing `m` from
state `s` produces an optional outcome satisfying `P`. -/
@[expose] noncomputable def wpEvent (m : ProbStateM S α) (P : Option (α × S) → Prop) (s : S) :
    ℝ≥0∞ :=
  (m s).toOuterMeasure {o | P o}

/-- Failure probability `wp_error m s`: probability that executing `m` from `s` returns `none`. -/
@[expose] noncomputable def wpError (m : ProbStateM S α) (s : S) : ℝ≥0∞ :=
  wpEvent m (fun o ↦ o.isNone = true) s

/-- Success event probability: probability that executing `m` from `s` returns `some (a, s')`
satisfying `P a s'`. -/
@[expose] noncomputable def wpSuccess (m : ProbStateM S α) (P : α → S → Prop) (s : S) : ℝ≥0∞ :=
  wpEvent m (fun o ↦ match o with | none => False | some (a, s') => P a s') s

theorem wpEvent_le_one (m : ProbStateM S α) (P : Option (α × S) → Prop) (s : S) :
    wpEvent m P s ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_le_one (m s) {o | P o}

theorem wpEvent_ne_top (m : ProbStateM S α) (P : Option (α × S) → Prop) (s : S) :
    wpEvent m P s ≠ ⊤ :=
  Cslib.Probability.PMF.toOuterMeasure_ne_top (m s) {o | P o}

theorem wpEvent_mono {m : ProbStateM S α} {P Q : Option (α × S) → Prop} {s : S}
    (h : ∀ o ∈ (m s).support, P o → Q o) :
    wpEvent m P s ≤ wpEvent m Q s := by
  unfold wpEvent
  rw [← PMF.toOuterMeasure_apply_inter_support,
    ← PMF.toOuterMeasure_apply_inter_support (m s) {o | Q o}]
  exact (m s).toOuterMeasure.mono fun o ⟨hp, hsupp⟩ ↦ ⟨h o hsupp hp, hsupp⟩

theorem wpEvent_congr {m : ProbStateM S α} {P Q : Option (α × S) → Prop} {s : S}
    (h : ∀ o ∈ (m s).support, P o ↔ Q o) :
    wpEvent m P s = wpEvent m Q s :=
  le_antisymm (wpEvent_mono fun o ho hp ↦ (h o ho).mp hp)
    (wpEvent_mono fun o ho hq ↦ (h o ho).mpr hq)

theorem wpEvent_union_le (m : ProbStateM S α) (P Q : Option (α × S) → Prop) (s : S) :
    wpEvent m (fun o ↦ P o ∨ Q o) s ≤ wpEvent m P s + wpEvent m Q s := by
  unfold wpEvent
  exact MeasureTheory.measure_union_le (μ := (m s).toOuterMeasure) {o | P o} {o | Q o}

theorem wpEvent_finset_biUnion_le {ι : Type*} (m : ProbStateM S α) (I : Finset ι)
    (P : ι → Option (α × S) → Prop) (s : S) :
    wpEvent m (fun o ↦ ∃ i ∈ I, P i o) s ≤ ∑ i ∈ I, wpEvent m (P i) s := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
      unfold wpEvent
      simp
  | @insert a I ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (wpEvent_mono fun o _ h ↦ ?_)
        (wpEvent_union_le m (P a) (fun o ↦ ∃ i ∈ I, P i o) s) |>.trans (add_le_add le_rfl ih)
      rcases h with ⟨i, hi, hpi⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Or.inl hpi
      · exact Or.inr ⟨i, hi', hpi⟩

theorem wpEvent_eq_zero_iff (m : ProbStateM S α) (P : Option (α × S) → Prop) (s : S) :
    wpEvent m P s = 0 ↔ ∀ o ∈ (m s).support, ¬ P o := by
  unfold wpEvent
  rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
  exact ⟨fun h o ho hp ↦ h ho hp, fun h o ho hp ↦ h o ho hp⟩

/-- Support-to-probability lemma: if no outcome in the support satisfies `P`, then
`wpEvent m P s = 0`. -/
theorem wpEvent_eq_zero_of_support {m : ProbStateM S α} {P : Option (α × S) → Prop} {s : S}
    (h : ∀ o ∈ (m s).support, ¬ P o) :
    wpEvent m P s = 0 :=
  (wpEvent_eq_zero_iff m P s).mpr h

theorem wpError_eq_zero_of_support {m : ProbStateM S α} {s : S}
    (h : none ∉ (m s).support) :
    wpError m s = 0 := by
  refine wpEvent_eq_zero_of_support fun o ho hnone ↦ ?_
  cases o with
  | none => exact h ho
  | some _ => simp at hnone

theorem wpError_le_zero_iff (m : ProbStateM S α) (s : S) :
    wpError m s ≤ 0 ↔ wpError m s = 0 :=
  le_zero_iff

theorem wpSuccess_true_add_wpError (m : ProbStateM S α) (s : S) :
    wpSuccess m (fun _ _ ↦ True) s + wpError m s = 1 := by
  let S_ok : Set (Option (α × S)) :=
    {o | match o with | none => False | some (_, _) => True}
  have hcompl : S_okᶜ = {o : Option (α × S) | o.isNone = true} := by
    ext o
    cases o <;> simp [S_ok]
  have hs1 : wpSuccess m (fun _ _ ↦ True) s = (m s).toOuterMeasure S_ok := rfl
  have hs2 : wpError m s = (m s).toOuterMeasure S_okᶜ := by
    rw [hcompl]
    rfl
  rw [hs1, hs2]
  exact Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal (m s) S_ok

theorem wpSuccess_true_eq_one_of_wpError_zero {m : ProbStateM S α} {s : S}
    (h : wpError m s = 0) :
    wpSuccess m (fun _ _ ↦ True) s = 1 := by
  have hsum := wpSuccess_true_add_wpError m s
  rw [h, add_zero] at hsum
  exact hsum

/-- Weakest-precondition rule for `ret` (`wp_return`). -/
theorem wpEvent_ret (a : α) (P : Option (α × S) → Prop) (s : S) [Decidable (P (some (a, s)))] :
    wpEvent (ProbStateM.ret a) P s = if P (some (a, s)) then 1 else 0 := by
  unfold wpEvent ProbStateM.ret
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases hp : P (some (a, s)) <;> simp [hp]

/-- Weakest-precondition rule for `fail`. -/
theorem wpEvent_fail (P : Option (α × S) → Prop) (s : S) [Decidable (P none)] :
    wpEvent (ProbStateM.fail (S := S) (α := α)) P s = if P none then 1 else 0 := by
  unfold wpEvent ProbStateM.fail
  rw [PMF.toOuterMeasure_pure_apply]
  by_cases hp : P none <;> simp [hp]

/-- Weakest-precondition rule for `assert`. -/
theorem wpEvent_assert (p : Prop) [Decidable p] (P : Option (Unit × S) → Prop) (s : S)
    [Decidable (P (some ((), s)))] [Decidable (P none)] :
    wpEvent (ProbStateM.assert p) P s =
      if p then (if P (some ((), s)) then 1 else 0) else (if P none then 1 else 0) := by
  by_cases hp : p
  · simp [ProbStateM.assert, hp, wpEvent_ret]
  · simp [ProbStateM.assert, hp, wpEvent_fail]

/-- Weakest-precondition rule for `sample`. -/
theorem wpEvent_sample (d : PMF α) (P : Option (α × S) → Prop) (s : S) :
    wpEvent (ProbStateM.sample d) P s = d.toOuterMeasure {a | P (some (a, s))} := by
  unfold wpEvent ProbStateM.sample
  rw [PMF.toOuterMeasure_map_apply]
  rfl

/-- Weakest-precondition exact formula for `bind` (`wp_bind`). -/
theorem wpEvent_bind (m : ProbStateM S α) (f : α → ProbStateM S β)
    (P : Option (β × S) → Prop) (s : S) :
    wpEvent (ProbStateM.bind m f) P s =
      ∑' o : Option (α × S), m s o *
        (match o with
         | none => (PMF.pure none).toOuterMeasure {o' | P o'}
         | some (a, s') => wpEvent (f a) P s') := by
  unfold wpEvent ProbStateM.bind
  rw [PMF.toOuterMeasure_bind_apply]
  congr 1
  funext o
  cases o <;> rfl

/-- Uniform upper bound for `wpEvent` across `bind` when `P none` is false (success events). -/
theorem wpSuccess_bind_le (m : ProbStateM S α) (f : α → ProbStateM S β)
    (P : β → S → Prop) (s : S) {ε : ℝ≥0∞}
    (hf : ∀ a s', some (a, s') ∈ (m s).support → wpSuccess (f a) P s' ≤ ε) :
    wpSuccess (ProbStateM.bind m f) P s ≤ ε := by
  unfold wpSuccess
  rw [wpEvent_bind]
  calc
    ∑' o : Option (α × S), m s o * _ ≤ ∑' o : Option (α × S), m s o * ε := by
      refine tsum_le_tsum fun o ↦ ?_
      cases o with
      | none =>
          rw [PMF.toOuterMeasure_pure_apply]
          simp
      | some p =>
          by_cases hmem : some p ∈ (m s).support
          · exact mul_le_mul_of_nonneg_left (hf p.1 p.2 hmem) zero_le
          · have hz : m s (some p) = 0 := by simpa [PMF.mem_support_iff] using hmem
            simp [hz]
    _ = ε := by rw [ENNReal.tsum_mul_right, (m s).tsum_coe, one_mul]

/-- Sequential error-splitting rule for `wpSuccess` across `bind`: a bad success event after
`bind m f` occurs either because the intermediate state already violated `Good` or because `f`
triggers the bad event from a `Good` intermediate state. -/
theorem wpSuccess_bind_split_le (m : ProbStateM S α) (f : α → ProbStateM S β)
    (Good : α → S → Prop) (Bad : β → S → Prop) (s : S) {ε : ℝ≥0∞}
    (hstep : ∀ a s', some (a, s') ∈ (m s).support → Good a s' → wpSuccess (f a) Bad s' ≤ ε) :
    wpSuccess (ProbStateM.bind m f) Bad s ≤
      wpSuccess m (fun a s' ↦ ¬ Good a s') s + ε := by
  let pre : Set (Option (α × S)) :=
    {o | match o with | none => True | some (a, s') => Good a s'}
  let failure : Set (Option (β × S)) :=
    {o | match o with | none => False | some (b, s') => Bad b s'}
  have hmain := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le (m s)
    (fun o ↦ match o with | none => PMF.pure none | some (a, s') => f a s')
    pre failure ε (fun o ho hpre ↦ by
      cases o with
      | none =>
          rw [PMF.toOuterMeasure_pure_apply]
          simp [failure]
      | some p =>
          exact hstep p.1 p.2 ho hpre)
  have hcompl :
      preᶜ = {o : Option (α × S) | match o with | none => False | some (a, s') => ¬ Good a s'} := by
    ext o
    cases o <;> simp [pre]
  rw [hcompl] at hmain
  exact hmain

theorem wpSuccess_fail (P : α → S → Prop) (s : S) :
    wpSuccess (ProbStateM.fail (S := S) (α := α)) P s = 0 := by
  simp [wpSuccess, wpEvent_fail]

theorem wpSuccess_eq_toOuterMeasure (m : ProbStateM S α) (P : α → S → Prop) (s : S) :
    wpSuccess m P s =
      (m s).toOuterMeasure {o | match o with | none => False | some (a, s') => P a s'} :=
  rfl

theorem wpSuccess_assert_bind_le (p : Prop) [Decidable p] (f : Unit → ProbStateM S β)
    (P : β → S → Prop) (s : S) :
    wpSuccess (ProbStateM.bind (ProbStateM.assert p) f) P s ≤ wpSuccess (f ()) P s := by
  by_cases hp : p
  · simp [ProbStateM.assert_eq_ret_of_true hp, wpSuccess, wpEvent]
  · simp [ProbStateM.assert_eq_fail_of_false hp, wpSuccess, wpEvent, ProbStateM.fail]

theorem wpSuccess_bind_assert_le (m : ProbStateM S α) (p : α → Prop) [∀ a, Decidable (p a)]
    (P : S → Prop) (s : S) :
    wpSuccess (ProbStateM.bind m fun a ↦ ProbStateM.assert (p a)) (fun _ s' ↦ P s') s ≤
      wpSuccess m (fun _ s' ↦ P s') s := by
  refine (wpSuccess_bind_split_le m (fun a ↦ ProbStateM.assert (p a))
    (fun _ s' ↦ ¬ P s') (fun _ s' ↦ P s') s (ε := 0) fun a s' _ hnot ↦ ?_).trans (by simp)
  exact le_of_eq (wpEvent_eq_zero_of_support fun o ho hP ↦ by
    rw [ProbStateM.mem_support_assert_iff] at ho
    rcases ho with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hnot hP
    · exact hP)

end WPCalculus

end Papers.arxiv_2608_01965
