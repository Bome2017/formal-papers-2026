module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Cousot, "Nonstandard Axiomatic
   Semantics", arXiv:2608.22998, https://arxiv.org/abs/2608.22998. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.GetD

/-!
# Standard Trace Semantics of an Imperative Language

Core carriers, syntax, well-labeledness invariants, finite and infinite standard trace semantics,
and the computational ordering from Section 2 (`sect:standard:trace:semantics`, `main.tex:28-59`)
of Patrick Cousot, *Nonstandard Axiomatic Semantics* (`arXiv:2608.22998`).

## Main definitions

- `Papers.arxiv_2608_22998.Env`, `State`: program environments `Var → Val` and states `L × Env`.
- `Papers.arxiv_2608_22998.FinTrace`, `InfTrace`, `StdTrace`: nonempty finite traces
  (canonically equivalent to `Σ n : ℕ, Fin (n + 1) → σ`), infinite traces `ℕ → σ`, and
  standard traces `Σ* ∪ Σ^∞`.
- `Papers.arxiv_2608_22998.Stmt`, `Stmt.WellLabeled`: simple imperative language with `skip`,
  assignment, sequential composition, and labeled `while` loops (`Stmt.loop`) with unique labels.
- `Papers.arxiv_2608_22998.whileFinStep` (`B*⟦S⟧`, eq. `eq:def:Bast`),
  `whileInfStep` (`F^∞⟦S⟧`, eq. `eq:def:Foo`), `semFin` (`⟦S⟧*`), `semInf` (`⟦S⟧^∞`),
  and `semStd` (`⟦S⟧^{*∞}`).
- `Papers.arxiv_2608_22998.CompSet`: powerset of standard traces under the computational
  ordering `X ⊑ Y ↔ (X ∩ Σ* ⊆ Y ∩ Σ*) ∧ (Y ∩ Σ^∞ ⊆ X ∩ Σ^∞)`.

## Main results

- `Papers.arxiv_2608_22998.finTraceEquivSigmaFin`: bijection `FinTrace σ ≃ Σ n, Fin (n + 1) → σ`.
- `Papers.arxiv_2608_22998.whileFinStep_lfp_eq_gfp`: `lfp B*⟦S⟧ = gfp B*⟦S⟧` (`main.tex:46, 53`).
- `Papers.arxiv_2608_22998.whileCompStep_lfp_eq_semStd`: combined computational-order least
  fixpoint equals `⟦S⟧^{*∞}` (`main.tex:58`).
- `Papers.arxiv_2608_22998.semFin_wellLabeled_suffix`: suffixes starting at the entry label of
  a well-labeled statement belong to `⟦S⟧*`.
-/

public section

namespace Papers.arxiv_2608_22998

universe u v w

/-! ### Environments, states, and standard traces -/

/-- Program environments `𝔼 ≜ 𝕏 → 𝕍` mapping variables to values (`main.tex:29`). -/
abbrev Env (Var : Type v) (Val : Type w) : Type (max v w) := Var → Val

/-- Program states `Σ ≜ 𝕃 × 𝔼` pairing a program label with an environment (`main.tex:29`). -/
abbrev State (L : Type u) (Var : Type v) (Val : Type w) : Type (max u v w) :=
  L × Env Var Val

/-- Nonempty finite traces `Σ* ≜ ⋃_{n ∈ ℕ} ([0, n] → Σ)` (`main.tex:29`), represented by a head
state and a finite list of subsequent states. -/
@[ext]
structure FinTrace (σ : Type u) : Type u where
  /-- Initial state of the finite trace. -/
  head : σ
  /-- Subsequent states after the initial state. -/
  tail : List σ

namespace FinTrace

variable {σ : Type u}

/-- Underlying nonempty list of states of a finite trace. -/
def toList (t : FinTrace σ) : List σ := t.head :: t.tail

/-- Number of states in a finite trace (always positive). -/
@[expose] def length (t : FinTrace σ) : ℕ := t.tail.length + 1

/-- The last state of a finite trace. -/
def last (t : FinTrace σ) : σ := (t.head :: t.tail).getLast (List.cons_ne_nil _ _)

/-- The state at position `i : Fin t.length` in a finite trace. -/
def get (t : FinTrace σ) (i : Fin t.length) : σ :=
  (t.head :: t.tail).get ⟨i.val, i.isLt⟩

/-- Two-state finite trace `a b`. -/
@[expose] def pair (a b : σ) : FinTrace σ := ⟨a, [b]⟩

/-- Prepending a single state `a` in front of a finite trace `t`. -/
@[expose] def cons (a : σ) (t : FinTrace σ) : FinTrace σ := ⟨a, t.head :: t.tail⟩

/-- Coalescing concatenation of two finite traces (overlapping `t₁.last` with `t₂.head`). -/
@[expose] def coalesce (t₁ t₂ : FinTrace σ) : FinTrace σ := ⟨t₁.head, t₁.tail ++ t₂.tail⟩

/-- Suffix of a finite trace starting at position `k < t.length`. -/
def drop (t : FinTrace σ) : (k : ℕ) → k < t.length → FinTrace σ
  | 0, _ => t
  | k + 1, hk =>
    match ht : t.tail with
    | [] => absurd hk (by simp [length, ht])
    | a :: l => drop ⟨a, l⟩ k (by simp [length, ht] at hk ⊢; omega)

@[simp]
theorem toList_mk (a : σ) (l : List σ) : (FinTrace.mk a l).toList = a :: l := by rfl

@[simp]
theorem length_mk (a : σ) (l : List σ) : (FinTrace.mk a l).length = l.length + 1 := rfl

/-- Every finite trace has strictly positive length. -/
theorem length_pos (t : FinTrace σ) : 0 < t.length := Nat.succ_pos _

/-- `toList` is injective on `FinTrace`. -/
theorem toList_injective : Function.Injective (toList : FinTrace σ → List σ) := by
  intro ⟨a₁, l₁⟩ ⟨a₂, l₂⟩ h
  simp only [toList, List.cons.injEq] at h
  exact FinTrace.ext h.1 h.2

@[simp]
theorem toList_length (t : FinTrace σ) : t.toList.length = t.length := by rfl

/-- The length of a finite trace is one plus the length of its tail. -/
theorem length_eq_succ (t : FinTrace σ) : t.length = t.tail.length + 1 := rfl

@[simp]
theorem last_mk_nil (a : σ) : (FinTrace.mk a []).last = a := by rfl

@[simp]
theorem last_mk_cons (a b : σ) (l : List σ) :
    (FinTrace.mk a (b :: l)).last = (FinTrace.mk b l).last := by rfl

@[simp]
theorem pair_head (a b : σ) : (pair a b).head = a := rfl

@[simp]
theorem pair_tail (a b : σ) : (pair a b).tail = [b] := rfl

@[simp]
theorem pair_last (a b : σ) : (pair a b).last = b := by rfl

@[simp]
theorem pair_length (a b : σ) : (pair a b).length = 2 := rfl

@[simp]
theorem cons_head (a : σ) (t : FinTrace σ) : (cons a t).head = a := rfl

@[simp]
theorem cons_tail (a : σ) (t : FinTrace σ) : (cons a t).tail = t.head :: t.tail := rfl

@[simp]
theorem cons_last (a : σ) (t : FinTrace σ) : (cons a t).last = t.last := by rfl

@[simp]
theorem cons_length (a : σ) (t : FinTrace σ) : (cons a t).length = t.length + 1 := rfl

@[simp]
theorem coalesce_head (t₁ t₂ : FinTrace σ) : (t₁.coalesce t₂).head = t₁.head := rfl

@[simp]
theorem coalesce_tail (t₁ t₂ : FinTrace σ) : (t₁.coalesce t₂).tail = t₁.tail ++ t₂.tail := rfl

@[simp]
theorem coalesce_length (t₁ t₂ : FinTrace σ) :
    (t₁.coalesce t₂).length = t₁.length + t₂.tail.length := by
  simp only [coalesce, length, List.length_append]
  omega

/-- Coalescing preserves the final state whenever the joining states match. -/
theorem coalesce_last {t₁ t₂ : FinTrace σ} (h : t₁.last = t₂.head) :
    (t₁.coalesce t₂).last = t₂.last := by
  cases t₁ with
  | mk a₁ l₁ =>
    cases t₂ with
    | mk a₂ l₂ =>
      induction l₁ generalizing a₁ with
      | nil =>
        have ha : a₁ = a₂ := h
        subst ha
        rfl
      | cons b l₁' ih =>
        have hb : (FinTrace.mk b l₁').last = a₂ := h
        simpa [coalesce, last] using ih b hb

/-- Coalescing is associative. -/
theorem coalesce_assoc (t₁ t₂ t₃ : FinTrace σ) :
    (t₁.coalesce t₂).coalesce t₃ = t₁.coalesce (t₂.coalesce t₃) := by
  ext <;> simp [coalesce, List.append_assoc]

@[simp]
theorem get_zero (t : FinTrace σ) : t.get ⟨0, t.length_pos⟩ = t.head := by rfl

/-- Indexing a finite trace at `i + 1` retrieves `t.tail[i]`. -/
theorem get_succ (t : FinTrace σ) (i : ℕ) (hi : i < t.tail.length) :
    t.get ⟨i + 1, Nat.succ_lt_succ hi⟩ = t.tail[i]'hi := by
  cases t; rfl

/-- Indexing `cons a t` at `0` recovers `a`. -/
theorem get_cons_zero (a : σ) (t : FinTrace σ) :
    (cons a t).get ⟨0, (cons a t).length_pos⟩ = a := by rfl

@[simp]
theorem get_cons_succ (a : σ) (t : FinTrace σ) (i : Fin t.length) :
    (cons a t).get ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ = t.get i := by rfl

/-- The last index of `t` recovers `t.last`. -/
theorem get_last (t : FinTrace σ) :
    t.get ⟨t.tail.length, Nat.lt_succ_self _⟩ = t.last := by
  cases t with
  | mk a l =>
    induction l generalizing a with
    | nil => rfl
    | cons b l' ih =>
      simpa [get, last] using ih b

/-- Indexing a coalesced trace on the left portion agrees with `t₁`. -/
theorem get_coalesce_left (t₁ t₂ : FinTrace σ) (i : ℕ) (hi : i < t₁.length) :
    (t₁.coalesce t₂).get ⟨i, by rw [coalesce_length]; omega⟩ = t₁.get ⟨i, hi⟩ := by
  cases t₁ with
  | mk a₁ l₁ =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < l₁.length := by simp [length] at hi; omega
      simp only [coalesce, get, List.get_eq_getElem, List.getElem_cons_succ]
      exact List.getElem_append_left hk

/-- Indexing a coalesced trace on the right portion agrees with `t₂` when `t₁.last = t₂.head`. -/
theorem get_coalesce_right {t₁ t₂ : FinTrace σ} (h : t₁.last = t₂.head) (j : ℕ)
    (hj : j < t₂.length) :
    (t₁.coalesce t₂).get
        ⟨t₁.tail.length + j, by rw [coalesce_length, length]; simp [length] at hj; omega⟩ =
      t₂.get ⟨j, hj⟩ := by
  cases j with
  | zero =>
    have h1 := get_coalesce_left t₁ t₂ t₁.tail.length (Nat.lt_succ_self _)
    simp only [Nat.add_zero]
    rw [h1, get_last, h]
    rfl
  | succ k =>
    cases t₁ with
    | mk a₁ l₁ =>
      cases t₂ with
      | mk a₂ l₂ =>
        have hk : k < l₂.length := by simp [length] at hj; omega
        have hidx : l₁.length + (k + 1) = (l₁.length + k) + 1 := by omega
        simp only [coalesce, get, List.get_eq_getElem]
        have heq : (a₁ :: (l₁ ++ l₂))[l₁.length + (k + 1)]'(by simp; omega) =
            (l₁ ++ l₂)[l₁.length + k]'(by simp; omega) := by
          simp [hidx]
        rw [heq, List.getElem_append_right (Nat.le_add_right _ _)]
        simp [Nat.add_sub_cancel_left]

@[simp]
theorem drop_zero (t : FinTrace σ) : t.drop 0 t.length_pos = t := by rfl

@[simp]
theorem drop_cons_succ (a : σ) (t : FinTrace σ) (k : ℕ) (hk : k < t.length) :
    (cons a t).drop (k + 1) (Nat.succ_lt_succ hk) = t.drop k hk := by rfl

/-- Proof-irrelevance congruence for `FinTrace.drop`. -/
theorem drop_congr {t : FinTrace σ} {m n : ℕ} (hm : m < t.length) (hn : n < t.length)
    (hmn : m = n) : t.drop m hm = t.drop n hn := by
  subst hmn; rfl

/-- Structural induction for dropping `k < t.length` states from a finite trace `t`. -/
private theorem drop_ind {P : ∀ (t : FinTrace σ) (k : ℕ), k < t.length → Prop}
    (hzero : ∀ (t : FinTrace σ), P t 0 t.length_pos)
    (hsucc : ∀ (a : σ) (t : FinTrace σ) (k : ℕ) (hk : k < t.length),
      P t k hk → P (cons a t) (k + 1) (Nat.succ_lt_succ hk)) :
    ∀ (t : FinTrace σ) (k : ℕ) (hk : k < t.length), P t k hk := by
  intro t k hk
  cases t with
  | mk a l =>
    induction l generalizing a k with
    | nil =>
      have hk0 : k = 0 := by simp [length] at hk; omega
      subst hk0
      exact hzero ⟨a, []⟩
    | cons b l' ih =>
      cases k with
      | zero => exact hzero ⟨a, b :: l'⟩
      | succ k' =>
        have hk' : k' < (FinTrace.mk b l').length := by simp [length] at hk ⊢; omega
        exact hsucc a ⟨b, l'⟩ k' hk' (ih k' b hk')

/-- The head of `t.drop k hk` is `t.get ⟨k, hk⟩`. -/
theorem drop_head (t : FinTrace σ) (k : ℕ) (hk : k < t.length) :
    (t.drop k hk).head = t.get ⟨k, hk⟩ :=
  drop_ind (P := fun t k hk => (t.drop k hk).head = t.get ⟨k, hk⟩)
    (fun t => by rw [drop_zero, get_zero])
    (fun a t k hk ih => by
      rw [drop_cons_succ a t k hk, ih]
      exact (get_cons_succ a t ⟨k, hk⟩).symm) t k hk

/-- Dropping `k` states reduces the length of `t` by `k`. -/
theorem drop_length (t : FinTrace σ) (k : ℕ) (hk : k < t.length) :
    (t.drop k hk).length = t.length - k :=
  drop_ind (P := fun t k hk => (t.drop k hk).length = t.length - k)
    (fun t => by rw [drop_zero, Nat.sub_zero])
    (fun a t k hk ih => by
      rw [drop_cons_succ a t k hk, ih, cons_length]
      omega) t k hk

/-- Indexing `t.drop k hk` at position `m` recovers `t.get (k + m)`. -/
theorem drop_get (t : FinTrace σ) (k : ℕ) (hk : k < t.length) (m : ℕ)
    (hm : m < (t.drop k hk).length) :
    (t.drop k hk).get ⟨m, hm⟩ = t.get ⟨k + m, by rw [drop_length] at hm; omega⟩ := by
  revert m
  refine drop_ind (P := fun t k hk => ∀ m (hm : m < (t.drop k hk).length),
      (t.drop k hk).get ⟨m, hm⟩ = t.get ⟨k + m, by rw [drop_length] at hm; omega⟩)
    (fun t m hm => by
      have h1 : (t.drop 0 t.length_pos).get ⟨m, hm⟩ = t.get ⟨m, hm⟩ := rfl
      rw [h1]
      congr 1; exact Fin.ext (Nat.zero_add m).symm)
    (fun a t k hk ih m hm => by
      have hdrop : (cons a t).drop (k + 1) (Nat.succ_lt_succ hk) = t.drop k hk :=
        drop_cons_succ a t k hk
      have hm' : m < (t.drop k hk).length := by rwa [← hdrop]
      have hlt : k + m < t.length := by rw [drop_length] at hm'; omega
      have h1 : ((cons a t).drop (k + 1) (Nat.succ_lt_succ hk)).get ⟨m, hm⟩ =
          (t.drop k hk).get ⟨m, hm'⟩ := by cases hdrop; rfl
      rw [h1, ih m hm']
      have hc : (k + 1) + m = (k + m) + 1 := by omega
      have hlt2 : (k + 1) + m < (cons a t).length := by rw [cons_length]; omega
      have h2 : (cons a t).get ⟨k + 1 + m, hlt2⟩ =
          (cons a t).get ⟨(k + m) + 1, Nat.succ_lt_succ hlt⟩ := by
        congr 1; exact Fin.ext hc
      rw [h2]
      exact (get_cons_succ a t ⟨k + m, hlt⟩).symm) t k hk

/-- Dropping preserves the final state of a finite trace. -/
theorem drop_last (t : FinTrace σ) (k : ℕ) (hk : k < t.length) :
    (t.drop k hk).last = t.last :=
  drop_ind (P := fun t k hk => (t.drop k hk).last = t.last)
    (fun t => by rw [drop_zero])
    (fun a t k hk ih => by rw [drop_cons_succ a t k hk, cons_last, ih]) t k hk

/-- Dropping from the left portion of a coalesced trace coalesces the dropped prefix with `t₂`. -/
theorem drop_coalesce_left (t₁ t₂ : FinTrace σ) (k : ℕ) (hk : k < t₁.length) :
    (t₁.coalesce t₂).drop k (by rw [coalesce_length]; omega) =
      (t₁.drop k hk).coalesce t₂ := by
  refine drop_ind (P := fun t₁ k hk =>
      (t₁.coalesce t₂).drop k (by rw [coalesce_length]; omega) = (t₁.drop k hk).coalesce t₂)
    (fun t₁ => by simp [drop_zero])
    (fun a t₁ k hk ih => by
      have hcons : (cons a t₁).coalesce t₂ = cons a (t₁.coalesce t₂) := rfl
      have hk' : k < (t₁.coalesce t₂).length := by rw [coalesce_length]; omega
      calc
        ((cons a t₁).coalesce t₂).drop (k + 1) _ =
            (cons a (t₁.coalesce t₂)).drop (k + 1) (Nat.succ_lt_succ hk') := rfl
        _ = (t₁.coalesce t₂).drop k hk' := drop_cons_succ a (t₁.coalesce t₂) k hk'
        _ = (t₁.drop k hk).coalesce t₂ := ih
        _ = ((cons a t₁).drop (k + 1) (Nat.succ_lt_succ hk)).coalesce t₂ := by
              rw [drop_cons_succ]) t₁ k hk

/-- Dropping at or past the join point of a coalesced trace drops inside `t₂`. -/
theorem drop_coalesce_right {t₁ t₂ : FinTrace σ} (h : t₁.last = t₂.head) (j : ℕ)
    (hj : j < t₂.length) :
    (t₁.coalesce t₂).drop (t₁.tail.length + j)
        (by rw [coalesce_length, length]; simp [length] at hj; omega) =
      t₂.drop j hj := by
  cases t₁ with
  | mk a₁ l₁ =>
    induction l₁ generalizing a₁ with
    | nil =>
      have ha : a₁ = t₂.head := h
      cases t₂ with
      | mk a₂ l₂ =>
        simp only [List.length_nil, Nat.zero_add, coalesce, List.nil_append]
        simp only [ha]
    | cons b l₁' ih =>
      have hb : (FinTrace.mk b l₁').last = t₂.head := h
      have hidx : (b :: l₁').length + j = (l₁'.length + j) + 1 := by simp; omega
      have hlt' : l₁'.length + j < ((FinTrace.mk b l₁').coalesce t₂).length := by
        rw [coalesce_length, length]; simp [length] at hj ⊢; omega
      calc
        ((FinTrace.mk a₁ (b :: l₁')).coalesce t₂).drop ((b :: l₁').length + j) _
            = (cons a₁ ((FinTrace.mk b l₁').coalesce t₂)).drop ((l₁'.length + j) + 1)
                (Nat.succ_lt_succ hlt') := by
              exact drop_congr (t := cons a₁ ((FinTrace.mk b l₁').coalesce t₂)) _ _ hidx
        _ = ((FinTrace.mk b l₁').coalesce t₂).drop (l₁'.length + j) hlt' :=
              drop_cons_succ _ _ _ _
        _ = t₂.drop j hj := ih b hb

/-- Canonical bijection `FinTrace σ ≃ Σ n : ℕ, Fin (n + 1) → σ`, matching
`Σ* ≜ ⋃_{n ∈ ℕ} ([0, n] → Σ)` (`main.tex:29`). -/
def equivSigmaFin (σ : Type u) : FinTrace σ ≃ Σ n : ℕ, Fin (n + 1) → σ where
  toFun t := ⟨t.tail.length, fun i => t.get i⟩
  invFun p := ⟨p.2 0, List.ofFn fun i : Fin p.1 => p.2 i.succ⟩
  left_inv t := by
    cases t with
    | mk a l =>
      apply FinTrace.ext
      · rfl
      · apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [get]
  right_inv p := by
    rcases p with ⟨n, f⟩
    have hlen : (List.ofFn fun i : Fin n => f i.succ).length = n := List.length_ofFn
    refine Sigma.ext hlen ?_
    dsimp only
    apply Function.hfunext (by rw [hlen])
    intro i j hij
    have hval : i.val = j.val := by
      have : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (a : Fin m₁) (b : Fin m₂), HEq a b → a.val = b.val := by
        rintro m _ rfl a b hab
        cases eq_of_heq hab
        rfl
      exact this (by rw [hlen]) i j hij
    cases i with
    | mk k hk =>
      cases j with
      | mk k' hk' =>
        simp only at hval
        subst hval
        cases k with
        | zero => exact HEq.rfl
        | succ m =>
          have h1 : (FinTrace.mk (f 0) (List.ofFn fun i : Fin n => f i.succ)).get
              ⟨m + 1, hk⟩ = f ⟨m + 1, hk'⟩ := by
            simp [get, List.getElem_ofFn]
          exact heq_of_eq h1

end FinTrace

/-- Canonical bijection between `FinTrace σ` and `Σ n : ℕ, Fin (n + 1) → σ` (`main.tex:29`). -/
def finTraceEquivSigmaFin (σ : Type u) : FinTrace σ ≃ Σ n : ℕ, Fin (n + 1) → σ :=
  FinTrace.equivSigmaFin σ

/-- Standard infinite traces `Σ^∞ ≜ ℕ → Σ` (`main.tex:29`). -/
abbrev InfTrace (σ : Type u) : Type u := ℕ → σ

namespace InfTrace

variable {σ : Type u}

/-- Prepend a single state to an infinite trace. -/
def cons (a : σ) (t : InfTrace σ) : InfTrace σ
  | 0 => a
  | n + 1 => t n

/-- Tail of an infinite trace obtained by dropping its initial state. -/
def tail (t : InfTrace σ) : InfTrace σ := fun n => t (n + 1)

/-- Suffix of an infinite trace starting at position `k`. -/
def drop (k : ℕ) (t : InfTrace σ) : InfTrace σ := fun n => t (n + k)

/-- Prepend a finite list of states to an infinite trace. -/
def prependList : List σ → InfTrace σ → InfTrace σ
  | [], t => t
  | a :: l, t => cons a (prependList l t)

@[simp]
theorem cons_zero (a : σ) (t : InfTrace σ) : cons a t 0 = a := by rfl

@[simp]
theorem cons_succ (a : σ) (t : InfTrace σ) (n : ℕ) : cons a t (n + 1) = t n := by rfl

@[simp]
theorem tail_apply (t : InfTrace σ) (n : ℕ) : t.tail n = t (n + 1) := by rfl

@[simp]
theorem drop_apply (k : ℕ) (t : InfTrace σ) (n : ℕ) : drop k t n = t (n + k) := by rfl

@[simp]
theorem drop_zero (t : InfTrace σ) : drop 0 t = t := by
  funext n; simp [drop]

@[simp]
theorem drop_cons_succ (k : ℕ) (a : σ) (t : InfTrace σ) :
    drop (k + 1) (cons a t) = drop k t := by
  funext n; simp [drop, cons]

@[simp]
theorem prependList_nil (t : InfTrace σ) : prependList [] t = t := by rfl

@[simp]
theorem prependList_cons (a : σ) (l : List σ) (t : InfTrace σ) :
    prependList (a :: l) t = cons a (prependList l t) := by rfl

/-- Prepending a list `l` then dropping `l.length` recovers `t`. -/
theorem drop_prependList (l : List σ) (t : InfTrace σ) :
    drop l.length (prependList l t) = t := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, prependList_cons, drop_cons_succ, ih]

/-- Indexing `prependList l t` within `l` recovers `l[i]`. -/
theorem prependList_getElem (l : List σ) (t : InfTrace σ) (i : ℕ) (hi : i < l.length) :
    prependList l t i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simpa [prependList_cons] using ih k (Nat.lt_of_succ_lt_succ hi)

/-- Appending two prepended lists corresponds to iterated `prependList`. -/
theorem prependList_append (l₁ l₂ : List σ) (t : InfTrace σ) :
    prependList (l₁ ++ l₂) t = prependList l₁ (prependList l₂ t) := by
  induction l₁ with
  | nil => rfl
  | cons a l₁ ih => simp [prependList_cons, ih]

/-- Prepending a list of length `l.length` shifts positions `≥ l.length`. -/
theorem prependList_add (l : List σ) (t : InfTrace σ) (n : ℕ) :
    prependList l t (n + l.length) = t n := by
  have h := congrFun (drop_prependList l t) n
  simpa [drop] using h

end InfTrace

/-- Coalescing concatenation of a finite trace `t₁` and an infinite trace `t₂` (overlapping
`t₁.last` with `t₂ 0`). -/
def FinTrace.coalesceInf {σ : Type u} (t₁ : FinTrace σ) (t₂ : InfTrace σ) : InfTrace σ :=
  InfTrace.cons t₁.head (InfTrace.prependList t₁.tail t₂.tail)

@[simp]
theorem FinTrace.coalesceInf_zero {σ : Type u} (t₁ : FinTrace σ) (t₂ : InfTrace σ) :
    t₁.coalesceInf t₂ 0 = t₁.head := by rfl

@[simp]
theorem FinTrace.coalesceInf_pair_succ {σ : Type u} (a b : σ) (t₂ : InfTrace σ) (n : ℕ) :
    (FinTrace.pair a b).coalesceInf t₂ (n + 1) = InfTrace.cons b t₂.tail n := by rfl

@[simp]
theorem FinTrace.cons_coalesceInf {σ : Type u} (a : σ) (t₁ : FinTrace σ) (t₂ : InfTrace σ) :
    (t₁.cons a).coalesceInf t₂ = InfTrace.cons a (t₁.coalesceInf t₂) := by rfl

/-- Dropping `t₁.tail.length` states from `t₁.coalesceInf t₂` recovers `t₂` when
`t₁.last = t₂ 0`. -/
theorem FinTrace.drop_coalesceInf {σ : Type u} {t₁ : FinTrace σ} {t₂ : InfTrace σ}
    (h : t₁.last = t₂ 0) :
    InfTrace.drop t₁.tail.length (t₁.coalesceInf t₂) = t₂ := by
  cases t₁ with
  | mk a l =>
    induction l generalizing a with
    | nil =>
      funext n
      cases n with
      | zero => exact h
      | succ k => rfl
    | cons b l' ih =>
      have hb : (FinTrace.mk b l').last = t₂ 0 := h
      simpa [coalesceInf, InfTrace.prependList_cons] using ih b hb

/-- Indexing `t₁.coalesceInf t₂` within `t₁` agrees with `t₁.get`. -/
theorem FinTrace.coalesceInf_get {σ : Type u} (t₁ : FinTrace σ) (t₂ : InfTrace σ)
    (i : Fin t₁.length) :
    t₁.coalesceInf t₂ i.val = t₁.get i := by
  cases t₁ with
  | mk a l =>
    cases i with
    | mk k hk =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hk' : k' < l.length := by simp [FinTrace.length] at hk; omega
        simp only [coalesceInf, InfTrace.cons_succ, FinTrace.get, List.get_eq_getElem,
          List.getElem_cons_succ]
        exact InfTrace.prependList_getElem l t₂.tail k' hk'

/-- Coalescing of finite and infinite traces is associative. -/
theorem FinTrace.coalesce_coalesceInf {σ : Type u} (t₁ t₂ : FinTrace σ) (t₃ : InfTrace σ) :
    (t₁.coalesce t₂).coalesceInf t₃ = t₁.coalesceInf (t₂.coalesceInf t₃) := by
  cases t₁ with
  | mk a₁ l₁ =>
    cases t₂ with
    | mk a₂ l₂ =>
      simp only [coalesce, coalesceInf, InfTrace.prependList_append]
      rfl

/-- Standard traces `Σ^{*∞} ≜ Σ* ∪ Σ^∞` (`main.tex:29`). -/
abbrev StdTrace (σ : Type u) : Type u := FinTrace σ ⊕ InfTrace σ

namespace StdTrace

variable {σ : Type u}

/-- Finite-trace part `T ∩ Σ*` of a standard trace set `T`. -/
def finSet (T : Set (StdTrace σ)) : Set (FinTrace σ) := Sum.inl ⁻¹' T

/-- Infinite-trace part `T ∩ Σ^∞` of a standard trace set `T`. -/
def infSet (T : Set (StdTrace σ)) : Set (InfTrace σ) := Sum.inr ⁻¹' T

/-- Standard trace set built from its finite part `F ⊆ Σ*` and infinite part `I ⊆ Σ^∞`. -/
def ofParts (F : Set (FinTrace σ)) (I : Set (InfTrace σ)) : Set (StdTrace σ) :=
  (Sum.inl '' F) ∪ (Sum.inr '' I)

@[simp]
theorem mem_finSet {T : Set (StdTrace σ)} {t : FinTrace σ} :
    t ∈ finSet T ↔ Sum.inl t ∈ T := by rfl

@[simp]
theorem mem_infSet {T : Set (StdTrace σ)} {t : InfTrace σ} :
    t ∈ infSet T ↔ Sum.inr t ∈ T := by rfl

@[simp]
theorem inl_mem_ofParts {F : Set (FinTrace σ)} {I : Set (InfTrace σ)} {t : FinTrace σ} :
    Sum.inl t ∈ ofParts F I ↔ t ∈ F := by
  simp [ofParts]

@[simp]
theorem inr_mem_ofParts {F : Set (FinTrace σ)} {I : Set (InfTrace σ)} {t : InfTrace σ} :
    Sum.inr t ∈ ofParts F I ↔ t ∈ I := by
  simp [ofParts]

@[simp]
theorem finSet_ofParts (F : Set (FinTrace σ)) (I : Set (InfTrace σ)) :
    finSet (ofParts F I) = F := by
  ext t; simp

@[simp]
theorem infSet_ofParts (F : Set (FinTrace σ)) (I : Set (InfTrace σ)) :
    infSet (ofParts F I) = I := by
  ext t; simp

/-- Every standard trace set is uniquely determined by its finite and infinite parts. -/
theorem ofParts_finSet_infSet (T : Set (StdTrace σ)) :
    ofParts (finSet T) (infSet T) = T := by
  ext x
  cases x <;> simp

end StdTrace

/-! ### Simple imperative language `ℒ` and well-labeledness -/

/-- Simple imperative language `ℒ` with `skip`, assignment, sequential composition, and labeled
iteration `while^ℓ B do^{ℓ'} Sb ^{ℓ''}` (`Stmt.loop`, `main.tex:29-34, 68-82, 234`). -/
inductive Stmt (L : Type u) (Var : Type v) (Val : Type w) : Type (max u v w) where
  /-- No-op statement `skip` from `atLabel` to `afterLabel`. -/
  | skip (atLabel afterLabel : L)
  /-- Assignment `x := rhs` from `atLabel` to `afterLabel`. -/
  | assign (atLabel afterLabel : L) (x : Var) (rhs : Env Var Val → Val)
  /-- Sequential composition `s₁ ; s₂`. -/
  | seq (s₁ s₂ : Stmt L Var Val)
  /-- Iteration `while^{atLabel} cond do^{bodyLabel} body ^{afterLabel}`. -/
  | loop (atLabel bodyLabel afterLabel : L) (cond : Set (Env Var Val))
      (body : Stmt L Var Val)

namespace Stmt

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Entry program point `at(S)` of a statement `S`. -/
@[expose] def atLabel : Stmt L Var Val → L
  | skip l _ => l
  | assign l _ _ _ => l
  | seq s₁ _ => s₁.atLabel
  | loop l _ _ _ _ => l

/-- Exit program point `after(S)` of a statement `S`. -/
@[expose] def afterLabel : Stmt L Var Val → L
  | skip _ l' => l'
  | assign _ l' _ _ => l'
  | seq _ s₂ => s₂.afterLabel
  | loop _ _ l'' _ _ => l''

@[simp]
theorem atLabel_skip (l l' : L) :
    (Stmt.skip (Var := Var) (Val := Val) l l').atLabel = l := rfl

@[simp]
theorem atLabel_assign (l l' : L) (x : Var) (rhs : Env Var Val → Val) :
    (Stmt.assign l l' x rhs).atLabel = l := rfl

@[simp]
theorem atLabel_seq (s₁ s₂ : Stmt L Var Val) :
    (Stmt.seq s₁ s₂).atLabel = s₁.atLabel := rfl

@[simp]
theorem atLabel_loop (l l' l'' : L) (cond : Set (Env Var Val)) (body : Stmt L Var Val) :
    (Stmt.loop l l' l'' cond body).atLabel = l := rfl

@[simp]
theorem afterLabel_skip (l l' : L) :
    (Stmt.skip (Var := Var) (Val := Val) l l').afterLabel = l' := rfl

@[simp]
theorem afterLabel_assign (l l' : L) (x : Var) (rhs : Env Var Val → Val) :
    (Stmt.assign l l' x rhs).afterLabel = l' := rfl

@[simp]
theorem afterLabel_seq (s₁ s₂ : Stmt L Var Val) :
    (Stmt.seq s₁ s₂).afterLabel = s₂.afterLabel := rfl

@[simp]
theorem afterLabel_loop (l l' l'' : L) (cond : Set (Env Var Val)) (body : Stmt L Var Val) :
    (Stmt.loop l l' l'' cond body).afterLabel = l'' := rfl

/-- Program labels occurring at non-exit positions of a statement `S`. -/
def nonExitLabels : Stmt L Var Val → Set L
  | skip l _ => {l}
  | assign l _ _ _ => {l}
  | seq s₁ s₂ => s₁.nonExitLabels ∪ s₂.nonExitLabels
  | loop l _ _ _ body => {l} ∪ body.nonExitLabels

@[simp]
theorem nonExitLabels_skip (l l' : L) :
    (Stmt.skip (Var := Var) (Val := Val) l l').nonExitLabels = {l} := by rfl

@[simp]
theorem nonExitLabels_assign (l l' : L) (x : Var) (rhs : Env Var Val → Val) :
    (Stmt.assign l l' x rhs).nonExitLabels = {l} := by rfl

@[simp]
theorem nonExitLabels_seq (s₁ s₂ : Stmt L Var Val) :
    (Stmt.seq s₁ s₂).nonExitLabels = s₁.nonExitLabels ∪ s₂.nonExitLabels := by rfl

@[simp]
theorem nonExitLabels_loop (l l' l'' : L) (cond : Set (Env Var Val)) (body : Stmt L Var Val) :
    (Stmt.loop l l' l'' cond body).nonExitLabels = {l} ∪ body.nonExitLabels := by rfl

/-- All program labels occurring in a statement `S` (both non-exit and exit labels). -/
def allLabels (s : Stmt L Var Val) : Set L :=
  s.nonExitLabels ∪ {s.afterLabel}

/-- Characterization of `allLabels` as non-exit labels together with the exit label. -/
theorem mem_allLabels_iff {s : Stmt L Var Val} {l : L} :
    l ∈ s.allLabels ↔ l ∈ s.nonExitLabels ∨ l = s.afterLabel := by
  rfl

/-- Every statement's entry label belongs to its non-exit labels. -/
theorem atLabel_mem_nonExitLabels (s : Stmt L Var Val) :
    s.atLabel ∈ s.nonExitLabels := by
  induction s with
  | skip l _ => simp [atLabel, nonExitLabels]
  | assign l _ _ _ => simp [atLabel, nonExitLabels]
  | seq s₁ s₂ ih₁ _ => exact Or.inl ih₁
  | loop l _ _ _ _ _ => exact Or.inl rfl

/-- Every statement's entry label belongs to its set of all labels. -/
theorem atLabel_mem_allLabels (s : Stmt L Var Val) :
    s.atLabel ∈ s.allLabels :=
  Or.inl s.atLabel_mem_nonExitLabels

/-- Every statement's exit label belongs to its set of all labels. -/
theorem afterLabel_mem_allLabels (s : Stmt L Var Val) :
    s.afterLabel ∈ s.allLabels :=
  Or.inr rfl

/-- Uniqueness and structural matching of program labels in a statement `S` (`main.tex:32-34`). -/
def WellLabeled : Stmt L Var Val → Prop
  | skip l l' => l ≠ l'
  | assign l l' _ _ => l ≠ l'
  | seq s₁ s₂ =>
      s₁.WellLabeled ∧ s₂.WellLabeled ∧ s₁.afterLabel = s₂.atLabel ∧
        Disjoint s₁.nonExitLabels s₂.allLabels
  | loop l l' l'' _ body =>
      body.WellLabeled ∧ body.atLabel = l' ∧ body.afterLabel = l ∧
        l ≠ l' ∧ l'' ≠ l ∧ l'' ≠ l' ∧
        l ∉ body.nonExitLabels ∧ l'' ∉ body.allLabels

/-- Well-labeledness characterization for `skip`. -/
theorem wellLabeled_skip_iff {l l' : L} :
    (Stmt.skip (Var := Var) (Val := Val) l l').WellLabeled ↔ l ≠ l' := by rfl

/-- Well-labeledness characterization for `assign`. -/
theorem wellLabeled_assign_iff {l l' : L} {x : Var} {rhs : Env Var Val → Val} :
    (Stmt.assign l l' x rhs).WellLabeled ↔ l ≠ l' := by rfl

/-- Well-labeledness characterization for sequential composition. -/
theorem wellLabeled_seq_iff {s₁ s₂ : Stmt L Var Val} :
    (Stmt.seq s₁ s₂).WellLabeled ↔
      s₁.WellLabeled ∧ s₂.WellLabeled ∧ s₁.afterLabel = s₂.atLabel ∧
        Disjoint s₁.nonExitLabels s₂.allLabels := by rfl

/-- Well-labeledness characterization for `while` loops. -/
theorem wellLabeled_loop_iff {l l' l'' : L} {cond : Set (Env Var Val)} {body : Stmt L Var Val} :
    (Stmt.loop l l' l'' cond body).WellLabeled ↔
      body.WellLabeled ∧ body.atLabel = l' ∧ body.afterLabel = l ∧
        l ≠ l' ∧ l'' ≠ l ∧ l'' ≠ l' ∧
        l ∉ body.nonExitLabels ∧ l'' ∉ body.allLabels := by rfl

/-- In a well-labeled statement, the exit label does not occur among its non-exit labels. -/
theorem WellLabeled.afterLabel_notMem_nonExitLabels {s : Stmt L Var Val} (hs : s.WellLabeled) :
    s.afterLabel ∉ s.nonExitLabels := by
  induction s with
  | skip l l' =>
    simpa [WellLabeled, afterLabel, nonExitLabels] using hs.symm
  | assign l l' _ _ =>
    simpa [WellLabeled, afterLabel, nonExitLabels] using hs.symm
  | seq s₁ s₂ _ ih₂ =>
    rcases hs with ⟨_, hs₂, _, hdisj⟩
    intro hmem
    rcases hmem with h1 | h2
    · exact Set.disjoint_left.mp hdisj h1 s₂.afterLabel_mem_allLabels
    · exact ih₂ hs₂ h2
  | loop l l' l'' _ body _ =>
    rcases hs with ⟨_, _, _, _, hne, _, _, hnot⟩
    intro hmem
    rcases hmem with h1 | h2
    · exact hne (Set.mem_singleton_iff.mp h1)
    · exact hnot (Or.inl h2)

/-- In a well-labeled statement, the entry and exit labels are distinct. -/
theorem WellLabeled.atLabel_ne_afterLabel {s : Stmt L Var Val} (hs : s.WellLabeled) :
    s.atLabel ≠ s.afterLabel := by
  intro heq
  exact hs.afterLabel_notMem_nonExitLabels (heq ▸ s.atLabel_mem_nonExitLabels)

end Stmt

/-! ### Standard trace semantics `⟦S⟧*`, `⟦S⟧^∞`, `⟦S⟧^{*∞}` (`main.tex:34-53`) -/

section StandardSemantics

variable {L : Type u} {Var : Type v} {Val : Type w}

/-- Monotone finite-trace loop transformer `B*⟦S⟧` on `wp(Σ*)` (`eq:def:Bast`, `main.tex:36-39`). -/
def whileFinStep (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    Set (FinTrace (State L Var Val)) →o Set (FinTrace (State L Var Val)) where
  toFun X :=
    { t | (∃ ρ ∉ cond, t = FinTrace.pair (l, ρ) (l'', ρ)) ∨
          (∃ ρ ∈ cond, ∃ tb ∈ bodyFin, ∃ tr ∈ X,
            tb.head = (l', ρ) ∧ tb.last.1 = l ∧ tr.head = tb.last ∧
            t = FinTrace.cons (l, ρ) (tb.coalesce tr)) }
  monotone' _ _ hXY _ ht := by
    rcases ht with h | ⟨ρ, hρ, tb, htb, tr, htr, h1, h2, h3, h4⟩
    · exact Or.inl h
    · exact Or.inr ⟨ρ, hρ, tb, htb, tr, hXY htr, h1, h2, h3, h4⟩

/-- Membership characterization of `whileFinStep`. -/
theorem mem_whileFinStep_iff {l l' l'' : L} {cond : Set (Env Var Val)}
    {bodyFin X : Set (FinTrace (State L Var Val))} {t : FinTrace (State L Var Val)} :
    t ∈ whileFinStep l l' l'' cond bodyFin X ↔
      (∃ ρ ∉ cond, t = FinTrace.pair (l, ρ) (l'', ρ)) ∨
      (∃ ρ ∈ cond, ∃ tb ∈ bodyFin, ∃ tr ∈ X,
        tb.head = (l', ρ) ∧ tb.last.1 = l ∧ tr.head = tb.last ∧
        t = FinTrace.cons (l, ρ) (tb.coalesce tr)) := by
  rfl

/-- Fixpoint equality `lfp_⊆ B*⟦S⟧ = gfp_⊆ B*⟦S⟧` on finite traces (`main.tex:46, 53`). Every
recursive application of `B*⟦S⟧` strictly increases trace length, so every post-fixpoint is
contained in the least fixpoint by strong induction on trace length. -/
theorem whileFinStep_lfp_eq_gfp (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    (whileFinStep l l' l'' cond bodyFin).lfp = (whileFinStep l l' l'' cond bodyFin).gfp := by
  apply le_antisymm
  · exact OrderHom.lfp_le_gfp _
  · intro t ht
    suffices ∀ n : ℕ, ∀ t : FinTrace (State L Var Val),
        t.length = n → t ∈ (whileFinStep l l' l'' cond bodyFin).gfp →
        t ∈ (whileFinStep l l' l'' cond bodyFin).lfp from
      this t.length t rfl ht
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hlen ht_gfp
      have ht_step : t ∈ whileFinStep l l' l'' cond bodyFin
          (whileFinStep l l' l'' cond bodyFin).gfp := by
        rwa [OrderHom.map_gfp]
      rw [← OrderHom.map_lfp]
      rcases ht_step with hbase | ⟨ρ, hρ, tb, htb, tr, htr, h1, h2, h3, h4⟩
      · exact Or.inl hbase
      · have hlt : tr.length < n := by
          rw [← hlen, h4, FinTrace.cons_length, FinTrace.coalesce_length, FinTrace.length,
            FinTrace.length]
          omega
        exact Or.inr ⟨ρ, hρ, tb, htb, tr, ih tr.length hlt tr rfl htr, h1, h2, h3, h4⟩

/-- Monotone infinite-trace loop transformer `F^∞⟦S⟧` on `wp(Σ^∞)`
(`eq:def:Foo`, `main.tex:40-44`). -/
def whileInfStep (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) :
    Set (InfTrace (State L Var Val)) →o Set (InfTrace (State L Var Val)) where
  toFun X :=
    { t | (∃ ρ ∈ cond, ∃ tb ∈ bodyFin, ∃ tr ∈ X,
            tb.head = (l', ρ) ∧ tb.last.1 = l ∧ tr 0 = tb.last ∧
            t = InfTrace.cons (l, ρ) (tb.coalesceInf tr)) ∨
          (∃ ρ ∈ cond, ∃ tb ∈ bodyInf,
            tb 0 = (l', ρ) ∧ t = InfTrace.cons (l, ρ) tb) }
  monotone' _ _ hXY _ ht := by
    rcases ht with ⟨ρ, hρ, tb, htb, tr, htr, h1, h2, h3, h4⟩ | hdiv
    · exact Or.inl ⟨ρ, hρ, tb, htb, tr, hXY htr, h1, h2, h3, h4⟩
    · exact Or.inr hdiv

/-- Membership characterization of `whileInfStep`. -/
theorem mem_whileInfStep_iff {l l' : L} {cond : Set (Env Var Val)}
    {bodyFin : Set (FinTrace (State L Var Val))}
    {bodyInf X : Set (InfTrace (State L Var Val))} {t : InfTrace (State L Var Val)} :
    t ∈ whileInfStep l l' cond bodyFin bodyInf X ↔
      (∃ ρ ∈ cond, ∃ tb ∈ bodyFin, ∃ tr ∈ X,
        tb.head = (l', ρ) ∧ tb.last.1 = l ∧ tr 0 = tb.last ∧
        t = InfTrace.cons (l, ρ) (tb.coalesceInf tr)) ∨
      (∃ ρ ∈ cond, ∃ tb ∈ bodyInf,
        tb 0 = (l', ρ) ∧ t = InfTrace.cons (l, ρ) tb) := by
  rfl

/-- Standard finite trace semantics `⟦S⟧* ∈ wp(Σ*)` defined by structural induction
(`main.tex:33-50`). -/
def semFin [DecidableEq Var] : Stmt L Var Val → Set (FinTrace (State L Var Val))
  | .skip l l' => { t | ∃ ρ : Env Var Val, t = FinTrace.pair (l, ρ) (l', ρ) }
  | .assign l l' x rhs =>
      { t | ∃ ρ : Env Var Val, t = FinTrace.pair (l, ρ) (l', Function.update ρ x (rhs ρ)) }
  | .seq s₁ s₂ =>
      { t | ∃ t₁ ∈ semFin s₁, ∃ t₂ ∈ semFin s₂,
          t₁.last = t₂.head ∧ t = t₁.coalesce t₂ }
  | .loop l l' l'' cond body =>
      (whileFinStep l l' l'' cond (semFin body)).lfp

/-- Standard infinite trace semantics `⟦S⟧^∞ ∈ wp(Σ^∞)` defined by structural induction
(`main.tex:33-50`). -/
def semInf [DecidableEq Var] : Stmt L Var Val → Set (InfTrace (State L Var Val))
  | .skip _ _ => ∅
  | .assign _ _ _ _ => ∅
  | .seq s₁ s₂ =>
      semInf s₁ ∪
        { t | ∃ t₁ ∈ semFin s₁, ∃ t₂ ∈ semInf s₂,
            t₁.last = t₂ 0 ∧ t = t₁.coalesceInf t₂ }
  | .loop l l' _ cond body =>
      (whileInfStep l l' cond (semFin body) (semInf body)).gfp

/-- Combined standard trace semantics `⟦S⟧^{*∞} ≜ ⟦S⟧* ∪ ⟦S⟧^∞ ∈ wp(Σ^{*∞})`
(`main.tex:50`). -/
def semStd [DecidableEq Var] (s : Stmt L Var Val) : Set (StdTrace (State L Var Val)) :=
  StdTrace.ofParts (semFin s) (semInf s)

/-- Membership in finite trace semantics of `skip`. -/
theorem mem_semFin_skip_iff [DecidableEq Var] {l l' : L} {t : FinTrace (State L Var Val)} :
    t ∈ semFin (Stmt.skip l l') ↔ ∃ ρ : Env Var Val, t = FinTrace.pair (l, ρ) (l', ρ) := by
  rfl

/-- Membership in finite trace semantics of `assign`. -/
theorem mem_semFin_assign_iff [DecidableEq Var] {l l' : L} {x : Var} {rhs : Env Var Val → Val}
    {t : FinTrace (State L Var Val)} :
    t ∈ semFin (Stmt.assign l l' x rhs) ↔
      ∃ ρ : Env Var Val, t = FinTrace.pair (l, ρ) (l', Function.update ρ x (rhs ρ)) := by
  rfl

/-- Membership in finite trace semantics of sequential composition. -/
theorem mem_semFin_seq_iff [DecidableEq Var] {s₁ s₂ : Stmt L Var Val}
    {t : FinTrace (State L Var Val)} :
    t ∈ semFin (Stmt.seq s₁ s₂) ↔
      ∃ t₁ ∈ semFin s₁, ∃ t₂ ∈ semFin s₂, t₁.last = t₂.head ∧ t = t₁.coalesce t₂ := by
  rfl

/-- Characterization of finite trace semantics of a `while` loop as a least fixpoint. -/
theorem semFin_loop_eq_lfp [DecidableEq Var] (l l' l'' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) :
    semFin (.loop l l' l'' cond body) = (whileFinStep l l' l'' cond (semFin body)).lfp := by
  rfl

@[simp]
theorem semInf_skip [DecidableEq Var] (l l' : L) :
    semInf (Stmt.skip (Var := Var) (Val := Val) l l') = ∅ := by rfl

@[simp]
theorem semInf_assign [DecidableEq Var] (l l' : L) (x : Var) (rhs : Env Var Val → Val) :
    semInf (Stmt.assign l l' x rhs) = ∅ := by rfl

/-- Membership in infinite trace semantics of sequential composition. -/
theorem mem_semInf_seq_iff [DecidableEq Var] {s₁ s₂ : Stmt L Var Val}
    {t : InfTrace (State L Var Val)} :
    t ∈ semInf (Stmt.seq s₁ s₂) ↔
      t ∈ semInf s₁ ∨
        ∃ t₁ ∈ semFin s₁, ∃ t₂ ∈ semInf s₂, t₁.last = t₂ 0 ∧ t = t₁.coalesceInf t₂ := by
  rfl

/-- Characterization of infinite trace semantics of a `while` loop as a greatest fixpoint. -/
theorem semInf_loop_eq_gfp [DecidableEq Var] (l l' l'' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) :
    semInf (.loop l l' l'' cond body) =
      (whileInfStep l l' cond (semFin body) (semInf body)).gfp := by
  rfl

@[simp]
theorem finSet_semStd [DecidableEq Var] (s : Stmt L Var Val) :
    StdTrace.finSet (semStd s) = semFin s :=
  StdTrace.finSet_ofParts _ _

@[simp]
theorem infSet_semStd [DecidableEq Var] (s : Stmt L Var Val) :
    StdTrace.infSet (semStd s) = semInf s :=
  StdTrace.infSet_ofParts _ _

/-- For `while`, `semFin` coincides with the greatest fixpoint of `B*⟦S⟧` (`main.tex:46, 53`). -/
theorem semFin_loop_eq_gfp [DecidableEq Var] (l l' l'' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) :
    semFin (.loop l l' l'' cond body) = (whileFinStep l l' l'' cond (semFin body)).gfp :=
  whileFinStep_lfp_eq_gfp l l' l'' cond (semFin body)

/-- Unfolding equation for finite trace semantics of a `while` loop. -/
theorem semFin_loop_unfold [DecidableEq Var] (l l' l'' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) :
    whileFinStep l l' l'' cond (semFin body) (semFin (.loop l l' l'' cond body)) =
      semFin (.loop l l' l'' cond body) :=
  OrderHom.map_lfp _

/-- Unfolding equation for infinite trace semantics of a `while` loop. -/
theorem semInf_loop_unfold [DecidableEq Var] (l l' l'' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) :
    whileInfStep l l' cond (semFin body) (semInf body) (semInf (.loop l l' l'' cond body)) =
      semInf (.loop l l' l'' cond body) :=
  OrderHom.map_gfp _

/-! ### Label invariants and suffix closure of finite traces -/

/-- Every finite trace of a well-labeled statement starts at `s.atLabel`, ends at `s.afterLabel`,
and visits only labels in `s.nonExitLabels` at all non-final positions. -/
theorem semFin_wellLabeled_labels [DecidableEq Var] {s : Stmt L Var Val} (hs : s.WellLabeled) :
    ∀ t ∈ semFin s,
      t.head.1 = s.atLabel ∧ t.last.1 = s.afterLabel ∧
        ∀ i : ℕ, (hi : i < t.tail.length) →
          (t.get ⟨i, Nat.lt_succ_of_lt hi⟩).1 ∈ s.nonExitLabels := by
  induction s with
  | skip l l' =>
    rintro t ⟨ρ, rfl⟩
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp [FinTrace.pair] at hi; omega
    subst hi0
    exact Set.mem_singleton _
  | assign l l' x rhs =>
    rintro t ⟨ρ, rfl⟩
    refine ⟨rfl, rfl, fun i hi => ?_⟩
    have hi0 : i = 0 := by simp [FinTrace.pair] at hi; omega
    subst hi0
    exact Set.mem_singleton _
  | seq s₁ s₂ ih₁ ih₂ =>
    rcases hs with ⟨hs₁, hs₂, _, _⟩
    rintro t ⟨t₁, ht₁, t₂, ht₂, hjoin, rfl⟩
    rcases ih₁ hs₁ t₁ ht₁ with ⟨h1h, _, h1m⟩
    rcases ih₂ hs₂ t₂ ht₂ with ⟨_, h2l, h2m⟩
    refine ⟨h1h, ?_, fun i hi => ?_⟩
    · rw [FinTrace.coalesce_last hjoin]; exact h2l
    · have hi' : i < t₁.tail.length + t₂.tail.length := by
        simpa [FinTrace.coalesce_tail] using hi
      by_cases hlt : i < t₁.tail.length
      · have hg := FinTrace.get_coalesce_left t₁ t₂ i (Nat.lt_succ_of_lt hlt)
        change ((t₁.coalesce t₂).get ⟨i, _⟩).1 ∈ _
        rw [hg]
        exact Or.inl (h1m i hlt)
      · have hle : t₁.tail.length ≤ i := Nat.le_of_not_lt hlt
        set j := i - t₁.tail.length
        have hj : j < t₂.tail.length := by omega
        have hij : t₁.tail.length + j = i := by omega
        have hg := FinTrace.get_coalesce_right hjoin j (Nat.lt_succ_of_lt hj)
        have hidx_lt : t₁.tail.length + j < (t₁.coalesce t₂).length := by
          rw [FinTrace.coalesce_length, FinTrace.length]; omega
        have hcast : (t₁.coalesce t₂).get ⟨i, Nat.lt_succ_of_lt hi⟩ =
            (t₁.coalesce t₂).get ⟨t₁.tail.length + j, hidx_lt⟩ := by
          congr 1; exact Fin.ext hij.symm
        rw [hcast, hg]
        exact Or.inr (h2m j hj)
  | loop l l' l'' cond body ihb =>
    rcases hs with ⟨hsb, _, _, _, _, _, _, _⟩
    set P : Set (FinTrace (State L Var Val)) :=
      { t | t.head.1 = l ∧ t.last.1 = l'' ∧
          ∀ i : ℕ, (hi : i < t.tail.length) →
            (t.get ⟨i, Nat.lt_succ_of_lt hi⟩).1 ∈ ({l} ∪ body.nonExitLabels : Set L) }
    have hP : whileFinStep l l' l'' cond (semFin body) P ⊆ P := by
      intro t ht
      rcases ht with ⟨ρ, _, rfl⟩ | ⟨ρ, _, tb, htb, tr, htr, _, _, hjoin, rfl⟩
      · refine ⟨rfl, rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by simp [FinTrace.pair] at hi; omega
        subst hi0
        exact Or.inl rfl
      · rcases ihb hsb tb htb with ⟨_, _, hbm⟩
        rcases htr with ⟨_, hrl, hrm⟩
        refine ⟨rfl, ?_, fun i hi => ?_⟩
        · rw [FinTrace.cons_last, FinTrace.coalesce_last hjoin.symm]; exact hrl
        · cases i with
          | zero => exact Or.inl rfl
          | succ k =>
            have hk : k < (tb.coalesce tr).tail.length := by
              simp only [FinTrace.cons_tail, List.length_cons] at hi; omega
            have hstep : (FinTrace.cons (l, ρ) (tb.coalesce tr)).get
                ⟨k + 1, Nat.lt_succ_of_lt hi⟩ =
                (tb.coalesce tr).get ⟨k, Nat.lt_succ_of_lt hk⟩ :=
              FinTrace.get_cons_succ _ _ ⟨k, Nat.lt_succ_of_lt hk⟩
            rw [hstep]
            have hk' : k < tb.tail.length + tr.tail.length := by
              simpa [FinTrace.coalesce_tail] using hk
            by_cases hlt : k < tb.tail.length
            · have hg := FinTrace.get_coalesce_left tb tr k (Nat.lt_succ_of_lt hlt)
              change ((tb.coalesce tr).get ⟨k, _⟩).1 ∈ _
              rw [hg]
              exact Or.inr (hbm k hlt)
            · have hle : tb.tail.length ≤ k := Nat.le_of_not_lt hlt
              set j := k - tb.tail.length
              have hj : j < tr.tail.length := by omega
              have hkj : tb.tail.length + j = k := by omega
              have hg := FinTrace.get_coalesce_right hjoin.symm j (Nat.lt_succ_of_lt hj)
              have hidx_lt : tb.tail.length + j < (tb.coalesce tr).length := by
                rw [FinTrace.coalesce_length, FinTrace.length]; omega
              have hcast : (tb.coalesce tr).get ⟨k, Nat.lt_succ_of_lt hk⟩ =
                  (tb.coalesce tr).get ⟨tb.tail.length + j, hidx_lt⟩ := by
                congr 1; exact Fin.ext hkj.symm
              rw [hcast, hg]
              exact hrm j hj
    exact OrderHom.lfp_le _ hP

/-- Every state of a finite trace of a well-labeled statement has label in `s.allLabels`. -/
theorem semFin_wellLabeled_allLabels [DecidableEq Var] {s : Stmt L Var Val} (hs : s.WellLabeled)
    {t : FinTrace (State L Var Val)} (ht : t ∈ semFin s) (i : Fin t.length) :
    (t.get i).1 ∈ s.allLabels := by
  rcases semFin_wellLabeled_labels hs t ht with ⟨_, hlast, hmid⟩
  by_cases hlt : i.val < t.tail.length
  · exact Or.inl (hmid i.val hlt)
  · have heq : i.val = t.tail.length := by
      have hi := i.isLt
      simp only [FinTrace.length] at hi
      omega
    have hfi : i = ⟨t.tail.length, Nat.lt_succ_self _⟩ := Fin.ext heq
    rw [hfi, FinTrace.get_last, hlast]
    exact Or.inr rfl

/-- Any suffix of a finite trace `t ∈ ⟦S⟧*` of a well-labeled statement starting at a state with
label `S.atLabel` is itself in `⟦S⟧*`. -/
theorem semFin_wellLabeled_suffix [DecidableEq Var] {s : Stmt L Var Val} (hs : s.WellLabeled) :
    ∀ t ∈ semFin s, ∀ (k : ℕ) (hk : k < t.length),
      (t.get ⟨k, hk⟩).1 = s.atLabel → t.drop k hk ∈ semFin s := by
  induction s with
  | skip l l' =>
    rintro t ⟨ρ, rfl⟩ k hk hlab
    cases k with
    | zero => exact ⟨ρ, rfl⟩
    | succ k' =>
      have hk0 : k' = 0 := by simp [FinTrace.pair, FinTrace.length] at hk; omega
      subst hk0
      exact absurd hlab.symm hs
  | assign l l' x rhs =>
    rintro t ⟨ρ, rfl⟩ k hk hlab
    cases k with
    | zero => exact ⟨ρ, rfl⟩
    | succ k' =>
      have hk0 : k' = 0 := by simp [FinTrace.pair, FinTrace.length] at hk; omega
      subst hk0
      exact absurd hlab.symm hs
  | seq s₁ s₂ ih₁ _ =>
    rcases hs with ⟨hs₁, hs₂, _, hdisj⟩
    rintro t ⟨t₁, ht₁, t₂, ht₂, hjoin, rfl⟩ k hk hlab
    by_cases hlt : k < t₁.tail.length
    · have hk1 : k < t₁.length := Nat.lt_succ_of_lt hlt
      have hg := FinTrace.get_coalesce_left t₁ t₂ k hk1
      have hlab1 : (t₁.get ⟨k, hk1⟩).1 = s₁.atLabel := by
        simpa [hg, Stmt.atLabel] using hlab
      rw [FinTrace.drop_coalesce_left t₁ t₂ k hk1]
      refine ⟨t₁.drop k hk1, ih₁ hs₁ t₁ ht₁ k hk1 hlab1, t₂, ht₂, ?_, rfl⟩
      rw [FinTrace.drop_last]
      exact hjoin
    · exfalso
      have hle : t₁.tail.length ≤ k := Nat.le_of_not_lt hlt
      set j := k - t₁.tail.length
      have hj : j < t₂.length := by
        rw [FinTrace.coalesce_length] at hk
        simp only [FinTrace.length] at hk ⊢
        omega
      have hkj : t₁.tail.length + j = k := by omega
      have hg := FinTrace.get_coalesce_right hjoin j hj
      have hidx_lt : t₁.tail.length + j < (t₁.coalesce t₂).length := by
        rw [FinTrace.coalesce_length, FinTrace.length]
        simp only [FinTrace.length] at hj
        omega
      have hcast : (t₁.coalesce t₂).get ⟨k, hk⟩ =
          (t₁.coalesce t₂).get ⟨t₁.tail.length + j, hidx_lt⟩ := by
        congr 1; exact Fin.ext hkj.symm
      rw [hcast, hg] at hlab
      have hmem2 := semFin_wellLabeled_allLabels hs₂ ht₂ ⟨j, hj⟩
      rw [hlab] at hmem2
      exact Set.disjoint_left.mp hdisj s₁.atLabel_mem_nonExitLabels hmem2
  | loop l l' l'' cond body _ =>
    rcases hs with ⟨hsb, _, _, _, hne, _, hlnot, _⟩
    set S := Stmt.loop l l' l'' cond body
    set P : Set (FinTrace (State L Var Val)) :=
      { t | t ∈ semFin S ∧ ∀ (k : ℕ) (hk : k < t.length),
          (t.get ⟨k, hk⟩).1 = l → t.drop k hk ∈ semFin S }
    have hP : whileFinStep l l' l'' cond (semFin body) P ⊆ P := by
      intro t ht
      have ht_sem : t ∈ semFin S := by
        rw [← semFin_loop_unfold]
        exact (whileFinStep l l' l'' cond (semFin body)).monotone
          (fun _ (hx : _ ∈ P) => hx.1) ht
      refine ⟨ht_sem, fun k hk hlab => ?_⟩
      rcases ht with ⟨ρ, _, rfl⟩ | ⟨ρ, _, tb, htb, tr, ⟨_, htr_suf⟩, _, _, hjoin, rfl⟩
      · cases k with
        | zero => exact ht_sem
        | succ k' =>
          have hk0 : k' = 0 := by simp [FinTrace.pair, FinTrace.length] at hk; omega
          subst hk0
          exact absurd hlab hne
      · cases k with
        | zero => exact ht_sem
        | succ k' =>
          have hk' : k' < (tb.coalesce tr).length := Nat.lt_of_succ_lt_succ hk
          rw [FinTrace.get_cons_succ _ _ ⟨k', hk'⟩] at hlab
          rw [FinTrace.drop_cons_succ _ _ k' hk']
          by_cases hlt : k' < tb.tail.length
          · exfalso
            have hg := FinTrace.get_coalesce_left tb tr k' (Nat.lt_succ_of_lt hlt)
            have hmid := (semFin_wellLabeled_labels hsb tb htb).2.2 k' hlt
            rw [hg] at hlab
            rw [hlab] at hmid
            exact hlnot hmid
          · have hle : tb.tail.length ≤ k' := Nat.le_of_not_lt hlt
            set j := k' - tb.tail.length
            have hj : j < tr.length := by
              rw [FinTrace.coalesce_length] at hk'
              simp only [FinTrace.length] at hk' ⊢
              omega
            have hkj : tb.tail.length + j = k' := by omega
            have hg := FinTrace.get_coalesce_right hjoin.symm j hj
            have hidx_lt : tb.tail.length + j < (tb.coalesce tr).length := by
              rw [FinTrace.coalesce_length, FinTrace.length]
              simp only [FinTrace.length] at hj
              omega
            have hcast : (tb.coalesce tr).get ⟨k', hk'⟩ =
                (tb.coalesce tr).get ⟨tb.tail.length + j, hidx_lt⟩ := by
              congr 1; exact Fin.ext hkj.symm
            rw [hcast, hg] at hlab
            have hd := FinTrace.drop_coalesce_right hjoin.symm j hj
            rw [FinTrace.drop_congr hk' hidx_lt hkj.symm, hd]
            exact htr_suf j hj hlab
    intro t ht
    exact (OrderHom.lfp_le _ hP ht).2

/-! ### Computational ordering `⊑` and combined fixpoint (`main.tex:58`) -/

/-- Wrapper for sets of standard traces equipped with Cousot–Cousot's computational ordering
`X ⊑ Y ↔ (X ∩ Σ* ⊆ Y ∩ Σ*) ∧ (Y ∩ Σ^∞ ⊆ X ∩ Σ^∞)` (`main.tex:58`). -/
@[ext]
structure CompSet (σ : Type u) : Type u where
  /-- Underlying set of standard traces. -/
  toSet : Set (StdTrace σ)

namespace CompSet

variable {σ : Type u}

/-- Computational ordering `X ⊑ Y`: inclusion on finite traces and reverse inclusion on infinite
traces (`main.tex:58`). -/
instance instLE : LE (CompSet σ) where
  le X Y := StdTrace.finSet X.toSet ⊆ StdTrace.finSet Y.toSet ∧
    StdTrace.infSet Y.toSet ⊆ StdTrace.infSet X.toSet

/-- Equivalence between `CompSet σ` and `Set (FinTrace σ) × (Set (InfTrace σ))ᵒᵈ`. -/
def equivProdDual (σ : Type u) :
    CompSet σ ≃ Set (FinTrace σ) × (Set (InfTrace σ))ᵒᵈ where
  toFun X := (StdTrace.finSet X.toSet, OrderDual.toDual (StdTrace.infSet X.toSet))
  invFun p := ⟨StdTrace.ofParts p.1 (OrderDual.ofDual p.2)⟩
  left_inv X := CompSet.ext (StdTrace.ofParts_finSet_infSet X.toSet)
  right_inv p := by
    rcases p with ⟨F, I⟩
    ext <;> simp

/-- `CompSet σ` forms a complete lattice under the computational ordering `⊑` (`main.tex:58`). -/
instance instCompleteLattice : CompleteLattice (CompSet σ) where
  le := (· ≤ ·)
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩
  le_antisymm X Y h1 h2 := by
    apply (equivProdDual σ).injective
    exact Prod.ext (Set.Subset.antisymm h1.1 h2.1)
      (OrderDual.toDual.injective (Set.Subset.antisymm h2.2 h1.2))
  sup X Y := ⟨StdTrace.ofParts (StdTrace.finSet X.toSet ∪ StdTrace.finSet Y.toSet)
    (StdTrace.infSet X.toSet ∩ StdTrace.infSet Y.toSet)⟩
  le_sup_left X Y := ⟨by simp, by simp⟩
  le_sup_right X Y := ⟨by simp, by simp⟩
  sup_le X Y Z hX hY := ⟨by simpa using Set.union_subset hX.1 hY.1,
    by simpa using Set.subset_inter hX.2 hY.2⟩
  inf X Y := ⟨StdTrace.ofParts (StdTrace.finSet X.toSet ∩ StdTrace.finSet Y.toSet)
    (StdTrace.infSet X.toSet ∪ StdTrace.infSet Y.toSet)⟩
  inf_le_left X Y := ⟨by simp, by simp⟩
  inf_le_right X Y := ⟨by simp, by simp⟩
  le_inf X Y Z hX hY := ⟨by simpa using Set.subset_inter hX.1 hY.1,
    by simpa using Set.union_subset hX.2 hY.2⟩
  sSup S := ⟨StdTrace.ofParts (⋃ X ∈ S, StdTrace.finSet X.toSet)
    (⋂ X ∈ S, StdTrace.infSet X.toSet)⟩
  isLUB_sSup S := by
    refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [StdTrace.finSet_ofParts]
        exact Set.subset_biUnion_of_mem (u := fun Z : CompSet σ => StdTrace.finSet Z.toSet) hX
      · simp only [StdTrace.infSet_ofParts]
        exact Set.biInter_subset_of_mem hX
    · refine ⟨?_, ?_⟩
      · simp only [StdTrace.finSet_ofParts]
        exact Set.iUnion₂_subset fun X hX => (hY hX).1
      · simp only [StdTrace.infSet_ofParts]
        exact Set.subset_iInter₂ fun X hX => (hY hX).2
  sInf S := ⟨StdTrace.ofParts (⋂ X ∈ S, StdTrace.finSet X.toSet)
    (⋃ X ∈ S, StdTrace.infSet X.toSet)⟩
  isGLB_sInf S := by
    refine ⟨fun X hX => ?_, fun Y hY => ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [StdTrace.finSet_ofParts]
        exact Set.biInter_subset_of_mem hX
      · simp only [StdTrace.infSet_ofParts]
        exact Set.subset_biUnion_of_mem (u := fun Z : CompSet σ => StdTrace.infSet Z.toSet) hX
    · refine ⟨?_, ?_⟩
      · simp only [StdTrace.finSet_ofParts]
        exact Set.subset_iInter₂ fun X hX => (hY hX).1
      · simp only [StdTrace.infSet_ofParts]
        exact Set.iUnion₂_subset fun X hX => (hY hX).2
  top := ⟨StdTrace.ofParts Set.univ ∅⟩
  bot := ⟨StdTrace.ofParts ∅ Set.univ⟩
  le_top X := ⟨by simp, by simp⟩
  bot_le X := ⟨by simp, by simp⟩

/-- Order isomorphism `CompSet σ ≃o Set (FinTrace σ) × (Set (InfTrace σ))ᵒᵈ`. -/
def orderIsoProdDual (σ : Type u) :
    CompSet σ ≃o Set (FinTrace σ) × (Set (InfTrace σ))ᵒᵈ where
  toEquiv := equivProdDual σ
  map_rel_iff' := Iff.rfl

/-- Characterization of the computational ordering on `CompSet`. -/
theorem le_iff {X Y : CompSet σ} :
    X ≤ Y ↔ StdTrace.finSet X.toSet ⊆ StdTrace.finSet Y.toSet ∧
      StdTrace.infSet Y.toSet ⊆ StdTrace.infSet X.toSet := by
  rfl

end CompSet

/-- `B*⟦S⟧` viewed as a `⊑`-monotone operator on `CompSet` (`main.tex:58`). -/
def whileFinStepComp (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val))) :
    CompSet (State L Var Val) →o CompSet (State L Var Val) where
  toFun X := ⟨StdTrace.ofParts (whileFinStep l l' l'' cond bodyFin (StdTrace.finSet X.toSet)) ∅⟩
  monotone' X Y hXY := by
    refine ⟨?_, ?_⟩
    · simp only [StdTrace.finSet_ofParts]
      exact (whileFinStep l l' l'' cond bodyFin).monotone hXY.1
    · simp

/-- `F^∞⟦S⟧` viewed as a `⊑`-monotone operator on `CompSet` (`main.tex:58`). -/
def whileInfStepComp (l l' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) :
    CompSet (State L Var Val) →o CompSet (State L Var Val) where
  toFun X := ⟨StdTrace.ofParts ∅
    (whileInfStep l l' cond bodyFin bodyInf (StdTrace.infSet X.toSet))⟩
  monotone' X Y hXY := by
    refine ⟨?_, ?_⟩
    · simp
    · simp only [StdTrace.infSet_ofParts]
      exact (whileInfStep l l' cond bodyFin bodyInf).monotone hXY.2

/-- Combined loop transformer `λ X. B*⟦S⟧(X ∩ Σ*) ∪ F^∞⟦S⟧(X ∩ Σ^∞)` monotone under the
computational ordering `⊑` (`main.tex:58`). -/
def whileCompStep (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) :
    CompSet (State L Var Val) →o CompSet (State L Var Val) where
  toFun X :=
    ⟨StdTrace.ofParts
      (whileFinStep l l' l'' cond bodyFin (StdTrace.finSet X.toSet))
      (whileInfStep l l' cond bodyFin bodyInf (StdTrace.infSet X.toSet))⟩
  monotone' X Y hXY := by
    refine ⟨?_, ?_⟩
    · simp only [StdTrace.finSet_ofParts]
      exact (whileFinStep l l' l'' cond bodyFin).monotone hXY.1
    · simp only [StdTrace.infSet_ofParts]
      exact (whileInfStep l l' cond bodyFin bodyInf).monotone hXY.2

/-- Finite-trace projection of `whileCompStep`. -/
@[simp]
theorem finSet_whileCompStep (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) (X : CompSet (State L Var Val)) :
    StdTrace.finSet (whileCompStep l l' l'' cond bodyFin bodyInf X).toSet =
      whileFinStep l l' l'' cond bodyFin (StdTrace.finSet X.toSet) := by
  exact StdTrace.finSet_ofParts _ _

/-- Infinite-trace projection of `whileCompStep`. -/
@[simp]
theorem infSet_whileCompStep (l l' l'' : L) (cond : Set (Env Var Val))
    (bodyFin : Set (FinTrace (State L Var Val)))
    (bodyInf : Set (InfTrace (State L Var Val))) (X : CompSet (State L Var Val)) :
    StdTrace.infSet (whileCompStep l l' l'' cond bodyFin bodyInf X).toSet =
      whileInfStep l l' cond bodyFin bodyInf (StdTrace.infSet X.toSet) := by
  exact StdTrace.infSet_ofParts _ _

/-- Combined fixpoint theorem (`main.tex:58`):
`⟦S⟧^{*∞} = lfp_⊑ (λ X. B*⟦S⟧(X ∩ Σ*) ∪ F^∞⟦S⟧(X ∩ Σ^∞))`. -/
theorem whileCompStep_lfp_eq_semStd [DecidableEq Var] (l l' l'' : L) (cond : Set (Env Var Val))
    (body : Stmt L Var Val) :
    ((whileCompStep l l' l'' cond (semFin body) (semInf body)).lfp).toSet =
      semStd (.loop l l' l'' cond body) := by
  set F := whileFinStep l l' l'' cond (semFin body)
  set G := whileInfStep l l' cond (semFin body) (semInf body)
  set H := whileCompStep l l' l'' cond (semFin body) (semInf body)
  have hcomp : H.lfp = ⟨semStd (.loop l l' l'' cond body)⟩ := by
    apply le_antisymm
    · apply OrderHom.lfp_le
      refine ⟨?_, ?_⟩
      · rw [finSet_whileCompStep, finSet_semStd]
        exact le_of_eq (OrderHom.map_lfp F)
      · rw [infSet_whileCompStep, infSet_semStd]
        exact le_of_eq (OrderHom.map_gfp G).symm
    · apply OrderHom.le_lfp
      intro X hX
      refine ⟨?_, ?_⟩
      · rw [finSet_semStd]
        have h1 : F (StdTrace.finSet X.toSet) ⊆ StdTrace.finSet X.toSet := by
          simpa [H] using hX.1
        exact OrderHom.lfp_le F h1
      · rw [infSet_semStd]
        have h2 : StdTrace.infSet X.toSet ⊆ G (StdTrace.infSet X.toSet) := by
          simpa [H] using hX.2
        exact OrderHom.le_gfp G h2
  exact congrArg CompSet.toSet hcomp

end StandardSemantics

end Papers.arxiv_2608_22998
