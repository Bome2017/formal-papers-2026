module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanna D'Agostino, Andrea Paradiso,
   "Finite-State Transducers in the Wheeler Setting", arXiv:2606.29405,
   https://arxiv.org/abs/2606.29405. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice

/-!
# Co-lexicographic Word Order and Piecewise Monotone Partial Functions

This module formalizes the order-theoretic foundation of
*Finite-State Transducers in the Wheeler Setting* (`arXiv:2606.29405`, Sections 2 and 2.2):

## Main definitions

- `ColexWord`, `colexLT`, `colexLE`, `colexIcc`, `colexUIcc`: the co-lexicographic linear order
  on finite words `List α` over a linearly ordered alphabet `(α, ≤)` and closed intervals `[u, v]±`
  inside a subset `P ⊆ α*`.
- `IsOrderMonotoneSeq`, `IsColexMonotoneSeq`: monotone (nondecreasing or nonincreasing) sequences.
- `OrderConvexIn`, `IsOrderMonotoneOn`, `IsPiecewiseMonotoneOn`, `IsPiecewiseMonotone`:
  relative order-convexity and piecewise monotonicity for partial functions `α → Option β`
  (`def:piecewise`).
- `IsColexConvexIn`, `IsColexMonotoneOn`, `IsColexPiecewiseMonotoneOn`,
  `IsColexPiecewiseMonotone`: co-lexicographic specializations to partial word functions.

## Main results

- `colexLT_iff_index`: equivalence between `colexLT` and the explicit right-to-left character
  comparison formula in Section 2 of `main.tex`.
- `colexLE_append_right_iff`, `exists_append_right_of_colexLE_between`: right-concatenation
  preserves and reflects co-lexicographic order and intervals.
- `exists_strictMono_or_strictAnti_subseq`, `eventually_const_of_monotone_finite`: monotone
  subsequence extraction and stabilization in finite linear orders.
- `IsPiecewiseMonotoneOn.biUnion_convex`: finite unions of convex sets preserve piecewise
  monotonicity.
- `IsPiecewiseMonotone.comp`, `IsColexPiecewiseMonotone.comp`: closure of piecewise monotone
  partial functions under composition (`lem:comp_piecewise`).
-/

public section

namespace Papers.arxiv_2606_29405

universe u v w

/-! ### Co-lexicographic Order on Words -/

/-- Wrapper equipping `List α` with the co-lexicographic linear order (lexicographic order on
reversed words), avoiding orphan instances on `List α`. -/
@[ext]
structure ColexWord (α : Type u) where
  /-- Underlying list of symbols. -/
  toList : List α

/-- Strict co-lexicographic order on words over a linearly ordered alphabet: `u ≺ v` iff
`u.reverse < v.reverse` lexicographically (Section 2 of `main.tex`). -/
def colexLT {α : Type u} [LinearOrder α] (u v : List α) : Prop :=
  u.reverse < v.reverse

/-- Non-strict co-lexicographic order on words over a linearly ordered alphabet: `u ⪯ v` iff
`u.reverse ≤ v.reverse` lexicographically. -/
def colexLE {α : Type u} [LinearOrder α] (u v : List α) : Prop :=
  u.reverse ≤ v.reverse

/-- Ordered co-lexicographic closed interval `[u, v] ∩ P` inside a subset `P ⊆ α*`. -/
def colexIcc {α : Type u} [LinearOrder α] (P : Set (List α)) (u v : List α) : Set (List α) :=
  {w ∈ P | colexLE u w ∧ colexLE w v}

/-- Unordered co-lexicographic closed interval `[u, v]±` inside a subset `P ⊆ α*`
(Section 3.2 of `main.tex`). -/
def colexUIcc {α : Type u} [LinearOrder α] (P : Set (List α)) (u v : List α) : Set (List α) :=
  {w ∈ P | (colexLE u w ∧ colexLE w v) ∨ (colexLE v w ∧ colexLE w u)}

section ColexOrder

variable {α : Type u} [LinearOrder α]

instance instLinearOrderColexWord : LinearOrder (ColexWord α) :=
  LinearOrder.lift' (fun w : ColexWord α ↦ w.toList.reverse) fun _ _ h ↦
    ColexWord.ext (List.reverse_injective h)

@[simp]
theorem colexWord_le_iff {u v : ColexWord α} : u ≤ v ↔ colexLE u.toList v.toList :=
  Iff.rfl

@[simp]
theorem colexWord_lt_iff {u v : ColexWord α} : u < v ↔ colexLT u.toList v.toList :=
  Iff.rfl

theorem colexLE_iff_reverse {u v : List α} : colexLE u v ↔ u.reverse ≤ v.reverse := Iff.rfl

theorem colexLT_iff_reverse {u v : List α} : colexLT u v ↔ u.reverse < v.reverse := Iff.rfl

theorem colexLE_refl (u : List α) : colexLE u u := le_rfl

theorem colexLE_trans {u v w : List α} (h1 : colexLE u v) (h2 : colexLE v w) : colexLE u w :=
  le_trans h1 h2

theorem colexLE_antisymm {u v : List α} (h1 : colexLE u v) (h2 : colexLE v u) : u = v :=
  List.reverse_injective (le_antisymm h1 h2)

theorem colexLE_total (u v : List α) : colexLE u v ∨ colexLE v u := le_total u.reverse v.reverse

theorem colexLT_irrefl (u : List α) : ¬ colexLT u u := lt_irrefl u.reverse

theorem colexLT_asymm {u v : List α} (h : colexLT u v) : ¬ colexLT v u := lt_asymm h

theorem colexLT_trans {u v w : List α} (h1 : colexLT u v) (h2 : colexLT v w) : colexLT u w :=
  lt_trans h1 h2

theorem colexLE_of_lt {u v : List α} (h : colexLT u v) : colexLE u v := le_of_lt h

theorem colexLT_of_le_of_lt {u v w : List α} (h1 : colexLE u v) (h2 : colexLT v w) :
    colexLT u w :=
  lt_of_le_of_lt h1 h2

theorem colexLT_of_lt_of_le {u v w : List α} (h1 : colexLT u v) (h2 : colexLE v w) :
    colexLT u w :=
  lt_of_lt_of_le h1 h2

theorem colexLT_iff_le_not_le {u v : List α} : colexLT u v ↔ colexLE u v ∧ ¬ colexLE v u :=
  lt_iff_le_not_ge

theorem colexLE_iff_lt_or_eq {u v : List α} : colexLE u v ↔ colexLT u v ∨ u = v := by
  simpa [colexLE, colexLT, List.reverse_injective.eq_iff] using
    (le_iff_lt_or_eq (a := u.reverse) (b := v.reverse))

theorem not_colexLE_iff_lt {u v : List α} : ¬ colexLE u v ↔ colexLT v u := not_le

theorem not_colexLT_iff_le {u v : List α} : ¬ colexLT u v ↔ colexLE v u := not_lt

theorem colexLT_trichotomous (u v : List α) : colexLT u v ∨ u = v ∨ colexLT v u := by
  rcases lt_trichotomy u.reverse v.reverse with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.reverse_injective h))
  · exact Or.inr (Or.inr h)

@[simp]
theorem colexLE_nil (u : List α) : colexLE [] u := by
  rw [colexLE, List.reverse_nil]
  rcases List.lex_nil_or_eq_nil (r := (· < ·)) u.reverse with h | h
  · exact le_of_lt h
  · rw [h]

theorem colexLT_nil_iff {u : List α} : colexLT [] u ↔ u ≠ [] := by
  constructor
  · intro h hu
    subst hu
    exact colexLT_irrefl [] h
  · intro hu
    have hrev : u.reverse ≠ [] := by simpa using hu
    rw [colexLT, List.reverse_nil]
    cases h : u.reverse with
    | nil => exact (hrev h).elim
    | cons a l => exact List.Lex.nil

theorem not_colexLT_nil (u : List α) : ¬ colexLT u [] := by
  rw [not_colexLT_iff_le]
  exact colexLE_nil u

private theorem list_lex_iff_index {l₁ l₂ : List α} :
    List.Lex (· < ·) l₁ l₂ ↔
      (∃ (hlen : l₁.length < l₂.length),
        ∀ (j : ℕ) (hj : j < l₁.length), l₁[j] = l₂[j]'(Nat.lt_trans hj hlen)) ∨
      ∃ (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        l₁[i] < l₂[i] ∧
        ∀ (j : ℕ) (hj : j < i),
          l₁[j]'(Nat.lt_trans hj h₁) = l₂[j]'(Nat.lt_trans hj h₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      constructor
      · intro h; cases h
      · rintro (⟨h, _⟩ | ⟨i, h₁, _⟩)
        · exact (lt_irrefl _ h).elim
        · exact (Nat.not_lt_zero i h₁).elim
    | cons b l₂ =>
      constructor
      · intro _
        left
        exact ⟨Nat.zero_lt_succ _, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
      · intro _
        exact List.Lex.nil
  | cons a l₁ ih =>
    cases l₂ with
    | nil =>
      constructor
      · intro h; cases h
      · rintro (⟨h, _⟩ | ⟨i, _, h₂, _⟩)
        · exact (Nat.not_lt_zero _ h).elim
        · exact (Nat.not_lt_zero i h₂).elim
    | cons b l₂ =>
      constructor
      · intro h
        cases h with
        | rel hab =>
          right
          exact ⟨0, Nat.zero_lt_succ _, Nat.zero_lt_succ _, hab,
            fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
        | cons htail =>
          rcases ih.mp htail with ⟨hlen, heq⟩ | ⟨i, h₁, h₂, hlt, heq⟩
          · left
            refine ⟨Nat.succ_lt_succ hlen, fun j hj ↦ ?_⟩
            cases j with
            | zero => rfl
            | succ j => exact heq j (Nat.lt_of_succ_lt_succ hj)
          · right
            refine ⟨i + 1, Nat.succ_lt_succ h₁, Nat.succ_lt_succ h₂, hlt, fun j hj ↦ ?_⟩
            cases j with
            | zero => rfl
            | succ j => exact heq j (Nat.lt_of_succ_lt_succ hj)
      · rintro (⟨hlen, heq⟩ | ⟨i, h₁, h₂, hlt, heq⟩)
        · have hab : a = b := heq 0 (Nat.zero_lt_succ _)
          subst hab
          apply List.Lex.cons
          apply ih.mpr
          left
          refine ⟨Nat.lt_of_succ_lt_succ hlen, fun j hj ↦ ?_⟩
          exact heq (j + 1) (Nat.succ_lt_succ hj)
        · cases i with
          | zero => exact List.Lex.rel hlt
          | succ i =>
            have hab : a = b := heq 0 (Nat.zero_lt_succ _)
            subst hab
            apply List.Lex.cons
            apply ih.mpr
            right
            refine ⟨i, Nat.lt_of_succ_lt_succ h₁, Nat.lt_of_succ_lt_succ h₂, hlt, fun j hj ↦ ?_⟩
            exact heq (j + 1) (Nat.succ_lt_succ hj)

/-- Equivalence between `colexLT` and the explicit right-to-left character-comparison definition in
Section 2 of `main.tex`. -/
theorem colexLT_iff_index (u v : List α) :
    colexLT u v ↔
      (∃ (hlen : u.length < v.length),
        ∀ (j : ℕ) (hj : j < u.length),
          u[u.length - 1 - j]'(by omega) = v[v.length - 1 - j]'(by omega)) ∨
      ∃ (i : ℕ) (hu : i < u.length) (hv : i < v.length),
        u[u.length - 1 - i]'(by omega) < v[v.length - 1 - i]'(by omega) ∧
        ∀ (j : ℕ) (hj : j < i),
          u[u.length - 1 - j]'(by omega) = v[v.length - 1 - j]'(by omega) := by
  change List.Lex (· < ·) u.reverse v.reverse ↔ _
  rw [list_lex_iff_index]
  simp only [List.length_reverse, List.getElem_reverse]

private theorem list_lex_append_left_iff (s t₁ t₂ : List α) :
    List.Lex (· < ·) (s ++ t₁) (s ++ t₂) ↔ List.Lex (· < ·) t₁ t₂ := by
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.cons_append, List.lex_cons_iff, ih]

/-- Right-concatenation with a fixed word strictly preserves and reflects co-lexicographic order. -/
theorem colexLT_append_right_iff (u v w : List α) :
    colexLT (u ++ w) (v ++ w) ↔ colexLT u v := by
  change List.Lex (· < ·) (u ++ w).reverse (v ++ w).reverse ↔ List.Lex (· < ·) u.reverse v.reverse
  rw [List.reverse_append, List.reverse_append, list_lex_append_left_iff]

/-- Right-concatenation with a fixed word preserves and reflects non-strict co-lexicographic
order. -/
theorem colexLE_append_right_iff (u v w : List α) :
    colexLE (u ++ w) (v ++ w) ↔ colexLE u v := by
  rw [colexLE_iff_lt_or_eq, colexLE_iff_lt_or_eq, colexLT_append_right_iff,
    List.append_cancel_right_eq]

private theorem list_prefix_of_le_append_between {s t₁ t₂ z : List α}
    (h1 : s ++ t₁ ≤ z) (h2 : z ≤ s ++ t₂) : ∃ t, z = s ++ t ∧ t₁ ≤ t ∧ t ≤ t₂ := by
  induction s generalizing z with
  | nil => exact ⟨z, by simp, h1, h2⟩
  | cons a s ih =>
    cases z with
    | nil =>
      exfalso
      have hlt : ([] : List α) < a :: (s ++ t₁) := List.Lex.nil
      exact not_lt_of_ge h1 hlt
    | cons b z =>
      have hab : a ≤ b := by
        rcases le_iff_lt_or_eq.mp h1 with hlt | heq
        · exact List.head_le_of_lt hlt
        · exact le_of_eq (List.cons.inj heq).1
      have hba : b ≤ a := by
        rcases le_iff_lt_or_eq.mp h2 with hlt | heq
        · exact List.head_le_of_lt hlt
        · exact le_of_eq (List.cons.inj heq).1
      have hEq : b = a := le_antisymm hba hab
      subst hEq
      have h1' : s ++ t₁ ≤ z := by
        rcases le_iff_lt_or_eq.mp h1 with hlt | heq
        · exact le_of_lt (List.lex_cons_iff.mp hlt)
        · exact le_of_eq (List.cons.inj heq).2
      have h2' : z ≤ s ++ t₂ := by
        rcases le_iff_lt_or_eq.mp h2 with hlt | heq
        · exact le_of_lt (List.lex_cons_iff.mp hlt)
        · exact le_of_eq (List.cons.inj heq).2
      obtain ⟨t, rfl, ht1, ht2⟩ := ih h1' h2'
      exact ⟨t, rfl, ht1, ht2⟩

/-- Any word co-lexicographically between `u ++ w` and `v ++ w` ends with `w`, with its prefix
between `u` and `v`. -/
theorem exists_append_right_of_colexLE_between {u v w z : List α}
    (h1 : colexLE (u ++ w) z) (h2 : colexLE z (v ++ w)) :
    ∃ t, z = t ++ w ∧ colexLE u t ∧ colexLE t v := by
  rw [colexLE_iff_reverse, List.reverse_append] at h1 h2
  obtain ⟨r, hr, h1', h2'⟩ := list_prefix_of_le_append_between h1 h2
  refine ⟨r.reverse, ?_, ?_, ?_⟩
  · have := congr_arg List.reverse hr
    simpa [List.reverse_append] using this
  · simpa [colexLE] using h1'
  · simpa [colexLE] using h2'

theorem mem_colexIcc {P : Set (List α)} {u v w : List α} :
    w ∈ colexIcc P u v ↔ w ∈ P ∧ colexLE u w ∧ colexLE w v := Iff.rfl

theorem mem_colexUIcc {P : Set (List α)} {u v w : List α} :
    w ∈ colexUIcc P u v ↔
      w ∈ P ∧ ((colexLE u w ∧ colexLE w v) ∨ (colexLE v w ∧ colexLE w u)) := Iff.rfl

theorem mem_colexUIcc_comm {P : Set (List α)} {u v w : List α} :
    w ∈ colexUIcc P u v ↔ w ∈ colexUIcc P v u := by
  simp only [colexUIcc, Set.mem_ofPred_eq, or_comm]

theorem colexUIcc_eq_colexIcc {P : Set (List α)} {u v : List α} (h : colexLE u v) :
    colexUIcc P u v = colexIcc P u v := by
  ext w
  simp only [colexUIcc, colexIcc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hwP, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hwP, h1, h2⟩
    · have huv : u = v := colexLE_antisymm h (colexLE_trans h1 h2)
      subst huv
      exact ⟨hwP, h1, h2⟩
  · rintro ⟨hwP, h1, h2⟩
    exact ⟨hwP, Or.inl ⟨h1, h2⟩⟩

theorem left_mem_colexUIcc {P : Set (List α)} {u v : List α} (hu : u ∈ P) :
    u ∈ colexUIcc P u v := by
  rcases colexLE_total u v with h | h
  · exact ⟨hu, Or.inl ⟨colexLE_refl u, h⟩⟩
  · exact ⟨hu, Or.inr ⟨h, colexLE_refl u⟩⟩

theorem right_mem_colexUIcc {P : Set (List α)} {u v : List α} (hv : v ∈ P) :
    v ∈ colexUIcc P u v := by
  rw [mem_colexUIcc_comm]
  exact left_mem_colexUIcc hv

theorem colexUIcc_subset_union {P : Set (List α)} (u v w : List α) :
    colexUIcc P u w ⊆ colexUIcc P u v ∪ colexUIcc P v w := by
  intro x hx
  rcases hx with ⟨hxP, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rcases colexLE_total x v with hxv | hvx
    · exact Or.inl ⟨hxP, Or.inl ⟨h1, hxv⟩⟩
    · exact Or.inr ⟨hxP, Or.inl ⟨hvx, h2⟩⟩
  · rcases colexLE_total x v with hxv | hvx
    · exact Or.inr ⟨hxP, Or.inr ⟨h1, hxv⟩⟩
    · exact Or.inl ⟨hxP, Or.inr ⟨hvx, h2⟩⟩

end ColexOrder

/-! ### Monotone Sequences and Subsequences in Linear Orders -/

/-- A sequence in a preorder is monotone if it is either nondecreasing (`Monotone`) or
nonincreasing (`Antitone`). -/
def IsOrderMonotoneSeq {α : Type u} [Preorder α] (s : ℕ → α) : Prop :=
  Monotone s ∨ Antitone s

/-- A sequence of words is co-lexicographically monotone if it is either nondecreasing or
nonincreasing with respect to `colexLE`. -/
def IsColexMonotoneSeq {α : Type u} [LinearOrder α] (s : ℕ → List α) : Prop :=
  (∀ ⦃i j⦄, i ≤ j → colexLE (s i) (s j)) ∨ (∀ ⦃i j⦄, i ≤ j → colexLE (s j) (s i))

theorem isOrderMonotoneSeq_iff {α : Type u} [Preorder α] {s : ℕ → α} :
    IsOrderMonotoneSeq s ↔ Monotone s ∨ Antitone s := Iff.rfl

theorem isColexMonotoneSeq_iff {α : Type u} [LinearOrder α] {s : ℕ → List α} :
    IsColexMonotoneSeq s ↔
      (∀ ⦃i j⦄, i ≤ j → colexLE (s i) (s j)) ∨ (∀ ⦃i j⦄, i ≤ j → colexLE (s j) (s i)) :=
  Iff.rfl

/-- Every sequence in a linear order admits either a nondecreasing or a nonincreasing subsequence
(infinite Erdős–Szekeres theorem). -/
theorem exists_monotone_or_antitone_subseq {α : Type u} [LinearOrder α] (s : ℕ → α) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (s ∘ φ) ∨ Antitone (s ∘ φ)) := by
  classical
  by_cases hpeaks : ∀ N, ∃ n ≥ N, ∀ m ≥ n, s m ≤ s n
  · have hstep : ∀ N, ∃ n > N, ∀ m ≥ n, s m ≤ s n := fun N ↦ by
      obtain ⟨n, hn, hp⟩ := hpeaks (N + 1)
      exact ⟨n, by omega, hp⟩
    choose next hnext_gt hnext_peak using hstep
    let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ hnext_gt (φ n)
    have hφ_peak : ∀ n m, φ n ≤ m → s m ≤ s (φ n) := by
      intro n
      cases n with
      | zero => exact hnext_peak 0
      | succ n => exact hnext_peak (φ n)
    refine ⟨φ, hφ_strict, Or.inr fun i j hij ↦ hφ_peak i (φ j) (hφ_strict.monotone hij)⟩
  · push Not at hpeaks
    obtain ⟨N, hN⟩ := hpeaks
    have hstep : ∀ n ≥ N, ∃ m > n, s n < s m := by
      intro n hn
      obtain ⟨m, hm, hlt⟩ := hN n hn
      have hne : m ≠ n := fun h ↦ by subst h; exact lt_irrefl _ hlt
      exact ⟨m, by omega, hlt⟩
    let stepFn : {n : ℕ // N ≤ n} → {n : ℕ // N ≤ n} := fun p ↦
      ⟨(hstep p.1 p.2).choose, le_trans p.2 (Nat.le_of_lt (hstep p.1 p.2).choose_spec.1)⟩
    let φsub : ℕ → {n : ℕ // N ≤ n} := Nat.rec ⟨N, le_rfl⟩ (fun _ prev ↦ stepFn prev)
    let φ : ℕ → ℕ := fun n ↦ (φsub n).1
    have hφ_succ_gt : ∀ n, φ n < φ (n + 1) := fun n ↦
      (hstep (φsub n).1 (φsub n).2).choose_spec.1
    have hφ_succ_lt : ∀ n, s (φ n) < s (φ (n + 1)) := fun n ↦
      (hstep (φsub n).1 (φsub n).2).choose_spec.2
    refine ⟨φ, strictMono_nat_of_lt_succ hφ_succ_gt,
      Or.inl (strictMono_nat_of_lt_succ hφ_succ_lt).monotone⟩

/-- Every injective sequence in a linear order admits a strictly increasing or strictly decreasing
subsequence. -/
theorem exists_strictMono_or_strictAnti_subseq {α : Type u} [LinearOrder α] {s : ℕ → α}
    (hinj : Function.Injective s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (StrictMono (s ∘ φ) ∨ StrictAnti (s ∘ φ)) := by
  obtain ⟨φ, hφ, hmono | hanti⟩ := exists_monotone_or_antitone_subseq s
  · refine ⟨φ, hφ, Or.inl fun i j hij ↦ ?_⟩
    exact lt_of_le_of_ne (hmono hij.le) fun heq ↦ hij.ne (hφ.injective (hinj heq))
  · refine ⟨φ, hφ, Or.inr fun i j hij ↦ ?_⟩
    exact lt_of_le_of_ne (hanti hij.le) fun heq ↦ hij.ne' (hφ.injective (hinj heq))

/-- Any monotone or antitone sequence into a finite linear order is eventually constant. -/
theorem eventually_const_of_monotone_finite {α : Type u} [LinearOrder α] [Finite α]
    {s : ℕ → α} (hs : IsOrderMonotoneSeq s) :
    ∃ N, ∀ n ≥ N, s n = s N := by
  classical
  have hfin : (Set.range s).Finite := Set.toFinite _
  let F : Finset α := hfin.toFinset
  have hFne : F.Nonempty := ⟨s 0, hfin.mem_toFinset.mpr ⟨0, rfl⟩⟩
  rcases hs with hmono | hanti
  · have hmem : F.max' hFne ∈ Set.range s := hfin.mem_toFinset.mp (Finset.max'_mem F hFne)
    obtain ⟨N, hN⟩ := hmem
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle1 : s N ≤ s n := hmono hn
    have hle2 : s n ≤ s N := by
      rw [hN]
      exact Finset.le_max' F (s n) (hfin.mem_toFinset.mpr ⟨n, rfl⟩)
    exact le_antisymm hle2 hle1
  · have hmem : F.min' hFne ∈ Set.range s := hfin.mem_toFinset.mp (Finset.min'_mem F hFne)
    obtain ⟨N, hN⟩ := hmem
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle1 : s n ≤ s N := hanti hn
    have hle2 : s N ≤ s n := by
      rw [hN]
      exact Finset.min'_le F (s n) (hfin.mem_toFinset.mpr ⟨n, rfl⟩)
    exact le_antisymm hle1 hle2

/-! ### Relative Order-Convexity and Piecewise Monotonicity (Section 2.2) -/

/-- Relative order-convexity: `C` is convex inside `S` if `C ⊆ S` and every `z ∈ S` between two
elements of `C` belongs to `C`. -/
def OrderConvexIn {α : Type u} [Preorder α] (S C : Set α) : Prop :=
  C ⊆ S ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ S → x ≤ z → z ≤ y → z ∈ C

/-- A partial function `f : α → Option β` is monotone (either nondecreasing or nonincreasing) on
`C`. -/
def IsOrderMonotoneOn {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (f : α → Option β) (C : Set α) : Prop :=
  (∀ ⦃x y⦄, x ∈ C → y ∈ C → x ≤ y → ∀ u v, f x = some u → f y = some v → u ≤ v) ∨
  (∀ ⦃x y⦄, x ∈ C → y ∈ C → x ≤ y → ∀ u v, f x = some u → f y = some v → v ≤ u)

/-- A finite convex partition realizing piecewise monotonicity of `f` on `S`
(`def:piecewise` of `main.tex`). -/
def IsPiecewiseMonotoneOn {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (f : α → Option β) (S : Set α) : Prop :=
  ∃ P : Set (Set α), P.Finite ∧
    (∀ C ∈ P, OrderConvexIn S C ∧ IsOrderMonotoneOn f C) ∧
    (∀ x ∈ S, ∃ C ∈ P, x ∈ C) ∧
    P.PairwiseDisjoint id

/-- Domain of a partial function `f : α → Option β`. -/
def partDom {α : Type u} {β : Type v} (f : α → Option β) : Set α :=
  {x | (f x).isSome}

/-- Composition `g ∘ f` of partial functions `f : α → Option β` and `g : β → Option γ`. -/
def partComp {α : Type u} {β : Type v} {γ : Type w}
    (g : β → Option γ) (f : α → Option β) (x : α) : Option γ :=
  (f x).bind g

/-- Preimage of a set `L ⊆ β` under a partial function `f : α → Option β`. -/
def partPreimage {α : Type u} {β : Type v} (f : α → Option β) (L : Set β) : Set α :=
  {x | ∃ y ∈ L, f x = some y}

/-- A partial function `f : α → Option β` is piecewise monotone if it is piecewise monotone on its
domain `partDom f` (`def:piecewise` of `main.tex`). -/
def IsPiecewiseMonotone {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (f : α → Option β) : Prop :=
  IsPiecewiseMonotoneOn f (partDom f)

section PiecewiseMonotone

variable {α : Type u} {β : Type v} {γ : Type w}

@[simp]
theorem mem_partDom {f : α → Option β} {x : α} : x ∈ partDom f ↔ ∃ y, f x = some y := by
  simp [partDom, Option.isSome_iff_exists]

@[simp]
theorem partComp_eq_some {g : β → Option γ} {f : α → Option β} {x : α} {z : γ} :
    partComp g f x = some z ↔ ∃ y, f x = some y ∧ g y = some z := by
  cases h : f x <;> simp [partComp, h]

theorem partComp_eq_bind {g : β → Option γ} {f : α → Option β} {x : α} :
    partComp g f x = (f x).bind g := by rfl

theorem partDom_comp_subset {g : β → Option γ} {f : α → Option β} :
    partDom (partComp g f) ⊆ partDom f := by
  intro x hx
  rw [mem_partDom] at hx ⊢
  obtain ⟨z, hz⟩ := hx
  obtain ⟨y, hy, _⟩ := partComp_eq_some.mp hz
  exact ⟨y, hy⟩

theorem mem_partPreimage {f : α → Option β} {L : Set β} {x : α} :
    x ∈ partPreimage f L ↔ ∃ y ∈ L, f x = some y := Iff.rfl

theorem partPreimage_subset_partDom {f : α → Option β} {L : Set β} :
    partPreimage f L ⊆ partDom f := by
  intro x ⟨y, _, hy⟩
  exact mem_partDom.mpr ⟨y, hy⟩

theorem OrderConvexIn.inter_subset [Preorder α] {S T C : Set α}
    (hC : OrderConvexIn S C) (hTS : T ⊆ S) : OrderConvexIn T (C ∩ T) := by
  refine ⟨Set.inter_subset_right, fun x hx y hy z hz hxz hzy ↦ ?_⟩
  exact ⟨hC.2 hx.1 hy.1 (hTS hz) hxz hzy, hz⟩

theorem OrderConvexIn.trans [Preorder α] {S T C : Set α}
    (hT : OrderConvexIn S T) (hC : OrderConvexIn T C) : OrderConvexIn S C := by
  refine ⟨hC.1.trans hT.1, fun x hx y hy z hz hxz hzy ↦ ?_⟩
  exact hC.2 hx hy (hT.2 (hC.1 hx) (hC.1 hy) hz hxz hzy) hxz hzy

theorem OrderConvexIn.inter [Preorder α] {S C D : Set α}
    (hC : OrderConvexIn S C) (hD : OrderConvexIn S D) : OrderConvexIn S (C ∩ D) :=
  ⟨Set.inter_subset_left.trans hC.1, fun _ hx _ hy _ hz h1 h2 ↦
    ⟨hC.2 hx.1 hy.1 hz h1 h2, hD.2 hx.2 hy.2 hz h1 h2⟩⟩

theorem OrderConvexIn.empty [Preorder α] (S : Set α) : OrderConvexIn S ∅ :=
  ⟨Set.empty_subset _, fun _ hx ↦ hx.elim⟩

theorem OrderConvexIn.singleton [PartialOrder α] {S : Set α} {x : α} (hx : x ∈ S) :
    OrderConvexIn S {x} := by
  refine ⟨Set.singleton_subset_iff.mpr hx, ?_⟩
  intro a ha b hb z _ haz hzb
  rw [Set.mem_singleton_iff] at ha hb ⊢
  subst ha; subst hb
  exact le_antisymm hzb haz

theorem IsOrderMonotoneOn.mono [Preorder α] [Preorder β] {f : α → Option β} {C D : Set α}
    (hf : IsOrderMonotoneOn f D) (hCD : C ⊆ D) : IsOrderMonotoneOn f C :=
  hf.imp (fun h _ _ hx hy ↦ h (hCD hx) (hCD hy)) (fun h _ _ hx hy ↦ h (hCD hx) (hCD hy))

theorem IsOrderMonotoneOn.singleton [PartialOrder α] [Preorder β] (f : α → Option β) (x : α) :
    IsOrderMonotoneOn f {x} := by
  left
  intro a b ha hb _ u v hu hv
  rw [Set.mem_singleton_iff] at ha hb
  subst ha; subst hb
  rw [hu] at hv
  exact le_of_eq (Option.some.inj hv)

/-- Piecewise monotonicity is preserved when restricting to any subset. -/
theorem IsPiecewiseMonotoneOn.subset [Preorder α] [Preorder β] {f : α → Option β}
    {S T : Set α} (hf : IsPiecewiseMonotoneOn f S) (hTS : T ⊆ S) :
    IsPiecewiseMonotoneOn f T := by
  classical
  obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
  refine ⟨(fun C ↦ C ∩ T) '' P, hPfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hCP, rfl⟩
    exact ⟨(hPconv C hCP).1.inter_subset hTS, (hPconv C hCP).2.mono Set.inter_subset_left⟩
  · intro x hxT
    obtain ⟨C, hCP, hxC⟩ := hPcov x (hTS hxT)
    exact ⟨C ∩ T, ⟨C, hCP, rfl⟩, hxC, hxT⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
    exact (hPdisj hC₁ hC₂ hne').mono Set.inter_subset_left Set.inter_subset_left

theorem isPiecewiseMonotoneOn_empty [Preorder α] [Preorder β] (f : α → Option β) :
    IsPiecewiseMonotoneOn f ∅ :=
  ⟨∅, Set.finite_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim, Set.pairwiseDisjoint_empty⟩

theorem isPiecewiseMonotoneOn_of_monotoneOn [Preorder α] [Preorder β] {f : α → Option β}
    {S : Set α} (h : IsOrderMonotoneOn f S) : IsPiecewiseMonotoneOn f S := by
  refine ⟨{S}, Set.finite_singleton S, ?_, ?_, Set.pairwiseDisjoint_singleton S id⟩
  · rintro C rfl
    exact ⟨⟨Set.Subset.rfl, fun _ _ _ _ _ hz _ _ ↦ hz⟩, h⟩
  · intro x hx
    exact ⟨S, Set.mem_singleton S, hx⟩

/-- In a linear order, the difference `C₂ \ C₁` of two convex sets splits into at most two disjoint
convex sets (those strictly below `C₁` and those strictly above `C₁`). -/
theorem exists_convex_diff_split [LinearOrder α] {S C₁ C₂ : Set α}
    (hC₁ : OrderConvexIn S C₁) (hC₂ : OrderConvexIn S C₂) :
    ∃ L R : Set α, OrderConvexIn S L ∧ OrderConvexIn S R ∧ Disjoint L R ∧
      Disjoint C₁ L ∧ Disjoint C₁ R ∧ L ⊆ C₂ ∧ R ⊆ C₂ ∧ C₁ ∪ C₂ = C₁ ∪ L ∪ R := by
  by_cases hne : C₁.Nonempty
  · let L : Set α := {x ∈ C₂ | ∀ y ∈ C₁, x < y}
    let R : Set α := {x ∈ C₂ | ∀ y ∈ C₁, y < x}
    have hL : OrderConvexIn S L := by
      refine ⟨fun _ hx ↦ hC₂.1 hx.1, fun a ha b hb z hz haz hzb ↦ ?_⟩
      exact ⟨hC₂.2 ha.1 hb.1 hz haz hzb, fun y hy ↦ lt_of_le_of_lt hzb (hb.2 y hy)⟩
    have hR : OrderConvexIn S R := by
      refine ⟨fun _ hx ↦ hC₂.1 hx.1, fun a ha b hb z hz haz hzb ↦ ?_⟩
      exact ⟨hC₂.2 ha.1 hb.1 hz haz hzb, fun y hy ↦ lt_of_lt_of_le (ha.2 y hy) haz⟩
    have hLR : Disjoint L R := by
      rw [Set.disjoint_left]
      intro x hxL hxR
      obtain ⟨y, hy⟩ := hne
      exact lt_asymm (hxL.2 y hy) (hxR.2 y hy)
    have hC1L : Disjoint C₁ L := by
      rw [Set.disjoint_left]
      intro x hx1 hxL
      exact lt_irrefl x (hxL.2 x hx1)
    have hC1R : Disjoint C₁ R := by
      rw [Set.disjoint_left]
      intro x hx1 hxR
      exact lt_irrefl x (hxR.2 x hx1)
    refine ⟨L, R, hL, hR, hLR, hC1L, hC1R, fun _ h ↦ h.1, fun _ h ↦ h.1, ?_⟩
    ext x
    constructor
    · rintro (hx1 | hx2)
      · exact Or.inl (Or.inl hx1)
      · by_cases hx1 : x ∈ C₁
        · exact Or.inl (Or.inl hx1)
        · by_cases hLmem : ∀ y ∈ C₁, x < y
          · exact Or.inl (Or.inr ⟨hx2, hLmem⟩)
          · by_cases hRmem : ∀ y ∈ C₁, y < x
            · exact Or.inr ⟨hx2, hRmem⟩
            · exfalso
              push Not at hLmem hRmem
              obtain ⟨y₁, hy₁, hle1⟩ := hLmem
              obtain ⟨y₂, hy₂, hle2⟩ := hRmem
              exact hx1 (hC₁.2 hy₁ hy₂ (hC₂.1 hx2) hle1 hle2)
    · rintro ((hx1 | hxL) | hxR)
      · exact Or.inl hx1
      · exact Or.inr hxL.1
      · exact Or.inr hxR.1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    refine ⟨C₂, ∅, hC₂, OrderConvexIn.empty S, Set.disjoint_empty _,
      Set.empty_disjoint _, Set.empty_disjoint _, Set.Subset.rfl, Set.empty_subset _, by simp⟩

/-- If `C₁, C₂` are convex in a linear order `S` and `f` is piecewise monotone on each, then `f` is
piecewise monotone on `C₁ ∪ C₂` (used in `rem:eq_convex`). -/
theorem IsPiecewiseMonotoneOn.union_convex [LinearOrder α] [Preorder β] {f : α → Option β}
    {S C₁ C₂ : Set α} (hC₁ : OrderConvexIn S C₁) (hC₂ : OrderConvexIn S C₂)
    (hf₁ : IsPiecewiseMonotoneOn f C₁) (hf₂ : IsPiecewiseMonotoneOn f C₂) :
    IsPiecewiseMonotoneOn f (C₁ ∪ C₂) := by
  classical
  obtain ⟨L, R, hL, hR, hLR, hC1L, hC1R, hLC2, hRC2, hunion⟩ := exists_convex_diff_split hC₁ hC₂
  obtain ⟨P₁, hP₁fin, hP₁conv, hP₁cov, hP₁disj⟩ := hf₁
  obtain ⟨P₂, hP₂fin, hP₂conv, hP₂cov, hP₂disj⟩ := hf₂
  let Q₁ := P₁
  let QL := (fun D ↦ D ∩ L) '' P₂
  let QR := (fun D ↦ D ∩ R) '' P₂
  refine ⟨Q₁ ∪ QL ∪ QR, (hP₁fin.union (hP₂fin.image _)).union (hP₂fin.image _), ?_, ?_, ?_⟩
  · intro A hA
    rcases hA with (hA1 | ⟨D, hD, rfl⟩) | ⟨D, hD, rfl⟩
    · refine ⟨?_, (hP₁conv A hA1).2⟩
      have hconvS : OrderConvexIn S A := hC₁.trans (hP₁conv A hA1).1
      exact ⟨(hP₁conv A hA1).1.1.trans Set.subset_union_left,
        fun _ hx _ hy _ hz ↦ hconvS.2 hx hy (Set.union_subset hC₁.1 hC₂.1 hz)⟩
    · refine ⟨?_, (hP₂conv D hD).2.mono Set.inter_subset_left⟩
      have hconvS : OrderConvexIn S (D ∩ L) := (hC₂.trans (hP₂conv D hD).1).inter hL
      exact ⟨Set.inter_subset_right.trans (hLC2.trans Set.subset_union_right),
        fun _ hx _ hy _ hz ↦ hconvS.2 hx hy (Set.union_subset hC₁.1 hC₂.1 hz)⟩
    · refine ⟨?_, (hP₂conv D hD).2.mono Set.inter_subset_left⟩
      have hconvS : OrderConvexIn S (D ∩ R) := (hC₂.trans (hP₂conv D hD).1).inter hR
      exact ⟨Set.inter_subset_right.trans (hRC2.trans Set.subset_union_right),
        fun _ hx _ hy _ hz ↦ hconvS.2 hx hy (Set.union_subset hC₁.1 hC₂.1 hz)⟩
  · intro x hx
    rw [hunion] at hx
    rcases hx with (hx1 | hxL) | hxR
    · obtain ⟨A, hA, hxA⟩ := hP₁cov x hx1
      exact ⟨A, Or.inl (Or.inl hA), hxA⟩
    · obtain ⟨D, hD, hxD⟩ := hP₂cov x (hLC2 hxL)
      exact ⟨D ∩ L, Or.inl (Or.inr ⟨D, hD, rfl⟩), hxD, hxL⟩
    · obtain ⟨D, hD, hxD⟩ := hP₂cov x (hRC2 hxR)
      exact ⟨D ∩ R, Or.inr ⟨D, hD, rfl⟩, hxD, hxR⟩
  · intro A hA B hB hne
    have hsub1 : ∀ E ∈ P₁, E ⊆ C₁ := fun E hE ↦ (hP₁conv E hE).1.1
    rcases hA with (hA1 | ⟨D₁, hD₁, rfl⟩) | ⟨D₁, hD₁, rfl⟩ <;>
    rcases hB with (hB1 | ⟨D₂, hD₂, rfl⟩) | ⟨D₂, hD₂, rfl⟩
    · exact hP₁disj hA1 hB1 hne
    · exact hC1L.mono (hsub1 A hA1) Set.inter_subset_right
    · exact hC1R.mono (hsub1 A hA1) Set.inter_subset_right
    · exact hC1L.symm.mono Set.inter_subset_right (hsub1 B hB1)
    · have hne' : D₁ ≠ D₂ := fun h ↦ hne (by rw [h])
      exact (hP₂disj hD₁ hD₂ hne').mono Set.inter_subset_left Set.inter_subset_left
    · exact hLR.mono Set.inter_subset_right Set.inter_subset_right
    · exact hC1R.symm.mono Set.inter_subset_right (hsub1 B hB1)
    · exact hLR.symm.mono Set.inter_subset_right Set.inter_subset_right
    · have hne' : D₁ ≠ D₂ := fun h ↦ hne (by rw [h])
      exact (hP₂disj hD₁ hD₂ hne').mono Set.inter_subset_left Set.inter_subset_left

private theorem exists_strong_biUnion_convex [LinearOrder α] [Preorder β] {f : α → Option β}
    {S : Set α} {ι : Type*} {C : ι → Set α} (J : Set ι) (hJfin : J.Finite)
    (hCJ : ∀ i ∈ J, OrderConvexIn S (C i))
    (hfJ : ∀ i ∈ J, IsPiecewiseMonotoneOn f (C i)) :
    ∃ P : Set (Set α), P.Finite ∧
      (∀ A ∈ P, OrderConvexIn S A ∧ A ⊆ (⋃ i ∈ J, C i) ∧ IsOrderMonotoneOn f A) ∧
      (∀ x ∈ (⋃ i ∈ J, C i), ∃ A ∈ P, x ∈ A) ∧
      P.PairwiseDisjoint id := by
  classical
  revert hCJ hfJ
  refine Set.Finite.induction_on J hJfin ?_ ?_
  · intro _ _
    exact ⟨∅, Set.finite_empty, fun _ h ↦ h.elim, by simp, Set.pairwiseDisjoint_empty⟩
  · intro b J _ _ ihJ hCJ hfJ
    obtain ⟨P_J, hPJfin, hPJprop, hPJcov, hPJdisj⟩ := ihJ
      (fun i hi ↦ hCJ i (Set.mem_insert_of_mem b hi))
      (fun i hi ↦ hfJ i (Set.mem_insert_of_mem b hi))
    have hCb : OrderConvexIn S (C b) := hCJ b (Set.mem_insert b J)
    obtain ⟨P_b, hPbfin, hPbconv, hPbcov, hPbdisj⟩ := hfJ b (Set.mem_insert b J)
    let L : Set α → Set α := fun A ↦ {x ∈ A | ∀ y ∈ C b, x < y}
    let R : Set α → Set α := fun A ↦ {x ∈ A | ∀ y ∈ C b, y < x}
    by_cases hne : (C b).Nonempty
    · refine ⟨P_b ∪ (L '' P_J) ∪ (R '' P_J),
        (hPbfin.union (hPJfin.image _)).union (hPJfin.image _), ?_, ?_, ?_⟩
      · intro E hE
        rcases hE with (hEb | ⟨A, hA, rfl⟩) | ⟨A, hA, rfl⟩
        · exact ⟨hCb.trans (hPbconv E hEb).1,
            (hPbconv E hEb).1.1.trans (Set.subset_biUnion_of_mem (Set.mem_insert b J)),
            (hPbconv E hEb).2⟩
        · have hAconv := (hPJprop A hA).1
          have hLconv : OrderConvexIn S (L A) :=
            ⟨fun _ hx ↦ hAconv.1 hx.1, fun x hx y hy z hz hxz hzy ↦
              ⟨hAconv.2 hx.1 hy.1 hz hxz hzy, fun w hw ↦ lt_of_le_of_lt hzy (hy.2 w hw)⟩⟩
          refine ⟨hLconv, ?_, (hPJprop A hA).2.2.mono (fun _ h ↦ h.1)⟩
          exact fun _ hx ↦
            Set.biUnion_subset_biUnion_left (Set.subset_insert b J) ((hPJprop A hA).2.1 hx.1)
        · have hAconv := (hPJprop A hA).1
          have hRconv : OrderConvexIn S (R A) :=
            ⟨fun _ hx ↦ hAconv.1 hx.1, fun x hx y hy z hz hxz hzy ↦
              ⟨hAconv.2 hx.1 hy.1 hz hxz hzy, fun w hw ↦ lt_of_lt_of_le (hx.2 w hw) hxz⟩⟩
          refine ⟨hRconv, ?_, (hPJprop A hA).2.2.mono (fun _ h ↦ h.1)⟩
          exact fun _ hx ↦
            Set.biUnion_subset_biUnion_left (Set.subset_insert b J) ((hPJprop A hA).2.1 hx.1)
      · intro x hx
        rw [Set.biUnion_insert] at hx
        by_cases hxb : x ∈ C b
        · obtain ⟨E, hE, hxE⟩ := hPbcov x hxb
          exact ⟨E, Or.inl (Or.inl hE), hxE⟩
        · rcases hx with hxb' | hxJ
          · exact (hxb hxb').elim
          · obtain ⟨A, hA, hxA⟩ := hPJcov x hxJ
            by_cases hLmem : ∀ y ∈ C b, x < y
            · exact ⟨L A, Or.inl (Or.inr ⟨A, hA, rfl⟩), hxA, hLmem⟩
            · by_cases hRmem : ∀ y ∈ C b, y < x
              · exact ⟨R A, Or.inr ⟨A, hA, rfl⟩, hxA, hRmem⟩
              · exfalso
                push Not at hLmem hRmem
                obtain ⟨y₁, hy₁, hle1⟩ := hLmem
                obtain ⟨y₂, hy₂, hle2⟩ := hRmem
                exact hxb (hCb.2 hy₁ hy₂ ((hPJprop A hA).1.1 hxA) hle1 hle2)
      · intro E₁ hE₁ E₂ hE₂ hneE
        have hsubb : ∀ E ∈ P_b, E ⊆ C b := fun E hE ↦ (hPbconv E hE).1.1
        have hdisjCbL : ∀ A, Disjoint (C b) (L A) := fun A ↦
          Set.disjoint_left.mpr fun x hxb hxL ↦ lt_irrefl x (hxL.2 x hxb)
        have hdisjCbR : ∀ A, Disjoint (C b) (R A) := fun A ↦
          Set.disjoint_left.mpr fun x hxb hxR ↦ lt_irrefl x (hxR.2 x hxb)
        have hdisjLR : ∀ A₁ A₂, Disjoint (L A₁) (R A₂) := fun A₁ A₂ ↦
          Set.disjoint_left.mpr fun x hxL hxR ↦ by
            obtain ⟨y, hy⟩ := hne
            exact lt_asymm (hxL.2 y hy) (hxR.2 y hy)
        rcases hE₁ with (h1 | ⟨A₁, hA₁, rfl⟩) | ⟨A₁, hA₁, rfl⟩ <;>
        rcases hE₂ with (h2 | ⟨A₂, hA₂, rfl⟩) | ⟨A₂, hA₂, rfl⟩
        · exact hPbdisj h1 h2 hneE
        · exact (hdisjCbL A₂).mono (hsubb E₁ h1) Set.Subset.rfl
        · exact (hdisjCbR A₂).mono (hsubb E₁ h1) Set.Subset.rfl
        · exact (hdisjCbL A₁).symm.mono Set.Subset.rfl (hsubb E₂ h2)
        · have hneA : A₁ ≠ A₂ := fun h ↦ hneE (by rw [h])
          exact (hPJdisj hA₁ hA₂ hneA).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
        · exact hdisjLR A₁ A₂
        · exact (hdisjCbR A₁).symm.mono Set.Subset.rfl (hsubb E₂ h2)
        · exact (hdisjLR A₂ A₁).symm
        · have hneA : A₁ ≠ A₂ := fun h ↦ hneE (by rw [h])
          exact (hPJdisj hA₁ hA₂ hneA).mono (fun _ h ↦ h.1) (fun _ h ↦ h.1)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨P_J, hPJfin, ?_, ?_, hPJdisj⟩
      · intro A hA
        refine ⟨(hPJprop A hA).1, ?_, (hPJprop A hA).2.2⟩
        exact (hPJprop A hA).2.1.trans
          (Set.biUnion_subset_biUnion_left (Set.subset_insert b J))
      · intro x hx
        rw [Set.biUnion_insert, hne, Set.empty_union] at hx
        exact hPJcov x hx

/-- Finite union of convex sets in a linear order preserves piecewise monotonicity. -/
theorem IsPiecewiseMonotoneOn.biUnion_convex [LinearOrder α] [Preorder β] {f : α → Option β}
    {S : Set α} {ι : Type*} {I : Set ι} (hIfin : I.Finite) {C : ι → Set α}
    (hC : ∀ i ∈ I, OrderConvexIn S (C i))
    (hf : ∀ i ∈ I, IsPiecewiseMonotoneOn f (C i)) :
    IsPiecewiseMonotoneOn f (⋃ i ∈ I, C i) := by
  obtain ⟨P, hPfin, hPprop, hPcov, hPdisj⟩ := exists_strong_biUnion_convex I hIfin hC hf
  refine ⟨P, hPfin, fun A hA ↦ ?_, hPcov, hPdisj⟩
  refine ⟨⟨(hPprop A hA).2.1, fun x hx y hy z hz h1 h2 ↦ ?_⟩, (hPprop A hA).2.2⟩
  rcases Set.mem_iUnion₂.mp hz with ⟨i, hi, hzi⟩
  exact (hPprop A hA).1.2 hx hy ((hC i hi).1 hzi) h1 h2

/-- Lemma `lem:comp_piecewise` (`main.tex:304-310`): Piecewise monotone partial functions between
linear orders are closed under composition. -/
theorem IsPiecewiseMonotone.comp [LinearOrder α] [LinearOrder β] [LinearOrder γ]
    {f : α → Option β} {g : β → Option γ}
    (hf : IsPiecewiseMonotone f) (hg : IsPiecewiseMonotone g) :
    IsPiecewiseMonotone (partComp g f) := by
  classical
  obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
  obtain ⟨Q, hQfin, hQconv, hQcov, hQdisj⟩ := hg
  let cell : Set α × Set β → Set α := fun CD ↦ CD.1 ∩ partPreimage f CD.2
  have hprod : (P ×ˢ Q).Finite := by
    have heq : P ×ˢ Q = ⋃ C ∈ P, (fun D ↦ (C, D)) '' Q := by
      ext ⟨C, D⟩; simp [and_comm]
    rw [heq]
    exact hPfin.biUnion fun C _ ↦ hQfin.image (C, ·)
  refine ⟨cell '' (P ×ˢ Q), hprod.image cell, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨C, D⟩, ⟨hCP, hDQ⟩, rfl⟩
    have hCconv := (hPconv C hCP).1
    have hCmon := (hPconv C hCP).2
    have hDconv := (hQconv D hDQ).1
    have hDmon := (hQconv D hDQ).2
    constructor
    · refine ⟨?_, ?_⟩
      · intro x ⟨_, y, hyD, hfx⟩
        obtain ⟨z, hgz⟩ := mem_partDom.mp (hDconv.1 hyD)
        exact mem_partDom.mpr ⟨z, partComp_eq_some.mpr ⟨y, hfx, hgz⟩⟩
      · intro x hx y hy z hz hxz hzy
        have hzC : z ∈ C := hCconv.2 hx.1 hy.1 (partDom_comp_subset hz) hxz hzy
        obtain ⟨ux, huxD, hfx⟩ := hx.2
        obtain ⟨uy, huyD, hfy⟩ := hy.2
        obtain ⟨w, hw⟩ := mem_partDom.mp hz
        obtain ⟨uz, hfz, hgz⟩ := partComp_eq_some.mp hw
        have huzDom : uz ∈ partDom g := mem_partDom.mpr ⟨w, hgz⟩
        refine ⟨hzC, uz, ?_, hfz⟩
        rcases hCmon with hinc | hdec
        · exact hDconv.2 huxD huyD huzDom
            (hinc hx.1 hzC hxz ux uz hfx hfz) (hinc hzC hy.1 hzy uz uy hfz hfy)
        · exact hDconv.2 huyD huxD huzDom
            (hdec hzC hy.1 hzy uz uy hfz hfy) (hdec hx.1 hzC hxz ux uz hfx hfz)
    · rcases hCmon with hfinc | hfdec <;> rcases hDmon with hginc | hgdec
      · left
        intro x y hx hy hxy u v hu hv
        obtain ⟨fx, hfx, hgfx⟩ := partComp_eq_some.mp hu
        obtain ⟨fy, hfy, hgfy⟩ := partComp_eq_some.mp hv
        obtain ⟨fx', hfx'D, hfx'⟩ := hx.2
        obtain ⟨fy', hfy'D, hfy'⟩ := hy.2
        rw [hfx] at hfx'; obtain rfl := Option.some.inj hfx'
        rw [hfy] at hfy'; obtain rfl := Option.some.inj hfy'
        exact hginc hfx'D hfy'D (hfinc hx.1 hy.1 hxy fx fy hfx hfy) u v hgfx hgfy
      · right
        intro x y hx hy hxy u v hu hv
        obtain ⟨fx, hfx, hgfx⟩ := partComp_eq_some.mp hu
        obtain ⟨fy, hfy, hgfy⟩ := partComp_eq_some.mp hv
        obtain ⟨fx', hfx'D, hfx'⟩ := hx.2
        obtain ⟨fy', hfy'D, hfy'⟩ := hy.2
        rw [hfx] at hfx'; obtain rfl := Option.some.inj hfx'
        rw [hfy] at hfy'; obtain rfl := Option.some.inj hfy'
        exact hgdec hfx'D hfy'D (hfinc hx.1 hy.1 hxy fx fy hfx hfy) u v hgfx hgfy
      · right
        intro x y hx hy hxy u v hu hv
        obtain ⟨fx, hfx, hgfx⟩ := partComp_eq_some.mp hu
        obtain ⟨fy, hfy, hgfy⟩ := partComp_eq_some.mp hv
        obtain ⟨fx', hfx'D, hfx'⟩ := hx.2
        obtain ⟨fy', hfy'D, hfy'⟩ := hy.2
        rw [hfx] at hfx'; obtain rfl := Option.some.inj hfx'
        rw [hfy] at hfy'; obtain rfl := Option.some.inj hfy'
        exact hginc hfy'D hfx'D (hfdec hx.1 hy.1 hxy fx fy hfx hfy) v u hgfy hgfx
      · left
        intro x y hx hy hxy u v hu hv
        obtain ⟨fx, hfx, hgfx⟩ := partComp_eq_some.mp hu
        obtain ⟨fy, hfy, hgfy⟩ := partComp_eq_some.mp hv
        obtain ⟨fx', hfx'D, hfx'⟩ := hx.2
        obtain ⟨fy', hfy'D, hfy'⟩ := hy.2
        rw [hfx] at hfx'; obtain rfl := Option.some.inj hfx'
        rw [hfy] at hfy'; obtain rfl := Option.some.inj hfy'
        exact hgdec hfy'D hfx'D (hfdec hx.1 hy.1 hxy fx fy hfx hfy) v u hgfy hgfx
  · intro x hx
    obtain ⟨z, hz⟩ := mem_partDom.mp hx
    obtain ⟨y, hfx, hgy⟩ := partComp_eq_some.mp hz
    obtain ⟨C, hCP, hxC⟩ := hPcov x (mem_partDom.mpr ⟨y, hfx⟩)
    obtain ⟨D, hDQ, hyD⟩ := hQcov y (mem_partDom.mpr ⟨z, hgy⟩)
    exact ⟨cell (C, D), ⟨(C, D), ⟨hCP, hDQ⟩, rfl⟩, hxC, y, hyD, hfx⟩
  · rintro _ ⟨⟨C₁, D₁⟩, ⟨hC₁, hD₁⟩, rfl⟩ _ ⟨⟨C₂, D₂⟩, ⟨hC₂, hD₂⟩, rfl⟩ hne
    change Disjoint (cell (C₁, D₁)) (cell (C₂, D₂))
    rw [Set.disjoint_left]
    intro x hx1 hx2
    by_cases hC : C₁ = C₂
    · subst hC
      have hD : D₁ ≠ D₂ := fun h ↦ hne (by rw [h])
      obtain ⟨y₁, hy₁D, hfx1⟩ := hx1.2
      obtain ⟨y₂, hy₂D, hfx2⟩ := hx2.2
      rw [hfx1] at hfx2
      obtain rfl := Option.some.inj hfx2
      exact Set.disjoint_left.mp (hQdisj hD₁ hD₂ hD) hy₁D hy₂D
    · exact Set.disjoint_left.mp (hPdisj hC₁ hC₂ hC) hx1.1 hx2.1

end PiecewiseMonotone

/-! ### Co-lexicographic Specializations of Convexity and Piecewise Monotonicity -/

/-- Relative co-lexicographic convexity of `C` inside `S ⊆ α*`. -/
def IsColexConvexIn {α : Type u} [LinearOrder α] (S C : Set (List α)) : Prop :=
  OrderConvexIn (ColexWord.toList ⁻¹' S) (ColexWord.toList ⁻¹' C)

/-- Co-lexicographic monotonicity (nondecreasing or nonincreasing) of `f` on `C`. -/
def IsColexMonotoneOn {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) (C : Set (List α)) : Prop :=
  IsOrderMonotoneOn (fun x : ColexWord α ↦ (f x.toList).map ColexWord.mk)
    (ColexWord.toList ⁻¹' C)

/-- Piecewise monotonicity of `f : α* → Option β*` on `S ⊆ α*` with respect to the co-lexicographic
orders on `α*` and `β*`. -/
def IsColexPiecewiseMonotoneOn {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) (S : Set (List α)) : Prop :=
  IsPiecewiseMonotoneOn (fun x : ColexWord α ↦ (f x.toList).map ColexWord.mk)
    (ColexWord.toList ⁻¹' S)

/-- Piecewise monotonicity of a partial function `f : α* → Option β*` on its domain
(`def:piecewise` of `main.tex`). -/
def IsColexPiecewiseMonotone {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]
    (f : List α → Option (List β)) : Prop :=
  IsColexPiecewiseMonotoneOn f (partDom f)

section ColexPiecewise

variable {α : Type u} {β : Type v} {γ : Type w} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

theorem isColexConvexIn_iff {S C : Set (List α)} :
    IsColexConvexIn S C ↔
      C ⊆ S ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃z⦄, z ∈ S → colexLE x z → colexLE z y → z ∈ C := by
  constructor
  · rintro ⟨hsub, hconv⟩
    exact ⟨fun x hx ↦ hsub (a := ⟨x⟩) hx, fun x hx y hy z hz h1 h2 ↦
      hconv (x := ⟨x⟩) hx (y := ⟨y⟩) hy (z := ⟨z⟩) hz h1 h2⟩
  · rintro ⟨hsub, hconv⟩
    exact ⟨fun x hx ↦ hsub hx, fun x hx y hy z hz h1 h2 ↦ hconv hx hy hz h1 h2⟩

theorem isColexMonotoneOn_iff {f : List α → Option (List β)} {C : Set (List α)} :
    IsColexMonotoneOn f C ↔
      (∀ ⦃x y⦄, x ∈ C → y ∈ C → colexLE x y →
        ∀ u v, f x = some u → f y = some v → colexLE u v) ∨
      (∀ ⦃x y⦄, x ∈ C → y ∈ C → colexLE x y →
        ∀ u v, f x = some u → f y = some v → colexLE v u) := by
  unfold IsColexMonotoneOn IsOrderMonotoneOn
  constructor
  · rintro (h | h)
    · left
      intro x y hx hy hxy u v hu hv
      exact h (x := ⟨x⟩) (y := ⟨y⟩) hx hy hxy ⟨u⟩ ⟨v⟩ (by simp [hu]) (by simp [hv])
    · right
      intro x y hx hy hxy u v hu hv
      exact h (x := ⟨x⟩) (y := ⟨y⟩) hx hy hxy ⟨u⟩ ⟨v⟩ (by simp [hu]) (by simp [hv])
  · rintro (h | h)
    · left
      intro x y hx hy hxy u v hu hv
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      exact h hx hy hxy u' v' hu' hv'
    · right
      intro x y hx hy hxy u v hu hv
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      exact h hx hy hxy u' v' hu' hv'

theorem isColexPiecewiseMonotoneOn_iff {f : List α → Option (List β)} {S : Set (List α)} :
    IsColexPiecewiseMonotoneOn f S ↔
      ∃ P : Set (Set (List α)), P.Finite ∧
        (∀ C ∈ P, IsColexConvexIn S C ∧ IsColexMonotoneOn f C) ∧
        (∀ x ∈ S, ∃ C ∈ P, x ∈ C) ∧
        P.PairwiseDisjoint id := by
  classical
  constructor
  · rintro ⟨P, hPfin, hPconv, hPcov, hPdisj⟩
    refine ⟨(fun C : Set (ColexWord α) ↦ ColexWord.toList '' C) '' P, hPfin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨C, hCP, rfl⟩
      have hpre : ColexWord.toList ⁻¹' (ColexWord.toList '' C) = C := by
        ext ⟨w⟩
        exact ⟨fun ⟨⟨u⟩, hu, h⟩ ↦ by cases h; exact hu, fun hw ↦ ⟨⟨w⟩, hw, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · change OrderConvexIn (ColexWord.toList ⁻¹' S)
          (ColexWord.toList ⁻¹' (ColexWord.toList '' C))
        rw [hpre]; exact (hPconv C hCP).1
      · change IsOrderMonotoneOn _ (ColexWord.toList ⁻¹' (ColexWord.toList '' C))
        rw [hpre]; exact (hPconv C hCP).2
    · intro x hx
      obtain ⟨C, hCP, hxC⟩ := hPcov ⟨x⟩ hx
      exact ⟨ColexWord.toList '' C, ⟨C, hCP, rfl⟩, ⟨⟨x⟩, hxC, rfl⟩⟩
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
      have hne' : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
      change Disjoint (ColexWord.toList '' C₁) (ColexWord.toList '' C₂)
      rw [Set.disjoint_left]
      rintro w ⟨⟨x⟩, hx1, rfl⟩ ⟨⟨y⟩, hy2, heq⟩
      dsimp only at heq
      subst heq
      exact Set.disjoint_left.mp (hPdisj hC₁ hC₂ hne') hx1 hy2
  · rintro ⟨P, hPfin, hPconv, hPcov, hPdisj⟩
    refine ⟨(fun C : Set (List α) ↦ ColexWord.toList ⁻¹' C) '' P, hPfin.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨C, hCP, rfl⟩
      exact hPconv C hCP
    · rintro ⟨x⟩ hx
      obtain ⟨C, hCP, hxC⟩ := hPcov x hx
      exact ⟨ColexWord.toList ⁻¹' C, ⟨C, hCP, rfl⟩, hxC⟩
    · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
      have hne' : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
      exact (hPdisj hC₁ hC₂ hne').preimage ColexWord.toList

theorem isColexPiecewiseMonotone_iff {f : List α → Option (List β)} :
    IsColexPiecewiseMonotone f ↔ IsColexPiecewiseMonotoneOn f (partDom f) := Iff.rfl

theorem IsColexPiecewiseMonotoneOn.subset {f : List α → Option (List β)} {S T : Set (List α)}
    (hf : IsColexPiecewiseMonotoneOn f S) (hTS : T ⊆ S) :
    IsColexPiecewiseMonotoneOn f T :=
  IsPiecewiseMonotoneOn.subset hf (Set.preimage_mono hTS)

theorem isColexPiecewiseMonotoneOn_empty (f : List α → Option (List β)) :
    IsColexPiecewiseMonotoneOn f ∅ := by
  simpa [IsColexPiecewiseMonotoneOn] using
    isPiecewiseMonotoneOn_empty (fun x : ColexWord α ↦ (f x.toList).map ColexWord.mk)

theorem isColexPiecewiseMonotoneOn_of_monotoneOn {f : List α → Option (List β)} {S : Set (List α)}
    (h : IsColexMonotoneOn f S) : IsColexPiecewiseMonotoneOn f S :=
  isPiecewiseMonotoneOn_of_monotoneOn h

theorem isColexPiecewiseMonotoneOn_singleton (f : List α → Option (List β)) (w : List α) :
    IsColexPiecewiseMonotoneOn f {w} := by
  refine isColexPiecewiseMonotoneOn_of_monotoneOn (isColexMonotoneOn_iff.mpr (Or.inl ?_))
  intro x y hx hy _ u v hu hv
  rw [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy
  rw [hu] at hv
  exact Option.some.inj hv ▸ colexLE_refl u

theorem IsColexPiecewiseMonotoneOn.union_convex {f : List α → Option (List β)}
    {S C₁ C₂ : Set (List α)} (hC₁ : IsColexConvexIn S C₁) (hC₂ : IsColexConvexIn S C₂)
    (hf₁ : IsColexPiecewiseMonotoneOn f C₁) (hf₂ : IsColexPiecewiseMonotoneOn f C₂) :
    IsColexPiecewiseMonotoneOn f (C₁ ∪ C₂) := by
  simpa [IsColexPiecewiseMonotoneOn, Set.preimage_union] using
    IsPiecewiseMonotoneOn.union_convex hC₁ hC₂ hf₁ hf₂

theorem IsColexPiecewiseMonotoneOn.biUnion_convex {f : List α → Option (List β)}
    {S : Set (List α)} {ι : Type*} {I : Set ι} (hIfin : I.Finite) {C : ι → Set (List α)}
    (hC : ∀ i ∈ I, IsColexConvexIn S (C i))
    (hf : ∀ i ∈ I, IsColexPiecewiseMonotoneOn f (C i)) :
    IsColexPiecewiseMonotoneOn f (⋃ i ∈ I, C i) := by
  have h := IsPiecewiseMonotoneOn.biUnion_convex (S := ColexWord.toList ⁻¹' S) hIfin hC hf
  simpa [IsColexPiecewiseMonotoneOn, Set.preimage_iUnion] using h

theorem IsColexPiecewiseMonotoneOn.congr {f g : List α → Option (List β)} {S : Set (List α)}
    (hf : IsColexPiecewiseMonotoneOn f S) (hfg : ∀ x ∈ S, f x = g x) :
    IsColexPiecewiseMonotoneOn g S := by
  obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
  refine ⟨P, hPfin, fun C hC ↦ ⟨(hPconv C hC).1, ?_⟩, hPcov, hPdisj⟩
  have hsub : C ⊆ ColexWord.toList ⁻¹' S := (hPconv C hC).1.1
  rcases (hPconv C hC).2 with hinc | hdec
  · left
    intro x y hx hy hxy u v hu hv
    dsimp only at hu hv
    rw [← hfg x.toList (hsub hx)] at hu
    rw [← hfg y.toList (hsub hy)] at hv
    exact hinc hx hy hxy u v hu hv
  · right
    intro x y hx hy hxy u v hu hv
    dsimp only at hu hv
    rw [← hfg x.toList (hsub hx)] at hu
    rw [← hfg y.toList (hsub hy)] at hv
    exact hdec hx hy hxy u v hu hv

/-- Appending a fixed word on the right to the output preserves and reflects piecewise
monotonicity (used in `rem:eq_convex`, `lem:right_invariance`, `lem:finite_versus_Wheeler`, and
`transducerFree`). -/
theorem isColexPiecewiseMonotoneOn_append_right_iff {f : List α → Option (List β)}
    {S : Set (List α)} (y : List β) :
    IsColexPiecewiseMonotoneOn (fun w ↦ (f w).map (· ++ y)) S ↔
      IsColexPiecewiseMonotoneOn f S := by
  constructor <;> intro hf
  · obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
    refine ⟨P, hPfin, fun C hC ↦ ⟨(hPconv C hC).1, ?_⟩, hPcov, hPdisj⟩
    rcases (hPconv C hC).2 with hinc | hdec
    · left
      intro a b ha hb hab u v hu hv
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      have h := hinc ha hb hab ⟨u' ++ y⟩ ⟨v' ++ y⟩ (by simp [hu']) (by simp [hv'])
      exact (colexLE_append_right_iff u' v' y).mp h
    · right
      intro a b ha hb hab u v hu hv
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      have h := hdec ha hb hab ⟨u' ++ y⟩ ⟨v' ++ y⟩ (by simp [hu']) (by simp [hv'])
      exact (colexLE_append_right_iff v' u' y).mp h
  · obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
    refine ⟨P, hPfin, fun C hC ↦ ⟨(hPconv C hC).1, ?_⟩, hPcov, hPdisj⟩
    rcases (hPconv C hC).2 with hinc | hdec
    · left
      intro a b ha hb hab u v hu hv
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨u'', hu'', rfl⟩ := Option.map_eq_some_iff.mp hu'
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨v'', hv'', rfl⟩ := Option.map_eq_some_iff.mp hv'
      have h := hinc ha hb hab ⟨u''⟩ ⟨v''⟩ (by simp [hu'']) (by simp [hv''])
      exact (colexLE_append_right_iff u'' v'' y).mpr h
    · right
      intro a b ha hb hab u v hu hv
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp hu
      obtain ⟨u'', hu'', rfl⟩ := Option.map_eq_some_iff.mp hu'
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨v'', hv'', rfl⟩ := Option.map_eq_some_iff.mp hv'
      have h := hdec ha hb hab ⟨u''⟩ ⟨v''⟩ (by simp [hu'']) (by simp [hv''])
      exact (colexLE_append_right_iff v'' u'' y).mpr h

/-- Transferring piecewise monotonicity across right-concatenation of the input word `w ↦ w ++ b`
(used in `lem:right_invariance` and `transducerFree`). -/
theorem isColexPiecewiseMonotoneOn_comp_append_right {f : List α → Option (List β)}
    {S : Set (List α)} (b : List α)
    (hf : IsColexPiecewiseMonotoneOn f ((· ++ b) '' S)) :
    IsColexPiecewiseMonotoneOn (fun w ↦ f (w ++ b)) S := by
  classical
  obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
  let emb : ColexWord α → ColexWord α := fun w ↦ ⟨w.toList ++ b⟩
  refine ⟨(fun C ↦ emb ⁻¹' C) '' P, hPfin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨C, hCP, rfl⟩
    constructor
    · refine ⟨?_, ?_⟩
      · rintro ⟨x⟩ hx
        have hx' : x ++ b ∈ (· ++ b) '' S := (hPconv C hCP).1.1 hx
        obtain ⟨y, hyS, hy⟩ := hx'
        have : y = x := List.append_cancel_right hy
        simpa [this] using hyS
      · rintro ⟨x⟩ hx ⟨y⟩ hy ⟨z⟩ hz hxz hzy
        have h1 : emb ⟨x⟩ ≤ emb ⟨z⟩ := (colexLE_append_right_iff x z b).mpr hxz
        have h2 : emb ⟨z⟩ ≤ emb ⟨y⟩ := (colexLE_append_right_iff z y b).mpr hzy
        have hz' : emb ⟨z⟩ ∈ ColexWord.toList ⁻¹' ((· ++ b) '' S) := ⟨z, hz, rfl⟩
        exact (hPconv C hCP).1.2 hx hy hz' h1 h2
    · rcases (hPconv C hCP).2 with hinc | hdec
      · left
        intro x y hx hy hxy u v hu hv
        exact hinc hx hy ((colexLE_append_right_iff x.toList y.toList b).mpr hxy) u v hu hv
      · right
        intro x y hx hy hxy u v hu hv
        exact hdec hx hy ((colexLE_append_right_iff x.toList y.toList b).mpr hxy) u v hu hv
  · rintro ⟨x⟩ hx
    obtain ⟨C, hCP, hxC⟩ := hPcov (emb ⟨x⟩) ⟨x, hx, rfl⟩
    exact ⟨emb ⁻¹' C, ⟨C, hCP, rfl⟩, hxC⟩
  · rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ hne
    have hne' : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
    exact (hPdisj hC₁ hC₂ hne').preimage emb

/-- Lemma `lem:comp_piecewise` (`main.tex:304-310`) specialized to partial word functions under
co-lexicographic order. -/
theorem IsColexPiecewiseMonotone.comp {f : List α → Option (List β)} {g : List β → Option (List γ)}
    (hf : IsColexPiecewiseMonotone f) (hg : IsColexPiecewiseMonotone g) :
    IsColexPiecewiseMonotone (partComp g f) := by
  let f' : ColexWord α → Option (ColexWord β) := fun x ↦ (f x.toList).map ColexWord.mk
  let g' : ColexWord β → Option (ColexWord γ) := fun y ↦ (g y.toList).map ColexWord.mk
  have hdomf : partDom f' = ColexWord.toList ⁻¹' partDom f := by
    ext ⟨x⟩; simp [f', partDom]
  have hdomg : partDom g' = ColexWord.toList ⁻¹' partDom g := by
    ext ⟨y⟩; simp [g', partDom]
  have hf' : IsPiecewiseMonotone f' := by
    change IsPiecewiseMonotoneOn f' (partDom f')
    rw [hdomf]
    exact hf
  have hg' : IsPiecewiseMonotone g' := by
    change IsPiecewiseMonotoneOn g' (partDom g')
    rw [hdomg]
    exact hg
  have hcomp := IsPiecewiseMonotone.comp hf' hg'
  have hfun : partComp g' f' = fun x : ColexWord α ↦ (partComp g f x.toList).map ColexWord.mk := by
    funext ⟨x⟩
    cases h : f x <;> simp [partComp, f', g', h]
  have hdomc : partDom (partComp g' f') = ColexWord.toList ⁻¹' partDom (partComp g f) := by
    ext ⟨x⟩; rw [hfun]; simp [partDom]
  change IsPiecewiseMonotoneOn _ (ColexWord.toList ⁻¹' partDom (partComp g f))
  rw [← hfun, ← hdomc]
  exact hcomp

/-- Composition of piecewise monotone functions restricted to sets `C` and `D` with `f(C) ⊆ D`. -/
theorem IsColexPiecewiseMonotoneOn.comp_on {f : List α → Option (List β)}
    {g : List β → Option (List γ)} {C : Set (List α)} {D : Set (List β)}
    (hf : IsColexPiecewiseMonotoneOn f C) (hg : IsColexPiecewiseMonotoneOn g D)
    (hmaps : ∀ x ∈ C, ∃ y ∈ D, f x = some y)
    (hgdef : ∀ y ∈ D, (g y).isSome) :
    IsColexPiecewiseMonotoneOn (partComp g f) C := by
  classical
  let f₁ : List α → Option (List β) := fun x ↦ if x ∈ C then f x else none
  let g₁ : List β → Option (List γ) := fun y ↦ if y ∈ D then g y else none
  have hdom1 : partDom f₁ = C := by
    ext x
    simp only [mem_partDom, f₁]
    by_cases hx : x ∈ C
    · simp only [hx, ite_true]
      exact ⟨fun _ ↦ trivial, fun _ ↦ let ⟨y, _, hy⟩ := hmaps x hx; ⟨y, hy⟩⟩
    · simp [hx]
  have hdom2 : partDom g₁ = D := by
    ext y
    simp only [mem_partDom, g₁]
    by_cases hy : y ∈ D
    · simp only [hy, ite_true]
      exact ⟨fun _ ↦ trivial, fun _ ↦ Option.isSome_iff_exists.mp (hgdef y hy)⟩
    · simp [hy]
  have hf1 : IsColexPiecewiseMonotone f₁ := by
    change IsColexPiecewiseMonotoneOn f₁ (partDom f₁)
    rw [hdom1]
    exact hf.congr fun x hx ↦ by simp [f₁, hx]
  have hg1 : IsColexPiecewiseMonotone g₁ := by
    change IsColexPiecewiseMonotoneOn g₁ (partDom g₁)
    rw [hdom2]
    exact hg.congr fun y hy ↦ by simp [g₁, hy]
  have hcomp := IsColexPiecewiseMonotone.comp hf1 hg1
  have hdomc : partDom (partComp g₁ f₁) = C := by
    ext x
    simp only [mem_partDom, partComp_eq_some, f₁, g₁]
    by_cases hx : x ∈ C
    · simp only [hx, ite_true]
      constructor
      · intro _; exact trivial
      · intro _
        obtain ⟨y, hyD, hfx⟩ := hmaps x hx
        obtain ⟨z, hgz⟩ := Option.isSome_iff_exists.mp (hgdef y hyD)
        exact ⟨z, y, hfx, by simp [hyD, hgz]⟩
    · simp [hx]
  change IsColexPiecewiseMonotoneOn (partComp g₁ f₁) (partDom (partComp g₁ f₁)) at hcomp
  rw [hdomc] at hcomp
  exact hcomp.congr fun x hx ↦ by
    obtain ⟨y, hyD, hfx⟩ := hmaps x hx
    simp [partComp, f₁, g₁, hx, hfx, hyD]

/-- Any co-lexicographically monotone sequence inside `S` on which `f` is piecewise monotone
eventually has a co-lexicographically monotone image sequence. -/
theorem IsColexPiecewiseMonotoneOn.eventually_monotone_seq {f : List α → Option (List β)}
    {S : Set (List α)} (hf : IsColexPiecewiseMonotoneOn f S) {s : ℕ → List α}
    (hsS : ∀ n, s n ∈ S) (hmono : IsColexMonotoneSeq s)
    {out : ℕ → List β} (hout : ∀ n, f (s n) = some (out n)) :
    ∃ N, IsColexMonotoneSeq (fun k ↦ out (N + k)) := by
  classical
  obtain ⟨P, hPfin, hPconv, hPcov, hPdisj⟩ := hf
  -- Each `C ∈ P` is convex in `S`; pick for each `n` the unique `C_n ∈ P` containing `s n`.
  let piece : ℕ → Set (ColexWord α) := fun n ↦ (hPcov ⟨s n⟩ (hsS n)).choose
  have hpiece_memP : ∀ n, piece n ∈ P := fun n ↦ (hPcov ⟨s n⟩ (hsS n)).choose_spec.1
  have hpiece_mem : ∀ n, (⟨s n⟩ : ColexWord α) ∈ piece n :=
    fun n ↦ (hPcov ⟨s n⟩ (hsS n)).choose_spec.2
  -- By convexity and disjointness, once `piece` leaves a class it can never return, so in finite
  -- `P` the sequence `piece` is eventually constant.
  have hno_return : ∀ i j k, i ≤ j → j ≤ k → piece i = piece k → piece j = piece i := by
    intro i j k hij hjk hik
    have hconv := (hPconv (piece i) (hpiece_memP i)).1
    have hj_in : (⟨s j⟩ : ColexWord α) ∈ piece i := by
      rcases hmono with hinc | hdec
      · exact hconv.2 (hpiece_mem i) (hik ▸ hpiece_mem k) (hsS j) (hinc hij) (hinc hjk)
      · exact hconv.2 (hik ▸ hpiece_mem k) (hpiece_mem i) (hsS j) (hdec hjk) (hdec hij)
    by_contra hne
    exact Set.disjoint_left.mp (hPdisj (hpiece_memP j) (hpiece_memP i) hne) (hpiece_mem j) hj_in
  -- Define the set of pieces visited by `piece`; it is a nonempty subset of finite `P`.
  -- Consider the finite set of jump indices `{n | piece n ≠ piece (n + 1)}`:
  -- the map `n ↦ piece n` is injective on jump indices!
  let jumps : Set ℕ := {n | piece n ≠ piece (n + 1)}
  have hjumps_inj : Set.InjOn piece jumps := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso
      have h1 : piece (a + 1) = piece a := hno_return a (a + 1) b (Nat.le_succ a) hlt hab
      exact ha h1.symm
    · rfl
    · exfalso
      have h1 : piece (b + 1) = piece b := hno_return b (b + 1) a (Nat.le_succ b) hgt hab.symm
      exact hb h1.symm
  have hjumps_img_fin : (piece '' jumps).Finite :=
    hPfin.subset fun _ ⟨n, _, hn⟩ ↦ hn ▸ hpiece_memP n
  have hjumps_fin : jumps.Finite := Set.Finite.of_finite_image hjumps_img_fin hjumps_inj
  -- Take `N` strictly larger than all elements of `jumps`.
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, piece n = piece N := by
    by_cases hne : jumps.Nonempty
    · let F : Finset ℕ := hjumps_fin.toFinset
      have hFne : F.Nonempty := let ⟨x, hx⟩ := hne; ⟨x, hjumps_fin.mem_toFinset.mpr hx⟩
      refine ⟨F.max' hFne + 1, fun n hn ↦ ?_⟩
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hnotjump : k ∉ jumps := fun hkj ↦ by
          have hle : k ≤ F.max' hFne := Finset.le_max' F k (hjumps_fin.mem_toFinset.mpr hkj)
          omega
        change ¬ (piece k ≠ piece (k + 1)) at hnotjump
        push Not at hnotjump
        rw [← hnotjump, ih]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, fun n _ ↦ ?_⟩
      have hall : ∀ m, piece m = piece 0 := by
        intro m
        induction m with
        | zero => rfl
        | succ k ih =>
          have hnotjump : k ∉ jumps := by rw [hne]; exact Set.notMem_empty k
          change ¬ (piece k ≠ piece (k + 1)) at hnotjump
          push Not at hnotjump
          rw [← hnotjump, ih]
      exact hall n
  refine ⟨N, ?_⟩
  rcases (hPconv (piece N) (hpiece_memP N)).2 with hinc | hdec <;>
  rcases hmono with hsinc | hsdec
  · left
    intro i j hij
    have hi : (⟨s (N + i)⟩ : ColexWord α) ∈ piece N := hN (N + i) (by omega) ▸ hpiece_mem (N + i)
    have hj : (⟨s (N + j)⟩ : ColexWord α) ∈ piece N := hN (N + j) (by omega) ▸ hpiece_mem (N + j)
    exact hinc hi hj (hsinc (Nat.add_le_add_left hij N)) ⟨out (N + i)⟩ ⟨out (N + j)⟩
      (by simp [hout]) (by simp [hout])
  · right
    intro i j hij
    have hi : (⟨s (N + i)⟩ : ColexWord α) ∈ piece N := hN (N + i) (by omega) ▸ hpiece_mem (N + i)
    have hj : (⟨s (N + j)⟩ : ColexWord α) ∈ piece N := hN (N + j) (by omega) ▸ hpiece_mem (N + j)
    exact hinc hj hi (hsdec (Nat.add_le_add_left hij N)) ⟨out (N + j)⟩ ⟨out (N + i)⟩
      (by simp [hout]) (by simp [hout])
  · right
    intro i j hij
    have hi : (⟨s (N + i)⟩ : ColexWord α) ∈ piece N := hN (N + i) (by omega) ▸ hpiece_mem (N + i)
    have hj : (⟨s (N + j)⟩ : ColexWord α) ∈ piece N := hN (N + j) (by omega) ▸ hpiece_mem (N + j)
    exact hdec hi hj (hsinc (Nat.add_le_add_left hij N)) ⟨out (N + i)⟩ ⟨out (N + j)⟩
      (by simp [hout]) (by simp [hout])
  · left
    intro i j hij
    have hi : (⟨s (N + i)⟩ : ColexWord α) ∈ piece N := hN (N + i) (by omega) ▸ hpiece_mem (N + i)
    have hj : (⟨s (N + j)⟩ : ColexWord α) ∈ piece N := hN (N + j) (by omega) ▸ hpiece_mem (N + j)
    exact hdec hj hi (hsdec (Nat.add_le_add_left hij N)) ⟨out (N + j)⟩ ⟨out (N + i)⟩
      (by simp [hout]) (by simp [hout])

end ColexPiecewise

end Papers.arxiv_2606_29405
