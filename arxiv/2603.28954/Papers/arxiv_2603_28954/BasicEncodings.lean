module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Krapivin, Benjamin Przybocki,
   Bernardo Subercaseaux, "Near-Optimal Encodings of Cardinality Constraints", arXiv:2603.28954,
   https://arxiv.org/abs/2603.28954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_28954.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Linarith

/-!
# Linear-Size Cardinality Encodings (Sequential and Parallel Counters)

This module constructs the linear-size baseline CNF encodings of cardinality constraints used as
subroutines throughout *Near-Optimal Encodings of Cardinality Constraints* (`arXiv:2603.28954`):

1. Sequential counter encoding of $\mathsf{AtMostOne}(x_1, \dots, x_n)$ using at most $3n$ clauses
   and $n$ auxiliary variables, which is propagation complete.
2. Sequential counter encoding of $\mathsf{AtMost}_2(x_1, \dots, x_n)$ using at most $5n$ clauses
   and $2n$ auxiliary variables, which is propagation complete.
3. Parallel counter (bit-level adder tree + binary comparator) encoding of
   $\mathsf{AtMost}_k(x_1, \dots, x_n)$ using at most $16n$ clauses and $3n$ auxiliary variables
   uniformly in $k$ and $n$.

## Main definitions

* `Papers.arxiv_2603_28954.seqCounterAMO`: propagation-complete sequential counter for
  $\mathsf{AtMostOne}$.
* `Papers.arxiv_2603_28954.seqCounterAMT`: propagation-complete sequential counter for
  $\mathsf{AtMost}_2$.
* `Papers.arxiv_2603_28954.exists_linear_amk_encoding`: uniform linear-size encoding for
  $\mathsf{AtMost}_k$.

## Main results

* `Papers.arxiv_2603_28954.isPropagationComplete_seqCounterAMO`,
  `length_seqCounterAMO_le`: correctness, propagation completeness, and size bound for
  `seqCounterAMO`.
* `Papers.arxiv_2603_28954.isPropagationComplete_seqCounterAMT`,
  `length_seqCounterAMT_le`: correctness, propagation completeness, and size bound for
  `seqCounterAMT`.
* `Papers.arxiv_2603_28954.exists_linear_amk_encoding`: every $\mathsf{AtMost}_k(x_1, \dots, x_n)$
  has a CNF encoding with at most $16n$ clauses and at most $3n$ auxiliary variables.
-/

public section

namespace Papers.arxiv_2603_28954

open Cslib.Logic.PL

/-! ### Sequential Counter for `AtMostOne` -/

/-- Sequential counter CNF encoding of `AtMostOne(x₁, ..., xₙ)` using `n` auxiliary variables
`s₀, ..., sₙ₋₁` and at most `3n` clauses. -/
def seqCounterAMO (n : ℕ) : CNF (Fin n ⊕ Fin n) :=
  ((List.finRange n).map fun i => [(Sum.inl i, false), (Sum.inr i, true)]) ++
  ((List.finRange (n - 1)).flatMap fun i =>
    let i0 : Fin n := ⟨i.val, by omega⟩
    let i1 : Fin n := ⟨i.val + 1, by omega⟩
    [ [(Sum.inr i0, false), (Sum.inr i1, true)],
      [(Sum.inl i1, false), (Sum.inr i0, false)] ])

/-- `seqCounterAMO n` has at most `3 * n` clauses. -/
theorem length_seqCounterAMO_le (n : ℕ) : (seqCounterAMO n).length ≤ 3 * n := by
  unfold seqCounterAMO
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hmap : ((List.finRange (n - 1)).map fun i =>
      ([[(Sum.inr (⟨i.val, by omega⟩ : Fin n), false),
          (Sum.inr (⟨i.val + 1, by omega⟩ : Fin n), true)],
        [(Sum.inl (⟨i.val + 1, by omega⟩ : Fin n), false),
          (Sum.inr (⟨i.val, by omega⟩ : Fin n), false)]] : CNF (Fin n ⊕ Fin n)).length) =
      List.replicate (n - 1) 2 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private theorem mem_seqCounterAMO_imp (n : ℕ) (i : Fin n) :
    [(Sum.inl i, false), (Sum.inr i, true)] ∈ seqCounterAMO n :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))

private theorem mem_seqCounterAMO_step (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    [(Sum.inr ⟨k, by omega⟩, false), (Sum.inr ⟨k + 1, hk⟩, true)] ∈ seqCounterAMO n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩)
  simp

private theorem mem_seqCounterAMO_forbid (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    [(Sum.inl ⟨k + 1, hk⟩, false), (Sum.inr ⟨k, by omega⟩, false)] ∈ seqCounterAMO n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩)
  simp

/-- `seqCounterAMO n` encodes `atMostOne n`. -/
theorem encodes_seqCounterAMO (n : ℕ) : Encodes (atMostOne n) (seqCounterAMO n) := by
  rw [encodes_iff]
  intro τ
  rw [atMostOne_eq_true_iff]
  constructor
  · intro hamo
    let σ : Fin n → Bool := fun i => decide (∃ j : Fin n, j.val ≤ i.val ∧ τ j = true)
    refine ⟨σ, ?_⟩
    rw [seqCounterAMO, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff]
    constructor
    · intro i _
      rw [Clause.eval_eq_true_iff]
      cases hτ : τ i with
      | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτ]⟩
      | true =>
        refine ⟨(Sum.inr i, true), by simp, ?_⟩
        simp only [Sum.elim_inr, σ, decide_eq_true_eq]
        exact ⟨i, le_rfl, hτ⟩
    · intro i _
      rw [CNF.eval_eq_true_iff]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · rw [Clause.eval_eq_true_iff]
        by_cases hs : ∃ j : Fin n, j.val ≤ i.val ∧ τ j = true
        · obtain ⟨j, hjle, hτj⟩ := hs
          refine ⟨(Sum.inr ⟨i.val + 1, by omega⟩, true), by simp, ?_⟩
          simp only [Sum.elim_inr, σ, decide_eq_true_eq]
          exact ⟨j, by omega, hτj⟩
        · refine ⟨(Sum.inr ⟨i.val, by omega⟩, false), by simp, ?_⟩
          simp only [Sum.elim_inr, σ, decide_eq_false_iff_not]
          exact hs
      · rw [Clause.eval_eq_true_iff]
        by_cases hs : ∃ j : Fin n, j.val ≤ i.val ∧ τ j = true
        · obtain ⟨j, hjle, hτj⟩ := hs
          refine ⟨(Sum.inl ⟨i.val + 1, by omega⟩, false), by simp, ?_⟩
          cases hτ1 : τ ⟨i.val + 1, by omega⟩ with
          | false => simp [hτ1]
          | true =>
            have heq := hamo j ⟨i.val + 1, by omega⟩ hτj hτ1
            have hval : j.val = i.val + 1 := congrArg Fin.val heq
            omega
        · refine ⟨(Sum.inr ⟨i.val, by omega⟩, false), by simp, ?_⟩
          simp only [Sum.elim_inr, σ, decide_eq_false_iff_not]
          exact hs
  · rintro ⟨σ, hσ⟩ a b ha hb
    have hmem : ∀ c ∈ seqCounterAMO n, c.eval (Sum.elim τ σ) = true :=
      (CNF.eval_eq_true_iff _ _).mp hσ
    have hprop : ∀ (j : Fin n) (k : ℕ) (hk : k < n), τ j = true → j.val ≤ k →
        σ ⟨k, hk⟩ = true := by
      intro j k
      induction k with
      | zero =>
        intro hk hτj hjle
        have hj0 : j = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        subst hj0
        have hc := hmem _ (mem_seqCounterAMO_imp n ⟨0, hk⟩)
        rw [Clause.eval_eq_true_iff] at hc
        rcases hc with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp_all
      | succ k ih =>
        intro hk hτj hjle
        by_cases hjk : j.val = k + 1
        · have hj' : j = ⟨k + 1, hk⟩ := Fin.ext hjk
          subst hj'
          have hc := hmem _ (mem_seqCounterAMO_imp n ⟨k + 1, hk⟩)
          rw [Clause.eval_eq_true_iff] at hc
          rcases hc with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all
        · have hsk : σ ⟨k, by omega⟩ = true := ih (by omega) hτj (by omega)
          have hc := hmem _ (mem_seqCounterAMO_step n k hk)
          rw [Clause.eval_eq_true_iff] at hc
          rcases hc with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all
    by_contra hab
    have hlt : a.val < b.val ∨ b.val < a.val := Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h))
    rcases hlt with hlt | hlt
    · have hs : σ ⟨b.val - 1, by omega⟩ = true := hprop a (b.val - 1) (by omega) ha (by omega)
      have hc := hmem _ (mem_seqCounterAMO_forbid n (b.val - 1) (by omega))
      have hb' : (⟨b.val - 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
      rw [hb', Clause.eval_eq_true_iff] at hc
      rcases hc with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp_all
    · have hs : σ ⟨a.val - 1, by omega⟩ = true := hprop b (a.val - 1) (by omega) hb (by omega)
      have hc := hmem _ (mem_seqCounterAMO_forbid n (a.val - 1) (by omega))
      have ha' : (⟨a.val - 1 + 1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
      rw [ha', Clause.eval_eq_true_iff] at hc
      rcases hc with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp_all

/-- `seqCounterAMO n` is propagation complete. -/
theorem isPropagationComplete_seqCounterAMO (n : ℕ) :
    IsPropagationComplete (atMostOne n) (seqCounterAMO n) := by
  rw [isPropagationComplete_atMostOne_iff (encodes_seqCounterAMO n)]
  intro i j hij
  set ψ := addAssumptions (seqCounterAMO n) [(i, true)]
  have hmem : ∀ c ∈ seqCounterAMO n, c ∈ ψ := fun c hc => List.mem_append_left _ hc
  have hxi : UnitForced ψ (Sum.inl i, true) := unitForced_addAssumptions_mem _ List.mem_cons_self
  rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
  · -- `i < j`: propagate `s_k = true` upward from `i` to `j - 1`, then derive `¬x_j`.
    have hup : ∀ (k : ℕ) (hk : k < n), i.val ≤ k → UnitForced ψ (Sum.inr ⟨k, hk⟩, true) := by
      intro k
      induction k with
      | zero =>
        intro hk hle
        have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        exact unitForced_of_binary (l₁ := (Sum.inl ⟨0, hk⟩, true))
          (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMO_imp n ⟨0, hk⟩))
          (hi0 ▸ hxi)
      | succ k ih =>
        intro hk hle
        by_cases hik : i.val = k + 1
        · have hi' : i = ⟨k + 1, hk⟩ := Fin.ext hik
          exact unitForced_of_binary (l₁ := (Sum.inl ⟨k + 1, hk⟩, true))
            (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMO_imp n ⟨k + 1, hk⟩))
            (hi' ▸ hxi)
        · exact unitForced_of_binary (l₁ := (Sum.inr ⟨k, Nat.lt_of_succ_lt hk⟩, true))
            (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMO_step n k hk))
            (ih (by omega) (by omega))
    have hsj : UnitForced ψ (Sum.inr ⟨j.val - 1, by omega⟩, true) :=
      hup (j.val - 1) (by omega) (by omega)
    have hforb := hmem _ (mem_seqCounterAMO_forbid n (j.val - 1) (by omega))
    have hj' : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
    rw [hj'] at hforb
    exact unitForced_of_binary_left hforb (by simpa [Std.Sat.Literal.negate] using hsj)
  · -- `j < i`: derive `¬s_{i-1}`, propagate downward to `¬s_j`, then derive `¬x_j`.
    have hforb := hmem _ (mem_seqCounterAMO_forbid n (i.val - 1) (by omega))
    have hi' : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
    rw [hi'] at hforb
    have hsi : UnitForced ψ (Sum.inr ⟨i.val - 1, by omega⟩, false) :=
      unitForced_of_binary (l₁ := (Sum.inl i, true)) hforb hxi
    have hdown : ∀ (d : ℕ) (hd : d ≤ i.val - 1),
        UnitForced ψ (Sum.inr ⟨i.val - 1 - d, by omega⟩, false) := by
      intro d
      induction d with
      | zero => intro _; simpa using hsi
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hstep := hmem _ (mem_seqCounterAMO_step n (i.val - 1 - (d + 1)) (by omega))
        have heq : (⟨i.val - 1 - (d + 1) + 1, by omega⟩ : Fin n) =
            ⟨i.val - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq] at hstep
        exact unitForced_of_binary_left hstep (by simpa [Std.Sat.Literal.negate] using hprev)
    have hsj : UnitForced ψ (Sum.inr j, false) := by
      have h := hdown (i.val - 1 - j.val) (by omega)
      have heq : (⟨i.val - 1 - (i.val - 1 - j.val), by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at h
    exact unitForced_of_binary_left (hmem _ (mem_seqCounterAMO_imp n j))
      (by simpa [Std.Sat.Literal.negate] using hsj)

/-! ### Sequential Counter for `AtMost₂` -/

/-- Sequential counter CNF encoding of `AtMost₂(x₁, ..., xₙ)` using `2n` auxiliary variables
(`Fin n ⊕ Fin n`, where `inl i` tracks `≥ 1` true in `x₀..xᵢ` and `inr i` tracks `≥ 2` true)
and at most `5n` clauses. -/
def seqCounterAMT (n : ℕ) : CNF (Fin n ⊕ (Fin n ⊕ Fin n)) :=
  ((List.finRange n).map fun i => [(Sum.inl i, false), (Sum.inr (Sum.inl i), true)]) ++
  ((List.finRange (n - 1)).flatMap fun i =>
    let i0 : Fin n := ⟨i.val, by omega⟩
    let i1 : Fin n := ⟨i.val + 1, by omega⟩
    [ [(Sum.inr (Sum.inl i0), false), (Sum.inr (Sum.inl i1), true)],
      [(Sum.inl i1, false), (Sum.inr (Sum.inl i0), false), (Sum.inr (Sum.inr i1), true)],
      [(Sum.inr (Sum.inr i0), false), (Sum.inr (Sum.inr i1), true)],
      [(Sum.inl i1, false), (Sum.inr (Sum.inr i0), false)] ])

/-- `seqCounterAMT n` has at most `5 * n` clauses. -/
theorem length_seqCounterAMT_le (n : ℕ) : (seqCounterAMT n).length ≤ 5 * n := by
  unfold seqCounterAMT
  rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
  have hmap : ((List.finRange (n - 1)).map fun i =>
      ([[(Sum.inr (Sum.inl (⟨i.val, by omega⟩ : Fin n)), false),
          (Sum.inr (Sum.inl (⟨i.val + 1, by omega⟩ : Fin n)), true)],
        [(Sum.inl (⟨i.val + 1, by omega⟩ : Fin n), false),
          (Sum.inr (Sum.inl (⟨i.val, by omega⟩ : Fin n)), false),
          (Sum.inr (Sum.inr (⟨i.val + 1, by omega⟩ : Fin n)), true)],
        [(Sum.inr (Sum.inr (⟨i.val, by omega⟩ : Fin n)), false),
          (Sum.inr (Sum.inr (⟨i.val + 1, by omega⟩ : Fin n)), true)],
        [(Sum.inl (⟨i.val + 1, by omega⟩ : Fin n), false),
          (Sum.inr (Sum.inr (⟨i.val, by omega⟩ : Fin n)), false)]] :
          CNF (Fin n ⊕ (Fin n ⊕ Fin n))).length) =
      List.replicate (n - 1) 4 := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul]
  omega

private theorem mem_seqCounterAMT_imp1 (n : ℕ) (i : Fin n) :
    [(Sum.inl i, false), (Sum.inr (Sum.inl i), true)] ∈ seqCounterAMT n :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))

private theorem mem_seqCounterAMT_step1 (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    [(Sum.inr (Sum.inl ⟨k, by omega⟩), false), (Sum.inr (Sum.inl ⟨k + 1, hk⟩), true)] ∈
      seqCounterAMT n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩)
  simp

private theorem mem_seqCounterAMT_imp2 (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    [(Sum.inl ⟨k + 1, hk⟩, false), (Sum.inr (Sum.inl ⟨k, by omega⟩), false),
      (Sum.inr (Sum.inr ⟨k + 1, hk⟩), true)] ∈ seqCounterAMT n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩)
  simp

private theorem mem_seqCounterAMT_step2 (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    [(Sum.inr (Sum.inr ⟨k, by omega⟩), false), (Sum.inr (Sum.inr ⟨k + 1, hk⟩), true)] ∈
      seqCounterAMT n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩)
  simp

private theorem mem_seqCounterAMT_forbid (n : ℕ) (k : ℕ) (hk : k + 1 < n) :
    [(Sum.inl ⟨k + 1, hk⟩, false), (Sum.inr (Sum.inr ⟨k, by omega⟩), false)] ∈
      seqCounterAMT n := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨⟨k, by omega⟩, List.mem_finRange _, ?_⟩)
  simp

/-- `seqCounterAMT n` encodes `atMostTwo n`. -/
theorem encodes_seqCounterAMT (n : ℕ) : Encodes (atMostTwo n) (seqCounterAMT n) := by
  rw [encodes_iff]
  intro τ
  rw [atMostTwo_eq_true_iff]
  constructor
  · intro hamt
    let s1 : Fin n → Bool := fun i => decide (∃ a : Fin n, a.val ≤ i.val ∧ τ a = true)
    let s2 : Fin n → Bool := fun i =>
      decide (∃ a b : Fin n, a.val < b.val ∧ b.val ≤ i.val ∧ τ a = true ∧ τ b = true)
    refine ⟨Sum.elim s1 s2, ?_⟩
    rw [seqCounterAMT, CNF.eval_append, Bool.and_eq_true, CNF.eval_map_eq_true_iff,
      CNF.eval_flatMap_eq_true_iff]
    constructor
    · intro i _
      rw [Clause.eval_eq_true_iff]
      cases hτ : τ i with
      | false => exact ⟨(Sum.inl i, false), by simp, by simp [hτ]⟩
      | true =>
        refine ⟨(Sum.inr (Sum.inl i), true), by simp, ?_⟩
        simp only [Sum.elim_inr, Sum.elim_inl, s1, decide_eq_true_eq]
        exact ⟨i, le_rfl, hτ⟩
    · intro i _
      rw [CNF.eval_eq_true_iff]
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · rw [Clause.eval_eq_true_iff]
        by_cases h1 : ∃ a : Fin n, a.val ≤ i.val ∧ τ a = true
        · obtain ⟨a, hale, hτa⟩ := h1
          refine ⟨(Sum.inr (Sum.inl ⟨i.val + 1, by omega⟩), true), by simp, ?_⟩
          simp only [Sum.elim_inr, Sum.elim_inl, s1, decide_eq_true_eq]
          exact ⟨a, by omega, hτa⟩
        · refine ⟨(Sum.inr (Sum.inl ⟨i.val, by omega⟩), false), by simp, ?_⟩
          simp only [Sum.elim_inr, Sum.elim_inl, s1, decide_eq_false_iff_not]
          exact h1
      · rw [Clause.eval_eq_true_iff]
        cases hτ1 : τ ⟨i.val + 1, by omega⟩ with
        | false => exact ⟨(Sum.inl ⟨i.val + 1, by omega⟩, false), by simp, by simp [hτ1]⟩
        | true =>
          by_cases h1 : ∃ a : Fin n, a.val ≤ i.val ∧ τ a = true
          · obtain ⟨a, hale, hτa⟩ := h1
            refine ⟨(Sum.inr (Sum.inr ⟨i.val + 1, by omega⟩), true), by simp, ?_⟩
            simp only [Sum.elim_inr, s2, decide_eq_true_eq]
            exact ⟨a, ⟨i.val + 1, by omega⟩, by dsimp; omega, le_rfl, hτa, hτ1⟩
          · refine ⟨(Sum.inr (Sum.inl ⟨i.val, by omega⟩), false), by simp, ?_⟩
            simp only [Sum.elim_inr, Sum.elim_inl, s1, decide_eq_false_iff_not]
            exact h1
      · rw [Clause.eval_eq_true_iff]
        by_cases h2 : ∃ a b : Fin n, a.val < b.val ∧ b.val ≤ i.val ∧ τ a = true ∧ τ b = true
        · obtain ⟨a, b, hab, hble, hτa, hτb⟩ := h2
          refine ⟨(Sum.inr (Sum.inr ⟨i.val + 1, by omega⟩), true), by simp, ?_⟩
          simp only [Sum.elim_inr, s2, decide_eq_true_eq]
          exact ⟨a, b, hab, by omega, hτa, hτb⟩
        · refine ⟨(Sum.inr (Sum.inr ⟨i.val, by omega⟩), false), by simp, ?_⟩
          simp only [Sum.elim_inr, s2, decide_eq_false_iff_not]
          exact h2
      · rw [Clause.eval_eq_true_iff]
        by_cases h2 : ∃ a b : Fin n, a.val < b.val ∧ b.val ≤ i.val ∧ τ a = true ∧ τ b = true
        · obtain ⟨a, b, hab, hble, hτa, hτb⟩ := h2
          refine ⟨(Sum.inl ⟨i.val + 1, by omega⟩, false), by simp, ?_⟩
          cases hτ1 : τ ⟨i.val + 1, by omega⟩ with
          | false => simp [hτ1]
          | true =>
            exfalso
            refine hamt a b ⟨i.val + 1, by omega⟩
              (fun h => by have := congrArg Fin.val h; omega)
              (fun h => by have hval : a.val = i.val + 1 := congrArg Fin.val h; omega)
              (fun h => by have hval : b.val = i.val + 1 := congrArg Fin.val h; omega)
              ⟨hτa, hτb, hτ1⟩
        · refine ⟨(Sum.inr (Sum.inr ⟨i.val, by omega⟩), false), by simp, ?_⟩
          simp only [Sum.elim_inr, s2, decide_eq_false_iff_not]
          exact h2
  · rintro ⟨σ, hσ⟩
    have hmem : ∀ c ∈ seqCounterAMT n, c.eval (Sum.elim τ σ) = true :=
      (CNF.eval_eq_true_iff _ _).mp hσ
    have hprop1 : ∀ (a : Fin n) (k : ℕ) (hk : k < n), τ a = true → a.val ≤ k →
        σ (Sum.inl ⟨k, hk⟩) = true := by
      intro a k
      induction k with
      | zero =>
        intro hk hτa hale
        have ha0 : a = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        subst ha0
        have hc := hmem _ (mem_seqCounterAMT_imp1 n ⟨0, hk⟩)
        rw [Clause.eval_eq_true_iff] at hc
        rcases hc with ⟨l, hl, hval⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl <;> simp_all
      | succ k ih =>
        intro hk hτa hale
        by_cases hak : a.val = k + 1
        · have ha' : a = ⟨k + 1, hk⟩ := Fin.ext hak
          subst ha'
          have hc := hmem _ (mem_seqCounterAMT_imp1 n ⟨k + 1, hk⟩)
          rw [Clause.eval_eq_true_iff] at hc
          rcases hc with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all
        · have hs := ih (by omega) hτa (by omega)
          have hc := hmem _ (mem_seqCounterAMT_step1 n k hk)
          rw [Clause.eval_eq_true_iff] at hc
          rcases hc with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all
    have hprop2 : ∀ (a b : Fin n) (k : ℕ) (hk : k < n),
        a.val < b.val → b.val ≤ k → τ a = true → τ b = true →
        σ (Sum.inr ⟨k, hk⟩) = true := by
      intro a b k
      induction k with
      | zero => intro _ hab hble _ _; omega
      | succ k ih =>
        intro hk hab hble hτa hτb
        by_cases hbk : b.val = k + 1
        · have hb' : b = ⟨k + 1, hk⟩ := Fin.ext hbk
          subst hb'
          have hs1 := hprop1 a k (by omega) hτa (by omega)
          have hc := hmem _ (mem_seqCounterAMT_imp2 n k hk)
          rw [Clause.eval_eq_true_iff] at hc
          rcases hc with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> simp_all
        · have hs2 := ih (by omega) hab (by omega) hτa hτb
          have hc := hmem _ (mem_seqCounterAMT_step2 n k hk)
          rw [Clause.eval_eq_true_iff] at hc
          rcases hc with ⟨l, hl, hval⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl <;> simp_all
    have hord : ∀ (u v w : Fin n), u.val < v.val → v.val < w.val →
        ¬(τ u = true ∧ τ v = true ∧ τ w = true) := by
      rintro u v w huv hvw ⟨hu, hv, hw⟩
      have hs2 := hprop2 u v (w.val - 1) (by omega) huv (by omega) hu hv
      have hc := hmem _ (mem_seqCounterAMT_forbid n (w.val - 1) (by omega))
      have hw' : (⟨w.val - 1 + 1, by omega⟩ : Fin n) = w := Fin.ext (by dsimp; omega)
      rw [hw', Clause.eval_eq_true_iff] at hc
      rcases hc with ⟨l, hl, hval⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp_all
    rintro i j k hij hik hjk ⟨hi, hj, hk⟩
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
    have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h1 | h1 <;>
      rcases lt_or_gt_of_ne hik' with h2 | h2 <;>
      rcases lt_or_gt_of_ne hjk' with h3 | h3
    · exact hord i j k h1 h3 ⟨hi, hj, hk⟩
    · exact hord i k j h2 h3 ⟨hi, hk, hj⟩
    · omega
    · exact hord k i j h2 h1 ⟨hk, hi, hj⟩
    · exact hord j i k h1 h2 ⟨hj, hi, hk⟩
    · omega
    · exact hord j k i h3 h2 ⟨hj, hk, hi⟩
    · exact hord k j i h3 h1 ⟨hk, hj, hi⟩

/-- `seqCounterAMT n` is propagation complete. -/
theorem isPropagationComplete_seqCounterAMT (n : ℕ) :
    IsPropagationComplete (atMostTwo n) (seqCounterAMT n) := by
  rw [isPropagationComplete_atMostTwo_iff (encodes_seqCounterAMT n)]
  have hordered : ∀ (a b c : Fin n), a.val < b.val → c ≠ a → c ≠ b →
      UnitForced (addAssumptions (seqCounterAMT n) [(a, true), (b, true)])
        (inlLit (c, false)) := by
    intro a b c hab hca hcb
    set ψ := addAssumptions (seqCounterAMT n) [(a, true), (b, true)]
    have hmem : ∀ cl ∈ seqCounterAMT n, cl ∈ ψ := fun cl hcl => List.mem_append_left _ hcl
    have hxa : UnitForced ψ (Sum.inl a, true) :=
      unitForced_addAssumptions_mem _ List.mem_cons_self
    have hxb : UnitForced ψ (Sum.inl b, true) :=
      unitForced_addAssumptions_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hup1 : ∀ (k : ℕ) (hk : k < n), a.val ≤ k →
        UnitForced ψ (Sum.inr (Sum.inl ⟨k, hk⟩), true) := by
      intro k
      induction k with
      | zero =>
        intro hk hle
        have ha0 : a = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
        exact unitForced_of_binary (l₁ := (Sum.inl ⟨0, hk⟩, true))
          (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMT_imp1 n ⟨0, hk⟩))
          (ha0 ▸ hxa)
      | succ k ih =>
        intro hk hle
        by_cases hak : a.val = k + 1
        · have ha' : a = ⟨k + 1, hk⟩ := Fin.ext hak
          exact unitForced_of_binary (l₁ := (Sum.inl ⟨k + 1, hk⟩, true))
            (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMT_imp1 n ⟨k + 1, hk⟩))
            (ha' ▸ hxa)
        · exact unitForced_of_binary (l₁ := (Sum.inr (Sum.inl ⟨k, Nat.lt_of_succ_lt hk⟩), true))
            (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMT_step1 n k hk))
            (ih (by omega) (by omega))
    have hdown2 : ∀ (k : ℕ) (hk : k < n), k ≤ b.val - 1 →
        UnitForced ψ (Sum.inr (Sum.inr ⟨k, hk⟩), false) := by
      have hforb := hmem _ (mem_seqCounterAMT_forbid n (b.val - 1) (by omega))
      have hb' : (⟨b.val - 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
      rw [hb'] at hforb
      have hbase : UnitForced ψ (Sum.inr (Sum.inr ⟨b.val - 1, by omega⟩), false) :=
        unitForced_of_binary (l₁ := (Sum.inl b, true)) hforb hxb
      intro k hk hle
      have haux : ∀ (d : ℕ) (hd : d ≤ b.val - 1),
          UnitForced ψ (Sum.inr (Sum.inr ⟨b.val - 1 - d, by omega⟩), false) := by
        intro d
        induction d with
        | zero => intro _; simpa using hbase
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hstep := hmem _ (mem_seqCounterAMT_step2 n (b.val - 1 - (d + 1)) (by omega))
          have heq : (⟨b.val - 1 - (d + 1) + 1, by omega⟩ : Fin n) =
              ⟨b.val - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq] at hstep
          exact unitForced_of_binary_left hstep (by simpa [Std.Sat.Literal.negate] using hprev)
      have h := haux (b.val - 1 - k) (by omega)
      have heq : (⟨b.val - 1 - (b.val - 1 - k), by omega⟩ : Fin n) = ⟨k, hk⟩ :=
        Fin.ext (by dsimp; omega)
      rwa [heq] at h
    rcases lt_or_gt_of_ne (fun h => hcb (Fin.ext h)) with hcb_lt | hbc_lt
    · -- `c < b`: either `a < c < b` or `c < a < b`.
      rcases lt_or_gt_of_ne (fun h => hca (Fin.ext h)) with hca_lt | hac_lt
      · -- `c < a < b`: use `¬s₂ a` and `x_a` to get `¬s₁ (a - 1)`, propagate down to `¬s₁ c`,
        -- then derive `¬x_c`.
        have ha_pos : 0 < a.val := by omega
        have hns2a : UnitForced ψ (Sum.inr (Sum.inr a), false) :=
          hdown2 a.val a.isLt (by omega)
        have himp2 := hmem _ (mem_seqCounterAMT_imp2 n (a.val - 1) (by omega))
        have ha' : (⟨a.val - 1 + 1, by omega⟩ : Fin n) = a := Fin.ext (by dsimp; omega)
        rw [ha'] at himp2
        have hns1a : UnitForced ψ (Sum.inr (Sum.inl ⟨a.val - 1, by omega⟩), false) := by
          refine UnitForced.of_clause himp2 (by simp) fun m hm hne => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · simpa [Std.Sat.Literal.negate] using hxa
          · exact absurd rfl hne
          · simpa [Std.Sat.Literal.negate] using hns2a
        have hdown1 : ∀ (d : ℕ) (hd : d ≤ a.val - 1),
            UnitForced ψ (Sum.inr (Sum.inl ⟨a.val - 1 - d, by omega⟩), false) := by
          intro d
          induction d with
          | zero => intro _; simpa using hns1a
          | succ d ih =>
            intro hd
            have hprev := ih (by omega)
            have hstep := hmem _ (mem_seqCounterAMT_step1 n (a.val - 1 - (d + 1)) (by omega))
            have heq : (⟨a.val - 1 - (d + 1) + 1, by omega⟩ : Fin n) =
                ⟨a.val - 1 - d, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [heq] at hstep
            exact unitForced_of_binary_left hstep (by simpa [Std.Sat.Literal.negate] using hprev)
        have hns1c : UnitForced ψ (Sum.inr (Sum.inl c), false) := by
          have h := hdown1 (a.val - 1 - c.val) (by omega)
          have heq : (⟨a.val - 1 - (a.val - 1 - c.val), by omega⟩ : Fin n) = c :=
            Fin.ext (by dsimp; omega)
          rwa [heq] at h
        exact unitForced_of_binary_left (hmem _ (mem_seqCounterAMT_imp1 n c))
          (by simpa [Std.Sat.Literal.negate] using hns1c)
      · -- `a < c < b`: we have `s₁ (c - 1)` and `¬s₂ c`, so ternary clause forces `¬x_c`.
        have hs1 := hup1 (c.val - 1) (by omega) (by omega)
        have hns2 := hdown2 c.val c.isLt (by omega)
        have himp2 := hmem _ (mem_seqCounterAMT_imp2 n (c.val - 1) (by omega))
        have hc' : (⟨c.val - 1 + 1, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
        rw [hc'] at himp2
        refine UnitForced.of_clause himp2 List.mem_cons_self fun m hm hne => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact absurd rfl hne
        · simpa [Std.Sat.Literal.negate] using hs1
        · simpa [Std.Sat.Literal.negate] using hns2
    · -- `a < b < c`: derive `s₂ b`, propagate upward to `s₂ (c - 1)`, then derive `¬x_c`.
      have hs1b : UnitForced ψ (Sum.inr (Sum.inl ⟨b.val - 1, by omega⟩), true) :=
        hup1 (b.val - 1) (by omega) (by omega)
      have himp2 := hmem _ (mem_seqCounterAMT_imp2 n (b.val - 1) (by omega))
      have hb' : (⟨b.val - 1 + 1, by omega⟩ : Fin n) = b := Fin.ext (by dsimp; omega)
      rw [hb'] at himp2
      have hs2b : UnitForced ψ (Sum.inr (Sum.inr b), true) :=
        unitForced_of_ternary (l₁ := (Sum.inl b, true))
          (l₂ := (Sum.inr (Sum.inl ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩), true))
          (by simpa [Std.Sat.Literal.negate] using himp2) hxb hs1b
      have hup2 : ∀ (k : ℕ) (hk : k < n), b.val ≤ k →
          UnitForced ψ (Sum.inr (Sum.inr ⟨k, hk⟩), true) := by
        intro k
        induction k with
        | zero => intro hk hle; omega
        | succ k ih =>
          intro hk hle
          by_cases hbk : b.val = k + 1
          · have hb'' : b = ⟨k + 1, hk⟩ := Fin.ext hbk
            exact hb'' ▸ hs2b
          · exact unitForced_of_binary (l₁ := (Sum.inr (Sum.inr ⟨k, Nat.lt_of_succ_lt hk⟩), true))
              (by simpa [Std.Sat.Literal.negate] using hmem _ (mem_seqCounterAMT_step2 n k hk))
              (ih (by omega) (by omega))
      have hs2c := hup2 (c.val - 1) (by omega) (by omega)
      have hforb := hmem _ (mem_seqCounterAMT_forbid n (c.val - 1) (by omega))
      have hc' : (⟨c.val - 1 + 1, by omega⟩ : Fin n) = c := Fin.ext (by dsimp; omega)
      rw [hc'] at hforb
      exact unitForced_of_binary_left hforb (by simpa [Std.Sat.Literal.negate] using hs2c)
  intro i j k hij hik hjk
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
  · exact hordered i j k hlt (Ne.symm hik) (Ne.symm hjk)
  · refine (hordered j i k hlt (Ne.symm hjk) (Ne.symm hik)).mono fun c hc => ?_
    rcases List.mem_append.mp hc with hφ | hu
    · exact List.mem_append_left _ hφ
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact List.mem_append_right _ (by simp)
      · exact List.mem_append_right _ (by simp)

/-! ### Parallel Counter for `AtMost_k` (Uniform Linear Size `≤ 16n` Clauses, `≤ 3n` Aux Vars) -/

private def halfAdderCNF {V : Type*} (a b s c : V) : CNF V :=
  [ [(a, false), (b, false), (s, false)],
    [(a, true), (b, true), (s, false)],
    [(a, false), (b, true), (s, true)],
    [(a, true), (b, false), (s, true)],
    [(a, false), (b, false), (c, true)],
    [(a, true), (c, false)],
    [(b, true), (c, false)] ]

private theorem eval_halfAdderCNF_iff {V : Type*} (σ : V → Bool) (a b s c : V) :
    (halfAdderCNF a b s c).eval σ = true ↔
      σ s = (σ a ^^ σ b) ∧ σ c = (σ a && σ b) := by
  simp only [halfAdderCNF, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  cases σ a <;> cases σ b <;> cases σ s <;> cases σ c <;> decide

private theorem toNat_halfAdder (a b : Bool) :
    a.toNat + b.toNat = (a ^^ b).toNat + 2 * (a && b).toNat := by
  cases a <;> cases b <;> decide

private def fullAdderCNF {V : Type*} (a b cIn s cOut : V) : CNF V :=
  [ [(a, false), (b, false), (cIn, false), (s, true)],
    [(a, false), (b, false), (cIn, true), (s, false)],
    [(a, false), (b, true), (cIn, false), (s, false)],
    [(a, false), (b, true), (cIn, true), (s, true)],
    [(a, true), (b, false), (cIn, false), (s, false)],
    [(a, true), (b, false), (cIn, true), (s, true)],
    [(a, true), (b, true), (cIn, false), (s, true)],
    [(a, true), (b, true), (cIn, true), (s, false)],
    [(a, false), (b, false), (cOut, true)],
    [(a, false), (cIn, false), (cOut, true)],
    [(b, false), (cIn, false), (cOut, true)],
    [(a, true), (b, true), (cOut, false)],
    [(a, true), (cIn, true), (cOut, false)],
    [(b, true), (cIn, true), (cOut, false)] ]

private theorem eval_fullAdderCNF_iff {V : Type*} (σ : V → Bool) (a b cIn s cOut : V) :
    (fullAdderCNF a b cIn s cOut).eval σ = true ↔
      σ s = ((σ a ^^ σ b) ^^ σ cIn) ∧
      σ cOut = ((σ a && σ b) || (σ a && σ cIn) || (σ b && σ cIn)) := by
  simp only [fullAdderCNF, CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
    Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  cases σ a <;> cases σ b <;> cases σ cIn <;> cases σ s <;> cases σ cOut <;> decide

private theorem toNat_fullAdder (a b c : Bool) :
    a.toNat + b.toNat + c.toNat =
      ((a ^^ b) ^^ c).toNat + 2 * ((a && b) || (a && c) || (b && c)).toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Auxiliary variable bound predicate on `X ⊕ ℕ`. -/
private def VarLt {X : Type*} (bound : ℕ) : X ⊕ ℕ → Prop
  | Sum.inl _ => True
  | Sum.inr a => a < bound

private theorem VarLt.mono {X : Type*} {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {v : X ⊕ ℕ}
    (hv : VarLt b₁ v) : VarLt b₂ v := by
  cases v with
  | inl _ => trivial
  | inr a => exact lt_of_lt_of_le hv h

/-- Result of reducing a single weight level of bits into one parity bit and carries. -/
private structure LevelRes (X : Type*) where
  outBit : Option (X ⊕ ℕ)
  carries : List (X ⊕ ℕ)
  nxt : ℕ
  clauses : CNF (X ⊕ ℕ)

private def reduceLevel {X : Type*} : List (X ⊕ ℕ) → ℕ → LevelRes X
  | [], nxt => ⟨none, [], nxt, []⟩
  | [a], nxt => ⟨some a, [], nxt, []⟩
  | [a, b], nxt =>
    let s : X ⊕ ℕ := Sum.inr nxt
    let c : X ⊕ ℕ := Sum.inr (nxt + 1)
    ⟨some s, [c], nxt + 2, halfAdderCNF a b s c⟩
  | a :: b :: c :: rest, nxt =>
    let s : X ⊕ ℕ := Sum.inr nxt
    let cOut : X ⊕ ℕ := Sum.inr (nxt + 1)
    let r := reduceLevel (s :: rest) (nxt + 2)
    ⟨r.outBit, cOut :: r.carries, r.nxt, fullAdderCNF a b c s cOut ++ r.clauses⟩
termination_by bits _ => bits.length

private def bitSum {V : Type*} (σ : V → Bool) (bits : List V) : ℕ :=
  (bits.map fun v => (σ v).toNat).sum

private theorem reduceLevel_spec {X : Type*} (bits : List (X ⊕ ℕ)) (nxt : ℕ)
    (hbits : ∀ v ∈ bits, VarLt nxt v) :
    let r := reduceLevel bits nxt
    r.carries.length = bits.length / 2 ∧
    r.nxt = nxt + 2 * (bits.length / 2) ∧
    r.clauses.length ≤ 14 * (bits.length / 2) ∧
    (bits ≠ [] → r.outBit.isSome) ∧
    (∀ v ∈ r.outBit, VarLt r.nxt v) ∧
    (∀ v ∈ r.carries, VarLt r.nxt v) ∧
    (∀ v ∈ r.clauses.vars, VarLt r.nxt v) ∧
    (∀ σ : X ⊕ ℕ → Bool, r.clauses.eval σ = true →
      bitSum σ bits = (r.outBit.map fun v => (σ v).toNat).getD 0 + 2 * bitSum σ r.carries) ∧
    (∀ σ : X ⊕ ℕ → Bool, ∃ σ' : X ⊕ ℕ → Bool,
      (∀ v, VarLt nxt v → σ' v = σ v) ∧ r.clauses.eval σ' = true) := by
  classical
  induction hn : bits.length using Nat.strong_induction_on generalizing bits nxt with
  | ind len ih =>
    rcases bits with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · subst hn
      have hdef : reduceLevel ([] : List (X ⊕ ℕ)) nxt = ⟨none, [], nxt, []⟩ := by rw [reduceLevel]
      rw [hdef]
      exact ⟨by simp, by simp, Nat.zero_le _, by simp, by simp, by simp, by simp [CNF.vars],
        by simp [bitSum], fun σ => ⟨σ, fun _ _ => rfl, rfl⟩⟩
    · subst hn
      have hdef : reduceLevel [a] nxt = ⟨some a, [], nxt, []⟩ := by rw [reduceLevel]
      rw [hdef]
      refine ⟨by simp, by simp, Nat.zero_le _, by simp, ?_, by simp, by simp [CNF.vars],
        by simp [bitSum], fun σ => ⟨σ, fun _ _ => rfl, rfl⟩⟩
      intro v hv
      simp only [Option.mem_def, Option.some.injEq] at hv
      exact hv ▸ hbits a List.mem_cons_self
    · subst hn
      have hdef : reduceLevel [a, b] nxt =
          ⟨some (Sum.inr nxt), [Sum.inr (nxt + 1)], nxt + 2,
            halfAdderCNF a b (Sum.inr nxt) (Sum.inr (nxt + 1))⟩ := by rw [reduceLevel]
      rw [hdef]
      have ha : VarLt nxt a := hbits a (by simp)
      have hb : VarLt nxt b := hbits b (by simp)
      have hvars : ∀ v ∈ (halfAdderCNF a b (Sum.inr nxt) (Sum.inr (nxt + 1))).vars,
          VarLt (nxt + 2) v := by
        intro v hv
        rw [CNF.mem_vars] at hv
        obtain ⟨cl, hcl, pol, hmem⟩ := hv
        simp only [halfAdderCNF, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem <;>
          rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        all_goals first
          | exact ha.mono (by omega)
          | exact hb.mono (by omega)
          | exact (by simp only [VarLt]; omega)
      refine ⟨by simp, by simp, by simp [halfAdderCNF], by simp, ?_, ?_, hvars, ?_, ?_⟩
      · intro v hv
        simp only [Option.mem_def, Option.some.injEq] at hv
        subst hv; simp only [VarLt]; omega
      · intro v hv
        simp only [List.mem_singleton] at hv
        subst hv; simp only [VarLt]; omega
      · intro σ hσ
        obtain ⟨hs, hc⟩ := (eval_halfAdderCNF_iff σ a b _ _).mp hσ
        simp only [bitSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, Option.map_some, Option.getD_some, hs, hc]
        exact toNat_halfAdder (σ a) (σ b)
      · intro σ
        let σ' : X ⊕ ℕ → Bool :=
          Function.update (Function.update σ (Sum.inr nxt) (σ a ^^ σ b))
            (Sum.inr (nxt + 1)) (σ a && σ b)
        have hne_a : a ≠ Sum.inr nxt ∧ a ≠ Sum.inr (nxt + 1) := by
          cases a with
          | inl _ => simp
          | inr k => simp only [VarLt] at ha; constructor <;> intro h <;> cases h <;> omega
        have hne_b : b ≠ Sum.inr nxt ∧ b ≠ Sum.inr (nxt + 1) := by
          cases b with
          | inl _ => simp
          | inr k => simp only [VarLt] at hb; constructor <;> intro h <;> cases h <;> omega
        refine ⟨σ', fun v hv => ?_, ?_⟩
        · have hv1 : v ≠ Sum.inr nxt := by
            cases v with | inl _ => simp | inr k => simp only [VarLt] at hv; intro h; cases h; omega
          have hv2 : v ≠ Sum.inr (nxt + 1) := by
            cases v with | inl _ => simp | inr k => simp only [VarLt] at hv; intro h; cases h; omega
          simp [σ', hv1, hv2]
        · rw [eval_halfAdderCNF_iff]
          simp [σ', hne_a.1, hne_a.2, hne_b.1, hne_b.2]
    · have ha : VarLt nxt a := hbits a (by simp)
      have hb : VarLt nxt b := hbits b (by simp)
      have hc : VarLt nxt c := hbits c (by simp)
      have hrest : ∀ v ∈ Sum.inr nxt :: rest, VarLt (nxt + 2) v := by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | hvr
        · simp only [VarLt]; omega
        · exact (hbits v (by simp [hvr])).mono (by omega)
      have hrec := ih (rest.length + 1) (by simp at hn; omega) (Sum.inr nxt :: rest) (nxt + 2)
        hrest rfl
      set r := reduceLevel (Sum.inr nxt :: rest) (nxt + 2)
      have hdef : reduceLevel (a :: b :: c :: rest) nxt =
          ⟨r.outBit, Sum.inr (nxt + 1) :: r.carries, r.nxt,
            fullAdderCNF a b c (Sum.inr nxt) (Sum.inr (nxt + 1)) ++ r.clauses⟩ := by
        rw [reduceLevel]
      rw [hdef]
      obtain ⟨hcar, hnxt, hcl, hsome, hout, hcv, hvars_r, hsound, hcomp⟩ := hrec
      have hfa_vars : ∀ v ∈ (fullAdderCNF a b c (Sum.inr nxt) (Sum.inr (nxt + 1))).vars,
          VarLt r.nxt v := by
        intro v hv
        rw [CNF.mem_vars] at hv
        obtain ⟨cl, hcl', pol, hmem⟩ := hv
        simp only [fullAdderCNF, List.mem_cons, List.not_mem_nil, or_false] at hcl'
        rcases hcl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem <;>
          rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        all_goals first
          | exact ha.mono (by omega)
          | exact hb.mono (by omega)
          | exact hc.mono (by omega)
          | exact (by simp only [VarLt]; omega)
      refine ⟨?_, ?_, ?_, ?_, hout, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons, hcar]
        simp only [List.length_cons] at hn
        omega
      · simp only [hnxt, List.length_cons] at hn ⊢
        omega
      · simp only [List.length_append, List.length_cons] at hn hcl ⊢
        have hflen : (fullAdderCNF a b c (Sum.inr nxt) (Sum.inr (nxt + 1))).length = 14 := rfl
        rw [hflen]
        omega
      · intro _
        exact hsome (List.cons_ne_nil _ _)
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvr
        · simp only [VarLt]; omega
        · exact hcv v hvr
      · intro v hv
        simp only [CNF.vars, List.flatten_append, List.map_append, List.mem_append] at hv
        rcases hv with h1 | h2
        · exact hfa_vars v h1
        · exact hvars_r v h2
      · intro σ hσ
        simp only [CNF.eval_append, Bool.and_eq_true] at hσ
        obtain ⟨hs, hco⟩ := (eval_fullAdderCNF_iff σ a b c _ _).mp hσ.1
        have hsr := hsound σ hσ.2
        simp only [bitSum, List.map_cons, List.sum_cons] at hsr ⊢
        have hadd := toNat_fullAdder (σ a) (σ b) (σ c)
        rw [← hs, ← hco] at hadd
        omega
      · intro σ
        let sVal : Bool := (σ a ^^ σ b) ^^ σ c
        let cVal : Bool := (σ a && σ b) || (σ a && σ c) || (σ b && σ c)
        let σ₁ : X ⊕ ℕ → Bool :=
          Function.update (Function.update σ (Sum.inr nxt) sVal) (Sum.inr (nxt + 1)) cVal
        obtain ⟨σ₂, hagree₂, hsat₂⟩ := hcomp σ₁
        have hne_lt : ∀ v : X ⊕ ℕ, VarLt nxt v → v ≠ Sum.inr nxt ∧ v ≠ Sum.inr (nxt + 1) := by
          intro v hv
          cases v with
          | inl _ => simp
          | inr k => simp only [VarLt] at hv; constructor <;> intro h <;> cases h <;> omega
        refine ⟨σ₂, fun v hv => ?_, ?_⟩
        · rw [hagree₂ v (hv.mono (by omega))]
          have hne := hne_lt v hv
          simp [σ₁, hne.1, hne.2]
        · simp only [CNF.eval_append, Bool.and_eq_true]
          refine ⟨?_, hsat₂⟩
          rw [eval_fullAdderCNF_iff]
          have hσ₂a : σ₂ a = σ a := by
            rw [hagree₂ a (ha.mono (by omega))]; simp [σ₁, (hne_lt a ha).1, (hne_lt a ha).2]
          have hσ₂b : σ₂ b = σ b := by
            rw [hagree₂ b (hb.mono (by omega))]; simp [σ₁, (hne_lt b hb).1, (hne_lt b hb).2]
          have hσ₂c : σ₂ c = σ c := by
            rw [hagree₂ c (hc.mono (by omega))]; simp [σ₁, (hne_lt c hc).1, (hne_lt c hc).2]
          have hσ₂s : σ₂ (Sum.inr nxt) = sVal := by
            rw [hagree₂ (Sum.inr nxt) (by simp only [VarLt]; omega)]
            simp [σ₁]
          have hσ₂co : σ₂ (Sum.inr (nxt + 1)) = cVal := by
            rw [hagree₂ (Sum.inr (nxt + 1)) (by simp only [VarLt]; omega)]
            simp [σ₁]
          simp [hσ₂a, hσ₂b, hσ₂c, hσ₂s, hσ₂co, sVal, cVal]

/-- Binary value of a little-endian list of bit variables under `σ`. -/
private def evalBits {V : Type*} (σ : V → Bool) : List V → ℕ
  | [] => 0
  | d :: ds => (σ d).toNat + 2 * evalBits σ ds

private structure AdderTreeRes (X : Type*) where
  digits : List (X ⊕ ℕ)
  nxt : ℕ
  clauses : CNF (X ⊕ ℕ)

private def buildAdderTree {X : Type*} : ℕ → List (X ⊕ ℕ) → ℕ → AdderTreeRes X
  | _, [], nxt => ⟨[], nxt, []⟩
  | _, [a], nxt => ⟨[a], nxt, []⟩
  | 0, _, nxt => ⟨[], nxt, []⟩
  | fuel + 1, a :: b :: rest, nxt =>
    let r := reduceLevel (a :: b :: rest) nxt
    let recRes := buildAdderTree fuel r.carries r.nxt
    match r.outBit with
    | some d => ⟨d :: recRes.digits, recRes.nxt, r.clauses ++ recRes.clauses⟩
    | none => ⟨recRes.digits, recRes.nxt, r.clauses ++ recRes.clauses⟩

private theorem buildAdderTree_spec {X : Type*} (fuel : ℕ) (bits : List (X ⊕ ℕ))
    (nxt : ℕ) (hfuel : bits.length ≤ fuel) (hbits : ∀ v ∈ bits, VarLt nxt v) :
    let res := buildAdderTree fuel bits nxt
    res.digits.length ≤ bits.length ∧
    res.nxt ≤ nxt + 2 * bits.length ∧
    nxt ≤ res.nxt ∧
    res.clauses.length ≤ 14 * bits.length ∧
    (∀ v ∈ res.digits, VarLt res.nxt v) ∧
    (∀ v ∈ res.clauses.vars, VarLt res.nxt v) ∧
    (∀ σ : X ⊕ ℕ → Bool, res.clauses.eval σ = true → bitSum σ bits = evalBits σ res.digits) ∧
    (∀ σ : X ⊕ ℕ → Bool, ∃ σ' : X ⊕ ℕ → Bool,
      (∀ v, VarLt nxt v → σ' v = σ v) ∧ res.clauses.eval σ' = true) := by
  induction fuel generalizing bits nxt with
  | zero =>
    obtain rfl : bits = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
    refine ⟨by simp [buildAdderTree], by simp [buildAdderTree], by simp [buildAdderTree],
      by simp [buildAdderTree], by simp [buildAdderTree], by simp [buildAdderTree, CNF.vars],
      by simp [buildAdderTree, bitSum, evalBits], fun σ => ⟨σ, fun _ _ => rfl, rfl⟩⟩
  | succ fuel ih =>
    rcases bits with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · refine ⟨by simp [buildAdderTree], by simp [buildAdderTree], by simp [buildAdderTree],
        by simp [buildAdderTree], by simp [buildAdderTree], by simp [buildAdderTree, CNF.vars],
        by simp [buildAdderTree, bitSum, evalBits], fun σ => ⟨σ, fun _ _ => rfl, rfl⟩⟩
    · refine ⟨by simp [buildAdderTree], by simp [buildAdderTree], by simp [buildAdderTree],
        by simp [buildAdderTree], ?_, by simp [buildAdderTree, CNF.vars],
        by simp [buildAdderTree, bitSum, evalBits], fun σ => ⟨σ, fun _ _ => rfl, rfl⟩⟩
      intro v hv
      simp only [buildAdderTree, List.mem_singleton] at hv
      exact hv ▸ hbits a List.mem_cons_self
    · have hlev := reduceLevel_spec (a :: b :: rest) nxt hbits
      set r := reduceLevel (a :: b :: rest) nxt
      obtain ⟨hcar, hnxt, hcl, hsome, hout, hcv, hvars_r, hsound_r, hcomp_r⟩ := hlev
      have hsome' : r.outBit.isSome := hsome (List.cons_ne_nil _ _)
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome'
      have hlen_car : r.carries.length ≤ fuel := by
        rw [hcar]; simp only [List.length_cons] at hfuel ⊢; omega
      have hrec := ih r.carries r.nxt hlen_car hcv
      set recRes := buildAdderTree fuel r.carries r.nxt
      obtain ⟨hdig_len, hrec_nxt, hrec_ge, hrec_cl, hdig_v, hrec_vars, hrec_sound, hrec_comp⟩ :=
        hrec
      have hres_eq : buildAdderTree (fuel + 1) (a :: b :: rest) nxt =
          ⟨d :: recRes.digits, recRes.nxt, r.clauses ++ recRes.clauses⟩ := by
        simp [buildAdderTree, r, recRes, hd]
      rw [hres_eq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hcar hdig_len ⊢; omega
      · simp only [List.length_cons] at hcar hnxt hrec_nxt ⊢; omega
      · dsimp only; omega
      · simp only [List.length_append, List.length_cons] at hcar hcl hrec_cl ⊢; omega
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hvr
        · exact (hout v (by simp [hd])).mono hrec_ge
        · exact hdig_v v hvr
      · intro v hv
        simp only [CNF.vars, List.flatten_append, List.map_append, List.mem_append] at hv
        rcases hv with h1 | h2
        · exact (hvars_r v h1).mono hrec_ge
        · exact hrec_vars v h2
      · intro σ hσ
        simp only [CNF.eval_append, Bool.and_eq_true] at hσ
        have hs1 := hsound_r σ hσ.1
        rw [hd, Option.map_some, Option.getD_some] at hs1
        have hs2 := hrec_sound σ hσ.2
        simp only [evalBits]
        omega
      · intro σ
        obtain ⟨σ₁, hagree₁, hsat₁⟩ := hcomp_r σ
        obtain ⟨σ₂, hagree₂, hsat₂⟩ := hrec_comp σ₁
        refine ⟨σ₂, fun v hv => ?_, ?_⟩
        · rw [hagree₂ v (hv.mono (by omega)), hagree₁ v hv]
        · simp only [CNF.eval_append, Bool.and_eq_true]
          refine ⟨?_, hsat₂⟩
          rw [CNF.eval_congr (τ := σ₁) fun v hv => hagree₂ v (hvars_r v hv)]
          exact hsat₁

/-- Result of emitting a binary comparator enforcing `evalBits σ digits ≤ k` (and `ltOut → < k`). -/
private structure CmpRes (X : Type*) where
  nxt : ℕ
  clauses : CNF (X ⊕ ℕ)

private def cmpLeCNF {X : Type*} : List (X ⊕ ℕ) → ℕ → Option (X ⊕ ℕ) → ℕ → CmpRes X
  | [], k, ltOut, nxt =>
    match ltOut with
    | some w => if k = 0 then ⟨nxt, [[(w, false)]]⟩ else ⟨nxt, []⟩
    | none => ⟨nxt, []⟩
  | d :: ds, k, ltOut, nxt =>
    let u : X ⊕ ℕ := Sum.inr nxt
    let recRes := cmpLeCNF ds (k / 2) (some u) (nxt + 1)
    let localClauses : CNF (X ⊕ ℕ) :=
      if k % 2 = 0 then
        [(d, false), (u, true)] ::
          match ltOut with
          | some w => [[(w, false), (u, true)]]
          | none => []
      else
        match ltOut with
        | some w => [[(w, false), (u, true), (d, false)]]
        | none => []
    ⟨recRes.nxt, localClauses ++ recRes.clauses⟩

private theorem cmpLeCNF_spec {X : Type*} (digits : List (X ⊕ ℕ)) (k : ℕ)
    (ltOut : Option (X ⊕ ℕ)) (nxt : ℕ)
    (hdig : ∀ v ∈ digits, VarLt nxt v) (hlt : ∀ v ∈ ltOut, VarLt nxt v) :
    let res := cmpLeCNF digits k ltOut nxt
    res.nxt = nxt + digits.length ∧
    res.clauses.length ≤ 2 * digits.length + (if ltOut.isSome then 1 else 0) ∧
    (∀ v ∈ res.clauses.vars, VarLt res.nxt v) ∧
    (∀ σ : X ⊕ ℕ → Bool, res.clauses.eval σ = true →
      evalBits σ digits ≤ k ∧ (∀ w ∈ ltOut, σ w = true → evalBits σ digits < k)) ∧
    (∀ σ : X ⊕ ℕ → Bool, evalBits σ digits ≤ k →
      (∀ w ∈ ltOut, σ w = true → evalBits σ digits < k) →
      ∃ σ' : X ⊕ ℕ → Bool,
        (∀ v, VarLt nxt v → σ' v = σ v) ∧ res.clauses.eval σ' = true) := by
  classical
  induction digits generalizing k ltOut nxt with
  | nil =>
    cases ltOut with
    | none =>
      refine ⟨by simp [cmpLeCNF], by simp [cmpLeCNF], by simp [cmpLeCNF, CNF.vars],
        fun σ _ => ⟨Nat.zero_le k, by simp⟩, fun σ _ _ => ⟨σ, fun _ _ => rfl, rfl⟩⟩
    | some w =>
      by_cases hk : k = 0
      · subst hk
        refine ⟨by simp [cmpLeCNF], by simp [cmpLeCNF], ?_, ?_, ?_⟩
        · intro v hv
          simp only [cmpLeCNF, ↓reduceIte, CNF.vars, List.flatten_cons, List.flatten_nil,
            List.append_nil, List.map_cons, List.map_nil, List.mem_singleton] at hv
          subst hv
          exact hlt v (by simp)
        · intro σ hσ
          refine ⟨le_rfl, fun w' hw' hσw' => ?_⟩
          simp only [Option.mem_def, Option.some.injEq] at hw'
          subst hw'
          simp [cmpLeCNF, Clause.eval, Literal.eval, hσw'] at hσ
        · intro σ _ hltσ
          refine ⟨σ, fun _ _ => rfl, ?_⟩
          have hwf : σ w = false := by
            cases h : σ w
            · rfl
            · exact absurd (hltσ w rfl h) (Nat.not_lt_zero _)
          simp [cmpLeCNF, Clause.eval, Literal.eval, hwf]
      · refine ⟨by simp [cmpLeCNF, hk], by simp [cmpLeCNF, hk],
          by simp [cmpLeCNF, hk, CNF.vars], ?_,
          fun σ _ _ => ⟨σ, fun _ _ => rfl, by simp [cmpLeCNF, hk]⟩⟩
        intro σ _
        exact ⟨Nat.zero_le k, fun _ _ _ => Nat.pos_of_ne_zero hk⟩
  | cons d ds ih =>
    have hd : VarLt nxt d := hdig d List.mem_cons_self
    have hds : ∀ v ∈ ds, VarLt (nxt + 1) v := fun v hv =>
      (hdig v (List.mem_cons_of_mem _ hv)).mono (by omega)
    have hu : ∀ v ∈ (some (Sum.inr nxt) : Option (X ⊕ ℕ)), VarLt (nxt + 1) v := by
      intro v hv
      simp only [Option.mem_def, Option.some.injEq] at hv
      subst hv; simp only [VarLt]; omega
    have hrec := ih (k / 2) (some (Sum.inr nxt)) (nxt + 1) hds hu
    set recRes := cmpLeCNF ds (k / 2) (some (Sum.inr nxt)) (nxt + 1)
    let localClauses : CNF (X ⊕ ℕ) :=
      if k % 2 = 0 then
        [(d, false), (Sum.inr nxt, true)] ::
          match ltOut with
          | some w => [[(w, false), (Sum.inr nxt, true)]]
          | none => []
      else
        match ltOut with
        | some w => [[(w, false), (Sum.inr nxt, true), (d, false)]]
        | none => []
    have hdef : cmpLeCNF (d :: ds) k ltOut nxt =
        ⟨recRes.nxt, localClauses ++ recRes.clauses⟩ := by
      cases ltOut <;> simp only [cmpLeCNF, recRes, localClauses]
    rw [hdef]
    obtain ⟨hnxt_r, hcl_r, hvars_r, hsound_r, hcomp_r⟩ := hrec
    have hnxt_eq : recRes.nxt = nxt + (d :: ds).length := by
      simp only [List.length_cons]; omega
    have hloc_le : localClauses.length ≤ 1 + (if ltOut.isSome then 1 else 0) := by
      cases ltOut <;> by_cases hmod : k % 2 = 0 <;> simp [localClauses, hmod]
    have hcl_le : (localClauses ++ recRes.clauses).length ≤
        2 * (d :: ds).length + (if ltOut.isSome then 1 else 0) := by
      simp only [List.length_append, List.length_cons]
      simp only [Option.isSome_some, ↓reduceIte] at hcl_r
      omega
    have hvars_all : ∀ v ∈ (localClauses ++ recRes.clauses).vars, VarLt recRes.nxt v := by
      intro v hv
      rw [hnxt_eq]
      simp only [CNF.vars, List.flatten_append, List.map_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · change v ∈ localClauses.vars at h1
        rw [CNF.mem_vars] at h1
        obtain ⟨cl, hcl', pol, hmem⟩ := h1
        by_cases hmod : k % 2 = 0
        · simp only [localClauses, hmod, ↓reduceIte] at hcl'
          cases ltOut with
          | none =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
            subst hcl'
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hd.mono (by omega)
            · simp only [VarLt, List.length_cons]; omega
          | some w =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl'
            rcases hcl' with rfl | rfl <;>
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem <;>
              rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact hd.mono (by omega)
            · simp only [VarLt, List.length_cons]; omega
            · exact (hlt v rfl).mono (by omega)
            · simp only [VarLt, List.length_cons]; omega
        · simp only [localClauses, hmod, ↓reduceIte] at hcl'
          cases ltOut with
          | none => simp at hcl'
          | some w =>
            simp only [List.mem_singleton] at hcl'
            subst hcl'
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact (hlt v rfl).mono (by omega)
            · simp only [VarLt, List.length_cons]; omega
            · exact hd.mono (by omega)
      · exact (hvars_r v h2).mono (by omega)
    refine ⟨hnxt_eq, hcl_le, hvars_all, ?_, ?_⟩
    · intro σ hσ
      simp only [CNF.eval_append, Bool.and_eq_true] at hσ
      obtain ⟨hds_le, hds_lt⟩ := hsound_r σ hσ.2
      have hds_lt' : σ (Sum.inr nxt) = true → evalBits σ ds < k / 2 := hds_lt _ rfl
      by_cases hmod : k % 2 = 0
      · have hlocal : (localClauses).eval σ = true := hσ.1
        simp only [localClauses, hmod, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true] at hlocal
        have hd_imp : σ d = true → σ (Sum.inr nxt) = true := by
          intro hdt
          have h1 := hlocal.1
          simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
            Bool.or_eq_true, beq_iff_eq, hdt] at h1
          simpa using h1
        constructor
        · simp only [evalBits]
          cases hdt : σ d with
          | false => simp only [Bool.toNat_false]; omega
          | true =>
            have hlt_u := hds_lt' (hd_imp hdt)
            simp only [Bool.toNat_true]; omega
        · intro w hw hσw
          cases ltOut with
          | none => simp at hw
          | some w₀ =>
            simp only [Option.mem_def, Option.some.injEq] at hw
            subst hw
            have h2 := hlocal.2
            simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
              Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
              hσw] at h2
            have hu_true : σ (Sum.inr nxt) = true := by simpa using h2
            have hlt_u := hds_lt' hu_true
            simp only [evalBits]
            have : (σ d).toNat ≤ 1 := by cases σ d <;> decide
            omega
      · constructor
        · simp only [evalBits]
          have : (σ d).toNat ≤ 1 := by cases σ d <;> decide
          omega
        · intro w hw hσw
          cases ltOut with
          | none => simp at hw
          | some w₀ =>
            simp only [Option.mem_def, Option.some.injEq] at hw
            subst hw
            have h1 := hσ.1
            simp only [localClauses, hmod, ↓reduceIte, CNF.eval_cons, CNF.eval_nil, Bool.and_true,
              Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true,
              beq_iff_eq, hσw] at h1
            simp only [evalBits]
            rcases h1 with hfalse | hu_true | hdf
            · simp at hfalse
            · have hlt_u := hds_lt' hu_true
              have : (σ d).toNat ≤ 1 := by cases σ d <;> decide
              omega
            · simp only [hdf, Bool.toNat_false]; omega
    · intro σ hle hlt_σ
      have hds_le : evalBits σ ds ≤ k / 2 := by
        simp only [evalBits] at hle; omega
      let σ₁ : X ⊕ ℕ → Bool := Function.update σ (Sum.inr nxt) (decide (evalBits σ ds < k / 2))
      have hne_lt : ∀ v : X ⊕ ℕ, VarLt nxt v → v ≠ Sum.inr nxt := fun v hv => by
        cases v with
        | inl _ => simp
        | inr m => simp only [VarLt] at hv; intro h; cases h; omega
      have hσ₁_eval : ∀ l : List (X ⊕ ℕ), (∀ v ∈ l, VarLt nxt v) →
          evalBits σ₁ l = evalBits σ l := by
        intro l hl
        induction l with
        | nil => rfl
        | cons x xs ihx =>
          simp only [evalBits, σ₁, Function.update_of_ne (hne_lt x (hl x List.mem_cons_self)),
            ihx (fun v hv => hl v (List.mem_cons_of_mem _ hv))]
      have hds_eq : evalBits σ₁ ds = evalBits σ ds :=
        hσ₁_eval ds fun v hv => hdig v (List.mem_cons_of_mem _ hv)
      obtain ⟨σ₂, hagree₂, hsat₂⟩ := hcomp_r σ₁ (hds_eq ▸ hds_le) fun w hw hσw => by
        simp only [Option.mem_def, Option.some.injEq] at hw
        subst hw
        simp only [σ₁, Function.update_self, decide_eq_true_eq] at hσw
        rwa [hds_eq]
      refine ⟨σ₂, fun v hv => ?_, ?_⟩
      · rw [hagree₂ v (hv.mono (by omega))]
        exact Function.update_of_ne (hne_lt v hv) _ _
      · simp only [CNF.eval_append, Bool.and_eq_true]
        refine ⟨?_, hsat₂⟩
        have hσ₂d : σ₂ d = σ d := by
          rw [hagree₂ d (hd.mono (by omega))]; exact Function.update_of_ne (hne_lt d hd) _ _
        have hσ₂u : σ₂ (Sum.inr nxt) = decide (evalBits σ ds < k / 2) := by
          rw [hagree₂ (Sum.inr nxt) (by simp only [VarLt]; omega)]; simp [σ₁]
        by_cases hmod : k % 2 = 0
        · simp only [localClauses, hmod, ↓reduceIte, CNF.eval_cons, Bool.and_eq_true]
          constructor
          · simp only [Clause.eval_cons, Clause.eval_nil, Bool.or_false, Literal.eval_mk,
              Bool.or_eq_true, beq_iff_eq, hσ₂d, hσ₂u, decide_eq_true_eq]
            cases hdt : σ d with
            | false => exact Or.inl rfl
            | true =>
              right
              simp only [evalBits, hdt, Bool.toNat_true] at hle
              omega
          · cases ltOut with
            | none => rfl
            | some w =>
              have hσ₂w : σ₂ w = σ w := by
                rw [hagree₂ w ((hlt w rfl).mono (by omega))]
                exact Function.update_of_ne (hne_lt w (hlt w rfl)) _ _
              simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
                Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
                hσ₂w, hσ₂u, decide_eq_true_eq]
              cases hwt : σ w with
              | false => exact Or.inl rfl
              | true =>
                right
                have hlt' := hlt_σ w rfl hwt
                simp only [evalBits] at hlt'
                omega
        · simp only [localClauses, hmod, ↓reduceIte]
          cases ltOut with
          | none => rfl
          | some w =>
            have hσ₂w : σ₂ w = σ w := by
              rw [hagree₂ w ((hlt w rfl).mono (by omega))]
              exact Function.update_of_ne (hne_lt w (hlt w rfl)) _ _
            simp only [CNF.eval_cons, CNF.eval_nil, Bool.and_true, Clause.eval_cons,
              Clause.eval_nil, Bool.or_false, Literal.eval_mk, Bool.or_eq_true, beq_iff_eq,
              hσ₂w, hσ₂u, hσ₂d, decide_eq_true_eq]
            cases hwt : σ w with
            | false => exact Or.inl rfl
            | true =>
              cases hdt : σ d with
              | false => exact Or.inr (Or.inr rfl)
              | true =>
                right; left
                have hlt' := hlt_σ w rfl hwt
                simp only [evalBits, hdt, Bool.toNat_true] at hlt'
                omega

/-- **Linear-size parallel counter encoding for `AtMost_k`**: for all `k, n : ℕ`, there exists a
CNF encoding of `atMostK k n` with at most `16 * n` clauses and at most `3 * n` auxiliary
variables (uniformly in `k` and `n`). -/
theorem exists_linear_amk_encoding (k n : ℕ) :
    ∃ (m : ℕ) (φ : CNF (Fin n ⊕ Fin m)),
      Encodes (atMostK k n) φ ∧ φ.length ≤ 16 * n ∧ m ≤ 3 * n := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, [], ?_, by simp, by simp⟩
    rw [encodes_iff]
    intro τ
    rw [atMostK_eq_true_iff]
    simp
  · let inputs : List (Fin n ⊕ ℕ) := (List.finRange n).map Sum.inl
    have hinputs_len : inputs.length = n := by simp [inputs]
    have hinputs_lt : ∀ v ∈ inputs, VarLt 0 v := by
      intro v hv
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hv
      trivial
    have htree := buildAdderTree_spec n inputs 0 (by omega) hinputs_lt
    set tree := buildAdderTree n inputs 0
    obtain ⟨hdig_len, htree_nxt, -, htree_cl, hdig_v, htree_vars, htree_sound, htree_comp⟩ := htree
    have hcmp := cmpLeCNF_spec tree.digits k none tree.nxt hdig_v (by simp)
    set cmp := cmpLeCNF tree.digits k none tree.nxt
    obtain ⟨hcmp_nxt, hcmp_cl, hcmp_vars, hcmp_sound, hcmp_comp⟩ := hcmp
    set raw : CNF (Fin n ⊕ ℕ) := tree.clauses ++ cmp.clauses
    have hraw_len : raw.length ≤ 16 * n := by
      simp only [raw, List.length_append]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hcmp_cl
      omega
    have hm_le : cmp.nxt ≤ 3 * n := by omega
    have hraw_vars : ∀ v ∈ raw.vars, VarLt cmp.nxt v := by
      intro v hv
      simp only [raw, CNF.vars, List.flatten_append, List.map_append, List.mem_append] at hv
      rcases hv with h1 | h2
      · exact (htree_vars v h1).mono (by omega)
      · exact hcmp_vars v h2
    have hbitSum_inputs : ∀ (τ : Fin n → Bool) (σ : ℕ → Bool),
        bitSum (Sum.elim τ σ) inputs =
          (Finset.univ.filter fun i : Fin n => τ i = true).card := by
      intro τ σ
      unfold bitSum inputs
      rw [List.map_map]
      have hsum : ((List.finRange n).map (fun i : Fin n => (τ i).toNat)).sum =
          ∑ i : Fin n, (τ i).toNat := by
        rw [← Fin.sum_univ_def]
      change ((List.finRange n).map (fun i : Fin n => (τ i).toNat)).sum = _
      rw [hsum]
      calc
        ∑ i : Fin n, (τ i).toNat
            = ∑ i : Fin n, if τ i = true then 1 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              cases τ i <;> rfl
        _ = (Finset.univ.filter fun i : Fin n => τ i = true).card := by
              rw [Finset.sum_boole, Nat.cast_id]
    have hraw_enc : ∀ τ : Fin n → Bool,
        atMostK k n τ = true ↔ ∃ σ : ℕ → Bool, raw.eval (Sum.elim τ σ) = true := by
      intro τ
      rw [atMostK_eq_true_iff]
      constructor
      · intro hcard
        obtain ⟨σ₁, hagree₁, hsat₁⟩ := htree_comp (Sum.elim τ (fun _ => false))
        have hσ₁_in : ∀ i : Fin n, σ₁ (Sum.inl i) = τ i := fun i => hagree₁ (Sum.inl i) trivial
        have hbits₁ : evalBits σ₁ tree.digits =
            (Finset.univ.filter fun i : Fin n => τ i = true).card := by
          rw [← htree_sound σ₁ hsat₁]
          have heq : bitSum σ₁ inputs = bitSum (Sum.elim τ (fun _ => false)) inputs := by
            unfold bitSum inputs
            rw [List.map_map, List.map_map]
            congr 1
            exact List.map_congr_left fun i _ => by simp [hσ₁_in i]
          rw [heq, hbitSum_inputs]
        obtain ⟨σ₂, hagree₂, hsat₂⟩ := hcmp_comp σ₁ (hbits₁.symm ▸ hcard) (by simp)
        refine ⟨fun a => σ₂ (Sum.inr a), ?_⟩
        have hσ₂_eq : Sum.elim τ (fun a => σ₂ (Sum.inr a)) = σ₂ := by
          funext v
          cases v with
          | inl i => exact (hagree₂ (Sum.inl i) trivial).trans (hσ₁_in i) |>.symm
          | inr a => rfl
        rw [hσ₂_eq]
        simp only [raw, CNF.eval_append, Bool.and_eq_true]
        refine ⟨?_, hsat₂⟩
        rw [CNF.eval_congr (τ := σ₁) fun v hv => hagree₂ v (htree_vars v hv)]
        exact hsat₁
      · rintro ⟨σ, hσ⟩
        simp only [raw, CNF.eval_append, Bool.and_eq_true] at hσ
        have h1 := htree_sound (Sum.elim τ σ) hσ.1
        have h2 := (hcmp_sound (Sum.elim τ σ) hσ.2).1
        rw [hbitSum_inputs] at h1
        omega
    -- Relabel `Fin n ⊕ ℕ` down to `Fin n ⊕ Fin cmp.nxt` (valid since every aux var `< cmp.nxt`).
    by_cases hm0 : cmp.nxt = 0
    · -- No aux vars occur in `raw`; map `Sum.inr _` to an arbitrary input var (unused).
      let f : Fin n ⊕ ℕ → Fin n ⊕ Fin 0 := fun v =>
        match v with
        | Sum.inl i => Sum.inl i
        | Sum.inr _ => Sum.inl ⟨0, Nat.pos_of_ne_zero hn0⟩
      refine ⟨0, raw.relabel f, ?_, by simpa [CNF.relabel] using hraw_len, Nat.zero_le _⟩
      rw [encodes_iff]
      intro τ
      rw [hraw_enc τ]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨Fin.elim0, ?_⟩
        rw [CNF.eval_relabel]
        refine (CNF.eval_congr fun v hv => ?_).trans hσ
        cases v with
        | inl i => rfl
        | inr a =>
          have hlt := hraw_vars (Sum.inr a) hv
          simp only [VarLt, hm0] at hlt
          omega
      · rintro ⟨σ, hσ⟩
        rw [CNF.eval_relabel] at hσ
        refine ⟨fun _ => false, (CNF.eval_congr fun v hv => ?_).trans hσ⟩
        cases v with
        | inl i => rfl
        | inr a =>
          have hlt := hraw_vars (Sum.inr a) hv
          simp only [VarLt, hm0] at hlt
          omega
    · have hmpos : 0 < cmp.nxt := Nat.pos_of_ne_zero hm0
      let f : Fin n ⊕ ℕ → Fin n ⊕ Fin cmp.nxt := fun v =>
        match v with
        | Sum.inl i => Sum.inl i
        | Sum.inr a => Sum.inr (if h : a < cmp.nxt then ⟨a, h⟩ else ⟨0, hmpos⟩)
      refine ⟨cmp.nxt, raw.relabel f, ?_, by simpa [CNF.relabel] using hraw_len, hm_le⟩
      rw [encodes_iff]
      intro τ
      rw [hraw_enc τ]
      constructor
      · rintro ⟨σ, hσ⟩
        refine ⟨fun a => σ a.val, ?_⟩
        rw [CNF.eval_relabel]
        refine (CNF.eval_congr fun v hv => ?_).trans hσ
        cases v with
        | inl i => rfl
        | inr a =>
          have hlt : a < cmp.nxt := hraw_vars (Sum.inr a) hv
          simp [f, hlt]
      · rintro ⟨σ, hσ⟩
        rw [CNF.eval_relabel] at hσ
        refine ⟨fun a => if h : a < cmp.nxt then σ ⟨a, h⟩ else false,
          (CNF.eval_congr fun v hv => ?_).trans hσ⟩
        cases v with
        | inl i => rfl
        | inr a =>
          have hlt : a < cmp.nxt := hraw_vars (Sum.inr a) hv
          simp [f, hlt]

end Papers.arxiv_2603_28954
