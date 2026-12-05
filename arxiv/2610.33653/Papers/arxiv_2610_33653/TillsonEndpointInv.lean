module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Javaheri, "A new arrangement
   inequality (revised and extended version)", arXiv:2610.33653 (v1),
   https://arxiv.org/abs/2610.33653. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33653.TillsonCycles

/-!
# Endpoint and Step-2 Arc Right Inverses for Tillson's Decomposition

This module provides non-branching conditional and modular arithmetic helpers, flat table lookup
combinators, and explicit right inverses (`endpointArcInv` and `dTwoArcInv`) for all arcs of
$K^*_{2r+2}$ ($r \ge 4$) incident to the two infinity vertices $\{2r, 2r + 1\}$ or having cyclic
step $d = 2$ on $\mathbb{Z}_{2r}$.

## Main declarations

- `Papers.«arxiv-2610.33653».endpointArcInv_spec`: verifies that `endpointArcInv r i j` realizes
  every off-diagonal arc $(i, j)$ of $K^*_{2r+2}$ with $i \ge 2r$ or $j \ge 2r$.
- `Papers.«arxiv-2610.33653».dTwoArcInv_spec`: verifies that `dTwoArcInv r i` realizes every
  interior arc $(i, j)$ on $\{0, \dots, 2r - 1\}$ with cyclic difference $(j - i) \bmod 2r = 2$.
- `ite_eq_then`, `ite_eq_else`, `mod_two_r_eq_of_lt`, `mod_two_r_sub_of_lt`: non-branching
  conditional and modular reduction lemmas shared across Tillson arc-inverse modules.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 6 (`\label{lem:hamilton}`): arc-coverage verification for Tillson's directed Hamiltonian
  cycle decomposition of $K^*_{2r+2}$ ($r \ge 4$).

-/

public section

namespace Papers.arxiv_2610_33653

/-! ### Non-branching conditional reduction and modular arithmetic helpers -/

lemma ite_eq_then {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  simp only [h, ↓reduceIte]

lemma ite_eq_else {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  simp only [h, ↓reduceIte]

lemma mod_two_r_eq_of_lt {r a : ℕ} (ha : a < 2 * r) : a % (2 * r) = a :=
  Nat.mod_eq_of_lt ha

lemma mod_two_r_sub_of_lt {r a : ℕ} (h1 : 2 * r ≤ a) (h2 : a < 4 * r) :
    a % (2 * r) = a - 2 * r := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

lemma next_idx_eq {r idx : ℕ} (hidx : idx < 2 * r + 2) :
    (idx + 1) % (2 * r + 2) = if idx = 2 * r + 1 then 0 else idx + 1 := by
  by_cases h : idx = 2 * r + 1
  · subst h
    rw [ite_eq_then rfl, show 2 * r + 1 + 1 = 2 * r + 2 by omega, Nat.mod_self]
  · rw [ite_eq_else h, Nat.mod_eq_of_lt (by omega)]

lemma tillson_step_ok {r a b i j : ℕ} (ha : a < 2 * r + 1) (hb : b < 2 * r + 2)
    (hi : tillsonRaw r a b = i) (hj : tillsonRaw r a ((b + 1) % (2 * r + 2)) = j) :
    (a, b).1 < 2 * r + 1 ∧ (a, b).2 < 2 * r + 2 ∧
      tillsonRaw r (a, b).1 (a, b).2 = i ∧
      tillsonRaw r (a, b).1 (((a, b).2 + 1) % (2 * r + 2)) = j :=
  ⟨ha, hb, hi, hj⟩

/-! ### Flat computable table lookup helpers -/

/-- Return the first value in a boolean-guarded association list whose guard is `true`. -/
def firstSome : List (Bool × (ℕ × ℕ)) → Option (ℕ × ℕ)
  | [] => none
  | (b, v) :: xs => if b then some v else firstSome xs

lemma firstSome_nil_ne_some {p : ℕ × ℕ} (h : firstSome [] = some p) : False := by
  simp [firstSome] at h

private lemma firstSome_cons_eq_some {b : Bool} {v p : ℕ × ℕ} {xs : List (Bool × (ℕ × ℕ))}
    (h : firstSome ((b, v) :: xs) = some p) :
    (b = true ∧ v = p) ∨ (b = false ∧ firstSome xs = some p) := by
  cases b
  · right; exact ⟨rfl, h⟩
  · left; exact ⟨rfl, Option.some.inj h⟩

lemma firstSome_cons_decide_eq_some {P : Prop} [Decidable P] {v p : ℕ × ℕ}
    {xs : List (Bool × (ℕ × ℕ))} (h : firstSome ((decide P, v) :: xs) = some p) :
    (P ∧ v = p) ∨ (¬P ∧ firstSome xs = some p) := by
  rcases firstSome_cons_eq_some h with ⟨hb, rfl⟩ | ⟨hb, hxs⟩
  · exact Or.inl ⟨of_decide_eq_true hb, rfl⟩
  · exact Or.inr ⟨of_decide_eq_false hb, hxs⟩

private lemma firstSome_cons_eq_none {b : Bool} {v : ℕ × ℕ} {xs : List (Bool × (ℕ × ℕ))}
    (h : firstSome ((b, v) :: xs) = none) :
    b = false ∧ firstSome xs = none := by
  cases b
  · exact ⟨rfl, h⟩
  · simp [firstSome] at h

lemma firstSome_cons_decide_eq_none {P : Prop} [Decidable P] {v : ℕ × ℕ}
    {xs : List (Bool × (ℕ × ℕ))} (h : firstSome ((decide P, v) :: xs) = none) :
    ¬P ∧ firstSome xs = none := by
  obtain ⟨hb, hxs⟩ := firstSome_cons_eq_none h
  exact ⟨of_decide_eq_false hb, hxs⟩

private lemma firstSome_eq_none_mem {xs : List (Bool × (ℕ × ℕ))} (h : firstSome xs = none)
    {b : Bool} {v : ℕ × ℕ} (hmem : (b, v) ∈ xs) : b = false := by
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
    obtain ⟨hb, hxs⟩ := firstSome_cons_eq_none h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hb
    · exact ih hxs hmem'

lemma not_of_firstSome_none_of_getElem {xs : List (Bool × (ℕ × ℕ))}
    (h : firstSome xs = none) (k : ℕ) {P : Prop} [Decidable P] {v : ℕ × ℕ}
    (hk : xs[k]? = some (decide P, v)) : ¬P :=
  of_decide_eq_false (firstSome_eq_none_mem h (List.mem_of_getElem? hk))

/-! ### Right inverse for endpoint arcs (`i ≥ 2r` or `j ≥ 2r`) -/

/-- Explicit cycle-index pair `(k, idx)` realizing an endpoint arc `(i, j)` with `i ≥ 2r` or
`j ≥ 2r` in Tillson's decomposition of $K^*_{2r+2}$. -/
def endpointArcInv (r i j : ℕ) : ℕ × ℕ :=
  let N := 2 * r
  if i = N ∧ j = N + 1 then
    (if r % 2 = 0 then r - 1 else N - 1, 0)
  else if i = N + 1 ∧ j = N then
    (0, 0)
  else if i = N then
    if j = 1 then (N, 0)
    else if j = 0 then (0, 1)
    else if r % 2 = 0 then
      if j = r - 1 then (N - 1, 0)
      else if j = r then (r - 2, 0)
      else ((j + N - 1) % N, 0)
    else
      if j = r then (r - 1, 0)
      else if j = r - 1 then (r - 2, 0)
      else ((j + N - 1) % N, 0)
  else if j = N then
    if i = N - 2 then (N, N + 1)
    else if r % 2 = 0 then
      if i = r - 2 then (N - 1, N + 1)
      else if i = N - 1 then (r - 1, N + 1)
      else if i = r - 3 then (r - 2, N + 1)
      else ((i + 1) % N, N + 1)
    else
      if i = r - 3 then (r - 1, N + 1)
      else if i = N - 1 then (N - 1, N + 1)
      else if i = r - 2 then (r - 2, N + 1)
      else ((i + 1) % N, N + 1)
  else if i = N + 1 then
    if j = 0 then (N, r + 1)
    else if r % 2 = 0 then
      if j = r - 2 then (r - 1, 1)
      else if j = r - 1 then (r - 2, N - 2)
      else if j = N - 1 then (N - 1, 2)
      else (j, N - 1)
    else
      if j = r - 1 then (N - 1, 1)
      else if j = N - 1 then (r - 1, 4)
      else if j = r - 2 then (r - 2, N)
      else (j, N - 1)
  else
    if i = N - 1 then (N, r)
    else if i = r then (0, N + 1)
    else if r % 2 = 0 then
      if i = r - 1 then (N - 1, 1)
      else if i = N - 2 then (r - 2, N - 3)
      else ((i + N - r) % N, N - 2)
    else
      if i = r - 1 then (r - 1, 3)
      else if i = N - 2 then (r - 2, N - 1)
      else ((i + N - r) % N, N - 2)

private lemma endpointArcInv_spec_top {r i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2) (hij : i ≠ j)
    (hiN : 2 * r ≤ i) (hjN : 2 * r ≤ j) :
    let p := endpointArcInv r i j
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  by_cases hi2r : i = 2 * r
  · have hj2r1 : j = 2 * r + 1 := by omega
    subst hi2r; subst hj2r1; dsimp [endpointArcInv]; rw [ite_eq_then ⟨rfl, rfl⟩]
    by_cases hev : r % 2 = 0
    · rw [ite_eq_then hev]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_zero]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_one]
    · have hodd : r % 2 = 1 := by omega
      have hr5 : 5 ≤ r := by omega
      rw [ite_eq_else hev]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_two_r_sub_one hr5 hodd, cycleOddN1Raw_zero]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_two_r_sub_one hr5 hodd, cycleOddN1Raw_one]
  · have hi2r1 : i = 2 * r + 1 := by omega
    have hj2r : j = 2 * r := by omega
    subst hi2r1; subst hj2r; dsimp [endpointArcInv]
    rw [ite_eq_else (by omega), ite_eq_then ⟨rfl, rfl⟩]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_zero hr, cycleZeroRaw_zero]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_zero hr, cycleZeroRaw_one]

private lemma endpointArcInv_spec_src_two_r {r j : ℕ} (hr : 4 ≤ r) (hj : j < 2 * r) :
    let p := endpointArcInv r (2 * r) j
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = 2 * r ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  dsimp [endpointArcInv]; rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases hj1 : j = 1
  · subst hj1; rw [ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_two_r, cycleCNRaw_zero]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_two_r,
        cycleCNRaw_le_r (by omega) (by omega)]
  rw [ite_eq_else hj1]
  by_cases hj0 : j = 0
  · subst hj0; rw [ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_zero hr, cycleZeroRaw_one]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_zero hr,
        cycleZeroRaw_other (by omega) (by omega), zigzagRaw_even (by omega)]
  rw [ite_eq_else hj0]
  by_cases hev : r % 2 = 0
  · rw [ite_eq_then hev]
    by_cases hjr1 : j = r - 1
    · subst hjr1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_zero]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
          cycleEvenN1Idx_one, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
    rw [ite_eq_else hjr1]
    by_cases hjr : j = r
    · subst hjr; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_zero]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega), Nat.zero_add,
          tillsonRaw_even_r_sub_two hr hev]
        by_cases hj4 : j = 4
        · subst hj4
          rw [show (1 : ℕ) = 2 * 4 - 7 by omega, cycleEvenR2Raw_sub_seven (r := 4) le_rfl]
        · have hj6 : 6 ≤ j := by omega
          rw [cycleEvenR2Raw_mid (r := j) le_rfl (by omega), ite_eq_then (by omega)]
          omega
    rw [ite_eq_else hjr]
    set k := (j + 2 * r - 1) % (2 * r)
    have hk_lt : k < 2 * r := Nat.mod_lt _ (by omega)
    have hk_eq : k = j - 1 := by dsimp [k]; rw [mod_two_r_sub_of_lt (by omega) (by omega)]; omega
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_zero]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), Nat.zero_add,
        tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
        zigzagRaw_even (by omega), show (1 + 1) / 2 = 1 by omega,
        mod_two_r_eq_of_lt (by omega)]
      omega
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    rw [ite_eq_else hev]
    by_cases hjr : j = r
    · subst hjr; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_zero]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
          cycleOddR1Idx_one, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
    rw [ite_eq_else hjr]
    by_cases hjr1 : j = r - 1
    · subst hjr1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_zero]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_one]
    rw [ite_eq_else hjr1]
    set k := (j + 2 * r - 1) % (2 * r)
    have hk_lt : k < 2 * r := Nat.mod_lt _ (by omega)
    have hk_eq : k = j - 1 := by dsimp [k]; rw [mod_two_r_sub_of_lt (by omega) (by omega)]; omega
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_zero]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), Nat.zero_add,
        tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
        zigzagRaw_even (by omega), show (1 + 1) / 2 = 1 by omega,
        mod_two_r_eq_of_lt (by omega)]
      omega

private lemma endpointArcInv_spec_dst_two_r {r i : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r) :
    let p := endpointArcInv r i (2 * r)
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = 2 * r := by
  dsimp [endpointArcInv]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_then rfl]
  by_cases hi2 : i = 2 * r - 2
  · subst hi2; rw [ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_two_r, cycleCNRaw_gt (by omega)]; omega
    · rw [next_idx_eq (by omega), ite_eq_then rfl, tillsonRaw_two_r, cycleCNRaw_zero]
  rw [ite_eq_else hi2]
  by_cases hev : r % 2 = 0
  · rw [ite_eq_then hev]
    by_cases hir2 : i = r - 2
    · subst hir2; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
          cycleEvenN1Idx_ge_five (by omega), zigzagRaw_even (by omega),
          mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_then rfl,
          tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_zero]
    rw [ite_eq_else hir2]
    by_cases hi1 : i = 2 * r - 1
    · subst hi1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_two_r_add_one hr]
      · rw [next_idx_eq (by omega), ite_eq_then rfl,
          tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_zero]
    rw [ite_eq_else hi1]
    by_cases hir3 : i = r - 3
    · subst hir3; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_two_r_add_one hr]
      · rw [next_idx_eq (by omega), ite_eq_then rfl,
          tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_zero]
    rw [ite_eq_else hir3]
    set k := (i + 1) % (2 * r)
    have hk_lt : k < 2 * r := Nat.mod_lt _ (by omega)
    have hk_eq : k = i + 1 := Nat.mod_eq_of_lt (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_gt (by omega),
        zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
    · rw [next_idx_eq (by omega), ite_eq_then rfl,
        tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_zero]
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    rw [ite_eq_else hev]
    by_cases hir3 : i = r - 3
    · subst hir3; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
          cycleOddR1Idx_ge_seven (by omega), zigzagRaw_even (by omega),
          mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_then rfl,
          tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_zero]
    rw [ite_eq_else hir3]
    by_cases hi1 : i = 2 * r - 1
    · subst hi1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_two_r_sub_one hr5 hodd, cycleOddN1Raw_two_r_add_one hr5]
      · rw [next_idx_eq (by omega), ite_eq_then rfl,
          tillsonRaw_odd_two_r_sub_one hr5 hodd, cycleOddN1Raw_zero]
    rw [ite_eq_else hi1]
    by_cases hir2 : i = r - 2
    · subst hir2; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_two_r_add_one hr5]
      · rw [next_idx_eq (by omega), ite_eq_then rfl,
          tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_zero]
    rw [ite_eq_else hir2]
    set k := (i + 1) % (2 * r)
    have hk_lt : k < 2 * r := Nat.mod_lt _ (by omega)
    have hk_eq : k = i + 1 := Nat.mod_eq_of_lt (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_gt (by omega),
        zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
    · rw [next_idx_eq (by omega), ite_eq_then rfl,
        tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_zero]

private lemma endpointArcInv_spec_src_two_r1 {r j : ℕ} (hr : 4 ≤ r) (hj : j < 2 * r) :
    let p := endpointArcInv r (2 * r + 1) j
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = 2 * r + 1 ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  dsimp [endpointArcInv]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_then rfl]
  by_cases hj0 : j = 0
  · subst hj0; rw [ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_two_r, cycleCNRaw_r_add_one]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_two_r,
        cycleCNRaw_gt (by omega)]
      omega
  rw [ite_eq_else hj0]
  by_cases hev : r % 2 = 0
  · rw [ite_eq_then hev]
    by_cases hjr2 : j = r - 2
    · subst hjr2; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_one]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_two]
    rw [ite_eq_else hjr2]
    by_cases hjr1 : j = r - 1
    · subst hjr1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_two hr]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
          show 2 * r - 2 + 1 = 2 * r - 1 by omega, cycleEvenR2Raw_sub_one hr]
    rw [ite_eq_else hjr1]
    by_cases hj1 : j = 2 * r - 1
    · subst hj1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_two]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
          cycleEvenN1Idx_three, zigzagRaw_even (by omega), mod_two_r_eq_of_lt (by omega)]
        omega
    rw [ite_eq_else hj1]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_two_r_sub_one hr]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_gt (by omega),
        zigzagRaw_even (by omega), mod_two_r_eq_of_lt (by omega)]
      omega
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    rw [ite_eq_else hev]
    by_cases hjr1 : j = r - 1
    · subst hjr1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_two_r_sub_one hr5 hodd, cycleOddN1Raw_one]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_two_r_sub_one hr5 hodd, cycleOddN1Raw_two]
    rw [ite_eq_else hjr1]
    by_cases hj1 : j = 2 * r - 1
    · subst hj1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_four]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
          cycleOddR1Idx_five, zigzagRaw_even (by omega), mod_two_r_eq_of_lt (by omega)]
        omega
    rw [ite_eq_else hj1]
    by_cases hjr2 : j = r - 2
    · subst hjr2; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_two_r hr5]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_two_r_add_one hr5]
    rw [ite_eq_else hjr2]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_two_r_sub_one hr]
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_gt (by omega),
        zigzagRaw_even (by omega), mod_two_r_eq_of_lt (by omega)]
      omega

private lemma endpointArcInv_spec_dst_two_r1 {r i : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r) :
    let p := endpointArcInv r i (2 * r + 1)
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = 2 * r + 1 := by
  dsimp [endpointArcInv]
  rw [ite_eq_else (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
    ite_eq_else (by omega), ite_eq_else (by omega)]
  by_cases hi1 : i = 2 * r - 1
  · subst hi1; rw [ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_two_r, cycleCNRaw_le_r (by omega) (by omega)]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_two_r, cycleCNRaw_r_add_one]
  rw [ite_eq_else hi1]
  by_cases hir : i = r
  · subst hir; rw [ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_zero hr, cycleZeroRaw_other (by omega) (by omega), zigzagRaw_odd (by omega)]
      omega
    · rw [next_idx_eq (by omega), ite_eq_then rfl, tillsonRaw_zero hr, cycleZeroRaw_zero]
  rw [ite_eq_else hir]
  by_cases hev : r % 2 = 0
  · rw [ite_eq_then hev]
    by_cases hir1 : i = r - 1
    · subst hir1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
          cycleEvenN1Idx_one, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_two]
    rw [ite_eq_else hir1]
    by_cases hi2 : i = 2 * r - 2
    · subst hi2; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_three hr]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
          show 2 * r - 3 + 1 = 2 * r - 2 by omega, cycleEvenR2Raw_sub_two hr]
    rw [ite_eq_else hi2]
    set k := (i + 2 * r - r) % (2 * r)
    have hk_lt : k < 2 * r := Nat.mod_lt _ (by omega)
    by_cases hri : r ≤ i
    · have hk_eq : k = i - r := by dsimp [k]; rw [mod_two_r_sub_of_lt (by omega) (by omega)]; omega
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
          genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
          zigzagRaw_odd (by omega), mod_two_r_eq_of_lt (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
          show 2 * r - 2 + 1 = 2 * r - 1 by omega, genericCycleRaw_two_r_sub_one hr]
    · have hk_eq : k = i + r := by dsimp [k]; rw [mod_two_r_eq_of_lt (by omega)]; omega
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
          genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
          zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_generic hev (by omega) (by omega) (by omega) (by omega) (by omega),
          show 2 * r - 2 + 1 = 2 * r - 1 by omega, genericCycleRaw_two_r_sub_one hr]
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    rw [ite_eq_else hev]
    by_cases hir1 : i = r - 1
    · subst hir1; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
          cycleOddR1Idx_three, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_four]
    rw [ite_eq_else hir1]
    by_cases hi2 : i = 2 * r - 2
    · subst hi2; rw [ite_eq_then rfl]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_two hr5 hodd, cycleOddR2Raw_sub_one hr5]
      · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr5 hodd,
          show 2 * r - 1 + 1 = 2 * r by omega, cycleOddR2Raw_two_r hr5]
    rw [ite_eq_else hi2]
    set k := (i + 2 * r - r) % (2 * r)
    have hk_lt : k < 2 * r := Nat.mod_lt _ (by omega)
    by_cases hri : r ≤ i
    · have hk_eq : k = i - r := by dsimp [k]; rw [mod_two_r_sub_of_lt (by omega) (by omega)]; omega
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
          genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
          zigzagRaw_odd (by omega), mod_two_r_eq_of_lt (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
          show 2 * r - 2 + 1 = 2 * r - 1 by omega, genericCycleRaw_two_r_sub_one hr]
    · have hk_eq : k = i + r := by dsimp [k]; rw [mod_two_r_eq_of_lt (by omega)]; omega
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
          genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
          zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_generic hodd (by omega) (by omega) (by omega) (by omega) (by omega),
          show 2 * r - 2 + 1 = 2 * r - 1 by omega, genericCycleRaw_two_r_sub_one hr]

lemma endpointArcInv_spec {r i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2) (hij : i ≠ j)
    (hend : 2 * r ≤ i ∨ 2 * r ≤ j) :
    let p := endpointArcInv r i j
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  rcases hend with hiN | hjN
  · by_cases hjN : 2 * r ≤ j
    · exact endpointArcInv_spec_top hr hi hj hij hiN hjN
    · by_cases hi2r : i = 2 * r
      · subst hi2r; exact endpointArcInv_spec_src_two_r hr (by omega)
      · have hi2r1 : i = 2 * r + 1 := by omega
        subst hi2r1; exact endpointArcInv_spec_src_two_r1 hr (by omega)
  · by_cases hiN : 2 * r ≤ i
    · exact endpointArcInv_spec_top hr hi hj hij hiN hjN
    · by_cases hj2r : j = 2 * r
      · subst hj2r; exact endpointArcInv_spec_dst_two_r hr (by omega)
      · have hj2r1 : j = 2 * r + 1 := by omega
        subst hj2r1; exact endpointArcInv_spec_dst_two_r1 hr (by omega)

/-! ### Right inverse for step-2 interior arcs (`d = 2`) -/

/-- Explicit cycle-index pair `(k, idx)` realizing a step-2 interior arc `(i, (i + 2) mod 2r)`
in Tillson's decomposition of $K^*_{2r+2}$. -/
def dTwoArcInv (r i : ℕ) : ℕ × ℕ :=
  let N := 2 * r
  if i = N - 2 then
    (if r % 2 = 0 then N - 1 else r - 1, if r % 2 = 0 then 4 else 6)
  else if i = N - 1 then
    (0, 3)
  else if i % 2 = 1 then
    (N, (i - 1) / 2 + 1)
  else
    (N, r + 2 + i / 2)

lemma dTwoArcInv_spec {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r) (hj : j < 2 * r)
    (hd : (j + 2 * r - i) % (2 * r) = 2) :
    let p := dTwoArcInv r i
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  by_cases hi2 : i = 2 * r - 2
  · have hj0 : j = 0 := by
      subst hi2
      by_cases hj_le : j + 2 * r - (2 * r - 2) < 2 * r
      · rw [Nat.mod_eq_of_lt hj_le] at hd; omega
      · rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hd; omega
    subst hi2; subst hj0; dsimp [dTwoArcInv]; rw [ite_eq_then rfl]
    by_cases hev : r % 2 = 0
    · rw [ite_eq_then hev, ite_eq_then hev]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
          cycleEvenN1Idx_four, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
          cycleEvenN1Idx_ge_five (by omega), show 4 + 1 - 3 = 2 by omega,
          zigzagRaw_even (by omega), show (2 : ℕ) / 2 = 1 by omega,
          mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
    · have hodd : r % 2 = 1 := by omega
      have hr5 : 5 ≤ r := by omega
      rw [ite_eq_else hev, ite_eq_else hev]
      refine tillson_step_ok (by omega) (by omega) ?_ ?_
      · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
          cycleOddR1Idx_six, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
      · rw [next_idx_eq (by omega), ite_eq_else (by omega),
          tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
          cycleOddR1Idx_ge_seven (by omega), show 6 + 1 - 5 = 2 by omega,
          zigzagRaw_even (by omega), show (2 : ℕ) / 2 = 1 by omega,
          mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
  by_cases hi1 : i = 2 * r - 1
  · have hj1 : j = 1 := by
      subst hi1
      by_cases hj_le : j + 2 * r - (2 * r - 1) < 2 * r
      · rw [Nat.mod_eq_of_lt hj_le] at hd; omega
      · rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hd; omega
    subst hi1; subst hj1; dsimp [dTwoArcInv]; rw [ite_eq_else (by omega), ite_eq_then rfl]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_zero hr, cycleZeroRaw_other (by omega) (by omega), zigzagRaw_odd (by omega)]
      omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_zero hr,
        cycleZeroRaw_other (by omega) (by omega), zigzagRaw_even (by omega)]
  have hj_eq : j = i + 2 := by
    by_cases hij : i ≤ j
    · rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hd; omega
    · rw [mod_two_r_eq_of_lt (by omega)] at hd; omega
  dsimp [dTwoArcInv]; rw [ite_eq_else hi2, ite_eq_else hi1]
  by_cases hodd : i % 2 = 1
  · rw [ite_eq_then hodd]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_two_r, cycleCNRaw_le_r (by omega) (by omega)]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_two_r,
        cycleCNRaw_le_r (by omega) (by omega)]
      omega
  · rw [ite_eq_else hodd]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_two_r, cycleCNRaw_gt (by omega)]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_two_r,
        cycleCNRaw_gt (by omega)]
      omega

end Papers.arxiv_2610_33653
