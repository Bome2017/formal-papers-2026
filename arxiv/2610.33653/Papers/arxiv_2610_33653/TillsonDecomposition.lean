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

public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2610_33653.Defs
public import Papers.arxiv_2610_33653.HamiltonCycles
public import Papers.arxiv_2610_33653.TillsonCycles
public import Papers.arxiv_2610_33653.TillsonEndpointInv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Tillson's Directed Hamiltonian Cycle Decomposition of $K^*_{2r+2}$ and Lemma 6.2

This module completes Tillson's directed Hamiltonian cycle decomposition theorem for all even
orders $n = 2r + 2 \ge 10$ ($r \ge 4$) via explicit right inverses for patched and generic
zigzag interior arcs of $K^*_{2r+2}$ in `tillsonDirPerm r hr`, combines it with the small and odd
cases from `HamiltonCycles.lean` ($n = 2, 3$, $n = 6$ with $\Lambda = 2$, $n = 8$, and all odd
$n \ge 5$), and establishes Lemma 6.2 (`\label{lem:hamilton}`) of `arXiv:2610.33653v1`
unconditionally under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.33653».exists_directedCycleCover_even_ge_ten`: directed Hamiltonian
  decomposition of $K^*_{2r+2}$ for every $r \ge 4$ ($n \ge 10$).
- `Papers.«arxiv-2610.33653».exists_directedCycleCover_even`: directed Hamiltonian decomposition
  of $K^*_{2r+2}$ for every $r \ge 3$ ($n \ge 8$).
- `Papers.«arxiv-2610.33653».lem_hamilton`: unconditional proof of Lemma 6.2
  (`\label{lem:hamilton}`) for all $n \ge 2$.

## Source correspondence

From `arrangement_revised.tex` (`arXiv:2610.33653v1`):
- Section 6 (`\label{lem:hamilton}`): Lemma 6.2 (directed Hamiltonian cycle decomposition of $K^*_n$
  for $n \notin \{4, 6\}$, and $2$-fold decomposition for $n = 6$), incorporating Tillson (1980).

-/

public section

namespace Papers.arxiv_2610_33653

/-! ### Right inverse for even patched interior arcs (`r % 2 = 0`) -/

private lemma cycleEvenR1Raw_mid_vals {r s : ℕ} (hs : 4 + 4 * s + 3 ≤ 2 * r - 1) :
    cycleEvenR1Raw r (4 + 4 * s) = r - 4 - 2 * s ∧
      cycleEvenR1Raw r (5 + 4 * s) = r + 2 * s ∧
      cycleEvenR1Raw r (6 + 4 * s) = r - 3 - 2 * s ∧
      cycleEvenR1Raw r (7 + 4 * s) = r + 1 + 2 * s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cycleEvenR1Raw_mid (by omega) (by omega), ite_eq_then (by omega)]; omega
  · rw [cycleEvenR1Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_then (by omega)]
    omega
  · rw [cycleEvenR1Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_then (by omega)]
    omega
  · rw [cycleEvenR1Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega)]
    omega

private lemma cycleEvenR2Raw_mid_vals {r s : ℕ} (hs : 1 + 4 * s + 3 ≤ 2 * r - 8) :
    cycleEvenR2Raw r (1 + 4 * s) = r + 2 * s ∧
      cycleEvenR2Raw r (2 + 4 * s) = r - 5 - 2 * s ∧
      cycleEvenR2Raw r (3 + 4 * s) = r + 1 + 2 * s ∧
      cycleEvenR2Raw r (4 + 4 * s) = r - 4 - 2 * s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cycleEvenR2Raw_mid (by omega) (by omega), ite_eq_then (by omega)]; omega
  · rw [cycleEvenR2Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_then (by omega)]
    omega
  · rw [cycleEvenR2Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_then (by omega)]
    omega
  · rw [cycleEvenR2Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega)]
    omega

private def evenPatchTable (r i j : ℕ) : List (Bool × (ℕ × ℕ)) :=
  let N := 2 * r
  [ (decide (i = r - 2 ∧ j = r - 1), (r - 1, 2)),
    (decide (i = r - 1 ∧ j = r - 4), (r - 1, 3)),
    (decide (i = N - 2 ∧ j = N - 1), (r - 1, N)),
    (decide (i + j = N - 4 ∧ i < r - 2 ∧ r ≤ j ∧ j < N - 2 ∧ (r - 4 - i) % 2 = 0),
      (r - 1, 4 + 4 * ((r - 4 - i) / 2))),
    (decide (i + j = N - 3 ∧ r ≤ i ∧ i < N - 2 ∧ j < r - 2 ∧ (i - r) % 2 = 0),
      (r - 1, 5 + 4 * ((i - r) / 2))),
    (decide (i + j = N - 2 ∧ 1 ≤ i ∧ i ≤ r - 3 ∧ r + 1 ≤ j ∧ j ≤ N - 3 ∧ (r - 3 - i) % 2 = 0),
      (r - 1, 6 + 4 * ((r - 3 - i) / 2))),
    (decide (r + 1 ≤ i ∧ i ≤ N - 3 ∧ (i - r - 1) % 2 = 0 ∧
        j = (3 * r - 6 - 2 * ((i - r - 1) / 2)) % N),
      (r - 1, 7 + 4 * ((i - r - 1) / 2))),
    (decide (r ≤ i ∧ i ≤ N - 6 ∧ 1 ≤ j ∧ j ≤ r - 5 ∧ (i - r) % 2 = 0 ∧ (i + j) % N = N - 5),
      (r - 2, 1 + 4 * ((i - r) / 2))),
    (decide (i + j = N - 4 ∧ 1 ≤ i ∧ i ≤ r - 5 ∧ r + 1 ≤ j ∧ j ≤ N - 5 ∧ (r - 5 - i) % 2 = 0),
      (r - 2, 2 + 4 * ((r - 5 - i) / 2))),
    (decide (i + j = N - 3 ∧ r + 1 ≤ i ∧ i ≤ N - 5 ∧ 2 ≤ j ∧ j ≤ r - 4 ∧ (i - r - 1) % 2 = 0),
      (r - 2, 3 + 4 * ((i - r - 1) / 2))),
    (decide (i + j = N - 2 ∧ 2 ≤ i ∧ i ≤ r - 4 ∧ r + 2 ≤ j ∧ j ≤ N - 4 ∧ (r - 4 - i) % 2 = 0),
      (r - 2, 4 + 4 * ((r - 4 - i) / 2))),
    (decide (i = N - 4 ∧ j = N - 1), (r - 2, N - 7)),
    (decide (i = N - 1 ∧ j = N - 3), (r - 2, N - 6)),
    (decide (i = N - 3 ∧ j = 0), (r - 2, N - 5)),
    (decide (i = 0 ∧ j = N - 2), (r - 2, N - 4)),
    (decide (i = r - 1 ∧ j = r - 2), (r - 2, N - 1)),
    (decide (i = r - 2 ∧ j = r - 3), (r - 2, N)) ]

private def evenPatchArcInv (r i j : ℕ) : Option (ℕ × ℕ) :=
  firstSome (evenPatchTable r i j)

private lemma evenPatchArcInv_spec {r i j : ℕ} (hr : 4 ≤ r) (hev : r % 2 = 0)
    (hi : i < 2 * r) (hj : j < 2 * r) {p : ℕ × ℕ} (hp : evenPatchArcInv r i j = some p) :
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  dsimp [evenPatchArcInv, evenPatchTable] at hp
  rcases firstSome_cons_decide_eq_some hp with ⟨h1, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_two]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_three]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h2, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_three]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_one hr hev]
      have hm0 := (cycleEvenR1Raw_mid_vals (r := r) (s := 0) (by omega)).1
      rw [show (3 : ℕ) + 1 = 4 + 4 * 0 by omega, hm0]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h3, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_two_r hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_even_r_sub_one hr hev, cycleEvenR1Raw_two_r_add_one hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h4, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 4 - i) / 2; have hm := cycleEvenR1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, hm.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_one hr hev,
        show 4 + 4 * s + 1 = 5 + 4 * s by omega, hm.2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h5, rfl⟩ | ⟨_, hp⟩
  · set s := (i - r) / 2; have hm := cycleEvenR1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, hm.2.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_one hr hev,
        show 5 + 4 * s + 1 = 6 + 4 * s by omega, hm.2.2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h6, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 3 - i) / 2; have hm := cycleEvenR1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, hm.2.2.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_one hr hev,
        show 6 + 4 * s + 1 = 7 + 4 * s by omega, hm.2.2.2]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h7, rfl⟩ | ⟨_, hp⟩
  · set s := (i - r - 1) / 2; have hm := cycleEvenR1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_one hr hev, hm.2.2.2]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_one hr hev]
      by_cases hlast : s = (r - 4) / 2
      · rw [show 7 + 4 * s + 1 = 2 * r by omega, cycleEvenR1Raw_two_r hr, h7.2.2.2,
          mod_two_r_eq_of_lt (by omega)]
        omega
      · have hm2 := cycleEvenR1Raw_mid_vals (r := r) (s := s + 1) (by omega)
        rw [show 7 + 4 * s + 1 = 4 + 4 * (s + 1) by omega, hm2.1, h7.2.2.2,
          mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h8, rfl⟩ | ⟨_, hp⟩
  · rcases h8 with ⟨h8a, h8b, h8c, h8d, h8e, hmod⟩
    set s := (i - r) / 2; have hm := cycleEvenR2Raw_mid_vals (r := r) (s := s) (by omega)
    have hs2 : 2 * s = i - r := by omega
    have hlt_ij : i + j < 2 * r := by
      by_contra hge
      rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hmod
      omega
    have hsum : i + j = 2 * r - 5 := by
      rw [mod_two_r_eq_of_lt hlt_ij] at hmod; exact hmod
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, hm.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 1 + 4 * s + 1 = 2 + 4 * s by omega, hm.2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h9, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 5 - i) / 2; have hm := cycleEvenR2Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, hm.2.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 2 + 4 * s + 1 = 3 + 4 * s by omega, hm.2.2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h10, rfl⟩ | ⟨_, hp⟩
  · set s := (i - r - 1) / 2; have hm := cycleEvenR2Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, hm.2.2.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 3 + 4 * s + 1 = 4 + 4 * s by omega, hm.2.2.2]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h11, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 4 - i) / 2; have hm := cycleEvenR2Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, hm.2.2.2]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev]
      by_cases hlast : s = (r - 6) / 2
      · rw [show 4 + 4 * s + 1 = 2 * r - 7 by omega, cycleEvenR2Raw_sub_seven hr]; omega
      · have hm2 := cycleEvenR2Raw_mid_vals (r := r) (s := s + 1) (by omega)
        rw [show 4 + 4 * s + 1 = 1 + 4 * (s + 1) by omega, hm2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h12, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_seven hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 2 * r - 7 + 1 = 2 * r - 6 by omega, cycleEvenR2Raw_sub_six hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h13, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_six hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 2 * r - 6 + 1 = 2 * r - 5 by omega, cycleEvenR2Raw_sub_five hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h14, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_five hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 2 * r - 5 + 1 = 2 * r - 4 by omega, cycleEvenR2Raw_sub_four hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h15, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_four hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 2 * r - 4 + 1 = 2 * r - 3 by omega, cycleEvenR2Raw_sub_three hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h16, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_sub_one hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_even_r_sub_two hr hev,
        show 2 * r - 1 + 1 = 2 * r by omega, cycleEvenR2Raw_two_r hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h17, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_two_r hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_even_r_sub_two hr hev, cycleEvenR2Raw_two_r_add_one hr]; omega
  exact absurd hp firstSome_nil_ne_some

private lemma generic_shift_relations {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r) (hj : j < 2 * r)
    (hij : i ≠ j) (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    let z := zigzagRaw r m
    1 ≤ d ∧ d ≤ 2 * r - 1 ∧ m ≤ 2 * r - 2 ∧ m ≠ 1 ∧ z < 2 * r ∧
      (d % 2 = 1 → z = r - 1 - d / 2 ∧ (i ≤ j → j = i + d) ∧ (j < i → j + 2 * r = i + d)) ∧
      (d % 2 = 0 → z = 2 * r - d / 2 ∧ (i ≤ j → j = i + d) ∧ (j < i → j + 2 * r = i + d)) := by
  dsimp only
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  have hd_lt : d < 2 * r := Nat.mod_lt _ (by omega)
  have hd_eq : d = if i ≤ j then j - i else j + 2 * r - i := by
    dsimp [d]
    by_cases hle : i ≤ j
    · rw [ite_eq_then hle, mod_two_r_sub_of_lt (by omega) (by omega)]; omega
    · rw [ite_eq_else hle, mod_two_r_eq_of_lt (by omega)]
  have hd1 : 1 ≤ d := by
    by_cases hle : i ≤ j
    · rw [ite_eq_then hle] at hd_eq; omega
    · rw [ite_eq_else hle] at hd_eq; omega
  have hm_lt : m < 2 * r := by dsimp [m]; split_ifs <;> omega
  have hm_ne1 : m ≠ 1 := by dsimp [m]; split_ifs <;> omega
  refine ⟨hd1, by omega, by dsimp [m]; split_ifs <;> omega, hm_ne1, zigzagRaw_lt hm_lt, ?_, ?_⟩
  · intro hodd
    have hm_even : m % 2 = 0 := by dsimp [m]; rw [ite_eq_then hodd]; omega
    rw [zigzagRaw_even hm_even]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [m]; rw [ite_eq_then hodd]; omega
    · intro hle; rw [ite_eq_then hle] at hd_eq; omega
    · intro hlt; rw [ite_eq_else (by omega)] at hd_eq; omega
  · intro hev
    have hm_odd : m % 2 ≠ 0 := by dsimp [m]; rw [ite_eq_else (by omega)]; omega
    rw [zigzagRaw_odd hm_odd]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [m]; rw [ite_eq_else (by omega)]; omega
    · intro hle; rw [ite_eq_then hle] at hd_eq; omega
    · intro hlt; rw [ite_eq_else (by omega)] at hd_eq; omega

private lemma evenPatch_none_unpack {r i j : ℕ} (hnone : evenPatchArcInv r i j = none) :
    ¬(i = r - 2 ∧ j = r - 1) ∧
    ¬(i = r - 1 ∧ j = r - 4) ∧
    ¬(i = 2 * r - 2 ∧ j = 2 * r - 1) ∧
    ¬(i + j = 2 * r - 4 ∧ i < r - 2 ∧ r ≤ j ∧ j < 2 * r - 2 ∧ (r - 4 - i) % 2 = 0) ∧
    ¬(i + j = 2 * r - 3 ∧ r ≤ i ∧ i < 2 * r - 2 ∧ j < r - 2 ∧ (i - r) % 2 = 0) ∧
    ¬(i + j = 2 * r - 2 ∧ 1 ≤ i ∧ i ≤ r - 3 ∧ r + 1 ≤ j ∧ j ≤ 2 * r - 3 ∧
      (r - 3 - i) % 2 = 0) ∧
    ¬(r + 1 ≤ i ∧ i ≤ 2 * r - 3 ∧ (i - r - 1) % 2 = 0 ∧
      j = (3 * r - 6 - 2 * ((i - r - 1) / 2)) % (2 * r)) ∧
    ¬(r ≤ i ∧ i ≤ 2 * r - 6 ∧ 1 ≤ j ∧ j ≤ r - 5 ∧ (i - r) % 2 = 0 ∧
      (i + j) % (2 * r) = 2 * r - 5) ∧
    ¬(i + j = 2 * r - 4 ∧ 1 ≤ i ∧ i ≤ r - 5 ∧ r + 1 ≤ j ∧ j ≤ 2 * r - 5 ∧
      (r - 5 - i) % 2 = 0) ∧
    ¬(i + j = 2 * r - 3 ∧ r + 1 ≤ i ∧ i ≤ 2 * r - 5 ∧ 2 ≤ j ∧ j ≤ r - 4 ∧
      (i - r - 1) % 2 = 0) ∧
    ¬(i + j = 2 * r - 2 ∧ 2 ≤ i ∧ i ≤ r - 4 ∧ r + 2 ≤ j ∧ j ≤ 2 * r - 4 ∧
      (r - 4 - i) % 2 = 0) ∧
    ¬(i = 2 * r - 4 ∧ j = 2 * r - 1) ∧
    ¬(i = 2 * r - 1 ∧ j = 2 * r - 3) ∧
    ¬(i = 2 * r - 3 ∧ j = 0) ∧
    ¬(i = 0 ∧ j = 2 * r - 2) ∧
    ¬(i = r - 1 ∧ j = r - 2) ∧
    ¬(i = r - 2 ∧ j = r - 3) := by
  dsimp [evenPatchArcInv, evenPatchTable] at hnone
  obtain ⟨h0, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h1, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h2, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h3, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h4, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h5, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h6, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h7, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h8, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h9, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h10, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h11, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h12, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h13, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h14, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h15, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h16, _⟩ := firstSome_cons_decide_eq_none hnone
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

private lemma mod_two_r_eq_cases {r x c : ℕ} (h : x % (2 * r) = c)
    (hx : x < 4 * r) : x = c ∨ x = 2 * r + c := by
  by_cases hlt : x < 2 * r
  · left; rw [mod_two_r_eq_of_lt hlt] at h; exact h
  · right; rw [mod_two_r_sub_of_lt (by omega) hx] at h; omega

private lemma evenPatchArcInv_t_ne_r_sub_one {r i j : ℕ} (hr : 4 ≤ r) (hev : r % 2 = 0)
    (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j)
    (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) (hnone : evenPatchArcInv r i j = none) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    (i + 2 * r - zigzagRaw r m) % (2 * r) ≠ r - 1 := by
  dsimp only
  obtain ⟨_, _, h2, _, h4, h5, _, _, _, h9, h10, _, _, h13, h14, h15, _⟩ :=
    evenPatch_none_unpack hnone
  obtain ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, hev_rel⟩ :=
    generic_shift_relations hr hi hj hij hd2
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  set z := zigzagRaw r m; clear_value m z; intro ht
  rcases mod_two_r_eq_cases ht (by omega) with hA | hB
  · by_cases hodd : d % 2 = 1
    · obtain ⟨hz, _, _⟩ := hodd_rel hodd; omega
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, hj_le, hj_lt⟩ := hev_rel hd_even
      have h_ij : i + j = 2 * r - 2 := by
        by_cases hle : i ≤ j
        · have := hj_le hle; omega
        · have := hj_lt (by omega); omega
      by_cases hi0 : i = 0
      · exact h14 ⟨hi0, by omega⟩
      · by_cases hpar : (r - 3 - i) % 2 = 0
        · exact h5 ⟨h_ij, by omega, by omega, by omega, by omega, hpar⟩
        · exact h10 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hodd : d % 2 = 1
    · obtain ⟨hz, hj_le, hj_lt⟩ := hodd_rel hodd
      by_cases hd_one : d = 1
      · have := hj_le (by omega)
        exact h2 ⟨by omega, by omega⟩
      · have h_ij : i + j = 2 * r - 3 := by
          by_cases hle : i ≤ j
          · have := hj_le hle; omega
          · have := hj_lt (by omega); omega
        by_cases hi_r1 : i = r - 1
        · exact h15 ⟨hi_r1, by omega⟩
        · by_cases hi_last : i = 2 * r - 3
          · exact h13 ⟨hi_last, by omega⟩
          · have hi_ge : r ≤ i := by omega
            by_cases hpar : (i - r) % 2 = 0
            · exact h4 ⟨h_ij, hi_ge, by omega, by omega, hpar⟩
            · exact h9 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, _, _⟩ := hev_rel hd_even; omega

private lemma evenPatchArcInv_t_ne_r_sub_two {r i j : ℕ} (hr : 4 ≤ r) (hev : r % 2 = 0)
    (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j)
    (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) (hnone : evenPatchArcInv r i j = none) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    (i + 2 * r - zigzagRaw r m) % (2 * r) ≠ r - 2 := by
  dsimp only
  obtain ⟨_, h1, _, h3, _, _, h6, h7, h8, _, _, h11, h12, _, _, _, h16⟩ :=
    evenPatch_none_unpack hnone
  obtain ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, hev_rel⟩ :=
    generic_shift_relations hr hi hj hij hd2
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  set z := zigzagRaw r m; clear_value m z; intro ht
  rcases mod_two_r_eq_cases ht (by omega) with hA | hB
  · by_cases hodd : d % 2 = 1
    · obtain ⟨hz, _, _⟩ := hodd_rel hodd; omega
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, hj_le, hj_lt⟩ := hev_rel hd_even
      have h_ij : i + j = 2 * r - 4 := by
        by_cases hle : i ≤ j
        · have := hj_le hle; omega
        · have := hj_lt (by omega); omega
      by_cases hpar : (r - 4 - i) % 2 = 0
      · exact h3 ⟨h_ij, by omega, by omega, by omega, hpar⟩
      · exact h8 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hodd : d % 2 = 1
    · obtain ⟨hz, hj_le, hj_lt⟩ := hodd_rel hodd
      by_cases hd_one : d = 1
      · have := hj_le (by omega)
        have hmod_j : j = (3 * r - 6 - 2 * ((i - r - 1) / 2)) % (2 * r) := by
          rw [mod_two_r_eq_of_lt (by omega)]; omega
        exact h6 ⟨by omega, by omega, by omega, hmod_j⟩
      · by_cases hd_three : d = 3
        · have := hj_le (by omega)
          exact h11 ⟨by omega, by omega⟩
        · by_cases hd_top : d = 2 * r - 1
          · have := hj_lt (by omega)
            exact h16 ⟨by omega, by omega⟩
          · have h_ij : i + j = 2 * r - 5 := by
              by_cases hle : i ≤ j
              · have := hj_le hle; omega
              · have := hj_lt (by omega); omega
            by_cases hi_r1 : i = r - 1
            · exact h1 ⟨hi_r1, by omega⟩
            · have hi_r : r ≤ i := by omega
              have hj_r5 : j ≤ r - 5 := by omega
              by_cases hpar : (i - r) % 2 = 0
              · have hmod : (i + j) % (2 * r) = 2 * r - 5 := by
                  rw [h_ij, mod_two_r_eq_of_lt (by omega)]
                exact h7 ⟨hi_r, by omega, by omega, hj_r5, hpar, hmod⟩
              · have hi_ge : r + 1 ≤ i := by
                  by_cases hi_eq_r : i = r
                  · subst hi_eq_r; simp at hpar
                  · omega
                have hmod_j : j = (3 * r - 6 - 2 * ((i - r - 1) / 2)) % (2 * r) := by
                  rw [mod_two_r_sub_of_lt (by omega) (by omega)]; omega
                exact h6 ⟨hi_ge, by omega, by omega, hmod_j⟩
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, _, hj_lt⟩ := hev_rel hd_even
      have := hj_lt (by omega)
      exact h12 ⟨by omega, by omega⟩

private lemma evenPatchArcInv_t_top_le {r i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j)
    (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) (hnone : evenPatchArcInv r i j = none) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    (i + 2 * r - zigzagRaw r m) % (2 * r) = 2 * r - 1 → m ≤ 2 * r - 3 := by
  dsimp only
  obtain ⟨h0, _⟩ := evenPatch_none_unpack hnone
  have hrel := generic_shift_relations hr hi hj hij hd2
  rcases hrel with ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, _⟩
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  intro ht
  by_contra hm_gt
  have hm_eq : m = 2 * r - 2 := by omega
  have hd1_eq : d = 1 := by
    dsimp [m] at hm_eq
    split_ifs at hm_eq with hodd <;> omega
  have hd_odd : d % 2 = 1 := by omega
  obtain ⟨hz, hj_le, _⟩ := hodd_rel hd_odd
  have hzeq : zigzagRaw r m = r - 1 := by omega
  rcases mod_two_r_eq_cases ht (by omega) with hA | hB
  · have := hj_le (by omega)
    exact h0 ⟨by omega, by omega⟩
  · omega

/-! ### Right inverse for odd patched interior arcs (`r % 2 = 1`) -/

private lemma cycleOddN1Raw_mid_vals {r s : ℕ} (hs : 6 + 4 * s + 3 ≤ 2 * r - 1) :
    cycleOddN1Raw r (6 + 4 * s) = r - 5 - 2 * s ∧
      cycleOddN1Raw r (7 + 4 * s) = r + 1 + 2 * s ∧
      cycleOddN1Raw r (8 + 4 * s) = r - 4 - 2 * s ∧
      cycleOddN1Raw r (9 + 4 * s) = r + 2 + 2 * s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cycleOddN1Raw_mid (by omega) (by omega), ite_eq_then (by omega)]; omega
  · rw [cycleOddN1Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_then (by omega)]
    omega
  · rw [cycleOddN1Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_then (by omega)]
    omega
  · rw [cycleOddN1Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega)]
    omega

private lemma cycleOddR2Raw_mid_pair1 {r s : ℕ} (hs : 5 + 4 * s ≤ 2 * r - 5) :
    cycleOddR2Raw r (4 + 4 * s) = r - 3 - 2 * s ∧
      cycleOddR2Raw r (5 + 4 * s) = r + 1 + 2 * s := by
  refine ⟨?_, ?_⟩
  · rw [cycleOddR2Raw_mid (by omega) (by omega), ite_eq_then (by omega)]; omega
  · rw [cycleOddR2Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_then (by omega)]
    omega

private lemma cycleOddR2Raw_mid_pair2 {r s : ℕ} (hs : 7 + 4 * s ≤ 2 * r - 5) :
    cycleOddR2Raw r (6 + 4 * s) = r - 6 - 2 * s ∧
      cycleOddR2Raw r (7 + 4 * s) = r + 2 + 2 * s := by
  refine ⟨?_, ?_⟩
  · rw [cycleOddR2Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_then (by omega)]
    omega
  · rw [cycleOddR2Raw_mid (by omega) (by omega), ite_eq_else (by omega), ite_eq_else (by omega),
      ite_eq_else (by omega)]
    omega

private def oddPatchTable (r i j : ℕ) : List (Bool × (ℕ × ℕ)) :=
  let N := 2 * r
  [ (decide (i = r ∧ j = r - 2), (r - 1, 1)),
    (decide (i = r - 2 ∧ j = r - 1), (r - 1, 2)),
    (decide (i = r - 1 ∧ j = r - 2), (N - 1, 2)),
    (decide (i = r - 2 ∧ j = r - 3), (N - 1, 3)),
    (decide (i = r - 3 ∧ j = r), (N - 1, 4)),
    (decide (i = r ∧ j = r - 5), (N - 1, 5)),
    (decide (i = N - 2 ∧ j = N - 1), (N - 1, N)),
    (decide (i + j = N - 4 ∧ i ≤ r - 5 ∧ r + 1 ≤ j ∧ j ≤ N - 4 ∧ (r - 5 - i) % 2 = 0),
      (N - 1, 6 + 4 * ((r - 5 - i) / 2))),
    (decide (i + j = N - 3 ∧ r + 1 ≤ i ∧ i ≤ N - 4 ∧ 1 ≤ j ∧ j ≤ r - 4 ∧ (i - r - 1) % 2 = 0),
      (N - 1, 7 + 4 * ((i - r - 1) / 2))),
    (decide (i + j = N - 2 ∧ 1 ≤ i ∧ i ≤ r - 4 ∧ r + 2 ≤ j ∧ j ≤ N - 3 ∧ (r - 4 - i) % 2 = 0),
      (N - 1, 8 + 4 * ((r - 4 - i) / 2))),
    (decide (r + 2 ≤ i ∧ i ≤ N - 3 ∧ (i - r - 2) % 2 = 0 ∧
        j = (3 * r - 7 - 2 * ((i - r - 2) / 2)) % N),
      (N - 1, 9 + 4 * ((i - r - 2) / 2))),
    (decide (i = r - 1 ∧ j = r - 4), (r - 2, 1)),
    (decide (i = r - 4 ∧ j = r), (r - 2, 2)),
    (decide (i = r ∧ j = r - 3), (r - 2, 3)),
    (decide (i = N - 1 ∧ j = N - 3), (r - 2, N - 4)),
    (decide (i = N - 3 ∧ j = 0), (r - 2, N - 3)),
    (decide (i = 0 ∧ j = N - 2), (r - 2, N - 2)),
    (decide (i + j = N - 2 ∧ 2 ≤ i ∧ i ≤ r - 3 ∧ r + 1 ≤ j ∧ j ≤ N - 4 ∧ (r - 3 - i) % 2 = 0),
      (r - 2, 4 + 4 * ((r - 3 - i) / 2))),
    (decide (i = N - 4 ∧ j = N - 1), (r - 2, N - 5)),
    (decide (r + 1 ≤ i ∧ i ≤ N - 4 ∧ 1 ≤ j ∧ j ≤ r - 6 ∧ (i - r - 1) % 2 = 0 ∧ (i + j) % N = N - 5),
      (r - 2, 5 + 4 * ((i - r - 1) / 2))),
    (decide (i + j = N - 4 ∧ 1 ≤ i ∧ i ≤ r - 6 ∧ r + 2 ≤ j ∧ j ≤ N - 5 ∧ (r - 6 - i) % 2 = 0),
      (r - 2, 6 + 4 * ((r - 6 - i) / 2))),
    (decide (i + j = N - 3 ∧ r + 2 ≤ i ∧ i ≤ N - 5 ∧ 2 ≤ j ∧ j ≤ r - 5 ∧ (i - r - 2) % 2 = 0),
      (r - 2, 7 + 4 * ((i - r - 2) / 2))) ]

private def oddPatchArcInv (r i j : ℕ) : Option (ℕ × ℕ) :=
  firstSome (oddPatchTable r i j)

private lemma oddPatchArcInv_spec {r i j : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hi : i < 2 * r) (hj : j < 2 * r) {p : ℕ × ℕ} (hp : oddPatchArcInv r i j = some p) :
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  dsimp [oddPatchArcInv, oddPatchTable] at hp
  rcases firstSome_cons_decide_eq_some hp with ⟨h1, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_one hr hodd, cycleOddR1Raw_other (by omega) (by omega),
        cycleOddR1Idx_one, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_r_sub_one hr hodd, cycleOddR1Raw_other (by omega) (by omega),
        cycleOddR1Idx_two, zigzagRaw_even (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h2, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_one hr hodd, cycleOddR1Raw_other (by omega) (by omega),
        cycleOddR1Idx_two, zigzagRaw_even (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_r_sub_one hr hodd, cycleOddR1Raw_other (by omega) (by omega),
        cycleOddR1Idx_three, zigzagRaw_odd (by omega), mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h3, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_two]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_three]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h4, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_three]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_four]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h5, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_four]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_five]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h6, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_five]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_two_r_sub_one hr hodd]
      have hm0 := (cycleOddN1Raw_mid_vals (r := r) (s := 0) (by omega)).1
      rw [show (5 : ℕ) + 1 = 6 + 4 * 0 by omega, hm0]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h7, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_two_r hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_two_r_sub_one hr hodd, cycleOddN1Raw_two_r_add_one hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h8, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 5 - i) / 2; have hm := cycleOddN1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, hm.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_two_r_sub_one hr hodd,
        show 6 + 4 * s + 1 = 7 + 4 * s by omega, hm.2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h9, rfl⟩ | ⟨_, hp⟩
  · set s := (i - r - 1) / 2; have hm := cycleOddN1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, hm.2.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_two_r_sub_one hr hodd,
        show 7 + 4 * s + 1 = 8 + 4 * s by omega, hm.2.2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h10, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 4 - i) / 2; have hm := cycleOddN1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, hm.2.2.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_two_r_sub_one hr hodd,
        show 8 + 4 * s + 1 = 9 + 4 * s by omega, hm.2.2.2]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h11, rfl⟩ | ⟨_, hp⟩
  · set s := (i - r - 2) / 2; have hm := cycleOddN1Raw_mid_vals (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_two_r_sub_one hr hodd, hm.2.2.2]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_two_r_sub_one hr hodd]
      by_cases hlast : s = (r - 5) / 2
      · rw [show 9 + 4 * s + 1 = 2 * r by omega, cycleOddN1Raw_two_r hr, h11.2.2.2,
          mod_two_r_eq_of_lt (by omega)]
        omega
      · have hm2 := cycleOddN1Raw_mid_vals (r := r) (s := s + 1) (by omega)
        rw [show 9 + 4 * s + 1 = 6 + 4 * (s + 1) by omega, hm2.1, h11.2.2.2,
          mod_two_r_sub_of_lt (by omega) (by omega)]
        omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h12, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_one]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_two]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h13, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_two]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega),
        tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_three]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h14, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_three]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd]
      have hm0 := (cycleOddR2Raw_mid_pair1 (r := r) (s := 0) (by omega)).1
      rw [show (3 : ℕ) + 1 = 4 + 4 * 0 by omega, hm0]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h15, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_sub_four hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 2 * r - 4 + 1 = 2 * r - 3 by omega, cycleOddR2Raw_sub_three hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h16, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_sub_three hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 2 * r - 3 + 1 = 2 * r - 2 by omega, cycleOddR2Raw_sub_two hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h17, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, cycleOddR2Raw_sub_two hr]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 2 * r - 2 + 1 = 2 * r - 1 by omega, cycleOddR2Raw_sub_one hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h18, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 3 - i) / 2; have hm := cycleOddR2Raw_mid_pair1 (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, hm.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 4 + 4 * s + 1 = 5 + 4 * s by omega, hm.2]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h18b, rfl⟩ | ⟨_, hp⟩
  · refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd]
      have hml := (cycleOddR2Raw_mid_pair1 (r := r) (s := (r - 5) / 2) (by omega)).2
      rw [show 2 * r - 5 = 5 + 4 * ((r - 5) / 2) by omega, hml]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 2 * r - 5 + 1 = 2 * r - 4 by omega, cycleOddR2Raw_sub_four hr]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h19, rfl⟩ | ⟨_, hp⟩
  · rcases h19 with ⟨h19a, h19b, h19c, h19d, h19e, hmod⟩
    set s := (i - r - 1) / 2; have hm := cycleOddR2Raw_mid_pair1 (r := r) (s := s) (by omega)
    have hs2 : 2 * s = i - r - 1 := by omega
    have hlt_ij : i + j < 2 * r := by
      by_contra hge
      rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hmod
      omega
    have hsum : i + j = 2 * r - 5 := by
      rw [mod_two_r_eq_of_lt hlt_ij] at hmod; exact hmod
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, hm.2]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd]
      have hm2 := cycleOddR2Raw_mid_pair2 (r := r) (s := s) (by omega)
      rw [show 5 + 4 * s + 1 = 6 + 4 * s by omega, hm2.1]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h20, rfl⟩ | ⟨_, hp⟩
  · set s := (r - 6 - i) / 2; have hm := cycleOddR2Raw_mid_pair2 (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, hm.1]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 6 + 4 * s + 1 = 7 + 4 * s by omega, hm.2]; omega
  rcases firstSome_cons_decide_eq_some hp with ⟨h21, rfl⟩ | ⟨_, hp⟩
  · set s := (i - r - 2) / 2; have hm := cycleOddR2Raw_mid_pair2 (r := r) (s := s) (by omega)
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_odd_r_sub_two hr hodd, hm.2]; omega
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_odd_r_sub_two hr hodd,
        show 7 + 4 * s + 1 = 4 + 4 * (s + 1) by omega,
        cycleOddR2Raw_mid (by omega) (by omega), ite_eq_then (by omega)]
      omega
  exact absurd hp firstSome_nil_ne_some

private lemma oddPatch_none_unpack {r i j : ℕ} (hnone : oddPatchArcInv r i j = none) :
    ¬(i = r ∧ j = r - 2) ∧
    ¬(i = r - 2 ∧ j = r - 1) ∧
    ¬(i = r - 1 ∧ j = r - 2) ∧
    ¬(i = r - 2 ∧ j = r - 3) ∧
    ¬(i = r - 3 ∧ j = r) ∧
    ¬(i = r ∧ j = r - 5) ∧
    ¬(i = 2 * r - 2 ∧ j = 2 * r - 1) ∧
    ¬(i + j = 2 * r - 4 ∧ i ≤ r - 5 ∧ r + 1 ≤ j ∧ j ≤ 2 * r - 4 ∧ (r - 5 - i) % 2 = 0) ∧
    ¬(i + j = 2 * r - 3 ∧ r + 1 ≤ i ∧ i ≤ 2 * r - 4 ∧ 1 ≤ j ∧ j ≤ r - 4 ∧
      (i - r - 1) % 2 = 0) ∧
    ¬(i + j = 2 * r - 2 ∧ 1 ≤ i ∧ i ≤ r - 4 ∧ r + 2 ≤ j ∧ j ≤ 2 * r - 3 ∧
      (r - 4 - i) % 2 = 0) ∧
    ¬(r + 2 ≤ i ∧ i ≤ 2 * r - 3 ∧ (i - r - 2) % 2 = 0 ∧
      j = (3 * r - 7 - 2 * ((i - r - 2) / 2)) % (2 * r)) ∧
    ¬(i = r - 1 ∧ j = r - 4) ∧
    ¬(i = r - 4 ∧ j = r) ∧
    ¬(i = r ∧ j = r - 3) ∧
    ¬(i = 2 * r - 1 ∧ j = 2 * r - 3) ∧
    ¬(i = 2 * r - 3 ∧ j = 0) ∧
    ¬(i = 0 ∧ j = 2 * r - 2) ∧
    ¬(i + j = 2 * r - 2 ∧ 2 ≤ i ∧ i ≤ r - 3 ∧ r + 1 ≤ j ∧ j ≤ 2 * r - 4 ∧
      (r - 3 - i) % 2 = 0) ∧
    ¬(i = 2 * r - 4 ∧ j = 2 * r - 1) ∧
    ¬(r + 1 ≤ i ∧ i ≤ 2 * r - 4 ∧ 1 ≤ j ∧ j ≤ r - 6 ∧ (i - r - 1) % 2 = 0 ∧
      (i + j) % (2 * r) = 2 * r - 5) ∧
    ¬(i + j = 2 * r - 4 ∧ 1 ≤ i ∧ i ≤ r - 6 ∧ r + 2 ≤ j ∧ j ≤ 2 * r - 5 ∧
      (r - 6 - i) % 2 = 0) ∧
    ¬(i + j = 2 * r - 3 ∧ r + 2 ≤ i ∧ i ≤ 2 * r - 5 ∧ 2 ≤ j ∧ j ≤ r - 5 ∧
      (i - r - 2) % 2 = 0) := by
  dsimp [oddPatchArcInv, oddPatchTable] at hnone
  obtain ⟨h0, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h1, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h2, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h3, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h4, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h5, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h6, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h7, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h8, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h9, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h10, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h11, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h12, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h13, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h14, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h15, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h16, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h17, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h18, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h19, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h20, hnone⟩ := firstSome_cons_decide_eq_none hnone
  obtain ⟨h21, _⟩ := firstSome_cons_decide_eq_none hnone
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21⟩

private lemma oddPatchArcInv_t_ne_r_sub_one {r i j : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j)
    (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) (hnone : oddPatchArcInv r i j = none) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    (i + 2 * r - zigzagRaw r m) % (2 * r) ≠ r - 1 := by
  dsimp only
  obtain ⟨_, _, h2, _, _, _, h6, _, h8, h9, _, _, _, h13, _, h15, h16, h17, _, _, _, h21⟩ :=
    oddPatch_none_unpack hnone
  have hrel := generic_shift_relations (by omega) hi hj hij hd2
  rcases hrel with ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, hev_rel⟩
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  set z := zigzagRaw r m
  clear_value m z
  intro ht
  rcases mod_two_r_eq_cases ht (by omega) with hA | hB
  · by_cases hd_odd : d % 2 = 1
    · obtain ⟨hz, _, _⟩ := hodd_rel hd_odd; omega
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, hj_le, hj_lt⟩ := hev_rel hd_even
      have h_ij : i + j = 2 * r - 2 := by
        by_cases hle : i ≤ j
        · have := hj_le hle; omega
        · have := hj_lt (by omega); omega
      by_cases hi0 : i = 0
      · exact h16 ⟨hi0, by omega⟩
      · by_cases hi_r3 : i = r - 3
        · exact h17 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
        · by_cases hpar : (r - 4 - i) % 2 = 0
          · exact h9 ⟨h_ij, by omega, by omega, by omega, by omega, hpar⟩
          · have hi1 : i ≠ 1 := by intro h; subst h; omega
            exact h17 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hd_odd : d % 2 = 1
    · obtain ⟨hz, hj_le, hj_lt⟩ := hodd_rel hd_odd
      by_cases hd_one : d = 1
      · have := hj_le (by omega)
        exact h6 ⟨by omega, by omega⟩
      · have h_ij : i + j = 2 * r - 3 := by
          by_cases hle : i ≤ j
          · have := hj_le hle; omega
          · have := hj_lt (by omega); omega
        by_cases hi_r1 : i = r - 1
        · exact h2 ⟨hi_r1, by omega⟩
        · by_cases hi_r : i = r
          · exact h13 ⟨hi_r, by omega⟩
          · by_cases hi_last : i = 2 * r - 3
            · exact h15 ⟨hi_last, by omega⟩
            · have hi_ge : r + 1 ≤ i := by omega
              by_cases hpar : (i - r - 1) % 2 = 0
              · exact h8 ⟨h_ij, hi_ge, by omega, by omega, by omega, hpar⟩
              · exact h21 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, _, _⟩ := hev_rel hd_even; omega

private lemma oddPatchArcInv_t_ne_r_sub_two {r i j : ℕ} (hr : 5 ≤ r) (hodd : r % 2 = 1)
    (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j)
    (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) (hnone : oddPatchArcInv r i j = none) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    (i + 2 * r - zigzagRaw r m) % (2 * r) ≠ r - 2 := by
  dsimp only
  obtain ⟨_, _, _, h3, _, h5, _, h7, _, _, h10, h11, h12, _, h14, _, _, _, h18, h19, h20, _⟩ :=
    oddPatch_none_unpack hnone
  have hrel := generic_shift_relations (by omega) hi hj hij hd2
  rcases hrel with ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, hev_rel⟩
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  set z := zigzagRaw r m
  clear_value m z
  intro ht
  rcases mod_two_r_eq_cases ht (by omega) with hA | hB
  · by_cases hd_odd : d % 2 = 1
    · obtain ⟨hz, _, _⟩ := hodd_rel hd_odd; omega
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, hj_le, hj_lt⟩ := hev_rel hd_even
      have h_ij : i + j = 2 * r - 4 := by
        by_cases hle : i ≤ j
        · have := hj_le hle; omega
        · have := hj_lt (by omega); omega
      by_cases hi_r4 : i = r - 4
      · exact h12 ⟨hi_r4, by omega⟩
      · by_cases hpar : (r - 5 - i) % 2 = 0
        · exact h7 ⟨h_ij, by omega, by omega, by omega, hpar⟩
        · have hi0' : i ≠ 0 := by intro h; subst h; omega
          exact h20 ⟨h_ij, by omega, by omega, by omega, by omega, by omega⟩
  · by_cases hd_odd : d % 2 = 1
    · obtain ⟨hz, hj_le, hj_lt⟩ := hodd_rel hd_odd
      by_cases hd_one : d = 1
      · have := hj_le (by omega)
        have hmod_j : j = (3 * r - 7 - 2 * ((i - r - 2) / 2)) % (2 * r) := by
          rw [mod_two_r_eq_of_lt (by omega)]; omega
        exact h10 ⟨by omega, by omega, by omega, hmod_j⟩
      · by_cases hd_three : d = 3
        · have := hj_le (by omega)
          exact h18 ⟨by omega, by omega⟩
        · by_cases hd_top : d = 2 * r - 1
          · have := hj_lt (by omega)
            exact h3 ⟨by omega, by omega⟩
          · have h_ij : i + j = 2 * r - 5 := by
              by_cases hle : i ≤ j
              · have := hj_le hle; omega
              · have := hj_lt (by omega); omega
            by_cases hi_r1 : i = r - 1
            · exact h11 ⟨hi_r1, by omega⟩
            · by_cases hi_r : i = r
              · exact h5 ⟨hi_r, by omega⟩
              · have hi_ge1 : r + 1 ≤ i := by omega
                by_cases hpar19 : (i - r - 1) % 2 = 0
                · have hmod : (i + j) % (2 * r) = 2 * r - 5 := by
                    rw [h_ij, mod_two_r_eq_of_lt (by omega)]
                  exact h19 ⟨hi_ge1, by omega, by omega, by omega, hpar19, hmod⟩
                · have hi_ge2 : r + 2 ≤ i := by
                    by_cases hi_r1' : i = r + 1
                    · subst hi_r1'; omega
                    · omega
                  have hmod_j : j = (3 * r - 7 - 2 * ((i - r - 2) / 2)) % (2 * r) := by
                    rw [mod_two_r_sub_of_lt (by omega) (by omega)]; omega
                  exact h10 ⟨hi_ge2, by omega, by omega, hmod_j⟩
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, _, hj_lt⟩ := hev_rel hd_even
      have := hj_lt (by omega)
      exact h14 ⟨by omega, by omega⟩

private lemma oddPatchArcInv_t_top_le {r i j : ℕ} (hr : 5 ≤ r)
    (hi : i < 2 * r) (hj : j < 2 * r) (hij : i ≠ j)
    (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) (hnone : oddPatchArcInv r i j = none) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    (i + 2 * r - zigzagRaw r m) % (2 * r) = 2 * r - 1 → m ≤ 2 * r - 5 := by
  dsimp only
  obtain ⟨h0, h1, _, _, h4, _⟩ := oddPatch_none_unpack hnone
  have hrel := generic_shift_relations (by omega) hi hj hij hd2
  rcases hrel with ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, hev_rel⟩
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  intro ht
  by_contra hm_gt
  have hm_cases : m = 2 * r - 4 ∨ m = 2 * r - 3 ∨ m = 2 * r - 2 := by omega
  rcases hm_cases with hm4 | hm3 | hm2
  · have hd3 : d = 3 := by
      dsimp [m] at hm4
      split_ifs at hm4 with hd_odd <;> omega
    have hd_odd : d % 2 = 1 := by omega
    obtain ⟨hz, hj_le, _⟩ := hodd_rel hd_odd
    have hzeq : zigzagRaw r m = r - 2 := by omega
    rcases mod_two_r_eq_cases ht (by omega) with hA | hB
    · have := hj_le (by omega)
      exact h4 ⟨by omega, by omega⟩
    · omega
  · have hd_eq : d = 2 * r - 2 := by
      dsimp [m] at hm3
      split_ifs at hm3 with hd_odd <;> omega
    have hd_even : d % 2 = 0 := by omega
    obtain ⟨hz, _, hj_lt⟩ := hev_rel hd_even
    have hzeq : zigzagRaw r m = r + 1 := by omega
    rcases mod_two_r_eq_cases ht (by omega) with hA | hB
    · have := hj_lt (by omega)
      exact h0 ⟨by omega, by omega⟩
    · omega
  · have hd1_eq : d = 1 := by
      dsimp [m] at hm2
      split_ifs at hm2 with hd_odd <;> omega
    have hd_odd : d % 2 = 1 := by omega
    obtain ⟨hz, hj_le, _⟩ := hodd_rel hd_odd
    have hzeq : zigzagRaw r m = r - 1 := by omega
    rcases mod_two_r_eq_cases ht (by omega) with hA | hB
    · have := hj_le (by omega)
      exact h1 ⟨by omega, by omega⟩
    · omega

/-! ### Generic zigzag fallback and full Tillson decomposition -/

private lemma generic_shift_hi_hj {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r) (hj : j < 2 * r)
    (hij : i ≠ j) (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2) :
    let d := (j + 2 * r - i) % (2 * r)
    let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
    let z := zigzagRaw r m
    let t := (i + 2 * r - z) % (2 * r)
    m ≤ 2 * r - 2 ∧ m ≠ 1 ∧ z < 2 * r ∧ t < 2 * r ∧
      (z + t) % (2 * r) = i ∧ (zigzagRaw r (m + 1) + t) % (2 * r) = j := by
  dsimp only
  have hrel := generic_shift_relations hr hi hj hij hd2
  rcases hrel with ⟨hd1, hd_hi, hm_hi, hm_ne1, hz_lt, hodd_rel, hev_rel⟩
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  set z := zigzagRaw r m
  have hz_step : (zigzagRaw r (m + 1) + 2 * r - z) % (2 * r) = d := by
    by_cases hd_odd : d % 2 = 1
    · obtain ⟨hz, _, _⟩ := hodd_rel hd_odd
      have hm1_odd : (m + 1) % 2 ≠ 0 := by dsimp [m]; rw [ite_eq_then hd_odd]; omega
      rw [zigzagRaw_odd hm1_odd]
      have hm1_val : (m + 1) / 2 = r - 1 - d / 2 := by dsimp [m]; rw [ite_eq_then hd_odd]; omega
      rw [hm1_val, hz, mod_two_r_sub_of_lt (by omega) (by omega)]; omega
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨hz, _, _⟩ := hev_rel hd_even
      have hm1_even : (m + 1) % 2 = 0 := by dsimp [m]; rw [ite_eq_else (by omega)]; omega
      rw [zigzagRaw_even hm1_even]
      have hm1_val : (m + 1) / 2 = d / 2 := by dsimp [m]; rw [ite_eq_else (by omega)]; omega
      rw [hm1_val, hz, mod_two_r_eq_of_lt (by omega)]; omega
  have hd_back : (i + d) % (2 * r) = j := by
    by_cases hd_odd : d % 2 = 1
    · obtain ⟨_, hj_le, hj_lt⟩ := hodd_rel hd_odd
      by_cases hle : i ≤ j
      · have := hj_le hle; rw [← this, mod_two_r_eq_of_lt hj]
      · have := hj_lt (by omega); rw [← this, mod_two_r_sub_of_lt (by omega) (by omega)]; omega
    · have hd_even : d % 2 = 0 := by omega
      obtain ⟨_, hj_le, hj_lt⟩ := hev_rel hd_even
      by_cases hle : i ≤ j
      · have := hj_le hle; rw [← this, mod_two_r_eq_of_lt hj]
      · have := hj_lt (by omega); rw [← this, mod_two_r_sub_of_lt (by omega) (by omega)]; omega
  have hlt1 := zigzagRaw_lt (r := r) (idx := m + 1) (by omega)
  clear hodd_rel hev_rel
  clear_value m z
  have hi_m : (z + (i + 2 * r - z) % (2 * r)) % (2 * r) = i := by
    by_cases hle : z ≤ i
    · have hmod_z : (i + 2 * r - z) % (2 * r) = i + 2 * r - z - 2 * r :=
        mod_two_r_sub_of_lt (by omega) (by omega)
      rw [hmod_z, show z + (i + 2 * r - z - 2 * r) = i by omega, mod_two_r_eq_of_lt hi]
    · have hmod_z : (i + 2 * r - z) % (2 * r) = i + 2 * r - z :=
        mod_two_r_eq_of_lt (by omega)
      rw [hmod_z, show z + (i + 2 * r - z) = 2 * r + i by omega,
        mod_two_r_sub_of_lt (by omega) (by omega)]
      omega
  refine ⟨hm_hi, hm_ne1, hz_lt, Nat.mod_lt _ (by omega), hi_m, ?_⟩
  have h1 : zigzagRaw r (m + 1) % (2 * r) = (z + d) % (2 * r) := by
    rw [mod_two_r_eq_of_lt hlt1]
    by_cases hzd : z + d < 2 * r
    · rw [mod_two_r_eq_of_lt hzd]
      by_cases hsub : zigzagRaw r (m + 1) + 2 * r - z < 2 * r
      · rw [mod_two_r_eq_of_lt hsub] at hz_step; omega
      · rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hz_step; omega
    · rw [mod_two_r_sub_of_lt (by omega) (by omega)]
      by_cases hsub : zigzagRaw r (m + 1) + 2 * r - z < 2 * r
      · rw [mod_two_r_eq_of_lt hsub] at hz_step; omega
      · rw [mod_two_r_sub_of_lt (by omega) (by omega)] at hz_step; omega
  set t := (i + 2 * r - z) % (2 * r)
  calc (zigzagRaw r (m + 1) + t) % (2 * r)
      = (zigzagRaw r (m + 1) % (2 * r) + t) % (2 * r) := (Nat.mod_add_mod _ _ _).symm
    _ = ((z + d) % (2 * r) + t) % (2 * r) := by rw [h1]
    _ = (z + d + t) % (2 * r) := Nat.mod_add_mod _ _ _
    _ = (z + t + d) % (2 * r) := by ring_nf
    _ = ((z + t) % (2 * r) + d) % (2 * r) := (Nat.mod_add_mod _ _ _).symm
    _ = (i + d) % (2 * r) := by rw [hi_m]
    _ = j := hd_back

private def genericZigzagArcInv (r i j : ℕ) : ℕ × ℕ :=
  let N := 2 * r
  let d := (j + N - i) % N
  let m := if d % 2 = 1 then N - 1 - d else d - 1
  let t := (i + N - zigzagRaw r m) % N
  if t = 0 then (0, m + 2)
  else if t = N - 1 then (if r % 2 = 0 then N - 1 else r - 1, if r % 2 = 0 then m + 3 else m + 5)
  else (t, if m = 0 then N else m - 1)

private lemma genericZigzagArcInv_spec {r i j : ℕ} (hr : 4 ≤ r) (hi : i < 2 * r) (hj : j < 2 * r)
    (hij : i ≠ j) (hd2 : (j + 2 * r - i) % (2 * r) ≠ 2)
    (ht_r1 :
      let d := (j + 2 * r - i) % (2 * r)
      let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
      (i + 2 * r - zigzagRaw r m) % (2 * r) ≠ r - 1)
    (ht_r2 :
      let d := (j + 2 * r - i) % (2 * r)
      let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
      (i + 2 * r - zigzagRaw r m) % (2 * r) ≠ r - 2)
    (ht_top :
      let d := (j + 2 * r - i) % (2 * r)
      let m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
      (i + 2 * r - zigzagRaw r m) % (2 * r) = 2 * r - 1 →
        m ≤ (if r % 2 = 0 then 2 * r - 3 else 2 * r - 5)) :
    let p := genericZigzagArcInv r i j
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  dsimp only [genericZigzagArcInv]
  have hsh := generic_shift_hi_hj hr hi hj hij hd2
  dsimp only at hsh
  rcases hsh with ⟨hm_hi, hm_ne1, hz_lt, ht_lt, hi_mod, hj_mod⟩
  set d := (j + 2 * r - i) % (2 * r)
  set m := if d % 2 = 1 then 2 * r - 1 - d else d - 1
  set t := (i + 2 * r - zigzagRaw r m) % (2 * r)
  have hlt1 := zigzagRaw_lt (r := r) (idx := m + 1) (by omega)
  have ht_r1' : t ≠ r - 1 := ht_r1
  have ht_r2' : t ≠ r - 2 := ht_r2
  have ht_top' : t = 2 * r - 1 → m ≤ (if r % 2 = 0 then 2 * r - 3 else 2 * r - 5) := ht_top
  clear ht_r1 ht_r2 ht_top
  clear_value d m t
  by_cases ht0 : t = 0
  · rw [ite_eq_then ht0]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [tillsonRaw_zero hr, cycleZeroRaw_other (by omega) (by omega),
        show m + 2 - 2 = m by omega]
      rw [ht0, Nat.add_zero, mod_two_r_eq_of_lt hz_lt] at hi_mod; exact hi_mod
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), tillsonRaw_zero hr,
        cycleZeroRaw_other (by omega) (by omega), show m + 2 + 1 - 2 = m + 1 by omega]
      rw [ht0, Nat.add_zero, mod_two_r_eq_of_lt hlt1] at hj_mod; exact hj_mod
  rw [ite_eq_else ht0]
  by_cases ht1 : t = 2 * r - 1
  · rw [ite_eq_then ht1]
    have hm_top := ht_top' ht1
    by_cases hev : r % 2 = 0
    · rw [ite_eq_then hev] at hm_top
      rw [ite_eq_then hev, ite_eq_then hev]
      by_cases hm0 : m = 0
      · subst hm0
        refine tillson_step_ok (by omega) (by omega) ?_ ?_
        · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
            cycleEvenN1Idx_three, ← ht1]
          exact hi_mod
        · rw [next_idx_eq (by omega), ite_eq_else (by omega),
            tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
            cycleEvenN1Idx_four, ← ht1]
          exact hj_mod
      · refine tillson_step_ok (by omega) (by omega) ?_ ?_
        · rw [tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
            cycleEvenN1Idx_ge_five (by omega), show m + 3 - 3 = m by omega, ← ht1]
          exact hi_mod
        · rw [next_idx_eq (by omega), ite_eq_else (by omega),
            tillsonRaw_even_two_r_sub_one hr hev, cycleEvenN1Raw_other (by omega) (by omega),
            cycleEvenN1Idx_ge_five (by omega), show m + 3 + 1 - 3 = m + 1 by omega, ← ht1]
          exact hj_mod
    · rw [ite_eq_else hev] at hm_top
      have hodd : r % 2 = 1 := by omega
      have hr5 : 5 ≤ r := by omega
      rw [ite_eq_else hev, ite_eq_else hev]
      by_cases hm0 : m = 0
      · subst hm0
        refine tillson_step_ok (by omega) (by omega) ?_ ?_
        · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
            cycleOddR1Idx_five, ← ht1]
          exact hi_mod
        · rw [next_idx_eq (by omega), ite_eq_else (by omega),
            tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
            cycleOddR1Idx_six, ← ht1]
          exact hj_mod
      · have hm_lt_5 : m + 5 < 2 * r + 2 := by clear * - hm_top hr5; omega
        refine tillson_step_ok (by omega) hm_lt_5 ?_ ?_
        · rw [tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
            cycleOddR1Idx_ge_seven (by omega), show m + 5 - 5 = m by omega, ← ht1]
          exact hi_mod
        · rw [next_idx_eq hm_lt_5, ite_eq_else (by clear * - hm_top hr5; omega),
            tillsonRaw_odd_r_sub_one hr5 hodd, cycleOddR1Raw_other (by omega) (by omega),
            cycleOddR1Idx_ge_seven (by omega), show m + 5 + 1 - 5 = m + 1 by omega, ← ht1]
          exact hj_mod
  rw [ite_eq_else ht1]
  have htill_gen : ∀ idx : ℕ, tillsonRaw r t idx = genericCycleRaw r t idx := by
    intro idx
    by_cases hev : r % 2 = 0
    · exact tillsonRaw_even_generic hev ht_lt.ne ht0 ht1 ht_r1' ht_r2' idx
    · exact tillsonRaw_odd_generic (by omega) ht_lt.ne ht0 ht_r1' ht1 ht_r2' idx
  by_cases hm0 : m = 0
  · rw [ite_eq_then hm0]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [htill_gen, genericCycleRaw_other (by omega) (by omega), genericCycleIdx_gt (by omega),
        show 2 * r - 2 * r = 0 by omega, ← hm0]
      exact hi_mod
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), htill_gen,
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_gt (by omega),
        show 2 * r + 1 - 2 * r = 1 by omega, show (1 : ℕ) = m + 1 by omega]
      exact hj_mod
  · rw [ite_eq_else hm0]
    refine tillson_step_ok (by omega) (by omega) ?_ ?_
    · rw [htill_gen, genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
        show m - 1 + 1 = m by omega]
      exact hi_mod
    · rw [next_idx_eq (by omega), ite_eq_else (by omega), htill_gen,
        genericCycleRaw_other (by omega) (by omega), genericCycleIdx_le (by omega),
        show m - 1 + 1 + 1 = m + 1 by omega]
      exact hj_mod

private def tillsonArcInvRaw (r i j : ℕ) : ℕ × ℕ :=
  let N := 2 * r
  if N ≤ i ∨ N ≤ j then
    endpointArcInv r i j
  else if (j + N - i) % N = 2 then
    dTwoArcInv r i
  else
    match (if r % 2 = 0 then evenPatchArcInv r i j else oddPatchArcInv r i j) with
    | some p => p
    | none => genericZigzagArcInv r i j

private lemma tillsonArcInvRaw_spec {r i j : ℕ} (hr : 4 ≤ r)
    (hi : i < 2 * r + 2) (hj : j < 2 * r + 2) (hij : i ≠ j) :
    let p := tillsonArcInvRaw r i j
    p.1 < 2 * r + 1 ∧ p.2 < 2 * r + 2 ∧
      tillsonRaw r p.1 p.2 = i ∧ tillsonRaw r p.1 ((p.2 + 1) % (2 * r + 2)) = j := by
  dsimp [tillsonArcInvRaw]
  by_cases hend : 2 * r ≤ i ∨ 2 * r ≤ j
  · rw [ite_eq_then hend]
    exact endpointArcInv_spec hr hi hj hij hend
  rw [ite_eq_else hend]
  have hiN : i < 2 * r := by omega
  have hjN : j < 2 * r := by omega
  by_cases hd2 : (j + 2 * r - i) % (2 * r) = 2
  · rw [ite_eq_then hd2]
    exact dTwoArcInv_spec hr hiN hjN hd2
  rw [ite_eq_else hd2]
  by_cases hev : r % 2 = 0
  · rw [ite_eq_then hev]
    cases hp : evenPatchArcInv r i j with
    | some p => exact evenPatchArcInv_spec hr hev hiN hjN hp
    | none =>
      exact genericZigzagArcInv_spec hr hiN hjN hij hd2
        (evenPatchArcInv_t_ne_r_sub_one hr hev hiN hjN hij hd2 hp)
        (evenPatchArcInv_t_ne_r_sub_two hr hev hiN hjN hij hd2 hp)
        (fun ht ↦ by
          rw [ite_eq_then hev]; exact evenPatchArcInv_t_top_le hr hiN hjN hij hd2 hp ht)
  · have hodd : r % 2 = 1 := by omega
    have hr5 : 5 ≤ r := by omega
    rw [ite_eq_else hev]
    cases hp : oddPatchArcInv r i j with
    | some p => exact oddPatchArcInv_spec hr5 hodd hiN hjN hp
    | none =>
      exact genericZigzagArcInv_spec hr hiN hjN hij hd2
        (oddPatchArcInv_t_ne_r_sub_one hr5 hodd hiN hjN hij hd2 hp)
        (oddPatchArcInv_t_ne_r_sub_two hr5 hodd hiN hjN hij hd2 hp)
        (fun ht ↦ by
          rw [ite_eq_else hev]; exact oddPatchArcInv_t_top_le hr5 hiN hjN hij hd2 hp ht)

/-! ### Tillson's theorem (`n = 2r + 2 ≥ 10`) and Lemma 6.2 (`\label{lem:hamilton}`) -/

/-- **Tillson's Decomposition Theorem (1980)** for all even orders $n = 2r + 2 \ge 10$ ($r \ge 4$):
the complete symmetric digraph $K^*_{2r+2}$ admits a decomposition into $2r + 1$ arc-disjoint
directed Hamiltonian cycles. -/
theorem exists_directedCycleCover_even_ge_ten (r : ℕ) (hr : 4 ≤ r) :
    ∃ π : Fin (2 * r + 1) → Equiv.Perm (Fin (2 * r + 2)),
      IsDirectedCycleCover (2 * r + 2) (2 * r + 1) 1 π := by
  refine ⟨tillsonDirPerm r hr, isDirectedCycleCover_one_of_rightInv (by omega) ?_
    (tillsonDirPerm r hr)
    (fun i j hij ↦
      let p := tillsonArcInvRaw r i.val j.val
      have hp := tillsonArcInvRaw_spec hr i.isLt j.isLt (Fin.val_ne_of_ne hij)
      (⟨p.1, hp.1⟩, ⟨p.2, hp.2.1⟩)) ?_⟩
  · zify
    rw [Nat.cast_sub (show 1 ≤ 2 * r + 2 by omega)]
    push_cast
    ring
  · intro i j hij
    have hp := tillsonArcInvRaw_spec hr i.isLt j.isLt (Fin.val_ne_of_ne hij)
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩
    · rw [tillsonDirPerm_apply_val]; exact hp.2.2.1
    · rw [tillsonDirPerm_apply_val, cycNext_val]; exact hp.2.2.2

/-- Directed Hamiltonian cycle decomposition of $K^*_{2r+2}$ for every $r \ge 3$ ($n \ge 8$). -/
theorem exists_directedCycleCover_even (r : ℕ) (hr : 3 ≤ r) :
    ∃ π : Fin (2 * r + 1) → Equiv.Perm (Fin (2 * r + 2)),
      IsDirectedCycleCover (2 * r + 2) (2 * r + 1) 1 π := by
  by_cases hr3 : r = 3
  · subst hr3; exact exists_directedCycleCover_eight
  · exact exists_directedCycleCover_even_ge_ten r (by omega)

/-- **Lemma 6.2 (`\label{lem:hamilton}`)** of `arXiv:2610.33653v1`: for every $n \ge 2$ with
$n \notin \{4, 6\}$, the complete symmetric digraph $K^*_n$ decomposes into $n - 1$ arc-disjoint
directed Hamiltonian cycles, while for $n = 6$ the doubled complete symmetric digraph $2 K^*_6$
decomposes into $10$ directed Hamiltonian cycles. -/
theorem lem_hamilton (n : ℕ) (hn : 2 ≤ n) :
    (n ≠ 4 → n ≠ 6 →
      ∃ π : Fin (n - 1) → Equiv.Perm (Fin n), IsDirectedCycleCover n (n - 1) 1 π) ∧
    (n = 6 →
      ∃ π : Fin 10 → Equiv.Perm (Fin 6), IsDirectedCycleCover 6 10 2 π) := by
  refine ⟨fun hn4 hn6 ↦ ?_, fun hn6 ↦ hn6 ▸ exists_directedCycleCover_six⟩
  by_cases hn2 : n = 2
  · subst hn2; exact exists_directedCycleCover_two
  by_cases hev : n % 2 = 0
  · obtain ⟨r, hr3, rfl⟩ : ∃ r, 3 ≤ r ∧ n = 2 * r + 2 := ⟨n / 2 - 1, by omega, by omega⟩
    have hsub : 2 * r + 2 - 1 = 2 * r + 1 := by omega
    obtain ⟨π, hπ⟩ := exists_directedCycleCover_even r hr3
    exact ⟨fun k ↦ π (k.cast hsub), fun i j hij ↦ hπ i j hij⟩
  · obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ n = 2 * k + 1 := ⟨n / 2, by omega, by omega⟩
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    obtain ⟨π, hπ⟩ := exists_directedCycleCover_odd k hk1
    exact ⟨fun p ↦ π (p.cast hsub), fun i j hij ↦ hπ i j hij⟩

end Papers.arxiv_2610_33653
