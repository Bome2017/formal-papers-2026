module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Harry Hylock, Karl Michael Schmidt, and Matthew C. Lettington, "Counts of Hamiltonian Paths and
Cycles for Complete Multipartite Graphs" (listed as "Enumerating Hamiltonian Paths and Cycles"
in source metadata), arXiv:2610.06644 (2026-10-05), https://arxiv.org/abs/2610.06644. Original
paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.RingTheory.MvPowerSeries.ExpLog
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2610_06644.Defs

/-!
# Enumeration of Boundary-Distinct and Circular Smirnov Words

This module proves the combinatorial word-counting identities of Section 3 of Hylock, Schmidt, and
Lettington (`arXiv:2610.06644v1`), linking boundary-distinct colored words (`tildeE`)
and circular Smirnov words (`tildeSmirnov`) to their closed-form binomial and
multinomial formulas and multivariate exponential generating functions inside
`namespace Papers.arxiv_2610_06644`:

1. **Same-endpoint subtraction and closed form for `tildeE`**:
   for any multiplicity vector `n : ι → ℕ` with `2 ≤ ∑ i, n i`, decomposing `List.coloredWords n`
   by equal versus distinct endpoints yields `tildeE_add_same_boundary_eq_multinomial`,
   the exact natural-number product identity `mul_tildeE_eq_nat`, the closed-form
   rational identity `tildeE_eq_tildeEFormula` (with real-cast corollary
   `tildeE_eq_tildeEFormula_real`), and the equivalent quadratic form
   `tildeEFormula_eq_tildeEQuadFormula`.
2. **Boundary-preserving collapsing and circular Smirnov enumeration**:
   specializing `List.card_filter_coloredWords_eq_sum_smirnovWords` to `(· ≠ ·)` proves the
   collapsing sum `tildeE_eq_sum_tildeSmirnov`, whence shifted multivariate binomial
   inversion (`Combinatorics.mv_binomial_inversion_one_le`) yields
   `tildeSmirnov_eq_tildeSmirnovAltFormula` and the explicit rational formula
   `tildeSmirnov_eq_tildeSmirnovFormula`.
3. **Exponential generating functions**:
   defining `tildeSmirnovEGF` and `tildeEEGF` in `MvPowerSeries ι A`
   over any commutative `ℚ`-algebra `A`, we link the collapsing identity to
   `MvPowerSeries.formalExp` via `tildeSmirnovEGF_mul_formalExp` and
   `mvPowerSeries_egf_tildeSmirnov_eq`.
4. **Concrete benchmarks**:
   explicit evaluations on `(1, 2, 1)`, `(1, 1)`, `(2, 1)`, and `(3, 2, 2)`.

## Main declarations

- `Papers.arxiv_2610_06644.tildeE_add_same_boundary_eq_multinomial`,
  `Papers.arxiv_2610_06644.mul_tildeE_eq_nat`,
  `Papers.arxiv_2610_06644.tildeE_eq_tildeEFormula_of_two_le_sum`,
  `Papers.arxiv_2610_06644.tildeE_eq_tildeEFormula`,
  `Papers.arxiv_2610_06644.tildeE_eq_tildeEFormula_real`,
  `Papers.arxiv_2610_06644.tildeEFormula_eq_tildeEQuadFormula_of_two_le_sum`,
  `Papers.arxiv_2610_06644.tildeEFormula_eq_tildeEQuadFormula`,
  `Papers.arxiv_2610_06644.tildeE_eq_tildeEQuadFormula`.
- `Papers.arxiv_2610_06644.tildeE_eq_sum_tildeSmirnov`,
  `Papers.arxiv_2610_06644.tildeSmirnov_eq_tildeSmirnovAltFormula`,
  `Papers.arxiv_2610_06644.tildeSmirnov_eq_tildeSmirnovFormula`.
- `Papers.arxiv_2610_06644.tildeSmirnovEGF`, `Papers.arxiv_2610_06644.tildeSmirnovEGF_def`,
  `Papers.arxiv_2610_06644.coeff_tildeSmirnovEGF`, `Papers.arxiv_2610_06644.tildeEEGF`,
  `Papers.arxiv_2610_06644.tildeEEGF_def`, `Papers.arxiv_2610_06644.coeff_tildeEEGF`,
  `Papers.arxiv_2610_06644.coeff_formalExp_smul_X`, `Papers.arxiv_2610_06644.formalExp_sum`,
  `Papers.arxiv_2610_06644.coeff_formalExp_smul_sum_X`,
  `Papers.arxiv_2610_06644.tildeSmirnovEGF_mul_formalExp`,
  `Papers.arxiv_2610_06644.mvPowerSeries_egf_tildeSmirnov_eq`.
- `Papers.arxiv_2610_06644.tildeE_witness_121`, `Papers.arxiv_2610_06644.tildeSmirnov_witness_121`,
  `Papers.arxiv_2610_06644.tildeSmirnov_witness_11`,
  `Papers.arxiv_2610_06644.tildeSmirnov_witness_21`,
  `Papers.arxiv_2610_06644.tildeSmirnov_witness_322`.

## Source correspondence

Corresponds to `HPCwithCMG.tex` (`arXiv:2610.06644v1`, Section 3):
- Lemma 1: `tildeE_add_same_boundary_eq_multinomial`, `mul_tildeE_eq_nat`,
  `tildeE_eq_tildeEFormula`, `tildeE_eq_tildeEFormula_real`.
- Remark 1 (after Lemma 1): `tildeEFormula_eq_tildeEQuadFormula`, `tildeE_eq_tildeEQuadFormula`.
- Eq. (3): `tildeE_eq_sum_tildeSmirnov`.
- Theorem 2 and its generating-function proof:
  `tildeSmirnov_eq_tildeSmirnovAltFormula`, `tildeSmirnov_eq_tildeSmirnovFormula`,
  `tildeSmirnovEGF`, `tildeEEGF`, `tildeSmirnovEGF_mul_formalExp`,
  `mvPowerSeries_egf_tildeSmirnov_eq`.
- Remark 3 (after Theorem 3, `\tilde e_{(3,2,2)} = 28`): `tildeSmirnov_witness_322`.
-/

@[expose] public section

open scoped Finset Nat
open Combinatorics

namespace Papers.arxiv_2610_06644

section BoundaryDistinctEnumeration

private lemma length_eq_sum_count {ι : Type*} [Fintype ι] [DecidableEq ι] (l : List ι) :
    l.length = ∑ i : ι, l.count i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, ih]
    simp only [List.count_cons, Finset.sum_add_distrib, beq_iff_eq]
    have hsum : ∑ i : ι, (if a = i then 1 else 0) = 1 := by
      rw [Finset.sum_boole]
      have hfilt : Finset.univ.filter (fun i : ι ↦ a = i) = {a} := by
        ext i
        simp [eq_comm]
      rw [hfilt, Finset.card_singleton, Nat.cast_one]
    omega

private lemma two_le_sum_of_one_le {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    2 ≤ ∑ i : ι, n i := by
  calc
    2 ≤ Fintype.card ι := hcard
    _ = ∑ _i : ι, 1 := by simp
    _ ≤ ∑ i : ι, n i := Finset.sum_le_sum fun i _ ↦ hn i

private lemma count_cons_concat_eq {ι : Type*} [DecidableEq ι]
    (a b : ι) (m : List ι) (j : ι) :
    ((a :: m) ++ [b]).count j =
      (if a = j then 1 else 0) + m.count j + (if b = j then 1 else 0) := by
  rw [List.count_append, List.count_cons, List.count_singleton]
  simp only [beq_iff_eq]
  omega

private lemma factorial_eq_mul_pred_mul_sub_two {m : ℕ} (hm : 2 ≤ m) :
    m ! = m * (m - 1) * (m - 2)! := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.add_sub_cancel_right]
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1, mul_assoc]

private lemma mul_multinomial_update_sub_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : 2 ≤ ∑ i, n i) {i : ι} (hi : 2 ≤ n i) :
    (∑ j, n j) * (∑ j, n j - 1) *
        Nat.multinomial Finset.univ (Function.update n i (n i - 2)) =
      Nat.multinomial Finset.univ n * (n i * (n i - 1)) := by
  let N := ∑ j : ι, n j
  let n' := Function.update n i (n i - 2)
  have hsum_n' : ∑ j : ι, n' j = N - 2 := by
    have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ n' (Finset.mem_univ i)
    have herase : ∑ j ∈ Finset.univ.erase i, n' j = ∑ j ∈ Finset.univ.erase i, n j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
    have hni' : n' i = n i - 2 := Function.update_self _ _ _
    rw [herase, hni'] at h2
    dsimp only [N]
    omega
  have hprod : ∏ j : ι, (n j)! = n i * (n i - 1) * ∏ j : ι, (n' j)! := by
    have h1 := Finset.mul_prod_erase Finset.univ (fun j ↦ (n j)!) (Finset.mem_univ i)
    have h2 := Finset.mul_prod_erase Finset.univ (fun j ↦ (n' j)!) (Finset.mem_univ i)
    have herase : ∏ j ∈ Finset.univ.erase i, (n' j)! = ∏ j ∈ Finset.univ.erase i, (n j)! :=
      Finset.prod_congr rfl fun j hj ↦ by
        dsimp only [n']
        rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    have hni' : (n' i)! = (n i - 2)! := by
      dsimp only [n']
      rw [Function.update_self]
    rw [herase, hni'] at h2
    rw [← h1, ← h2, factorial_eq_mul_pred_mul_sub_two hi]
    ring
  have hspec_n : (∏ j : ι, (n j)!) * Nat.multinomial Finset.univ n = N ! :=
    Nat.multinomial_spec Finset.univ n
  have hspec_n' : (∏ j : ι, (n' j)!) * Nat.multinomial Finset.univ n' = (N - 2)! := by
    rw [← hsum_n']
    exact Nat.multinomial_spec Finset.univ n'
  have hN_fac : N ! = N * (N - 1) * (N - 2)! := factorial_eq_mul_pred_mul_sub_two hn
  have hpos : 0 < ∏ j : ι, (n j)! := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    (∏ j : ι, (n j)!) * (N * (N - 1) * Nat.multinomial Finset.univ n')
        = n i * (n i - 1) *
            (N * (N - 1) * ((∏ j : ι, (n' j)!) * Nat.multinomial Finset.univ n')) := by
          rw [hprod]
          ring
    _ = n i * (n i - 1) * (N * (N - 1) * (N - 2)!) := by rw [hspec_n']
    _ = n i * (n i - 1) * N ! := by rw [hN_fac]
    _ = n i * (n i - 1) * ((∏ j : ι, (n j)!) * Nat.multinomial Finset.univ n) := by rw [hspec_n]
    _ = (∏ j : ι, (n j)!) * (Nat.multinomial Finset.univ n * (n i * (n i - 1))) := by ring

/-- **Same-endpoint subtraction identity (natural-number form)**: for any multiplicity vector
`n : ι → ℕ` of total length `2 ≤ ∑ i, n i`, the boundary-distinct count `tildeE n` plus the
same-endpoint arrangements `∑ i with 2 ≤ n i, multinomial univ (update n i (n i - 2))` equals
`Nat.multinomial Finset.univ n`. -/
theorem tildeE_add_same_boundary_eq_multinomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : 2 ≤ ∑ i, n i) :
    tildeE n + ∑ i : ι with 2 ≤ n i, Nat.multinomial Finset.univ (Function.update n i (n i - 2)) =
      Nat.multinomial Finset.univ n := by
  let S : Finset (List ι) := (List.coloredWords n).filter fun l ↦ l.head? = l.getLast?
  let F : ι → Finset (List ι) := fun i ↦
    (List.coloredWords n).filter fun l ↦ l.head? = some i ∧ l.getLast? = some i
  have hsplit := (List.coloredWords n).card_filter_add_card_filter_not
    (fun l : List ι ↦ l.head? ≠ l.getLast?)
  have hcard_cw : #(List.coloredWords n) = Nat.multinomial Finset.univ n :=
    List.card_coloredWords n
  have hS_eq : S = (Finset.univ.filter (fun i : ι ↦ 2 ≤ n i)).biUnion F := by
    ext l
    simp only [S, F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      List.mem_coloredWords_iff]
    constructor
    · rintro ⟨hl, hbd⟩
      have hlen : 2 ≤ l.length := by
        rw [length_eq_sum_count]
        simpa only [hl] using hn
      have hl_ne : l ≠ [] := by
        rw [← List.length_pos_iff_ne_nil]
        omega
      let a := l.head hl_ne
      let t := l.tail
      have ht_ne : t ≠ [] := by
        have hcons : a :: t = l := List.cons_head_tail hl_ne
        have hlt : t.length + 1 = l.length := by
          rw [← hcons, List.length_cons]
        rw [← List.length_pos_iff_ne_nil]
        omega
      let m := t.dropLast
      let b := t.getLast ht_ne
      have ht_eq : m ++ [b] = t := List.dropLast_append_getLast ht_ne
      have hl_eq : (a :: m) ++ [b] = l := by
        rw [List.cons_append, ht_eq]
        exact List.cons_head_tail hl_ne
      have hhead : l.head? = some a := by
        rw [← hl_eq, List.cons_append, List.head?_cons]
      have hlast : l.getLast? = some b := by
        rw [← hl_eq, List.getLast?_concat]
      have hab : a = b := by
        have hsome : (some a : Option ι) = some b := hhead.symm.trans (hbd.trans hlast)
        exact Option.some.inj hsome
      rw [← hab] at hlast
      refine ⟨a, ?_, hl, hhead, hlast⟩
      rw [← hl a, ← hl_eq, count_cons_concat_eq, ← hab]
      simp
    · rintro ⟨i, _, hl, hhead, hlast⟩
      exact ⟨hl, hhead.trans hlast.symm⟩
  have hdisj :
      Set.PairwiseDisjoint (Finset.univ.filter (fun i : ι ↦ 2 ≤ n i) : Set ι) F := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hli hlj
    have h1 := (Finset.mem_filter.mp hli).2.1
    have h2 := (Finset.mem_filter.mp hlj).2.1
    exact hij (Option.some.inj (h1.symm.trans h2))
  have hF_card : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ 2 ≤ n i),
      #(F i) = Nat.multinomial Finset.univ (Function.update n i (n i - 2)) := by
    intro i hi
    have hi2 : 2 ≤ n i := (Finset.mem_filter.mp hi).2
    rw [← List.card_coloredWords]
    refine (Finset.card_bij (fun m _ ↦ (i :: m) ++ [i]) ?_ ?_ ?_).symm
    · intro m hm
      rw [List.mem_coloredWords_iff] at hm
      rw [Finset.mem_filter, List.mem_coloredWords_iff]
      refine ⟨fun j ↦ ?_, ?_, ?_⟩
      · rw [count_cons_concat_eq, hm j]
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self]
          simp only [↓reduceIte]
          omega
        · rw [Function.update_of_ne hj, ite_eq_right (Ne.symm hj)]
          omega
      · rw [List.cons_append, List.head?_cons]
      · rw [List.getLast?_concat]
    · intro m₁ _ m₂ _ h
      have h1 := List.append_cancel_right h
      exact (List.cons.inj h1).2
    · intro l hl
      rcases Finset.mem_filter.mp hl with ⟨hl_cw, hhead, hlast⟩
      rw [List.mem_coloredWords_iff] at hl_cw
      have hlen : 2 ≤ l.length := by
        rw [length_eq_sum_count]
        simpa only [hl_cw] using hn
      have hl_ne : l ≠ [] := by
        rw [← List.length_pos_iff_ne_nil]
        omega
      have ha : l.head hl_ne = i := by
        have h1 : (l.head? : Option ι) = some (l.head hl_ne) := List.head?_eq_some_head hl_ne
        exact Option.some.inj (h1.symm.trans hhead)
      let t := l.tail
      have ht_ne : t ≠ [] := by
        have hcons : l.head hl_ne :: t = l := List.cons_head_tail hl_ne
        have hlt : t.length + 1 = l.length := by rw [← hcons, List.length_cons]
        rw [← List.length_pos_iff_ne_nil]
        omega
      let m := t.dropLast
      have hl_eq : (i :: m) ++ [t.getLast ht_ne] = l := by
        rw [List.cons_append, List.dropLast_append_getLast ht_ne, ← ha]
        exact List.cons_head_tail hl_ne
      have hb : t.getLast ht_ne = i := by
        have h1 : l.getLast? = some (t.getLast ht_ne) := by
          rw [← hl_eq, List.getLast?_concat]
        exact Option.some.inj (h1.symm.trans hlast)
      have hl_eq' : (i :: m) ++ [i] = l := by rwa [hb] at hl_eq
      refine ⟨m, ?_, hl_eq'⟩
      rw [List.mem_coloredWords_iff]
      intro j
      have hcnt := hl_cw j
      rw [← hl_eq', count_cons_concat_eq] at hcnt
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        simp only [↓reduceIte] at hcnt
        omega
      · rw [Function.update_of_ne hj]
        simp only [ite_eq_right (Ne.symm hj)] at hcnt
        omega
  have hS_card : #S = ∑ i : ι with 2 ≤ n i,
      Nat.multinomial Finset.univ (Function.update n i (n i - 2)) := by
    rw [hS_eq, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hF_card
  have hnot : (List.coloredWords n).filter (fun l ↦ ¬ l.head? ≠ l.getLast?) = S := by
    ext l
    simp [S]
  rw [tildeE_def, boundaryDistinctWords_def]
  rw [hnot, hS_card, hcard_cw] at hsplit
  exact hsplit

/-- **Exact natural-number clearing-denominators identity for `Combinatorics.tildeE`**:
for `2 ≤ ∑ i, n i`, multiplying `tildeE n` by `(∑ i, n i) * (∑ i, n i - 1)` equals
`Nat.multinomial Finset.univ n * ((∑ i, n i) * (∑ i, n i - 1) - ∑ i, n i * (n i - 1))`. -/
theorem mul_tildeE_eq_nat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : 2 ≤ ∑ i, n i) :
    (∑ i, n i) * (∑ i, n i - 1) * tildeE n =
      Nat.multinomial Finset.univ n *
        ((∑ i, n i) * (∑ i, n i - 1) - ∑ i, n i * (n i - 1)) := by
  let N := ∑ i : ι, n i
  have hadd := congrArg (fun x ↦ N * (N - 1) * x) (tildeE_add_same_boundary_eq_multinomial hn)
  rw [mul_add, Finset.mul_sum] at hadd
  have hsum_same :
      ∑ i : ι with 2 ≤ n i,
          N * (N - 1) * Nat.multinomial Finset.univ (Function.update n i (n i - 2)) =
        Nat.multinomial Finset.univ n * ∑ i : ι, n i * (n i - 1) := by
    calc
      ∑ i : ι with 2 ≤ n i,
          N * (N - 1) * Nat.multinomial Finset.univ (Function.update n i (n i - 2))
          = ∑ i : ι with 2 ≤ n i, Nat.multinomial Finset.univ n * (n i * (n i - 1)) :=
            Finset.sum_congr rfl fun i hi ↦
              mul_multinomial_update_sub_two hn (Finset.mem_filter.mp hi).2
      _ = Nat.multinomial Finset.univ n * ∑ i : ι with 2 ≤ n i, n i * (n i - 1) := by
            rw [Finset.mul_sum]
      _ = Nat.multinomial Finset.univ n * ∑ i : ι, n i * (n i - 1) := by
            congr 1
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · have hlt : n i < 2 := Nat.lt_of_not_le hi
              rcases (by omega : n i = 0 ∨ n i = 1) with h0 | h0 <;> simp [h0]
  have hle : ∑ i : ι, n i * (n i - 1) ≤ N * (N - 1) := by
    calc
      ∑ i : ι, n i * (n i - 1) ≤ ∑ i : ι, n i * (N - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ?_
        have hle_sum : n i ≤ N := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      _ = N * (N - 1) := by rw [← Finset.sum_mul]
  rw [hsum_same, mul_comm (N * (N - 1)) (Nat.multinomial Finset.univ n)] at hadd
  change N * (N - 1) * tildeE n =
    Nat.multinomial Finset.univ n * (N * (N - 1) - ∑ i : ι, n i * (n i - 1))
  rw [Nat.mul_sub_left_distrib (Nat.multinomial Finset.univ n) (N * (N - 1))
    (∑ i : ι, n i * (n i - 1))]
  omega

private lemma cast_mul_pred_eq {m : ℕ} :
    ((m * (m - 1) : ℕ) : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

/-- **Closed form for `Combinatorics.tildeE` under `2 ≤ ∑ i, n i`**:
`(tildeE n : ℚ) = tildeEFormula n`. -/
theorem tildeE_eq_tildeEFormula_of_two_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : 2 ≤ ∑ i, n i) :
    (tildeE n : ℚ) = tildeEFormula n := by
  have hnat := congrArg (Nat.cast (R := ℚ)) (mul_tildeE_eq_nat hn)
  have hle_sum : ∑ i : ι, n i * (n i - 1) ≤ (∑ i, n i) * (∑ i, n i - 1) := by
    calc
      ∑ i : ι, n i * (n i - 1) ≤ ∑ i : ι, n i * (∑ j, n j - 1) := by
        refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ ?_
        have hle_i : n i ≤ ∑ j, n j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      _ = (∑ i, n i) * (∑ i, n i - 1) := by rw [← Finset.sum_mul]
  have h1S : 1 ≤ ∑ i : ι, n i := by omega
  have hcast_S : ((∑ i : ι, n i - 1 : ℕ) : ℚ) = (∑ i : ι, (n i : ℚ)) - 1 := by
    rw [Nat.cast_sub h1S, Nat.cast_sum, Nat.cast_one]
  have hcast_prod :
      ((∑ i : ι, n i * (n i - 1) : ℕ) : ℚ) = ∑ i : ι, (n i : ℚ) * ((n i : ℚ) - 1) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ cast_mul_pred_eq
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle_sum, Nat.cast_mul,
    Nat.cast_sum, hcast_S, hcast_prod] at hnat
  have hS : (2 : ℚ) ≤ ∑ i : ι, (n i : ℚ) := by
    exact_mod_cast hn
  have hden : (∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1) ≠ 0 := by
    have h1 : (∑ i : ι, (n i : ℚ)) ≠ 0 := by linarith
    have h2 : (∑ i : ι, (n i : ℚ)) - 1 ≠ 0 := by linarith
    exact mul_ne_zero h1 h2
  rw [tildeEFormula_def]
  calc
    (tildeE n : ℚ)
        = ((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1) * (tildeE n : ℚ)) /
            ((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1)) :=
          (mul_div_cancel_left₀ _ hden).symm
    _ = ((Nat.multinomial Finset.univ n : ℚ) *
            ((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1) -
              ∑ i : ι, (n i : ℚ) * ((n i : ℚ) - 1))) /
            ((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1)) := by
          rw [hnat]
    _ = (Nat.multinomial Finset.univ n : ℚ) *
            (((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1) -
              ∑ i : ι, (n i : ℚ) * ((n i : ℚ) - 1)) /
              ((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1))) :=
          mul_div_assoc _ _ _
    _ = (Nat.multinomial Finset.univ n : ℚ) *
            (1 - (∑ i : ι, (n i : ℚ) * ((n i : ℚ) - 1)) /
              ((∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1))) := by
          rw [sub_div, div_self hden]

/-- **Enumeration of boundary-distinct colored words**:
for at least `2` colors (`2 ≤ Fintype.card ι`) and positive multiplicities `∀ i, 1 ≤ n i`,
`(tildeE n : ℚ) = tildeEFormula n`. -/
theorem tildeE_eq_tildeEFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (tildeE n : ℚ) = tildeEFormula n :=
  tildeE_eq_tildeEFormula_of_two_le_sum (two_le_sum_of_one_le hcard hn)

/-- Real-valued version of `Combinatorics.tildeE_eq_tildeEFormula`. -/
theorem tildeE_eq_tildeEFormula_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (tildeE n : ℝ) = (tildeEFormula n : ℝ) := by
  exact_mod_cast tildeE_eq_tildeEFormula hcard hn

/-- Quadratic reformulation of `Combinatorics.tildeEFormula` under `2 ≤ ∑ i, n i`. -/
theorem tildeEFormula_eq_tildeEQuadFormula_of_two_le_sum {ι : Type*} [Fintype ι]
    {n : ι → ℕ} (hn : 2 ≤ ∑ i, n i) :
    tildeEFormula n = tildeEQuadFormula n := by
  rw [tildeEFormula_def, tildeEQuadFormula_def]
  have hS : (2 : ℚ) ≤ ∑ i : ι, (n i : ℚ) := by exact_mod_cast hn
  have hden : (∑ i : ι, (n i : ℚ)) ^ 2 - ∑ i : ι, (n i : ℚ) ≠ 0 := by
    have h1 : (∑ i : ι, (n i : ℚ)) ≠ 0 := by linarith
    have h2 : (∑ i : ι, (n i : ℚ)) - 1 ≠ 0 := by linarith
    have hfac :
        (∑ i : ι, (n i : ℚ)) ^ 2 - ∑ i : ι, (n i : ℚ) =
          (∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  have hnum :
      ∑ i : ι, (n i : ℚ) * ((n i : ℚ) - 1) =
        (∑ i : ι, (n i : ℚ) ^ 2) - ∑ i : ι, (n i : ℚ) := by
    calc
      ∑ i : ι, (n i : ℚ) * ((n i : ℚ) - 1)
          = ∑ i : ι, ((n i : ℚ) ^ 2 - (n i : ℚ)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : ι, (n i : ℚ) ^ 2) - ∑ i : ι, (n i : ℚ) := by rw [Finset.sum_sub_distrib]
  have hden_eq :
      (∑ i : ι, (n i : ℚ)) * ((∑ i : ι, (n i : ℚ)) - 1) =
        (∑ i : ι, (n i : ℚ)) ^ 2 - ∑ i : ι, (n i : ℚ) := by ring
  rw [hnum, hden_eq, one_sub_div hden]
  congr 2
  ring

/-- For `2 ≤ Fintype.card ι` and `∀ i, 1 ≤ n i`, `tildeEFormula n = tildeEQuadFormula n`. -/
theorem tildeEFormula_eq_tildeEQuadFormula {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    tildeEFormula n = tildeEQuadFormula n :=
  tildeEFormula_eq_tildeEQuadFormula_of_two_le_sum (two_le_sum_of_one_le hcard hn)

/-- Quadratic closed form for `Combinatorics.tildeE` when `2 ≤ Fintype.card ι` and
`∀ i, 1 ≤ n i`. -/
theorem tildeE_eq_tildeEQuadFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (tildeE n : ℚ) = tildeEQuadFormula n :=
  (tildeE_eq_tildeEFormula hcard hn).trans (tildeEFormula_eq_tildeEQuadFormula hcard hn)

end BoundaryDistinctEnumeration

section CircularSmirnovCollapsing

/-- **Boundary-preserving collapsing identity**:
for every positive multiplicity vector `n : ι → ℕ`, the count `tildeE n` stratifies over circular
Smirnov words `tildeSmirnov k` for `1 ≤ k ≤ n` weighted by `∏ i, (n i - 1).choose (k i - 1)`. -/
theorem tildeE_eq_sum_tildeSmirnov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    tildeE n =
      ∑ k ∈ piIcc (fun _ ↦ 1) n, (∏ i, (n i - 1).choose (k i - 1)) * tildeSmirnov k := by
  rw [tildeE_def, boundaryDistinctWords_def,
    List.card_filter_coloredWords_eq_sum_smirnovWords hn (· ≠ ·)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tildeSmirnov_def, circularSmirnovWords_def]

/-- **Integer alternating-sign binomial inversion formula for `Combinatorics.tildeSmirnov`**:
for every positive multiplicity vector `n : ι → ℕ`,
`(tildeSmirnov n : ℤ) = tildeSmirnovAltFormula n`. -/
theorem tildeSmirnov_eq_tildeSmirnovAltFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (tildeSmirnov n : ℤ) = tildeSmirnovAltFormula n := by
  rw [tildeSmirnovAltFormula_def]
  refine mv_binomial_inversion_one_le
    (fun k ↦ (tildeSmirnov k : ℤ))
    (fun m ↦ (tildeE m : ℤ))
    (fun m hm ↦ ?_) hn
  have h := congrArg (Nat.cast (R := ℤ)) (tildeE_eq_sum_tildeSmirnov hm)
  simpa using h

/-- **Counting formula for circular Smirnov words**:
for at least `2` colors (`2 ≤ Fintype.card ι`) and positive multiplicities `∀ i, 1 ≤ n i`,
`(tildeSmirnov n : ℚ) = tildeSmirnovFormula n`. -/
theorem tildeSmirnov_eq_tildeSmirnovFormula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) {n : ι → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (tildeSmirnov n : ℚ) = tildeSmirnovFormula n := by
  have halt := congrArg (Int.cast (R := ℚ)) (tildeSmirnov_eq_tildeSmirnovAltFormula hn)
  rw [tildeSmirnovAltFormula_def] at halt
  rw [tildeSmirnovFormula_def]
  push_cast at halt
  rw [halt]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_piIcc] at hk
  have hpos : ∀ i, 1 ≤ n i - k i := fun i ↦ by
    have hki := (hk i).2
    have hni := hn i
    omega
  rw [tildeE_eq_tildeEFormula hcard hpos]

end CircularSmirnovCollapsing

section ExponentialGeneratingFunction

/-- Shifted multivariate exponential generating function of circular Smirnov word counts:
$\sum_{k \in \mathbb{N}_0^\iota} \tilde e_{1 + k} \frac{x^k}{k!}$. -/
noncomputable def tildeSmirnovEGF (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] : MvPowerSeries ι A :=
  fun k ↦ algebraMap ℚ A ((tildeSmirnov (fun i ↦ k i + 1) : ℚ) / ∏ i, ((k i)! : ℚ))

/-- Definitional unfolding of `Combinatorics.tildeSmirnovEGF`. -/
theorem tildeSmirnovEGF_def (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] :
    tildeSmirnovEGF ι A =
      fun k : ι →₀ ℕ ↦ algebraMap ℚ A ((tildeSmirnov (fun i ↦ k i + 1) : ℚ) / ∏ i, ((k i)! : ℚ)) :=
  rfl

/-- Coefficient extraction for `Combinatorics.tildeSmirnovEGF`. -/
@[simp, grind =]
theorem coeff_tildeSmirnovEGF (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (tildeSmirnovEGF ι A) =
      algebraMap ℚ A ((tildeSmirnov (fun i ↦ d i + 1) : ℚ) / ∏ i, ((d i)! : ℚ)) :=
  rfl

/-- Shifted multivariate exponential generating function of boundary-distinct colored word counts:
$\sum_{k \in \mathbb{N}_0^\iota} \tilde E_{1 + k} \frac{x^k}{k!}$. -/
noncomputable def tildeEEGF (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] : MvPowerSeries ι A :=
  fun k ↦ algebraMap ℚ A ((tildeE (fun i ↦ k i + 1) : ℚ) / ∏ i, ((k i)! : ℚ))

/-- Definitional unfolding of `Combinatorics.tildeEEGF`. -/
theorem tildeEEGF_def (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] :
    tildeEEGF ι A =
      fun k : ι →₀ ℕ ↦ algebraMap ℚ A ((tildeE (fun i ↦ k i + 1) : ℚ) / ∏ i, ((k i)! : ℚ)) :=
  rfl

/-- Coefficient extraction for `Combinatorics.tildeEEGF`. -/
@[simp, grind =]
theorem coeff_tildeEEGF (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d (tildeEEGF ι A) =
      algebraMap ℚ A ((tildeE (fun i ↦ d i + 1) : ℚ) / ∏ i, ((d i)! : ℚ)) :=
  rfl

/-- Coefficient formula for the single-variable scaled formal exponential
`MvPowerSeries.formalExp (c • MvPowerSeries.X i)`. -/
theorem coeff_formalExp_smul_X {σ A : Type*} [DecidableEq σ] [CommRing A] [Algebra ℚ A]
    (c : A) (i : σ) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.formalExp (c • MvPowerSeries.X i : MvPowerSeries σ A)) =
      if d = Finsupp.single i (d i) then algebraMap ℚ A (1 / ((d i)! : ℚ)) * c ^ (d i) else 0 := by
  have hsub : PowerSeries.HasSubst (c • MvPowerSeries.X i : MvPowerSeries σ A) :=
    PowerSeries.HasSubst.smul_X c i
  rw [MvPowerSeries.formalExp_def, PowerSeries.coeff_subst hsub]
  have hpow : ∀ n : ℕ,
      MvPowerSeries.coeff d ((c • MvPowerSeries.X i : MvPowerSeries σ A) ^ n) =
        if d = Finsupp.single i n then c ^ n else 0 := by
    intro n
    rw [MvPowerSeries.smul_eq_C_mul, mul_pow, ← map_pow, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_X_pow]
    split_ifs <;> simp
  by_cases hd : d = Finsupp.single i (d i)
  · rw [ite_eq_left hd, finsum_eq_single _ (d i)]
    · rw [hpow (d i), ite_eq_left hd, PowerSeries.coeff_exp, smul_eq_mul]
    · intro n hn
      have hne : d ≠ Finsupp.single i n := by
        intro heq
        apply hn
        have hcongr := congrArg (fun f : σ →₀ ℕ ↦ f i) heq
        simpa [Finsupp.single_eq_same] using hcongr.symm
      rw [hpow n, ite_eq_right hne, smul_zero]
  · rw [ite_eq_right hd, finsum_eq_zero_of_forall_eq_zero]
    intro n
    have hne : d ≠ Finsupp.single i n := by
      intro heq
      apply hd
      have hcongr := congrArg (fun f : σ →₀ ℕ ↦ f i) heq
      simp only [Finsupp.single_eq_same] at hcongr
      rw [hcongr]
      exact heq
    rw [hpow n, ite_eq_right hne, smul_zero]

/-- Multiplicativity of `MvPowerSeries.formalExp` over finite sums of constant-free series. -/
theorem formalExp_sum {ι σ A : Type*} [CommRing A] [Algebra ℚ A]
    (s : Finset ι) (g : ι → MvPowerSeries σ A)
    (hg : ∀ i ∈ s, MvPowerSeries.constantCoeff (g i) = 0) :
    MvPowerSeries.formalExp (∑ i ∈ s, g i) = ∏ i ∈ s, MvPowerSeries.formalExp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPowerSeries.formalExp_zero]
  | insert a s has ih =>
    have ha : MvPowerSeries.constantCoeff (g a) = 0 := hg a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, MvPowerSeries.constantCoeff (g i) = 0 :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum : MvPowerSeries.constantCoeff (∑ i ∈ s, g i) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero hs
    rw [Finset.sum_insert has, Finset.prod_insert has, MvPowerSeries.formalExp_add ha hsum, ih hs]

/-- Coefficient formula for `MvPowerSeries.formalExp (c • ∑ i : ι, MvPowerSeries.X i)`. -/
theorem coeff_formalExp_smul_sum_X {ι A : Type*} [Fintype ι]
    [CommRing A] [Algebra ℚ A] (c : A) (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.formalExp (c • ∑ i : ι, MvPowerSeries.X i : MvPowerSeries ι A)) =
      algebraMap ℚ A (1 / ∏ i : ι, ((d i)! : ℚ)) * c ^ (∑ i : ι, d i) := by
  classical
  have hsum :
      MvPowerSeries.formalExp (c • ∑ i : ι, MvPowerSeries.X i : MvPowerSeries ι A) =
        ∏ i : ι, MvPowerSeries.formalExp (c • MvPowerSeries.X i : MvPowerSeries ι A) := by
    rw [Finset.smul_sum]
    exact formalExp_sum Finset.univ _ fun i _ ↦ by
      rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  rw [hsum, MvPowerSeries.coeff_prod]
  let l₀ : ι →₀ (ι →₀ ℕ) := Finsupp.equivFunOnFinite.symm (fun i ↦ Finsupp.single i (d i))
  have hl₀_apply : ∀ i : ι, l₀ i = Finsupp.single i (d i) := fun i ↦ by
    simp [l₀]
  have hl₀_mem : l₀ ∈ Finset.finsuppAntidiag Finset.univ d := by
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    ext j
    simp [hl₀_apply]
  rw [Finset.sum_eq_single l₀]
  · calc
      ∏ i : ι, MvPowerSeries.coeff (l₀ i)
          (MvPowerSeries.formalExp (c • MvPowerSeries.X i : MvPowerSeries ι A))
          = ∏ i : ι, (algebraMap ℚ A (1 / ((d i)! : ℚ)) * c ^ (d i)) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            rw [coeff_formalExp_smul_X]
            simp [hl₀_apply i]
      _ = (∏ i : ι, algebraMap ℚ A (1 / ((d i)! : ℚ))) * (∏ i : ι, c ^ (d i)) :=
            Finset.prod_mul_distrib
      _ = algebraMap ℚ A (∏ i : ι, (((d i)! : ℚ)⁻¹)) * c ^ (∑ i : ι, d i) := by
            simp only [one_div]
            rw [map_prod, Finset.prod_pow_eq_pow_sum]
      _ = algebraMap ℚ A (1 / ∏ i : ι, ((d i)! : ℚ)) * c ^ (∑ i : ι, d i) := by
            rw [Finset.prod_inv_distrib, one_div]
  · intro l hl hne
    rw [Finset.mem_finsuppAntidiag] at hl
    have hex : ∃ j : ι, l j ≠ Finsupp.single j ((l j) j) := by
      by_contra hall
      push Not at hall
      apply hne
      ext i m
      have hi_sum := congrArg (fun f : ι →₀ ℕ ↦ f i) hl.1
      rw [Finset.sum_apply'] at hi_sum
      have hsingle_sum : ∑ j : ι, (l j) i = (l i) i := by
        rw [Finset.sum_eq_single i]
        · intro j _ hji
          rw [hall j, Finsupp.single_eq_of_ne hji.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsingle_sum] at hi_sum
      rw [hall i, hi_sum, hl₀_apply i]
    rcases hex with ⟨j, hj⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [coeff_formalExp_smul_X, ite_eq_right hj]
  · intro hl₀_nmem
    exact absurd hl₀_mem hl₀_nmem

private lemma coeff_formalExp_sum_X {ι A : Type*} [Fintype ι]
    [CommRing A] [Algebra ℚ A] (d : ι →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.formalExp (∑ i : ι, MvPowerSeries.X i : MvPowerSeries ι A)) =
      algebraMap ℚ A (1 / ∏ i : ι, ((d i)! : ℚ)) := by
  have h := coeff_formalExp_smul_sum_X (ι := ι) (1 : A) d
  simpa using h

/-- **Exponential generating function product identity**:
`tildeSmirnovEGF ι A * MvPowerSeries.formalExp (∑ i, X i) = tildeEEGF ι A`. -/
theorem tildeSmirnovEGF_mul_formalExp (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] :
    tildeSmirnovEGF ι A * MvPowerSeries.formalExp (∑ i : ι, MvPowerSeries.X i) = tildeEEGF ι A := by
  ext d
  rw [MvPowerSeries.coeff_mul, coeff_tildeEEGF]
  have hterm :
      (∑ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 (tildeSmirnovEGF ι A) *
            MvPowerSeries.coeff p.2 (MvPowerSeries.formalExp (∑ i : ι, MvPowerSeries.X i))) =
        algebraMap ℚ A
          ((∑ p ∈ Finset.antidiagonal d,
            (∏ i : ι, ((d i).choose (p.1 i) : ℚ)) * (tildeSmirnov (fun i ↦ p.1 i + 1) : ℚ)) /
              ∏ i : ι, ((d i)! : ℚ)) := by
    have hinner :
        ∀ p ∈ Finset.antidiagonal d,
          MvPowerSeries.coeff p.1 (tildeSmirnovEGF ι A) *
              MvPowerSeries.coeff p.2 (MvPowerSeries.formalExp (∑ i : ι, MvPowerSeries.X i)) =
            algebraMap ℚ A
              (((∏ i : ι, ((d i).choose (p.1 i) : ℚ)) * (tildeSmirnov (fun i ↦ p.1 i + 1) : ℚ)) /
                ∏ i : ι, ((d i)! : ℚ)) := by
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      rw [coeff_tildeSmirnovEGF, coeff_formalExp_sum_X, ← map_mul]
      refine RingHom.congr_arg _ ?_
      have hfac_eq :
          (∏ i : ι, ((p.1 i)! : ℚ)) * (∏ i : ι, ((p.2 i)! : ℚ)) *
              (∏ i : ι, ((d i).choose (p.1 i) : ℚ)) =
            ∏ i : ι, ((d i)! : ℚ) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hsum_i : p.1 i + p.2 i = d i := DFunLike.congr_fun hp i
        have hle_i : p.1 i ≤ d i := by omega
        have hsub_i : d i - p.1 i = p.2 i := by omega
        have hnat := Nat.choose_mul_factorial_mul_factorial hle_i
        rw [hsub_i] at hnat
        have hq := congrArg (Nat.cast (R := ℚ)) hnat
        push_cast at hq
        linarith
      have hp1_ne : (∏ i : ι, ((p.1 i)! : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hp2_ne : (∏ i : ι, ((p.2 i)! : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd_ne : (∏ i : ι, ((d i)! : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      rw [← hfac_eq]
      ring
    rw [Finset.sum_congr rfl hinner, ← map_sum]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [hterm]
  refine RingHom.congr_arg _ ?_
  congr 1
  have hsum_nat :
      (∑ p ∈ Finset.antidiagonal d,
          (∏ i : ι, (d i).choose (p.1 i)) * tildeSmirnov (fun i ↦ p.1 i + 1)) =
        tildeE (fun i ↦ d i + 1) := by
    rw [tildeE_eq_sum_tildeSmirnov (fun i ↦ by omega)]
    symm
    refine Finset.sum_bij'
      (fun k _ ↦
        (Finsupp.equivFunOnFinite.symm (fun i ↦ k i - 1),
          Finsupp.equivFunOnFinite.symm (fun i ↦ d i + 1 - k i)))
      (fun p _ i ↦ p.1 i + 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      rw [mem_piIcc] at hk
      rw [Finset.mem_antidiagonal]
      ext i
      simp only [Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
      have h1 := (hk i).1
      have h2 := (hk i).2
      omega
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      rw [mem_piIcc]
      intro i
      have hi : p.1 i + p.2 i = d i := DFunLike.congr_fun hp i
      omega
    · intro k hk
      rw [mem_piIcc] at hk
      ext i
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      have h1 := (hk i).1
      omega
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      ext i
      · simp
      · simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        have hi : p.1 i + p.2 i = d i := DFunLike.congr_fun hp i
        omega
    · intro k hk
      rw [mem_piIcc] at hk
      have hk_eq : (fun i ↦ (k i - 1) + 1) = k := funext fun i ↦ by
        have h1 := (hk i).1
        omega
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Nat.add_sub_cancel, hk_eq]
  have hq := congrArg (Nat.cast (R := ℚ)) hsum_nat
  push_cast at hq
  exact hq

/-- **Exponential generating function inversion identity**:
`tildeSmirnovEGF ι A = tildeEEGF ι A * MvPowerSeries.formalExp (- ∑ i : ι, MvPowerSeries.X i)`. -/
theorem mvPowerSeries_egf_tildeSmirnov_eq (ι A : Type*) [Fintype ι] [DecidableEq ι]
    [CommRing A] [Algebra ℚ A] :
    tildeSmirnovEGF ι A =
      tildeEEGF ι A * MvPowerSeries.formalExp (- ∑ i : ι, MvPowerSeries.X i) := by
  have hconst :
      MvPowerSeries.constantCoeff (∑ i : ι, (MvPowerSeries.X i : MvPowerSeries ι A)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ MvPowerSeries.constantCoeff_X i
  calc
    tildeSmirnovEGF ι A
        = tildeSmirnovEGF ι A *
            (MvPowerSeries.formalExp (∑ i : ι, MvPowerSeries.X i) *
              MvPowerSeries.formalExp (- ∑ i : ι, MvPowerSeries.X i)) := by
          rw [MvPowerSeries.formalExp_mul_neg_self hconst, mul_one]
    _ = (tildeSmirnovEGF ι A * MvPowerSeries.formalExp (∑ i : ι, MvPowerSeries.X i)) *
            MvPowerSeries.formalExp (- ∑ i : ι, MvPowerSeries.X i) := by
          rw [mul_assoc]
    _ = tildeEEGF ι A * MvPowerSeries.formalExp (- ∑ i : ι, MvPowerSeries.X i) := by
          rw [tildeSmirnovEGF_mul_formalExp]

end ExponentialGeneratingFunction

section Witnesses

private lemma piIcc_sum_fin_two {R : Type*} [AddCommMonoid R] (a b : Fin 2 → ℕ)
    (f : (Fin 2 → ℕ) → R) :
    ∑ k ∈ piIcc a b, f k =
      ∑ k₀ ∈ Finset.Icc (a 0) (b 0), ∑ k₁ ∈ Finset.Icc (a 1) (b 1), f ![k₀, k₁] := by
  rw [piIcc_def, ← Finset.sum_product']
  refine Finset.sum_bij'
    (fun k _ ↦ (k 0, k 1))
    (fun p _ ↦ ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk
    exact Finset.mem_product.mpr ⟨hk 0, hk 1⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, h1⟩
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact h0
    · exact h1
  · intro k _
    ext i
    fin_cases i <;> rfl
  · intro p _
    rfl
  · intro k _
    have hk : ![k 0, k 1] = k := by
      ext i
      fin_cases i <;> rfl
    rw [hk]

private lemma piIcc_sum_fin_three {R : Type*} [AddCommMonoid R] (a b : Fin 3 → ℕ)
    (f : (Fin 3 → ℕ) → R) :
    ∑ k ∈ piIcc a b, f k =
      ∑ k₀ ∈ Finset.Icc (a 0) (b 0),
        ∑ k₁ ∈ Finset.Icc (a 1) (b 1),
          ∑ k₂ ∈ Finset.Icc (a 2) (b 2), f ![k₀, k₁, k₂] := by
  rw [piIcc_def]
  simp_rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun k _ ↦ (k 0, (k 1, k 2)))
    (fun p _ ↦ ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [Fintype.mem_piFinset] at hk
    exact Finset.mem_product.mpr ⟨hk 0, Finset.mem_product.mpr ⟨hk 1, hk 2⟩⟩
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨h0, hp2⟩
    rcases Finset.mem_product.mp hp2 with ⟨h1, h2⟩
    rw [Fintype.mem_piFinset]
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro k _
    ext i
    fin_cases i <;> rfl
  · intro p _
    rfl
  · intro k _
    have hk : ![k 0, k 1, k 2] = k := by
      ext i
      fin_cases i <;> rfl
    rw [hk]

private lemma tildeE_fin_two_eq (a b res : ℕ)
    (h : 1 ≤ a ∧ 1 ≤ b ∧ (a + b) * (a + b - 1) * res =
      ((a + b)! / (a ! * b !)) * ((a + b) * (a + b - 1) - (a * (a - 1) + b * (b - 1)))) :
    tildeE (![a, b] : Fin 2 → ℕ) = res := by
  rcases h with ⟨ha, hb, hval⟩
  have hnat := mul_tildeE_eq_nat (n := ![a, b]) (by simp [Fin.sum_univ_two]; omega)
  rw [Nat.multinomial_univ_two] at hnat
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hnat
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) (hnat.trans hval.symm)

private lemma tildeEFormula_fin_two_eq (a b res : ℕ)
    (h : 1 ≤ a ∧ 1 ≤ b ∧ (a + b) * (a + b - 1) * res =
      ((a + b)! / (a ! * b !)) * ((a + b) * (a + b - 1) - (a * (a - 1) + b * (b - 1)))) :
    tildeEFormula (![a, b] : Fin 2 → ℕ) = (res : ℚ) := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by decide
  have hn : ∀ i : Fin 2, 1 ≤ (![a, b] : Fin 2 → ℕ) i := fun i ↦ by
    fin_cases i <;> [exact h.1; exact h.2.1]
  rw [← tildeE_eq_tildeEFormula hcard hn, tildeE_fin_two_eq a b res h]

private lemma tildeE_fin_three_eq (a b c res : ℕ)
    (h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (a + b + c) * (a + b + c - 1) * res =
      ((a + b + c)! / (a ! * b ! * c !)) *
        ((a + b + c) * (a + b + c - 1) - (a * (a - 1) + b * (b - 1) + c * (c - 1)))) :
    tildeE (![a, b, c] : Fin 3 → ℕ) = res := by
  rcases h with ⟨ha, hb, hc, hval⟩
  have hnat := mul_tildeE_eq_nat (n := ![a, b, c]) (by simp [Fin.sum_univ_three]; omega)
  rw [Nat.multinomial_univ_three] at hnat
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hnat
  have hnat' : (a + b + c) * (a + b + c - 1) * tildeE (![a, b, c] : Fin 3 → ℕ) =
      ((a + b + c)! / (a ! * b ! * c !)) *
        ((a + b + c) * (a + b + c - 1) - (a * (a - 1) + b * (b - 1) + c * (c - 1))) := by
    simpa only [← add_assoc] using hnat
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) (hnat'.trans hval.symm)

private lemma tildeEFormula_fin_three_eq (a b c res : ℕ)
    (h : 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ (a + b + c) * (a + b + c - 1) * res =
      ((a + b + c)! / (a ! * b ! * c !)) *
        ((a + b + c) * (a + b + c - 1) - (a * (a - 1) + b * (b - 1) + c * (c - 1)))) :
    tildeEFormula (![a, b, c] : Fin 3 → ℕ) = (res : ℚ) := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hn : ∀ i : Fin 3, 1 ≤ (![a, b, c] : Fin 3 → ℕ) i := fun i ↦ by
    fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2.1]
  rw [← tildeE_eq_tildeEFormula hcard hn, tildeE_fin_three_eq a b c res h]

/-- Concrete benchmark: `tildeE ![1, 2, 1] = 10`. -/
theorem tildeE_witness_121 : tildeE (![1, 2, 1] : Fin 3 → ℕ) = 10 :=
  tildeE_fin_three_eq 1 2 1 10 (by decide)

/-- Concrete benchmark: `tildeSmirnov ![1, 2, 1] = 4`. -/
theorem tildeSmirnov_witness_121 : tildeSmirnov (![1, 2, 1] : Fin 3 → ℕ) = 4 := by
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  have hn : ∀ i : Fin 3, 1 ≤ (![1, 2, 1] : Fin 3 → ℕ) i := by decide
  have hq := tildeSmirnov_eq_tildeSmirnovFormula hcard hn
  rw [tildeSmirnovFormula_def, piIcc_sum_fin_three] at hq
  have hIcc0 : Finset.Icc 0 ((![1, 2, 1] : Fin 3 → ℕ) 0 - 1) = {0} := by decide
  have hIcc1 : Finset.Icc 0 ((![1, 2, 1] : Fin 3 → ℕ) 1 - 1) = {0, 1} := by decide
  have hIcc2 : Finset.Icc 0 ((![1, 2, 1] : Fin 3 → ℕ) 2 - 1) = {0} := by decide
  rw [hIcc0, hIcc1, hIcc2] at hq
  simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hq
  have hsub : ∀ k₀ k₁ k₂ : ℕ,
      (fun i : Fin 3 ↦ (![1, 2, 1] : Fin 3 → ℕ) i - ![k₀, k₁, k₂] i) =
        ![1 - k₀, 2 - k₁, 1 - k₂] := fun k₀ k₁ k₂ ↦ by
    ext i; fin_cases i <;> rfl
  simp only [hsub] at hq
  norm_num at hq
  rw [tildeEFormula_fin_three_eq 1 2 1 10 (by decide),
    tildeEFormula_fin_three_eq 1 1 1 6 (by decide)] at hq
  norm_num at hq
  exact Nat.cast_injective hq

/-- Concrete benchmark: `tildeSmirnov ![1, 1] = 2`. -/
theorem tildeSmirnov_witness_11 : tildeSmirnov (![1, 1] : Fin 2 → ℕ) = 2 := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by decide
  have hn : ∀ i : Fin 2, 1 ≤ (![1, 1] : Fin 2 → ℕ) i := by decide
  have hq := tildeSmirnov_eq_tildeSmirnovFormula hcard hn
  rw [tildeSmirnovFormula_def, piIcc_sum_fin_two] at hq
  have hIcc0 : Finset.Icc 0 ((![1, 1] : Fin 2 → ℕ) 0 - 1) = {0} := by decide
  have hIcc1 : Finset.Icc 0 ((![1, 1] : Fin 2 → ℕ) 1 - 1) = {0} := by decide
  rw [hIcc0, hIcc1] at hq
  simp only [Finset.sum_singleton, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hq
  have hsub : (fun i : Fin 2 ↦ (![1, 1] : Fin 2 → ℕ) i - ![0, 0] i) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  rw [hsub, tildeEFormula_fin_two_eq 1 1 2 (by decide)] at hq
  norm_num at hq
  exact Nat.cast_injective hq

/-- Concrete vanishing benchmark: `tildeSmirnov ![2, 1] = 0`. -/
theorem tildeSmirnov_witness_21 : tildeSmirnov (![2, 1] : Fin 2 → ℕ) = 0 := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by decide
  have hn : ∀ i : Fin 2, 1 ≤ (![2, 1] : Fin 2 → ℕ) i := by decide
  have hq := tildeSmirnov_eq_tildeSmirnovFormula hcard hn
  rw [tildeSmirnovFormula_def, piIcc_sum_fin_two] at hq
  have hIcc0 : Finset.Icc 0 ((![2, 1] : Fin 2 → ℕ) 0 - 1) = {0, 1} := by decide
  have hIcc1 : Finset.Icc 0 ((![2, 1] : Fin 2 → ℕ) 1 - 1) = {0} := by decide
  rw [hIcc0, hIcc1] at hq
  simp only [Finset.sum_singleton, Finset.sum_insert, Finset.mem_singleton, zero_ne_one,
    not_false_eq_true, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hq
  have hsub : ∀ k₀ k₁ : ℕ,
      (fun i : Fin 2 ↦ (![2, 1] : Fin 2 → ℕ) i - ![k₀, k₁] i) = ![2 - k₀, 1 - k₁] :=
    fun k₀ k₁ ↦ by ext i; fin_cases i <;> rfl
  simp only [hsub] at hq
  norm_num at hq
  rw [tildeEFormula_fin_two_eq 2 1 2 (by decide),
    tildeEFormula_fin_two_eq 1 1 2 (by decide)] at hq
  norm_num at hq
  exact Nat.cast_injective hq

/-- Concrete benchmark for part sizes `(3, 2, 2)`: `tildeSmirnov ![3, 2, 2] = 28`. -/
theorem tildeSmirnov_witness_322 : tildeSmirnov (![3, 2, 2] : Fin 3 → ℕ) = 28 := by
  have hn : ∀ i : Fin 3, 1 ≤ (![3, 2, 2] : Fin 3 → ℕ) i := by decide
  have hz := tildeSmirnov_eq_tildeSmirnovAltFormula hn
  rw [tildeSmirnovAltFormula_def, piIcc_sum_fin_three] at hz
  have hIcc0 : Finset.Icc 0 ((![3, 2, 2] : Fin 3 → ℕ) 0 - 1) = {0, 1, 2} := by decide
  have hIcc1 : Finset.Icc 0 ((![3, 2, 2] : Fin 3 → ℕ) 1 - 1) = {0, 1} := by decide
  have hIcc2 : Finset.Icc 0 ((![3, 2, 2] : Fin 3 → ℕ) 2 - 1) = {0, 1} := by decide
  rw [hIcc0, hIcc1, hIcc2] at hz
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, zero_ne_one,
    OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, or_self, not_false_eq_true, Finset.sum_singleton,
    Fin.sum_univ_three, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hz
  have hsub : ∀ k₀ k₁ k₂ : ℕ,
      (fun i : Fin 3 ↦ (![3, 2, 2] : Fin 3 → ℕ) i - ![k₀, k₁, k₂] i) =
        ![3 - k₀, 2 - k₁, 2 - k₂] := fun k₀ k₁ k₂ ↦ by
    ext i; fin_cases i <;> rfl
  simp only [hsub] at hz
  rw [tildeE_fin_three_eq 3 2 2 160 (by decide), tildeE_fin_three_eq 3 1 2 44 (by decide),
    tildeE_fin_three_eq 3 2 1 44 (by decide), tildeE_fin_three_eq 3 1 1 14 (by decide),
    tildeE_fin_three_eq 2 2 2 72 (by decide), tildeE_fin_three_eq 2 1 2 24 (by decide),
    tildeE_fin_three_eq 2 2 1 24 (by decide), tildeE_fin_three_eq 1 2 2 24 (by decide),
    tildeE_fin_three_eq 2 1 1 10 (by decide), tildeE_fin_three_eq 1 1 2 10 (by decide),
    tildeE_fin_three_eq 1 2 1 10 (by decide), tildeE_fin_three_eq 1 1 1 6 (by decide)] at hz
  have hval : (tildeSmirnov (![3, 2, 2] : Fin 3 → ℕ) : ℤ) = 28 := by
    rw [hz]
    decide
  exact Int.ofNat.inj hval

end Witnesses

end Papers.arxiv_2610_06644
