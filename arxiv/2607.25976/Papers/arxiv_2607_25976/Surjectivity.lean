module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map of
   a symplectic column by decreasing the rank by one", arXiv:2607.25976,
   https://arxiv.org/abs/2607.25976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ReductionComposition
public import Papers.arxiv_2607_25976.ReductionSuffix

/-!
# Surjectivity and Explicit Inverse of Symplectic Column Reduction

This module formalizes Proposition `prop:surjective` of Olga Azenhas, *"The inverse reduction map
of a symplectic column by decreasing the rank by one"* (`arXiv:2607.25976`, Section 4.3), proving
that Watanabe's symplectic column reduction map `SymplecticTableau.redCol` surjects onto the
disjoint union of symplectic columns `BoundedSSYT (2 * n) (vertical t)` with
`t ≤ min l (2 * n - l)` and `Even (l - t)`, and constructing its two-sided inverse `invRedCol`.

## Main declarations

- `maxSuffixIntervalLenFinset`: finset-level length of the maximal contiguous suffix interval
  ending at `B.max'`.
- `invRedFinset`: recursive finset-level inverse reduction map (`l = 0`, rank `0`, rank `1`, and
  the 7-step reverse Watanabe composition for `2 ≤ |B|`).
- `invRedFinset_spec`, `invRedFinset_no_suffix_spec`, `invRedFinset_suffix_spec`: correctness and
  structural step characterizations for `invRedFinset`.
- `invRedCol`, `redCol_invRedCol`, `invRedCol_redCol`, `invRedCol_eq_of_redCol`: two-sided inverse
  and uniqueness on `BoundedSSYT (2 * n) (vertical l)`.
- `prop_surjective`, `invRedColEquiv`: surjectivity of `redCol` and bundled equivalence onto
  `BoundedSSYT (2 * n) (vertical l)`.
-/

public section

namespace Papers.arxiv_2607_25976

open Finset
open SymplecticTableau
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

/-! ### Part 1: Finset-level maximal suffix length and `invRedFinset` -/

private theorem max'_toColFinset_eq {m t : ℕ} (ht : 1 ≤ t) (T : BoundedSSYT m (vertical t))
    (hne : (toColFinset T).Nonempty) : (toColFinset T).max' hne = T.1 (t - 1) 0 := by
  have hcast : ∀ (k : ℕ) (hk : k + 1 = t) (G : BoundedSSYT m (vertical t)),
      (toColFinset G).max' (card_pos.mp (by rw [card_toColFinset G]; omega)) = G.1 k 0 := by
    rintro k rfl G
    exact max'_toColFinset G _
  exact hcast (t - 1) (by omega) T

/-- Maximal contiguous suffix interval length `r` of a finite subset `B ⊆ ℕ` ending at
`B.max'`, returning `0` when `B` is empty or has no `i < B.card` with `Icc (B.max' - i) B.max' ⊆ B`.
-/
def maxSuffixIntervalLenFinset (B : Finset ℕ) : ℕ :=
  if hne : B.Nonempty then
    let b_t := B.max' hne
    let S := (range B.card).filter fun i ↦ Icc (b_t - i) b_t ⊆ B
    if hS : S.Nonempty then S.max' hS else 0
  else 0

/-- Definitional formula for `maxSuffixIntervalLenFinset`. -/
theorem maxSuffixIntervalLenFinset_def (B : Finset ℕ) :
    maxSuffixIntervalLenFinset B =
      if hne : B.Nonempty then
        let b_t := B.max' hne
        let S := (range B.card).filter fun i ↦ Icc (b_t - i) b_t ⊆ B
        if hS : S.Nonempty then S.max' hS else 0
      else 0 := by rfl

/-- On a nonempty single-column tableau `b`, `maxSuffixIntervalLenFinset (toColFinset b)` agrees
with `maxSuffixIntervalLen b`. -/
theorem maxSuffixIntervalLenFinset_toColFinset {n t : ℕ} (ht : 1 ≤ t)
    (b : BoundedSSYT (2 * n) (vertical t)) :
    maxSuffixIntervalLenFinset (toColFinset b) = maxSuffixIntervalLen b := by
  have hne : (toColFinset b).Nonempty := card_pos.mp (by rw [card_toColFinset b]; omega)
  have hmax : (toColFinset b).max' hne = b.1 (t - 1) 0 := max'_toColFinset_eq ht b hne
  rw [maxSuffixIntervalLenFinset_def, maxSuffixIntervalLen_def]
  simp only [hne, ↓reduceDIte, card_toColFinset b, hmax]

/-- Exact specification of `maxSuffixIntervalLenFinset B` for a symplectic finset
`B ⊆ range (2 * n)` of cardinality `2 ≤ B.card` whose maximum is odd (`¬ Even b_t`) and
satisfies `b_t - 1 ∈ B`. -/
theorem maxSuffixIntervalLenFinset_spec {n : ℕ} {B : Finset ℕ} (hB_sub : B ⊆ range (2 * n))
    (hB_sym : IsSymplecticFinset B) (hcard : 2 ≤ B.card) (hne : B.Nonempty)
    (hodd : ¬ Even (B.max' hne)) (hpred : B.max' hne - 1 ∈ B) :
    let r := maxSuffixIntervalLenFinset B
    let b_t := B.max' hne
    1 ≤ r ∧ r < B.card ∧ 2 ≤ b_t - r ∧ Icc (b_t - r) b_t ⊆ B ∧ b_t - r - 1 ∉ B := by
  set b : BoundedSSYT (2 * n) (vertical B.card) := ofColFinset B hB_sub rfl
  have hne_b : (toColFinset b).Nonempty := by simpa [b] using hne
  have hmax : B.max' hne = b.1 (B.card - 1) 0 := by
    have h := max'_toColFinset_eq (by omega : 1 ≤ B.card) b hne_b
    simpa [b] using h
  have hodd_b : ¬ Even (b.1 (B.card - 1) 0) := by rwa [← hmax]
  have hpred_b : b.1 (B.card - 1) 0 - 1 ∈ toColFinset b := by
    simpa [b, ← hmax] using hpred
  have hb_sym : IsSymplectic b := (isSymplectic_ofColFinset_iff B hB_sub rfl).mpr hB_sym
  have hsp := maxSuffixIntervalLen_spec b hcard hb_sym hodd_b hpred_b
  have heq_r : maxSuffixIntervalLenFinset B = maxSuffixIntervalLen b := by
    simpa [b] using maxSuffixIntervalLenFinset_toColFinset (by omega : 1 ≤ B.card) b
  simpa only [b, toColFinset_ofColFinset, ← hmax, ← heq_r] using hsp

/-- Finset-level inverse of Watanabe's symplectic column reduction map at column length `l` and
alphabet `Fin (2 * n)`, defined recursively on `l` via closed forms for `|B| = 0, 1` and the
7-step reverse Watanabe composition for `2 ≤ |B|`. -/
def invRedFinset (n : ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => ∅
  | l' + 1, B =>
    if h0 : B.card = 0 then
      range (l' + 1)
    else if h1 : B.card = 1 then
      let hne : B.Nonempty := card_pos.mp (by omega)
      let x := B.min' hne
      let l1 := if ¬ Even x then min (x - 1) l' else min x l'
      let l2 := l' - l1
      range l1 ∪ {x} ∪
        if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2)
    else
      let hne : B.Nonempty := card_pos.mp (by
        by_contra! hle
        exact h0 (Nat.le_zero.mp hle))
      let b_t := B.max' hne
      let B' := B.erase b_t
      let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) B'
      let a_hat := invRedFinset n l' cd.1
      let kb := columnRMatrixFinset a_hat cd.2
      let miss := range (2 * n) \ kb.1
      let a_top := if hm : miss.Nonempty then paritySwap (miss.min' hm) else 0
      insert a_top kb.2

/-- Evaluates `invRedFinset n l ∅` as `Finset.range l`. -/
theorem invRedFinset_empty (n l : ℕ) : invRedFinset n l ∅ = range l := by
  cases l with
  | zero => simp [invRedFinset]
  | succ l' => simp [invRedFinset]

/-- Evaluates `invRedFinset n (l' + 1) {x}` using the explicit closed form for rank `1`. -/
theorem invRedFinset_singleton (n l' x : ℕ) :
    invRedFinset n (l' + 1) {x} =
      let l1 := if ¬ Even x then min (x - 1) l' else min x l'
      let l2 := l' - l1
      range l1 ∪ {x} ∪
        if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2) := by
  have hc0 : ({x} : Finset ℕ).card ≠ 0 := by simp
  have hc1 : ({x} : Finset ℕ).card = 1 := card_singleton x
  rw [invRedFinset, dite_eq_right hc0, dite_eq_left hc1]
  simp only [min'_singleton]

/-- Unfolds `invRedFinset n (l' + 1) B` in the inductive rank `2 ≤ B.card` regime as the 7-step
reverse Watanabe composition. -/
theorem invRedFinset_succ_of_two_le (n l' : ℕ) {B : Finset ℕ} (h2 : 2 ≤ B.card) :
    invRedFinset n (l' + 1) B =
      let hne : B.Nonempty := card_pos.mp (by omega)
      let b_t := B.max' hne
      let B' := B.erase b_t
      let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) B'
      let a_hat := invRedFinset n l' cd.1
      let kb := columnRMatrixFinset a_hat cd.2
      let miss := range (2 * n) \ kb.1
      let a_top := if hm : miss.Nonempty then paritySwap (miss.min' hm) else 0
      insert a_top kb.2 := by
  have hc0 : B.card ≠ 0 := by omega
  have hc1 : B.card ≠ 1 := by omega
  rw [invRedFinset, dite_eq_right hc0, dite_eq_right hc1]

private theorem paritySwap_of_even {x : ℕ} (hx : Even x) : paritySwap x = x + 1 := by
  rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

private theorem paritySwap_of_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x - 1 := by
  rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

private theorem miss_singleton_min' {m x : ℕ} (hx : x < m) :
    let miss := range m \ (range m).erase x
    ∃ hne : miss.Nonempty, miss.min' hne = x := by
  intro miss
  have hmiss : miss = {x} := by
    ext z
    simp only [miss, mem_sdiff, mem_range, mem_erase, mem_singleton]
    constructor
    · rintro ⟨hz, hnot⟩
      by_contra hne
      exact hnot ⟨hne, hz⟩
    · rintro rfl
      exact ⟨hx, fun h ↦ h.1 rfl⟩
  have hne : miss.Nonempty := hmiss ▸ singleton_nonempty x
  refine ⟨hne, ?_⟩
  simp_rw [hmiss]
  exact min'_singleton x

private theorem invRedFinset_card_one_spec {n l' x : ℕ} (hl' : l' + 1 ≤ 2 * n)
    (hle : 1 ≤ 2 * n - (l' + 1)) (hl_even : Even l') (hx : x < 2 * n) :
    let a := invRedFinset n (l' + 1) {x}
    a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = {x} := by
  intro a
  dsimp only [a]
  rw [invRedFinset_singleton]
  set l1 := if ¬ Even x then min (x - 1) l' else min x l'
  set l2 := l' - l1
  set S := range l1 ∪ {x} ∪ if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2)
  have hl1_le_x : l1 ≤ x := by
    dsimp only [l1]
    split_ifs <;> omega
  have hl1_le_l' : l1 ≤ l' := by
    dsimp only [l1]
    split_ifs <;> omega
  have hl1_even : Even l1 := by
    dsimp only [l1]
    by_cases hxo : ¬ Even x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxo h)]
      have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hxo (h0 ▸ Even.zero)
      have hx1_ev : Even (x - 1) := by rw [Nat.even_iff] at hxo ⊢; omega
      by_cases hle' : x - 1 ≤ l'
      · rwa [min_eq_left hle']
      · rwa [min_eq_right (le_of_not_ge hle')]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxo)]
      have hxe : Even x := not_not.mp hxo
      by_cases hle' : x ≤ l'
      · rwa [min_eq_left hle']
      · rwa [min_eq_right (le_of_not_ge hle')]
  have hl2_even : Even l2 := by
    rcases hl1_even with ⟨a1, ha1⟩
    rcases hl_even with ⟨a2, ha2⟩
    exact ⟨a2 - a1, by omega⟩
  have hdisj1 : Disjoint (range l1) ({x} : Finset ℕ) :=
    disjoint_singleton_right.mpr fun hm ↦ by have := mem_range.mp hm; omega
  have hdisj2 : Disjoint (range l1 ∪ {x})
      (if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2)) := by
    refine disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    have hzx : z ≤ x := by
      rcases mem_union.mp hz1 with hzr | hzs
      · exact (mem_range.mp hzr).le.trans hl1_le_x
      · exact (mem_singleton.mp hzs).le
    by_cases hx_odd : ¬ Even x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_odd h)] at hz2
      have := (mem_Icc.mp hz2).1
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_odd)] at hz2
      have := (mem_Icc.mp hz2).1
      omega
  have hcard_tail :
      (if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2)).card = l2 := by
    by_cases hx_odd : ¬ Even x
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_odd h), Nat.card_Icc]
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_odd), Nat.card_Icc]
      omega
  have hcard : S.card = l' + 1 := by
    dsimp only [S]
    rw [card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1, card_range, card_singleton,
      hcard_tail]
    omega
  have hsub : S ⊆ range (2 * n) := by
    intro z hz
    dsimp only [S] at hz
    rcases mem_union.mp hz with hzx | hzI
    · rcases mem_union.mp hzx with hzr | hzs
      · exact mem_range.mpr ((mem_range.mp hzr).trans_le (by omega))
      · rw [mem_singleton.mp hzs, mem_range]
        exact hx
    · have hl2_pos : 0 < l2 := by
        by_contra! h0
        have hl20 : l2 = 0 := by omega
        by_cases hx_odd : ¬ Even x
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_odd h), hl20, Nat.add_zero] at hzI
          have := mem_Icc.mp hzI
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_odd), hl20, Nat.add_zero] at hzI
          have := mem_Icc.mp hzI
          omega
      have hl1_lt : l1 < l' := by omega
      by_cases hx_odd : ¬ Even x
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_odd h)] at hzI
        have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hx_odd (h0 ▸ Even.zero)
        have hl1_eq : l1 = x - 1 := by
          dsimp only [l1] at hl1_lt ⊢
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_odd h)] at hl1_lt ⊢
          exact min_eq_left (by omega)
        have := mem_Icc.mp hzI
        exact mem_range.mpr (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_odd)] at hzI
        have hl1_eq : l1 = x := by
          dsimp only [l1] at hl1_lt ⊢
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_odd)] at hl1_lt ⊢
          exact min_eq_left (by omega)
        have := mem_Icc.mp hzI
        exact mem_range.mpr (by omega)
  have hred : redFinset S = {x} := by
    by_cases hl20 : l2 = 0
    · have hl1_eq : l1 = l' := by omega
      have hI_empty :
          (if ¬ Even x then Icc (x + 1) (x + l2) else Icc (x + 2) (x + 1 + l2)) = ∅ := by
        by_cases hx_odd : ¬ Even x
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx_odd h), hl20, Nat.add_zero]
          exact Icc_eq_empty (by omega)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_odd), hl20, Nat.add_zero]
          exact Icc_eq_empty (by omega)
      have hS_ins : S = insert x (range l') := by
        dsimp only [S]
        rw [hI_empty, union_empty, hl1_eq, union_comm, ← insert_eq]
      have hlt_x : ∀ z ∈ range l', z < x := fun z hz ↦ by
        have := mem_range.mp hz
        by_cases hxo : ¬ Even x
        · have hx1 : l' ≤ x - 1 := by
            dsimp only [l1] at hl1_eq
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxo h)] at hl1_eq
            exact hl1_eq ▸ min_le_left _ _
          omega
        · have hx0 : l' ≤ x := by
            dsimp only [l1] at hl1_eq
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxo)] at hl1_eq
            exact hl1_eq ▸ min_le_left _ _
          omega
      have hrem : remFinset (insert x (range l')) = range l' := by
        by_cases hxo : ¬ Even x
        · have hx1 : l' ≤ x - 1 := by
            dsimp only [l1] at hl1_eq
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxo h)] at hl1_eq
            exact hl1_eq ▸ min_le_left _ _
          rw [remFinset_insert_gt_not_pred hlt_x (by rw [mem_range]; omega),
            remFinset_range_of_even hl_even]
        · rw [remFinset_insert_gt_even hlt_x (not_not.mp hxo), remFinset_range_of_even hl_even]
      rw [hS_ins, redFinset_def, hrem]
      ext z
      simp only [mem_sdiff, mem_insert, mem_range, mem_singleton]
      have hnot : x ∉ range l' := fun hm ↦ lt_irrefl x (hlt_x x hm)
      rw [mem_range] at hnot
      omega
    · have hl2_ge : 2 ≤ l2 := by rcases hl2_even with ⟨k, hk⟩; omega
      have hl1_lt : l1 < l' := by omega
      have hl1_odd : ¬ Even (l' + 1) := by rw [Nat.even_iff] at hl_even ⊢; omega
      by_cases hxo : ¬ Even x
      · have hx_pos : 1 ≤ x := Nat.pos_of_ne_zero fun h0 ↦ hxo (h0 ▸ Even.zero)
        have hl1_eq : l1 = x - 1 := by
          dsimp only [l1] at hl1_lt ⊢
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxo h)] at hl1_lt ⊢
          exact min_eq_left (by omega)
        have hx_l2 : x + l2 = l' + 1 := by omega
        have hS_eq : S = range (x - 1) ∪ Icc x (l' + 1) := by
          dsimp only [S]
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxo h), hl1_eq, hx_l2]
          ext z
          simp only [mem_union, mem_range, mem_singleton, mem_Icc]
          omega
        have hu_sub : range (x - 1) ⊆ range x := range_mono (by omega)
        have hred_u : redFinset (range (x - 1)) = ∅ :=
          redFinset_range_of_even (by rw [Nat.even_iff] at hxo ⊢; omega)
        have hredI := redFinset_union_Icc hu_sub (by omega : x ≤ l' + 1) hl1_odd
        rw [hred_u, card_empty, card_range, zero_add, empty_union] at hredI
        rw [hS_eq, hredI, show 2 * x - (x - 1) = x + 1 by omega]
        ext z
        simp only [mem_sdiff, mem_Icc, mem_singleton]
        omega
      · have hl1_eq : l1 = x := by
          dsimp only [l1] at hl1_lt ⊢
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxo)] at hl1_lt ⊢
          exact min_eq_left (by omega)
        have hx_l2 : x + 1 + l2 = l' + 1 := by omega
        have hS_eq : S = range (x + 1) ∪ Icc (x + 2) (l' + 1) := by
          dsimp only [S]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxo), hl1_eq, hx_l2]
          ext z
          simp only [mem_union, mem_range, mem_singleton, mem_Icc]
          omega
        have hu_sub : range (x + 1) ⊆ range (x + 2) := range_mono (by omega)
        have hx1_odd : ¬ Even (x + 1) := by rw [Nat.even_iff] at hxo ⊢; omega
        have hred_u : redFinset (range (x + 1)) = {x} := by
          simpa using redFinset_range_of_odd hx1_odd
        have hredI := redFinset_union_Icc hu_sub (by omega : x + 2 ≤ l' + 1) hl1_odd
        rw [hred_u, card_singleton, card_range, show 1 + (x + 1) = x + 2 by omega,
          show 2 * (x + 2) - (x + 2) = x + 2 by omega] at hredI
        rw [hS_eq, hredI]
        ext z
        simp only [mem_sdiff, mem_union, mem_singleton, mem_Icc]
        omega
  exact ⟨hsub, hcard, hred⟩

private theorem invRedFinset_no_suffix_of_ih {n l' : ℕ} {B : Finset ℕ}
    (hl : l' + 1 ≤ 2 * n) (hB_sub : B ⊆ range (2 * n)) (hB_sym : IsSymplecticFinset B)
    (hB_ge2 : 2 ≤ B.card) (ht_le : B.card ≤ min (l' + 1) (2 * n - (l' + 1)))
    (hev : Even (l' + 1 - B.card)) (hnotsuf : ¬ hasParityFixedSuffix B)
    (ih : ∀ C : Finset ℕ, C ⊆ range (2 * n) → IsSymplecticFinset C →
      C.card ≤ min l' (2 * n - l') → Even (l' - C.card) →
      invRedFinset n l' C ⊆ range (2 * n) ∧ (invRedFinset n l' C).card = l' ∧
        redFinset (invRedFinset n l' C) = C) :
    let hne : B.Nonempty := card_pos.mp (by omega)
    let b_t := B.max' hne
    let B' := B.erase b_t
    let hne' : B'.Nonempty := card_pos.mp (by rw [card_erase_of_mem (max'_mem B hne)]; omega)
    let b_prev := B'.max' hne'
    let a_hat := invRedFinset n l' B'
    let a := invRedFinset n (l' + 1) B
    (columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) B' =
      (B', (range (2 * n)).erase (paritySwap b_t))) ∧
    (B' ⊆ range (2 * n) ∧ IsSymplecticFinset B' ∧
      B'.card ≤ min l' (2 * n - l') ∧ Even (l' - B'.card)) ∧
    (a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B) ∧
    (∃ s : ℕ, Even s ∧
      (a_hat =
        if ¬ Even b_prev then
          a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 1) (b_prev + s)
        else
          a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 2) (b_prev + 1 + s)) ∧
      (a_hat.filter (· ≤ b_prev)).card + s = l' ∧
      (paritySwap b_t ∉ a_hat →
        a = insert b_t a_hat ∧
        (Even b_t → a_hat ⊆ range b_t) ∧
        (¬ Even b_t → a_hat ⊆ range (b_t - 1))) ∧
      (paritySwap b_t ∈ a_hat →
        a =
          (if ¬ Even b_prev then
            a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 1 + s) (b_prev + 2 + s)
          else
            a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 2 + s) (b_prev + 3 + s)) ∧
        (Even b_t → b_t ∈ a_hat)) ∧
      (Even b_t → (b_t ∈ a_hat ↔ paritySwap b_t ∈ a_hat))) := by
  intro hne b_t B' hne' b_prev a_hat a
  have hbt_mem : b_t ∈ B := max'_mem B hne
  have hbt_lt : b_t < 2 * n := mem_range.mp (hB_sub hbt_mem)
  have hx_lt : paritySwap b_t < 2 * n := (paritySwap_lt_two_mul_iff b_t n).mpr hbt_lt
  have hB'_sub_range : B' ⊆ range (2 * n) := (erase_subset _ _).trans hB_sub
  have hB'_sym : IsSymplecticFinset B' := isSymplecticFinset_subset (erase_subset _ _) hB_sym
  have hB'_card : B'.card = B.card - 1 := card_erase_of_mem hbt_mem
  have hB'_le : B'.card ≤ min l' (2 * n - l') := by omega
  have hB'_even : Even (l' - B'.card) := by
    rwa [hB'_card, show l' - (B.card - 1) = l' + 1 - B.card by omega]
  have hnot_cases : Even b_t ∨ b_t - 1 ∉ B := by
    have hiff := hasParityFixedSuffix_iff hne
    by_contra h
    rw [not_or, not_not] at h
    exact hnotsuf (hiff.mpr h)
  have hB'_sub_k0 : B' ⊆ (range (2 * n)).erase (paritySwap b_t) := fun z hz ↦ by
    have hzb := mem_of_mem_erase hz
    have hzlt : z < b_t := lt_of_le_of_ne (le_max' B z hzb) (mem_erase.mp hz).1
    refine mem_erase.mpr ⟨?_, hB'_sub_range hz⟩
    by_cases hev_bt : Even b_t
    · rw [paritySwap_of_even hev_bt]; omega
    · have hmiss_bt : b_t - 1 ∉ B := hnot_cases.resolve_left hev_bt
      rw [paritySwap_of_odd hev_bt]
      exact fun heq ↦ hmiss_bt (heq ▸ hzb)
  have hcd : columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) B' =
      (B', (range (2 * n)).erase (paritySwap b_t)) :=
    (columnRMatrixFinset_eq_swap_of_subset hB'_sub_k0).2
  obtain ⟨ha_hat_sub, ha_hat_card, ha_hat_red⟩ :=
    ih B' hB'_sub_range hB'_sym hB'_le hB'_even
  have hred_ne : (redFinset a_hat).Nonempty := ha_hat_red ▸ hne'
  have hb_prev_eq : (redFinset a_hat).max' hred_ne = b_prev :=
    le_antisymm (max'_le _ _ _ fun z hz ↦ le_max' B' z (ha_hat_red ▸ hz))
      (le_max' _ _ (ha_hat_red.symm ▸ max'_mem B' hne'))
  obtain ⟨hL_even, hb_prev_lt_L, hB'_sub_L, hfilt_eq, s, hs_even, ha_split, _, _,
    ha_card_split, hs_two⟩ := exists_interval_suffix_of_redFinset hred_ne
  set L0 := if Even ((redFinset a_hat).max' hred_ne) then
    (redFinset a_hat).max' hred_ne + 2 else (redFinset a_hat).max' hred_ne + 1
  set L := if Even b_prev then b_prev + 2 else b_prev + 1
  have hL0_eq : L0 = L := by simp only [L0, L, hb_prev_eq]
  rw [hL0_eq] at hL_even hb_prev_lt_L hB'_sub_L hfilt_eq ha_split ha_card_split hs_two
  rw [hb_prev_eq] at hb_prev_lt_L hfilt_eq
  have hb_prev_mem : b_prev ∈ a_hat := redFinset_subset a_hat (ha_hat_red ▸ max'_mem B' hne')
  have hfilt_bprev : a_hat.filter (· ≤ b_prev) = a_hat.filter (· < b_prev) ∪ {b_prev} := by
    ext z
    simp only [mem_union, mem_filter, mem_singleton]
    constructor
    · rintro ⟨hza, hzle⟩
      rcases lt_or_eq_of_le hzle with hlt | rfl
      · exact Or.inl ⟨hza, hlt⟩
      · exact Or.inr rfl
    · rintro (⟨hza, hlt⟩ | rfl)
      · exact ⟨hza, hlt.le⟩
      · exact ⟨hb_prev_mem, le_rfl⟩
  have ha_hat_induc :
      a_hat =
        if ¬ Even b_prev then
          a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 1) (b_prev + s)
        else
          a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 2) (b_prev + 1 + s) := by
    have ha_s : a_hat = a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Ico L (L + s) := by
      conv_lhs => rw [ha_split, hfilt_eq, hfilt_bprev]
    conv_lhs => rw [ha_s]
    by_cases hodd_p : ¬ Even b_prev
    · have hL_val : L = b_prev + 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hodd_p)
      have hI : Ico (b_prev + 1) (b_prev + 1 + s) = Icc (b_prev + 1) (b_prev + s) := by
        ext z; simp only [mem_Ico, mem_Icc]; omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h), hL_val, hI]
    · have hev_p : Even b_prev := not_not.mp hodd_p
      have hL_val : L = b_prev + 2 := ite_eq_left_iff.mpr (fun h ↦ absurd hev_p h)
      have hI : Ico (b_prev + 2) (b_prev + 2 + s) = Icc (b_prev + 2) (b_prev + 1 + s) := by
        ext z; simp only [mem_Ico, mem_Icc]; omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hev_p h), hL_val, hI]
  have hcard_sum : (a_hat.filter (· ≤ b_prev)).card + s = l' := by
    rw [← hfilt_eq, ← ha_card_split, ha_hat_card]
  have hb_prev_lt_bt : b_prev < b_t := by
    have hm := max'_mem B' hne'
    exact lt_of_le_of_ne (le_max' B b_prev (mem_of_mem_erase hm)) (mem_erase.mp hm).1
  have hL_le_bt_if_even : Even b_t → L ≤ b_t := fun hev_bt ↦ by
    dsimp only [L]
    split_ifs with hev_p
    · rw [Nat.even_iff] at hev_bt hev_p; omega
    · omega
  have hL_le_x : L ≤ paritySwap b_t := by
    by_cases hev_bt : Even b_t
    · rw [paritySwap_of_even hev_bt]
      exact (hL_le_bt_if_even hev_bt).trans (by omega)
    · have hbt_pos : 1 ≤ b_t := Nat.pos_of_ne_zero fun h0 ↦ hev_bt (h0 ▸ Even.zero)
      have hmiss_bt : b_t - 1 ∉ B := hnot_cases.resolve_left hev_bt
      have hle_2 : b_prev + 2 ≤ b_t := by
        have hm := mem_of_mem_erase (max'_mem B' hne')
        have hne1 : b_prev + 1 ≠ b_t := fun h ↦ hmiss_bt (by rw [← h, Nat.add_sub_cancel]; exact hm)
        omega
      rw [paritySwap_of_odd hev_bt]
      dsimp only [L]
      split_ifs with hev_p
      · have hne2 : b_prev + 2 ≠ b_t := fun h ↦
          hev_bt (h ▸ (by rw [Nat.even_iff] at hev_p ⊢; omega))
        omega
      · omega
  have ha_unfold :
      a =
        let kb := columnRMatrixFinset a_hat ((range (2 * n)).erase (paritySwap b_t))
        let miss := range (2 * n) \ kb.1
        let a_top := if hm : miss.Nonempty then paritySwap (miss.min' hm) else 0
        insert a_top kb.2 := by
    dsimp only [a]
    rw [invRedFinset_succ_of_two_le n l' hB_ge2]
    dsimp only
    rw [hcd]
  have hev_iff : Even b_t → (b_t ∈ a_hat ↔ paritySwap b_t ∈ a_hat) := fun hev_bt ↦ by
    have hpx : paritySwap b_t = b_t + 1 := paritySwap_of_even hev_bt
    have hLb := hL_le_bt_if_even hev_bt
    rw [hpx]
    rcases eq_or_ne s 0 with rfl | hs_pos
    · have ha_sub_L : a_hat ⊆ range L := fun z hz ↦ by
        rw [ha_split, Nat.add_zero, Ico_self, union_empty, mem_filter] at hz
        exact mem_range.mpr hz.2
      exact ⟨fun h ↦ absurd (mem_range.mp (ha_sub_L h)) (by omega),
        fun h ↦ absurd (mem_range.mp (ha_sub_L h)) (by omega)⟩
    · have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
      have hmem_iff : ∀ w, L ≤ w → (w ∈ a_hat ↔ w < L + s) := fun w hLw ↦ by
        rw [ha_split, mem_union, mem_filter, mem_Ico]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ by omega) And.right, fun h ↦ Or.inr ⟨hLw, h⟩⟩
      rw [hmem_iff b_t hLb, hmem_iff (b_t + 1) (by omega)]
      rw [Nat.even_iff] at hev_bt hL_even hs_even
      omega
  have h_out_case : paritySwap b_t ∉ a_hat →
      a = insert b_t a_hat ∧
      (Even b_t → a_hat ⊆ range b_t) ∧
      (¬ Even b_t → a_hat ⊆ range (b_t - 1)) ∧
      (a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B) := fun hx_not ↦ by
    have hLs_le_x : L + s ≤ paritySwap b_t := by
      by_contra! hgt
      apply hx_not
      rw [ha_split]
      exact mem_union_right _ (mem_Ico.mpr ⟨hL_le_x, hgt⟩)
    have ha_sub_x : a_hat ⊆ range (paritySwap b_t) := fun z hz ↦ by
      rw [ha_split, mem_union, mem_filter, mem_Ico] at hz
      rcases hz with ⟨_, hzl⟩ | ⟨_, hzr⟩ <;> exact mem_range.mpr (by omega)
    have ha_sub_k0 : a_hat ⊆ (range (2 * n)).erase (paritySwap b_t) := fun z hz ↦
      mem_erase.mpr ⟨(mem_range.mp (ha_sub_x hz)).ne, ha_hat_sub hz⟩
    have hkb : columnRMatrixFinset a_hat ((range (2 * n)).erase (paritySwap b_t)) =
        ((range (2 * n)).erase (paritySwap b_t), a_hat) :=
      (columnRMatrixFinset_eq_swap_of_subset ha_sub_k0).1
    obtain ⟨hm_ne, hm_min⟩ := miss_singleton_min' hx_lt
    have ha_eq : a = insert b_t a_hat := by
      rw [ha_unfold, hkb]
      dsimp only
      rw [dite_eq_left hm_ne, hm_min, paritySwap_paritySwap]
    have hsub_ev : Even b_t → a_hat ⊆ range b_t := fun hev_bt ↦ by
      rw [paritySwap_of_even hev_bt] at hLs_le_x
      have hLs_le_bt : L + s ≤ b_t := by
        rw [Nat.even_iff] at hev_bt hL_even hs_even
        omega
      intro z hz
      rw [ha_split, mem_union, mem_filter, mem_Ico] at hz
      rcases hz with ⟨_, hzl⟩ | ⟨_, hzr⟩
      · exact mem_range.mpr (hzl.trans_le (hL_le_bt_if_even hev_bt))
      · exact mem_range.mpr (hzr.trans_le hLs_le_bt)
    have hsub_odd : ¬ Even b_t → a_hat ⊆ range (b_t - 1) := fun hodd_bt ↦ by
      rwa [paritySwap_of_odd hodd_bt] at ha_sub_x
    have hlt_a : ∀ z ∈ a_hat, z < b_t := fun z hz ↦ by
      by_cases hev_bt : Even b_t
      · exact mem_range.mp (hsub_ev hev_bt hz)
      · exact (mem_range.mp (hsub_odd hev_bt hz)).trans_le (Nat.sub_le _ _)
    have hbt_not : b_t ∉ a_hat := fun hm ↦ lt_irrefl b_t (hlt_a b_t hm)
    have hrem : remFinset (insert b_t a_hat) = remFinset a_hat := by
      by_cases hev_bt : Even b_t
      · exact remFinset_insert_gt_even hlt_a hev_bt
      · have hnot1 : b_t - 1 ∉ a_hat := fun hm ↦
          lt_irrefl (b_t - 1) (mem_range.mp (hsub_odd hev_bt hm))
        exact remFinset_insert_gt_not_pred hlt_a hnot1
    have hred_eq : redFinset a = B := by
      rw [ha_eq, redFinset_def, hrem]
      ext z
      simp only [mem_sdiff, mem_insert]
      have hz_red : z ∈ redFinset a_hat ↔ z ∈ a_hat ∧ z ∉ remFinset a_hat := by
        rw [redFinset_def, mem_sdiff]
      rw [ha_hat_red] at hz_red
      constructor
      · rintro ⟨rfl | hza, hnr⟩
        · exact hbt_mem
        · exact mem_of_mem_erase (hz_red.mpr ⟨hza, hnr⟩)
      · intro hzB
        by_cases hze : z = b_t
        · subst hze
          exact ⟨Or.inl rfl, fun h ↦ hbt_not (remFinset_subset a_hat h)⟩
        · have hzB' : z ∈ B' := mem_erase.mpr ⟨hze, hzB⟩
          have hpair := hz_red.mp hzB'
          exact ⟨Or.inr hpair.1, hpair.2⟩
    refine ⟨ha_eq, hsub_ev, hsub_odd, ?_, ?_, hred_eq⟩
    · rw [ha_eq]
      exact insert_subset (mem_range.mpr hbt_lt) ha_hat_sub
    · rw [ha_eq, card_insert_of_notMem hbt_not, ha_hat_card]
  have h_in_case : paritySwap b_t ∈ a_hat →
      a =
        (if ¬ Even b_prev then
          a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 1 + s) (b_prev + 2 + s)
        else
          a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 2 + s) (b_prev + 3 + s)) ∧
      (Even b_t → b_t ∈ a_hat) ∧
      (a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B) := fun hx_in ↦ by
    have hx_Ico : paritySwap b_t ∈ Ico L (L + s) := by
      have hx' := hx_in
      rw [ha_split, mem_union, mem_filter] at hx'
      exact hx'.resolve_left fun h ↦ (not_le_of_gt h.2) hL_le_x
    have hs_pos : 0 < s := by
      have := mem_Ico.mp hx_Ico
      omega
    have hs2 : 2 ≤ s := by rcases hs_even with ⟨k, hk⟩; omega
    set R_end := L + s - 1
    have hR1 : R_end + 1 = L + s := by omega
    have hRe : Even (R_end + 1) := by
      rw [hR1]
      rcases hL_even with ⟨k1, hk1⟩
      rcases hs_even with ⟨k2, hk2⟩
      exact ⟨k1 + k2, by omega⟩
    have ha_sub_R1 : a_hat ⊆ range (R_end + 1) := fun z hz ↦ by
      rw [hR1, mem_range]
      rw [ha_split, mem_union, mem_filter, mem_Ico] at hz
      rcases hz with ⟨_, hzl⟩ | ⟨_, hzr⟩ <;> omega
    have hx_le_R : paritySwap b_t ≤ R_end := by
      have := (mem_Ico.mp hx_Ico).2
      omega
    have hIcc_a : Icc (paritySwap b_t) R_end ⊆ a_hat := fun z hz ↦ by
      rw [ha_split]
      exact mem_union_right _ (mem_Ico.mpr ⟨hL_le_x.trans (mem_Icc.mp hz).1, by
        have := (mem_Icc.mp hz).2; omega⟩)
    have hL_lt_bd : L + s + 1 < 2 * n := by
      have hB_card_eq : (redFinset a_hat).card + 1 = B.card := by
        rw [ha_hat_red, hB'_card]
        omega
      have hub := suffix_interval_upper_bound (n := n) (l := l' + 1) (t := B.card) (s := s)
        hred_ne (by rw [ha_hat_card]) hB_card_eq (le_trans ht_le (min_le_right _ _)) fun hs2' ↦ by
          change L0 + s = a_hat.card + (redFinset a_hat).card
          rw [hL0_eq]
          exact (hs_two hs2').2
      have h1 := hub.1 hs2
      change L0 + s + 1 < 2 * n at h1
      rwa [hL0_eq] at h1
    have hR2_lt : R_end + 2 < 2 * n := by omega
    have hR1_lt : R_end + 1 < 2 * n := by omega
    have hkb := columnRMatrixFinset_complement_interval ha_sub_R1 hx_le_R hR1_lt hIcc_a
    obtain ⟨hm_ne, hm_min⟩ := miss_singleton_min' hR1_lt
    have ha_eq_pair : a = (a_hat.erase (paritySwap b_t)) ∪ {R_end + 1, R_end + 2} := by
      rw [ha_unfold, hkb]
      dsimp only
      rw [dite_eq_left hm_ne, hm_min, paritySwap_of_even hRe]
      ext z
      simp only [mem_insert, mem_union, mem_singleton]
      constructor
      · rintro (rfl | h | rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
      · rintro (h | rfl | rfl)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
    have hB'_sub_x : redFinset a_hat ⊆ range (paritySwap b_t) := fun z hz ↦ by
      rw [ha_hat_red] at hz
      have hzb := mem_of_mem_erase hz
      have hzlt : z < b_t := lt_of_le_of_ne (le_max' B z hzb) (mem_erase.mp hz).1
      rw [mem_range]
      by_cases hev_bt : Even b_t
      · rw [paritySwap_of_even hev_bt]; omega
      · have hmiss_bt : b_t - 1 ∉ B := hnot_cases.resolve_left hev_bt
        have hne1 : z ≠ b_t - 1 := fun h ↦ hmiss_bt (h ▸ hzb)
        rw [paritySwap_of_odd hev_bt]; omega
    have hred_a : redFinset a = B := by
      rw [ha_eq_pair, redFinset_erase_union_pair_of_red_subset ha_sub_R1 hx_le_R hIcc_a hRe
        hB'_sub_x, paritySwap_paritySwap, ha_hat_red, insert_erase hbt_mem]
    have hsub_a : a ⊆ range (2 * n) := fun z hz ↦ by
      rw [ha_eq_pair, mem_union, mem_insert, mem_singleton] at hz
      rcases hz with hze | rfl | rfl
      · exact ha_hat_sub (mem_of_mem_erase hze)
      · exact mem_range.mpr hR1_lt
      · exact mem_range.mpr hR2_lt
    have hcard_a : a.card = l' + 1 := by
      rw [ha_eq_pair, card_erase_union_pair ha_sub_R1 hx_in, ha_hat_card]
    have ha_eq_Icc :
        a =
          if ¬ Even b_prev then
            a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 1 + s) (b_prev + 2 + s)
          else
            a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 2 + s) (b_prev + 3 + s) := by
      rw [ha_eq_pair]
      have hpair_Icc : ({R_end + 1, R_end + 2} : Finset ℕ) = Icc (R_end + 1) (R_end + 2) := by
        ext z; simp only [mem_insert, mem_singleton, mem_Icc]; omega
      rw [hpair_Icc]
      by_cases hodd_p : ¬ Even b_prev
      · have hL_val : L = b_prev + 1 := ite_eq_right_iff.mpr (fun h ↦ absurd h hodd_p)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hodd_p h)]
        rw [show R_end + 1 = b_prev + 1 + s by omega,
          show R_end + 2 = b_prev + 2 + s by omega]
      · have hev_p : Even b_prev := not_not.mp hodd_p
        have hL_val : L = b_prev + 2 := ite_eq_left_iff.mpr (fun h ↦ absurd hev_p h)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd hev_p h)]
        rw [show R_end + 1 = b_prev + 2 + s by omega,
          show R_end + 2 = b_prev + 3 + s by omega]
    exact ⟨ha_eq_Icc, fun hev_bt ↦ (hev_iff hev_bt).mpr hx_in, hsub_a, hcard_a, hred_a⟩
  have hspec_a : a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B := by
    by_cases hx_in : paritySwap b_t ∈ a_hat
    · exact (h_in_case hx_in).2.2
    · exact (h_out_case hx_in).2.2.2
  refine ⟨hcd, ⟨hB'_sub_range, hB'_sym, hB'_le, hB'_even⟩, hspec_a, s, hs_even, ha_hat_induc,
    hcard_sum, fun hnot ↦ ?_, fun hin ↦ ?_, hev_iff⟩
  · have h := h_out_case hnot
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · have h := h_in_case hin
    exact ⟨h.1, h.2.1⟩

private theorem invRedFinset_suffix_of_ih {n l' : ℕ} {B : Finset ℕ}
    (hl : l' + 1 ≤ 2 * n) (hB_sub : B ⊆ range (2 * n)) (hB_sym : IsSymplecticFinset B)
    (hB_ge2 : 2 ≤ B.card) (ht_le : B.card ≤ min (l' + 1) (2 * n - (l' + 1)))
    (hev : Even (l' + 1 - B.card)) (hsuf : hasParityFixedSuffix B)
    (ih : ∀ C : Finset ℕ, C ⊆ range (2 * n) → IsSymplecticFinset C →
      C.card ≤ min l' (2 * n - l') → Even (l' - C.card) →
      invRedFinset n l' C ⊆ range (2 * n) ∧ (invRedFinset n l' C).card = l' ∧
        redFinset (invRedFinset n l' C) = C) :
    let hne : B.Nonempty := card_pos.mp (by omega)
    let b_t := B.max' hne
    let r := maxSuffixIntervalLenFinset B
    let B_bar := bBarFinset B b_t r
    let a_bar := invRedFinset n l' B_bar
    let a := invRedFinset n (l' + 1) B
    (1 ≤ r ∧ r < B.card ∧ 2 ≤ b_t - r ∧ Icc (b_t - r) b_t ⊆ B ∧ b_t - r - 1 ∉ B) ∧
    (¬ Even b_t ∧ b_t - 1 ∈ B) ∧
    (columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) (B.erase b_t) =
      (B_bar, (range (2 * n)).erase (b_t - r - 1))) ∧
    (B_bar ⊆ range (2 * n) ∧ IsSymplecticFinset B_bar ∧
      B_bar.card ≤ min l' (2 * n - l') ∧ Even (l' - B_bar.card)) ∧
    (a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B) ∧
    (∃ s : ℕ, Even s ∧
      a_bar = a_bar.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) ∧
      (a_bar.filter (· < b_t - r - 1)).card + r + s = l' ∧
      a = (a_bar.erase (b_t - r - 1)) ∪ {b_t - 2 + s + 1, b_t - 2 + s + 2}) := by
  intro hne b_t r B_bar a_bar a
  obtain ⟨hodd_bt, hpred_bt⟩ := (hasParityFixedSuffix_iff hne).mp hsuf
  have hspec_r := maxSuffixIntervalLenFinset_spec hB_sub hB_sym hB_ge2 hne hodd_bt hpred_bt
  rcases hspec_r with ⟨hr1, hr_lt, hbr, hIcc, hmiss⟩
  have hmax : ∀ z ∈ B, z ≤ b_t := fun z hz ↦ le_max' B z hz
  have hbt_mem : b_t ∈ B := max'_mem B hne
  have hsym_last : 2 * (B.card - 1) ≤ b_t := by
    have hord := hB_sym (B.card - 1) (by omega)
    have hlast : B.orderEmbOfFin rfl ⟨B.card - 1, by omega⟩ = b_t := by
      have h := orderEmbOfFin_last (s := B) (h := rfl) (by omega : 0 < B.card)
      simpa [b_t] using h
    rwa [hlast] at hord
  have hB_bar_sub : B_bar ⊆ range (2 * n) := bBarFinset_subset_range hB_sub hbt_mem
  have hB_bar_sym : IsSymplecticFinset B_bar :=
    isSymplecticFinset_bBarFinset hB_sym rfl hB_ge2 hr1 hr_lt hbr hIcc hmiss hmax hsym_last
  have hB_bar_card : B_bar.card = B.card - 1 := bBarFinset_card rfl hr1 hbr hIcc hmiss
  have hB_bar_le : B_bar.card ≤ min l' (2 * n - l') := by omega
  have hB_bar_even : Even (l' - B_bar.card) := by
    rwa [hB_bar_card, show l' - (B.card - 1) = l' + 1 - B.card by omega]
  have hcd : columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) (B.erase b_t) =
      (B_bar, (range (2 * n)).erase (b_t - r - 1)) := by
    rw [paritySwap_of_odd hodd_bt]
    exact columnRMatrixFinset_bBarFinset hB_sub hr1 hbr hIcc hmiss hmax
  obtain ⟨ha_bar_sub, ha_bar_card, ha_bar_red⟩ :=
    ih B_bar hB_bar_sub hB_bar_sym hB_bar_le hB_bar_even
  obtain ⟨s, hs_even, ha_bar_eq, ha_bar_sum, hs_bd, hs_red⟩ :=
    bBar_suffix_decomposition (n := n) (l := l' + 1) (t := B.card) (b_t := b_t) (r := r)
      hB_sub rfl hB_ge2 hr1 hbr hIcc hmiss hmax hodd_bt ha_bar_red (by omega)
      (le_trans ht_le (min_le_right _ _))
  have ha_bar_def : a_bar = invRedFinset n l' B_bar := rfl
  set x := b_t - r - 1
  set R_end := b_t - 2 + s
  have ha_sub_R1 : a_bar ⊆ range (R_end + 1) := fun z hz ↦ by
    change z ∈ invRedFinset n l' B_bar at hz
    rw [ha_bar_eq, mem_union, mem_filter, mem_Icc] at hz
    rw [mem_range]
    rcases hz with ⟨_, hzl⟩ | ⟨_, hzr⟩ <;> omega
  have hx_le_R : x ≤ R_end := by omega
  have hR1_lt : R_end + 1 < 2 * n := by omega
  have hIcc_a : Icc x R_end ⊆ a_bar := fun z hz ↦ by
    rw [ha_bar_def, ha_bar_eq]
    exact mem_union_right _ hz
  have hkb := columnRMatrixFinset_complement_interval ha_sub_R1 hx_le_R hR1_lt hIcc_a
  obtain ⟨hm_ne, hm_min⟩ := miss_singleton_min' hR1_lt
  have hRe : Even (R_end + 1) := by
    rw [Nat.even_iff] at hodd_bt hs_even ⊢
    omega
  have ha_eq : a = (a_bar.erase (b_t - r - 1)) ∪ {b_t - 2 + s + 1, b_t - 2 + s + 2} := by
    dsimp only [a]
    rw [invRedFinset_succ_of_two_le n l' hB_ge2]
    dsimp only
    rw [hcd]
    dsimp only
    rw [hkb]
    dsimp only
    rw [dite_eq_left hm_ne, hm_min, paritySwap_of_even hRe]
    change insert (R_end + 2) ((a_bar.erase x) ∪ {R_end + 1}) =
      (a_bar.erase x) ∪ {R_end + 1, R_end + 2}
    ext z
    simp only [mem_insert, mem_union, mem_singleton]
    constructor
    · rintro (rfl | h | rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inl rfl)
    · rintro (h | rfl | rfl)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  have hsub_a : a ⊆ range (2 * n) := fun z hz ↦ by
    rw [ha_eq, mem_union, mem_insert, mem_singleton] at hz
    rcases hz with hze | rfl | rfl
    · exact ha_bar_sub (mem_of_mem_erase hze)
    · exact mem_range.mpr hR1_lt
    · exact mem_range.mpr hs_bd
  have hx_mem : x ∈ a_bar := hIcc_a (mem_Icc.mpr ⟨le_rfl, hx_le_R⟩)
  have hcard_a : a.card = l' + 1 := by
    rw [ha_eq]
    change ((a_bar.erase x) ∪ {R_end + 1, R_end + 2}).card = l' + 1
    rw [card_erase_union_pair ha_sub_R1 hx_mem, ha_bar_card]
  have ha_bar_sum_l' : (a_bar.filter (· < b_t - r - 1)).card + r + s = l' := by
    rw [ha_bar_def]
    exact ha_bar_sum.trans ha_bar_card
  refine ⟨⟨hr1, hr_lt, hbr, hIcc, hmiss⟩, ⟨hodd_bt, hpred_bt⟩, hcd,
    ⟨hB_bar_sub, hB_bar_sym, hB_bar_le, hB_bar_even⟩, ⟨hsub_a, hcard_a, ha_eq ▸ hs_red⟩,
    s, hs_even, ha_bar_eq, ha_bar_sum_l', ha_eq⟩

/-- Core correctness theorem for `invRedFinset`: for any `l ≤ 2 * n` and any symplectic finset
`B ⊆ range (2 * n)` with `B.card ≤ min l (2 * n - l)` and `Even (l - B.card)`, `invRedFinset n l B`
lies in `range (2 * n)`, has cardinality `l`, reduces to `B` under `redFinset`, and contains `B`.
-/
theorem invRedFinset_spec :
    ∀ (n l : ℕ), l ≤ 2 * n →
      ∀ (B : Finset ℕ), B ⊆ range (2 * n) → IsSymplecticFinset B →
        B.card ≤ min l (2 * n - l) → Even (l - B.card) →
        invRedFinset n l B ⊆ range (2 * n) ∧
          (invRedFinset n l B).card = l ∧
          redFinset (invRedFinset n l B) = B ∧
          B ⊆ invRedFinset n l B := by
  intro n l
  induction l with
  | zero =>
    intro hl B hB_sub hB_sym ht_le hev
    have hB0 : B = ∅ := card_eq_zero.mp (by omega)
    subst hB0
    simp [invRedFinset_empty, redFinset_def, remFinset_def]
  | succ l' ih =>
    intro hl B hB_sub hB_sym ht_le hev
    have ih_inst : ∀ C : Finset ℕ, C ⊆ range (2 * n) → IsSymplecticFinset C →
        C.card ≤ min l' (2 * n - l') → Even (l' - C.card) →
        invRedFinset n l' C ⊆ range (2 * n) ∧ (invRedFinset n l' C).card = l' ∧
          redFinset (invRedFinset n l' C) = C := fun C h1 h2 h3 h4 ↦ by
      obtain ⟨r1, r2, r3, _⟩ := ih (by omega) C h1 h2 h3 h4
      exact ⟨r1, r2, r3⟩
    have h_core : invRedFinset n (l' + 1) B ⊆ range (2 * n) ∧
        (invRedFinset n (l' + 1) B).card = l' + 1 ∧
        redFinset (invRedFinset n (l' + 1) B) = B := by
      rcases Nat.lt_trichotomy B.card 1 with h0 | h1 | h2
      · have hB0 : B = ∅ := card_eq_zero.mp (by omega)
        subst hB0
        rw [invRedFinset_empty]
        refine ⟨range_mono hl, card_range _, redFinset_range_of_even (by simpa using hev)⟩
      · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
        have hx : x < 2 * n := mem_range.mp (hB_sub (mem_singleton_self x))
        have hle : 1 ≤ 2 * n - (l' + 1) := by simpa using ht_le
        have hev' : Even l' := by simpa using hev
        exact invRedFinset_card_one_spec hl hle hev' hx
      · by_cases hsuf : hasParityFixedSuffix B
        · exact (invRedFinset_suffix_of_ih hl hB_sub hB_sym h2 ht_le hev hsuf ih_inst).2.2.2.2.1
        · exact (invRedFinset_no_suffix_of_ih hl hB_sub hB_sym h2 ht_le hev hsuf ih_inst).2.2.1
    have hsubB : B ⊆ invRedFinset n (l' + 1) B := by
      conv_lhs => rw [← h_core.2.2]
      exact redFinset_subset _
    exact ⟨h_core.1, h_core.2.1, h_core.2.2, hsubB⟩

/-- Structural inverse-step theorem for `invRedFinset n (l' + 1) B` when `2 ≤ B.card` and `B` has
no parity-fixed suffix. -/
theorem invRedFinset_no_suffix_spec {n l' : ℕ} {B : Finset ℕ}
    (hl : l' + 1 ≤ 2 * n) (hB_sub : B ⊆ range (2 * n)) (hB_sym : IsSymplecticFinset B)
    (hB_ge2 : 2 ≤ B.card) (ht_le : B.card ≤ min (l' + 1) (2 * n - (l' + 1)))
    (hev : Even (l' + 1 - B.card)) (hnotsuf : ¬ hasParityFixedSuffix B) :
    let hne : B.Nonempty := card_pos.mp (by omega)
    let b_t := B.max' hne
    let B' := B.erase b_t
    let hne' : B'.Nonempty := card_pos.mp (by rw [card_erase_of_mem (max'_mem B hne)]; omega)
    let b_prev := B'.max' hne'
    let a_hat := invRedFinset n l' B'
    let a := invRedFinset n (l' + 1) B
    (columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) B' =
      (B', (range (2 * n)).erase (paritySwap b_t))) ∧
    (B' ⊆ range (2 * n) ∧ IsSymplecticFinset B' ∧
      B'.card ≤ min l' (2 * n - l') ∧ Even (l' - B'.card)) ∧
    (a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B) ∧
    (∃ s : ℕ, Even s ∧
      (a_hat =
        if ¬ Even b_prev then
          a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 1) (b_prev + s)
        else
          a_hat.filter (· < b_prev) ∪ {b_prev} ∪ Icc (b_prev + 2) (b_prev + 1 + s)) ∧
      (a_hat.filter (· ≤ b_prev)).card + s = l' ∧
      (paritySwap b_t ∉ a_hat →
        a = insert b_t a_hat ∧
        (Even b_t → a_hat ⊆ range b_t) ∧
        (¬ Even b_t → a_hat ⊆ range (b_t - 1))) ∧
      (paritySwap b_t ∈ a_hat →
        a =
          (if ¬ Even b_prev then
            a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 1 + s) (b_prev + 2 + s)
          else
            a_hat.erase (paritySwap b_t) ∪ Icc (b_prev + 2 + s) (b_prev + 3 + s)) ∧
        (Even b_t → b_t ∈ a_hat)) ∧
      (Even b_t → (b_t ∈ a_hat ↔ paritySwap b_t ∈ a_hat))) :=
  invRedFinset_no_suffix_of_ih hl hB_sub hB_sym hB_ge2 ht_le hev hnotsuf fun C h1 h2 h3 h4 ↦
    let ⟨r1, r2, r3, _⟩ := invRedFinset_spec n l' (by omega) C h1 h2 h3 h4
    ⟨r1, r2, r3⟩

/-- Structural inverse-step theorem for `invRedFinset n (l' + 1) B` when `2 ≤ B.card` and `B` has
a parity-fixed suffix. -/
theorem invRedFinset_suffix_spec {n l' : ℕ} {B : Finset ℕ}
    (hl : l' + 1 ≤ 2 * n) (hB_sub : B ⊆ range (2 * n)) (hB_sym : IsSymplecticFinset B)
    (hB_ge2 : 2 ≤ B.card) (ht_le : B.card ≤ min (l' + 1) (2 * n - (l' + 1)))
    (hev : Even (l' + 1 - B.card)) (hsuf : hasParityFixedSuffix B) :
    let hne : B.Nonempty := card_pos.mp (by omega)
    let b_t := B.max' hne
    let r := maxSuffixIntervalLenFinset B
    let B_bar := bBarFinset B b_t r
    let a_bar := invRedFinset n l' B_bar
    let a := invRedFinset n (l' + 1) B
    (1 ≤ r ∧ r < B.card ∧ 2 ≤ b_t - r ∧ Icc (b_t - r) b_t ⊆ B ∧ b_t - r - 1 ∉ B) ∧
    (¬ Even b_t ∧ b_t - 1 ∈ B) ∧
    (columnRMatrixFinset ((range (2 * n)).erase (paritySwap b_t)) (B.erase b_t) =
      (B_bar, (range (2 * n)).erase (b_t - r - 1))) ∧
    (B_bar ⊆ range (2 * n) ∧ IsSymplecticFinset B_bar ∧
      B_bar.card ≤ min l' (2 * n - l') ∧ Even (l' - B_bar.card)) ∧
    (a ⊆ range (2 * n) ∧ a.card = l' + 1 ∧ redFinset a = B) ∧
    (∃ s : ℕ, Even s ∧
      a_bar = a_bar.filter (· < b_t - r - 1) ∪ Icc (b_t - r - 1) (b_t - 2 + s) ∧
      (a_bar.filter (· < b_t - r - 1)).card + r + s = l' ∧
      a = (a_bar.erase (b_t - r - 1)) ∪ {b_t - 2 + s + 1, b_t - 2 + s + 2}) :=
  invRedFinset_suffix_of_ih hl hB_sub hB_sym hB_ge2 ht_le hev hsuf fun C h1 h2 h3 h4 ↦
    let ⟨r1, r2, r3, _⟩ := invRedFinset_spec n l' (by omega) C h1 h2 h3 h4
    ⟨r1, r2, r3⟩

/-! ### Part 2: Surjectivity, `invRedCol`, and `invRedColEquiv` -/

private theorem sigma_col_eq_of_toColFinset_eq {m t₁ t₂ : ℕ}
    {A : BoundedSSYT m (vertical t₁)} {B : BoundedSSYT m (vertical t₂)}
    (h : toColFinset A = toColFinset B) :
    (⟨t₁, A⟩ : Σ t, BoundedSSYT m (vertical t)) = ⟨t₂, B⟩ := by
  have ht : t₁ = t₂ := by rw [← card_toColFinset A, h, card_toColFinset B]
  subst ht
  congr 1
  exact toColFinset_injective m t₁ h

/-- Inverse reduction map on single-column King symplectic tableaux: for `l ≤ 2 * n`,
`t ≤ min l (2 * n - l)`, `Even (l - t)`, and `b : BoundedSSYT (2 * n) (vertical t)` with
`hb : IsSymplectic b`, constructs the unique `T : BoundedSSYT (2 * n) (vertical l)` satisfying
`redCol T = b`. -/
def invRedCol {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    BoundedSSYT (2 * n) (vertical l) :=
  have hspec := invRedFinset_spec n l hl (toColFinset b) (toColFinset_subset_range b)
    ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
    (by rwa [card_toColFinset b])
  ofColFinset (invRedFinset n l (toColFinset b)) hspec.1 hspec.2.1

/-- Underlying entry finset of `invRedCol hl ht hev hb`. -/
@[simp]
theorem toColFinset_invRedCol {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    toColFinset (invRedCol hl ht hev hb) = invRedFinset n l (toColFinset b) := by
  rw [invRedCol, toColFinset_ofColFinset]

/-- Every entry of `b` belongs to `invRedCol hl ht hev hb` (`a ⊇ b`). -/
theorem sub_invRedCol {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    toColFinset b ⊆ toColFinset (invRedCol hl ht hev hb) := by
  rw [toColFinset_invRedCol]
  exact (invRedFinset_spec n l hl (toColFinset b) (toColFinset_subset_range b)
    ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
    (by rwa [card_toColFinset b])).2.2.2

/-- Applying `redFinset` to `toColFinset (invRedCol hl ht hev hb)` recovers `toColFinset b`. -/
theorem redFinset_invRedCol {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    redFinset (toColFinset (invRedCol hl ht hev hb)) = toColFinset b := by
  rw [toColFinset_invRedCol]
  exact (invRedFinset_spec n l hl (toColFinset b) (toColFinset_subset_range b)
    ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
    (by rwa [card_toColFinset b])).2.2.1

/-- `invRedCol` is a right inverse to `redCol` (on the dependent sigma type). -/
theorem redCol_invRedCol {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b) :
    redColLen (invRedCol hl ht hev hb) = t ∧
      (⟨redColLen (invRedCol hl ht hev hb), redCol (invRedCol hl ht hev hb)⟩ :
        Σ k, BoundedSSYT (2 * n) (vertical k)) = ⟨t, b⟩ := by
  have hred : toColFinset (redCol (invRedCol hl ht hev hb)) = toColFinset b := by
    rw [toColFinset_redCol]
    exact redFinset_invRedCol hl ht hev hb
  have hlen : redColLen (invRedCol hl ht hev hb) = t := by
    rw [← card_toColFinset (redCol (invRedCol hl ht hev hb)), hred, card_toColFinset b]
  exact ⟨hlen, sigma_col_eq_of_toColFinset_eq hred⟩

/-- `invRedCol` is a left inverse to `redCol` on `BoundedSSYT (2 * n) (vertical l)`. -/
theorem invRedCol_redCol {n l : ℕ} (hl : l ≤ 2 * n) (T : BoundedSSYT (2 * n) (vertical l)) :
    invRedCol hl (redColLen_le_min T) (even_sub_redColLen T) (isSymplectic_redCol T) = T := by
  apply toColFinset_injective
  rw [toColFinset_invRedCol, toColFinset_redCol]
  have hspec := invRedFinset_spec n l hl (redFinset (toColFinset T))
    ((redFinset_subset _).trans (toColFinset_subset_range T))
    (isSymplecticFinset_redFinset (toColFinset T))
    (by
      have h := redColLen_le_min T
      rwa [← card_toColFinset (redCol T), toColFinset_redCol] at h)
    (by
      have h := even_sub_redColLen T
      rwa [← card_toColFinset (redCol T), toColFinset_redCol] at h)
  exact redFinset_eq_of_card_eq (hspec.2.1.trans (card_toColFinset T).symm) hspec.2.2.1

/-- Uniqueness: if `⟨redColLen T, redCol T⟩ = ⟨t, b⟩`, then `T = invRedCol hl ht hev hb`. -/
theorem invRedCol_eq_of_redCol {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (hev : Even (l - t)) {b : BoundedSSYT (2 * n) (vertical t)} (hb : IsSymplectic b)
    {T : BoundedSSYT (2 * n) (vertical l)}
    (hred : (⟨redColLen T, redCol T⟩ : Σ k, BoundedSSYT (2 * n) (vertical k)) = ⟨t, b⟩) :
    T = invRedCol hl ht hev hb := by
  apply toColFinset_injective
  rw [toColFinset_invRedCol]
  have hcol : toColFinset (redCol T) = toColFinset b := by
    rcases Sigma.ext_iff.mp hred with ⟨ht', he'⟩
    dsimp only at ht' he'
    subst ht'
    exact congrArg toColFinset (eq_of_heq he')
  have h1 : redFinset (toColFinset T) = redFinset (invRedFinset n l (toColFinset b)) := by
    rw [← toColFinset_redCol T, hcol]
    exact (invRedFinset_spec n l hl (toColFinset b) (toColFinset_subset_range b)
      ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
      (by rwa [card_toColFinset b])).2.2.1.symm
  have hc : (toColFinset T).card = (invRedFinset n l (toColFinset b)).card := by
    rw [card_toColFinset T]
    exact (invRedFinset_spec n l hl (toColFinset b) (toColFinset_subset_range b)
      ((isSymplectic_iff_isSymplecticFinset b).mp hb) (by rwa [card_toColFinset b])
      (by rwa [card_toColFinset b])).2.1.symm
  exact redFinset_eq_of_card_eq hc h1

/-- Surjectivity of Watanabe's symplectic column reduction map (Proposition `prop:surjective`):
for every `l ≤ 2 * n`, `T ↦ ⟨⟨redColLen T, redCol T⟩, ...⟩` surjects onto the disjoint union of
symplectic columns `BoundedSSYT (2 * n) (vertical t)` with `t ≤ min l (2 * n - l)` and
`Even (l - t)`. -/
theorem prop_surjective {n l : ℕ} (hl : l ≤ 2 * n) :
    Function.Surjective (fun T : BoundedSSYT (2 * n) (vertical l) ↦
      (⟨⟨redColLen T, redCol T⟩,
        ⟨redColLen_le_min T, even_sub_redColLen T, isSymplectic_redCol T⟩⟩ :
        {p : Σ t, BoundedSSYT (2 * n) (vertical t) //
          p.1 ≤ min l (2 * n - l) ∧ Even (l - p.1) ∧ IsSymplectic p.2})) := by
  rintro ⟨⟨t, b⟩, ht, hev, hb⟩
  refine ⟨invRedCol hl ht hev hb, Subtype.ext (redCol_invRedCol hl ht hev hb).2⟩

/-- Explicit bijection between the admissible symplectic-column disjoint union and
`BoundedSSYT (2 * n) (vertical l)`, packaged as an `Equiv`. -/
def invRedColEquiv (n l : ℕ) (hl : l ≤ 2 * n) :
    {p : Σ t, BoundedSSYT (2 * n) (vertical t) //
        p.1 ≤ min l (2 * n - l) ∧ Even (l - p.1) ∧ IsSymplectic p.2} ≃
      BoundedSSYT (2 * n) (vertical l) where
  toFun p := invRedCol hl p.2.1 p.2.2.1 p.2.2.2
  invFun T :=
    ⟨⟨redColLen T, redCol T⟩, ⟨redColLen_le_min T, even_sub_redColLen T, isSymplectic_redCol T⟩⟩
  left_inv p := by
    rcases p with ⟨⟨t, b⟩, ht, hev, hb⟩
    exact Subtype.ext (redCol_invRedCol hl ht hev hb).2
  right_inv T := invRedCol_redCol hl T

/-- Forward evaluation of `invRedColEquiv`. -/
@[simp]
theorem invRedColEquiv_apply (n l : ℕ) (hl : l ≤ 2 * n)
    (p : {p : Σ t, BoundedSSYT (2 * n) (vertical t) //
      p.1 ≤ min l (2 * n - l) ∧ Even (l - p.1) ∧ IsSymplectic p.2}) :
    invRedColEquiv n l hl p = invRedCol hl p.2.1 p.2.2.1 p.2.2.2 := by rfl

/-- Inverse evaluation of `invRedColEquiv`. -/
@[simp]
theorem invRedColEquiv_symm_apply (n l : ℕ) (hl : l ≤ 2 * n)
    (T : BoundedSSYT (2 * n) (vertical l)) :
    (invRedColEquiv n l hl).symm T =
      ⟨⟨redColLen T, redCol T⟩,
        ⟨redColLen_le_min T, even_sub_redColLen T, isSymplectic_redCol T⟩⟩ := by rfl

end Papers.arxiv_2607_25976
