module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heitor Melo de Lucas Brandão, Hebert Coelho
   da Silva, Julliano Rosa Nascimento, "Greedy approaches for Gold Grabbing on subclasses of
   split graphs", arXiv:2608.12053, https://arxiv.org/abs/2608.12053. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12053.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Sort

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating Sums, Complete Graphs `K_n`, and Star Graphs `K_{1,n}`

This module formalizes Section 3.2 and Section 3.3.2 (Lemmas on Stars) of Brandão, Coelho da Silva,
and Nascimento, *Greedy approaches for Gold Grabbing on subclasses of split graphs*
(`arXiv:2608.12053`), together with the complete-graph baseline used in Section 3.

## Main definitions

- `altSum`: partial alternating sum `A_j = ∑_{i=1}^j (-1)^{i-1} l_i` (`A_0 = 0`).
- `sortedWeights`: non-increasing list of vertex weights in a `Finset V`.
- `starValFormula`: closed recursive formula for the game value `val(E(c, L))` of a star graph.

## Main results

- `isGreedyOptimal_completeGraph`: greedy strategy is optimal on complete graphs `K_n`.
- `altSum_le_head`, `altSum_pred_add_le_head`: Lemma `lema:alt_sum` (Alternating Sums).
- `gameVal_starGraph_eq`, `gameVal_starGraph_eq_altSum`: Lemma `lema:val_estrela` (Star Value).
- `isGreedyOptimal_starGraph`, `isGreedyOptimal_starGraphN`: Theorem `teo:gulosa_estrela`
  (Optimality of the Greedy Strategy on `K_{1,n}` for every `n ≥ 1`).
- `starValFormula_add_eraseIdx_of_lt`, `starValFormula_add_eraseIdx_last`,
  `gameVal_starGraph_add_deleteVert_of_lt`, `gameVal_starGraph_add_deleteVert_last`:
  Lemma `lema:soma_estrelas` (Sum of Stars).
- `starValFormula_add_eraseIdx_le`, `gameVal_starGraph_add_deleteVert_le`:
  Lemma `lema:desig` (Main Inequality), plus its dual lower bound
  `le_gameVal_starGraph_add_deleteVert`.
-/

public section

namespace Papers.arxiv_2608_12053

open SimpleGraph SimpleGraph.CoreOps

section AlternatingSums

/-- Partial alternating sum `A_j = ∑_{i=1}^j (-1)^{i-1} l_i` with `A_0 = 0` (Section 3.3). -/
def altSum : List ℤ → ℕ → ℤ
  | _, 0 => 0
  | [], _ + 1 => 0
  | x :: xs, j + 1 => x - altSum xs j

/-- `altSum l 0 = 0`. -/
@[simp]
theorem altSum_zero (l : List ℤ) : altSum l 0 = 0 := by
  cases l <;> rw [altSum]

/-- `altSum [] j = 0`. -/
@[simp]
theorem altSum_nil (j : ℕ) : altSum [] j = 0 := by
  cases j <;> rw [altSum]

/-- Cons recurrence `altSum (x :: xs) (j + 1) = x - altSum xs j`. -/
@[simp]
theorem altSum_cons_succ (x : ℤ) (xs : List ℤ) (j : ℕ) :
    altSum (x :: xs) (j + 1) = x - altSum xs j := by
  rw [altSum]

/-- `altSum l j` saturates once `j ≥ l.length`. -/
theorem altSum_eq_altSum_length {l : List ℤ} {j : ℕ} (hj : l.length ≤ j) :
    altSum l j = altSum l l.length := by
  induction l generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      simp only [List.length_cons, altSum_cons_succ] at hj ⊢
      rw [ih (by omega)]

/-- Right-endpoint recurrence: for `j < l.length`,
`altSum l (j + 1) = altSum l j + (-1)^j * l[j]`. -/
theorem altSum_succ_eq_add {l : List ℤ} {j : ℕ} (hj : j < l.length) :
    altSum l (j + 1) = altSum l j + (-1 : ℤ) ^ j * l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      simp only [altSum_cons_succ, List.getElem_cons_succ]
      rw [ih hj, pow_succ]
      ring

/-- Closed-form sum characterization of `altSum`: for `j ≤ l.length`,
`altSum l j = ∑ i ∈ Finset.range j, (-1)^i * l.getD i 0`. -/
theorem altSum_eq_sum_range {l : List ℤ} {j : ℕ} (hj : j ≤ l.length) :
    altSum l j = ∑ i ∈ Finset.range j, (-1 : ℤ) ^ i * l.getD i 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [altSum_succ_eq_add (by omega), ih (by omega), Finset.sum_range_succ,
      List.getD_eq_getElem _ _ (by omega)]

/-- For any non-increasing list `l` and any even `j ≤ l.length`, `0 ≤ altSum l j`. -/
theorem altSum_nonneg_of_even {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) {j : ℕ}
    (heven : Even j) (hj : j ≤ l.length) : 0 ≤ altSum l j := by
  obtain ⟨r, rfl⟩ := heven
  induction r generalizing l with
  | zero => simp
  | succ r ih =>
    cases l with
    | nil => simp at hj
    | cons x xs =>
      cases xs with
      | nil =>
        simp only [List.length_singleton] at hj
        omega
      | cons y ys =>
        have hxy : x ≥ y := (List.pairwise_cons.mp hl).1 y (List.mem_cons_self ..)
        have hys : ys.Pairwise (· ≥ ·) := (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).2
        have hj' : r + r ≤ ys.length := by
          simp only [List.length_cons] at hj
          omega
        have hr : 0 ≤ altSum ys (r + r) := ih hys hj'
        have hidx : r + 1 + (r + 1) = (r + r) + 2 := by omega
        rw [hidx, altSum_cons_succ, altSum_cons_succ]
        linarith

/-- For any non-increasing list `x :: xs` and any odd `j ≤ (x :: xs).length`,
`altSum (x :: xs) j ≤ x` (no nonnegativity required). -/
theorem altSum_le_head_of_odd {x : ℤ} {xs : List ℤ}
    (hl : (x :: xs).Pairwise (· ≥ ·)) {j : ℕ} (hodd : Odd j) (hj : j ≤ (x :: xs).length) :
    altSum (x :: xs) j ≤ x := by
  obtain ⟨r, rfl⟩ := hodd
  induction r generalizing x xs with
  | zero =>
    change altSum (x :: xs) (0 + 1) ≤ x
    simp
  | succ r ih =>
    cases xs with
    | nil =>
      simp only [List.length_singleton] at hj
      omega
    | cons y ys =>
      cases ys with
      | nil =>
        simp only [List.length_cons, List.length_nil] at hj
        omega
      | cons z zs =>
        have h1 := List.pairwise_cons.mp hl
        have h2 := List.pairwise_cons.mp h1.2
        have hyz : y ≥ z := h2.1 z (List.mem_cons_self ..)
        have hzs : (z :: zs).Pairwise (· ≥ ·) := h2.2
        have hj' : 2 * r + 1 ≤ (z :: zs).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        have hrec := ih hzs hj'
        have hidx : 2 * (r + 1) + 1 = (2 * r + 1) + 2 := by omega
        rw [hidx, altSum_cons_succ, altSum_cons_succ]
        linarith

/-- For any non-increasing list `l` and any odd `j` with `1 ≤ j ≤ l.length`,
`l[j - 1] ≤ altSum l j`. -/
theorem getElem_le_altSum_of_odd {l : List ℤ} (hl : l.Pairwise (· ≥ ·)) {j : ℕ}
    (hodd : Odd j) (hj1 : 1 ≤ j) (hj : j ≤ l.length) :
    l[j - 1]'(by omega) ≤ altSum l j := by
  have heven : Even (j - 1) := by
    obtain ⟨r, rfl⟩ := hodd
    exact ⟨r, by omega⟩
  have h0 : 0 ≤ altSum l (j - 1) := altSum_nonneg_of_even hl heven (by omega)
  have hstep : altSum l j = altSum l (j - 1) + (-1 : ℤ) ^ (j - 1) * l[j - 1]'(by omega) := by
    have := altSum_succ_eq_add (l := l) (j := j - 1) (by omega)
    have hjj : j - 1 + 1 = j := by omega
    simpa [hjj] using this
  rw [hstep, heven.neg_one_pow, one_mul]
  linarith

/-- **Lemma `lema:alt_sum` (i)** (Alternating Sums): for a non-increasing sequence
`l₁ ≥ l₂ ≥ ⋯ ≥ lₖ ≥ 0` (generalizing `> 0`), `A_j ≤ l₁` for every `j ≥ 0`. -/
theorem altSum_le_head {x : ℤ} {xs : List ℤ} (hl : (x :: xs).Pairwise (· ≥ ·))
    (hnonneg : ∀ y ∈ x :: xs, 0 ≤ y) (j : ℕ) :
    altSum (x :: xs) j ≤ x := by
  by_cases hjlen : (x :: xs).length ≤ j
  · rw [altSum_eq_altSum_length hjlen]
    rcases Nat.even_or_odd (x :: xs).length with heven | hodd
    · have hpos : 1 ≤ (x :: xs).length := by simp
      have hodd' : Odd ((x :: xs).length - 1) := by
        obtain ⟨r, hr⟩ := heven
        exact ⟨r - 1, by omega⟩
      have hprev := altSum_le_head_of_odd hl hodd' (by omega)
      have hstep : altSum (x :: xs) (x :: xs).length =
          altSum (x :: xs) ((x :: xs).length - 1) +
            (-1 : ℤ) ^ ((x :: xs).length - 1) * (x :: xs)[(x :: xs).length - 1]'(by omega) := by
        have := altSum_succ_eq_add (l := x :: xs) (j := (x :: xs).length - 1) (by omega)
        have heq : (x :: xs).length - 1 + 1 = (x :: xs).length := by omega
        simpa [heq] using this
      rw [hstep, hodd'.neg_one_pow]
      have hlast : 0 ≤ (x :: xs)[(x :: xs).length - 1]'(by omega) :=
        hnonneg _ (List.getElem_mem _)
      linarith
    · exact altSum_le_head_of_odd hl hodd le_rfl
  · push Not at hjlen
    rcases Nat.even_or_odd j with heven | hodd
    · cases j with
      | zero =>
        simp only [altSum_zero]
        exact hnonneg x (List.mem_cons_self ..)
      | succ m =>
        have hodd' : Odd m := by
          obtain ⟨r, hr⟩ := heven
          exact ⟨r - 1, by omega⟩
        have hprev := altSum_le_head_of_odd hl hodd' (by omega)
        rw [altSum_succ_eq_add (by omega : m < (x :: xs).length), hodd'.neg_one_pow]
        have hm : 0 ≤ (x :: xs)[m]'(by omega) := hnonneg _ (List.getElem_mem _)
        linarith
    · exact altSum_le_head_of_odd hl hodd (le_of_lt hjlen)

/-- **Lemma `lema:alt_sum` (ii)** (Alternating Sums): for a non-increasing sequence
`l₁ ≥ l₂ ≥ ⋯ ≥ lₖ`, `A_{j-1} + l_j ≤ l₁` for every odd `j` with `1 ≤ j ≤ k`. -/
theorem altSum_pred_add_le_head {x : ℤ} {xs : List ℤ} (hl : (x :: xs).Pairwise (· ≥ ·))
    {j : ℕ} (hodd : Odd j) (hj1 : 1 ≤ j) (hj : j ≤ (x :: xs).length) :
    altSum (x :: xs) (j - 1) + (x :: xs)[j - 1]'(by omega) ≤ x := by
  have heven : Even (j - 1) := by
    obtain ⟨r, rfl⟩ := hodd
    exact ⟨r, by omega⟩
  have hstep : altSum (x :: xs) j =
      altSum (x :: xs) (j - 1) + (-1 : ℤ) ^ (j - 1) * (x :: xs)[j - 1]'(by omega) := by
    have := altSum_succ_eq_add (l := x :: xs) (j := j - 1) (by omega)
    have hjj : j - 1 + 1 = j := by omega
    simpa [hjj] using this
  rw [heven.neg_one_pow, one_mul] at hstep
  rw [← hstep]
  exact altSum_le_head_of_odd hl hodd hj

/-- Exact sum identity for `altSum` of a list plus the list with index `j` erased. -/
theorem altSum_add_eraseIdx {l : List ℤ} {j : ℕ} (hj : j < l.length) :
    altSum l l.length + altSum (l.eraseIdx j) (l.length - 1) =
      2 * altSum l j + (-1 : ℤ) ^ j * l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    cases j with
    | zero =>
      simp only [List.length_cons, List.eraseIdx_zero, List.tail_cons, Nat.add_sub_cancel,
        altSum_cons_succ, altSum_zero, pow_zero, one_mul, List.getElem_cons_zero]
      ring
    | succ j =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
      have has_pos : as.length = (as.length - 1) + 1 := by omega
      simp only [List.eraseIdx_cons_succ, List.length_cons, Nat.add_sub_cancel,
        altSum_cons_succ, List.getElem_cons_succ]
      conv_lhs => rhs; rw [has_pos, altSum_cons_succ]
      have hrec := ih hj
      rw [pow_succ]
      linarith

end AlternatingSums

section SortedWeights

variable {V W : Type*}

/-- Non-increasing sorted list of vertex weights `{w(v) : v ∈ S}`. -/
def sortedWeights (S : Finset V) (w : V → ℤ) : List ℤ :=
  (S.val.map w).sort (· ≥ ·)

/-- `sortedWeights S w` is sorted in non-increasing order (`Pairwise (· ≥ ·)`). -/
theorem sortedWeights_pairwise (S : Finset V) (w : V → ℤ) :
    (sortedWeights S w).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort (S.val.map w) (· ≥ ·)

/-- Underlying multiset of `sortedWeights S w`. -/
theorem sortedWeights_coe (S : Finset V) (w : V → ℤ) :
    ((sortedWeights S w : List ℤ) : Multiset ℤ) = S.val.map w :=
  Multiset.sort_eq (S.val.map w) (· ≥ ·)

/-- Length of `sortedWeights S w` equals `S.card`. -/
@[simp]
theorem sortedWeights_length (S : Finset V) (w : V → ℤ) :
    (sortedWeights S w).length = S.card := by
  rw [sortedWeights, Multiset.length_sort, Multiset.card_map, Finset.card_def]

/-- `sortedWeights ∅ w = []`. -/
@[simp]
theorem sortedWeights_empty (w : V → ℤ) : sortedWeights (∅ : Finset V) w = [] := by
  simp [sortedWeights]

/-- `sortedWeights {v} w = [w v]`. -/
@[simp]
theorem sortedWeights_singleton (v : V) (w : V → ℤ) :
    sortedWeights ({v} : Finset V) w = [w v] := by
  simp [sortedWeights]

/-- Membership in `sortedWeights S w`. -/
@[simp]
theorem mem_sortedWeights {S : Finset V} {w : V → ℤ} {a : ℤ} :
    a ∈ sortedWeights S w ↔ ∃ v ∈ S, w v = a := by
  rw [sortedWeights, Multiset.mem_sort, Multiset.mem_map]
  rfl

/-- Two `Pairwise (· ≥ ·)` lists of integers with the same multiset are equal. -/
theorem eq_of_pairwise_ge_of_coe_eq {l₁ l₂ : List ℤ}
    (h₁ : l₁.Pairwise (· ≥ ·)) (h₂ : l₂.Pairwise (· ≥ ·))
    (hcoe : (l₁ : Multiset ℤ) = (l₂ : Multiset ℤ)) : l₁ = l₂ :=
  (Multiset.coe_eq_coe.mp hcoe).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) h₁ h₂

private theorem perm_cons_eraseIdx {α : Type*} :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length), (l[m] :: l.eraseIdx m).Perm l
  | [], _, hm => absurd hm (by simp)
  | _ :: _, 0, _ => List.Perm.refl _
  | a :: as, m + 1, hm =>
    (List.Perm.swap a (as[m]'(Nat.lt_of_succ_lt_succ hm)) (as.eraseIdx m)).trans
      ((perm_cons_eraseIdx as m (Nat.lt_of_succ_lt_succ hm)).cons a)

/-- If `v ∈ S` attains the maximum weight on `S`, then `w v` is the head of `sortedWeights S w`
and its tail is `sortedWeights (eraseVert S v) w`. -/
theorem sortedWeights_eq_cons_of_max {S : Finset V} {w : V → ℤ} {v : V}
    (hv : v ∈ S) (hmax : ∀ u ∈ S, w u ≤ w v) :
    sortedWeights S w = w v :: sortedWeights (eraseVert S v) w := by
  apply eq_of_pairwise_ge_of_coe_eq (sortedWeights_pairwise S w)
  · rw [List.pairwise_cons]
    refine ⟨fun a ha ↦ ?_, sortedWeights_pairwise _ _⟩
    obtain ⟨u, hu, rfl⟩ := mem_sortedWeights.mp ha
    exact hmax u (mem_eraseVert.mp hu).2
  · rw [sortedWeights_coe, ← Multiset.cons_coe, sortedWeights_coe]
    classical
    rw [eraseVert_eq_erase]
    have hcons : v ::ₘ (S.erase v).val = S.val := by
      have hins := Finset.insert_erase hv
      have hval := congrArg Finset.val hins
      rw [Finset.insert_val_of_notMem (Finset.notMem_erase v S)] at hval
      exact hval
    rw [← hcons, Multiset.map_cons]

/-- Erasing any vertex `v ∈ S` corresponds to `List.eraseIdx` at some index `m` of
`sortedWeights S w` with `(sortedWeights S w)[m] = w v`. -/
theorem exists_eraseIdx_sortedWeights {S : Finset V} {w : V → ℤ} {v : V} (hv : v ∈ S) :
    ∃ m : Fin (sortedWeights S w).length,
      (sortedWeights S w)[m.1] = w v ∧
      (sortedWeights S w).eraseIdx m.1 = sortedWeights (eraseVert S v) w := by
  have hmem : w v ∈ sortedWeights S w := mem_sortedWeights.mpr ⟨v, hv, rfl⟩
  obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hmem
  refine ⟨⟨m, hm_lt⟩, hm_eq, ?_⟩
  apply eq_of_pairwise_ge_of_coe_eq
    ((sortedWeights_pairwise S w).sublist (List.eraseIdx_sublist _ _))
    (sortedWeights_pairwise _ _)
  classical
  have hcons : v ::ₘ (S.erase v).val = S.val := by
    have hins := Finset.insert_erase hv
    have hval := congrArg Finset.val hins
    rw [Finset.insert_val_of_notMem (Finset.notMem_erase v S)] at hval
    exact hval
  have herase_perm := perm_cons_eraseIdx (sortedWeights S w) m hm_lt
  have hcoe_eq : ((w v :: (sortedWeights S w).eraseIdx m : List ℤ) : Multiset ℤ) =
      ((w v :: sortedWeights (eraseVert S v) w : List ℤ) : Multiset ℤ) := by
    rw [← hm_eq, Multiset.coe_eq_coe.mpr herase_perm, sortedWeights_coe, ← Multiset.cons_coe,
      sortedWeights_coe, eraseVert_eq_erase, ← hcons, Multiset.map_cons, hm_eq]
  rw [← Multiset.cons_coe, ← Multiset.cons_coe] at hcoe_eq
  exact (Multiset.cons_inj_right (w v)).mp hcoe_eq

/-- Weight-preserving bijections between finite sets yield identical `sortedWeights`. -/
theorem sortedWeights_congr_equiv {S : Finset V} {T : Finset W}
    {w : V → ℤ} {w' : W → ℤ} (e : ↑(S : Set V) ≃ ↑(T : Set W))
    (hw : ∀ x : ↑(S : Set V), w' (e x).1 = w x.1) :
    sortedWeights S w = sortedWeights T w' := by
  classical
  apply eq_of_pairwise_ge_of_coe_eq (sortedWeights_pairwise S w) (sortedWeights_pairwise T w')
  rw [sortedWeights_coe, sortedWeights_coe]
  have hS : S.val.map w = S.attach.val.map (fun x : {x // x ∈ S} ↦ w x.1) := by
    conv_lhs => rw [← Multiset.attach_map_val S.val]
    rw [Multiset.map_map]
    rfl
  have hT : T.val.map w' = T.attach.val.map (fun y : {y // y ∈ T} ↦ w' y.1) := by
    conv_lhs => rw [← Multiset.attach_map_val T.val]
    rw [Multiset.map_map]
    rfl
  rw [hS, hT]
  have hmap : S.attach.val.map (fun x : {x // x ∈ S} ↦ e x) = T.attach.val := by
    apply Multiset.ext.mpr
    intro y
    have hndS : (S.attach.val.map (fun x : {x // x ∈ S} ↦ e x)).Nodup :=
      S.attach.nodup.map e.injective
    have hndT : T.attach.val.Nodup := T.attach.nodup
    rw [Multiset.nodup_iff_count_le_one] at hndS hndT
    have hmemS : y ∈ S.attach.val.map (fun x : {x // x ∈ S} ↦ e x) := by
      rw [Multiset.mem_map]
      exact ⟨e.symm y, Finset.mem_attach S _, e.apply_symm_apply y⟩
    have hmemT : y ∈ T.attach.val := Finset.mem_attach T y
    have h1 : Multiset.count y (S.attach.val.map (fun x : {x // x ∈ S} ↦ e x)) = 1 :=
      le_antisymm (hndS y) (Multiset.count_pos.mpr hmemS)
    have h2 : Multiset.count y T.attach.val = 1 :=
      le_antisymm (hndT y) (Multiset.count_pos.mpr hmemT)
    exact h1.trans h2.symm
  rw [← hmap, Multiset.map_map]
  congr 1
  funext x
  exact (hw x).symm

end SortedWeights

section CompleteGraphs

variable {V : Type*}

/-- Every vertex in a subset `S` of the complete graph `⊤` is feasible. -/
theorem isFeasibleMove_top (S : Finset V) {v : V} (hv : v ∈ S) :
    IsFeasibleMove (⊤ : SimpleGraph V) S v := by
  refine IsFeasibleMove.mk hv fun x y ↦ ?_
  by_cases hxy : x = y
  · subst hxy
    exact SimpleGraph.Reachable.refl _
  · have hadj : ((⊤ : SimpleGraph V).induce (eraseVert S v : Set V)).Adj x y :=
      fun h ↦ hxy (Subtype.ext h)
    exact hadj.reachable

/-- Exact closed-form evaluation of `ggVal` on the complete graph `⊤`: it equals the alternating
sum of all vertex weights in non-increasing order. -/
theorem ggVal_top_eq_altSum (w : V → ℤ) :
    ∀ S : Finset V, ggVal (⊤ : SimpleGraph V) w S = altSum (sortedWeights S w) S.card := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hvmax⟩ := Finset.exists_max_image S w hS
      have hfe : (feasibleFinset (⊤ : SimpleGraph V) S).Nonempty :=
        ⟨v, mem_feasibleFinset.mpr (isFeasibleMove_top S hv)⟩
      have hsorted := sortedWeights_eq_cons_of_max hv hvmax
      have hcard_pos : 1 ≤ S.card := Finset.one_le_card.mpr hS
      have hcard_eq : S.card = (eraseVert S v).card + 1 := by
        rw [card_eraseVert_of_mem hv]
        omega
      have hv_val : w v - ggVal (⊤ : SimpleGraph V) w (eraseVert S v) =
          altSum (sortedWeights S w) k := by
        rw [ih _ (hn ▸ card_eraseVert_lt hv) (eraseVert S v) rfl, ← hn, hcard_eq, hsorted,
          altSum_cons_succ]
      refine le_antisymm ?_ ?_
      · rw [ggVal_le_iff hfe]
        intro u hu
        rw [ih _ (hn ▸ card_eraseVert_lt hu.mem) (eraseVert S u) rfl]
        obtain ⟨m, hm_eq, hm_erase⟩ := exists_eraseIdx_sortedWeights (w := w) hu.mem
        have hL_len : (sortedWeights S w).length = S.card := sortedWeights_length S w
        have hL_pw : (sortedWeights S w).Pairwise (· ≥ ·) := sortedWeights_pairwise S w
        have hcard_u : (eraseVert S u).card = (sortedWeights S w).length - 1 := by
          rw [card_eraseVert_of_mem hu.mem, hL_len]
        rw [← hm_erase, hcard_u, ← hm_eq, ← hn, ← hL_len]
        have hsum := altSum_add_eraseIdx m.2
        rcases Nat.even_or_odd m.1 with heven | hodd
        · rw [heven.neg_one_pow, one_mul] at hsum
          have h0 := altSum_nonneg_of_even hL_pw heven (le_of_lt m.2)
          linarith
        · rw [hodd.neg_one_pow] at hsum
          have hm1 : 1 ≤ m.1 := by
            obtain ⟨r, hr⟩ := hodd
            omega
          have hge := getElem_le_altSum_of_odd hL_pw hodd hm1 (le_of_lt m.2)
          have hmono : (sortedWeights S w)[m.1] ≤ (sortedWeights S w)[m.1 - 1]'(by omega) :=
            List.pairwise_iff_getElem.mp hL_pw (m.1 - 1) m.1 (by omega) m.2 (by omega)
          linarith
      · rw [← hv_val]
        exact le_ggVal_of_isFeasibleMove (isFeasibleMove_top S hv)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

/-- Game value of the complete graph `⊤` on a finite type `V`. -/
theorem gameVal_top_eq_altSum [Finite V] (w : V → ℤ) :
    gameVal (⊤ : SimpleGraph V) w =
      altSum (sortedWeights (univFinset V) w) (univFinset V).card := by
  rw [gameVal_eq_ggVal]
  exact ggVal_top_eq_altSum w (univFinset V)

/-- Every greedy play on any subset `S` of the complete graph `⊤` is an optimal play. -/
theorem isOptimalPlay_of_isGreedyPlay_top {w : V → ℤ} {S : Finset V} {seq : List V}
    (hseq : IsGreedyPlay (⊤ : SimpleGraph V) w S seq) :
    IsOptimalPlay (⊤ : SimpleGraph V) w S seq := by
  induction hseq with
  | nil => exact .nil
  | @cons S v rest hm hrest ih =>
    refine .cons (IsOptimalMove.mk hm.isFeasibleMove ?_) ih
    rw [ggVal_top_eq_altSum, ggVal_top_eq_altSum]
    have hvmax : ∀ u ∈ S, w u ≤ w v := fun u hu ↦
      hm.le_of_isFeasibleMove (isFeasibleMove_top S hu)
    have hcard : S.card = (eraseVert S v).card + 1 := by
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hm.isFeasibleMove.mem⟩
      rw [card_eraseVert_of_mem hm.isFeasibleMove.mem]
      omega
    rw [hcard, sortedWeights_eq_cons_of_max hm.isFeasibleMove.mem hvmax, altSum_cons_succ]

/-- The greedy strategy is optimal on complete graphs `K_n` (Section 3, baseline fact). -/
theorem isGreedyOptimal_completeGraph [Finite V] (w : V → ℤ) :
    IsGreedyOptimal (⊤ : SimpleGraph V) w :=
  isGreedyOptimal_iff.mpr fun _ hseq ↦ isOptimalPlay_of_isGreedyPlay_top hseq

end CompleteGraphs

section StarFormula

/-- Recursive closed formula for the game value `val(E(c, L))` of a star with center weight `wc`
and non-increasing leaf weights `L` (Lemma `lema:val_estrela`). -/
def starValFormula (wc : ℤ) : List ℤ → ℤ
  | [] => wc
  | [l] => |l - wc|
  | l₁ :: l₂ :: rest => l₁ - starValFormula wc (l₂ :: rest)

/-- Base case `val(E(c, ∅)) = w(c)` (Lemma `lema:val_estrela`). -/
@[simp]
theorem starValFormula_nil (wc : ℤ) : starValFormula wc [] = wc := by
  rw [starValFormula]

/-- Base case `val(E(c, {l})) = |l - w(c)|` (Lemma `lema:val_estrela`). -/
@[simp]
theorem starValFormula_singleton (wc l : ℤ) : starValFormula wc [l] = |l - wc| := by
  rw [starValFormula]

/-- Recurrence `val(E(c, L)) = l₁ - val(E(c, L \ {l₁}))` for `|L| ≥ 2`
(Lemma `lema:val_estrela`). -/
@[simp]
theorem starValFormula_cons_cons (wc l₁ l₂ : ℤ) (rest : List ℤ) :
    starValFormula wc (l₁ :: l₂ :: rest) = l₁ - starValFormula wc (l₂ :: rest) := by
  rw [starValFormula]

/-- Closed-form expression of Lemma `lema:val_estrela`:
`starValFormula wc L = A_{k-1} + (-1)^{k-1} |l_k - wc|` for `L` nonempty of length `k`. -/
theorem starValFormula_eq_altSum (wc : ℤ) :
    ∀ {L : List ℤ} (hL : L ≠ []),
      starValFormula wc L =
        altSum L (L.length - 1) +
          (-1 : ℤ) ^ (L.length - 1) * |L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hL)
            Nat.one_pos) - wc| := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons l₁ rest ih =>
    intro _
    cases rest with
    | nil => simp
    | cons l₂ tail =>
      have hrec := ih (List.cons_ne_nil l₂ tail)
      simp only [starValFormula_cons_cons, List.length_cons, Nat.add_sub_cancel]
      simp only [List.length_cons, Nat.add_sub_cancel] at hrec
      rw [hrec, altSum_cons_succ, pow_succ]
      have hidx : (l₁ :: l₂ :: tail)[tail.length + 1]'(by simp) =
          (l₂ :: tail)[tail.length]'(by simp) := rfl
      rw [hidx]
      ring

/-- **Lemma `lema:soma_estrelas` (i)** (Sum of Stars, `m < k`): for `0 ≤ m` with `m + 1 < L.length`,
`starValFormula wc L + starValFormula wc (L.eraseIdx m) = 2 * A_m + (-1)^m * L[m]`
(0-indexed `m` corresponds to 1-indexed `m + 1 < k`). -/
theorem starValFormula_add_eraseIdx_of_lt (wc : ℤ) :
    ∀ {L : List ℤ} {m : ℕ} (hm : m + 1 < L.length),
      starValFormula wc L + starValFormula wc (L.eraseIdx m) =
        2 * altSum L m + (-1 : ℤ) ^ m * L[m]'(by omega) := by
  intro L
  induction L with
  | nil => intro _ hm; simp at hm
  | cons l₁ rest ih =>
    intro m hm
    cases rest with
    | nil =>
      simp only [List.length_singleton] at hm
      omega
    | cons l₂ tail =>
      cases m with
      | zero =>
        simp only [List.eraseIdx_zero, List.tail_cons, starValFormula_cons_cons, altSum_zero,
          pow_zero, one_mul, List.getElem_cons_zero]
        ring
      | succ m =>
        have hm' : m + 1 < (l₂ :: tail).length := by
          simp only [List.length_cons] at hm ⊢
          omega
        have htail_ne : ((l₂ :: tail).eraseIdx m) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          rw [List.length_eraseIdx_of_lt (by omega)] at hlen
          simp only [List.length_cons, List.length_nil] at hlen hm'
          omega
        cases her : (l₂ :: tail).eraseIdx m with
        | nil => exact absurd her htail_ne
        | cons y ys =>
          simp only [List.eraseIdx_cons_succ, her, starValFormula_cons_cons, altSum_cons_succ,
            List.getElem_cons_succ]
          have hrec := ih hm'
          rw [her] at hrec
          rw [pow_succ]
          linarith

/-- **Lemma `lema:soma_estrelas` (ii)** (Sum of Stars, `m = k`): for `L` of length `k ≥ 2`,
`starValFormula wc L + starValFormula wc (L.eraseIdx (k - 1)) = 2 * A_{k - 2} + (-1)^{k - 2} * D`
where `D = l_{k-1} + |l_{k-1} - wc| - |l_k - wc|`. -/
theorem starValFormula_add_eraseIdx_last (wc : ℤ) :
    ∀ {L : List ℤ} (hL : 2 ≤ L.length),
      starValFormula wc L + starValFormula wc (L.eraseIdx (L.length - 1)) =
        2 * altSum L (L.length - 2) +
          (-1 : ℤ) ^ (L.length - 2) *
            (L[L.length - 2]'(by omega) + |L[L.length - 2]'(by omega) - wc| -
              |L[L.length - 1]'(by omega) - wc|) := by
  intro L
  induction L with
  | nil => intro hL; simp at hL
  | cons l₁ rest ih =>
    intro hL
    cases rest with
    | nil =>
      simp only [List.length_singleton] at hL
      omega
    | cons l₂ tail =>
      cases tail with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.sub_self,
          List.eraseIdx_cons_succ, List.eraseIdx_zero, List.tail_cons, starValFormula_cons_cons,
          starValFormula_singleton, altSum_zero, pow_zero, one_mul, List.getElem_cons_zero,
          List.getElem_cons_succ]
        ring
      | cons l₃ rest' =>
        have hlen_sub : 2 ≤ (l₂ :: l₃ :: rest').length := by simp
        have hrec := ih hlen_sub
        have her_ne : ((l₂ :: l₃ :: rest').eraseIdx ((l₂ :: l₃ :: rest').length - 1)) ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          rw [List.length_eraseIdx_of_lt (by simp)] at hlen
          simp at hlen
        cases her : (l₂ :: l₃ :: rest').eraseIdx ((l₂ :: l₃ :: rest').length - 1) with
        | nil => exact absurd her her_ne
        | cons y ys =>
          simp only [List.length_cons, Nat.add_sub_cancel] at hrec her ⊢
          have hsub2 : rest'.length + 1 + 1 + 1 - 2 = rest'.length + 1 := by omega
          have hsub2' : rest'.length + 1 + 1 - 2 = rest'.length := by omega
          simp only [hsub2', her, starValFormula_cons_cons, List.getElem_cons_succ] at hrec
          simp only [List.eraseIdx_cons_succ, her, starValFormula_cons_cons, hsub2,
            altSum_cons_succ, pow_succ, List.getElem_cons_succ]
          linarith

/-- Elementary bounds on `D = a + |a - c| - |b - c|` when `b ≤ a` (used in Lemma `lema:desig`
and its dual lower bound). -/
private theorem star_last_diff_bounds {a b c : ℤ} (hba : b ≤ a) :
    b ≤ a + |a - c| - |b - c| ∧ a + |a - c| - |b - c| ≤ 2 * a - b := by
  rcases le_total c b with hcb | hbc
  · rw [abs_of_nonneg (by linarith : 0 ≤ a - c), abs_of_nonneg (by linarith : 0 ≤ b - c)]
    constructor <;> linarith
  · rcases le_total c a with hca | hac
    · rw [abs_of_nonneg (by linarith : 0 ≤ a - c), abs_of_nonpos (by linarith : b - c ≤ 0)]
      constructor <;> linarith
    · rw [abs_of_nonpos (by linarith : a - c ≤ 0), abs_of_nonpos (by linarith : b - c ≤ 0)]
      constructor <;> linarith

/-- **Lemma `lema:desig`** (Main Inequality, formula level): for a non-increasing sequence `L`,
center weight `wc`, and upper bound `wa` satisfying `∀ x ∈ L, x ≤ wa` and `wc ≤ wa`, for every
index `m < L.length`:
`starValFormula wc L + starValFormula wc (L.eraseIdx m) ≤ 2 * wa - L[m]`. -/
theorem starValFormula_add_eraseIdx_le {L : List ℤ} (hL : L.Pairwise (· ≥ ·))
    {wc wa : ℤ} (hL_le : ∀ x ∈ L, x ≤ wa) (hc_le : wc ≤ wa) {m : ℕ} (hm : m < L.length) :
    starValFormula wc L + starValFormula wc (L.eraseIdx m) ≤ 2 * wa - L[m] := by
  by_cases hlt : m + 1 < L.length
  · rw [starValFormula_add_eraseIdx_of_lt wc hlt]
    cases L with
    | nil => simp at hm
    | cons l₁ rest =>
      have hl₁ : l₁ ≤ wa := hL_le l₁ (List.mem_cons_self ..)
      rcases Nat.even_or_odd m with heven | hodd
      · rw [heven.neg_one_pow, one_mul]
        have hodd' : Odd (m + 1) := by
          obtain ⟨r, rfl⟩ := heven
          exact ⟨r, by omega⟩
        have hle := altSum_pred_add_le_head hL hodd' (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hle
        linarith
      · rw [hodd.neg_one_pow]
        have hle := altSum_le_head_of_odd hL hodd (le_of_lt hm)
        linarith
  · have hmeq : m = L.length - 1 := by omega
    subst hmeq
    by_cases h2 : 2 ≤ L.length
    · rw [starValFormula_add_eraseIdx_last wc h2]
      have hba : L[L.length - 1]'(by omega) ≤ L[L.length - 2]'(by omega) :=
        List.pairwise_iff_getElem.mp hL (L.length - 2) (L.length - 1) (by omega) (by omega)
          (by omega)
      have ⟨hD_lo, hD_hi⟩ := star_last_diff_bounds (c := wc) hba
      cases L with
      | nil => simp at h2
      | cons l₁ rest =>
        have hl₁ : l₁ ≤ wa := hL_le l₁ (List.mem_cons_self ..)
        rcases Nat.even_or_odd (l₁ :: rest).length with heven | hodd
        · have heven2 : Even ((l₁ :: rest).length - 2) := by
            obtain ⟨r, hr⟩ := heven
            exact ⟨r - 1, by omega⟩
          have hodd1 : Odd ((l₁ :: rest).length - 1) := by
            obtain ⟨r, hr⟩ := heven
            exact ⟨r - 1, by omega⟩
          rw [heven2.neg_one_pow, one_mul]
          have hle : altSum (l₁ :: rest) ((l₁ :: rest).length - 2) +
              (l₁ :: rest)[(l₁ :: rest).length - 2]'(by omega) ≤ l₁ := by
            simpa [Nat.sub_sub] using altSum_pred_add_le_head hL hodd1 (by omega) (by omega)
          linarith
        · have hodd2 : Odd ((l₁ :: rest).length - 2) := by
            obtain ⟨r, hr⟩ := hodd
            exact ⟨r - 1, by omega⟩
          rw [hodd2.neg_one_pow]
          have hle := altSum_le_head_of_odd hL hodd2 (by omega)
          linarith
    · cases L with
      | nil => simp at hm
      | cons l₁ rest =>
        cases rest with
        | nil =>
          simp only [List.length_singleton, Nat.sub_self, List.eraseIdx_zero, List.tail_cons,
            starValFormula_singleton, starValFormula_nil, List.getElem_cons_zero]
          have hl₁ : l₁ ≤ wa := hL_le l₁ (List.mem_cons_self ..)
          rcases le_total wc l₁ with h | h
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
        | cons _ _ =>
          simp only [List.length_cons] at h2
          omega

/-- Dual lower bound to Lemma `lema:desig` (formula level): for any non-increasing sequence `L`,
center weight `wc`, and index `m < L.length`:
`L[m] ≤ starValFormula wc L + starValFormula wc (L.eraseIdx m)`. -/
theorem le_starValFormula_add_eraseIdx {L : List ℤ} (hL : L.Pairwise (· ≥ ·))
    (wc : ℤ) {m : ℕ} (hm : m < L.length) :
    L[m] ≤ starValFormula wc L + starValFormula wc (L.eraseIdx m) := by
  by_cases hlt : m + 1 < L.length
  · rw [starValFormula_add_eraseIdx_of_lt wc hlt]
    rcases Nat.even_or_odd m with heven | hodd
    · rw [heven.neg_one_pow, one_mul]
      have h0 := altSum_nonneg_of_even hL heven (le_of_lt hm)
      linarith
    · rw [hodd.neg_one_pow]
      have hm1 : 1 ≤ m := by
        obtain ⟨r, rfl⟩ := hodd
        omega
      have hge := getElem_le_altSum_of_odd hL hodd hm1 (le_of_lt hm)
      have hmono : L[m] ≤ L[m - 1]'(by omega) :=
        List.pairwise_iff_getElem.mp hL (m - 1) m (by omega) hm (by omega)
      linarith
  · have hmeq : m = L.length - 1 := by omega
    subst hmeq
    by_cases h2 : 2 ≤ L.length
    · rw [starValFormula_add_eraseIdx_last wc h2]
      have hba : L[L.length - 1]'(by omega) ≤ L[L.length - 2]'(by omega) :=
        List.pairwise_iff_getElem.mp hL (L.length - 2) (L.length - 1) (by omega) (by omega)
          (by omega)
      have ⟨hD_lo, hD_hi⟩ := star_last_diff_bounds (c := wc) hba
      rcases Nat.even_or_odd L.length with heven | hodd
      · have heven2 : Even (L.length - 2) := by
          obtain ⟨r, hr⟩ := heven
          exact ⟨r - 1, by omega⟩
        rw [heven2.neg_one_pow, one_mul]
        have h0 := altSum_nonneg_of_even hL heven2 (by omega)
        linarith
      · obtain ⟨r, hr⟩ := hodd
        have hodd2 : Odd (L.length - 2) := ⟨r - 1, by omega⟩
        rw [hodd2.neg_one_pow]
        have hge := getElem_le_altSum_of_odd hL hodd2 (by omega) (by omega)
        have hmono : L[L.length - 2]'(by omega) ≤ L[L.length - 2 - 1]'(by omega) :=
          List.pairwise_iff_getElem.mp hL (L.length - 2 - 1) (L.length - 2) (by omega)
            (by omega) (by omega)
        linarith
    · cases L with
      | nil => simp at hm
      | cons l₁ rest =>
        cases rest with
        | nil =>
          simp only [List.length_singleton, Nat.sub_self, List.eraseIdx_zero, List.tail_cons,
            starValFormula_singleton, starValFormula_nil, List.getElem_cons_zero]
          have := le_abs_self (l₁ - wc)
          linarith
        | cons _ _ =>
          simp only [List.length_cons] at h2
          omega

end StarFormula

section StarGraphs

variable {V : Type*}

/-- Every leaf `v ≠ c` in a subset `S` containing `c` is a feasible move in `starGraph c`. -/
theorem isFeasibleMove_starGraph_leaf {c : V} {S : Finset V} (hc : c ∈ S) {v : V}
    (hv : v ∈ S) (hvc : v ≠ c) :
    IsFeasibleMove (starGraph c) S v := by
  refine IsFeasibleMove.mk hv fun x y ↦ ?_
  have hc' : c ∈ eraseVert S v := mem_eraseVert.mpr ⟨hvc.symm, hc⟩
  have hto_c : ∀ z : ↑(eraseVert S v : Set V),
      ((starGraph c).induce (eraseVert S v : Set V)).Reachable ⟨c, hc'⟩ z := by
    intro z
    by_cases hzc : z.1 = c
    · have : z = ⟨c, hc'⟩ := Subtype.ext hzc
      subst this
      exact SimpleGraph.Reachable.refl _
    · have hadj : ((starGraph c).induce (eraseVert S v : Set V)).Adj ⟨c, hc'⟩ z :=
        starGraph_center_adj (Ne.symm hzc)
      exact hadj.reachable
  exact (hto_c x).symm.trans (hto_c y)

/-- When `c ∈ S` and `3 ≤ S.card` (at least two leaves), the center `c` is NOT a feasible move
in `starGraph c`. -/
theorem not_isFeasibleMove_starGraph_center {c : V} {S : Finset V} (hc : c ∈ S)
    (hcard : 3 ≤ S.card) :
    ¬ IsFeasibleMove (starGraph c) S c := by
  intro hfeas
  have her_card : 2 ≤ (eraseVert S c).card := by
    rw [card_eraseVert_of_mem hc]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (eraseVert S c).card)
  obtain ⟨p⟩ := hfeas.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  cases p with
  | nil => exact hxy rfl
  | @cons _ z _ hadj _ =>
    have hxz : (starGraph c).Adj x z.1 := hadj
    rw [starGraph_adj] at hxz
    rcases hxz.2 with rfl | hzc
    · exact (mem_eraseVert.mp hx).1 rfl
    · exact (mem_eraseVert.mp z.2).1 hzc

/-- When `c ∈ S` and `S.card ≤ 2`, every vertex of `S` (including the center `c`) is feasible
in `starGraph c`. -/
theorem isFeasibleMove_starGraph_of_card_le_two {c : V} {S : Finset V}
    (hcard : S.card ≤ 2) {v : V} (hv : v ∈ S) :
    IsFeasibleMove (starGraph c) S v := by
  refine IsFeasibleMove.mk hv fun x y ↦ ?_
  have her : (eraseVert S v).card ≤ 1 := by
    rw [card_eraseVert_of_mem hv]
    omega
  have hxy : x.1 = y.1 := Finset.card_le_one.mp her x.1 x.2 y.1 y.2
  have : x = y := Subtype.ext hxy
  subst this
  exact SimpleGraph.Reachable.refl _

/-- In a star graph `K_{1,n}` with `n ≥ 2` leaves (`3 ≤ |V|`), the center `c` is a cut vertex. -/
theorem starGraph_isCutVertex_center [Finite V] (c : V) (hcard : 3 ≤ (univFinset V).card) :
    (starGraph c).IsCutVertex c := by
  by_contra hncut
  have hfeas := (isFeasibleMove_univ_iff_not_isCutVertex (connected_starGraph c) c).mpr hncut
  exact not_isFeasibleMove_starGraph_center (mem_univFinset c) hcard hfeas

/-- Every leaf `v ≠ c` of `starGraph c` is not a cut vertex. -/
theorem starGraph_not_isCutVertex_leaf [Finite V] (c : V) {v : V} (hvc : v ≠ c) :
    ¬ (starGraph c).IsCutVertex v :=
  (isFeasibleMove_univ_iff_not_isCutVertex (connected_starGraph c) v).mp
    (isFeasibleMove_starGraph_leaf (mem_univFinset c) (mem_univFinset v) hvc)

/-- **Lemma `lema:val_estrela`** (Star Value) on arbitrary subsets `S` containing `c`:
`ggVal (starGraph c) w S = starValFormula (w c) (sortedWeights (eraseVert S c) w)`. -/
theorem ggVal_starGraph_eq (c : V) (w : V → ℤ) :
    ∀ S : Finset V, c ∈ S →
      ggVal (starGraph c) w S = starValFormula (w c) (sortedWeights (eraseVert S c) w) := by
  classical
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    intro hc
    by_cases hcard3 : 3 ≤ S.card
    · have hleaves_ne : (eraseVert S c).Nonempty := by
        rw [← Finset.card_pos, card_eraseVert_of_mem hc]
        omega
      obtain ⟨l₁, hl₁, hl₁max⟩ := Finset.exists_max_image (eraseVert S c) w hleaves_ne
      have hl₁S : l₁ ∈ S := (mem_eraseVert.mp hl₁).2
      have hl₁c : l₁ ≠ c := (mem_eraseVert.mp hl₁).1
      have hfe : (feasibleFinset (starGraph c) S).Nonempty :=
        ⟨l₁, mem_feasibleFinset.mpr (isFeasibleMove_starGraph_leaf hc hl₁S hl₁c)⟩
      set L := sortedWeights (eraseVert S c) w with hL_def
      have hL_len : 2 ≤ L.length := by
        rw [sortedWeights_length, card_eraseVert_of_mem hc]
        omega
      have hL_cons : L = w l₁ :: sortedWeights (eraseVert (eraseVert S c) l₁) w :=
        sortedWeights_eq_cons_of_max hl₁ hl₁max
      have htail_ne : sortedWeights (eraseVert (eraseVert S c) l₁) w ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [hL_cons] at hL_len
        simp only [List.length_cons, hlen, List.length_nil] at hL_len
        omega
      have hstar_rec : starValFormula (w c) L =
          w l₁ - starValFormula (w c) (sortedWeights (eraseVert (eraseVert S c) l₁) w) := by
        cases htail : sortedWeights (eraseVert (eraseVert S c) l₁) w with
        | nil => exact absurd htail htail_ne
        | cons l₂ rest =>
          rw [hL_cons, htail, starValFormula_cons_cons]
      have hl₁_val : w l₁ - ggVal (starGraph c) w (eraseVert S l₁) = starValFormula (w c) L := by
        have hc' : c ∈ eraseVert S l₁ := mem_eraseVert.mpr ⟨hl₁c.symm, hc⟩
        rw [ih _ (hn ▸ card_eraseVert_lt hl₁S) (eraseVert S l₁) rfl hc', eraseVert_comm, hstar_rec]
      refine le_antisymm ?_ ?_
      · rw [ggVal_le_iff hfe]
        intro u hu
        have huc : u ≠ c := fun h ↦ not_isFeasibleMove_starGraph_center hc hcard3 (h ▸ hu)
        have huL : u ∈ eraseVert S c := mem_eraseVert.mpr ⟨huc, hu.mem⟩
        have hc' : c ∈ eraseVert S u := mem_eraseVert.mpr ⟨huc.symm, hc⟩
        rw [ih _ (hn ▸ card_eraseVert_lt hu.mem) (eraseVert S u) rfl hc', eraseVert_comm]
        obtain ⟨m, hm_eq, hm_erase⟩ := exists_eraseIdx_sortedWeights (w := w) huL
        rw [← hm_erase, ← hm_eq]
        have hlow := le_starValFormula_add_eraseIdx (sortedWeights_pairwise (eraseVert S c) w)
          (w c) m.2
        linarith
      · rw [← hl₁_val]
        exact le_ggVal_of_isFeasibleMove (isFeasibleMove_starGraph_leaf hc hl₁S hl₁c)
    · have hle2 : S.card ≤ 2 := by omega
      by_cases h1 : S.card = 1
      · have hS_eq : S = {c} := Finset.card_eq_one.mp h1 |>.elim fun x hx ↦ by
          have : c = x := Finset.mem_singleton.mp (hx ▸ hc)
          exact this ▸ hx
        subst hS_eq
        have her : eraseVert ({c} : Finset V) c = ∅ := by
          ext x
          simp
        rw [ggVal_singleton, her, sortedWeights_empty, starValFormula_nil]
      · have h2 : S.card = 2 := by
          have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨c, hc⟩
          omega
        have her_card : (eraseVert S c).card = 1 := by
          rw [card_eraseVert_of_mem hc]
          omega
        obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp her_card
        have hl_mem : l ∈ eraseVert S c := hl_eq ▸ Finset.mem_singleton_self l
        have hlS : l ∈ S := (mem_eraseVert.mp hl_mem).2
        have hlc : l ≠ c := (mem_eraseVert.mp hl_mem).1
        have hS_pair : S = {c, l} := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            by_cases hxc : x = c
            · exact Or.inl hxc
            · right
              have : x ∈ eraseVert S c := mem_eraseVert.mpr ⟨hxc, hx⟩
              rw [hl_eq, Finset.mem_singleton] at this
              exact this
          · rintro (rfl | rfl)
            · exact hc
            · exact hlS
        have her_l : eraseVert S l = {c} := by
          ext x
          rw [mem_eraseVert, hS_pair, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton]
          constructor
          · rintro ⟨hxl, rfl | rfl⟩
            · rfl
            · exact absurd rfl hxl
          · rintro rfl
            exact ⟨hlc.symm, Or.inl rfl⟩
        have hfe : (feasibleFinset (starGraph c) S).Nonempty :=
          ⟨c, mem_feasibleFinset.mpr (isFeasibleMove_starGraph_of_card_le_two hle2 hc)⟩
        rw [hl_eq, sortedWeights_singleton, starValFormula_singleton]
        refine le_antisymm ?_ ?_
        · rw [ggVal_le_iff hfe]
          intro u hu
          have hu_cases : u = c ∨ u = l := by
            have := hu.mem
            rw [hS_pair, Finset.mem_insert, Finset.mem_singleton] at this
            exact this
          rcases hu_cases with huc | hul
          · rw [huc, hl_eq, ggVal_singleton, abs_sub_comm]
            exact le_abs_self (w c - w l)
          · rw [hul, her_l, ggVal_singleton]
            exact le_abs_self (w l - w c)
        · rcases le_total (w c) (w l) with hcl | hlc_w
          · rw [abs_of_nonneg (by linarith)]
            have hstep := le_ggVal_of_isFeasibleMove (w := w)
              (isFeasibleMove_starGraph_of_card_le_two (c := c) hle2 hlS)
            rwa [her_l, ggVal_singleton] at hstep
          · rw [abs_of_nonpos (by linarith), neg_sub]
            have hstep := le_ggVal_of_isFeasibleMove (w := w)
              (isFeasibleMove_starGraph_of_card_le_two (c := c) hle2 hc)
            rwa [hl_eq, ggVal_singleton] at hstep

/-- **Lemma `lema:val_estrela`** (Star Value) on `gameVal (starGraph c) w`:
`gameVal (starGraph c) w = starValFormula (w c) (sortedWeights (eraseVert (univFinset V) c) w)`. -/
theorem gameVal_starGraph_eq [Finite V] (c : V) (w : V → ℤ) :
    gameVal (starGraph c) w =
      starValFormula (w c) (sortedWeights (eraseVert (univFinset V) c) w) := by
  rw [gameVal_eq_ggVal]
  exact ggVal_starGraph_eq c w (univFinset V) (mem_univFinset c)

/-- **Lemma `lema:val_estrela`** (closed alternating-sum form): for a star graph `starGraph c`
with `k ≥ 1` leaves (`L` the non-increasing list of leaf weights),
`val(E(c, L)) = A_{k-1} + (-1)^{k-1} |l_k - w(c)|`. -/
theorem gameVal_starGraph_eq_altSum [Finite V] (c : V) (w : V → ℤ)
    (hleaves : (eraseVert (univFinset V) c).Nonempty) :
    gameVal (starGraph c) w =
      altSum (sortedWeights (eraseVert (univFinset V) c) w)
          ((sortedWeights (eraseVert (univFinset V) c) w).length - 1) +
        (-1 : ℤ) ^ ((sortedWeights (eraseVert (univFinset V) c) w).length - 1) *
          |(sortedWeights (eraseVert (univFinset V) c) w)[
              (sortedWeights (eraseVert (univFinset V) c) w).length - 1]'(Nat.sub_lt
                (by simpa [sortedWeights_length] using hleaves.card_pos) Nat.one_pos) - w c| := by
  rw [gameVal_starGraph_eq]
  have hpos : 0 < (sortedWeights (eraseVert (univFinset V) c) w).length := by
    simpa [sortedWeights_length] using hleaves.card_pos
  exact starValFormula_eq_altSum (w c) (List.ne_nil_of_length_pos hpos)

/-- Every greedy play on any subset `S` of `starGraph c` containing `c` is an optimal play. -/
theorem isOptimalPlay_of_isGreedyPlay_starGraph {c : V} {w : V → ℤ} :
    ∀ {S : Finset V} {seq : List V}, c ∈ S →
      IsGreedyPlay (starGraph c) w S seq →
      IsOptimalPlay (starGraph c) w S seq := by
  intro S seq hc hseq
  induction hseq with
  | nil => exact absurd hc (Finset.notMem_empty c)
  | @cons S v rest hm hrest ih =>
    by_cases hvc : v = c
    · subst hvc
      have hle2 : S.card ≤ 2 := by
        by_contra hgt
        exact not_isFeasibleMove_starGraph_center hc (by omega) hm.isFeasibleMove
      by_cases h1 : S.card = 1
      · have hS_eq : S = {v} := Finset.card_eq_one.mp h1 |>.elim fun x hx ↦ by
          have : v = x := Finset.mem_singleton.mp (hx ▸ hc)
          exact this ▸ hx
        have her : eraseVert S v = ∅ := by
          ext x
          rw [mem_eraseVert, hS_eq, Finset.mem_singleton]
          exact ⟨fun h ↦ absurd h.2 h.1, fun h ↦ absurd h (Finset.notMem_empty x)⟩
        have hopt_move : IsOptimalMove (starGraph v) w S v :=
          IsOptimalMove.mk hm.isFeasibleMove (by
            rw [hS_eq, ggVal_singleton, ← hS_eq, her, ggVal_empty, sub_zero])
        have hrest_opt : IsOptimalPlay (starGraph v) w (eraseVert S v) rest := by
          rw [her] at hrest ⊢
          generalize hE : (∅ : Finset V) = E at hrest ⊢
          cases hrest with
          | nil => exact .nil
          | cons hm' _ =>
            subst hE
            exact absurd hm'.isFeasibleMove.mem (Finset.notMem_empty _)
        exact .cons hopt_move hrest_opt
      · have h2 : S.card = 2 := by
          have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨v, hc⟩
          omega
        have her_card : (eraseVert S v).card = 1 := by
          rw [card_eraseVert_of_mem hc]
          omega
        obtain ⟨l, hl_eq⟩ := Finset.card_eq_one.mp her_card
        have hl_mem : l ∈ eraseVert S v := hl_eq ▸ Finset.mem_singleton_self l
        have hlS : l ∈ S := (mem_eraseVert.mp hl_mem).2
        have hwl_le : w l ≤ w v :=
          hm.le_of_isFeasibleMove (isFeasibleMove_starGraph_of_card_le_two hle2 hlS)
        have hopt_move : IsOptimalMove (starGraph v) w S v :=
          IsOptimalMove.mk hm.isFeasibleMove (by
            rw [ggVal_starGraph_eq v w S hc, hl_eq, sortedWeights_singleton,
              starValFormula_singleton, ggVal_singleton, abs_of_nonpos (by linarith), neg_sub])
        have hrest_opt : IsOptimalPlay (starGraph v) w (eraseVert S v) rest := by
          rw [hl_eq] at hrest ⊢
          generalize hT : ({l} : Finset V) = T at hrest ⊢
          cases hrest with
          | nil => exact absurd hT (Finset.singleton_ne_empty l)
          | @cons _ u rest' hmu hrest' =>
            subst hT
            have hul : u = l := Finset.mem_singleton.mp hmu.isFeasibleMove.mem
            subst hul
            have her_u : eraseVert ({u} : Finset V) u = ∅ := by
              ext x
              simp
            have hmu_opt : IsOptimalMove (starGraph v) w {u} u :=
              IsOptimalMove.mk hmu.isFeasibleMove
                (by rw [ggVal_singleton, her_u, ggVal_empty, sub_zero])
            refine .cons hmu_opt ?_
            rw [her_u] at hrest' ⊢
            generalize hE : (∅ : Finset V) = E at hrest' ⊢
            cases hrest' with
            | nil => exact .nil
            | cons hm'' _ =>
              subst hE
              exact absurd hm''.isFeasibleMove.mem (Finset.notMem_empty _)
        exact .cons hopt_move hrest_opt
    · have hc' : c ∈ eraseVert S v := mem_eraseVert.mpr ⟨Ne.symm hvc, hc⟩
      have hopt_move : IsOptimalMove (starGraph c) w S v := by
        refine IsOptimalMove.mk hm.isFeasibleMove ?_
        rw [ggVal_starGraph_eq c w S hc, ggVal_starGraph_eq c w (eraseVert S v) hc',
          eraseVert_comm]
        by_cases hcard3 : 3 ≤ S.card
        · have hvmax : ∀ u ∈ eraseVert S c, w u ≤ w v := fun u hu ↦
            hm.le_of_isFeasibleMove
              (isFeasibleMove_starGraph_leaf hc (mem_eraseVert.mp hu).2 (mem_eraseVert.mp hu).1)
          have hv_mem : v ∈ eraseVert S c := mem_eraseVert.mpr ⟨hvc, hm.isFeasibleMove.mem⟩
          have hcons := sortedWeights_eq_cons_of_max hv_mem hvmax
          have htail_ne : sortedWeights (eraseVert (eraseVert S c) v) w ≠ [] := by
            intro hnil
            have hlen := congrArg List.length hnil
            rw [List.length_nil, sortedWeights_length, card_eraseVert_of_mem hv_mem,
              card_eraseVert_of_mem hc] at hlen
            omega
          cases htail : sortedWeights (eraseVert (eraseVert S c) v) w with
          | nil => exact absurd htail htail_ne
          | cons l₂ rest' =>
            rw [hcons, htail, starValFormula_cons_cons]
        · have hle2 : S.card ≤ 2 := by omega
          have h2 : S.card = 2 := by
            have hcard_ge : 2 ≤ S.card :=
              Finset.one_lt_card.mpr ⟨c, hc, v, hm.isFeasibleMove.mem, Ne.symm hvc⟩
            omega
          have her_c : eraseVert S c = {v} := by
            have hcard1 : (eraseVert S c).card = 1 := by
              rw [card_eraseVert_of_mem hc]
              omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
            have hv_mem : v ∈ eraseVert S c := mem_eraseVert.mpr ⟨hvc, hm.isFeasibleMove.mem⟩
            have : v = x := Finset.mem_singleton.mp (hx ▸ hv_mem)
            exact this ▸ hx
          have her_cv : eraseVert (eraseVert S c) v = ∅ := by
            rw [her_c]
            ext x
            simp
          have hwc_le : w c ≤ w v :=
            hm.le_of_isFeasibleMove (isFeasibleMove_starGraph_of_card_le_two hle2 hc)
          rw [her_cv, her_c, sortedWeights_singleton, sortedWeights_empty,
            starValFormula_singleton, starValFormula_nil, abs_of_nonneg (by linarith)]
      exact .cons hopt_move (ih hc')

/-- **Theorem `teo:gulosa_estrela`** (Optimality of the Greedy Strategy on Star Graphs):
the greedy strategy is optimal on every finite star graph `starGraph c`. -/
theorem isGreedyOptimal_starGraph [Finite V] (c : V) (w : V → ℤ) :
    IsGreedyOptimal (starGraph c) w :=
  isGreedyOptimal_iff.mpr fun _ hseq ↦
    isOptimalPlay_of_isGreedyPlay_starGraph (mem_univFinset c) hseq

/-- **Theorem `teo:gulosa_estrela`** specialized to `K_{1,n} = starGraphN n` for every `n : ℕ`
(in particular every `n ≥ 1`). -/
theorem isGreedyOptimal_starGraphN (n : ℕ) (w : Unit ⊕ Fin n → ℤ) :
    IsGreedyOptimal (starGraphN n) w :=
  isGreedyOptimal_starGraph (Sum.inl ()) w

/-- Greedy optimality on `CS_{(1,n)}` (`completeSplitGraph 1 n`), stated in the Introduction. -/
theorem isGreedyOptimal_completeSplitOne (n : ℕ) (w : Fin 1 ⊕ Fin n → ℤ) :
    IsGreedyOptimal (completeSplitGraph 1 n) w := by
  let e := completeSplitOneIsoStarGraphN n
  exact (isGreedyOptimal_congr_iso e (w' := fun y ↦ w (e.symm y))
    (fun v ↦ by simp)).mpr (isGreedyOptimal_starGraphN n _)

/-- Deleting a leaf `l ≠ c` from `starGraph c` yields a star graph with center `⟨c, hcl⟩`. -/
def deleteVertStarGraphIso (c : V) {l : V} (hlc : l ≠ c) :
    deleteVert (starGraph c) l ≃g starGraph (⟨c, hlc.symm⟩ : {u : V // u ≠ l}) where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro x y
    simp only [Equiv.refl_apply, deleteVert_adj, starGraph_adj, ne_eq, Subtype.ext_iff]

/-- Weight-preserving evaluation of deleting a leaf `l ≠ c` from `starGraph c`. -/
theorem gameVal_deleteVert_starGraph_eq [Finite V] (c : V) (w : V → ℤ) {l : V} (hlc : l ≠ c) :
    gameVal (deleteVert (starGraph c) l) (fun u ↦ w u.1) =
      starValFormula (w c) (sortedWeights (eraseVert (eraseVert (univFinset V) c) l) w) := by
  refine (gameVal_congr_iso (deleteVertStarGraphIso c hlc) (w' := fun u ↦ w u.1)
    (fun _ ↦ rfl)).trans ?_
  rw [gameVal_starGraph_eq]
  congr 1
  let e : ↑(eraseVert (univFinset {u : V // u ≠ l}) ⟨c, hlc.symm⟩ : Set {u : V // u ≠ l}) ≃
      ↑(eraseVert (eraseVert (univFinset V) c) l : Set V) :=
    { toFun := fun x ↦
        ⟨x.1.1, mem_eraseVert.mpr ⟨x.1.2, mem_eraseVert.mpr
          ⟨fun h ↦ (mem_eraseVert.mp x.2).1 (Subtype.ext h), mem_univFinset _⟩⟩⟩
      invFun := fun y ↦
        ⟨⟨y.1, (mem_eraseVert.mp y.2).1⟩, mem_eraseVert.mpr
          ⟨fun h ↦ (mem_eraseVert.mp (mem_eraseVert.mp y.2).2).1 (congrArg Subtype.val h),
            mem_univFinset _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact sortedWeights_congr_equiv e (fun _ ↦ rfl)

/-- **Lemma `lema:soma_estrelas` (i)** at the graph level (`m < k`): for `starGraph c`, if a leaf
`l ≠ c` sits at 0-based index `m` in the descending leaf list `L` with `m + 1 < L.length`, then
`val(E(c, L)) + val(E(c, L^{-m})) = 2 A_m + (-1)^m l_m`. -/
theorem gameVal_starGraph_add_deleteVert_of_lt [Finite V] (c : V) (w : V → ℤ)
    {l : V} (hlc : l ≠ c) {m : ℕ}
    (hm : m + 1 < (sortedWeights (eraseVert (univFinset V) c) w).length)
    (heq : (sortedWeights (eraseVert (univFinset V) c) w)[m]'(by omega) = w l)
    (herase : (sortedWeights (eraseVert (univFinset V) c) w).eraseIdx m =
      sortedWeights (eraseVert (eraseVert (univFinset V) c) l) w) :
    gameVal (starGraph c) w + gameVal (deleteVert (starGraph c) l) (fun u ↦ w u.1) =
      2 * altSum (sortedWeights (eraseVert (univFinset V) c) w) m + (-1 : ℤ) ^ m * w l := by
  rw [gameVal_starGraph_eq, gameVal_deleteVert_starGraph_eq c w hlc, ← herase, ← heq]
  exact starValFormula_add_eraseIdx_of_lt (w c) hm

/-- **Lemma `lema:soma_estrelas` (ii)** at the graph level (`m = k`, `k ≥ 2`): removing the
smallest leaf `l` from `starGraph c` yields
`val(E(c, L)) + val(E(c, L^{-k})) = 2 A_{k-2} + (-1)^{k-2} D` with
`D = l_{k-1} + |l_{k-1} - w(c)| - |l_k - w(c)|`. -/
theorem gameVal_starGraph_add_deleteVert_last [Finite V] (c : V) (w : V → ℤ)
    {l : V} (hlc : l ≠ c)
    (h2 : 2 ≤ (sortedWeights (eraseVert (univFinset V) c) w).length)
    (herase : (sortedWeights (eraseVert (univFinset V) c) w).eraseIdx
        ((sortedWeights (eraseVert (univFinset V) c) w).length - 1) =
      sortedWeights (eraseVert (eraseVert (univFinset V) c) l) w) :
    gameVal (starGraph c) w + gameVal (deleteVert (starGraph c) l) (fun u ↦ w u.1) =
      2 * altSum (sortedWeights (eraseVert (univFinset V) c) w)
          ((sortedWeights (eraseVert (univFinset V) c) w).length - 2) +
        (-1 : ℤ) ^ ((sortedWeights (eraseVert (univFinset V) c) w).length - 2) *
          ((sortedWeights (eraseVert (univFinset V) c) w)[
              (sortedWeights (eraseVert (univFinset V) c) w).length - 2]'(by omega) +
            |(sortedWeights (eraseVert (univFinset V) c) w)[
              (sortedWeights (eraseVert (univFinset V) c) w).length - 2]'(by omega) - w c| -
            |(sortedWeights (eraseVert (univFinset V) c) w)[
              (sortedWeights (eraseVert (univFinset V) c) w).length - 1]'(by omega) - w c|) := by
  rw [gameVal_starGraph_eq, gameVal_deleteVert_starGraph_eq c w hlc, ← herase]
  exact starValFormula_add_eraseIdx_last (w c) h2

/-- **Lemma `lema:desig`** (Main Inequality) directly on star graphs `starGraph c`: if `wa ≥ w v`
for every vertex `v`, then for every leaf `l ≠ c`,
`gameVal (starGraph c) w + gameVal (deleteVert (starGraph c) l) (w ∘ Subtype.val) ≤ 2 * wa - w l`.
-/
theorem gameVal_starGraph_add_deleteVert_le [Finite V] (c : V) (w : V → ℤ) {wa : ℤ}
    (hwa : ∀ v, w v ≤ wa) {l : V} (hlc : l ≠ c) :
    gameVal (starGraph c) w + gameVal (deleteVert (starGraph c) l) (fun u ↦ w u.1) ≤
      2 * wa - w l := by
  rw [gameVal_starGraph_eq, gameVal_deleteVert_starGraph_eq c w hlc]
  have hl_mem : l ∈ eraseVert (univFinset V) c := mem_eraseVert.mpr ⟨hlc, mem_univFinset l⟩
  obtain ⟨m, hm_eq, hm_erase⟩ := exists_eraseIdx_sortedWeights (w := w) hl_mem
  rw [← hm_erase, ← hm_eq]
  refine starValFormula_add_eraseIdx_le (sortedWeights_pairwise _ _) ?_ (hwa c) m.2
  intro x hx
  obtain ⟨u, -, rfl⟩ := mem_sortedWeights.mp hx
  exact hwa u

/-- Dual lower bound to Lemma `lema:desig` directly on star graphs `starGraph c`: for every
leaf `l ≠ c`,
`w l ≤ gameVal (starGraph c) w + gameVal (deleteVert (starGraph c) l) (w ∘ Subtype.val)`. -/
theorem le_gameVal_starGraph_add_deleteVert [Finite V] (c : V) (w : V → ℤ) {l : V} (hlc : l ≠ c) :
    w l ≤ gameVal (starGraph c) w + gameVal (deleteVert (starGraph c) l) (fun u ↦ w u.1) := by
  rw [gameVal_starGraph_eq, gameVal_deleteVert_starGraph_eq c w hlc]
  have hl_mem : l ∈ eraseVert (univFinset V) c := mem_eraseVert.mpr ⟨hlc, mem_univFinset l⟩
  obtain ⟨m, hm_eq, hm_erase⟩ := exists_eraseIdx_sortedWeights (w := w) hl_mem
  rw [← hm_erase, ← hm_eq]
  exact le_starValFormula_add_eraseIdx (sortedWeights_pairwise _ _) (w c) m.2

end StarGraphs

end Papers.arxiv_2608_12053
