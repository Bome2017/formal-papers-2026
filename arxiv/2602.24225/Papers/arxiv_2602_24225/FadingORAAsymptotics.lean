module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2602_24225.FadingORA

import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Extr

/-!
# Orthogonal Resource Allocation (ORA): Integer Rounding and Asymptotic Optimality Limit

This module formalizes the integer-grid simplex rounding map
$M_I : \Delta^{K-1} \to \Delta_n^{K-1}$ (**Remark 4**), the
varying-blocklength and varying-rate sequential error-bound limits, and the first-order asymptotic
optimality limit (**Theorem 9**, Appendix K `\label{orasiml_proof}`) of Adeel
Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading Channel"*
(`arXiv:2602.24225v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_24225.oraRoundSimplex`: largest-remainder rounding map $M_I$ sending
  $\vec{v} \in \Delta^{K-1}$ to $\vec{w} \in \Delta_n^{K-1}$ with $|v_i - w_i| < 1/n$ and
  zero preservation (`oraRoundSimplex_mem_intSimplex`, `abs_sub_oraRoundSimplex_lt`,
  `oraRoundSimplex_eq_zero_of_eq_zero`, `tendsto_oraRoundSimplex`).
* `Papers.arxiv_2602_24225.tendsto_blockErrorBound_ora_of_eq_zero`,
  `tendsto_blockErrorBound_ora_of_gt_capacity`, `tendsto_blockErrorBound_ora_of_lt_capacity`:
  varying-blocklength and varying-rate sequential limits of
  $\mathcal{E}(w_i^{(k)} n_k, R / w_i^{(k)}, \gamma P)$.
* `Papers.arxiv_2602_24225.tendsto_oraFiniteObj_subseq`, `tendsto_oraFiniteObj_seq`,
  `tendsto_sSup_oraFiniteObj`: dominated-convergence limit of $T_n(\vec{w}^{(n)})$ and
  convergence of $\max_{\vec{w} \in \Delta_n^{K-1}} T_n(\vec{w})$ to
  $\max_{\vec{v} \in \Delta^{K-1}} T(\vec{v})$.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section IV: Theorem 9 (`\label{orasiml}`, lines 1296--1302) and Remark 4
    (`\label{vtowmapping}`, lines 1305--1315).
  - Appendix K: Proof of Theorem 9 (`\label{orasiml_proof}`, lines 3124--3164).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Largest-Remainder Integer-Grid Simplex Rounding Map -/

section RoundingMap

/-- Comparator on `Fin K` ordering coordinates by decreasing fractional part
$f_i = v_i n - \lfloor v_i n \rfloor$, breaking ties by smaller coordinate index. -/
def oraRoundRel {K : ℕ} (n : ℕ) (v : Fin K → ℝ) (i j : Fin K) : Prop :=
  let f : Fin K → ℝ := fun k ↦ v k * (n : ℝ) - (Nat.floor (v k * (n : ℝ)) : ℝ)
  f j < f i ∨ (f j = f i ∧ i ≤ j)

theorem oraRoundRel_def {K : ℕ} (n : ℕ) (v : Fin K → ℝ) (i j : Fin K) :
    oraRoundRel n v i j =
      (v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ) <
          v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ) ∨
        (v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ) =
            v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ) ∧ i ≤ j)) := by rfl

instance isTotal_oraRoundRel {K : ℕ} (n : ℕ) (v : Fin K → ℝ) :
    Std.Total (oraRoundRel n v) where
  total i j := by
    rw [oraRoundRel_def, oraRoundRel_def]
    rcases lt_trichotomy
        (v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ))
        (v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ)) with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total i j with hij | hji
      · exact Or.inl (Or.inr ⟨h, hij⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hji⟩)
    · exact Or.inr (Or.inl h)

instance isAntisymm_oraRoundRel {K : ℕ} (n : ℕ) (v : Fin K → ℝ) :
    Std.Antisymm (oraRoundRel n v) where
  antisymm i j hij hji := by
    rw [oraRoundRel_def] at hij hji
    rcases hij with h1 | ⟨h1, hle1⟩ <;> rcases hji with h2 | ⟨h2, hle2⟩
    · linarith
    · linarith
    · linarith
    · exact le_antisymm hle1 hle2

instance isTrans_oraRoundRel {K : ℕ} (n : ℕ) (v : Fin K → ℝ) :
    IsTrans (Fin K) (oraRoundRel n v) where
  trans i j k hij hjk := by
    rw [oraRoundRel_def] at hij hjk ⊢
    rcases hij with h1 | ⟨h1, hle1⟩ <;> rcases hjk with h2 | ⟨h2, hle2⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inl (h2 ▸ h1)
    · exact Or.inl (h1 ▸ h2)
    · exact Or.inr ⟨h2.trans h1, hle1.trans hle2⟩

instance decidableRel_oraRoundRel {K : ℕ} (n : ℕ) (v : Fin K → ℝ) :
    DecidableRel (oraRoundRel n v) :=
  Classical.decRel _

/-- Largest-remainder rounding map $M_I : \Delta^{K-1} \to \Delta_n^{K-1}$ assigning the
integer remainder $r = n - \sum_i \lfloor v_i n \rfloor$ to the $r$ coordinates with the largest
fractional parts $v_i n - \lfloor v_i n \rfloor$. For $n = 0$ it returns $v$. -/
def oraRoundSimplex {K : ℕ} (n : ℕ) (v : Fin K → ℝ) : Fin K → ℝ :=
  if n = 0 then v
  else
    let r : ℕ := n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ))
    let sorted : List (Fin K) := (Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)
    let topIdx : Finset (Fin K) := (sorted.take r).toFinset
    fun i ↦ ((Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0 : ℕ) : ℝ) / (n : ℝ)

theorem oraRoundSimplex_def {K : ℕ} (n : ℕ) (v : Fin K → ℝ) :
    oraRoundSimplex n v =
      if n = 0 then v
      else
        let r : ℕ := n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ))
        let sorted : List (Fin K) := (Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)
        let topIdx : Finset (Fin K) := (sorted.take r).toFinset
        fun i ↦ ((Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0 : ℕ) : ℝ) / (n : ℝ) :=
  by rfl

@[simp]
theorem oraRoundSimplex_zero {K : ℕ} (v : Fin K → ℝ) : oraRoundSimplex 0 v = v := by
  rw [oraRoundSimplex_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private lemma oraRound_frac_bounds {K : ℕ} {n : ℕ} {v : Fin K → ℝ} (hv : v ∈ probSimplex K)
    (i : Fin K) :
    0 ≤ v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ) ∧
      v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ) < 1 := by
  have hnn : 0 ≤ v i * (n : ℝ) :=
    mul_nonneg ((mem_probSimplex_iff.mp hv).1 i) (Nat.cast_nonneg n)
  exact ⟨sub_nonneg.mpr (Nat.floor_le hnn),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

private lemma oraRound_sum_floor_le {K : ℕ} (n : ℕ) {v : Fin K → ℝ} (hv : v ∈ probSimplex K) :
    ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) ≤ n := by
  have hreal : ((∑ i : Fin K, Nat.floor (v i * (n : ℝ)) : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ i : Fin K, (Nat.floor (v i * (n : ℝ)) : ℝ)
        ≤ ∑ i : Fin K, v i * (n : ℝ) :=
          Finset.sum_le_sum fun i _ ↦
            Nat.floor_le (mul_nonneg ((mem_probSimplex_iff.mp hv).1 i) (Nat.cast_nonneg n))
      _ = (∑ i : Fin K, v i) * (n : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (n : ℝ) := by rw [(mem_probSimplex_iff.mp hv).2, one_mul]
  exact_mod_cast hreal

private lemma oraRound_rem_eq_sum_frac {K : ℕ} (n : ℕ) {v : Fin K → ℝ} (hv : v ∈ probSimplex K) :
    ((n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) : ℕ) : ℝ) =
      ∑ i : Fin K, (v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ)) := by
  rw [Nat.cast_sub (oraRound_sum_floor_le n hv), Nat.cast_sum, Finset.sum_sub_distrib,
    ← Finset.sum_mul, (mem_probSimplex_iff.mp hv).2, one_mul]

private lemma oraRound_rem_lt_card_pos_frac {K : ℕ} (n : ℕ) {v : Fin K → ℝ}
    (hv : v ∈ probSimplex K)
    (hr : 0 < n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ))) :
    n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) <
      (Finset.univ.filter fun j : Fin K ↦
        0 < v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ)).card := by
  let f : Fin K → ℝ := fun j ↦ v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ)
  let P : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ 0 < f j
  have hsum_eq : ∑ j : Fin K, f j = ∑ j ∈ P, f j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact le_antisymm hj (oraRound_frac_bounds hv j).1
  have hP_ne : P.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ((n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) : ℕ) : ℝ) = 0 := by
      rw [oraRound_rem_eq_sum_frac n hv, hsum_eq, hne, Finset.sum_empty]
    have hpos : (0 : ℝ) < ((n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr hr
    linarith
  have hlt_real : ((n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) : ℕ) : ℝ) < (P.card : ℝ) := by
    rw [oraRound_rem_eq_sum_frac n hv, hsum_eq]
    calc ∑ j ∈ P, f j
        < ∑ _j ∈ P, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hP_ne fun j _ ↦ (oraRound_frac_bounds hv j).2
      _ = (P.card : ℝ) := by simp
  exact_mod_cast hlt_real

private lemma oraRound_rem_le_K {K : ℕ} (n : ℕ) {v : Fin K → ℝ} (hv : v ∈ probSimplex K) :
    n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ)) ≤ K := by
  rcases Nat.eq_zero_or_pos (n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ))) with h0 | hpos
  · omega
  · have hlt := oraRound_rem_lt_card_pos_frac n hv hpos
    have hcard : (Finset.univ.filter fun j : Fin K ↦
        0 < v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ)).card ≤ K := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin K ↦
        0 < v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ))
    omega

private lemma oraRound_pos_frac_of_mem_topIdx {K : ℕ} (n : ℕ) {v : Fin K → ℝ}
    (hv : v ∈ probSimplex K) {i : Fin K}
    (hi : i ∈ (((Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)).take
      (n - ∑ j : Fin K, Nat.floor (v j * (n : ℝ)))).toFinset) :
    0 < v i * (n : ℝ) - (Nat.floor (v i * (n : ℝ)) : ℝ) := by
  let r : ℕ := n - ∑ j : Fin K, Nat.floor (v j * (n : ℝ))
  let sorted : List (Fin K) := (Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)
  let topIdx : Finset (Fin K) := (sorted.take r).toFinset
  have hsorted_len : sorted.length = K := by
    simp [sorted, Finset.length_sort]
  have hsorted_nodup : sorted.Nodup := Finset.sort_nodup _ _
  have htake_nodup : (sorted.take r).Nodup := hsorted_nodup.sublist (List.take_sublist r sorted)
  have htop_card : topIdx.card = r := by
    rw [List.toFinset_card_of_nodup htake_nodup, List.length_take, hsorted_len,
      min_eq_left (oraRound_rem_le_K n hv)]
  have hr_pos : 0 < r := by
    have hne : topIdx.Nonempty := ⟨i, hi⟩
    rw [← htop_card]
    exact hne.card_pos
  have hlt_P := oraRound_rem_lt_card_pos_frac n hv hr_pos
  by_contra hnot
  push Not at hnot
  have hsub : (Finset.univ.filter fun j : Fin K ↦
      0 < v j * (n : ℝ) - (Nat.floor (v j * (n : ℝ)) : ℝ)) ⊆ topIdx := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hj_mem : j ∈ sorted := (Finset.mem_sort _).mpr (Finset.mem_univ j)
    rw [← List.take_append_drop r sorted] at hj_mem
    rcases List.mem_append.mp hj_mem with hj_take | hj_drop
    · exact List.mem_toFinset.mpr hj_take
    · have hpair : (sorted.take r ++ sorted.drop r).Pairwise (oraRoundRel n v) := by
        rw [List.take_append_drop]
        exact Finset.pairwise_sort _ _
      have hrel : oraRoundRel n v i j :=
        (List.pairwise_append.mp hpair).2.2 i (List.mem_toFinset.mp hi) j hj_drop
      rw [oraRoundRel_def] at hrel
      rcases hrel with h1 | ⟨h1, _⟩ <;> linarith
  have hcard_le := Finset.card_le_card hsub
  rw [htop_card] at hcard_le
  exact absurd hcard_le (not_le_of_gt hlt_P)

/-- For $n \ge 1$ and $\vec{v} \in \Delta^{K-1}$, the rounded vector $M_I(\vec{v})$ lies in the
integer-grid simplex $\Delta_n^{K-1}$. -/
theorem oraRoundSimplex_mem_intSimplex {K n : ℕ} (hn : 1 ≤ n) {v : Fin K → ℝ}
    (hv : v ∈ probSimplex K) :
    oraRoundSimplex n v ∈ intSimplex n K := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r : ℕ := n - ∑ i : Fin K, Nat.floor (v i * (n : ℝ))
  let sorted : List (Fin K) := (Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)
  let topIdx : Finset (Fin K) := (sorted.take r).toFinset
  have hsorted_len : sorted.length = K := by simp [sorted, Finset.length_sort]
  have htake_nodup : (sorted.take r).Nodup :=
    (Finset.sort_nodup _ _).sublist (List.take_sublist r sorted)
  have htop_card : topIdx.card = r := by
    rw [List.toFinset_card_of_nodup htake_nodup, List.length_take, hsorted_len,
      min_eq_left (oraRound_rem_le_K n hv)]
  have hw_eq : ∀ i : Fin K, oraRoundSimplex n v i =
      ((Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0 : ℕ) : ℝ) / (n : ℝ) := fun i ↦ by
    rw [oraRoundSimplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  rw [mem_intSimplex_iff, mem_probSimplex_iff]
  refine ⟨⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · rw [hw_eq i]; positivity
  · simp_rw [hw_eq]
    rw [← Finset.sum_div]
    have hnum : (∑ i : Fin K, ((Nat.floor (v i * (n : ℝ)) +
        if i ∈ topIdx then 1 else 0 : ℕ) : ℝ)) = (n : ℝ) := by
      rw [← Nat.cast_sum]
      have hnat :
          (∑ i : Fin K, (Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0)) = n := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, htop_card]
        exact Nat.add_sub_of_le (oraRound_sum_floor_le n hv)
      exact_mod_cast hnat
    rw [hnum, div_self hn_pos.ne']
  · refine ⟨((Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0 : ℕ) : ℤ), ?_⟩
    rw [hw_eq i, div_mul_cancel₀ _ hn_pos.ne', Int.cast_natCast]

/-- Coordinatewise approximation accuracy $|v_i - (M_I(\vec{v}))_i| < 1/n$ for $n \ge 1$ and
$\vec{v} \in \Delta^{K-1}$. -/
theorem abs_sub_oraRoundSimplex_lt {K n : ℕ} (hn : 1 ≤ n) {v : Fin K → ℝ}
    (hv : v ∈ probSimplex K) (i : Fin K) :
    |v i - oraRoundSimplex n v i| < 1 / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let r : ℕ := n - ∑ j : Fin K, Nat.floor (v j * (n : ℝ))
  let sorted : List (Fin K) := (Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)
  let topIdx : Finset (Fin K) := (sorted.take r).toFinset
  have hw_eq : oraRoundSimplex n v i =
      ((Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0 : ℕ) : ℝ) / (n : ℝ) := by
    rw [oraRoundSimplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  have hfrac := oraRound_frac_bounds (n := n) hv i
  set m : ℕ := Nat.floor (v i * (n : ℝ))
  set f_i : ℝ := v i * (n : ℝ) - (m : ℝ)
  have hvi : v i = ((m : ℝ) + f_i) / (n : ℝ) := by
    dsimp only [f_i]
    field_simp [hn_pos.ne']
    ring
  rw [hw_eq]
  change |v i - ((m + if i ∈ topIdx then 1 else 0 : ℕ) : ℝ) / (n : ℝ)| < 1 / (n : ℝ)
  rw [hvi]
  by_cases hi : i ∈ topIdx
  · have hfi_pos : 0 < f_i := oraRound_pos_frac_of_mem_topIdx n hv hi
    have hite : (if i ∈ topIdx then (1 : ℕ) else 0) = 1 :=
      ite_eq_left_iff.mpr fun h ↦ absurd hi h
    rw [hite, Nat.cast_add, Nat.cast_one]
    have hdiff : ((m : ℝ) + f_i) / (n : ℝ) - ((m : ℝ) + 1) / (n : ℝ) =
        -((1 - f_i) / (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    rw [hdiff, abs_neg, abs_of_pos (div_pos (by linarith [hfrac.2]) hn_pos)]
    exact div_lt_div_of_pos_right (by linarith) hn_pos
  · have hite : (if i ∈ topIdx then (1 : ℕ) else 0) = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hi
    rw [hite, add_zero]
    have hdiff : ((m : ℝ) + f_i) / (n : ℝ) - (m : ℝ) / (n : ℝ) = f_i / (n : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    rw [hdiff, abs_of_nonneg (div_nonneg hfrac.1 hn_pos.le)]
    exact div_lt_div_of_pos_right hfrac.2 hn_pos

/-- Zero-coordinate preservation: if $v_i = 0$ then $(M_I(\vec{v}))_i = 0$. -/
theorem oraRoundSimplex_eq_zero_of_eq_zero {K n : ℕ} (hn : 1 ≤ n) {v : Fin K → ℝ}
    (hv : v ∈ probSimplex K) {i : Fin K} (hvi : v i = 0) :
    oraRoundSimplex n v i = 0 := by
  have hn0 : n ≠ 0 := by omega
  let r : ℕ := n - ∑ j : Fin K, Nat.floor (v j * (n : ℝ))
  let sorted : List (Fin K) := (Finset.univ : Finset (Fin K)).sort (oraRoundRel n v)
  let topIdx : Finset (Fin K) := (sorted.take r).toFinset
  have hnot_mem : i ∉ topIdx := by
    intro hi
    have hpos := oraRound_pos_frac_of_mem_topIdx n hv hi
    simp [hvi] at hpos
  rw [oraRoundSimplex_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  change ((Nat.floor (v i * (n : ℝ)) + if i ∈ topIdx then 1 else 0 : ℕ) : ℝ) / (n : ℝ) = 0
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_mem, hvi, zero_mul, Nat.floor_zero, add_zero,
    Nat.cast_zero, zero_div]

/-- Convergence of the integer-grid rounding approximation $M_I(\vec{v}) \to \vec{v}$ as
$n \to \infty$ for every $\vec{v} \in \Delta^{K-1}$. -/
theorem tendsto_oraRoundSimplex {K : ℕ} {v : Fin K → ℝ} (hv : v ∈ probSimplex K) :
    Tendsto (fun n : ℕ ↦ oraRoundSimplex n v) atTop (𝓝 v) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hdist : dist (oraRoundSimplex n v i) (v i) = |v i - oraRoundSimplex n v i| := by
    rw [Real.dist_eq, abs_sub_comm]
  rw [hdist]
  refine (abs_sub_oraRoundSimplex_lt hn1 hv i).trans ?_
  have hle : ((N : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (one_div_le_one_div_of_le (by positivity) hle).trans_lt hN

end RoundingMap

/-! ### 2. Varying-Blocklength and Varying-Rate Error-Bound Limits -/

section SequentialErrorLimits

private lemma gallagerExp_anti_left {R₁ R₂ ρ : ℝ} (hρ : 0 ≤ ρ) (hR : R₁ ≤ R₂) :
    gallagerExp R₂ ρ ≤ gallagerExp R₁ ρ := by
  rw [gallagerExp_def]
  refine csSup_le ⟨gallagerObj R₂ ρ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_trans ?_ (gallagerObj_le_gallagerExp hρ hlam)
  rw [gallagerObj_def, gallagerObj_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : lam * R₁ * Real.log 2 ≤ lam * R₂ * Real.log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hlam.1) hlog2.le
  linarith

private lemma tendsto_sqrt_atTop_local : Tendsto Real.sqrt atTop atTop := by
  refine (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦ ?_
  exact (Real.sqrt_eq_rpow x).symm

/-- Sequential error-bound limit at a zero-allocation coordinate ($v_i = 0$): for any grid
sequence $\vec{w}^{(k)} \in \Delta_{n_k}^{K-1}$ converging to $\vec{v}$ with $n_k \to \infty$
and $v_i = 0$, $\mathcal{E}(w_i^{(k)} n_k, R / w_i^{(k)}, \gamma P) \to 1$. -/
theorem tendsto_blockErrorBound_ora_of_eq_zero {K : ℕ} {R P γ : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hγ : 0 < γ) {nSeq : ℕ → ℕ} (hnSeq : Tendsto nSeq atTop atTop) {wSeq : ℕ → Fin K → ℝ}
    {v : Fin K → ℝ} (hw : ∀ᶠ k in atTop, wSeq k ∈ intSimplex (nSeq k) K)
    (hconv : Tendsto wSeq atTop (𝓝 v)) {i : Fin K} (hvi : v i = 0) :
    Tendsto (fun k ↦ blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P))
      atTop (𝓝 1) := by
  have hρ_pos : 0 < γ * P := mul_pos hγ hP
  have hv_pos : 0 < Real.sqrt (awgnTotalVar (γ * P)) :=
    Real.sqrt_pos.mpr (awgnTotalVar_pos hρ_pos)
  have hcap_nn : 0 ≤ awgnCapacity (γ * P) := by
    rw [awgnCapacity_def]
    exact Real.logb_nonneg (by norm_num) (by linarith)
  have hw_i : Tendsto (fun k ↦ wSeq k i) atTop (𝓝 0) := by
    simpa [hvi] using (tendsto_pi_nhds.mp hconv i)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcdf_ev : ∀ᶠ x : ℝ in atTop, 1 - ε < stdNormalCDF x :=
    tendsto_stdNormalCDF_atTop.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hcdf_ev
  let M : ℝ := max (awgnCapacity (γ * P) + 1)
    (awgnCapacity (γ * P) + T * Real.sqrt (awgnTotalVar (γ * P)))
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hRM_pos : 0 < R / M := div_pos hR hM_pos
  have hev : ∀ᶠ k in atTop,
      wSeq k ∈ intSimplex (nSeq k) K ∧ 1 ≤ nSeq k ∧ wSeq k i < R / M := by
    filter_upwards [hw, hnSeq.eventually (Ici_mem_atTop 1),
      hw_i.eventually (Iio_mem_nhds hRM_pos)] with k hwk hnk hwlt
    exact ⟨hwk, hnk, hwlt⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hwk, hnk, hwlt⟩ := hN k hk
  have hle1 : blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P) ≤ 1 :=
    blockErrorBound_le_one _ _ _
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle1)]
  have hgt : 1 - ε < blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P) := by
    obtain ⟨hw_prob, hnat⟩ := mem_intSimplex_iff_nat.mp hwk
    have hw_nn : 0 ≤ wSeq k i := (mem_probSimplex_iff.mp hw_prob).1 i
    rcases hw_nn.eq_or_lt with hw0 | hw_pos
    · rw [← hw0, zero_mul, blockErrorBound_zero_left]
      linarith
    · obtain ⟨m, hm⟩ := hnat i
      have hn_pos : (0 : ℝ) < (nSeq k : ℝ) := Nat.cast_pos.mpr hnk
      have hm_pos_real : (0 : ℝ) < (m : ℝ) := hm ▸ mul_pos hw_pos hn_pos
      have hm_ge1 : 1 ≤ m := Nat.cast_pos.mp hm_pos_real
      have hkn_ge1 : (1 : ℝ) ≤ wSeq k i * (nSeq k : ℝ) := by
        rw [hm]; exact_mod_cast hm_ge1
      have hkn_pos : 0 < wSeq k i * (nSeq k : ℝ) := lt_of_lt_of_le zero_lt_one hkn_ge1
      have hRk_gt : M < R / wSeq k i := by
        rw [lt_div_iff₀ hw_pos, mul_comm]
        exact (lt_div_iff₀ hM_pos).mp hwlt
      have hcap_lt : awgnCapacity (γ * P) < R / wSeq k i :=
        lt_of_lt_of_le (by linarith : awgnCapacity (γ * P) < awgnCapacity (γ * P) + 1)
          ((le_max_left _ _).trans hRk_gt.le)
      rw [blockErrorBound_def, normalErrorBound_of_pos hkn_pos hρ_pos,
        expErrorBound_of_pos hkn_pos hρ_pos,
        gallagerExp_eq_zero_of_capacity_le hρ_pos.le hcap_lt.le, mul_zero, Real.exp_zero,
        min_eq_left (min_le_left _ _)]
      refine lt_min (by linarith) ?_
      have hsqrt_ge1 : 1 ≤ Real.sqrt (wSeq k i * (nSeq k : ℝ)) := by
        simpa using Real.sqrt_le_sqrt hkn_ge1
      have hlog_nn : 0 ≤ Real.logb 2 (wSeq k i * (nSeq k : ℝ)) /
          (2 * Real.sqrt (wSeq k i * (nSeq k : ℝ))) :=
        div_nonneg (Real.logb_nonneg (by norm_num) hkn_ge1) (by positivity)
      have harg_ge : T ≤ (Real.sqrt (wSeq k i * (nSeq k : ℝ)) *
          (R / wSeq k i - awgnCapacity (γ * P)) +
            Real.logb 2 (wSeq k i * (nSeq k : ℝ)) /
              (2 * Real.sqrt (wSeq k i * (nSeq k : ℝ)))) /
          Real.sqrt (awgnTotalVar (γ * P)) := by
        rw [le_div_iff₀ hv_pos]
        have hM_ge : T * Real.sqrt (awgnTotalVar (γ * P)) ≤ M - awgnCapacity (γ * P) := by
          have := le_max_right (awgnCapacity (γ * P) + 1)
            (awgnCapacity (γ * P) + T * Real.sqrt (awgnTotalVar (γ * P)))
          linarith
        have hdiff_pos : 0 < R / wSeq k i - awgnCapacity (γ * P) := sub_pos.mpr hcap_lt
        have hmul_ge : R / wSeq k i - awgnCapacity (γ * P) ≤
            Real.sqrt (wSeq k i * (nSeq k : ℝ)) * (R / wSeq k i - awgnCapacity (γ * P)) := by
          nlinarith
        linarith
      have hcdf_gt : 1 - ε < stdNormalCDF ((Real.sqrt (wSeq k i * (nSeq k : ℝ)) *
          (R / wSeq k i - awgnCapacity (γ * P)) +
            Real.logb 2 (wSeq k i * (nSeq k : ℝ)) /
              (2 * Real.sqrt (wSeq k i * (nSeq k : ℝ)))) /
          Real.sqrt (awgnTotalVar (γ * P))) := hT _ harg_ge
      have htwo_nn : (0 : ℝ) ≤ 2 / Real.sqrt (wSeq k i * (nSeq k : ℝ)) := by positivity
      linarith
  linarith

/-- Sequential error-bound limit above capacity at a positive-allocation coordinate: if $v_i > 0$
and $C(\gamma P) < R / v_i$, then $\mathcal{E}(w_i^{(k)} n_k, R / w_i^{(k)}, \gamma P) \to 1$. -/
theorem tendsto_blockErrorBound_ora_of_gt_capacity {K : ℕ} {R P γ : ℝ} (hP : 0 < P) (hγ : 0 < γ)
    {nSeq : ℕ → ℕ} (hnSeq : Tendsto nSeq atTop atTop) {wSeq : ℕ → Fin K → ℝ} {v : Fin K → ℝ}
    (hconv : Tendsto wSeq atTop (𝓝 v)) {i : Fin K} (hvi : 0 < v i)
    (hcap : awgnCapacity (γ * P) < R / v i) :
    Tendsto (fun k ↦ blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P))
      atTop (𝓝 1) := by
  have hρ_pos : 0 < γ * P := mul_pos hγ hP
  have hv_pos : 0 < Real.sqrt (awgnTotalVar (γ * P)) :=
    Real.sqrt_pos.mpr (awgnTotalVar_pos hρ_pos)
  let δ : ℝ := (R / v i - awgnCapacity (γ * P)) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hcap)
  have hcap_add : awgnCapacity (γ * P) + δ < R / v i := by dsimp only [δ]; linarith
  have hw_i : Tendsto (fun k ↦ wSeq k i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp hconv i
  have hR_conv : Tendsto (fun k ↦ R / wSeq k i) atTop (𝓝 (R / v i)) :=
    tendsto_const_nhds.div hw_i hvi.ne'
  have hhalf_pos : 0 < v i / 2 := half_pos hvi
  have hscale_top : Tendsto (fun k ↦ (v i / 2) * (nSeq k : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hnSeq).const_mul_atTop hhalf_pos
  have hlow : Tendsto (fun k ↦
      min (1 : ℝ) (stdNormalCDF (Real.sqrt ((v i / 2) * (nSeq k : ℝ)) * δ /
        Real.sqrt (awgnTotalVar (γ * P))))) atTop (𝓝 1) := by
    have harg : Tendsto (fun k ↦
        Real.sqrt ((v i / 2) * (nSeq k : ℝ)) * δ / Real.sqrt (awgnTotalVar (γ * P)))
        atTop atTop :=
      ((tendsto_sqrt_atTop_local.comp hscale_top).atTop_mul_const hδ).atTop_div_const hv_pos
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min (tendsto_stdNormalCDF_atTop.comp harg)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Eventually.of_forall fun k ↦ blockErrorBound_le_one _ _ _)
  filter_upwards [hw_i.eventually (Ioi_mem_nhds (half_lt_self hvi)),
    hR_conv.eventually (Ioi_mem_nhds hcap_add),
    hscale_top.eventually (Ici_mem_atTop (1 : ℝ))] with k hw_gt hR_gt hsc_ge1
  have hkn_ge : (v i / 2) * (nSeq k : ℝ) ≤ wSeq k i * (nSeq k : ℝ) :=
    mul_le_mul_of_nonneg_right hw_gt.le (Nat.cast_nonneg _)
  have hkn_ge1 : (1 : ℝ) ≤ wSeq k i * (nSeq k : ℝ) := hsc_ge1.trans hkn_ge
  have hkn_pos : 0 < wSeq k i * (nSeq k : ℝ) := lt_of_lt_of_le zero_lt_one hkn_ge1
  have hcap_lt : awgnCapacity (γ * P) < R / wSeq k i := by linarith
  rw [blockErrorBound_def, normalErrorBound_of_pos hkn_pos hρ_pos,
    expErrorBound_of_pos hkn_pos hρ_pos,
    gallagerExp_eq_zero_of_capacity_le hρ_pos.le hcap_lt.le, mul_zero, Real.exp_zero,
    min_eq_left (min_le_left _ _)]
  refine min_le_min le_rfl ?_
  have hlog_nn : 0 ≤ Real.logb 2 (wSeq k i * (nSeq k : ℝ)) /
      (2 * Real.sqrt (wSeq k i * (nSeq k : ℝ))) :=
    div_nonneg (Real.logb_nonneg (by norm_num) hkn_ge1) (by positivity)
  have hsqrt_le : Real.sqrt ((v i / 2) * (nSeq k : ℝ)) ≤
      Real.sqrt (wSeq k i * (nSeq k : ℝ)) := Real.sqrt_le_sqrt hkn_ge
  have hnum_le : Real.sqrt ((v i / 2) * (nSeq k : ℝ)) * δ ≤
      Real.sqrt (wSeq k i * (nSeq k : ℝ)) * (R / wSeq k i - awgnCapacity (γ * P)) +
        Real.logb 2 (wSeq k i * (nSeq k : ℝ)) / (2 * Real.sqrt (wSeq k i * (nSeq k : ℝ))) := by
    have hdiff_ge : δ ≤ R / wSeq k i - awgnCapacity (γ * P) := by linarith
    have hmul_le : Real.sqrt ((v i / 2) * (nSeq k : ℝ)) * δ ≤
        Real.sqrt (wSeq k i * (nSeq k : ℝ)) * (R / wSeq k i - awgnCapacity (γ * P)) :=
      mul_le_mul hsqrt_le hdiff_ge hδ.le (Real.sqrt_nonneg _)
    linarith
  have hcdf_le := monotone_stdNormalCDF (div_le_div_of_nonneg_right hnum_le hv_pos.le)
  have htwo_nn : (0 : ℝ) ≤ 2 / Real.sqrt (wSeq k i * (nSeq k : ℝ)) := by positivity
  linarith

/-- Sequential error-bound limit below capacity at a positive-allocation coordinate: if $v_i > 0$
and $R / v_i < C(\gamma P)$, then $\mathcal{E}(w_i^{(k)} n_k, R / w_i^{(k)}, \gamma P) \to 0$. -/
theorem tendsto_blockErrorBound_ora_of_lt_capacity {K : ℕ} {R P γ : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hγ : 0 < γ) {nSeq : ℕ → ℕ} (hnSeq : Tendsto nSeq atTop atTop) {wSeq : ℕ → Fin K → ℝ}
    {v : Fin K → ℝ} (hconv : Tendsto wSeq atTop (𝓝 v)) {i : Fin K} (hvi : 0 < v i)
    (hcap : R / v i < awgnCapacity (γ * P)) :
    Tendsto (fun k ↦ blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P))
      atTop (𝓝 0) := by
  have hρ_pos : 0 < γ * P := mul_pos hγ hP
  let R' : ℝ := (R / v i + awgnCapacity (γ * P)) / 2
  have hR'_gt : R / v i < R' := by dsimp only [R']; linarith
  have hR'_lt : R' < awgnCapacity (γ * P) := by dsimp only [R']; linarith
  have hR'_pos : 0 < R' := (div_pos hR hvi).trans hR'_gt
  have hE_pos : 0 < gallagerExp R' (γ * P) :=
    gallagerExp_pos_of_lt_capacity hρ_pos.le hR'_pos.le hR'_lt
  have hw_i : Tendsto (fun k ↦ wSeq k i) atTop (𝓝 (v i)) := tendsto_pi_nhds.mp hconv i
  have hR_conv : Tendsto (fun k ↦ R / wSeq k i) atTop (𝓝 (R / v i)) :=
    tendsto_const_nhds.div hw_i hvi.ne'
  have hhalf_pos : 0 < v i / 2 := half_pos hvi
  have hlim : Tendsto (fun k ↦ Real.exp (-((v i / 2) * (nSeq k : ℝ)) * gallagerExp R' (γ * P)))
      atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ -((v i / 2) * (nSeq k : ℝ)) * gallagerExp R' (γ * P))
        atTop atBot := by
      have hpos_top : Tendsto (fun k ↦ ((v i / 2) * (nSeq k : ℝ)) * gallagerExp R' (γ * P))
          atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp hnSeq).const_mul_atTop hhalf_pos).atTop_mul_const
          hE_pos
      refine (tendsto_neg_atTop_atBot.comp hpos_top).congr fun k ↦ ?_
      dsimp
      ring
    exact Real.tendsto_exp_atBot.comp hmul
  refine squeeze_zero' (Eventually.of_forall fun k ↦ blockErrorBound_nonneg _ _ _) ?_ hlim
  filter_upwards [hw_i.eventually (Ioi_mem_nhds (half_lt_self hvi)),
    hR_conv.eventually (Iio_mem_nhds hR'_gt),
    hnSeq.eventually (Ici_mem_atTop 1)] with k hw_gt hR_lt hnk
  have hkn_ge : (v i / 2) * (nSeq k : ℝ) ≤ wSeq k i * (nSeq k : ℝ) :=
    mul_le_mul_of_nonneg_right hw_gt.le (Nat.cast_nonneg _)
  have hkn_pos : 0 < wSeq k i * (nSeq k : ℝ) :=
    lt_of_lt_of_le (mul_pos hhalf_pos (Nat.cast_pos.mpr hnk)) hkn_ge
  refine (min_le_right _ _).trans ?_
  rw [expErrorBound_of_pos hkn_pos hρ_pos]
  apply Real.exp_le_exp.mpr
  have hE_le : gallagerExp R' (γ * P) ≤ gallagerExp (R / wSeq k i) (γ * P) :=
    gallagerExp_anti_left hρ_pos.le hR_lt.le
  have hprod : ((v i / 2) * (nSeq k : ℝ)) * gallagerExp R' (γ * P) ≤
      (wSeq k i * (nSeq k : ℝ)) * gallagerExp (R / wSeq k i) (γ * P) :=
    mul_le_mul hkn_ge hE_le hE_pos.le hkn_pos.le
  linarith

end SequentialErrorLimits

/-! ### 3. Dominated Convergence and First-Order Asymptotic Optimality Limit -/

section AsymptoticLimit

private lemma measurable_gallagerExp_max_zero_local (R : ℝ) :
    Measurable fun ρ : ℝ ↦ gallagerExp R (max 0 ρ) := by
  refine Monotone.measurable fun ρ₁ ρ₂ h12 ↦ ?_
  have h1 : 0 ≤ max 0 ρ₁ := le_max_left _ _
  have h2 : 0 ≤ max 0 ρ₂ := le_max_left _ _
  have hm : max 0 ρ₁ ≤ max 0 ρ₂ := max_le_max_left 0 h12
  rw [gallagerExp_def]
  refine csSup_le ⟨gallagerObj R (max 0 ρ₁) 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  refine le_trans ?_ (gallagerObj_le_gallagerExp h2 hlam)
  rw [gallagerObj_def, gallagerObj_def]
  have hpos : 0 < 1 + max 0 ρ₁ / (1 + lam) := by
    have : 0 ≤ max 0 ρ₁ / (1 + lam) := div_nonneg h1 (by linarith [hlam.1])
    linarith
  have hle : 1 + max 0 ρ₁ / (1 + lam) ≤ 1 + max 0 ρ₂ / (1 + lam) := by
    have : max 0 ρ₁ / (1 + lam) ≤ max 0 ρ₂ / (1 + lam) :=
      div_le_div_of_nonneg_right hm (by linarith [hlam.1])
    linarith
  have hlog := Real.log_le_log hpos hle
  nlinarith [hlam.1]

private lemma measurable_blockErrorBound_right_local (n R : ℝ) :
    Measurable fun ρ : ℝ ↦ blockErrorBound n R ρ := by
  have hexp : Measurable fun ρ : ℝ ↦ expErrorBound n R ρ := by
    by_cases hn : n ≤ 0
    · have heq : (fun ρ : ℝ ↦ expErrorBound n R ρ) = fun _ ↦ (1 : ℝ) := by
        ext ρ; rw [expErrorBound_def]
        split_ifs with h
        · rfl
        · exact absurd (Or.inl hn) h
      rw [heq]; exact measurable_const
    · push Not at hn
      have heq : (fun ρ : ℝ ↦ expErrorBound n R ρ) =
          fun ρ ↦ if ρ ≤ 0 then 1 else Real.exp (-n * gallagerExp R (max 0 ρ)) := by
        ext ρ
        by_cases hρ : ρ ≤ 0
        · rw [expErrorBound_def]
          split_ifs with h1
          · rfl
          · exact absurd (Or.inr hρ) h1
        · push Not at hρ
          rw [expErrorBound_of_pos hn hρ]
          split_ifs
          · linarith
          · rw [max_eq_right hρ.le]
      rw [heq]
      exact Measurable.ite measurableSet_Iic measurable_const
        ((measurable_const.mul (measurable_gallagerExp_max_zero_local R)).exp)
  have hnor : Measurable fun ρ : ℝ ↦ normalErrorBound n R ρ := by
    by_cases hn : n ≤ 0
    · have heq : (fun ρ : ℝ ↦ normalErrorBound n R ρ) = fun _ ↦ (1 : ℝ) := by
        ext ρ; rw [normalErrorBound_def]
        split_ifs with h
        · rfl
        · exact absurd (Or.inl hn) h
      rw [heq]; exact measurable_const
    · push Not at hn
      have heq : (fun ρ : ℝ ↦ normalErrorBound n R ρ) =
          fun ρ ↦ if ρ ≤ 0 then 1 else
            min 1 (stdNormalCDF ((Real.sqrt n * (R - awgnCapacity ρ) +
              Real.logb 2 n / (2 * Real.sqrt n)) / Real.sqrt (awgnTotalVar ρ)) +
                2 / Real.sqrt n) := by
        ext ρ
        by_cases hρ : ρ ≤ 0
        · rw [normalErrorBound_def]
          split_ifs with h1
          · rfl
          · exact absurd (Or.inr hρ) h1
        · push Not at hρ
          rw [normalErrorBound_of_pos hn hρ]
          split_ifs
          · linarith
          · rfl
      rw [heq]
      refine Measurable.ite measurableSet_Iic measurable_const
        (measurable_const.min (Measurable.add ?_ measurable_const))
      refine continuous_stdNormalCDF.measurable.comp (Measurable.div ?_ ?_)
      · refine (measurable_const.mul (measurable_const.sub ?_)).add measurable_const
        have hcap : awgnCapacity = fun ρ : ℝ ↦ Real.log (1 + ρ) / Real.log 2 := by
          ext ρ; rw [awgnCapacity_def, Real.logb]
        rw [hcap]; fun_prop
      · have hv : awgnTotalVar =
            fun ρ : ℝ ↦ (Real.logb 2 (Real.exp 1)) ^ 2 * (2 * ρ / (1 + ρ)) :=
          funext awgnTotalVar_def
        rw [hv]; fun_prop
  have hb : (fun ρ : ℝ ↦ blockErrorBound n R ρ) =
      fun ρ ↦ min (normalErrorBound n R ρ) (expErrorBound n R ρ) :=
    funext (blockErrorBound_def n R)
  rw [hb]
  exact hnor.min hexp

/-- Subsequential limit of the finite-blocklength ORA objective $T_{n_k}(\vec{w}^{(k)}) \to
T(\vec{v})$ along any blocklength sequence $n_k \to \infty$ and grid sequence
$\vec{w}^{(k)} \in \Delta_{n_k}^{K-1}$ converging to $\vec{v} \in \Delta^{K-1}$. -/
theorem tendsto_oraFiniteObj_subseq {K : ℕ} {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) (d : Fin K → ℝ) {nSeq : ℕ → ℕ} (hnSeq : Tendsto nSeq atTop atTop)
    {wSeq : ℕ → Fin K → ℝ} {v : Fin K → ℝ} (hv : v ∈ probSimplex K)
    (hw : ∀ᶠ k in atTop, wSeq k ∈ intSimplex (nSeq k) K)
    (hconv : Tendsto wSeq atTop (𝓝 v)) :
    Tendsto (fun k ↦ oraFiniteObj (nSeq k) R P σSq d (wSeq k)) atTop
      (𝓝 (oraAsympObj R (snrRatio R P σSq) d v)) := by
  have hrate : 0 < 1 / σSq := one_div_pos.mpr hσ
  have : IsProbabilityMeasure (expMeasure (1 / σSq)) := isProbabilityMeasure_expMeasure hrate
  simp_rw [oraFiniteObj_def, oraAsympObj_def]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ Tendsto.mul_const (d i) ?_
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable
      (fun γ : ℝ ↦ 1 - blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P))
      (expMeasure (1 / σSq)) := fun k ↦
    (measurable_const.sub ((measurable_blockErrorBound_right_local _ _).comp
      (measurable_id.mul measurable_const))).aestronglyMeasurable
  have hbound : ∀ k : ℕ, ∀ᵐ γ ∂expMeasure (1 / σSq),
      ‖1 - blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P)‖ ≤ (1 : ℝ) :=
    fun k ↦ ae_of_all _ fun γ ↦ by
      have h0 := blockErrorBound_nonneg (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P)
      have h1 := blockErrorBound_le_one (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P)
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
  have hv_nn : 0 ≤ v i := (mem_probSimplex_iff.mp hv).1 i
  rcases hv_nn.eq_or_lt with hvi0 | hvi_pos
  · have hlim : ∀ᵐ γ ∂expMeasure (1 / σSq),
        Tendsto (fun k ↦ 1 - blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P))
          atTop (𝓝 (0 : ℝ)) := by
      filter_upwards [ae_pos_expMeasure (1 / σSq)] with γ hγ
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_blockErrorBound_ora_of_eq_zero hR hP hγ hnSeq hw hconv hvi0.symm)
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      hmeas (integrable_const (1 : ℝ)) hbound hlim
    simpa [oraLayerGain_of_nonpos hvi0.symm.le] using hdom
  · let γ₀ : ℝ := ((2 : ℝ) ^ (R / v i) - 1) / P
    have hγ₀_pos : 0 < γ₀ :=
      div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hR hvi_pos))) hP
    have hae_ne : ∀ᵐ γ ∂expMeasure (1 / σSq), γ ≠ γ₀ := by
      rw [ae_iff]
      have hset : {γ : ℝ | ¬ γ ≠ γ₀} = {γ₀} := by ext γ; simp
      rw [hset]
      exact measure_singleton γ₀
    have hlim : ∀ᵐ γ ∂expMeasure (1 / σSq),
        Tendsto (fun k ↦ 1 - blockErrorBound (wSeq k i * (nSeq k : ℝ)) (R / wSeq k i) (γ * P))
          atTop (𝓝 ((Ioi γ₀).indicator (fun _ : ℝ ↦ (1 : ℝ)) γ)) := by
      filter_upwards [ae_pos_expMeasure (1 / σSq), hae_ne] with γ hγ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcap_lt : awgnCapacity (γ * P) < R / v i := by
          rw [awgnCapacity_def, Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
          have hmul : γ * P < (2 : ℝ) ^ (R / v i) - 1 := (lt_div_iff₀ hP).mp hlt
          linarith
        have hnot : γ ∉ Ioi γ₀ := not_lt.mpr hlt.le
        rw [indicator_of_notMem hnot]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_blockErrorBound_ora_of_gt_capacity hP hγ hnSeq hconv hvi_pos hcap_lt)
      · have hcap_gt : R / v i < awgnCapacity (γ * P) := by
          rw [awgnCapacity_def, Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
          have hmul : (2 : ℝ) ^ (R / v i) - 1 < γ * P := (div_lt_iff₀ hP).mp hgt
          linarith
        have hmem : γ ∈ Ioi γ₀ := hgt
        rw [indicator_of_mem hmem]
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_blockErrorBound_ora_of_lt_capacity hR hP hγ hnSeq hconv hvi_pos hcap_gt)
    have hdom := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      hmeas (integrable_const (1 : ℝ)) hbound hlim
    have hint_eq : (∫ γ, (Ioi γ₀).indicator (fun _ : ℝ ↦ (1 : ℝ)) γ ∂expMeasure (1 / σSq)) =
        oraLayerGain R (snrRatio R P σSq) (v i) := by
      rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_Ioi_expMeasure hrate γ₀,
        ite_eq_left_iff.mpr fun h ↦ absurd hγ₀_pos.le h,
        oraLayerGain_of_pos hvi_pos]
      congr 1
      have hden_ne : (2 : ℝ) ^ R - 1 ≠ 0 :=
        (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)).ne'
      dsimp only [γ₀]
      rw [snrRatio_def]
      field_simp [hσ.ne', hP.ne', hden_ne]
    rwa [hint_eq] at hdom

/-- Sequential limit of the finite-blocklength ORA objective $T_n(\vec{w}^{(n)}) \to T(\vec{v})$
for any grid sequence $\vec{w}^{(n)} \in \Delta_n^{K-1}$ converging to
$\vec{v} \in \Delta^{K-1}$. -/
theorem tendsto_oraFiniteObj_seq {K : ℕ} {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P) (hσ : 0 < σSq)
    (d : Fin K → ℝ) {wSeq : ℕ → Fin K → ℝ} {v : Fin K → ℝ} (hv : v ∈ probSimplex K)
    (hw : ∀ᶠ n in atTop, wSeq n ∈ intSimplex n K) (hconv : Tendsto wSeq atTop (𝓝 v)) :
    Tendsto (fun n ↦ oraFiniteObj n R P σSq d (wSeq n)) atTop
      (𝓝 (oraAsympObj R (snrRatio R P σSq) d v)) :=
  tendsto_oraFiniteObj_subseq hR hP hσ d tendsto_id hv hw hconv

/-- Asymptotic optimality limit of the finite-blocklength ORA objective: for $K \ge 1$, $R > 0$,
$P > 0$, $\sigma^2 > 0$, and arbitrary layer weights $\vec{d} \in \mathbb{R}^K$,
$\lim_{n \to \infty} \max_{\vec{w} \in \Delta_n^{K-1}} T_n(\vec{w}) =
\max_{\vec{v} \in \Delta^{K-1}} T(\vec{v})$. -/
theorem tendsto_sSup_oraFiniteObj {K : ℕ} (hK : 0 < K) {R P σSq : ℝ} (hR : 0 < R) (hP : 0 < P)
    (hσ : 0 < σSq) (d : Fin K → ℝ) :
    Tendsto (fun n : ℕ ↦ sSup (oraFiniteObj n R P σSq d '' intSimplex n K)) atTop
      (𝓝 (sSup (oraAsympObj R (snrRatio R P σSq) d '' probSimplex K))) := by
  set L : ℝ := sSup (oraAsympObj R (snrRatio R P σSq) d '' probSimplex K)
  have hθ : 0 < snrRatio R P σSq := snrRatio_pos hR hP hσ
  have hbdd_asymp : BddAbove (oraAsympObj R (snrRatio R P σSq) d '' probSimplex K) :=
    ((isCompact_probSimplex K).image (continuous_oraAsympObj hR hθ d)).bddAbove
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨vStar, hvStar⟩ := exists_isFirstOrderOptORASplit hK hR hθ d
    have hL_eq : oraAsympObj R (snrRatio R P σSq) d vStar = L := by
      refine le_antisymm (le_csSup hbdd_asymp ⟨vStar, hvStar.mem_probSimplex, rfl⟩) ?_
      refine csSup_le ((probSimplex_nonempty hK).image _) ?_
      rintro _ ⟨v, hv, rfl⟩
      exact hvStar.isMaxOn hv
    have hlim : Tendsto (fun n : ℕ ↦ oraFiniteObj n R P σSq d (oraRoundSimplex n vStar))
        atTop (𝓝 L) := by
      rw [← hL_eq]
      refine tendsto_oraFiniteObj_seq hR hP hσ d hvStar.mem_probSimplex ?_
        (tendsto_oraRoundSimplex hvStar.mem_probSimplex)
      filter_upwards [Ici_mem_atTop 1] with n hn
      exact oraRoundSimplex_mem_intSimplex hn hvStar.mem_probSimplex
    filter_upwards [Ici_mem_atTop 1, hlim.eventually (Ioi_mem_nhds ha)] with n hn hgt
    have hmem : oraRoundSimplex n vStar ∈ intSimplex n K :=
      oraRoundSimplex_mem_intSimplex hn hvStar.mem_probSimplex
    have hle : oraFiniteObj n R P σSq d (oraRoundSimplex n vStar) ≤
        sSup (oraFiniteObj n R P σSq d '' intSimplex n K) :=
      le_csSup ((finite_intSimplex hn K).image _).bddAbove ⟨oraRoundSimplex n vStar, hmem, rfl⟩
    exact hgt.trans_le hle
  · by_contra hnot
    have hfreq : ∃ᶠ n : ℕ in atTop,
        b ≤ sSup (oraFiniteObj n R P σSq d '' intSimplex n K) := by
      rw [Filter.not_eventually] at hnot
      exact hnot.mono fun _ h ↦ not_lt.mp h
    have hfreq1 : ∃ᶠ n : ℕ in atTop,
        1 ≤ n ∧ b ≤ sSup (oraFiniteObj n R P σSq d '' intSimplex n K) :=
      hfreq.and_eventually (Ici_mem_atTop 1) |>.mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    obtain ⟨φ, hφ_mono, hφ_prop⟩ := extraction_of_frequently_atTop hfreq1
    have hmax : ∀ m : ℕ, ∃ w ∈ intSimplex (φ m) K,
        oraFiniteObj (φ m) R P σSq d w =
          sSup (oraFiniteObj (φ m) R P σSq d '' intSimplex (φ m) K) := fun m ↦ by
      obtain ⟨w, hw, _, hsup⟩ := exists_isMaxOn_oraFiniteObj hK (hφ_prop m).1 R P σSq d
      exact ⟨w, hw, hsup⟩
    choose w hw_mem hw_sup using hmax
    obtain ⟨v, hv_mem, ψ, hψ_mono, hψ_conv⟩ :=
      (isCompact_probSimplex K).tendsto_subseq fun m ↦ (mem_intSimplex_iff.mp (hw_mem m)).1
    have hsub_top : Tendsto (φ ∘ ψ) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hsub_lim : Tendsto (fun k ↦ oraFiniteObj ((φ ∘ ψ) k) R P σSq d ((w ∘ ψ) k))
        atTop (𝓝 (oraAsympObj R (snrRatio R P σSq) d v)) :=
      tendsto_oraFiniteObj_subseq hR hP hσ d hsub_top hv_mem
        (Eventually.of_forall fun k ↦ hw_mem (ψ k)) hψ_conv
    have hge_b : b ≤ oraAsympObj R (snrRatio R P σSq) d v := by
      refine ge_of_tendsto hsub_lim (Eventually.of_forall fun k ↦ ?_)
      change b ≤ oraFiniteObj (φ (ψ k)) R P σSq d (w (ψ k))
      rw [hw_sup (ψ k)]
      exact (hφ_prop (ψ k)).2
    have hle_L : oraAsympObj R (snrRatio R P σSq) d v ≤ L :=
      le_csSup hbdd_asymp ⟨v, hv_mem, rfl⟩
    linarith

end AsymptoticLimit

end Papers.arxiv_2602_24225
