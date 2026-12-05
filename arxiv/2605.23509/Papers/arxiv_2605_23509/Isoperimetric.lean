module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Log
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2605_23509.Hyperfinite
public import Papers.arxiv_2605_23509.TruncatedDiffusion
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Isoperimetric Guarantee for Minor-Free Graphs (`thm:enough_h_t`)

This module combines the hyperfinite partition, return-mass, and Huber–Bregman potential bounds
from `Hyperfinite.lean` with a Cheeger sweep cut on `levelOrderList` and dyadic scale/bucket
pigeonhole to prove Theorem `thm:enough_h_t` of Kumar, Lahiri, and Seshadhri (`arXiv:2605.23509`,
originally Kumar–Seshadhri–Stolman, FOCS 2021) unconditionally under standard Lean axioms.
-/

namespace Papers.arxiv_2605_23509

open Finset SimpleGraph

public section

private theorem abel_sum_weighted_nat (f : ℕ → ℝ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, (f i - f (i + 1)) * ((i + 1 : ℕ) : ℝ) =
      (∑ i ∈ Finset.range m, f i) - (m : ℝ) * f m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, abel_sum_weighted_nat f m]
      push_cast; ring

/-- **Cheeger Sweep Cut on `levelOrderList`**: for any nonnegative monotone transform `y = g ∘ p`
with `0 < ∑ u, (y u)²`, there exists a prefix size `k' ∈ [1, n]` such that
`S = (sorted.take k').toFinset` satisfies: (1) every `u ∈ S` has `0 < y u`, (2) every maximizer of
`y` lies in `S`, and (3) `cutConductance G d S ≤ 2 * √(dirichletEnergy G d y / ∑ u, (y u)²)`. -/
theorem cheeger_sweep_cut_levelSet {n N d : ℕ} (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d)
    (p : Fin n → ℝ) (L : Fin n ↪ Fin N)
    (g : ℝ → ℝ) (hg_nn : ∀ z, 0 ≤ g z) (hg_mono : ∀ {z₁ z₂}, z₁ ≤ z₂ → g z₁ ≤ g z₂)
    (hpos : 0 < ∑ u : Fin n, (g (p u)) ^ 2) :
    let sorted := levelOrderList p L
    ∃ k' : ℕ, 1 ≤ k' ∧ k' ≤ n ∧
      (∀ u ∈ (sorted.take k').toFinset, 0 < g (p u)) ∧
      (∀ u : Fin n, (∀ w : Fin n, g (p w) ≤ g (p u)) → u ∈ (sorted.take k').toFinset) ∧
      cutConductance G d (sorted.take k').toFinset ≤
        2 * Real.sqrt (dirichletEnergy G d (fun u => g (p u)) / ∑ u : Fin n, (g (p u)) ^ 2) := by
  classical
  intro sorted
  let y : Fin n → ℝ := fun u => g (p u)
  have hlen : sorted.length = n := levelOrderList_length p L
  have hnodup : sorted.Nodup := levelOrderList_nodup p L
  have hpair : sorted.Pairwise (levelOrd p L) := levelOrderList_pairwise p L
  let val : ℕ → ℝ := fun i => if hi : i < sorted.length then y sorted[i] else 0
  have hval_nn : ∀ i, 0 ≤ val i := fun i => by
    dsimp only [val]; split_ifs
    · exact hg_nn _
    · exact le_rfl
  have hval_anti : ∀ {i j : ℕ}, i ≤ j → val j ≤ val i := by
    intro i j hij
    dsimp only [val]
    split_ifs with hj hi
    · rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · have hord := (List.pairwise_iff_getElem.mp hpair) i j hi hj hlt
        have hp_le : p sorted[j] ≤ p sorted[i] := by
          rcases hord with h1 | ⟨h2, _⟩ <;> linarith
        exact hg_mono hp_le
    · omega
    · exact hg_nn _
    · exact le_rfl
  have hval_n : val n = 0 := by simp [val, hlen]
  -- Bijection `idxOf : Fin n ≃ Fin n` giving each vertex's position in `sorted`
  let elemAt : Fin n → Fin n := fun i => sorted[i.1]'(hlen.symm ▸ i.2)
  have helemAt_inj : Function.Injective elemAt := by
    intro i j hij
    have h1 : (⟨i.1, hlen.symm ▸ i.2⟩ : Fin sorted.length) = ⟨j.1, hlen.symm ▸ j.2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) hij
    exact Fin.ext (congrArg (Fin.val : Fin sorted.length → ℕ) h1)
  have helemAt_bij : Function.Bijective elemAt :=
    (Fintype.bijective_iff_injective_and_card elemAt).mpr ⟨helemAt_inj, rfl⟩
  let posEquiv : Fin n ≃ Fin n := Equiv.ofBijective elemAt helemAt_bij
  have hpos_spec : ∀ u : Fin n, sorted[(posEquiv.symm u).1]'(hlen.symm ▸ (posEquiv.symm u).2) = u :=
    fun u => posEquiv.apply_symm_apply u
  have hval_pos : ∀ u : Fin n, val (posEquiv.symm u).1 = y u := by
    intro u
    have hlt : (posEquiv.symm u).1 < sorted.length := hlen.symm ▸ (posEquiv.symm u).2
    simp only [val, hlt, ↓reduceDIte, hpos_spec u]
  let S : ℕ → Finset (Fin n) := fun k => (sorted.take k).toFinset
  have hmem_S : ∀ (k : ℕ) (u : Fin n), u ∈ S k ↔ (posEquiv.symm u).1 < k := by
    intro k u
    simp only [S, List.mem_toFinset, List.mem_iff_getElem, List.length_take]
    constructor
    · rintro ⟨j, hj, hget⟩
      have hj_len : j < sorted.length := by omega
      have hget' : sorted[j]'hj_len = u := by simpa [List.getElem_take] using hget
      have hjeq : (⟨j, hlen ▸ hj_len⟩ : Fin n) = posEquiv.symm u :=
        posEquiv.injective (by simpa [posEquiv, elemAt, hpos_spec u] using hget')
      have hjval : j = (posEquiv.symm u).1 := congrArg Fin.val hjeq
      omega
    · intro hlt
      have hlen_u : (posEquiv.symm u).1 < sorted.length := hlen.symm ▸ (posEquiv.symm u).2
      refine ⟨(posEquiv.symm u).1, by omega, ?_⟩
      simpa [List.getElem_take] using hpos_spec u
  let wt : ℕ → ℝ := fun i => val i ^ 2 - val (i + 1) ^ 2
  have hwt_nn : ∀ i, 0 ≤ wt i := fun i => by
    dsimp only [wt]
    have h1 := hval_anti (Nat.le_succ i)
    have h2 := hval_nn (i + 1)
    nlinarith
  -- Denominator Abel sum: `∑ i ∈ range n, wt i * (d * (i + 1)) = d * ∑ u, y u ^ 2`
  have hsum_y2 : ∑ i ∈ Finset.range n, val i ^ 2 = ∑ u : Fin n, (y u) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h1 : ∑ i : Fin n, val i.1 ^ 2 = ∑ i : Fin n, (y (posEquiv i)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : i.1 < sorted.length := hlen.symm ▸ i.2
      simp only [val, hi, ↓reduceDIte, posEquiv, Equiv.ofBijective_apply, elemAt]
    rw [h1]
    exact Fintype.sum_equiv posEquiv _ _ (fun _ => rfl)
  have hdenom : ∑ i ∈ Finset.range n, wt i * ((d : ℝ) * ((i + 1 : ℕ) : ℝ)) =
      (d : ℝ) * ∑ u : Fin n, (y u) ^ 2 := by
    have h1 : ∑ i ∈ Finset.range n, wt i * ((d : ℝ) * ((i + 1 : ℕ) : ℝ)) =
        (d : ℝ) * ∑ i ∈ Finset.range n, wt i * ((i + 1 : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [h1, abel_sum_weighted_nat (fun i => val i ^ 2) n, hval_n]
    simp [hsum_y2]
  -- Numerator Abel sum: `2 * ∑ i, wt i * cutEdgeCount G (S (i + 1)) = ∑ |y u^2 - y w^2|`
  have hnum_eq : 2 * ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ) =
      ∑ u : Fin n, ∑ w : Fin n, if G.Adj u w then |(y u) ^ 2 - (y w) ^ 2| else 0 := by
    have hcut_sum : ∀ i ∈ Finset.range n,
        (cutEdgeCount G (S (i + 1)) : ℝ) =
        ∑ u : Fin n, ∑ w : Fin n,
          if G.Adj u w ∧ u ∈ S (i + 1) ∧ w ∉ S (i + 1) then (1 : ℝ) else 0 := fun i _ =>
      cutEdgeCount_eq_sum G (S (i + 1))
    have hswap : ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ) =
        ∑ u : Fin n, ∑ w : Fin n,
          if G.Adj u w then max ((y u) ^ 2 - (y w) ^ 2) 0 else 0 := by
      calc
        ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ)
            = ∑ i ∈ Finset.range n, ∑ u : Fin n, ∑ w : Fin n,
                if G.Adj u w ∧ u ∈ S (i + 1) ∧ w ∉ S (i + 1) then wt i else 0 := by
              apply Finset.sum_congr rfl; intro i hi
              rw [hcut_sum i hi, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro u _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro w _
              split_ifs <;> ring
        _ = ∑ u : Fin n, ∑ w : Fin n, ∑ i ∈ Finset.range n,
              if G.Adj u w ∧ u ∈ S (i + 1) ∧ w ∉ S (i + 1) then wt i else 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro u _
              rw [Finset.sum_comm]
        _ = ∑ u : Fin n, ∑ w : Fin n,
              if G.Adj u w then max ((y u) ^ 2 - (y w) ^ 2) 0 else 0 := by
              apply Finset.sum_congr rfl; intro u _
              apply Finset.sum_congr rfl; intro w _
              by_cases hadj : G.Adj u w
              · simp only [hadj, true_and, ↓reduceIte]
                let a := (posEquiv.symm u).1
                let b := (posEquiv.symm w).1
                have ha_lt : a < n := (posEquiv.symm u).2
                have hb_lt : b < n := (posEquiv.symm w).2
                have hcond : ∀ i : ℕ, (u ∈ S (i + 1) ∧ w ∉ S (i + 1)) ↔ (a ≤ i ∧ i < b) := by
                  intro i
                  rw [hmem_S, hmem_S]
                  dsimp only [a, b]; omega
                simp_rw [hcond]
                by_cases hab : a < b
                · have hico : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) =
                      Finset.Ico a b := by
                    ext i; simp only [mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hico]
                  have htele_ico : ∀ k : ℕ, a ≤ k →
                      ∑ i ∈ Finset.Ico a k, wt i = val a ^ 2 - val k ^ 2 := by
                    intro k hak
                    induction k with
                    | zero =>
                        have ha0 : a = 0 := by omega
                        rw [ha0]; simp
                    | succ k ihk =>
                        by_cases hak' : a ≤ k
                        · rw [Finset.sum_Ico_succ_top hak', ihk hak']; dsimp only [wt]; ring
                        · have hak1 : a = k + 1 := by omega
                          rw [hak1]; simp
                  rw [htele_ico b (le_of_lt hab), hval_pos u, hval_pos w]
                  have hge : y w ≤ y u := by
                    rw [← hval_pos u, ← hval_pos w]; exact hval_anti (le_of_lt hab)
                  have hnnw : 0 ≤ y w := hg_nn _
                  exact (max_eq_left (by nlinarith)).symm
                · have hempty : ∀ i ∈ Finset.range n, ¬ (a ≤ i ∧ i < b) := fun i _ h => by omega
                  rw [Finset.sum_eq_zero fun i hi => by simp [hempty i hi]]
                  have hle : y u ≤ y w := by
                    rw [← hval_pos u, ← hval_pos w]; exact hval_anti (by omega)
                  have hnnu : 0 ≤ y u := hg_nn _
                  exact (max_eq_right (by nlinarith)).symm
              · simp [hadj]
    rw [hswap, two_mul]
    have hsym_sum :
        ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then max ((y u) ^ 2 - (y w) ^ 2) 0 else 0) =
        ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then max ((y w) ^ 2 - (y u) ^ 2) 0 else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro w _
      by_cases h : G.Adj w u
      · simp [h, h.symm]
      · have h' : ¬ G.Adj u w := fun huw => h huw.symm
        simp [h, h']
    conv_lhs => rhs; rw [hsym_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro w _
    by_cases hadj : G.Adj u w
    · simp only [hadj, ↓reduceIte]
      rcases le_total ((y u) ^ 2) ((y w) ^ 2) with hle | hge
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
        ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
        ring
    · simp [hadj]
  -- Cauchy–Schwarz on ordered edges `(u, w)`
  have hcs : ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ) ≤
      2 * (d : ℝ) * Real.sqrt (dirichletEnergy G d y * ∑ u : Fin n, (y u) ^ 2) := by
    let Eedges := (univ : Finset (Fin n × Fin n)).filter fun p => G.Adj p.1 p.2
    have hsum_abs : ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then |(y u) ^ 2 - (y w) ^ 2| else 0) =
        ∑ p ∈ Eedges, |y p.1 - y p.2| * (y p.1 + y p.2) := by
      rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl
      intro p _
      have hfac : (y p.1) ^ 2 - (y p.2) ^ 2 = (y p.1 - y p.2) * (y p.1 + y p.2) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (hg_nn _) (hg_nn _))]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq Eedges
      (fun p => |y p.1 - y p.2|) (fun p => y p.1 + y p.2)
    have hdiff_sq : ∑ p ∈ Eedges, |y p.1 - y p.2| ^ 2 =
        4 * (d : ℝ) * dirichletEnergy G d y := by
      rw [four_mul_dirichletEnergy_eq_sum G hd y, ← Fintype.sum_prod_type', Finset.sum_ite,
        Finset.sum_const_zero, add_zero]
      apply Finset.sum_congr rfl; intro p _; exact sq_abs _
    have hadd_sq : ∑ p ∈ Eedges, (y p.1 + y p.2) ^ 2 ≤ 4 * (d : ℝ) * ∑ u : Fin n, (y u) ^ 2 := by
      have h1 : ∑ p ∈ Eedges, (y p.1 + y p.2) ^ 2 ≤
          ∑ p ∈ Eedges, (2 * (y p.1) ^ 2 + 2 * (y p.2) ^ 2) :=
        Finset.sum_le_sum fun p _ => by nlinarith [sq_nonneg (y p.1 - y p.2)]
      have h2 : ∑ p ∈ Eedges, (2 * (y p.1) ^ 2 + 2 * (y p.2) ^ 2) =
          4 * ∑ u : Fin n, (G.degree u : ℝ) * (y u) ^ 2 := by
        have hrew : ∑ p ∈ Eedges, (2 * (y p.1) ^ 2 + 2 * (y p.2) ^ 2) =
            ∑ u : Fin n, ∑ w : Fin n,
              if G.Adj u w then (2 * (y u) ^ 2 + 2 * (y w) ^ 2) else 0 := by
          rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero]
        rw [hrew]
        have hsplit : ∀ u w : Fin n,
            (if G.Adj u w then 2 * (y u) ^ 2 + 2 * (y w) ^ 2 else 0) =
            (if G.Adj u w then 2 * (y u) ^ 2 else 0) +
            (if G.Adj u w then 2 * (y w) ^ 2 else 0) := fun u w => by split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have hsym2 : ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then 2 * (y w) ^ 2 else 0) =
            ∑ u : Fin n, ∑ w : Fin n, (if G.Adj u w then 2 * (y u) ^ 2 else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u _
          apply Finset.sum_congr rfl; intro w _
          by_cases h : G.Adj w u
          · simp [h, h.symm]
          · have h' : ¬ G.Adj u w := fun huw => h huw.symm
            simp [h, h']
        rw [hsym2]
        have hdeg_term : ∀ u : Fin n,
            ∑ w : Fin n, (if G.Adj u w then 2 * (y u) ^ 2 else 0) =
            2 * ((G.degree u : ℝ) * (y u) ^ 2) := by
          intro u
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : #(univ.filter fun w => G.Adj u w) = G.degree u := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
          rw [hcard]; ring
        simp_rw [hdeg_term, ← Finset.mul_sum]; ring
      have h3 : 4 * ∑ u : Fin n, (G.degree u : ℝ) * (y u) ^ 2 ≤
          4 * (d : ℝ) * ∑ u : Fin n, (y u) ^ 2 := by
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro u _
        have hdu : (G.degree u : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdeg u
        exact mul_le_mul_of_nonneg_right hdu (sq_nonneg (y u))
      linarith
    have hE_nn : 0 ≤ dirichletEnergy G d y := dirichletEnergy_nonneg G d y
    have hsq_bound : (2 * ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ)) ^ 2 ≤
        (4 * (d : ℝ) * Real.sqrt (dirichletEnergy G d y * ∑ u : Fin n, (y u) ^ 2)) ^ 2 := by
      rw [hnum_eq, hsum_abs]
      have hrhs : (4 * (d : ℝ) * Real.sqrt (dirichletEnergy G d y * ∑ u : Fin n, (y u) ^ 2)) ^ 2 =
          (4 * (d : ℝ) * dirichletEnergy G d y) * (4 * (d : ℝ) * ∑ u : Fin n, (y u) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hE_nn (le_of_lt hpos))]; ring
      rw [hrhs]
      exact hsq.trans (by rw [hdiff_sq]; exact mul_le_mul_of_nonneg_left hadd_sq (by positivity))
    have hnn_rhs : 0 ≤ 4 * (d : ℝ) * Real.sqrt (dirichletEnergy G d y * ∑ u : Fin n, (y u) ^ 2) :=
      by positivity
    have hle2 := le_of_sq_le_sq hsq_bound hnn_rhs
    linarith
  -- Weighted-average extraction over active indices `i ∈ range n` with `0 < wt i`
  let ratio : ℝ := 2 * Real.sqrt (dirichletEnergy G d y / ∑ u : Fin n, (y u) ^ 2)
  have hratio_mul : 2 * (d : ℝ) * Real.sqrt (dirichletEnergy G d y * ∑ u : Fin n, (y u) ^ 2) =
      ratio * ((d : ℝ) * ∑ u : Fin n, (y u) ^ 2) := by
    have hE_nn : 0 ≤ dirichletEnergy G d y := dirichletEnergy_nonneg G d y
    have hsqrt_div : Real.sqrt (dirichletEnergy G d y / ∑ u : Fin n, (y u) ^ 2) *
        ∑ u : Fin n, (y u) ^ 2 =
        Real.sqrt (dirichletEnergy G d y * ∑ u : Fin n, (y u) ^ 2) := by
      rw [Real.sqrt_div hE_nn, Real.sqrt_mul hE_nn]
      have hsq : Real.sqrt (∑ u : Fin n, (y u) ^ 2) ^ 2 = ∑ u : Fin n, (y u) ^ 2 :=
        Real.sq_sqrt (le_of_lt hpos)
      have hne : Real.sqrt (∑ u : Fin n, (y u) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      field_simp [hne]
      rw [hsq]
    dsimp only [ratio]
    nlinarith
  have havg : ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ) ≤
      ∑ i ∈ Finset.range n, wt i * (ratio * ((d : ℝ) * ((i + 1 : ℕ) : ℝ))) := by
    have hrhs : ∑ i ∈ Finset.range n, wt i * (ratio * ((d : ℝ) * ((i + 1 : ℕ) : ℝ))) =
        ratio * ∑ i ∈ Finset.range n, wt i * ((d : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hrhs, hdenom, ← hratio_mul]
    exact hcs
  -- There must exist `i ∈ range n` with `0 < wt i` and `cutEdgeCount ≤ ratio * d * (i + 1)`
  have hex : ∃ i ∈ Finset.range n, 0 < wt i ∧
      (cutEdgeCount G (S (i + 1)) : ℝ) ≤ ratio * ((d : ℝ) * ((i + 1 : ℕ) : ℝ)) := by
    by_contra hnone
    push Not at hnone
    have hgt_sum : ∑ i ∈ Finset.range n, wt i * (ratio * ((d : ℝ) * ((i + 1 : ℕ) : ℝ))) <
        ∑ i ∈ Finset.range n, wt i * (cutEdgeCount G (S (i + 1)) : ℝ) := by
      -- At least one index `i ∈ range n` has `0 < wt i` since `hdenom > 0`
      have hex_pos : ∃ i ∈ Finset.range n, 0 < wt i := by
        by_contra hall0
        push Not at hall0
        have hzero : ∑ i ∈ Finset.range n, wt i * ((d : ℝ) * ((i + 1 : ℕ) : ℝ)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            have := le_antisymm (hall0 i hi) (hwt_nn i); simp [this]
        rw [hdenom] at hzero
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        linarith [mul_pos hd_pos hpos]
      obtain ⟨i₀, hi₀, hwt₀⟩ := hex_pos
      apply Finset.sum_lt_sum
      · intro i hi
        by_cases hwi : 0 < wt i
        · exact le_of_lt (mul_lt_mul_of_pos_left (hnone i hi hwi) hwi)
        · have h0 : wt i = 0 := le_antisymm (not_lt.mp hwi) (hwt_nn i)
          simp [h0]
      · exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hnone i₀ hi₀ hwt₀) hwt₀⟩
    linarith
  obtain ⟨i, hi_range, hwt_pos, hcut_le⟩ := hex
  have hi_lt : i < n := Finset.mem_range.mp hi_range
  have hval_gt : val (i + 1) < val i := by
    by_contra hle
    push Not at hle
    have hanti := hval_anti (Nat.le_succ i)
    have heq : val i = val (i + 1) := le_antisymm hle hanti
    dsimp only [wt] at hwt_pos
    rw [heq] at hwt_pos; linarith
  have hval_i_pos : 0 < val i := lt_of_le_of_lt (hval_nn (i + 1)) hval_gt
  refine ⟨i + 1, by omega, by omega, ?_, ?_, ?_⟩
  · intro u hu
    have hlt := (hmem_S (i + 1) u).mp hu
    have hge : val i ≤ val (posEquiv.symm u).1 := hval_anti (by omega)
    rw [hval_pos u] at hge
    exact lt_of_lt_of_le hval_i_pos hge
  · intro u hmax
    rw [hmem_S]
    by_contra hge
    push Not at hge
    have h1 : val (posEquiv.symm u).1 ≤ val (i + 1) := hval_anti hge
    rw [hval_pos u] at h1
    have hi_len : i < sorted.length := hlen.symm ▸ hi_lt
    have h2 : val i = y sorted[i] := by simp [val, hi_len]
    have h3 : y sorted[i] ≤ y u := hmax sorted[i]
    linarith
  · have hcardS : #(S (i + 1)) = i + 1 := by
      simp only [S, List.toFinset_card_of_nodup hnodup.take, List.length_take, hlen]
      omega
    have hne : (S (i + 1)).Nonempty := Finset.card_pos.mp (by omega)
    change cutConductance G d (S (i + 1)) ≤ ratio
    apply cutConductance_le_of_mul G hd hne
    rw [hcardS]
    exact hcut_le

/-! ### 4. Explicit Parameters and Main Isoperimetric Theorem (`thm:enough_h_t`) -/

/-- Auxiliary natural bound `K = ⌈6240 (r + 1)² / β²⌉ + 1` for hyperfinite part sizing. -/
@[expose] noncomputable def isoConfK (r : ℕ) (β : ℝ) : ℕ :=
  Nat.ceil (6240 * ((r : ℝ) + 1) ^ 2 / β ^ 2) + 1

/-- Auxiliary natural bound `B = ⌈64 / (β φ)⌉ + 1` for the Huber–Cheeger step count. -/
@[expose] noncomputable def isoCheegerB (β φ : ℝ) : ℕ :=
  Nat.ceil (64 / (β * φ)) + 1

/-- Auxiliary natural upper bound `⌈1 / β⌉ + 1`. -/
@[expose] noncomputable def isoInvBeta (β : ℝ) : ℕ :=
  Nat.ceil (1 / β) + 1

/-- Base dyadic scale offset `C₀`. -/
@[expose] noncomputable def isoScaleBase (r : ℕ) (β : ℝ) : ℕ :=
  Nat.clog 2 (8 * (isoConfK r β) ^ 4 * isoInvBeta β + 2) + 2

/-- Power-of-two exponent `c` for the diffusion horizon `ℓ = 2 ^ c` (independent of `n, N`). -/
@[expose] noncomputable def isoStepsExp (r : ℕ) (β φ : ℝ) : ℕ :=
  4 * (Nat.clog 2 (isoCheegerB β φ * (isoScaleBase r β + 1) + 16) + 8)

/-- Diffusion horizon `ℓ = 2 ^ isoStepsExp r β φ`. -/
@[expose] noncomputable def isoSteps (r : ℕ) (β φ : ℝ) : ℕ :=
  2 ^ isoStepsExp r β φ

/-- Hyperfinite part size bound `s = (K * ℓ) ^ 4` (an exact 4th power so `s^{1/4} = K * ℓ`). -/
@[expose] noncomputable def isoPartSize (r : ℕ) (β φ : ℝ) : ℕ :=
  (isoConfK r β * isoSteps r β φ) ^ 4

/-- Number of dyadic Huber scales `J = C₀ + 4 * c + 1`. -/
@[expose] noncomputable def isoScaleCount (r : ℕ) (β φ : ℝ) : ℕ :=
  isoScaleBase r β + 4 * isoStepsExp r β φ + 1

/-- Inverse-power-of-two exponent for the truncation threshold `ρ = 1 / 2 ^ isoRhoExp r β φ`. -/
@[expose] noncomputable def isoRhoExp (r : ℕ) (β φ : ℝ) : ℕ :=
  Nat.clog 2 (8 * isoSteps r β φ * isoPartSize r β φ * isoInvBeta β + 2) + 2

/-- Truncation threshold `ρ = 1 / 2 ^ isoRhoExp r β φ` (an exact inverse power of `2`). -/
noncomputable def isoRho (r : ℕ) (β φ : ℝ) : ℝ :=
  1 / ((2 : ℝ) ^ (isoRhoExp r β φ : ℝ))

/-- Exact inverse-power-of-two formula for `isoRho`. -/
theorem isoRho_eq (r : ℕ) (β φ : ℝ) :
    isoRho r β φ = 1 / ((2 : ℝ) ^ isoRhoExp r β φ) := by
  unfold isoRho
  rw [Real.rpow_natCast]

theorem isoSteps_pos (r : ℕ) (β φ : ℝ) : 1 ≤ isoSteps r β φ :=
  Nat.one_le_pow _ 2 (by omega)

/-- `isoInvBeta β` is at least `1`. -/
theorem isoInvBeta_pos (β : ℝ) : 1 ≤ isoInvBeta β := by
  unfold isoInvBeta; omega

/-- `1 / β ≤ (isoInvBeta β : ℝ)`. -/
theorem inv_le_isoInvBeta (β : ℝ) : 1 / β ≤ (isoInvBeta β : ℝ) :=
  (Nat.le_ceil (1 / β)).trans (by unfold isoInvBeta; push_cast; linarith)

/-- Real cast of `isoInvBeta`. -/
theorem isoInvBeta_cast_eq (β : ℝ) : (isoInvBeta β : ℝ) = (Nat.ceil (1 / β) : ℝ) + 1 := by
  unfold isoInvBeta; push_cast; rfl

/-- Real cast of `isoConfK`. -/
theorem isoConfK_cast_eq (r : ℕ) (β : ℝ) :
    (isoConfK r β : ℝ) = (Nat.ceil (6240 * ((r : ℝ) + 1) ^ 2 / β ^ 2) : ℝ) + 1 := by
  unfold isoConfK; push_cast; rfl

/-- Real cast of `isoCheegerB`. -/
theorem isoCheegerB_cast_eq (β φ : ℝ) :
    (isoCheegerB β φ : ℝ) = (Nat.ceil (64 / (β * φ)) : ℝ) + 1 := by
  unfold isoCheegerB; push_cast; rfl

/-- Lower bound `Nat.clog 2 (8 * K⁴ * invB + 2) ≤ isoScaleBase r β`. -/
theorem clog_le_isoScaleBase (r : ℕ) (β : ℝ) :
    Nat.clog 2 (8 * (isoConfK r β) ^ 4 * isoInvBeta β + 2) ≤ isoScaleBase r β := by
  unfold isoScaleBase; omega

/-- Real cast of `2 ^ isoScaleBase r β`. -/
theorem two_pow_isoScaleBase_cast (r : ℕ) (β : ℝ) :
    ((2 ^ isoScaleBase r β : ℕ) : ℝ) =
      4 * ((2 ^ Nat.clog 2 (8 * (isoConfK r β) ^ 4 * isoInvBeta β + 2) : ℕ) : ℝ) := by
  unfold isoScaleBase
  rw [pow_add]
  push_cast
  ring

/-- Real cast of `isoPartSize r β φ`. -/
theorem isoPartSize_cast_eq (r : ℕ) (β φ : ℝ) :
    (isoPartSize r β φ : ℝ) = ((isoConfK r β : ℝ) * (isoSteps r β φ : ℝ)) ^ 4 := by
  unfold isoPartSize; push_cast; rfl

theorem isoScaleCount_pos (r : ℕ) (β φ : ℝ) : 1 ≤ isoScaleCount r β φ := by
  unfold isoScaleCount; omega

theorem isoRhoExp_ge_two (r : ℕ) (β φ : ℝ) : 2 ≤ isoRhoExp r β φ := by
  unfold isoRhoExp; omega

theorem isoRho_pos (r : ℕ) (β φ : ℝ) : 0 < isoRho r β φ := by
  rw [isoRho_eq]; positivity

theorem isoRho_lt_half (r : ℕ) (β φ : ℝ) : isoRho r β φ < 1 / 2 := by
  rw [isoRho_eq]
  have hge : 2 ≤ isoRhoExp r β φ := isoRhoExp_ge_two r β φ
  have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ isoRhoExp r β φ := by
    have : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ isoRhoExp r β φ :=
      pow_le_pow_right₀ (by norm_num) hge
    linarith [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

private theorem iso_param_ineqs (r : ℕ) {β φ : ℝ} (hβ : 0 < β) (hφ : 0 < φ) :
    let ℓ := isoSteps r β φ
    let s := isoPartSize r β φ
    let J := isoScaleCount r β φ
    let ρ := isoRho r β φ
    1 ≤ s ∧
    780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) ≤ β ^ 2 / 8 ∧
    (ℓ : ℝ) * (s : ℝ) * ρ ≤ β / 8 ∧
    8 * (s : ℝ) / β ≤ (2 : ℝ) ^ J ∧
    64 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ)) ≤ φ := by
  intro ℓ s J ρ
  let K := isoConfK r β
  let B := isoCheegerB β φ
  let invB := isoInvBeta β
  let C₀ := isoScaleBase r β
  let m := isoStepsExp r β φ
  have hK1 : 1 ≤ K := by dsimp only [K, isoConfK]; omega
  have hB1 : 1 ≤ B := by dsimp only [B, isoCheegerB]; omega
  have hℓ1 : 1 ≤ ℓ := isoSteps_pos r β φ
  have hs1 : 1 ≤ s := by
    change 1 ≤ (K * ℓ) ^ 4
    exact Nat.one_le_pow 4 _ (Nat.mul_pos hK1 hℓ1)
  have hq_s : Real.sqrt (Real.sqrt (s : ℝ)) = (K : ℝ) * (ℓ : ℝ) := by
    change Real.sqrt (Real.sqrt (((K * ℓ) ^ 4 : ℕ) : ℝ)) = (K : ℝ) * (ℓ : ℝ)
    push_cast
    have h1 : (((K : ℝ) * (ℓ : ℝ)) ^ 4) = (((K : ℝ) * (ℓ : ℝ)) ^ 2) ^ 2 := by ring
    rw [h1, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  have hinvB_ge : 1 / β ≤ (invB : ℝ) :=
    (Nat.le_ceil (1 / β)).trans (by dsimp only [invB, isoInvBeta]; push_cast; linarith)
  refine ⟨hs1, ?_, ?_, ?_, ?_⟩
  · -- `780 * r² * ℓ / s^{1/4} ≤ β² / 8`
    rw [hq_s]
    have hK_ge : 6240 * ((r : ℝ) + 1) ^ 2 / β ^ 2 ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [K, isoConfK]; push_cast; linarith)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
    rw [div_le_iff₀ (mul_pos hK_pos hℓ_pos)]
    have h1 : 6240 * (r : ℝ) ^ 2 ≤ (K : ℝ) * β ^ 2 := by
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hsq : (r : ℝ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith only [hr0]
      have hdiv := (div_le_iff₀ (sq_pos_of_pos hβ)).mp hK_ge
      linarith only [hsq, hdiv]
    have h2 : 780 * (r : ℝ) ^ 2 ≤ (β ^ 2 / 8) * (K : ℝ) := by linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hℓ_pos)
    linarith only [hmul]
  · -- `ℓ * s * ρ ≤ β / 8`
    dsimp only [ρ]
    rw [isoRho_eq]
    have hpow : 8 * ℓ * s * invB ≤ 2 ^ isoRhoExp r β φ := by
      have h1 := Nat.le_pow_clog (by omega : 1 < 2) (8 * ℓ * s * invB + 2)
      have h2 : 2 ^ Nat.clog 2 (8 * ℓ * s * invB + 2) ≤ 2 ^ isoRhoExp r β φ :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [ℓ, s, invB, isoRhoExp]; omega)
      omega
    have hpowR : 8 * (ℓ : ℝ) * (s : ℝ) * (invB : ℝ) ≤ (2 : ℝ) ^ isoRhoExp r β φ := by
      exact_mod_cast hpow
    have h8β : 8 * (ℓ : ℝ) * (s : ℝ) / β ≤ (2 : ℝ) ^ isoRhoExp r β φ := by
      have hmul : 8 * (ℓ : ℝ) * (s : ℝ) * (1 / β) ≤ 8 * (ℓ : ℝ) * (s : ℝ) * (invB : ℝ) :=
        mul_le_mul_of_nonneg_left hinvB_ge (by positivity)
      have heq : 8 * (ℓ : ℝ) * (s : ℝ) / β = 8 * (ℓ : ℝ) * (s : ℝ) * (1 / β) := by ring
      linarith only [hmul, hpowR, heq]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ isoRhoExp r β φ := by positivity
    rw [mul_one_div, div_le_iff₀ h2pos]
    have hdiv := (div_le_iff₀ hβ).mp h8β
    linarith only [hdiv]
  · -- `8 * s / β ≤ 2 ^ J`
    have hC0 : 8 * K ^ 4 * invB ≤ 2 ^ C₀ := by
      have h1 := Nat.le_pow_clog (by omega : 1 < 2) (8 * K ^ 4 * invB + 2)
      have h2 : 2 ^ Nat.clog 2 (8 * K ^ 4 * invB + 2) ≤ 2 ^ C₀ :=
        Nat.pow_le_pow_right (by omega) (by dsimp only [C₀, K, invB, isoScaleBase]; omega)
      omega
    have hnat : 8 * s * invB ≤ 2 ^ J := by
      have hs_eq : s = K ^ 4 * (2 ^ m) ^ 4 := by
        change (K * 2 ^ m) ^ 4 = K ^ 4 * (2 ^ m) ^ 4; ring
      rw [hs_eq]
      calc
        8 * (K ^ 4 * (2 ^ m) ^ 4) * invB = (8 * K ^ 4 * invB) * 2 ^ (4 * m) := by
          rw [← pow_mul, mul_comm m 4]; ring
        _ ≤ 2 ^ C₀ * 2 ^ (4 * m) := Nat.mul_le_mul_right _ hC0
        _ = 2 ^ (C₀ + 4 * m) := (pow_add 2 C₀ (4 * m)).symm
        _ ≤ 2 ^ J := Nat.pow_le_pow_right (by omega) (by dsimp only [J, isoScaleCount]; omega)
    have hreal : 8 * (s : ℝ) * (invB : ℝ) ≤ (2 : ℝ) ^ J := by exact_mod_cast hnat
    have hmul : 8 * (s : ℝ) * (1 / β) ≤ 8 * (s : ℝ) * (invB : ℝ) :=
      mul_le_mul_of_nonneg_left hinvB_ge (by positivity)
    have heq : 8 * (s : ℝ) / β = 8 * (s : ℝ) * (1 / β) := by ring
    linarith only [hmul, hreal, heq]
  · -- `64 * J / (β * √ℓ) ≤ φ`
    have hB_ge : 64 / (β * φ) ≤ (B : ℝ) :=
      (Nat.le_ceil _).trans (by dsimp only [B, isoCheegerB]; push_cast; linarith)
    let M : ℕ := B * (C₀ + 1) + 16
    have hM16 : 16 ≤ M := by dsimp only [M]; omega
    have hBM : B ≤ M := by
      have : B ≤ B * (C₀ + 1) := Nat.le_mul_of_pos_right B (by omega)
      dsimp only [M]; omega
    have hclog_le : Nat.clog 2 M ≤ M := by
      have h1 : M ≤ 2 ^ M := Nat.lt_two_pow_self.le
      exact (Nat.clog_le_iff_le_pow (by omega)).mpr h1
    have hm_le : m ≤ 6 * M := by
      change 4 * (Nat.clog 2 M + 8) ≤ 6 * M
      omega
    have hBJ_le : B * J ≤ 25 * M ^ 2 := by
      have hJeq : J = (C₀ + 1) + 4 * m := by dsimp only [J, isoScaleCount]; omega
      rw [hJeq, mul_add]
      have h1 : B * (C₀ + 1) ≤ M := by dsimp only [M]; omega
      have h2 : B * (4 * m) ≤ 24 * M ^ 2 := by
        calc
          B * (4 * m) = 4 * (B * m) := by ring
          _ ≤ 4 * (M * (6 * M)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hBM hm_le)
          _ = 24 * M ^ 2 := by ring
      have hM1 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_self M
      omega
    have hpow_ge : (25 * M ^ 2) ^ 2 ≤ ℓ := by
      let q := Nat.clog 2 M + 8
      have h2q : 256 * M ≤ 2 ^ q := by
        have hclog := Nat.le_pow_clog (by omega : 1 < 2) M
        calc
          256 * M ≤ 256 * 2 ^ Nat.clog 2 M := Nat.mul_le_mul_left 256 hclog
          _ = 2 ^ 8 * 2 ^ Nat.clog 2 M := by norm_num
          _ = 2 ^ q := by rw [← pow_add]; congr 1; dsimp only [q]; omega
      have h2q4 : (256 * M) ^ 4 ≤ ℓ := by
        calc
          (256 * M) ^ 4 ≤ (2 ^ q) ^ 4 := Nat.pow_le_pow_left h2q 4
          _ = 2 ^ (q * 4) := (pow_mul 2 q 4).symm
          _ = ℓ := by change 2 ^ (q * 4) = 2 ^ (4 * q); rw [mul_comm]
      have hnum : (25 * M ^ 2) ^ 2 ≤ (256 * M) ^ 4 := by
        have h1 : (25 * M ^ 2) ^ 2 = 625 * M ^ 4 := by ring
        have h2 : (256 * M) ^ 4 = 256 ^ 4 * M ^ 4 := by ring
        rw [h1, h2]
        exact Nat.mul_le_mul_right _ (by norm_num)
      exact hnum.trans h2q4
    have hBJ_sq : ((B : ℝ) * (J : ℝ)) ^ 2 ≤ (ℓ : ℝ) := by
      have hnat : (B * J) ^ 2 ≤ ℓ := (Nat.pow_le_pow_left hBJ_le 2).trans hpow_ge
      exact_mod_cast hnat
    have hBJ_sqrt : (B : ℝ) * (J : ℝ) ≤ Real.sqrt (ℓ : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      exact hBJ_sq
    have hℓ_pos : (0 : ℝ) < Real.sqrt (ℓ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hℓ1)
    rw [div_le_iff₀ (mul_pos hβ hℓ_pos)]
    have h64 : 64 ≤ (B : ℝ) * (β * φ) := (div_le_iff₀ (mul_pos hβ hφ)).mp hB_ge
    calc
      64 * (J : ℝ) ≤ ((B : ℝ) * (β * φ)) * (J : ℝ) :=
        mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = φ * (β * ((B : ℝ) * (J : ℝ))) := by ring
      _ ≤ φ * (β * Real.sqrt (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBJ_sqrt (le_of_lt hβ)) (le_of_lt hφ)

private theorem exists_bucket_of_good_pair {n d N : ℕ} (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d) (L : Fin n ↪ Fin N)
    {β φ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (F : Finset (Fin n))
    {ℓ s J Lk : ℕ} {ρ : ℝ}
    (hℓ1 : 1 ≤ ℓ) (hs1 : 1 ≤ s) (hJ1 : 1 ≤ J) (hLk2 : 2 ≤ Lk)
    (hρ_eq : ρ = 1 / (2 : ℝ) ^ Lk)
    (h2J : 8 * (s : ℝ) / β ≤ (2 : ℝ) ^ J)
    (hcheeg : 64 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ)) ≤ φ)
    (part : Fin n → Finset (Fin n)) (hsize : ∀ v, #(part v) ≤ s)
    (v : Fin n) (t : Fin ℓ)
    (hmass_ge : β / 4 ≤ ∑ u ∈ F.filter (fun u => u ∈ part v),
      truncWalk G d ρ (t.1 + 1) (indicatorVec v) u)
    (hquiet : ∑ j ∈ Finset.Icc 1 J,
      dirichletEnergy G d (fun u => clipFun ((β / (32 * (J : ℝ))) * (1 / 2 : ℝ) ^ j)
        ((1 / 2 : ℝ) ^ j) (truncWalk G d ρ (t.1 + 1) (indicatorVec v) u)) / ((1 / 2 : ℝ) ^ j) ≤
      16 * (J : ℝ) / (β * (ℓ : ℝ))) :
    ∃ (q : Fin Lk), ∃ k' ∈ Finset.Icc (2 ^ q.1) (2 * 2 ^ q.1),
      k' ≤ #(truncSupp G d ρ (t.1 + 1) v) ∧
      cutConductance G d (levelSet G d ρ L v (t.1 + 1) k') ≤ φ ∧
      (β ^ 2 / (512 * (J : ℝ) ^ 2)) * ((2 ^ q.1 : ℕ) : ℝ) ≤
        (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ) := by
  classical
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hρ_nn : 0 ≤ ρ := le_of_lt hρ_pos
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  let bj : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  let aj : ℕ → ℝ := fun j => (β / (32 * (J : ℝ))) * bj j
  have hbj_pos : ∀ j, 0 < bj j := fun j => by dsimp only [bj]; positivity
  have haj_pos : ∀ j, 0 < aj j := fun j => mul_pos (by positivity) (hbj_pos j)
  have haj_lt_bj : ∀ j, aj j ≤ bj j / 2 := fun j => by
    dsimp only [aj]
    have hfrac : β / (32 * (J : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hJge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith only [hβ1, hJge]
    nlinarith only [hfrac, hbj_pos j]
  let mass : ℝ := ∑ u ∈ F.filter (fun u => u ∈ part v),
    truncWalk G d ρ (t.1 + 1) (indicatorVec v) u
  let scaleEnergy : ℝ := ∑ j ∈ Finset.Icc 1 J,
    dirichletEnergy G d (fun u => clipFun (aj j) (bj j)
      (truncWalk G d ρ (t.1 + 1) (indicatorVec v) u)) / bj j
  let pt : Fin n → ℝ := truncWalk G d ρ (t.1 + 1) (indicatorVec v)
  have hpt_nn : ∀ u, 0 ≤ pt u := truncWalk_nonneg G d hρ_nn (t.1 + 1) (indicatorVec_nonneg v)
  have hpt_sum : ∑ u : Fin n, pt u ≤ 1 :=
    (sum_truncWalk_le G hd hdeg hρ_nn (t.1 + 1) (indicatorVec_nonneg v)).trans
      (by rw [sum_indicatorVec])
  have hpt_le1 : ∀ u : Fin n, pt u ≤ 1 := fun u =>
    (Finset.single_le_sum (f := pt) (fun w _ => hpt_nn w) (mem_univ u)).trans hpt_sum
  -- Dyadic bucket decomposition of `F ∩ part v`
  let Fv : Finset (Fin n) := F.filter (fun u => u ∈ part v)
  let Bj : ℕ → Finset (Fin n) := fun j =>
    Fv.filter fun u => bj j < pt u ∧ pt u ≤ 2 * bj j
  have hlow_tail : ∑ u ∈ Fv.filter (fun u => pt u ≤ bj J), pt u ≤ β / 8 := by
    have hbjJ : bj J ≤ β / (8 * (s : ℝ)) := by
      have h1 : (2 : ℝ) ^ J * bj J = 1 := by
        dsimp only [bj]; rw [← mul_pow]; norm_num
      have hbjJ_pos : 0 < bj J := hbj_pos J
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
      have h2 := mul_le_mul_of_nonneg_right h2J (le_of_lt hbjJ_pos)
      rw [h1] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (le_of_lt hβ)
      have h4 : 8 * (s : ℝ) / β * bj J * β = 8 * (s : ℝ) * bj J := by
        have hβne : β ≠ 0 := ne_of_gt hβ
        field_simp [hβne]
      rw [h4, one_mul] at h3
      rw [le_div_iff₀ (by positivity)]
      linarith only [h3]
    calc
      ∑ u ∈ Fv.filter (fun u => pt u ≤ bj J), pt u
          ≤ ∑ _u ∈ Fv.filter (fun u => pt u ≤ bj J), bj J :=
            Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2
      _ = (#(Fv.filter (fun u => pt u ≤ bj J)) : ℝ) * bj J := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * (β / (8 * (s : ℝ))) := by
            have hcard_le : (#(Fv.filter (fun u => pt u ≤ bj J)) : ℝ) ≤ (s : ℝ) := by
              have h1 : Fv.filter (fun u => pt u ≤ bj J) ⊆ part v :=
                fun u hu => (mem_filter.mp (mem_filter.mp hu).1).2
              exact_mod_cast (Finset.card_le_card h1).trans (hsize v)
            exact mul_le_mul hcard_le hbjJ (le_of_lt (hbj_pos J)) (by positivity)
      _ = β / 8 := by
            have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
            field_simp
  have hcov_Fv : Fv.filter (fun u => bj J < pt u) ⊆ (Finset.Icc 1 J).biUnion Bj := by
    intro u hu
    have huFv := (mem_filter.mp hu).1
    have hgtJ : bj J < pt u := (mem_filter.mp hu).2
    have hle1 : pt u ≤ 1 := hpt_le1 u
    let goodJ := (Finset.Icc 1 J).filter fun j => bj j < pt u
    have hne : goodJ.Nonempty := ⟨J, mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hJ1, le_rfl⟩, hgtJ⟩⟩
    let jstar := goodJ.min' hne
    have hjmem := Finset.min'_mem goodJ hne
    have hjIcc := (mem_filter.mp hjmem).1
    have hjgt : bj jstar < pt u := (mem_filter.mp hjmem).2
    have hj1 : 1 ≤ jstar := (Finset.mem_Icc.mp hjIcc).1
    have hjle : pt u ≤ 2 * bj jstar := by
      by_cases hj_eq1 : jstar = 1
      · rw [hj_eq1]; dsimp only [bj]; norm_num; exact hle1
      · have hprev_not : jstar - 1 ∉ goodJ := fun hmem => by
          have := Finset.min'_le goodJ (jstar - 1) hmem; omega
        have hprev_Icc : jstar - 1 ∈ Finset.Icc 1 J :=
          Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hjIcc).2; omega⟩
        have hle_prev : pt u ≤ bj (jstar - 1) := by
          by_contra hgt; push Not at hgt
          exact hprev_not (mem_filter.mpr ⟨hprev_Icc, hgt⟩)
        have hbj_rel : bj (jstar - 1) = 2 * bj jstar := by
          dsimp only [bj]
          have hjs : jstar = (jstar - 1) + 1 := by omega
          conv_rhs => rw [hjs, pow_succ]
          ring
        linarith
    exact mem_biUnion.mpr ⟨jstar, hjIcc, mem_filter.mpr ⟨huFv, hjgt, hjle⟩⟩
  have hsum_buckets : β / 8 ≤ ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Bj j, pt u := by
    have h1 : mass = ∑ u ∈ Fv.filter (fun u => pt u ≤ bj J), pt u +
        ∑ u ∈ Fv.filter (fun u => bj J < pt u), pt u := by
      have hmass_eq : mass = ∑ u ∈ Fv, pt u := rfl
      rw [hmass_eq]
      have hpart : Fv = Fv.filter (fun u => pt u ≤ bj J) ∪ Fv.filter (fun u => bj J < pt u) := by
        ext u; simp only [mem_union, mem_filter]; constructor
        · intro hu
          rcases le_or_gt (pt u) (bj J) with h | h
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr ⟨hu, h⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hdisj : Disjoint (Fv.filter fun u => pt u ≤ bj J)
          (Fv.filter fun u => bj J < pt u) := by
        rw [Finset.disjoint_left]; intro u h1 h2
        linarith [(mem_filter.mp h1).2, (mem_filter.mp h2).2]
      conv_lhs => rw [hpart]
      exact Finset.sum_union hdisj
    have h2 : ∑ u ∈ Fv.filter (fun u => bj J < pt u), pt u ≤
        ∑ u ∈ (Finset.Icc 1 J).biUnion Bj, pt u :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov_Fv (fun u _ _ => hpt_nn u)
    have h3 : ∑ u ∈ (Finset.Icc 1 J).biUnion Bj, pt u ≤
        ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Bj j, pt u := by
      have hdisjB : Set.PairwiseDisjoint (Finset.Icc 1 J : Set ℕ) Bj := by
        intro j₁ hj₁ j₂ hj₂ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        have h1 := (mem_filter.mp hu₁).2
        have h2 := (mem_filter.mp hu₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hpow : bj j₂ * 2 ≤ bj j₁ := by
            dsimp only [bj]
            have hj2eq : j₂ = (j₂ - 1) + 1 := by omega
            have hle_exp : j₁ ≤ j₂ - 1 := by omega
            have hmono : (1 / 2 : ℝ) ^ (j₂ - 1) ≤ (1 / 2 : ℝ) ^ j₁ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
            conv_lhs => rw [hj2eq, pow_succ]
            linarith only [hmono]
          linarith only [h1.1, h2.2, hpow]
        · have hpow : bj j₁ * 2 ≤ bj j₂ := by
            dsimp only [bj]
            have hj1eq : j₁ = (j₁ - 1) + 1 := by omega
            have hle_exp : j₂ ≤ j₁ - 1 := by omega
            have hmono : (1 / 2 : ℝ) ^ (j₁ - 1) ≤ (1 / 2 : ℝ) ^ j₂ :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_exp
            conv_lhs => rw [hj1eq, pow_succ]
            linarith only [hmono]
          linarith only [h2.1, h1.2, hpow]
      rw [Finset.sum_biUnion hdisjB]
    linarith
  -- Pick a scale `j* ∈ Icc 1 J` with `∑ u ∈ Bj j*, pt u ≥ β / (8 * J)`
  have hex_j : ∃ j ∈ Finset.Icc 1 J, β / (8 * (J : ℝ)) ≤ ∑ u ∈ Bj j, pt u := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ j ∈ Finset.Icc 1 J, ∑ u ∈ Bj j, pt u <
        ∑ _j ∈ Finset.Icc 1 J, (β / (8 * (J : ℝ))) :=
      Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hJ1⟩⟩ hnone
    have hrhs : ∑ _j ∈ Finset.Icc 1 J, (β / (8 * (J : ℝ))) = β / 8 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : J + 1 - 1 = J := by omega
      rw [this]; field_simp
    linarith
  obtain ⟨jstar, hjstar_Icc, hBj_mass⟩ := hex_j
  -- Apply Cheeger sweep cut to `y := clipFun (aj jstar) (bj jstar) ∘ pt`
  let g := clipFun (aj jstar) (bj jstar)
  let y : Fin n → ℝ := fun u => g (pt u)
  have hab_j : aj jstar ≤ bj jstar := by linarith [haj_lt_bj jstar, hbj_pos jstar]
  have hBcard : β / (16 * (J : ℝ) * bj jstar) ≤ (#(Bj jstar) : ℝ) := by
    have h1 : ∑ u ∈ Bj jstar, pt u ≤ (#(Bj jstar) : ℝ) * (2 * bj jstar) := by
      calc
        ∑ u ∈ Bj jstar, pt u ≤ ∑ _u ∈ Bj jstar, (2 * bj jstar) :=
          Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2.2
        _ = (#(Bj jstar) : ℝ) * (2 * bj jstar) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : β / (8 * (J : ℝ)) ≤ (#(Bj jstar) : ℝ) * (2 * bj jstar) := hBj_mass.trans h1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (J : ℝ) * bj jstar)]
    have h3 := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (J : ℝ))).mp h2
    linarith
  have hy_on_B : ∀ u ∈ Bj jstar, y u = bj jstar - aj jstar := by
    intro u hu
    have hgt : bj jstar < pt u := (mem_filter.mp hu).2.1
    exact clipFun_eq_sub_of_ge hab_j (le_of_lt hgt)
  have hy_le_max : ∀ u : Fin n, y u ≤ bj jstar - aj jstar := fun u => clipFun_le_sub _ _ _
  have hy2_ge : (β / (64 * (J : ℝ))) * bj jstar ≤ ∑ u : Fin n, (y u) ^ 2 := by
    have hdiff_ge : bj jstar / 2 ≤ bj jstar - aj jstar := by linarith [haj_lt_bj jstar]
    have hsq_ge : (bj jstar) ^ 2 / 4 ≤ (bj jstar - aj jstar) ^ 2 := by
      have hpos_b := hbj_pos jstar; nlinarith
    calc
      (β / (64 * (J : ℝ))) * bj jstar
          = (β / (16 * (J : ℝ) * bj jstar)) * ((bj jstar) ^ 2 / 4) := by
            have hne : bj jstar ≠ 0 := ne_of_gt (hbj_pos jstar)
            field_simp; ring
      _ ≤ (#(Bj jstar) : ℝ) * ((bj jstar) ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right hBcard (by positivity)
      _ ≤ (#(Bj jstar) : ℝ) * (bj jstar - aj jstar) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      _ = ∑ u ∈ Bj jstar, (y u) ^ 2 := by
            rw [Finset.sum_congr rfl fun u hu => by rw [hy_on_B u hu], Finset.sum_const,
              nsmul_eq_mul]
      _ ≤ ∑ u : Fin n, (y u) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun u => sq_nonneg (y u)
  have hy2_pos : 0 < ∑ u : Fin n, (y u) ^ 2 :=
    lt_of_lt_of_le (mul_pos (by positivity) (hbj_pos jstar)) hy2_ge
  obtain ⟨k', hk'1, hk'n, hk'pos, hk'max, hk'cond⟩ :=
    cheeger_sweep_cut_levelSet hd G hdeg pt L g
      (clipFun_nonneg hab_j) (fun h => clipFun_mono h) hy2_pos
  -- Conductance `≤ φ`
  have hE_j : dirichletEnergy G d y / bj jstar ≤ 16 * (J : ℝ) / (β * (ℓ : ℝ)) := by
    have h1 : dirichletEnergy G d y / bj jstar ≤ scaleEnergy :=
      Finset.single_le_sum
        (f := fun j => dirichletEnergy G d (fun u => clipFun (aj j) (bj j) (pt u)) / bj j)
        (fun j _ => div_nonneg (dirichletEnergy_nonneg G d _) (le_of_lt (hbj_pos j)))
        hjstar_Icc
    exact h1.trans hquiet
  have hcond_phi : cutConductance G d (levelSet G d ρ L v (t.1 + 1) k') ≤ φ := by
    rw [levelSet_eq_take_toFinset]
    refine hk'cond.trans ?_
    have hratio_le : dirichletEnergy G d y / ∑ u : Fin n, (y u) ^ 2 ≤
        (1024 * (J : ℝ) ^ 2) / (β ^ 2 * (ℓ : ℝ)) := by
      have hE_ub : dirichletEnergy G d y ≤ (16 * (J : ℝ) / (β * (ℓ : ℝ))) * bj jstar :=
        (div_le_iff₀ (hbj_pos jstar)).mp hE_j
      rw [div_le_iff₀ hy2_pos]
      calc
        dirichletEnergy G d y ≤ (16 * (J : ℝ) / (β * (ℓ : ℝ))) * bj jstar := hE_ub
        _ = ((1024 * (J : ℝ) ^ 2) / (β ^ 2 * (ℓ : ℝ))) * ((β / (64 * (J : ℝ))) * bj jstar) := by
              have hne1 : β ≠ 0 := ne_of_gt hβ
              have hne2 : (J : ℝ) ≠ 0 := ne_of_gt hJ_pos
              have hne3 : (ℓ : ℝ) ≠ 0 := ne_of_gt hℓ_pos
              field_simp; ring
        _ ≤ ((1024 * (J : ℝ) ^ 2) / (β ^ 2 * (ℓ : ℝ))) * ∑ u : Fin n, (y u) ^ 2 :=
              mul_le_mul_of_nonneg_left hy2_ge (by positivity)
    have hsqrt_le : 2 * Real.sqrt (dirichletEnergy G d y / ∑ u : Fin n, (y u) ^ 2) ≤
        64 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ)) := by
      have h1 : Real.sqrt (dirichletEnergy G d y / ∑ u : Fin n, (y u) ^ 2) ≤
          Real.sqrt ((1024 * (J : ℝ) ^ 2) / (β ^ 2 * (ℓ : ℝ))) := Real.sqrt_le_sqrt hratio_le
      have h2 : Real.sqrt ((1024 * (J : ℝ) ^ 2) / (β ^ 2 * (ℓ : ℝ))) =
          32 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ)) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hJ_pos),
          Real.sqrt_sq (le_of_lt hβ)]
        have : Real.sqrt 1024 = 32 := by
          rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      have hmul : 2 * (32 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ))) =
          64 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ)) := by ring
      linarith only [h1, h2, hmul]
    exact hsqrt_le.trans hcheeg
  -- Support membership `k' ≤ #(truncSupp ...)` and upper bound `k' ≤ 2 ^ Lk`
  have hSk_sub_supp : levelSet G d ρ L v (t.1 + 1) k' ⊆ truncSupp G d ρ (t.1 + 1) v := by
    intro u hu
    rw [mem_truncSupp]
    rw [levelSet_eq_take_toFinset] at hu
    have hyu : 0 < y u := hk'pos u hu
    have hgt_a : aj jstar < pt u := by
      by_contra hle; push Not at hle
      have h0 : y u = 0 := clipFun_eq_zero_of_le hab_j hle
      linarith only [hyu, h0]
    exact lt_trans (haj_pos jstar) hgt_a
  have hk'supp : k' ≤ #(truncSupp G d ρ (t.1 + 1) v) := by
    have hcard := card_levelSet G d ρ L v (t.1 + 1) k'
    have hle := Finset.card_le_card hSk_sub_supp
    rw [hcard, min_eq_left hk'n] at hle
    exact hle
  have hk'_le_2Lk : k' ≤ 2 ^ Lk := by
    have h1 := card_truncSupp_mul_le G hd hdeg hρ_pos (Nat.succ_pos t.1) v
    have h2 : (k' : ℝ) * ρ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hk'supp) hρ_nn).trans h1
    rw [hρ_eq] at h2
    have h3 : (k' : ℝ) ≤ (2 : ℝ) ^ Lk := by
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Lk := by positivity
      rw [mul_one_div, div_le_iff₀ hpos2, one_mul] at h2
      exact h2
    exact_mod_cast h3
  -- Size bound `#(levelSet ... k') = k' ≤ 32 * J / (β * bj jstar)` and `Bj jstar ⊆ levelSet ∩ F`
  have hk'_le_mass : (k' : ℝ) ≤ 32 * (J : ℝ) / (β * bj jstar) := by
    have h1 : (k' : ℝ) * aj jstar ≤ ∑ u ∈ levelSet G d ρ L v (t.1 + 1) k', pt u := by
      calc
        (k' : ℝ) * aj jstar = ∑ _u ∈ levelSet G d ρ L v (t.1 + 1) k', aj jstar := by
          rw [Finset.sum_const, nsmul_eq_mul, card_levelSet, min_eq_left hk'n]
        _ ≤ ∑ u ∈ levelSet G d ρ L v (t.1 + 1) k', pt u := by
          apply Finset.sum_le_sum; intro u hu
          rw [levelSet_eq_take_toFinset] at hu
          have hyu := hk'pos u hu
          by_contra hlt; push Not at hlt
          have h0 : y u = 0 := clipFun_eq_zero_of_le hab_j (le_of_lt hlt)
          linarith only [hyu, h0]
    have h2 : ∑ u ∈ levelSet G d ρ L v (t.1 + 1) k', pt u ≤ 1 :=
      (Finset.sum_le_univ_sum_of_nonneg hpt_nn).trans hpt_sum
    have h3 : (k' : ℝ) * aj jstar ≤ 1 := h1.trans h2
    rw [le_div_iff₀ (mul_pos hβ (hbj_pos jstar))]
    dsimp only [aj] at h3
    have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 32 * (J : ℝ))
    have hne : 32 * (J : ℝ) ≠ 0 := by positivity
    have h4 : 32 * (J : ℝ) * ((k' : ℝ) * (β / (32 * (J : ℝ)) * bj jstar)) =
        (k' : ℝ) * (β * bj jstar) := by field_simp [hne]
    linarith only [hmul, h4]
  have hB_sub_inter : Bj jstar ⊆ levelSet G d ρ L v (t.1 + 1) k' ∩ F := by
    intro u hu
    rw [mem_inter]
    refine ⟨?_, (mem_filter.mp (mem_filter.mp hu).1).1⟩
    rw [levelSet_eq_take_toFinset]
    exact hk'max u fun w => by change y w ≤ y u; rw [hy_on_B u hu]; exact hy_le_max w
  have hdense : (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (k' : ℝ) ≤
      (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ) := by
    have hB_le_inter : (#(Bj jstar) : ℝ) ≤ (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ) := by
      exact_mod_cast Finset.card_le_card hB_sub_inter
    calc
      (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (k' : ℝ)
          ≤ (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (32 * (J : ℝ) / (β * bj jstar)) :=
            mul_le_mul_of_nonneg_left hk'_le_mass (by positivity)
      _ = β / (16 * (J : ℝ) * bj jstar) := by
            have hne1 : β ≠ 0 := ne_of_gt hβ
            have hne2 : (J : ℝ) ≠ 0 := ne_of_gt hJ_pos
            have hne3 : bj jstar ≠ 0 := ne_of_gt (hbj_pos jstar)
            field_simp; ring
      _ ≤ (#(Bj jstar) : ℝ) := hBcard
      _ ≤ (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ) := hB_le_inter
  -- Place `k' ∈ [1, 2 ^ Lk]` into a dyadic bucket `[2 ^ q, 2 * 2 ^ q]` with `q < Lk`
  have hex_q : ∃ q : Fin Lk, k' ∈ Finset.Icc (2 ^ q.1) (2 * 2 ^ q.1) := by
    by_cases htop : k' = 2 ^ Lk
    · refine ⟨⟨Lk - 1, by omega⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · rw [htop]; exact Nat.pow_le_pow_right (by omega) (by omega)
      · rw [htop]
        dsimp only
        have hLk_eq : Lk = (Lk - 1) + 1 := by omega
        conv_lhs => rw [hLk_eq, pow_succ]
        omega
    · have hlt : k' < 2 ^ Lk := lt_of_le_of_ne hk'_le_2Lk htop
      have hqlt : Nat.log 2 k' < Lk := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
      refine ⟨⟨Nat.log 2 k', hqlt⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 (by omega)
      · dsimp only
        have h1 := Nat.lt_pow_succ_log_self (by omega : 1 < 2) k'
        rw [pow_succ, mul_comm] at h1
        omega
  obtain ⟨q, hq_icc⟩ := hex_q
  refine ⟨q, k', hq_icc, hk'supp, hcond_phi, ?_⟩
  have hkle : ((2 ^ q.1 : ℕ) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hq_icc).1
  exact (mul_le_mul_of_nonneg_left hkle (by positivity)).trans hdense

private theorem isoperimetric_of_params {n d N r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (L : Fin n ↪ Fin N) {β φ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1)
    (F : Finset (Fin n)) (hF : β * (n : ℝ) ≤ (#F : ℝ))
    {ℓ s J Lk : ℕ} {ρ : ℝ}
    (hℓ1 : 1 ≤ ℓ) (hs1 : 1 ≤ s) (hJ1 : 1 ≤ J) (hLk2 : 2 ≤ Lk)
    (hρ_eq : ρ = 1 / (2 : ℝ) ^ Lk)
    (hconf : 780 * (r : ℝ) ^ 2 * (ℓ : ℝ) / Real.sqrt (Real.sqrt (s : ℝ)) ≤ β ^ 2 / 8)
    (htrunc : (ℓ : ℝ) * (s : ℝ) * ρ ≤ β / 8)
    (h2J : 8 * (s : ℝ) / β ≤ (2 : ℝ) ^ J)
    (hcheeg : 64 * (J : ℝ) / (β * Real.sqrt (ℓ : ℝ)) ≤ φ) :
    ∃ q : Fin Lk,
      let k := 2 ^ q.1
      (3 * β ^ 2 / (16 * (Lk : ℝ))) * (n : ℝ) ≤
        (#(F.filter fun v =>
          (3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ) ≤
            (#((univ : Finset (Fin ℓ)).filter fun t =>
              ∃ k' ∈ Finset.Icc k (2 * k),
                k' ≤ #(truncSupp G d ρ (t.1 + 1) v) ∧
                cutConductance G d (levelSet G d ρ L v (t.1 + 1) k') ≤ φ ∧
                (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (k : ℝ) ≤
                  (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ)) : ℝ)) : ℝ) := by
  classical
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hρ_nn : 0 ≤ ρ := le_of_lt hρ_pos
  have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ1
  have hLk_pos : (0 : ℝ) < (Lk : ℝ) := by exact_mod_cast (by omega : 0 < Lk)
  -- Step 1: obtain hyperfinite partition `part` with parts of size `≤ s`
  obtain ⟨part, hself, hequiv, hsize, hcross⟩ :=
    hyperfinite_partition_of_not_isMinor hs1 G hdeg hfree
  -- Step 2: dyadic scales `b_j = (1/2)^j`, `a_j = (β / (32 * J)) * b_j` for `j ∈ Icc 1 J`
  let bj : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j
  let aj : ℕ → ℝ := fun j => (β / (32 * (J : ℝ))) * bj j
  have hbj_pos : ∀ j, 0 < bj j := fun j => by dsimp only [bj]; positivity
  have haj_pos : ∀ j, 0 < aj j := fun j => mul_pos (by positivity) (hbj_pos j)
  have haj_lt_bj : ∀ j, aj j ≤ bj j / 2 := fun j => by
    dsimp only [aj]
    have hfrac : β / (32 * (J : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hJge : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith
    nlinarith [hbj_pos j]
  -- Define `goodPair v t`: high mass in `F ∩ part v` AND quiet Huber energy at timestep `t + 1`
  let mass : Fin n → Fin ℓ → ℝ := fun v t =>
    ∑ u ∈ F.filter (fun u => u ∈ part v), truncWalk G d ρ (t.1 + 1) (indicatorVec v) u
  let scaleEnergy : Fin n → Fin ℓ → ℝ := fun v t =>
    ∑ j ∈ Finset.Icc 1 J,
      dirichletEnergy G d (fun u => clipFun (aj j) (bj j)
        (truncWalk G d ρ (t.1 + 1) (indicatorVec v) u)) / bj j
  let highPairs : Finset (Fin n × Fin ℓ) := (F ×ˢ univ).filter fun p => β / 4 ≤ mass p.1 p.2
  let noisyPairs : Finset (Fin n × Fin ℓ) :=
    (F ×ˢ univ).filter fun p => 16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy p.1 p.2
  let goodPairs : Finset (Fin n × Fin ℓ) := highPairs \ noisyPairs
  -- Lower bound `#highPairs ≥ (β / 2) * #F * ℓ`
  have hhigh_card : (β / 2) * (#F : ℝ) * (ℓ : ℝ) ≤ (#highPairs : ℝ) := by
    have hper_t : ∀ t : Fin ℓ, (β / 2) * (#F : ℝ) ≤
        (#(F.filter fun v => β / 4 ≤ mass v t) : ℝ) := by
      intro t
      have hret := sum_truncWalk_return_in_part_ge hn hd hs1 G hdeg part hself hequiv hsize
        hcross hβ hρ_nn F hF hconf htrunc (show t.1 + 1 ≤ ℓ from t.2)
      have hmass_le1 : ∀ v : Fin n, mass v t ≤ 1 := by
        intro v
        calc
          mass v t ≤ ∑ u : Fin n, truncWalk G d ρ (t.1 + 1) (indicatorVec v) u :=
            Finset.sum_le_univ_sum_of_nonneg fun u =>
              truncWalk_nonneg G d hρ_nn (t.1 + 1) (indicatorVec_nonneg v) u
          _ ≤ ∑ u : Fin n, indicatorVec v u :=
            sum_truncWalk_le G hd hdeg hρ_nn (t.1 + 1) (indicatorVec_nonneg v)
          _ = 1 := sum_indicatorVec v
      let A := F.filter fun v => β / 4 ≤ mass v t
      have hsplit : ∑ v ∈ F, mass v t = (∑ v ∈ A, mass v t) + ∑ v ∈ F \ A, mass v t := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ F)).symm
      have hA_ub : ∑ v ∈ A, mass v t ≤ (#A : ℝ) := by
        calc
          ∑ v ∈ A, mass v t ≤ ∑ _v ∈ A, (1 : ℝ) := Finset.sum_le_sum fun v _ => hmass_le1 v
          _ = (#A : ℝ) := by simp
      have hFA_ub : ∑ v ∈ F \ A, mass v t ≤ (β / 4) * (#F : ℝ) := by
        calc
          ∑ v ∈ F \ A, mass v t ≤ ∑ _v ∈ F \ A, (β / 4) := by
            apply Finset.sum_le_sum; intro v hv
            have hvF := (mem_sdiff.mp hv).1
            have hvNot := (mem_sdiff.mp hv).2
            have : ¬ (β / 4 ≤ mass v t) := fun h => hvNot (mem_filter.mpr ⟨hvF, h⟩)
            linarith
          _ = (#(F \ A) : ℝ) * (β / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (#F : ℝ) * (β / 4) := by
            have hle : (#(F \ A) : ℝ) ≤ (#F : ℝ) := by
              exact_mod_cast Finset.card_le_card sdiff_subset
            nlinarith
          _ = (β / 4) * (#F : ℝ) := by ring
      linarith
    have hsum_eq : (#highPairs : ℝ) = ∑ t : Fin ℓ, (#(F.filter fun v => β / 4 ≤ mass v t) : ℝ) := by
      have hnat : #highPairs = ∑ t : Fin ℓ, #(F.filter fun v => β / 4 ≤ mass v t) := by
        have hbij : highPairs = (univ : Finset (Fin ℓ)).biUnion fun t =>
            (F.filter fun v => β / 4 ≤ mass v t).image fun v => (v, t) := by
          ext ⟨v, t⟩
          simp only [highPairs, mem_filter, mem_product, mem_univ, and_true, true_and, mem_biUnion,
            mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hvF, hm⟩; exact ⟨t, v, ⟨hvF, hm⟩, rfl, rfl⟩
          · rintro ⟨_, _, ⟨hvF, hm⟩, rfl, rfl⟩; exact ⟨hvF, hm⟩
        rw [hbij, Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro t _
          exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h₁ h₂
          rcases mem_image.mp h₁ with ⟨_, _, heq₁⟩
          rcases mem_image.mp h₂ with ⟨_, _, heq₂⟩
          exact hne ((Prod.mk.inj heq₁).2.trans (Prod.mk.inj heq₂).2.symm)
      exact_mod_cast hnat
    rw [hsum_eq]
    calc
      (β / 2) * (#F : ℝ) * (ℓ : ℝ) = ∑ _t : Fin ℓ, (β / 2) * (#F : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ t : Fin ℓ, (#(F.filter fun v => β / 4 ≤ mass v t) : ℝ) :=
        Finset.sum_le_sum fun t _ => hper_t t
  -- Upper bound `#noisyPairs ≤ (β / 8) * #F * ℓ` by Markov on Huber energy
  have hnoisy_card : (#noisyPairs : ℝ) ≤ (β / 8) * (#F : ℝ) * (ℓ : ℝ) := by
    have hper_v : ∀ v : Fin n,
        (#((univ : Finset (Fin ℓ)).filter fun t =>
          16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy v t) : ℝ) ≤ (β / 8) * (ℓ : ℝ) := by
      intro v
      have htot_E : ∑ t : Fin ℓ, scaleEnergy v t ≤ 2 * (J : ℝ) := by
        simp only [scaleEnergy]
        rw [Finset.sum_comm]
        calc
          ∑ j ∈ Finset.Icc 1 J, ∑ t : Fin ℓ,
              dirichletEnergy G d (fun u => clipFun (aj j) (bj j)
                (truncWalk G d ρ (t.1 + 1) (indicatorVec v) u)) / bj j
              = ∑ j ∈ Finset.Icc 1 J, (∑ t ∈ Finset.range ℓ,
                  dirichletEnergy G d (fun u => clipFun (aj j) (bj j)
                    (truncWalk G d ρ (t + 1) (indicatorVec v) u))) / bj j := by
                apply Finset.sum_congr rfl; intro j _
                rw [← Finset.sum_div]
                congr 1
                exact Fin.sum_univ_eq_sum_range (fun t => dirichletEnergy G d fun u =>
                  clipFun (aj j) (bj j) (truncWalk G d ρ (t + 1) (indicatorVec v) u)) ℓ
          _ ≤ ∑ j ∈ Finset.Icc 1 J, (2 * bj j) / bj j := by
                apply Finset.sum_le_sum; intro j _
                apply div_le_div_of_nonneg_right _ (le_of_lt (hbj_pos j))
                exact sum_dirichletEnergy_huber_le G hd hdeg hρ_nn (le_of_lt (haj_pos j))
                  (by linarith [haj_lt_bj j, hbj_pos j]) v ℓ
          _ = ∑ _j ∈ Finset.Icc 1 J, (2 : ℝ) := by
                apply Finset.sum_congr rfl; intro j _
                have hne : bj j ≠ 0 := ne_of_gt (hbj_pos j)
                field_simp
          _ = 2 * (J : ℝ) := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have : J + 1 - 1 = J := by omega
                rw [this, mul_comm]
      let badT := (univ : Finset (Fin ℓ)).filter fun t =>
        16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy v t
      have hmark : (#badT : ℝ) * (16 * (J : ℝ) / (β * (ℓ : ℝ))) ≤ 2 * (J : ℝ) := by
        calc
          (#badT : ℝ) * (16 * (J : ℝ) / (β * (ℓ : ℝ)))
              = ∑ _t ∈ badT, (16 * (J : ℝ) / (β * (ℓ : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ t ∈ badT, scaleEnergy v t :=
                Finset.sum_le_sum fun t ht => le_of_lt (mem_filter.mp ht).2
          _ ≤ ∑ t : Fin ℓ, scaleEnergy v t :=
                Finset.sum_le_univ_sum_of_nonneg fun t =>
                  Finset.sum_nonneg fun j _ =>
                    div_nonneg (dirichletEnergy_nonneg G d _) (le_of_lt (hbj_pos j))
          _ ≤ 2 * (J : ℝ) := htot_E
      have hmul := mul_le_mul_of_nonneg_right hmark (by positivity : (0 : ℝ) ≤ β * (ℓ : ℝ))
      have hne : β * (ℓ : ℝ) ≠ 0 := ne_of_gt (mul_pos hβ hℓ_pos)
      have h1 : (#badT : ℝ) * (16 * (J : ℝ) / (β * (ℓ : ℝ))) * (β * (ℓ : ℝ)) =
          16 * (J : ℝ) * (#badT : ℝ) := by field_simp [hne]
      rw [h1] at hmul
      nlinarith
    have hsum_eq : (#noisyPairs : ℝ) = ∑ v ∈ F,
        (#((univ : Finset (Fin ℓ)).filter fun t =>
          16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy v t) : ℝ) := by
      have hnat : #noisyPairs = ∑ v ∈ F,
          #((univ : Finset (Fin ℓ)).filter fun t =>
            16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy v t) := by
        have hbij : noisyPairs = F.biUnion fun v =>
            ((univ : Finset (Fin ℓ)).filter fun t =>
              16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy v t).image fun t => (v, t) := by
          ext ⟨v, t⟩
          simp only [noisyPairs, mem_filter, mem_product, mem_univ, and_true, true_and, mem_biUnion,
            mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨hvF, he⟩; exact ⟨v, hvF, t, he, rfl, rfl⟩
          · rintro ⟨_, hvF, _, he, rfl, rfl⟩; exact ⟨hvF, he⟩
        rw [hbij, Finset.card_biUnion]
        · apply Finset.sum_congr rfl; intro v _
          exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
        · intro v₁ _ v₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ h₁ h₂
          rcases mem_image.mp h₁ with ⟨_, _, heq₁⟩
          rcases mem_image.mp h₂ with ⟨_, _, heq₂⟩
          exact hne ((Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm)
      exact_mod_cast hnat
    rw [hsum_eq]
    calc
      ∑ v ∈ F, (#((univ : Finset (Fin ℓ)).filter fun t =>
          16 * (J : ℝ) / (β * (ℓ : ℝ)) < scaleEnergy v t) : ℝ)
          ≤ ∑ _v ∈ F, (β / 8) * (ℓ : ℝ) := Finset.sum_le_sum fun v _ => hper_v v
      _ = (β / 8) * (#F : ℝ) * (ℓ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Hence `#goodPairs ≥ (3 / 8) * β * #F * ℓ`
  have hgood_card : (3 / 8 : ℝ) * β * (#F : ℝ) * (ℓ : ℝ) ≤ (#goodPairs : ℝ) := by
    have hnat : #highPairs ≤ #goodPairs + #noisyPairs := by
      have hsub : highPairs ⊆ goodPairs ∪ noisyPairs := fun x hx => by
        by_cases hn' : x ∈ noisyPairs
        · exact mem_union_right _ hn'
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hn'⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hreal : (#highPairs : ℝ) ≤ (#goodPairs : ℝ) + (#noisyPairs : ℝ) := by exact_mod_cast hnat
    linarith
  -- Step 3: every `(v, t) ∈ goodPairs` yields a valid `q : Fin Lk` and `k' ∈ Icc (2^q) (2 * 2^q)`
  let bucketPairs : Fin Lk → Finset (Fin n × Fin ℓ) := fun q =>
    let k := 2 ^ q.1
    (F ×ˢ univ).filter fun p =>
      ∃ k' ∈ Finset.Icc k (2 * k),
        k' ≤ #(truncSupp G d ρ (p.2.1 + 1) p.1) ∧
        cutConductance G d (levelSet G d ρ L p.1 (p.2.1 + 1) k') ≤ φ ∧
        (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (k : ℝ) ≤
          (#(levelSet G d ρ L p.1 (p.2.1 + 1) k' ∩ F) : ℝ)
  have hgood_sub_union : goodPairs ⊆ (univ : Finset (Fin Lk)).biUnion bucketPairs := by
    rintro ⟨v, t⟩ hvt
    have hhi := (mem_sdiff.mp hvt).1
    have hnot_noisy := (mem_sdiff.mp hvt).2
    have hvF : v ∈ F := (mem_product.mp (mem_filter.mp hhi).1).1
    have hmass_ge : β / 4 ≤ mass v t := (mem_filter.mp hhi).2
    have hquiet : scaleEnergy v t ≤ 16 * (J : ℝ) / (β * (ℓ : ℝ)) := by
      by_contra hgt
      push Not at hgt
      exact hnot_noisy (mem_filter.mpr ⟨mem_product.mpr ⟨hvF, mem_univ t⟩, hgt⟩)
    obtain ⟨q, k', hq_icc, hk'supp, hcond_phi, hdense⟩ :=
      exists_bucket_of_good_pair hd G hdeg L hβ hβ1 F hℓ1 hs1 hJ1 hLk2 hρ_eq h2J hcheeg
        part hsize v t hmass_ge hquiet
    rw [mem_biUnion]
    exact ⟨q, mem_univ q, mem_filter.mpr ⟨mem_product.mpr ⟨hvF, mem_univ t⟩,
      k', hq_icc, hk'supp, hcond_phi, hdense⟩⟩
  -- Step 4: pigeonhole over `q : Fin Lk`
  have hsum_buckets_ge : (3 / 8 : ℝ) * β * (#F : ℝ) * (ℓ : ℝ) ≤
      ∑ q : Fin Lk, (#(bucketPairs q) : ℝ) := by
    have hnat : #goodPairs ≤ ∑ q : Fin Lk, #(bucketPairs q) :=
      (Finset.card_le_card hgood_sub_union).trans Finset.card_biUnion_le
    exact hgood_card.trans (by exact_mod_cast hnat)
  have hex_q_dense : ∃ q : Fin Lk,
      (3 * β / (8 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ) ≤ (#(bucketPairs q) : ℝ) := by
    by_contra hnone
    push Not at hnone
    have hne : (univ : Finset (Fin Lk)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne (fun q _ => hnone q)
    have hrhs : ∑ _q : Fin Lk, (3 * β / (8 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ) =
        (3 / 8 : ℝ) * β * (#F : ℝ) * (ℓ : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hneLk : (Lk : ℝ) ≠ 0 := ne_of_gt hLk_pos
      field_simp
    linarith
  obtain ⟨q, hq_dense⟩ := hex_q_dense
  -- Step 5: reverse Markov over `v ∈ F` (each `v` has at most `ℓ` timesteps `t : Fin ℓ`)
  refine ⟨q, ?_⟩
  let k := 2 ^ q.1
  let goodT : Fin n → Finset (Fin ℓ) := fun v =>
    (univ : Finset (Fin ℓ)).filter fun t =>
      ∃ k' ∈ Finset.Icc k (2 * k),
        k' ≤ #(truncSupp G d ρ (t.1 + 1) v) ∧
        cutConductance G d (levelSet G d ρ L v (t.1 + 1) k') ≤ φ ∧
        (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (k : ℝ) ≤
          (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ)
  let goodV : Finset (Fin n) := F.filter fun v =>
    (3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ) ≤ (#(goodT v) : ℝ)
  have hcard_bq : (#(bucketPairs q) : ℝ) = ∑ v ∈ F, (#(goodT v) : ℝ) := by
    have hnat : #(bucketPairs q) = ∑ v ∈ F, #(goodT v) := by
      have hbij : bucketPairs q = F.biUnion fun v => (goodT v).image fun t => (v, t) := by
        ext ⟨v, t⟩
        simp only [bucketPairs, goodT, k, mem_filter, mem_product, mem_univ, and_true, true_and,
          mem_biUnion, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hvF, h⟩; exact ⟨v, hvF, t, h, rfl, rfl⟩
        · rintro ⟨_, hvF, _, h, rfl, rfl⟩; exact ⟨hvF, h⟩
      rw [hbij, Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro v _
        exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
      · intro v₁ _ v₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h₁ h₂
        rcases mem_image.mp h₁ with ⟨_, _, heq₁⟩
        rcases mem_image.mp h₂ with ⟨_, _, heq₂⟩
        exact hne ((Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm)
    exact_mod_cast hnat
  have hsplit : ∑ v ∈ F, (#(goodT v) : ℝ) =
      (∑ v ∈ goodV, (#(goodT v) : ℝ)) + ∑ v ∈ F \ goodV, (#(goodT v) : ℝ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    congr 1; exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ F)).symm
  have hgoodV_ub : ∑ v ∈ goodV, (#(goodT v) : ℝ) ≤ (#goodV : ℝ) * (ℓ : ℝ) := by
    calc
      ∑ v ∈ goodV, (#(goodT v) : ℝ) ≤ ∑ _v ∈ goodV, (ℓ : ℝ) := by
        apply Finset.sum_le_sum; intro v _
        have hle : #(goodT v) ≤ Fintype.card (Fin ℓ) := Finset.card_le_univ _
        rw [Fintype.card_fin] at hle; exact_mod_cast hle
      _ = (#goodV : ℝ) * (ℓ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hbadV_ub : ∑ v ∈ F \ goodV, (#(goodT v) : ℝ) ≤
      (3 * β / (16 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ) := by
    calc
      ∑ v ∈ F \ goodV, (#(goodT v) : ℝ)
          ≤ ∑ _v ∈ F \ goodV, (3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ) := by
            apply Finset.sum_le_sum; intro v hv
            have hvF := (mem_sdiff.mp hv).1
            have hvNot := (mem_sdiff.mp hv).2
            have : ¬ ((3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ) ≤ (#(goodT v) : ℝ)) :=
              fun h => hvNot (mem_filter.mpr ⟨hvF, h⟩)
            linarith
      _ = (#(F \ goodV) : ℝ) * ((3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (#F : ℝ) * ((3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ)) := by
            have hle : (#(F \ goodV) : ℝ) ≤ (#F : ℝ) := by
              exact_mod_cast Finset.card_le_card sdiff_subset
            exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (3 * β / (16 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ) := by ring
  have hmul_ell : (3 * β / (16 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ) ≤ (#goodV : ℝ) * (ℓ : ℝ) := by
    have hhalf : (3 * β / (8 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ) =
        2 * ((3 * β / (16 * (Lk : ℝ))) * (#F : ℝ) * (ℓ : ℝ)) := by ring
    linarith only [hq_dense, hcard_bq, hsplit, hgoodV_ub, hbadV_ub, hhalf]
  have hgoodV_ge_F : (3 * β / (16 * (Lk : ℝ))) * (#F : ℝ) ≤ (#goodV : ℝ) :=
    le_of_mul_le_mul_right hmul_ell hℓ_pos
  calc
    (3 * β ^ 2 / (16 * (Lk : ℝ))) * (n : ℝ)
        = (3 * β / (16 * (Lk : ℝ))) * (β * (n : ℝ)) := by ring
    _ ≤ (3 * β / (16 * (Lk : ℝ))) * (#F : ℝ) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ ≤ (#goodV : ℝ) := hgoodV_ge_F

/-- **Theorem `thm:enough_h_t` (`main.tex:1009-1017`, unconditional)**:
for every `K_r`-minor-free `d`-bounded-degree graph `G` on `Fin n` (`n ≥ 1`, `d ≥ 1`), every
injective labeling `L : Fin n ↪ Fin N`, every `0 < β ≤ 1`, `0 < φ`, and every subset
`F ⊆ Fin n` with `|F| ≥ β n`, let `ℓ = isoSteps r β φ`, `ρ = isoRho r β φ`,
`J = isoScaleCount r β φ`, and `L_k = isoRhoExp r β φ`. Then there exists a power-of-two threshold
`k = 2 ^ q` (`q < L_k`, so `1 ≤ k` and `2 * k ≤ 1 / ρ`) such that at least
`(3 * β² / (16 * L_k)) * n` vertices `v ∈ F` each have at least `(3 * β / (16 * L_k)) * ℓ`
timesteps `t : Fin ℓ` admitting `k' ∈ [k, 2 * k]` with:
1. `k' ≤ |supp(M̂^{t+1} e_v)|` (genuine truncated-diffusion level set),
2. `Φ(L_{v, t+1, k'}) ≤ φ` (low conductance), and
3. `|L_{v, t+1, k'} ∩ F| ≥ (β² / (512 * J²)) * k` (dense free-vertex intersection). -/
theorem theorem_isoperimetric_guarantee {n d N r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ d)
    (hfree : ¬ SimpleGraph.IsMinor (completeGraph (Fin r)) G)
    (L : Fin n ↪ Fin N) {β φ : ℝ} (hβ : 0 < β) (hβ1 : β ≤ 1) (hφ : 0 < φ)
    (F : Finset (Fin n)) (hF : β * (n : ℝ) ≤ (#F : ℝ)) :
    let ℓ := isoSteps r β φ
    let ρ := isoRho r β φ
    let J := isoScaleCount r β φ
    let Lk := isoRhoExp r β φ
    ∃ q : Fin Lk,
      let k := 2 ^ q.1
      (3 * β ^ 2 / (16 * (Lk : ℝ))) * (n : ℝ) ≤
        (#(F.filter fun v =>
          (3 * β / (16 * (Lk : ℝ))) * (ℓ : ℝ) ≤
            (#((univ : Finset (Fin ℓ)).filter fun t =>
              ∃ k' ∈ Finset.Icc k (2 * k),
                k' ≤ #(truncSupp G d ρ (t.1 + 1) v) ∧
                cutConductance G d (levelSet G d ρ L v (t.1 + 1) k') ≤ φ ∧
                (β ^ 2 / (512 * (J : ℝ) ^ 2)) * (k : ℝ) ≤
                  (#(levelSet G d ρ L v (t.1 + 1) k' ∩ F) : ℝ)) : ℝ)) : ℝ) := by
  obtain ⟨hs1, hconf, htrunc, h2J, hcheeg⟩ := iso_param_ineqs r hβ hφ
  exact isoperimetric_of_params hn hd G hdeg hfree L hβ hβ1 F hF
    (isoSteps_pos r β φ) hs1 (isoScaleCount_pos r β φ) (isoRhoExp_ge_two r β φ) (isoRho_eq r β φ)
    hconf htrunc h2J hcheeg

end

end Papers.arxiv_2605_23509
