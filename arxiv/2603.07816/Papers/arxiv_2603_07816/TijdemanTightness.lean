module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "Infinite Words with very
   Low Factor Complexity: an introduction to Combinatorics on Words", arXiv:2603.07816,
   https://arxiv.org/abs/2603.07816. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_07816.Defs
public import Papers.arxiv_2603_07816.TijdemanDBonacci
public import Papers.arxiv_2603_07816.TijdemanPisot

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Papers.arxiv_2603_07816.MorseHedlund
import Papers.arxiv_2603_07816.Tijdeman

/-!
# Tightness of Tijdeman's Theorem via `d`-bonacci Arnoux–Rauzy Words

This module establishes the exact letter frequencies `λ^{-(j + 1)}` and exact factor complexity
`p(n) = (d - 1)n + 1` of the `d`-bonacci word `dbonacciWord d hd` (`d ≥ 2`), and combines the
unary (`d = 1`) and `d`-bonacci (`d ≥ 2`) witnesses from `TijdemanDBonacci` and `TijdemanPisot`
with the lower bound from `Tijdeman` to prove the full statement of Tijdeman's theorem
(`th:Tijdeman`, Chapter 2, Section 4) in Mélodie Andrieu's lecture notes *Infinite Words with very
Low Factor Complexity: an introduction to Combinatorics on Words* (`arXiv:2603.07816`) for every
`d ≥ 1` under standard Lean axioms.

## Main declarations

* Exact letter frequencies of `dbonacciWord`: `hasLetterFreq_dbonacciWord`,
  `hasLetterFreqs_dbonacciWord`, `letterFreq_dbonacciWord`,
  `areRationallyIndependent_letterFreq_dbonacciWord`, `isDAry_dbonacciWord`.
* Exact complexity and full Tijdeman theorem: `oneSidedComplexity_dbonacciWord`,
  `exists_tijdeman_minimal_word`, `tijdeman_theorem`.

## Source correspondence

Corresponds to `Valpo_Lecture.tex` lines 1303–1315
(`arXiv:2603.07816`):
* Ch. 2 §4, Theorem `th:Tijdeman` (L1310–1312): `exists_tijdeman_minimal_word`,
  `tijdeman_theorem`.

## Formalization Notes

None.
-/

public section

open Filter InfiniteWord Metric Polynomial Set Topology

namespace Papers.arxiv_2603_07816

/-! ### 5. Exact Letter Frequencies of `dbonacciWord` -/

section LetterFrequencies

private lemma list_sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ r ∈ Finset.range n, f r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp

private lemma count_substList_dbonacciSubst_zero (d : ℕ) (hd : 2 ≤ d) (u : List (Fin d)) :
    (substList (dbonacciSubst d hd) u).count ⟨0, by omega⟩ = u.length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substList_cons, List.count_append, List.length_cons, ih]
    by_cases h : a.1 + 1 < d
    · rw [dbonacciSubst_lt d hd h]; simp; omega
    · rw [dbonacciSubst_last d hd h]; simp [Nat.add_comm]

private lemma count_substList_dbonacciSubst_succ (d : ℕ) (hd : 2 ≤ d) {j : Fin d}
    (hj : j.1 + 1 < d) (u : List (Fin d)) :
    (substList (dbonacciSubst d hd) u).count ⟨j.1 + 1, hj⟩ = u.count j := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [substList_cons, List.count_append, List.count_cons, ih]
    have hne0 : (⟨0, by omega⟩ : Fin d) ≠ ⟨j.1 + 1, hj⟩ := fun heq ↦ by
      have := congrArg Fin.val heq; dsimp at this; omega
    by_cases h : a.1 + 1 < d
    · rw [dbonacciSubst_lt d hd h]; simp only [List.count_cons, List.count_nil, beq_iff_eq]
      by_cases haj : a = j
      · subst haj; simp [hne0]; omega
      · have hne1 : (⟨a.1 + 1, h⟩ : Fin d) ≠ ⟨j.1 + 1, hj⟩ := fun heq ↦ haj (Fin.ext (by
          have := congrArg Fin.val heq; dsimp at this; omega))
        simp [hne0, hne1, haj]
    · rw [dbonacciSubst_last d hd h]
      have haj : a ≠ j := fun heq ↦ h (heq ▸ hj); simp [hne0, haj]

private lemma dbonacciWeight_sum_iter (d : ℕ) (hd : 2 ≤ d) :
    let lam := dbonacciRoot d hd
    let ω : Fin d → ℝ := fun a ↦ ∑ r ∈ Finset.range (d - a.1), lam ^ (-(r + 1 : ℤ))
    ∀ k : ℕ, ∑ a : Fin d, ω a * ((dbonacciIter d hd k).count a : ℝ) = lam ^ k := by
  intro lam ω; have hlam_pos : 0 < lam := by linarith [one_lt_dbonacciRoot d hd]
  have hω0 : ω ⟨0, by omega⟩ = 1 := by
    dsimp only [ω]; rw [Nat.sub_zero]
    have hroot : lam ^ d = ∑ j ∈ Finset.range d, lam ^ j := by
      have h := aeval_dbonacciRoot d hd; rwa [aeval_dbonacciPoly, sub_eq_zero] at h
    have hmul : lam ^ d * ∑ r ∈ Finset.range d, lam ^ (-(r + 1 : ℤ)) = lam ^ d := by
      rw [Finset.mul_sum]
      calc ∑ r ∈ Finset.range d, lam ^ d * lam ^ (-(r + 1 : ℤ))
          = ∑ r ∈ Finset.range d, lam ^ (d - 1 - r) := Finset.sum_congr rfl fun r hr ↦ by
              have := Finset.mem_range.mp hr
              rw [← zpow_natCast, ← zpow_add₀ hlam_pos.ne', ← zpow_natCast]; congr 1; omega
        _ = ∑ j ∈ Finset.range d, lam ^ j := Finset.sum_range_reflect (fun j ↦ lam ^ j) d
        _ = lam ^ d := hroot.symm
    exact mul_left_cancel₀ (pow_ne_zero d hlam_pos.ne') (by simpa using hmul)
  have hlam_inv : lam * lam ^ (-((0 : ℕ) + 1 : ℤ)) = 1 := by simp [mul_inv_cancel₀ hlam_pos.ne']
  have hω_step : ∀ a : Fin d, ((dbonacciSubst d hd a).map ω).sum = lam * ω a := fun a ↦ by
    by_cases h : a.1 + 1 < d
    · rw [dbonacciSubst_lt d hd h]; dsimp only [ω]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [show d - a.1 = (d - (a.1 + 1)) + 1 by omega, Finset.sum_range_succ', mul_add,
        Finset.mul_sum, hlam_inv, add_comm]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
        rw [← zpow_one_add₀ hlam_pos.ne']; congr 1
    · rw [dbonacciSubst_last d hd h]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hω0]
      dsimp only [ω]; rw [show d - a.1 = 1 by omega, Finset.sum_range_one, hlam_inv]
  have hmap_sum : ∀ u : List (Fin d), (u.map ω).sum = ∑ a : Fin d, ω a * (u.count a : ℝ) := by
    intro u; induction u with
    | nil => simp
    | cons b u ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
      have hsplit : ∀ a : Fin d, ω a * (((u.count a + if b = a then 1 else 0 : ℕ) : ℝ)) =
          ω a * (u.count a : ℝ) + if b = a then ω a else 0 := fun a ↦ by
        split_ifs <;> push_cast <;> ring
      simp_rw [hsplit, Finset.sum_add_distrib]; simp [add_comm]
  have hsubst_sum : ∀ u : List (Fin d),
      ((substList (dbonacciSubst d hd) u).map ω).sum = lam * (u.map ω).sum := by
    intro u; induction u with
    | nil => simp
    | cons b u ih =>
      rw [substList_cons, List.map_append, List.sum_append, ih, hω_step b,
        List.map_cons, List.sum_cons, mul_add]
  intro k; rw [← hmap_sum]; induction k with
  | zero => simp [hω0]
  | succ k ih => rw [dbonacciIter_succ, hsubst_sum, ih, pow_succ']

private noncomputable def polyShift (p : Polynomial ℂ) (x : ℕ → ℂ) (k : ℕ) : ℂ :=
  p.sum fun i a ↦ a * x (k + i)

private lemma polyShift_add (p q : Polynomial ℂ) (x : ℕ → ℂ) (k : ℕ) :
    polyShift (p + q) x k = polyShift p x k + polyShift q x k := by
  simpa [polyShift] using Polynomial.sum_add_index p q (fun i a ↦ a * x (k + i))
    (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma polyShift_X_sub_C_mul (α : ℂ) (p : Polynomial ℂ) (x : ℕ → ℂ) (k : ℕ) :
    polyShift ((Polynomial.X - Polynomial.C α) * p) x k =
      polyShift p x (k + 1) - α * polyShift p x k := by
  have hM : ∀ n a m, polyShift (Polynomial.monomial n a) x m = a * x (m + n) := fun _ _ _ ↦ by
    simp [polyShift]
  have hC : ∀ q : Polynomial ℂ, polyShift (Polynomial.C α * q) x k = α * polyShift q x k := by
    intro q; induction q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [mul_add, polyShift_add, polyShift_add, ihp, ihq, mul_add]
    | monomial n a => rw [Polynomial.C_mul_monomial, hM, hM, mul_assoc]
  have hX : ∀ q : Polynomial ℂ, polyShift (Polynomial.X * q) x k = polyShift q x (k + 1) := by
    intro q; induction q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [mul_add, polyShift_add, polyShift_add, ihp, ihq]
    | monomial n a =>
      rw [show Polynomial.X * Polynomial.monomial n a = Polynomial.monomial (n + 1) a by
        rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial, one_mul,
          Nat.add_comm], hM, hM, Nat.add_assoc, Nat.add_comm 1 n]
  rw [sub_mul, ← hX, ← hC]
  refine eq_sub_of_add_eq ?_
  have hsum := (polyShift_add (Polynomial.X * p - Polynomial.C α * p) (Polynomial.C α * p) x k).symm
  rwa [sub_add_cancel] at hsum

private lemma polyShift_list_bound {ρ : ℝ} (hρ0 : 0 < ρ) :
    ∀ (rs : List ℂ) (p : Polynomial ℂ) (x : ℕ → ℂ), (∀ α ∈ rs, ‖α‖ < ρ) →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ,
        ‖polyShift ((rs.map fun α ↦ Polynomial.X - Polynomial.C α).prod * p) x k‖ ≤ C * ρ ^ k) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ k : ℕ, ‖polyShift p x k‖ ≤ C' * ρ ^ k
  | [], _, _, _, h => by simpa using h
  | α :: rs, p, x, hrs, h => by
    have hprod : ((α :: rs).map fun β ↦ Polynomial.X - Polynomial.C β).prod * p =
        (rs.map fun β ↦ Polynomial.X - Polynomial.C β).prod *
          ((Polynomial.X - Polynomial.C α) * p) := by
      simp only [List.map_cons, List.prod_cons]; ring
    rw [hprod] at h
    obtain ⟨C, _, hbd⟩ := polyShift_list_bound hρ0 rs ((Polynomial.X - Polynomial.C α) * p) x
      (fun β hβ ↦ hrs β (List.mem_cons_of_mem α hβ)) h
    have hdiff : 0 < ρ - ‖α‖ := sub_pos.mpr (hrs α List.mem_cons_self)
    let C' : ℝ := max ‖polyShift p x 0‖ (C / (ρ - ‖α‖))
    refine ⟨C', le_trans (norm_nonneg _) (le_max_left _ _), fun k ↦ ?_⟩
    induction k with
    | zero => simpa only [pow_zero, mul_one] using le_max_left ‖polyShift p x 0‖ (C / (ρ - ‖α‖))
    | succ k ih =>
      have hC_le : C ≤ C' * (ρ - ‖α‖) := (div_le_iff₀ hdiff).mp (le_max_right _ _)
      have hstep : ‖polyShift p x (k + 1) - α * polyShift p x k‖ ≤ C * ρ ^ k := by
        simpa only [polyShift_X_sub_C_mul] using hbd k
      calc ‖polyShift p x (k + 1)‖
          = ‖(polyShift p x (k + 1) - α * polyShift p x k) + α * polyShift p x k‖ := by ring_nf
        _ ≤ ‖polyShift p x (k + 1) - α * polyShift p x k‖ + ‖α‖ * ‖polyShift p x k‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
        _ ≤ C * ρ ^ k + ‖α‖ * (C' * ρ ^ k) :=
            add_le_add hstep (mul_le_mul_of_nonneg_left ih (norm_nonneg α))
        _ = (C + ‖α‖ * C') * ρ ^ k := by ring
        _ ≤ (C' * ρ) * ρ ^ k := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hρ0.le k)
        _ = C' * ρ ^ (k + 1) := by rw [pow_succ']; ring

private lemma exists_shift_geometric_bound_of_dbonacci_rec (d : ℕ) (hd : 2 ≤ d)
    {x : ℕ → ℂ} (hx : ∀ k : ℕ, x (k + d) = ∑ r ∈ Finset.range d, x (k + r)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, ‖x (k + 1) - (dbonacciRoot d hd : ℂ) * x k‖ ≤ C * ρ ^ k := by
  let lam : ℝ := dbonacciRoot d hd
  let Pc : Polynomial ℂ := (dbonacciPoly d).map (algebraMap ℤ ℂ)
  have hPc_mon : Pc.Monic := (dbonacciPoly_monic d (by omega)).map _
  have hPc_splits : Pc.Splits := IsAlgClosed.splits Pc
  have hlam_mem : (lam : ℂ) ∈ Pc.roots := (Polynomial.mem_roots hPc_mon.ne_zero).mpr <| by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_dbonacciPoly]
    have h := aeval_dbonacciRoot d hd; rw [aeval_dbonacciPoly] at h; exact_mod_cast h
  have hlam_not_mem_erase : (lam : ℂ) ∉ Pc.roots.erase (lam : ℂ) := fun hmem ↦ by
    have h2 : 2 ≤ Pc.rootMultiplicity (lam : ℂ) := by
      rw [← Polynomial.count_roots]
      have hpos : 0 < (Pc.roots.erase (lam : ℂ)).count (lam : ℂ) := Multiset.count_pos.mpr hmem
      have hcnt : Pc.roots.count (lam : ℂ) = (Pc.roots.erase (lam : ℂ)).count (lam : ℂ) + 1 := by
        conv_lhs => rw [← Multiset.cons_erase hlam_mem, Multiset.count_cons_self]
      omega
    obtain ⟨Q, hQ⟩ := (pow_dvd_pow (Polynomial.X - Polynomial.C (lam : ℂ)) h2).trans
      (Polynomial.pow_rootMultiplicity_dvd Pc (lam : ℂ))
    have hder0 : Pc.derivative.eval (lam : ℂ) = 0 := by
      rw [hQ, sq, mul_assoc, Polynomial.derivative_mul]; simp
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap, aeval_complex_ofReal_int,
      Complex.ofReal_eq_zero] at hder0
    exact aeval_derivative_dbonacciPoly_ne_zero d hd hder0
  obtain ⟨rs, hrs⟩ := Quotient.exists_rep (Pc.roots.erase (lam : ℂ))
  have hrs_lt1 : ∀ α ∈ rs, ‖α‖ < 1 := fun α hα ↦ by
    have hme : α ∈ Pc.roots.erase (lam : ℂ) := by rwa [← hrs]
    have hroot : Polynomial.aeval α (dbonacciPoly d) = 0 := by
      have := (Polynomial.mem_roots hPc_mon.ne_zero).mp (Multiset.mem_of_mem_erase hme)
      rwa [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at this
    exact norm_lt_one_of_aeval_dbonacciPoly_eq_zero d hd hroot
      fun heq ↦ hlam_not_mem_erase (heq ▸ hme)
  have hρ_list : ∀ l : List ℂ, (∀ α ∈ l, ‖α‖ < 1) →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ α ∈ l, ‖α‖ < ρ := by
    intro l; induction l with
    | nil => intro _; exact ⟨1 / 2, by norm_num, by norm_num, fun _ h ↦ by simp at h⟩
    | cons a t ih =>
      intro hl
      obtain ⟨ρ₀, h0, h1, hlt⟩ := ih fun β hβ ↦ hl β (List.mem_cons_of_mem a hβ)
      have ha1 := hl a List.mem_cons_self
      refine ⟨(max ρ₀ ‖a‖ + 1) / 2, by linarith [le_max_left ρ₀ ‖a‖],
        by linarith [max_lt h1 ha1], fun β hβ ↦ ?_⟩
      rcases List.mem_cons.mp hβ with rfl | ht
      · linarith [le_max_right ρ₀ ‖β‖, max_lt h1 ha1]
      · linarith [hlt β ht, le_max_left ρ₀ ‖a‖, max_lt h1 ha1]
  obtain ⟨ρ, hρ0, hρ1, hrs_ltρ⟩ := hρ_list rs hrs_lt1
  have hPc_fac : (rs.map fun α ↦ Polynomial.X - Polynomial.C α).prod *
      (Polynomial.X - Polynomial.C (lam : ℂ)) = Pc := by
    have hprod := hPc_splits.eq_prod_roots_of_monic hPc_mon
    rw [← Multiset.cons_erase hlam_mem, Multiset.map_cons, Multiset.prod_cons, ← hrs] at hprod
    rw [mul_comm, ← Multiset.prod_coe, ← Multiset.map_coe]; exact hprod.symm
  have hpow : ∀ n m, polyShift (Polynomial.X ^ n) x m = x (m + n) := fun n m ↦ by
    rw [← Polynomial.monomial_one_right_eq_X_pow]; simp [polyShift]
  have hPc_shift : ∀ k : ℕ, polyShift Pc x k = 0 := fun k ↦ by
    have hPc_eq : Pc + ∑ r ∈ Finset.range d, Polynomial.X ^ r = Polynomial.X ^ d := by
      simp [Pc, dbonacciPoly_def, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_sum]
    have hsum_sh : ∀ s : Finset ℕ,
        polyShift (∑ r ∈ s, (Polynomial.X : Polynomial ℂ) ^ r) x k = ∑ r ∈ s, x (k + r) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [polyShift]
      | insert r s hr ih =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr, polyShift_add, hpow, ih]
    have hadd := congrArg (fun p ↦ polyShift p x k) hPc_eq
    rw [polyShift_add, hsum_sh, hpow, hx k] at hadd; linear_combination hadd
  obtain ⟨C, hC, hbd⟩ := polyShift_list_bound hρ0 rs (Polynomial.X - Polynomial.C (lam : ℂ)) x
    hrs_ltρ ⟨0, le_rfl, fun k ↦ by rw [hPc_fac, hPc_shift k, norm_zero, zero_mul]⟩
  refine ⟨ρ, hρ0, hρ1, C, hC, fun k ↦ ?_⟩
  have heq : polyShift (Polynomial.X - Polynomial.C (lam : ℂ)) x k =
      x (k + 1) - (lam : ℂ) * x k := by
    have h := polyShift_X_sub_C_mul (lam : ℂ) 1 x k; rw [mul_one] at h
    have h1 : ∀ m : ℕ, polyShift 1 x m = x m := fun m ↦ by simpa using hpow 0 m
    simpa [h1] using h
  simpa only [heq] using hbd k

private lemma tendsto_count_dbonacciIter_div_length (d : ℕ) (hd : 2 ≤ d) (j : Fin d) :
    Tendsto (fun k : ℕ ↦
      ((dbonacciIter d hd k).count j : ℝ) / ((dbonacciIter d hd k).length : ℝ))
      atTop (𝓝 (dbonacciRoot d hd ^ (-(j.1 + 1 : ℤ)))) := by
  let lam : ℝ := dbonacciRoot d hd
  have hlam1 : 1 < lam := one_lt_dbonacciRoot d hd; have hlam_pos : 0 < lam := by linarith
  have hex_lim : ∀ a : Fin d, ∃ μ : ℝ,
      Tendsto (fun k : ℕ ↦ ((dbonacciIter d hd k).count a : ℝ) / lam ^ k) atTop (𝓝 μ) := fun a ↦ by
    have hrec : ∀ k : ℕ, ((dbonacciIter d hd (k + d)).count a : ℂ) =
        ∑ r ∈ Finset.range d, ((dbonacciIter d hd (k + r)).count a : ℂ) := fun k ↦ by
      exact_mod_cast (show (dbonacciIter d hd (k + d)).count a =
          ∑ r ∈ Finset.range d, (dbonacciIter d hd (k + r)).count a by
        rw [dbonacciIter_add_d d hd k, List.count_flatMap, list_sum_map_range,
          ← Finset.sum_range_reflect (fun r ↦ (dbonacciIter d hd (k + r)).count a) d]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have := Finset.mem_range.mp hr
        change (dbonacciIter d hd (k + d - 1 - r)).count a =
          (dbonacciIter d hd (k + (d - 1 - r))).count a; congr 2; omega)
    obtain ⟨ρ, _, hρ1, C, _, hbd⟩ := exists_shift_geometric_bound_of_dbonacci_rec d hd
      (x := fun k ↦ ((dbonacciIter d hd k).count a : ℂ)) hrec
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (ρ / lam) (C / lam)
      (by rw [div_lt_one hlam_pos]; linarith) fun k ↦ ?_)
    rw [Real.dist_eq, abs_sub_comm,
      show ((dbonacciIter d hd (k + 1)).count a : ℝ) / lam ^ (k + 1) -
          ((dbonacciIter d hd k).count a : ℝ) / lam ^ k =
          (((dbonacciIter d hd (k + 1)).count a : ℝ) -
            lam * ((dbonacciIter d hd k).count a : ℝ)) / lam ^ (k + 1) by
        rw [pow_succ']; field_simp [hlam_pos.ne'],
      abs_div, abs_of_pos (pow_pos hlam_pos (k + 1))]
    have hreal_bd : |((dbonacciIter d hd (k + 1)).count a : ℝ) -
        lam * ((dbonacciIter d hd k).count a : ℝ)| ≤ C * ρ ^ k := by
      dsimp only [lam]
      have hcast : ‖((((dbonacciIter d hd (k + 1)).count a : ℝ) -
          dbonacciRoot d hd * ((dbonacciIter d hd k).count a : ℝ) : ℝ) : ℂ)‖ ≤ C * ρ ^ k := by
        convert hbd k using 2; push_cast; rfl
      rwa [Complex.norm_real, Real.norm_eq_abs] at hcast
    calc _ ≤ (C * ρ ^ k) / lam ^ (k + 1) := div_le_div_of_nonneg_right hreal_bd (by positivity)
      _ = (C / lam) * (ρ / lam) ^ k := by rw [div_pow, pow_succ']; ring
  choose μ hμ using hex_lim
  have hμ_step : ∀ a : Fin d, (ha : a.1 + 1 < d) → μ ⟨a.1 + 1, ha⟩ = lam⁻¹ * μ a := fun a ha ↦ by
    have hshift := (tendsto_add_atTop_iff_nat 1).mpr (hμ ⟨a.1 + 1, ha⟩)
    rw [show (fun k : ℕ ↦ ((dbonacciIter d hd (k + 1)).count ⟨a.1 + 1, ha⟩ : ℝ) / lam ^ (k + 1)) =
        fun k : ℕ ↦ lam⁻¹ * (((dbonacciIter d hd k).count a : ℝ) / lam ^ k) from funext fun k ↦ by
      rw [dbonacciIter_succ, count_substList_dbonacciSubst_succ d hd ha, pow_succ']
      field_simp [hlam_pos.ne']] at hshift
    exact tendsto_nhds_unique hshift ((hμ a).const_mul lam⁻¹)
  have hμ_pow : ∀ a : Fin d, μ a = lam ^ (-(a.1 : ℤ)) * μ ⟨0, by omega⟩ := fun ⟨i, hi⟩ ↦ by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hμ_step ⟨i, by omega⟩ hi, ih (by omega), ← mul_assoc]
      congr 1; rw [← zpow_neg_one, ← zpow_add₀ hlam_pos.ne']; congr 1; dsimp; omega
  have hμ0_ne : μ ⟨0, by omega⟩ ≠ 0 := fun h0 ↦ by
    have hμ_all0 : ∀ a : Fin d, μ a = 0 := fun a ↦ by rw [hμ_pow a, h0, mul_zero]
    let ω : Fin d → ℝ := fun a ↦ ∑ r ∈ Finset.range (d - a.1), lam ^ (-(r + 1 : ℤ))
    have hts : ∀ s : Finset (Fin d), Tendsto (fun k : ℕ ↦
        ∑ a ∈ s, ω a * (((dbonacciIter d hd k).count a : ℝ) / lam ^ k))
        atTop (𝓝 (∑ a ∈ s, ω a * μ a)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact ((hμ a).const_mul (ω a)).add ih
    have hsum_lim := hts Finset.univ
    rw [show (fun k : ℕ ↦ ∑ a : Fin d, ω a * (((dbonacciIter d hd k).count a : ℝ) / lam ^ k)) =
        fun _ ↦ 1 from funext fun k ↦ by
      rw [show ∑ a : Fin d, ω a * (((dbonacciIter d hd k).count a : ℝ) / lam ^ k) =
          (∑ a : Fin d, ω a * ((dbonacciIter d hd k).count a : ℝ)) / lam ^ k by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ ↦ by ring,
        dbonacciWeight_sum_iter d hd k, div_self (pow_ne_zero k hlam_pos.ne')]] at hsum_lim
    have h10 : (1 : ℝ) = ∑ a : Fin d, ω a * μ a := tendsto_nhds_unique tendsto_const_nhds hsum_lim
    simp [hμ_all0] at h10
  have hlen_lim : Tendsto (fun k : ℕ ↦ ((dbonacciIter d hd k).length : ℝ) / lam ^ k)
      atTop (𝓝 (lam * μ ⟨0, by omega⟩)) :=
    (((tendsto_add_atTop_iff_nat 1).mpr (hμ ⟨0, by omega⟩)).const_mul lam).congr fun k ↦ by
      rw [dbonacciIter_succ, count_substList_dbonacciSubst_zero d hd, pow_succ']
      field_simp [hlam_pos.ne']
  have hdiv := (hμ j).div hlen_lim (mul_ne_zero hlam_pos.ne' hμ0_ne)
  rw [show μ j / (lam * μ ⟨0, by omega⟩) = lam ^ (-(j.1 + 1 : ℤ)) by
    rw [hμ_pow j, show lam ^ (-(j.1 : ℤ)) * μ ⟨0, by omega⟩ / (lam * μ ⟨0, by omega⟩) =
        lam ^ (-(j.1 : ℤ)) * lam⁻¹ by field_simp [hlam_pos.ne', hμ0_ne],
      ← zpow_neg_one, ← zpow_add₀ hlam_pos.ne']; congr 1; omega] at hdiv
  refine hdiv.congr fun k ↦ ?_
  change (((dbonacciIter d hd k).count j : ℝ) / lam ^ k) /
      (((dbonacciIter d hd k).length : ℝ) / lam ^ k) = _
  rw [div_div_div_cancel_right₀ (pow_ne_zero k hlam_pos.ne')]

/-- Every letter `j : Fin d` has exact asymptotic frequency `λ^{-(j + 1)}` in `dbonacciWord d hd`.
-/
theorem hasLetterFreq_dbonacciWord (d : ℕ) (hd : 2 ≤ d) (j : Fin d) :
    HasLetterFreq (dbonacciWord d hd) j (dbonacciRoot d hd ^ (-(j.1 + 1 : ℤ))) := by
  let f : ℝ := dbonacciRoot d hd ^ (-(j.1 + 1 : ℤ)); let w := dbonacciWord d hd
  rw [hasLetterFreq_iff, Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_count_dbonacciIter_div_length d hd j) (ε / 2) (by linarith)
  let K : ℕ := K₀ + d; let τ : Fin d → List (Fin d) := dbonacciBlock d hd K
  have hτ_ne : ∀ b : Fin d, τ b ≠ [] := dbonacciBlock_ne_nil d hd K
  have hblock_bd : ∀ b : Fin d,
      (f - ε / 2) * ((τ b).length : ℝ) ≤ ((τ b).count j : ℝ) ∧
        ((τ b).count j : ℝ) ≤ (f + ε / 2) * ((τ b).length : ℝ) := fun b ↦ by
    have hbm : τ b = (List.range (d - b.1)).flatMap fun r ↦ dbonacciIter d hd (K - 1 - r) :=
      dbonacciBlock_eq_flatMap d hd (d - b.1) b rfl K (by omega)
    have hcnt : ((τ b).count j : ℝ) =
        ∑ r ∈ Finset.range (d - b.1), ((dbonacciIter d hd (K - 1 - r)).count j : ℝ) := by
      exact_mod_cast (by rw [hbm, List.count_flatMap, list_sum_map_range]; rfl :
        (τ b).count j = ∑ r ∈ Finset.range (d - b.1), (dbonacciIter d hd (K - 1 - r)).count j)
    have hlen : ((τ b).length : ℝ) =
        ∑ r ∈ Finset.range (d - b.1), ((dbonacciIter d hd (K - 1 - r)).length : ℝ) := by
      exact_mod_cast (by rw [hbm, List.length_flatMap, list_sum_map_range] :
        (τ b).length = ∑ r ∈ Finset.range (d - b.1), (dbonacciIter d hd (K - 1 - r)).length)
    rw [hcnt, hlen, Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ r ∈ Finset.range (d - b.1),
        (f - ε / 2) * ((dbonacciIter d hd (K - 1 - r)).length : ℝ) ≤
          ((dbonacciIter d hd (K - 1 - r)).count j : ℝ) ∧
        ((dbonacciIter d hd (K - 1 - r)).count j : ℝ) ≤
          (f + ε / 2) * ((dbonacciIter d hd (K - 1 - r)).length : ℝ) := fun r hr ↦ by
      have hr' := Finset.mem_range.mp hr
      have hdist := hK₀ (K - 1 - r) (by omega); rw [Real.dist_eq, abs_lt] at hdist
      have hpos : (0 : ℝ) < ((dbonacciIter d hd (K - 1 - r)).length : ℝ) :=
        Nat.cast_pos.mpr (by have := le_length_dbonacciIter d hd (K - 1 - r); omega)
      exact ⟨((lt_div_iff₀ hpos).mp (by dsimp only [f]; linarith)).le,
        ((div_lt_iff₀ hpos).mp (by dsimp only [f]; linarith)).le⟩
    exact ⟨Finset.sum_le_sum fun r hr ↦ (hterm r hr).1,
      Finset.sum_le_sum fun r hr ↦ (hterm r hr).2⟩
  have hsubst_bd : ∀ u : List (Fin d),
      (f - ε / 2) * ((substList τ u).length : ℝ) ≤ ((substList τ u).count j : ℝ) ∧
        ((substList τ u).count j : ℝ) ≤ (f + ε / 2) * ((substList τ u).length : ℝ) := fun u ↦ by
    induction u with
    | nil => simp
    | cons b u ih =>
      rw [substList_cons, List.length_append, List.count_append, Nat.cast_add, Nat.cast_add,
        mul_add, mul_add]
      exact ⟨add_le_add (hblock_bd b).1 ih.1, add_le_add (hblock_bd b).2 ih.2⟩
  let B : ℕ := Finset.univ.sup fun b : Fin d ↦ (τ b).length
  let M : ℝ := max (B : ℝ) (|f - ε / 2| * (B : ℝ))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * M / ε)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (by have := le_trans (le_max_right _ _) hN; omega)
  obtain ⟨m, hPm_le, hPm_lt⟩ := exists_strictMono_between
    (substPrefixLen_strictMono hτ_ne w) (substPrefixLen_zero τ w) N
  let P := substPrefixLen τ w m
  have hrem_le : N - P ≤ B := by
    have := substPrefixLen_succ τ w m
    have := Finset.le_sup (f := fun b : Fin d ↦ (τ b).length) (Finset.mem_univ (w m)); omega
  have hpref_split : prefixWord w N =
      substList τ (prefixWord w m) ++ InfiniteWord.infSlice w P (N - P) := by
    have h1 : prefixWord w N = prefixWord w P ++ InfiniteWord.infSlice w P (N - P) := by
      rw [prefixWord_def, prefixWord_def, ← Nat.add_sub_cancel' hPm_le, InfiniteWord.infSlice_add,
        Nat.zero_add, Nat.add_sub_cancel' hPm_le]
    have h2 : prefixWord w P = substList τ (prefixWord w m) := by
      have h := prefixWord_substInf τ hτ_ne w m
      rwa [substInf_dbonacciBlock_dbonacciWord d hd K] at h
    rwa [← h2]
  have hcnt_split : letterCountInPrefix w j N =
      (substList τ (prefixWord w m)).count j + (InfiniteWord.infSlice w P (N - P)).count j := by
    have hcl : ∀ l : List (Fin d),
        @List.count (Fin d) (@instBEqOfDecidableEq (Fin d) (Classical.decEq (Fin d))) j l =
          l.count j := fun l ↦ by simp only [List.count_eq_countP]; congr 1; funext x; simp
    rw [letterCountInPrefix_def, hcl, hpref_split, List.count_append]
  have hrem_cnt_le : (InfiniteWord.infSlice w P (N - P)).count j ≤ B :=
    (List.count_le_length).trans (by rw [InfiniteWord.length_infSlice]; exact hrem_le)
  obtain ⟨hlow, hhigh⟩ := hsubst_bd (prefixWord w m); rw [← substPrefixLen_def] at hlow hhigh
  have hM_lt : M < (ε / 2) * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN₀
      (by exact_mod_cast le_trans (le_max_left _ _) hN : (N₀ : ℝ) ≤ N)); linarith
  have hup : (letterCountInPrefix w j N : ℝ) / (N : ℝ) < f + ε := by
    rw [div_lt_iff₀ hN_pos]
    have h1 : (letterCountInPrefix w j N : ℝ) ≤
        ((substList τ (prefixWord w m)).count j : ℝ) + (B : ℝ) := by
      rw [hcnt_split, Nat.cast_add]; linarith [(by exact_mod_cast hrem_cnt_le :
        ((InfiniteWord.infSlice w P (N - P)).count j : ℝ) ≤ B)]
    have h2 : (f + ε / 2) * (P : ℝ) ≤ (f + ε / 2) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hPm_le)
        (by have : 0 ≤ f := zpow_nonneg (by linarith [one_lt_dbonacciRoot d hd]) _; linarith)
    dsimp only [P] at h2; linarith [le_max_left (B : ℝ) (|f - ε / 2| * (B : ℝ))]
  have hlo : f - ε < (letterCountInPrefix w j N : ℝ) / (N : ℝ) := by
    rw [lt_div_iff₀ hN_pos]
    have h1 : ((substList τ (prefixWord w m)).count j : ℝ) ≤ (letterCountInPrefix w j N : ℝ) := by
      rw [hcnt_split, Nat.cast_add]
      linarith [Nat.cast_nonneg (α := ℝ) ((InfiniteWord.infSlice w P (N - P)).count j)]
    have hremR : (0 : ℝ) ≤ (N : ℝ) - (P : ℝ) := by
      have hPN : (P : ℝ) ≤ (N : ℝ) := by exact_mod_cast hPm_le
      linarith
    have hremR_le : (N : ℝ) - (P : ℝ) ≤ (B : ℝ) := by
      rw [← Nat.cast_sub hPm_le]; exact_mod_cast hrem_le
    have h2 : (f - ε / 2) * ((N : ℝ) - (P : ℝ)) ≤ |f - ε / 2| * (B : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hremR).trans
        (mul_le_mul_of_nonneg_left hremR_le (abs_nonneg _))
    dsimp only [P] at h2; linarith [le_max_right (B : ℝ) (|f - ε / 2| * (B : ℝ))]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by dsimp only [f] at hlo; linarith, by dsimp only [f] at hup; linarith⟩

/-- Every letter of `Fin d` admits an asymptotic frequency in `dbonacciWord d hd`. -/
theorem hasLetterFreqs_dbonacciWord (d : ℕ) (hd : 2 ≤ d) : HasLetterFreqs (dbonacciWord d hd) :=
  hasLetterFreqs_iff.mpr fun j ↦ ⟨_, hasLetterFreq_dbonacciWord d hd j⟩

/-- The asymptotic frequency of `j : Fin d` in `dbonacciWord d hd` equals `λ^{-(j + 1)}`. -/
theorem letterFreq_dbonacciWord (d : ℕ) (hd : 2 ≤ d) (j : Fin d) :
    letterFreq (dbonacciWord d hd) j = dbonacciRoot d hd ^ (-(j.1 + 1 : ℤ)) :=
  (hasLetterFreq_dbonacciWord d hd j).letterFreq_eq

/-- The letter frequencies of `dbonacciWord d hd` are rationally independent. -/
theorem areRationallyIndependent_letterFreq_dbonacciWord (d : ℕ) (hd : 2 ≤ d) :
    AreRationallyIndependent (letterFreq (dbonacciWord d hd)) := by
  rw [show letterFreq (dbonacciWord d hd) =
      fun j : Fin d ↦ dbonacciRoot d hd ^ (-(j.1 + 1 : ℤ)) from
    funext (letterFreq_dbonacciWord d hd)]
  exact areRationallyIndependent_dbonacciRoot_zpow d hd

/-- `dbonacciWord d hd` is a `d`-ary infinite word (`p(1) = d`). -/
theorem isDAry_dbonacciWord (d : ℕ) (hd : 2 ≤ d) : IsDAry d (dbonacciWord d hd) := by
  simpa only [Fintype.card_fin] using
    isDAry_of_rationallyIndependent_letterFreq
      (hasLetterFreqs_dbonacciWord d hd)
      (areRationallyIndependent_letterFreq_dbonacciWord d hd)

end LetterFrequencies

/-! ### 6. Exact Complexity of `dbonacciWord` and Full Tijdeman's Theorem -/

section TijdemanFullTheorem

/-- Exact factor complexity of the `d`-bonacci word: `p(n) = (d - 1)n + 1` for every `n : ℕ`. -/
theorem oneSidedComplexity_dbonacciWord (d : ℕ) (hd : 2 ≤ d) (n : ℕ) :
    InfiniteWord.oneSidedComplexity (dbonacciWord d hd) n = (d - 1) * n + 1 :=
  le_antisymm (oneSidedComplexity_dbonacciWord_le d hd n)
    (tijdeman_complexity_lower_bound_fin
      (hasLetterFreqs_dbonacciWord d hd)
      (areRationallyIndependent_letterFreq_dbonacciWord d hd) n)

/-- **Theorem `th:Tijdeman` (existence / tightness half)** (L1310–1312): for every `d ≥ 1`, there
exists a `d`-ary infinite word `w : ℕ → Fin d` with rationally independent letter frequencies and
minimal factor complexity `p_w(n) = (d - 1)n + 1` for all `n ≥ 1`. -/
theorem exists_tijdeman_minimal_word (d : ℕ) (hd : 1 ≤ d) :
    ∃ w : ℕ → Fin d, IsDAry d w ∧ HasLetterFreqs w ∧ AreRationallyIndependent (letterFreq w) ∧
      ∀ n : ℕ, 1 ≤ n → InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1 := by
  rcases eq_or_lt_of_le hd with rfl | h2
  · exact ⟨constOneWord, isDAry_constOneWord, hasLetterFreqs_constOneWord,
      areRationallyIndependent_letterFreq_constOneWord,
      fun n _ ↦ by simpa using oneSidedComplexity_constOneWord n⟩
  · exact ⟨dbonacciWord d h2, isDAry_dbonacciWord d h2, hasLetterFreqs_dbonacciWord d h2,
      areRationallyIndependent_letterFreq_dbonacciWord d h2,
      fun n _ ↦ oneSidedComplexity_dbonacciWord d h2 n⟩

/-- **Theorem `th:Tijdeman`** (Tijdeman 1999, Ch. 2 §4, L1310–1312): for every `d ≥ 1`,
every `d`-ary word `w : ℕ → Fin d` with rationally independent letter frequencies satisfies
`p_w(n) ≥ (d - 1)n + 1` for all `n ≥ 1`, and this lower bound is sharp: there exists a `d`-ary
infinite word with rationally independent letter frequencies attaining `p_w(n) = (d - 1)n + 1`
for all `n ≥ 1`. -/
theorem tijdeman_theorem (d : ℕ) (hd : 1 ≤ d) :
    (∀ w : ℕ → Fin d, IsDAry d w → HasLetterFreqs w → AreRationallyIndependent (letterFreq w) →
      ∀ n : ℕ, 1 ≤ n → (d - 1) * n + 1 ≤ InfiniteWord.oneSidedComplexity w n) ∧
    (∃ w : ℕ → Fin d, IsDAry d w ∧ HasLetterFreqs w ∧ AreRationallyIndependent (letterFreq w) ∧
      ∀ n : ℕ, 1 ≤ n → InfiniteWord.oneSidedComplexity w n = (d - 1) * n + 1) :=
  ⟨fun _ _ hfreq hind n _ ↦ tijdeman_complexity_lower_bound_fin hfreq hind n,
    exists_tijdeman_minimal_word d hd⟩

end TijdemanFullTheorem

end Papers.arxiv_2603_07816
