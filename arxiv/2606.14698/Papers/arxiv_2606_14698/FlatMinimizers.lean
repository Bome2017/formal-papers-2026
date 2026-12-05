module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvan Arulandu, "Resolving the Edge of a
   Quantum Pyramid", arXiv:2606.14698 (v1), https://arxiv.org/abs/2606.14698. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.EqualVariables
public import Papers.arxiv_2606_14698.Defs
public import Papers.arxiv_2606_14698.FlatBranchBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Topology.Order.Compact

/-!
# Flat Regime Minimizer Reductions and Equal-Variables Application

This module formalizes Lemmas 3.1, 3.2, 3.4, 3.5, and 3.6 from Section 3 of `arXiv:2606.14698v1`
(*Resolving the Edge of a Quantum Pyramid* by Alvan Arulandu) under standard Lean axioms,
reducing global extremizers of `lpPow α` on `flatSphere d` to `pairDiffVec` or the `k₂ = 1`
block form.

## Main declarations

- `flat_le_half_bound`, `flat_le_half_eq_iff`: Lemma 3.1 and full equality characterization for
  $\alpha \in (0, 1/2]$.
- `Papers.arxiv_2606_14698.flat_dim_two_eq`, `flatAsymVec_isUpToPermNeg_pairDiffVec`:
  Lemma 3.2 for $d = 2$.
- `Papers.arxiv_2606_14698.flat_zero_coord_extremizer`: Lemma 3.4
  for global extremizers with a vanishing coordinate.
- `Papers.arxiv_2606_14698.flat_three_value_form`: Lemma 3.5 for
  three-value Lagrange root reduction.
- `flat_k2_eq_one`, `flat_k2_eq_one_of_no_zero`: Lemma 3.6 via Cîrtoaje's equal variables
  theorem for all $d \ge 2$ (and its
  strictly positive-entry refinement for $d \ge 3$).

## Source correspondence

- `flat.tex`: lines 8–162.

## Formalization Notes

None (see `README.md#formalization-notes` and `FlatEqualVariables.lean` for `\label{thm:eqv}`
and `\label{thm:eqv-unique}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2606_14698

open Filter Real Set
open scoped Topology

/-! ### Part 1: Preliminary Regimes (`\label{lemma:alpha<=1/2}` and `\label{lemma:d<=2}`) -/

private lemma sum_sq_of_norm_eq_one_flat {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∑ j : Fin d, (x.ofLp j) ^ 2 = 1 := by
  rw [← one_pow 2, ← hx, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma sum_sq_eq_sq_sum_iff_atMostOne_pos {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 ↔
      ∀ i ∈ s, ∀ j ∈ s, f i ≠ 0 → f j ≠ 0 → i = j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs_nn : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hs_nn
    have hle := sum_sq_le_sq_sum_of_nonneg s hs_nn
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    constructor
    · intro heq
      have hprod0 : f a * ∑ i ∈ s, f i = 0 := by nlinarith
      have hsq_eq : ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 := by nlinarith
      have hrest := (ih hs_nn).1 hsq_eq
      intro i hi j hj hfi hfj
      rcases Finset.mem_insert.1 hi with rfl | his <;>
        rcases Finset.mem_insert.1 hj with rfl | hjs
      · rfl
      · exfalso
        have hpos : 0 < ∑ k ∈ s, f k :=
          Finset.sum_pos' (fun k hk ↦ hs_nn k hk)
            ⟨j, hjs, lt_of_le_of_ne (hs_nn j hjs) hfj.symm⟩
        rcases mul_eq_zero.1 hprod0 with ha0' | hs0'
        · exact hfi ha0'
        · linarith
      · exfalso
        have hpos : 0 < ∑ k ∈ s, f k :=
          Finset.sum_pos' (fun k hk ↦ hs_nn k hk)
            ⟨i, his, lt_of_le_of_ne (hs_nn i his) hfi.symm⟩
        rcases mul_eq_zero.1 hprod0 with ha0' | hs0'
        · exact hfj ha0'
        · linarith
      · exact hrest i his j hjs hfi hfj
    · intro huniq
      have hsq_eq : ∑ i ∈ s, f i ^ 2 = (∑ i ∈ s, f i) ^ 2 :=
        (ih hs_nn).2 fun i his j hjs ↦
          huniq i (Finset.mem_insert_of_mem his) j (Finset.mem_insert_of_mem hjs)
      by_cases hfa : f a = 0
      · simp [hfa, hsq_eq]
      · have hs_zero : ∑ i ∈ s, f i = 0 :=
          Finset.sum_eq_zero fun i his ↦ by
            by_contra hfi
            exact ha (huniq i (Finset.mem_insert_of_mem his) a
              (Finset.mem_insert_self a s) hfi hfa ▸ his)
        rw [hs_zero] at hsq_eq ⊢
        linarith

private lemma isUpToPermNeg_pairDiff_of_single_pos_neg {d : ℕ} (hd : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} {iPos iNeg : Fin d} (hne : iPos ≠ iNeg)
    (hpos : x.ofLp iPos = (Real.sqrt 2)⁻¹) (hneg : x.ofLp iNeg = -(Real.sqrt 2)⁻¹)
    (hzero : ∀ j : Fin d, j ≠ iPos → j ≠ iNeg → x.ofLp j = 0) :
    IsUpToPermNeg x (pairDiffVec d hd) := by
  rw [isUpToPermNeg_iff]
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := fun h ↦ by
    have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
  let σ : Equiv.Perm (Fin d) := Equiv.swap iPos i0
  let ρ : Equiv.Perm (Fin d) := σ.trans (Equiv.swap (σ iNeg) i1)
  have hσ_pos : σ iPos = i0 := Equiv.swap_apply_left iPos i0
  have hσ_neg_ne : σ iNeg ≠ i0 := fun h ↦ hne (σ.injective (h.trans hσ_pos.symm)).symm
  have hρ_pos : ρ iPos = i0 := by
    change Equiv.swap (σ iNeg) i1 (σ iPos) = i0
    rw [hσ_pos]
    exact Equiv.swap_apply_of_ne_of_ne hσ_neg_ne.symm h01
  have hρ_neg : ρ iNeg = i1 := Equiv.swap_apply_left (σ iNeg) i1
  refine ⟨ρ, 1, Or.inl rfl, fun j ↦ ?_⟩
  rw [one_mul, pairDiffVec_apply]
  have hj0 : (ρ j).1 = 0 ↔ j = iPos := by
    refine ⟨fun h ↦ ρ.injective (Fin.ext ?_), fun h ↦ by rw [h, hρ_pos]⟩
    simpa [hρ_pos, i0] using h
  have hj1 : (ρ j).1 = 1 ↔ j = iNeg := by
    refine ⟨fun h ↦ ρ.injective (Fin.ext ?_), fun h ↦ by rw [h, hρ_neg]⟩
    simpa [hρ_neg, i1] using h
  by_cases hp : j = iPos
  · have h0' : (ρ j).1 = 0 := hj0.2 hp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0' h), hp, hpos]
  · have h0' : (ρ j).1 ≠ 0 := mt hj0.1 hp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0')]
    by_cases hn : j = iNeg
    · have h1' : (ρ j).1 = 1 := hj1.2 hn
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1' h), hn, hneg]
    · have h1' : (ρ j).1 ≠ 1 := mt hj1.1 hn
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1'), hzero j hp hn]

private lemma two_rpow_one_sub (α : ℝ) : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
  nth_rw 2 [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add zero_lt_two, sub_eq_add_neg]

private lemma flat_le_half_partition {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) :
    let P := Finset.univ.filter fun j : Fin d ↦ 0 ≤ x.ofLp j
    let N := Finset.univ.filter fun j : Fin d ↦ x.ofLp j < 0
    let s : ℝ := ∑ j ∈ P, x.ofLp j
    s = (∑ j ∈ N, (-x.ofLp j)) ∧
      s ^ (2 * α) ≤ (∑ j ∈ P, (x.ofLp j) ^ (2 * α)) ∧
      s ^ (2 * α) ≤ (∑ j ∈ N, (-x.ofLp j) ^ (2 * α)) ∧
      lpPow α x = (∑ j ∈ P, (x.ofLp j) ^ (2 * α)) + (∑ j ∈ N, (-x.ofLp j) ^ (2 * α)) ∧
      1 = (∑ j ∈ P, (x.ofLp j) ^ 2) + (∑ j ∈ N, (-x.ofLp j) ^ 2) ∧
      (∑ j ∈ P, (x.ofLp j) ^ 2) ≤ s ^ 2 ∧
      (∑ j ∈ N, (-x.ofLp j) ^ 2) ≤ s ^ 2 ∧
      2 ^ (1 - α) ≤ 2 * s ^ (2 * α) ∧
      0 < s := by
  classical
  rw [mem_flatSphere_iff] at hx
  obtain ⟨hx_norm, hx_sum⟩ := hx
  let P : Finset (Fin d) := Finset.univ.filter fun j ↦ 0 ≤ x.ofLp j
  let N : Finset (Fin d) := Finset.univ.filter fun j ↦ x.ofLp j < 0
  let s : ℝ := ∑ j ∈ P, x.ofLp j
  have hpart : Disjoint P N ∧ P ∪ N = Finset.univ := by
    refine ⟨Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ not_lt.2 h1 h2, ?_⟩
    ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ ↦ trivial, fun _ ↦ le_or_gt 0 (x.ofLp j)⟩
  have hs_eq : s = ∑ j ∈ N, (-x.ofLp j) := by
    have hsum0 : ∑ j : Fin d, x.ofLp j = 0 := by rwa [← realCoordSum_eq]
    rw [← hpart.2, Finset.sum_union hpart.1] at hsum0
    simp only [Finset.sum_neg_distrib]; linarith
  have hP_nn : ∀ j ∈ P, 0 ≤ x.ofLp j := fun j hj ↦ (Finset.mem_filter.1 hj).2
  have hN_nn : ∀ j ∈ N, 0 ≤ -x.ofLp j := fun j hj ↦ neg_nonneg.2 (Finset.mem_filter.1 hj).2.le
  have hP_pow : s ^ (2 * α) ≤ ∑ j ∈ P, (x.ofLp j) ^ (2 * α) :=
    rpow_sum_le_sum_rpow P (by linarith) (by linarith) hP_nn
  have hN_pow : s ^ (2 * α) ≤ ∑ j ∈ N, (-x.ofLp j) ^ (2 * α) := by
    rw [hs_eq]; exact rpow_sum_le_sum_rpow N (by linarith) (by linarith) hN_nn
  have hlp : lpPow α x = (∑ j ∈ P, (x.ofLp j) ^ (2 * α)) + ∑ j ∈ N, (-x.ofLp j) ^ (2 * α) := by
    rw [lpPow_eq, ← hpart.2, Finset.sum_union hpart.1]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [abs_of_nonneg (hP_nn j hj)]
    · exact Finset.sum_congr rfl fun j hj ↦ by rw [abs_of_neg (Finset.mem_filter.1 hj).2]
  have hsq1 : 1 = (∑ j ∈ P, (x.ofLp j) ^ 2) + ∑ j ∈ N, (-x.ofLp j) ^ 2 := by
    have h1 := sum_sq_of_norm_eq_one_flat hx_norm
    rw [← hpart.2, Finset.sum_union hpart.1] at h1
    rw [← h1]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hP_sq : ∑ j ∈ P, (x.ofLp j) ^ 2 ≤ s ^ 2 := sum_sq_le_sq_sum_of_nonneg P hP_nn
  have hN_sq : ∑ j ∈ N, (-x.ofLp j) ^ 2 ≤ s ^ 2 := by
    rw [hs_eq]; exact sum_sq_le_sq_sum_of_nonneg N hN_nn
  have hs2 : 1 / 2 ≤ s ^ 2 := by linarith
  have hs_nn : 0 ≤ s := Finset.sum_nonneg hP_nn
  have hs_pos : 0 < s := by
    by_contra h0; have : s = 0 := le_antisymm (not_lt.1 h0) hs_nn
    rw [this] at hs2; norm_num at hs2
  have hpow_ge : 2 ^ (1 - α) ≤ 2 * s ^ (2 * α) := by
    have h1 : (1 / 2 : ℝ) ^ α ≤ (s ^ 2) ^ α := Real.rpow_le_rpow (by norm_num) hs2 hα0.le
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_nn, show (2 : ℕ) * α = 2 * α by norm_num,
      one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at h1
    linarith [two_rpow_one_sub α]
  exact ⟨hs_eq, hP_pow, hN_pow, hlp, hsq1, hP_sq, hN_sq, hpow_ge, hs_pos⟩

/-- Lemma 3.1 (`\label{lemma:alpha<=1/2}`, `flat.tex:8-23`): for `0 < α ≤ 1/2` and
`x ∈ flatSphere d`, `2 ^ (1 - α) ≤ lpPow α x`. -/
theorem flat_le_half_bound {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) :
    2 ^ (1 - α) ≤ lpPow α x := by
  obtain ⟨_, hP_pow, hN_pow, hlp, _, _, _, hpow_ge, _⟩ := flat_le_half_partition hα0 hα hx
  linarith

/-- Equality characterization in Lemma 3.1: for `0 < α ≤ 1/2` and
`2 ≤ d`, `lpPow α x = 2 ^ (1 - α)` holds iff `IsUpToPermNeg x (pairDiffVec d hd)`. -/
theorem flat_le_half_eq_iff {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 2) {d : ℕ} (hd : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) :
    lpPow α x = 2 ^ (1 - α) ↔ IsUpToPermNeg x (pairDiffVec d hd) := by
  constructor
  · intro heq
    obtain ⟨hs_eq, hP_pow, hN_pow, hlp, hsq1, hP_sq, hN_sq, hpow_ge, hs_pos⟩ :=
      flat_le_half_partition hα0 hα hx
    let P : Finset (Fin d) := Finset.univ.filter fun j ↦ 0 ≤ x.ofLp j
    let N : Finset (Fin d) := Finset.univ.filter fun j ↦ x.ofLp j < 0
    let s : ℝ := ∑ j ∈ P, x.ofLp j
    change s = ∑ j ∈ N, (-x.ofLp j) at hs_eq
    have hP_nn : ∀ j ∈ P, 0 ≤ x.ofLp j := fun j hj ↦ (Finset.mem_filter.1 hj).2
    have hN_nn : ∀ j ∈ N, 0 ≤ -x.ofLp j := fun j hj ↦ neg_nonneg.2 (Finset.mem_filter.1 hj).2.le
    have hs2_eq : s ^ 2 = 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ α = (s ^ 2) ^ α := by
        have hle1 : (s ^ 2) ^ α ≤ (1 / 2 : ℝ) ^ α := by
          rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
          push_cast; linarith [two_rpow_one_sub α]
        have hle2 : (1 / 2 : ℝ) ^ α ≤ (s ^ 2) ^ α :=
          Real.rpow_le_rpow (by norm_num) (by linarith) hα0.le
        exact le_antisymm hle2 hle1
      exact ((Real.strictMonoOn_rpow_Ici_of_exponent_pos hα0).injOn
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (sq_nonneg s) h1).symm
    have hP_sq_eq : ∑ j ∈ P, (x.ofLp j) ^ 2 = s ^ 2 := by linarith
    have hN_sq_eq : ∑ j ∈ N, (-x.ofLp j) ^ 2 = s ^ 2 := by linarith
    have hP_uniq := (sum_sq_eq_sq_sum_iff_atMostOne_pos P hP_nn).1 hP_sq_eq
    have hN_uniq := (sum_sq_eq_sq_sum_iff_atMostOne_pos N hN_nn).1 (hs_eq ▸ hN_sq_eq)
    have hex_P : ∃ iPos ∈ P, x.ofLp iPos ≠ 0 := by
      by_contra h0; push Not at h0
      have : s = 0 := Finset.sum_eq_zero h0
      linarith
    have hex_N : ∃ iNeg ∈ N, -x.ofLp iNeg ≠ 0 := by
      by_contra h0; push Not at h0
      have : s = 0 := hs_eq.trans (Finset.sum_eq_zero h0)
      linarith
    obtain ⟨iPos, hiPosP, hiPos0⟩ := hex_P
    obtain ⟨iNeg, hiNegN, hiNeg0⟩ := hex_N
    have hne : iPos ≠ iNeg := fun h ↦ by
      have h1 := (Finset.mem_filter.1 hiPosP).2
      have h2 := (Finset.mem_filter.1 (h ▸ hiNegN)).2
      linarith
    have hP_zero : ∀ j ∈ P, j ≠ iPos → x.ofLp j = 0 := fun j hj hji ↦ by
      by_contra hfj; exact hji (hP_uniq j hj iPos hiPosP hfj hiPos0)
    have hN_zero : ∀ j ∈ N, j ≠ iNeg → -x.ofLp j = 0 := fun j hj hji ↦ by
      by_contra hfj; exact hji (hN_uniq j hj iNeg hiNegN hfj hiNeg0)
    have hs_eq_sqrt : s = (Real.sqrt 2)⁻¹ := by
      have hsq : s ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt zero_le_two, ← one_div]; exact hs2_eq
      nlinarith [inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)]
    have hiPos_eq : x.ofLp iPos = (Real.sqrt 2)⁻¹ := by
      have hs_single : s = x.ofLp iPos :=
        Finset.sum_eq_single iPos (fun j hj hji ↦ hP_zero j hj hji)
          (fun h ↦ False.elim (h hiPosP))
      linarith
    have hiNeg_eq : x.ofLp iNeg = -(Real.sqrt 2)⁻¹ := by
      have hs_single : ∑ j ∈ N, (-x.ofLp j) = -x.ofLp iNeg :=
        Finset.sum_eq_single iNeg (fun j hj hji ↦ hN_zero j hj hji)
          (fun h ↦ False.elim (h hiNegN))
      linarith
    refine isUpToPermNeg_pairDiff_of_single_pos_neg hd hne hiPos_eq hiNeg_eq fun j hj1 hj2 ↦ ?_
    rcases le_or_gt 0 (x.ofLp j) with hjP | hjN
    · exact hP_zero j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjP⟩) hj1
    · exact neg_eq_zero.1 (hN_zero j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hjN⟩) hj2)
  · intro hperm
    rw [hperm.lpPow_eq α, lpPow_pairDiffVec (by linarith) d hd]

/-! ### Part 2: Two-Dimensional Base Case -/

/-- For `d = 2`, the canonical asymmetric vector `flatAsymVec 2` agrees with `pairDiffVec 2` up
to permutation and negation. -/
theorem flatAsymVec_isUpToPermNeg_pairDiffVec :
    IsUpToPermNeg (flatAsymVec 2 (by omega)) (pairDiffVec 2 (by omega)) := by
  rw [isUpToPermNeg_iff]
  refine ⟨Equiv.refl _, 1, Or.inl rfl, fun j ↦ ?_⟩
  rw [one_mul, Equiv.refl_apply, flatAsymVec_apply, pairDiffVec_apply]
  fin_cases j
  · simp only [↓reduceIte, Nat.cast_ofNat]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, one_div, Real.sqrt_inv]
  · simp only [Nat.cast_ofNat]; norm_num

/-- Lemma 3.2 (`\label{lemma:d<=2}`, `flat.tex:36-42`): for `d = 2` and any `α ≠ 0`, every
`x ∈ flatSphere 2` satisfies `IsUpToPermNeg x (pairDiffVec 2 _)` and `lpPow α x = 2 ^ (1 - α)`. -/
theorem flat_dim_two_eq {α : ℝ} (hα : α ≠ 0) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ flatSphere 2) :
    IsUpToPermNeg x (pairDiffVec 2 (by omega)) ∧ lpPow α x = 2 ^ (1 - α) := by
  rw [mem_flatSphere_iff] at hx
  obtain ⟨hx_norm, hx_sum⟩ := hx
  have h01 : x.ofLp 0 + x.ofLp 1 = 0 := by
    simpa [Fin.sum_univ_two] using (realCoordSum_eq x).symm.trans hx_sum
  have hsq : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 = 1 := by
    simpa [Fin.sum_univ_two] using sum_sq_of_norm_eq_one_flat hx_norm
  have hx1 : x.ofLp 1 = -x.ofLp 0 := by linarith
  have hx0sq : (x.ofLp 0) ^ 2 = 1 / 2 := by rw [hx1, neg_sq] at hsq; linarith
  have hsq2 : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt zero_le_two]; ring
  have hperm : IsUpToPermNeg x (pairDiffVec 2 (by omega)) := by
    rw [isUpToPermNeg_iff]
    rcases eq_or_eq_neg_of_sq_eq_sq (x.ofLp 0) (Real.sqrt 2)⁻¹ (hx0sq.trans hsq2.symm) with
      hpos | hneg
    · refine ⟨Equiv.refl _, 1, Or.inl rfl, fun j ↦ ?_⟩
      fin_cases j <;> simp [pairDiffVec_apply, hpos, hx1]
    · refine ⟨Equiv.refl _, -1, Or.inr rfl, fun j ↦ ?_⟩
      fin_cases j <;> simp [pairDiffVec_apply, hneg, hx1]
  exact ⟨hperm, (hperm.lpPow_eq α).trans (lpPow_pairDiffVec hα 2 (by omega))⟩

/-! ### Part 3: Zero-Coordinate Extremizers and Three-Value Reduction (`3.4` and `3.5`) -/

private lemma flatLagrange_root_cases {α l₁ l₂ t : ℝ} (_hα : 1 / 2 < α) (ht0 : t ≠ 0) :
    2 * α * t * |t| ^ (2 * (α - 1)) - 2 * l₂ * t - l₁ = 0 ↔
      (0 < t ∧ 2 * α * t ^ (2 * α - 1) - 2 * l₂ * t = l₁) ∨
        (t < 0 ∧ 2 * α * (-t) ^ (2 * α - 1) - 2 * l₂ * (-t) = -l₁) := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have ht_pos : 0 < -t := neg_pos.2 hneg
    have hpow : t * |t| ^ (2 * (α - 1)) = -((-t) ^ (2 * α - 1)) := by
      rw [abs_of_neg hneg, show (-t) ^ (2 * α - 1) = (-t) * (-t) ^ (2 * (α - 1)) by
        nth_rw 2 [← Real.rpow_one (-t)]
        rw [← Real.rpow_add ht_pos]; congr 1; ring]
      ring
    simp only [hneg, hneg.not_gt, false_and, true_and, false_or]
    constructor <;> intro h
    · linear_combination -h + 2 * α * hpow
    · linear_combination -h + 2 * α * hpow
  · exact absurd rfl ht0
  · have hpow : t * |t| ^ (2 * (α - 1)) = t ^ (2 * α - 1) := by
      rw [abs_of_pos hpos]
      nth_rw 1 [← Real.rpow_one t]
      rw [← Real.rpow_add hpos]; congr 1; ring
    simp only [hpos, not_lt_of_gt hpos, true_and, false_and, or_false]
    constructor <;> intro h
    · linear_combination h - 2 * α * hpow
    · linear_combination h + 2 * α * hpow

private lemma atMostOne_root_pos_branch_le_zero {α l₂ c : ℝ} (hα : 1 / 2 < α) (hl₂ : l₂ ≤ 0) :
    ∀ t₁ ∈ Ioi (0 : ℝ), ∀ t₂ ∈ Ioi (0 : ℝ),
      2 * α * t₁ ^ (2 * α - 1) - 2 * l₂ * t₁ = c →
      2 * α * t₂ ^ (2 * α - 1) - 2 * l₂ * t₂ = c → t₁ = t₂ := by
  let g : ℝ → ℝ := fun t ↦ 2 * α * t ^ (2 * α - 1) - 2 * l₂ * t
  have hmono : StrictMonoOn g (Ioi 0) := fun x hx y hy hxy ↦ by
    have hp : x ^ (2 * α - 1) < y ^ (2 * α - 1) := Real.rpow_lt_rpow hx.out.le hxy (by linarith)
    dsimp [g]; nlinarith
  intro t₁ ht₁ t₂ ht₂ h1 h2
  exact hmono.injOn ht₁ ht₂ (h1.trans h2.symm)

private lemma pos_branch_atMostTwo_roots {α l₂ c : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1)
    (hl₂ : 0 < l₂) :
    ∃ a > 0, ∃ b > 0, ∀ t ∈ Ioi (0 : ℝ),
      2 * α * t ^ (2 * α - 1) - 2 * l₂ * t = c → t = a ∨ t = b := by
  let g : ℝ → ℝ := fun t ↦ 2 * α * t ^ (2 * α - 1) - 2 * l₂ * t
  let t₀ : ℝ := (l₂ / (α * (2 * α - 1))) ^ (1 / (2 * α - 2))
  have h2α2 : 2 * α - 2 ≠ 0 := by intro h; exact hα1 (by linarith)
  have ht₀_pos : 0 < t₀ :=
    Real.rpow_pos_of_pos (div_pos hl₂ (mul_pos (by linarith) (by linarith))) _
  have ht₀_pow : t₀ ^ (2 * α - 2) = l₂ / (α * (2 * α - 1)) := by
    dsimp [t₀]
    rw [← Real.rpow_mul (div_nonneg hl₂.le (mul_pos (by linarith) (by linarith)).le),
      one_div_mul_cancel h2α2, Real.rpow_one]
  have hderiv : ∀ t : ℝ, 0 < t →
      HasDerivAt g (2 * α * (2 * α - 1) * t ^ (2 * α - 2) - 2 * l₂) t := fun t ht ↦ by
    refine (((hasDerivAt_id' t).rpow_const (Or.inl ht.ne')).const_mul (2 * α)).sub
      ((hasDerivAt_id' t).const_mul (2 * l₂)) |>.congr_deriv ?_
    rw [show 2 * α - 1 - 1 = 2 * α - 2 by ring]; ring
  have hmul : 2 * α * (2 * α - 1) * (l₂ / (α * (2 * α - 1))) = 2 * l₂ := by
    field_simp [show α ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]
  have h2α_pos : 0 < 2 * α * (2 * α - 1) := mul_pos (by linarith) (by linarith)
  have inj_left : (Ioc 0 t₀).InjOn g := by
    rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
    · refine (strictMonoOn_of_hasDerivAt_pos (convex_Ioc 0 t₀) (fun t ht ↦ hderiv t ht.1)
        fun t ht ↦ ?_).injOn
      rw [interior_Ioc] at ht
      have hpow : t₀ ^ (2 * α - 2) < t ^ (2 * α - 2) :=
        Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith : 2 * α - 2 < 0)
          ht.1 ht₀_pos ht.2
      rw [ht₀_pow] at hpow; nlinarith
    · refine (strictAntiOn_of_hasDerivAt_neg (convex_Ioc 0 t₀) (fun t ht ↦ hderiv t ht.1)
        fun t ht ↦ ?_).injOn
      rw [interior_Ioc] at ht
      have hpow : t ^ (2 * α - 2) < t₀ ^ (2 * α - 2) :=
        Real.rpow_lt_rpow ht.1.le ht.2 (by linarith : 0 < 2 * α - 2)
      rw [ht₀_pow] at hpow; nlinarith
  have inj_right : (Ici t₀).InjOn g := by
    rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
    · refine (strictAntiOn_of_hasDerivAt_neg (convex_Ici t₀)
        (fun t ht ↦ hderiv t (ht₀_pos.trans_le ht)) fun t ht ↦ ?_).injOn
      rw [interior_Ici] at ht
      have hpow : t ^ (2 * α - 2) < t₀ ^ (2 * α - 2) :=
        Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith : 2 * α - 2 < 0)
          ht₀_pos (ht₀_pos.trans ht.out) ht.out
      rw [ht₀_pow] at hpow; nlinarith
    · refine (strictMonoOn_of_hasDerivAt_pos (convex_Ici t₀)
        (fun t ht ↦ hderiv t (ht₀_pos.trans_le ht)) fun t ht ↦ ?_).injOn
      rw [interior_Ici] at ht
      have hpow : t₀ ^ (2 * α - 2) < t ^ (2 * α - 2) :=
        Real.rpow_lt_rpow ht₀_pos.le ht.out (by linarith : 0 < 2 * α - 2)
      rw [ht₀_pow] at hpow; nlinarith
  by_cases hl : ∃ a ∈ Ioc 0 t₀, g a = c
  · obtain ⟨a, ha_mem, ha_eq⟩ := hl
    by_cases hr : ∃ b ∈ Ici t₀, g b = c
    · obtain ⟨b, hb_mem, hb_eq⟩ := hr
      refine ⟨a, ha_mem.1, b, ht₀_pos.trans_le hb_mem, fun t ht hgt ↦ ?_⟩
      rcases le_or_gt t t₀ with hle | hgt_t₀
      · exact Or.inl (inj_left ⟨ht, hle⟩ ha_mem (hgt.trans ha_eq.symm))
      · exact Or.inr (inj_right hgt_t₀.le hb_mem (hgt.trans hb_eq.symm))
    · push Not at hr
      refine ⟨a, ha_mem.1, a, ha_mem.1, fun t ht hgt ↦ Or.inl ?_⟩
      rcases le_or_gt t t₀ with hle | hgt_t₀
      · exact inj_left ⟨ht, hle⟩ ha_mem (hgt.trans ha_eq.symm)
      · exact absurd hgt (hr t hgt_t₀.le)
  · push Not at hl
    by_cases hr : ∃ b ∈ Ici t₀, g b = c
    · obtain ⟨b, hb_mem, hb_eq⟩ := hr
      refine ⟨b, ht₀_pos.trans_le hb_mem, b, ht₀_pos.trans_le hb_mem, fun t ht hgt ↦ Or.inl ?_⟩
      rcases le_or_gt t t₀ with hle | hgt_t₀
      · exact absurd hgt (hl t ⟨ht, hle⟩)
      · exact inj_right hgt_t₀.le hb_mem (hgt.trans hb_eq.symm)
    · exact ⟨1, one_pos, 1, one_pos, fun t ht hgt ↦ Or.inl <| by
        rcases le_or_gt t t₀ with hle | hgt_t₀
        · exact absurd hgt (hl t ⟨ht, hle⟩)
        · exact absurd ⟨t, hgt_t₀.le, hgt⟩ hr⟩

private lemma pos_branch_atMostOne_of_opposite_sign {α l₂ c : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1)
    (hl₂ : 0 < l₂) (hsign : (α < 1 ∧ c ≤ 0) ∨ (1 < α ∧ 0 ≤ c)) :
    ∀ t₁ ∈ Ioi (0 : ℝ), ∀ t₂ ∈ Ioi (0 : ℝ),
      2 * α * t₁ ^ (2 * α - 1) - 2 * l₂ * t₁ = c →
      2 * α * t₂ ^ (2 * α - 1) - 2 * l₂ * t₂ = c → t₁ = t₂ := by
  let g : ℝ → ℝ := fun t ↦ 2 * α * t ^ (2 * α - 1) - 2 * l₂ * t
  let t₁_root : ℝ := (l₂ / α) ^ (1 / (2 * α - 2))
  have h2α2 : 2 * α - 2 ≠ 0 := by intro h; exact hα1 (by linarith)
  have ht₁_pos : 0 < t₁_root := Real.rpow_pos_of_pos (div_pos hl₂ (by linarith)) _
  have hg_factor : ∀ t : ℝ, 0 < t → g t = 2 * t * (α * t ^ (2 * α - 2) - l₂) := fun t ht ↦ by
    have hp : t ^ (2 * α - 1) = t * t ^ (2 * α - 2) := by
      nth_rw 2 [← Real.rpow_one t]
      rw [← Real.rpow_add ht]; congr 1; ring
    dsimp [g]; rw [hp]; ring
  have ht₁_pow : t₁_root ^ (2 * α - 2) = l₂ / α := by
    dsimp [t₁_root]; rw [← Real.rpow_mul (div_nonneg hl₂.le (by linarith)),
      one_div_mul_cancel h2α2, Real.rpow_one]
  let t₀ : ℝ := (l₂ / (α * (2 * α - 1))) ^ (1 / (2 * α - 2))
  have ht₀_pos : 0 < t₀ :=
    Real.rpow_pos_of_pos (div_pos hl₂ (mul_pos (by linarith) (by linarith))) _
  have ht₀_pow : t₀ ^ (2 * α - 2) = l₂ / (α * (2 * α - 1)) := by
    dsimp [t₀]
    rw [← Real.rpow_mul (div_nonneg hl₂.le (mul_pos (by linarith) (by linarith)).le),
      one_div_mul_cancel h2α2, Real.rpow_one]
  rcases hsign with ⟨hα_lt, hc_le⟩ | ⟨hα_gt, hc_ge⟩
  · have ht₀_lt : t₀ < t₁_root := by
      have hp : t₁_root ^ (2 * α - 2) < t₀ ^ (2 * α - 2) := by
        rw [ht₁_pow, ht₀_pow]
        exact div_lt_div_of_pos_left hl₂ (mul_pos (by linarith) (by linarith)) (by nlinarith)
      by_contra! hle
      have hmono := (Real.strictAntiOn_rpow_Ioi_of_exponent_neg
        (by linarith : 2 * α - 2 < 0)).antitoneOn ht₁_pos ht₀_pos hle
      exact absurd hp (not_lt.2 hmono)
    have hpos_left : ∀ t ∈ Ioo 0 t₁_root, 0 < g t := fun t ht ↦ by
      have hp : t₁_root ^ (2 * α - 2) < t ^ (2 * α - 2) :=
        Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith) ht.1 ht₁_pos ht.2
      rw [ht₁_pow] at hp
      rw [hg_factor t ht.1]
      exact mul_pos (mul_pos two_pos ht.1) (by
        have : l₂ < α * t ^ (2 * α - 2) := by
          calc l₂ = α * (l₂ / α) := by field_simp [show α ≠ 0 by linarith]
          _ < α * t ^ (2 * α - 2) := mul_lt_mul_of_pos_left hp (by linarith)
        linarith)
    have hanti_right : StrictAntiOn g (Ici t₁_root) := by
      refine strictAntiOn_of_hasDerivAt_neg
        (f' := fun t ↦ 2 * α * (2 * α - 1) * t ^ (2 * α - 2) - 2 * l₂)
        (convex_Ici t₁_root) (fun t ht ↦ ?_) fun t ht ↦ ?_
      · refine (((hasDerivAt_id' t).rpow_const (Or.inl (ht₁_pos.trans_le ht).ne')).const_mul
          (2 * α)).sub ((hasDerivAt_id' t).const_mul (2 * l₂)) |>.congr_deriv ?_
        rw [show 2 * α - 1 - 1 = 2 * α - 2 by ring]; ring
      · rw [interior_Ici] at ht
        have hp : t ^ (2 * α - 2) < t₀ ^ (2 * α - 2) :=
          Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith) ht₀_pos (ht₁_pos.trans ht.out)
            (ht₀_lt.trans ht.out)
        rw [ht₀_pow] at hp
        have hmul : 2 * α * (2 * α - 1) * (l₂ / (α * (2 * α - 1))) = 2 * l₂ := by
          field_simp [show α ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]
        nlinarith [mul_pos (by linarith : 0 < 2 * α) (by linarith : 0 < 2 * α - 1)]
    intro u hu v hv hgu hgv
    have hu_ge : t₁_root ≤ u := by
      by_contra! hlt
      linarith [hpos_left u ⟨hu, hlt⟩]
    have hv_ge : t₁_root ≤ v := by
      by_contra! hlt
      linarith [hpos_left v ⟨hv, hlt⟩]
    exact hanti_right.injOn hu_ge hv_ge (hgu.trans hgv.symm)
  · have ht₀_lt : t₀ < t₁_root := by
      have hp : t₀ ^ (2 * α - 2) < t₁_root ^ (2 * α - 2) := by
        rw [ht₀_pow, ht₁_pow]
        exact div_lt_div_of_pos_left hl₂ (by linarith) (by nlinarith)
      by_contra! hle
      exact absurd hp (not_lt.2 (Real.rpow_le_rpow ht₁_pos.le hle (by linarith)))
    have hneg_left : ∀ t ∈ Ioo 0 t₁_root, g t < 0 := fun t ht ↦ by
      have hp : t ^ (2 * α - 2) < t₁_root ^ (2 * α - 2) :=
        Real.rpow_lt_rpow ht.1.le ht.2 (by linarith)
      rw [ht₁_pow] at hp
      rw [hg_factor t ht.1]
      exact mul_neg_of_pos_of_neg (mul_pos two_pos ht.1) (by
        have : α * t ^ (2 * α - 2) < l₂ := by
          calc α * t ^ (2 * α - 2) < α * (l₂ / α) := mul_lt_mul_of_pos_left hp (by linarith)
          _ = l₂ := by field_simp [show α ≠ 0 by linarith]
        linarith)
    have hmono_right : StrictMonoOn g (Ici t₁_root) := by
      refine strictMonoOn_of_hasDerivAt_pos
        (f' := fun t ↦ 2 * α * (2 * α - 1) * t ^ (2 * α - 2) - 2 * l₂)
        (convex_Ici t₁_root) (fun t ht ↦ ?_) fun t ht ↦ ?_
      · refine (((hasDerivAt_id' t).rpow_const (Or.inl (ht₁_pos.trans_le ht).ne')).const_mul
          (2 * α)).sub ((hasDerivAt_id' t).const_mul (2 * l₂)) |>.congr_deriv ?_
        rw [show 2 * α - 1 - 1 = 2 * α - 2 by ring]; ring
      · rw [interior_Ici] at ht
        have hp : t₀ ^ (2 * α - 2) < t ^ (2 * α - 2) :=
          Real.rpow_lt_rpow ht₀_pos.le (ht₀_lt.trans ht.out) (by linarith)
        rw [ht₀_pow] at hp
        have hmul : 2 * α * (2 * α - 1) * (l₂ / (α * (2 * α - 1))) = 2 * l₂ := by
          field_simp [show α ≠ 0 by linarith, show 2 * α - 1 ≠ 0 by linarith]
        nlinarith [mul_pos (by linarith : 0 < 2 * α) (by linarith : 0 < 2 * α - 1)]
    intro u hu v hv hgu hgv
    have hu_ge : t₁_root ≤ u := by
      by_contra! hlt
      linarith [hneg_left u ⟨hu, hlt⟩]
    have hv_ge : t₁_root ≤ v := by
      by_contra! hlt
      linarith [hneg_left v ⟨hv, hlt⟩]
    exact hmono_right.injOn hu_ge hv_ge (hgu.trans hgv.symm)

/-- Lemma 3.4 (`\label{lemma:flat-zero}`, `flat.tex:63-76`): for `2 ≤ d`, `1/2 < α`, `α ≠ 1`,
any global extremizer `x ∈ flatSphere d` with a zero coordinate satisfies
`IsUpToPermNeg x (pairDiffVec d hd)` and `lpPow α x = 2 ^ (1 - α)`. -/
theorem flat_zero_coord_extremizer {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) {d : ℕ} (hd : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) (hzero : ∃ k : Fin d, x.ofLp k = 0)
    (hextr : (α < 1 ∧ ∀ y ∈ flatSphere d, lpPow α x ≤ lpPow α y) ∨
      (1 < α ∧ ∀ y ∈ flatSphere d, lpPow α y ≤ lpPow α x)) :
    IsUpToPermNeg x (pairDiffVec d hd) ∧ lpPow α x = 2 ^ (1 - α) := by
  have hx_mem := hx
  rw [mem_flatSphere_iff] at hx
  have hex_local : IsLocalExtrOn (lpPow α) (flatSphere d) x := by
    rcases hextr with ⟨_, hmin⟩ | ⟨_, hmax⟩
    · exact Or.inl (eventually_nhdsWithin_of_forall fun y hy ↦ hmin y hy)
    · exact Or.inr (eventually_nhdsWithin_of_forall fun y hy ↦ hmax y hy)
  obtain ⟨l₁, l₂, hgrad⟩ := flat_localExtr_lagrange hα hx_mem hex_local
  obtain ⟨k, hxk⟩ := hzero
  have hl₁ : l₁ = 0 := by
    have hk := hgrad k
    rw [flatLagrangeGrad_apply, hxk] at hk
    linarith
  have habs_eq : ∃ s : ℝ, 0 < s ∧ ∀ j : Fin d, x.ofLp j = 0 ∨ |x.ofLp j| = s := by
    have hpos_root : ∀ j : Fin d, x.ofLp j ≠ 0 → α * |x.ofLp j| ^ (2 * (α - 1)) = l₂ := by
      intro j hxj
      have hj := hgrad j
      rw [flatLagrangeGrad_apply, hl₁, sub_zero] at hj
      have hfactor : 2 * x.ofLp j * (α * |x.ofLp j| ^ (2 * (α - 1)) - l₂) = 0 := by linarith
      rcases mul_eq_zero.1 hfactor with h0 | h1
      · exact absurd (by linarith) hxj
      · linarith
    have hex_nz : ∃ j₀ : Fin d, x.ofLp j₀ ≠ 0 := by
      by_contra h0; push Not at h0
      have h1 := sum_sq_of_norm_eq_one_flat hx.1
      simp [h0] at h1
    obtain ⟨j₀, hj₀⟩ := hex_nz
    refine ⟨|x.ofLp j₀|, abs_pos.2 hj₀, fun j ↦ ?_⟩
    by_cases hxj : x.ofLp j = 0
    · exact Or.inl hxj
    · right
      have heq : |x.ofLp j| ^ (2 * (α - 1)) = |x.ofLp j₀| ^ (2 * (α - 1)) := by
        have hα0 : α ≠ 0 := by linarith
        exact mul_left_cancel₀ hα0 ((hpos_root j hxj).trans (hpos_root j₀ hj₀).symm)
      rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
      · exact (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (by linarith : 2 * (α - 1) < 0)).injOn
          (abs_pos.2 hxj) (abs_pos.2 hj₀) heq
      · exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos (by linarith : 0 < 2 * (α - 1))).injOn
          (abs_nonneg _) (abs_nonneg _) heq
  obtain ⟨s, hs_pos, hs_cases⟩ := habs_eq
  let P := Finset.univ.filter fun j : Fin d ↦ 0 < x.ofLp j
  let N := Finset.univ.filter fun j : Fin d ↦ x.ofLp j < 0
  have hP_val : ∀ j ∈ P, x.ofLp j = s := fun j hj ↦ by
    rcases hs_cases j with h0 | habs
    · linarith [(Finset.mem_filter.1 hj).2]
    · rwa [abs_of_pos (Finset.mem_filter.1 hj).2] at habs
  have hN_val : ∀ j ∈ N, x.ofLp j = -s := fun j hj ↦ by
    rcases hs_cases j with h0 | habs
    · linarith [(Finset.mem_filter.1 hj).2]
    · rw [abs_of_neg (Finset.mem_filter.1 hj).2] at habs; linarith
  have hS_eq : (P.card : ℝ) * s = (N.card : ℝ) * s := by
    have hsum0 := hx.2
    rw [realCoordSum_eq] at hsum0
    have hsplit : ∑ j : Fin d, x.ofLp j = (∑ j ∈ P, x.ofLp j) + (∑ j ∈ N, x.ofLp j) := by
      have hPN : P ∪ N = Finset.univ.filter fun j : Fin d ↦ x.ofLp j ≠ 0 := by
        ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h |>.symm⟩
      have hdisj : Disjoint P N := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1.not_gt h2
      rw [← Finset.sum_filter_ne_zero (f := fun j ↦ x.ofLp j), ← hPN, Finset.sum_union hdisj]
    rw [hsplit, Finset.sum_congr rfl hP_val, Finset.sum_congr rfl hN_val, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum0
    linarith
  have hr_eq : P.card = N.card := by
    exact_mod_cast mul_right_cancel₀ hs_pos.ne' hS_eq
  have hr_pos : 1 ≤ P.card := by
    by_contra h0
    have hP0 : P.card = 0 := by omega
    have hN0 : N.card = 0 := by omega
    have hP_empty : P = ∅ := Finset.card_eq_zero.1 hP0
    have hN_empty : N = ∅ := Finset.card_eq_zero.1 hN0
    have hall0 : ∀ j : Fin d, x.ofLp j = 0 := fun j ↦ by
      by_contra hnz
      rcases lt_or_gt_of_ne hnz with hn | hp
      · exact Finset.notMem_empty j (hN_empty ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hn⟩)
      · exact Finset.notMem_empty j (hP_empty ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, hp⟩)
    have h1 := sum_sq_of_norm_eq_one_flat hx.1
    simp [hall0] at h1
  have hnorm_sq : 2 * (P.card : ℝ) * s ^ 2 = 1 := by
    have h1 := sum_sq_of_norm_eq_one_flat hx.1
    have hPN : P ∪ N = Finset.univ.filter fun j : Fin d ↦ (x.ofLp j) ^ 2 ≠ 0 := by
      ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, sq_eq_zero_iff]
      exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ lt_or_gt_of_ne h |>.symm⟩
    have hdisj : Disjoint P N := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1.not_gt h2
    rw [← Finset.sum_filter_ne_zero (f := fun j ↦ (x.ofLp j) ^ 2), ← hPN,
      Finset.sum_union hdisj] at h1
    have hP_sq : ∑ j ∈ P, (x.ofLp j) ^ 2 = (P.card : ℝ) * s ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hP_val j hj], Finset.sum_const, nsmul_eq_mul]
    have hN_sq : ∑ j ∈ N, (x.ofLp j) ^ 2 = (N.card : ℝ) * s ^ 2 := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hN_val j hj, neg_sq], Finset.sum_const,
        nsmul_eq_mul]
    rw [hP_sq, hN_sq, hr_eq] at h1
    have hcast : (P.card : ℝ) = (N.card : ℝ) := congrArg Nat.cast hr_eq
    rw [← hcast] at h1
    linarith
  have hlp_eq : lpPow α x = (2 * (P.card : ℝ)) ^ (1 - α) := by
    have h2r_pos : 0 < 2 * (P.card : ℝ) := by positivity
    have hPN : P ∪ N = Finset.univ.filter fun j : Fin d ↦ |x.ofLp j| ^ (2 * α) ≠ 0 := by
      ext j; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _), abs_eq_zero]
      exact ⟨fun h h0 ↦ by rcases h with hp | hn <;> linarith [h0.1],
        fun h ↦ lt_or_gt_of_ne (fun hz ↦ h ⟨hz, by linarith⟩) |>.symm⟩
    have hdisj : Disjoint P N := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1.not_gt h2
    rw [lpPow_eq, ← Finset.sum_filter_ne_zero (f := fun j ↦ |x.ofLp j| ^ (2 * α)), ← hPN,
      Finset.sum_union hdisj]
    have hP_lp : ∑ j ∈ P, |x.ofLp j| ^ (2 * α) = (P.card : ℝ) * s ^ (2 * α) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hP_val j hj, abs_of_pos hs_pos],
        Finset.sum_const, nsmul_eq_mul]
    have hN_lp : ∑ j ∈ N, |x.ofLp j| ^ (2 * α) = (N.card : ℝ) * s ^ (2 * α) := by
      rw [Finset.sum_congr rfl fun j hj ↦ by rw [hN_val j hj, abs_neg, abs_of_pos hs_pos],
        Finset.sum_const, nsmul_eq_mul]
    have hs_pow : s ^ (2 * α) = (2 * (P.card : ℝ)) ^ (-α) := by
      have hs_sq : s ^ 2 = (2 * (P.card : ℝ))⁻¹ := by
        field_simp [h2r_pos.ne'] at hnorm_sq ⊢; linarith
      rw [Real.rpow_neg h2r_pos.le, ← Real.inv_rpow h2r_pos.le, ← hs_sq,
        ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      push_cast; rfl
    rw [hP_lp, hN_lp, hr_eq, show (N.card : ℝ) * s ^ (2 * α) + (N.card : ℝ) * s ^ (2 * α) =
      (2 * (N.card : ℝ)) * s ^ (2 * α) by ring, ← hr_eq, hs_pow]
    nth_rw 1 [← Real.rpow_one (2 * (P.card : ℝ))]
    rw [← Real.rpow_add h2r_pos, sub_eq_add_neg]
  have hr_eq_one : P.card = 1 := by
    by_contra hne1
    have hr2 : 2 ≤ P.card := by omega
    have h2r_gt : (2 : ℝ) < 2 * (P.card : ℝ) := by
      have : (2 : ℝ) ≤ P.card := by exact_mod_cast hr2
      linarith
    have hpair := lpPow_pairDiffVec (by linarith : α ≠ 0) d hd
    have hmem := pairDiffVec_mem_flatSphere d hd
    rcases hextr with ⟨hα_lt, hmin⟩ | ⟨hα_gt, hmax⟩
    · have hle := hmin _ hmem
      have hlt : (2 : ℝ) ^ (1 - α) < (2 * (P.card : ℝ)) ^ (1 - α) :=
        Real.rpow_lt_rpow zero_le_two h2r_gt (sub_pos.2 hα_lt)
      linarith
    · have hle := hmax _ hmem
      have hlt : (2 * (P.card : ℝ)) ^ (1 - α) < (2 : ℝ) ^ (1 - α) :=
        Real.rpow_lt_rpow_of_neg zero_lt_two h2r_gt (sub_neg.2 hα_gt)
      linarith
  have hN1 : N.card = 1 := by omega
  obtain ⟨iPos, hiPos⟩ := Finset.card_eq_one.1 hr_eq_one
  obtain ⟨iNeg, hiNeg⟩ := Finset.card_eq_one.1 hN1
  have hiPosP : iPos ∈ P := hiPos ▸ Finset.mem_singleton_self iPos
  have hiNegN : iNeg ∈ N := hiNeg ▸ Finset.mem_singleton_self iNeg
  have hne : iPos ≠ iNeg := fun h ↦ by
    have h1 := (Finset.mem_filter.1 hiPosP).2
    have h2 := (Finset.mem_filter.1 (h ▸ hiNegN)).2
    linarith
  have hs_eq_sqrt : s = (Real.sqrt 2)⁻¹ := by
    have hsq : s ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [inv_pow, Real.sq_sqrt zero_le_two]
      rw [hr_eq_one] at hnorm_sq; norm_num at hnorm_sq; linarith
    nlinarith [inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)]
  have hpos_val : x.ofLp iPos = (Real.sqrt 2)⁻¹ := (hP_val iPos hiPosP).trans hs_eq_sqrt
  have hneg_val : x.ofLp iNeg = -(Real.sqrt 2)⁻¹ := (hN_val iNeg hiNegN).trans (by rw [hs_eq_sqrt])
  have hzero_rest : ∀ j : Fin d, j ≠ iPos → j ≠ iNeg → x.ofLp j = 0 := fun j hj1 hj2 ↦ by
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hn | hp
    · have hmemN : j ∈ N := Finset.mem_filter.2 ⟨Finset.mem_univ j, hn⟩
      rw [hiNeg, Finset.mem_singleton] at hmemN
      exact hj2 hmemN
    · have hmemP : j ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ j, hp⟩
      rw [hiPos, Finset.mem_singleton] at hmemP
      exact hj1 hmemP
  have hperm := isUpToPermNeg_pairDiff_of_single_pos_neg hd hne hpos_val hneg_val hzero_rest
  exact ⟨hperm, (hperm.lpPow_eq α).trans (lpPow_pairDiffVec (by linarith) d hd)⟩

private lemma monotone_filter_lt_iff {d : ℕ} {v : Fin d → ℝ} (hm : Monotone v) (c : ℝ)
    (i : Fin d) :
    i.1 < (Finset.univ.filter fun j : Fin d ↦ v j < c).card ↔ v i < c := by
  classical
  let A := Finset.univ.filter fun j : Fin d ↦ v j < c
  constructor
  · intro hi
    by_contra! hge
    have hsub : A ⊆ Finset.Iio i := fun j hj ↦ by
      rw [Finset.mem_Iio, Fin.lt_def]
      by_contra! hle
      linarith [(Finset.mem_filter.1 hj).2, hm hle]
    have hle_card : A.card ≤ i.1 := by
      simpa only [Fin.card_Iio] using Finset.card_le_card hsub
    exact absurd hi (not_lt.mpr hle_card)
  · intro hi
    have hsub : Finset.Iic i ⊆ A := fun j hj ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ j, (hm (Finset.mem_Iic.1 hj)).trans_lt hi⟩
    have hle_card : i.1 + 1 ≤ A.card := by
      simpa only [Fin.card_Iic] using Finset.card_le_card hsub
    exact Nat.lt_of_succ_le hle_card

private lemma monotone_three_val_form {d : ℕ} (v : Fin d → ℝ) (hm : Monotone v)
    (s₀ s₁ s₂ : ℝ) (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s₂)
    (hne : ∀ j : Fin d, v j < 0 → v j = -s₀)
    (hnonneg : ∀ j : Fin d, 0 ≤ v j → v j = s₁ ∨ v j = s₂) :
    ∃ (k₀ k₁ k₂ : ℕ), k₀ + k₁ + k₂ = d ∧
      ∀ i : Fin d, v i = if i.1 < k₀ then -s₀ else if i.1 < k₀ + k₁ then s₁ else s₂ := by
  classical
  let A₀ := Finset.univ.filter fun j : Fin d ↦ v j < 0
  let A₁ := Finset.univ.filter fun j : Fin d ↦ 0 ≤ v j ∧ v j < s₂
  let A₂ := Finset.univ.filter fun j : Fin d ↦ s₂ ≤ v j
  have h01 : Disjoint A₀ A₁ := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1.not_ge h2.1
  have h02 : Disjoint A₀ A₂ :=
    Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ (h1.trans_le (hs₁.trans hs₁₂)).not_ge h2
  have h12 : Disjoint A₁ A₂ := Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h1.2.not_ge h2
  have h01_eq : A₀ ∪ A₁ = Finset.univ.filter fun j : Fin d ↦ v j < s₂ := by
    ext j; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun hlt ↦ hlt.trans_le (hs₁.trans hs₁₂)) (fun h2 ↦ h2.2),
      fun h ↦ (lt_or_ge (v j) 0).imp_right fun hnn ↦ ⟨hnn, h⟩⟩
  have hk_sum : A₀.card + A₁.card + A₂.card = d := by
    have huniv : A₀ ∪ A₁ ∪ A₂ = Finset.univ := by
      ext j; simp only [A₀, A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      rcases lt_or_ge (v j) 0 with hn | hnn
      · exact Or.inl (Or.inl hn)
      · rcases lt_or_ge (v j) s₂ with hlt | hge
        · exact Or.inl (Or.inr ⟨hnn, hlt⟩)
        · exact Or.inr hge
    have hcard := congr_arg Finset.card huniv
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨h02, h12⟩),
      Finset.card_union_of_disjoint h01, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨A₀.card, A₁.card, A₂.card, hk_sum, fun i ↦ ?_⟩
  by_cases hi0 : i.1 < A₀.card
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h)]
    exact hne i ((monotone_filter_lt_iff hm 0 i).1 hi0)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
    have hi_nn : 0 ≤ v i := not_lt.1 (fun h ↦ hi0 ((monotone_filter_lt_iff hm 0 i).2 h))
    have h01_card : A₀.card + A₁.card =
        (Finset.univ.filter fun j : Fin d ↦ v j < s₂).card := by
      rw [← Finset.card_union_of_disjoint h01, h01_eq]
    by_cases hi01 : i.1 < A₀.card + A₁.card
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi01 h)]
      rw [h01_card] at hi01
      exact (hnonneg i hi_nn).resolve_right ((monotone_filter_lt_iff hm s₂ i).1 hi01).ne
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi01)]
      rw [h01_card] at hi01
      have hi_ge : s₂ ≤ v i := not_lt.1 (fun h ↦ hi01 ((monotone_filter_lt_iff hm s₂ i).2 h))
      rcases hnonneg i hi_nn with h1 | h2
      · exact le_antisymm (h1 ▸ hs₁₂) hi_ge
      · exact h2

/-- Lemma 3.5 (`\label{lemma:3v-fam}`, `flat.tex:80-96`): for `1/2 < α`, `α ≠ 1`, any local
extremizer `x ∈ flatSphere d` of `lpPow α` agrees up to permutation and sign with a nondecreasing
three-value vector `(-s₀, ..., -s₀, s₁, ..., s₁, s₂, ..., s₂)` (`0 ≤ s₀`, `0 ≤ s₁ ≤ s₂`), with
strictly positive values and `1 ≤ k₀`, `k₀ < d` when `x` has no zero coordinate. -/
theorem flat_three_value_form {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) {d : ℕ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d)
    (hextr : IsLocalExtrOn (lpPow α) (flatSphere d) x) :
    ∃ x', IsUpToPermNeg x x' ∧ ∃ (k₀ k₁ k₂ : ℕ) (s₀ s₁ s₂ : ℝ),
      k₀ + k₁ + k₂ = d ∧ 0 ≤ s₀ ∧ 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧
      ((∀ j : Fin d, x.ofLp j ≠ 0) → 1 ≤ k₀ ∧ k₀ < d ∧ 0 < s₀ ∧ 0 < s₁) ∧
      ∀ i : Fin d, x'.ofLp i =
        if i.1 < k₀ then -s₀ else if i.1 < k₀ + k₁ then s₁ else s₂ := by
  have hx_mem := hx
  rw [mem_flatSphere_iff] at hx
  obtain ⟨hx_norm, hx_sum⟩ := hx
  obtain ⟨l₁, l₂, hgrad⟩ := flat_localExtr_lagrange hα hx_mem hextr
  have hlag_sign : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∃ (s₀ s₁ s₂ : ℝ), 0 ≤ s₀ ∧ 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧
        ((∀ j : Fin d, x.ofLp j ≠ 0) → 0 < s₀ ∧ 0 < s₁) ∧
        (∀ j : Fin d, s * x.ofLp j < 0 → s * x.ofLp j = -s₀) ∧
        (∀ j : Fin d, 0 ≤ s * x.ofLp j → s * x.ofLp j = s₁ ∨ s * x.ofLp j = s₂) := by
    have hgrad_x : ∀ j : Fin d,
        2 * α * x.ofLp j * |x.ofLp j| ^ (2 * (α - 1)) - 2 * l₂ * x.ofLp j - l₁ = 0 := by
      intro j; have := hgrad j; rwa [flatLagrangeGrad_apply] at this
    by_cases hl₂ : l₂ ≤ 0
    · obtain ⟨u, hu_pos, hu_root⟩ : ∃ u > 0,
          ∀ j : Fin d, 0 < x.ofLp j → x.ofLp j = u := by
        by_cases hex : ∃ j₀ : Fin d, 0 < x.ofLp j₀
        · obtain ⟨j₀, hj₀⟩ := hex
          refine ⟨x.ofLp j₀, hj₀, fun j hj ↦ ?_⟩
          have h1 := (flatLagrange_root_cases hα hj.ne').1 (hgrad_x j)
          have h2 := (flatLagrange_root_cases hα hj₀.ne').1 (hgrad_x j₀)
          rcases h1 with ⟨_, hr1⟩ | ⟨hn, _⟩
          · rcases h2 with ⟨_, hr2⟩ | ⟨hn0, _⟩
            · exact atMostOne_root_pos_branch_le_zero hα hl₂ _ hj _ hj₀ hr1 hr2
            · exact absurd hj₀ hn0.not_gt
          · exact absurd hj hn.not_gt
        · push Not at hex
          exact ⟨1, one_pos, fun j hj ↦ absurd hj (hex j).not_gt⟩
      obtain ⟨v, hv_pos, hv_root⟩ : ∃ v > 0,
          ∀ j : Fin d, x.ofLp j < 0 → -x.ofLp j = v := by
        by_cases hex : ∃ j₀ : Fin d, x.ofLp j₀ < 0
        · obtain ⟨j₀, hj₀⟩ := hex
          refine ⟨-x.ofLp j₀, neg_pos.2 hj₀, fun j hj ↦ ?_⟩
          have h1 := (flatLagrange_root_cases hα hj.ne).1 (hgrad_x j)
          have h2 := (flatLagrange_root_cases hα hj₀.ne).1 (hgrad_x j₀)
          rcases h1 with ⟨hp, _⟩ | ⟨_, hr1⟩
          · exact absurd hj hp.not_gt
          · rcases h2 with ⟨hp0, _⟩ | ⟨_, hr2⟩
            · exact absurd hj₀ hp0.not_gt
            · exact atMostOne_root_pos_branch_le_zero hα hl₂ _ (neg_pos.2 hj) _
                (neg_pos.2 hj₀) hr1 hr2
        · push Not at hex
          exact ⟨1, one_pos, fun j hj ↦ absurd hj (hex j).not_gt⟩
      by_cases hzero : ∀ j : Fin d, x.ofLp j ≠ 0
      · refine ⟨1, Or.inl rfl, v, u, u, hv_pos.le, hu_pos.le, le_rfl,
          fun _ ↦ ⟨hv_pos, hu_pos⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rw [one_mul] at hj ⊢; linarith [hv_root j hj]
        · rw [one_mul] at hj ⊢
          exact Or.inl (hu_root j (lt_of_le_of_ne hj (Ne.symm (hzero j))))
      · push Not at hzero
        refine ⟨1, Or.inl rfl, v, 0, u, hv_pos.le, le_rfl, hu_pos.le,
          fun hn ↦ False.elim (by obtain ⟨j, hj⟩ := hzero; exact hn j hj),
          fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · rw [one_mul] at hj ⊢; linarith [hv_root j hj]
        · rw [one_mul] at hj ⊢
          rcases eq_or_lt_of_le hj with hz | hp
          · exact Or.inl hz.symm
          · exact Or.inr (hu_root j hp)
    · have hl₂_pos : 0 < l₂ := lt_of_not_ge hl₂
      let s : ℝ := if (α < 1 ∧ l₁ ≤ 0) ∨ (1 < α ∧ 0 ≤ l₁) then -1 else 1
      have hs_cases : s = 1 ∨ s = -1 := by
        dsimp [s]; split_ifs <;> simp
      have hsign_pos : (α < 1 ∧ 0 ≤ s * l₁) ∨ (1 < α ∧ s * l₁ ≤ 0) := by
        rcases lt_or_gt_of_ne hα1 with hlt | hgt
        · left; refine ⟨hlt, ?_⟩
          dsimp [s]; split_ifs with h
          · rcases h with ⟨_, hl1⟩ | ⟨hgt', _⟩
            · nlinarith
            · linarith
          · push Not at h; linarith [(h.1 hlt)]
        · right; refine ⟨hgt, ?_⟩
          dsimp [s]; split_ifs with h
          · rcases h with ⟨hlt', _⟩ | ⟨_, hl1⟩
            · linarith
            · nlinarith
          · push Not at h; linarith [(h.2 hgt)]
      have hsign_neg : (α < 1 ∧ -(s * l₁) ≤ 0) ∨ (1 < α ∧ 0 ≤ -(s * l₁)) := by
        rcases hsign_pos with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by linarith⟩
        · exact Or.inr ⟨h1, by linarith⟩
      have hgrad_sx : ∀ j : Fin d,
          2 * α * (s * x.ofLp j) * |s * x.ofLp j| ^ (2 * (α - 1)) -
            2 * l₂ * (s * x.ofLp j) - (s * l₁) = 0 := fun j ↦ by
        have habs : |s * x.ofLp j| = |x.ofLp j| := by
          rw [abs_mul, show |s| = 1 by rcases hs_cases with h | h <;> rw [h] <;> simp, one_mul]
        rw [habs]
        linear_combination s * hgrad_x j
      obtain ⟨a, ha_pos, b, hb_pos, hpos2⟩ :=
        pos_branch_atMostTwo_roots (l₂ := l₂) (c := s * l₁) hα hα1 hl₂_pos
      obtain ⟨v, hv_pos, hv_root⟩ : ∃ v > 0,
          ∀ j : Fin d, s * x.ofLp j < 0 → -(s * x.ofLp j) = v := by
        by_cases hex : ∃ j₀ : Fin d, s * x.ofLp j₀ < 0
        · obtain ⟨j₀, hj₀⟩ := hex
          refine ⟨-(s * x.ofLp j₀), neg_pos.2 hj₀, fun j hj ↦ ?_⟩
          have h1 := (flatLagrange_root_cases hα hj.ne).1 (hgrad_sx j)
          have h2 := (flatLagrange_root_cases hα hj₀.ne).1 (hgrad_sx j₀)
          rcases h1 with ⟨hp, _⟩ | ⟨_, hr1⟩
          · exact absurd hj hp.not_gt
          · rcases h2 with ⟨hp0, _⟩ | ⟨_, hr2⟩
            · exact absurd hj₀ hp0.not_gt
            · exact pos_branch_atMostOne_of_opposite_sign hα hα1 hl₂_pos hsign_neg _
                (neg_pos.2 hj) _ (neg_pos.2 hj₀) hr1 hr2
        · push Not at hex
          exact ⟨1, one_pos, fun j hj ↦ absurd hj (hex j).not_gt⟩
      let u₁ := min a b
      let u₂ := max a b
      have hu₁_pos : 0 < u₁ := lt_min ha_pos hb_pos
      have hu₁₂ : u₁ ≤ u₂ := min_le_max
      have hpos_vals : ∀ j : Fin d, 0 < s * x.ofLp j →
          s * x.ofLp j = u₁ ∨ s * x.ofLp j = u₂ := fun j hj ↦ by
        have h1 := (flatLagrange_root_cases hα hj.ne').1 (hgrad_sx j)
        rcases h1 with ⟨_, hr1⟩ | ⟨hn, _⟩
        · rcases hpos2 _ hj hr1 with ha' | hb'
          · rcases le_total a b with hab | hba
            · exact Or.inl (ha'.trans (min_eq_left hab).symm)
            · exact Or.inr (ha'.trans (max_eq_left hba).symm)
          · rcases le_total a b with hab | hba
            · exact Or.inr (hb'.trans (max_eq_right hab).symm)
            · exact Or.inl (hb'.trans (min_eq_right hba).symm)
        · exact absurd hj hn.not_gt
      by_cases hzero : ∀ j : Fin d, x.ofLp j ≠ 0
      · refine ⟨s, hs_cases, v, u₁, u₂, hv_pos.le, hu₁_pos.le, hu₁₂,
          fun _ ↦ ⟨hv_pos, hu₁_pos⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · linarith [hv_root j hj]
        · exact hpos_vals j (lt_of_le_of_ne hj
            (mul_ne_zero (by rcases hs_cases with h | h <;> rw [h] <;> norm_num)
              (hzero j)).symm)
      · push Not at hzero
        obtain ⟨k, hxk⟩ := hzero
        have hl₁_zero : l₁ = 0 := by have hk := hgrad_x k; rw [hxk] at hk; linarith
        obtain ⟨w, hw_pos, hw_root⟩ : ∃ w > 0,
            ∀ j : Fin d, 0 < s * x.ofLp j → s * x.ofLp j = w := by
          by_cases hex : ∃ j₀ : Fin d, 0 < s * x.ofLp j₀
          · obtain ⟨j₀, hj₀⟩ := hex
            refine ⟨s * x.ofLp j₀, hj₀, fun j hj ↦ ?_⟩
            have h1 := (flatLagrange_root_cases hα hj.ne').1 (hgrad_sx j)
            have h2 := (flatLagrange_root_cases hα hj₀.ne').1 (hgrad_sx j₀)
            rcases h1 with ⟨_, hr1⟩ | ⟨hn, _⟩
            · rcases h2 with ⟨_, hr2⟩ | ⟨hn0, _⟩
              · rw [hl₁_zero, mul_zero] at hr1 hr2
                exact pos_branch_atMostOne_of_opposite_sign hα hα1 hl₂_pos
                  (by rcases lt_or_gt_of_ne hα1 with h1 | h1 <;> simp [h1])
                  _ hj _ hj₀ hr1 hr2
              · exact absurd hj₀ hn0.not_gt
            · exact absurd hj hn.not_gt
          · push Not at hex
            exact ⟨1, one_pos, fun j hj ↦ absurd hj (hex j).not_gt⟩
        refine ⟨s, hs_cases, v, 0, w, hv_pos.le, le_rfl, hw_pos.le,
          fun hn ↦ False.elim (hn k hxk), fun j hj ↦ ?_, fun j hj ↦ ?_⟩
        · linarith [hv_root j hj]
        · rcases eq_or_lt_of_le hj with hz | hp
          · exact Or.inl hz.symm
          · exact Or.inr (hw_root j hp)
  obtain ⟨s, hs_cases, s₀, s₁, s₂, hs₀, hs₁, hs₁₂, hpos_nz, hneg, hnn⟩ := hlag_sign
  let y : Fin d → ℝ := fun j ↦ s * x.ofLp j
  let σ : Equiv.Perm (Fin d) := Tuple.sort y
  let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (y ∘ σ)
  have hperm : IsUpToPermNeg x x' := by
    rw [isUpToPermNeg_iff]
    have hs2 : s ^ 2 = 1 := by rcases hs_cases with h | h <;> rw [h] <;> norm_num
    refine ⟨σ.symm, s, hs_cases, fun j ↦ ?_⟩
    simp only [x', Function.comp_apply, Equiv.apply_symm_apply, y]
    linear_combination -x.ofLp j * hs2
  obtain ⟨k₀, k₁, k₂, hk_sum, hx'_eq⟩ := monotone_three_val_form (y ∘ σ)
    (Tuple.monotone_sort y) s₀ s₁ s₂ hs₁ hs₁₂
    (fun j hj ↦ hneg (σ j) hj) (fun j hj ↦ hnn (σ j) hj)
  refine ⟨x', hperm, k₀, k₁, k₂, s₀, s₁, s₂, hk_sum, hs₀, hs₁, hs₁₂, fun hnz ↦ ?_, hx'_eq⟩
  obtain ⟨hs₀_pos, hs₁_pos⟩ := hpos_nz hnz
  have hx'_sum0 : ∑ i : Fin d, x'.ofLp i = 0 := by
    rw [← realCoordSum_eq]
    have hsq := hperm.sq_realCoordSum_eq
    rw [hx_sum, zero_pow two_ne_zero] at hsq
    exact sq_eq_zero_iff.1 hsq.symm
  have hx'_norm : ‖x'‖ = 1 := (hperm.symm.norm_eq).trans hx_norm
  have hd_pos : 0 < d := by
    by_contra hd0
    have : d = 0 := by omega
    subst this; simp [EuclideanSpace.norm_eq] at hx'_norm
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra! h0
    have hk0 : k₀ = 0 := by omega
    have hpos_sum : 0 < ∑ i : Fin d, x'.ofLp i := Finset.sum_pos
      (fun i _ ↦ by
        rw [show x'.ofLp i = (y ∘ σ) i from rfl, hx'_eq i, hk0]
        simp only [Nat.not_lt_zero, ↓reduceIte, zero_add]
        split_ifs
        · exact hs₁_pos
        · exact hs₁_pos.trans_le hs₁₂)
      ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    linarith
  have hk₀_lt : k₀ < d := by
    by_contra! hge
    have hneg_sum : ∑ i : Fin d, x'.ofLp i < 0 := by
      have hneg_each : ∀ i : Fin d, x'.ofLp i < 0 := fun i ↦ by
        rw [show x'.ofLp i = (y ∘ σ) i from rfl, hx'_eq i,
          ite_eq_left_iff.mpr (fun h ↦ absurd (i.2.trans_le hge) h)]
        linarith
      exact Finset.sum_neg (fun i _ ↦ hneg_each i) ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    linarith
  exact ⟨hk₀_pos, hk₀_lt, hs₀_pos, hs₁_pos⟩

/-! ### Part 4: Reduction to `k₂ = 1` via Equal Variables -/

private lemma k2_split_sum {d k₀ : ℕ} (hkd : k₀ < d) (s₀ : ℝ) (b : Fin (d - k₀) → ℝ)
    (F : ℝ → ℝ) :
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i : Fin d ↦
        if h : i.1 < k₀ then -s₀ else b ⟨i.1 - k₀, by omega⟩
    (∑ i : Fin d, F (y.ofLp i)) = (k₀ : ℝ) * F (-s₀) + ∑ t : Fin (d - k₀), F (b t) := by
  intro y
  let m := d - k₀
  have hsum_k : k₀ + m = d := Nat.add_sub_of_le hkd.le
  let e : Fin k₀ ⊕ Fin m ≃ Fin d := finSumFinEquiv.trans (finCongr hsum_k)
  rw [← Equiv.sum_comp e fun i ↦ F (y.ofLp i), Fintype.sum_sum_type]
  have hL : (∑ i : Fin k₀, F (y.ofLp (e (Sum.inl i)))) = (k₀ : ℝ) * F (-s₀) := by
    have heach : ∀ i : Fin k₀, y.ofLp (e (Sum.inl i)) = -s₀ := fun i ↦ by
      have hlt : (e (Sum.inl i)).1 < k₀ := by simp [e, finSumFinEquiv_apply_left]
      exact dite_eq_left_iff.mpr fun h ↦ absurd hlt h
    simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hR : (∑ t : Fin m, F (y.ofLp (e (Sum.inr t)))) = ∑ t : Fin m, F (b t) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hval : (e (Sum.inr t)).1 = k₀ + t.1 := by simp [e, finSumFinEquiv_apply_right]
    have hnot : ¬ (e (Sum.inr t)).1 < k₀ :=
      Nat.not_lt.mpr (by rw [hval]; exact Nat.le_add_right _ _)
    have hyr : y.ofLp (e (Sum.inr t)) = b t := by
      rw [show y.ofLp (e (Sum.inr t)) =
        if h : (e (Sum.inr t)).1 < k₀ then -s₀
        else b ⟨(e (Sum.inr t)).1 - k₀, by omega⟩ from rfl,
        dite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      congr 1; exact Fin.ext (by dsimp; rw [hval, Nat.add_sub_cancel_left])
    rw [hyr]
  rw [hL, hR]

private lemma k2_replace_mem_flatSphere {d k₀ : ℕ} (hkd : k₀ < d) (s₀ : ℝ)
    (a b : Fin (d - k₀) → ℝ)
    (hsum : ∑ t : Fin (d - k₀), b t = ∑ t : Fin (d - k₀), a t)
    (hsq : ∑ t : Fin (d - k₀), b t ^ 2 = ∑ t : Fin (d - k₀), a t ^ 2)
    (ha_sum : (k₀ : ℝ) * (-s₀) + ∑ t : Fin (d - k₀), a t = 0)
    (ha_norm : (k₀ : ℝ) * s₀ ^ 2 + ∑ t : Fin (d - k₀), a t ^ 2 = 1) :
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i : Fin d ↦
        if h : i.1 < k₀ then -s₀ else b ⟨i.1 - k₀, by omega⟩
    y ∈ flatSphere d := by
  intro y
  rw [mem_flatSphere_iff]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    have hnorm_sq : ∑ i : Fin d, ‖y.ofLp i‖ ^ 2 = 1 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (k2_split_sum hkd s₀ b fun r ↦ r ^ 2).trans (by rw [neg_sq, hsq]; exact ha_norm)
    rw [hnorm_sq, Real.sqrt_one]
  · rw [realCoordSum_eq]
    exact (k2_split_sum hkd s₀ b fun r ↦ r).trans (by rw [hsum]; exact ha_sum)

private lemma k2_split_lpPow {d k₀ : ℕ} (hkd : k₀ < d) (α s₀ : ℝ) (hs0 : 0 ≤ s₀)
    (b : Fin (d - k₀) → ℝ) (hb : ∀ t, 0 ≤ b t) :
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i : Fin d ↦
        if h : i.1 < k₀ then -s₀ else b ⟨i.1 - k₀, by omega⟩
    lpPow α y = (k₀ : ℝ) * s₀ ^ (2 * α) + ∑ t : Fin (d - k₀), b t ^ (2 * α) := by
  intro y
  rw [lpPow_eq]
  simpa only [abs_neg, abs_of_nonneg hs0, Finset.sum_congr rfl fun t _ ↦
    congrArg (· ^ (2 * α)) (abs_of_nonneg (hb t))] using
    k2_split_sum hkd s₀ b (fun r ↦ |r| ^ (2 * α))

/-- Lemma 3.6 (`\label{lemma:k2=1}`, `flat.tex:122-162`): for `3 ≤ d`, `1/2 < α`, `α ≠ 1`,
any global extremizer `x ∈ flatSphere d` with no zero coordinate agrees up to permutation and sign
with a vector having `k₀` negative entries `-s₀`, `d - k₀ - 1` positive entries `s₁`, and one
largest positive entry `s₂` (`1 ≤ k₀`, `k₀ ≤ d - 1`, `0 < s₀`, `0 < s₁ ≤ s₂`). -/
theorem flat_k2_eq_one_of_no_zero {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) {d : ℕ} (_hd : 3 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d) (hnz : ∀ j : Fin d, x.ofLp j ≠ 0)
    (hextr : (α < 1 ∧ ∀ y ∈ flatSphere d, lpPow α x ≤ lpPow α y) ∨
      (1 < α ∧ ∀ y ∈ flatSphere d, lpPow α y ≤ lpPow α x)) :
    ∃ x', IsUpToPermNeg x x' ∧ ∃ (k₀ : ℕ) (s₀ s₁ s₂ : ℝ),
      1 ≤ k₀ ∧ k₀ ≤ d - 1 ∧ 0 < s₀ ∧ 0 < s₁ ∧ s₁ ≤ s₂ ∧
      ∀ i : Fin d, x'.ofLp i =
        if i.1 < k₀ then -s₀ else if i.1 + 1 < d then s₁ else s₂ := by
  have hx_mem := hx
  rw [mem_flatSphere_iff] at hx
  obtain ⟨hx_norm, hx_sum⟩ := hx
  have hex_local : IsLocalExtrOn (lpPow α) (flatSphere d) x := by
    rcases hextr with ⟨_, hmin⟩ | ⟨_, hmax⟩
    · exact Or.inl (eventually_nhdsWithin_of_forall fun y hy ↦ hmin y hy)
    · exact Or.inr (eventually_nhdsWithin_of_forall fun y hy ↦ hmax y hy)
  obtain ⟨x₁, hperm₁, k₀, k₁, k₂, s₀, s₁, s₂, _, hs₀, _, hs₁₂, hnz_res, hx₁_eq⟩ :=
    flat_three_value_form hα hα1 hx_mem hex_local
  obtain ⟨hk₀_ge1, hk₀_lt, hs₀_pos, hs₁_pos⟩ := hnz_res hnz
  let m := d - k₀
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hk₀_lt
  let a : Fin m → ℝ := fun t ↦ x₁.ofLp ⟨k₀ + t.1, Nat.add_lt_of_lt_sub' t.2⟩
  have ha_pos : ∀ t : Fin m, 0 < a t := fun t ↦ by
    dsimp [a]; rw [hx₁_eq]
    have hnot : ¬ k₀ + t.1 < k₀ := Nat.not_lt.mpr (Nat.le_add_right _ _)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    split_ifs
    · exact hs₁_pos
    · exact hs₁_pos.trans_le hs₁₂
  have ha_mono : Monotone a := fun t₁ t₂ ht ↦ by
    dsimp [a]; rw [hx₁_eq, hx₁_eq]
    have h1 : ¬ k₀ + t₁.1 < k₀ := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have h2 : ¬ k₀ + t₂.1 < k₀ := Nat.not_lt.mpr (Nat.le_add_right _ _)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    by_cases c1 : k₀ + t₁.1 < k₀ + k₁ <;> by_cases c2 : k₀ + t₂.1 < k₀ + k₁
    · simp [c1, c2]
    · simp [c1, c2, hs₁₂]
    · exfalso; exact c1 ((Nat.add_le_add_left ht k₀).trans_lt c2)
    · simp [c1, c2]
  have hx₁_sum0 : ∑ i : Fin d, x₁.ofLp i = 0 := by
    rw [← realCoordSum_eq]
    have hsq := hperm₁.sq_realCoordSum_eq
    rw [hx_sum, zero_pow two_ne_zero] at hsq
    exact sq_eq_zero_iff.1 hsq.symm
  have hx₁_norm1 : ∑ i : Fin d, (x₁.ofLp i) ^ 2 = 1 :=
    sum_sq_of_norm_eq_one_flat ((hperm₁.symm.norm_eq).trans hx_norm)
  have hx₁_eq_block : ∀ i : Fin d, x₁.ofLp i =
      if h : i.1 < k₀ then -s₀ else a ⟨i.1 - k₀, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h)
        (by rw [Nat.add_sub_of_le hk₀_lt.le]; exact i.2)⟩ := fun i ↦ by
    split_ifs with hi
    · rw [hx₁_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    · exact congrArg x₁.ofLp (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi)).symm)
  have hx₁_toLp : x₁ = WithLp.toLp 2 (fun i : Fin d ↦
      if h : i.1 < k₀ then -s₀ else a ⟨i.1 - k₀, by omega⟩) := by
    ext i; exact hx₁_eq_block i
  have ha_sum : (k₀ : ℝ) * (-s₀) + ∑ t : Fin m, a t = 0 := by
    have h := (k2_split_sum hk₀_lt s₀ a fun r ↦ r).symm
    have h2 : ∑ i : Fin d, x₁.ofLp i =
        ∑ i : Fin d, (if h : i.1 < k₀ then -s₀ else a ⟨i.1 - k₀, by omega⟩) :=
      Finset.sum_congr rfl fun i _ ↦ hx₁_eq_block i
    linarith [h, h2, hx₁_sum0]
  have ha_norm : (k₀ : ℝ) * s₀ ^ 2 + ∑ t : Fin m, a t ^ 2 = 1 := by
    have h := (k2_split_sum hk₀_lt s₀ a fun r ↦ r ^ 2).symm
    have h2 : ∑ i : Fin d, (x₁.ofLp i) ^ 2 =
        ∑ i : Fin d, (if h : i.1 < k₀ then -s₀ else a ⟨i.1 - k₀, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hx₁_eq_block i]
    rw [neg_sq] at h
    linarith [h, h2, hx₁_norm1]
  have hx₁_lp : lpPow α x₁ = (k₀ : ℝ) * s₀ ^ (2 * α) + ∑ t : Fin m, a t ^ (2 * α) := by
    rw [hx₁_toLp]; exact k2_split_lpPow hk₀_lt α s₀ hs₀ a (fun t ↦ (ha_pos t).le)
  have ha_eq_pref : ∀ t : Fin m, t.1 + 1 < m → a t = a ⟨0, hm_pos⟩ := by
    rcases le_or_gt m 2 with hm2 | hm3
    · intro t ht; congr 1
      have ht0 : t.1 = 0 := Nat.eq_zero_of_le_zero (by omega)
      exact Fin.ext ht0
    · have hconst_pat : ∀ {f : ℝ → ℝ},
          DifferentiableOn ℝ f (Ioi 0) →
          ContinuousWithinAt f (Ici 0) 0 →
          StrictConvexOn ℝ (Ioi 0) (fun u : ℝ ↦ deriv f (u ^ (1 / ((2 : ℝ) - 1)))) →
          (∀ y : Fin m → ℝ, (∀ t, 0 ≤ y t) → Monotone y →
            (∑ t, y t = ∑ t, a t) → (∑ t, y t ^ (2 : ℝ) = ∑ t, a t ^ (2 : ℝ)) →
            ∑ t, f (y t) ≤ ∑ t, f (a t)) →
          ∀ t : Fin m, t.1 + 1 < m → a t = a ⟨0, hm_pos⟩ := by
        intro f hf_diff hf0 hg_conv hmax_a
        have h_eqv := Real.equalVariables_pos_max_of_continuousWithinAt hm3 zero_lt_two
          (by norm_num) hf_diff hf0 hg_conv (fun t ↦ (ha_pos t).le)
        have ha_mem : a ∈ {y : Fin m → ℝ | (∀ t, 0 ≤ y t) ∧ Monotone y ∧
            (∑ t, y t = ∑ t, a t) ∧ (∑ t, y t ^ (2 : ℝ) = ∑ t, a t ^ (2 : ℝ))} :=
          ⟨fun t ↦ (ha_pos t).le, ha_mono, rfl, rfl⟩
        exact (h_eqv.2 a ha_mem fun y hy ↦ hmax_a y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).1
      rcases lt_or_gt_of_ne hα1 with hα_lt | hα_gt
      · refine hconst_pat (f := fun t : ℝ ↦ -(t ^ (2 * α))) ?_ ?_ ?_ fun y hy_nn _ hys hyq ↦ ?_
        · intro t ht
          exact ((hasDerivAt_id' t).rpow_const
            (Or.inl ht.out.ne')).neg.differentiableAt.differentiableWithinAt
        · exact (continuous_id.rpow_const
            fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * α)).neg.continuousWithinAt
        · have hcc := Real.strictConcaveOn_rpow (p := 2 * α - 1) (by linarith) (by linarith)
          refine ⟨convex_Ioi 0, fun u hu v hv huv p q hp hq hpq ↦ ?_⟩
          have hmem : p • u + q • v ∈ Ioi (0 : ℝ) := (convex_Ioi (0 : ℝ)) hu hv hp.le hq.le hpq
          have hd_eq : ∀ w : ℝ, 0 < w →
              deriv (fun t : ℝ ↦ -(t ^ (2 * α))) (w ^ (1 / ((2 : ℝ) - 1))) =
                -(2 * α) * w ^ (2 * α - 1) := fun w hw ↦ by
            rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
            exact ((hasDerivAt_id' w).rpow_const (Or.inl hw.ne')).neg.congr_deriv (by ring) |>.deriv
          change (fun u : ℝ ↦ deriv (fun t ↦ -(t ^ (2 * α))) (u ^ (1 / ((2 : ℝ) - 1))))
            (p • u + q • v) < _
          dsimp only
          rw [hd_eq _ hmem, hd_eq u hu, hd_eq v hv]
          have hsc := hcc.2 (le_of_lt hu) (le_of_lt hv) huv hp hq hpq
          simp only [smul_eq_mul] at hsc ⊢
          nlinarith [show 0 < 2 * α by linarith]
        · have hyq2 : ∑ t : Fin m, y t ^ 2 = ∑ t : Fin m, a t ^ 2 := by
            simpa only [Real.rpow_two] using hyq
          let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
            if h : i.1 < k₀ then -s₀ else y ⟨i.1 - k₀, by omega⟩
          have hw_mem : w ∈ flatSphere d :=
            k2_replace_mem_flatSphere hk₀_lt s₀ a y hys hyq2 ha_sum ha_norm
          have hw_lp : lpPow α w = (k₀ : ℝ) * s₀ ^ (2 * α) + ∑ t : Fin m, y t ^ (2 * α) :=
            k2_split_lpPow hk₀_lt α s₀ hs₀ y hy_nn
          have hmin := (hextr.resolve_right (fun h ↦ by linarith [h.1])).2 w hw_mem
          rw [hperm₁.lpPow_eq α, hx₁_lp, hw_lp] at hmin
          simp only [Finset.sum_neg_distrib]; linarith
      · refine hconst_pat (f := fun t : ℝ ↦ t ^ (2 * α)) ?_ ?_ ?_ fun y hy_nn _ hys hyq ↦ ?_
        · intro t ht
          exact ((hasDerivAt_id' t).rpow_const
            (Or.inl ht.out.ne')).differentiableAt.differentiableWithinAt
        · exact (continuous_id.rpow_const
            fun _ ↦ Or.inr (by linarith : 0 ≤ 2 * α)).continuousWithinAt
        · have hcv := strictConvexOn_rpow (p := 2 * α - 1) (by linarith)
          refine ⟨convex_Ioi 0, fun u hu v hv huv p q hp hq hpq ↦ ?_⟩
          have hmem : p • u + q • v ∈ Ioi (0 : ℝ) := (convex_Ioi (0 : ℝ)) hu hv hp.le hq.le hpq
          have hd_eq : ∀ w : ℝ, 0 < w →
              deriv (fun t : ℝ ↦ t ^ (2 * α)) (w ^ (1 / ((2 : ℝ) - 1))) =
                (2 * α) * w ^ (2 * α - 1) := fun w hw ↦ by
            rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
            exact (((hasDerivAt_id' w).rpow_const (Or.inl hw.ne')).congr_deriv (by ring)).deriv
          change (fun u : ℝ ↦ deriv (fun t ↦ t ^ (2 * α)) (u ^ (1 / ((2 : ℝ) - 1))))
            (p • u + q • v) < _
          dsimp only
          rw [hd_eq _ hmem, hd_eq u hu, hd_eq v hv]
          have hsc := hcv.2 (le_of_lt hu) (le_of_lt hv) huv hp hq hpq
          simp only [smul_eq_mul] at hsc ⊢
          nlinarith [show 0 < 2 * α by linarith]
        · have hyq2 : ∑ t : Fin m, y t ^ 2 = ∑ t : Fin m, a t ^ 2 := by
            simpa only [Real.rpow_two] using hyq
          let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
            if h : i.1 < k₀ then -s₀ else y ⟨i.1 - k₀, by omega⟩
          have hw_mem : w ∈ flatSphere d :=
            k2_replace_mem_flatSphere hk₀_lt s₀ a y hys hyq2 ha_sum ha_norm
          have hw_lp : lpPow α w = (k₀ : ℝ) * s₀ ^ (2 * α) + ∑ t : Fin m, y t ^ (2 * α) :=
            k2_split_lpPow hk₀_lt α s₀ hs₀ y hy_nn
          have hmax := (hextr.resolve_left (fun h ↦ by linarith [h.1])).2 w hw_mem
          rw [hperm₁.lpPow_eq α, hx₁_lp, hw_lp] at hmax
          linarith
  refine ⟨x₁, hperm₁, k₀, s₀, a ⟨0, hm_pos⟩, a ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩,
    hk₀_ge1, Nat.le_pred_of_lt hk₀_lt, hs₀_pos, ha_pos ⟨0, hm_pos⟩,
    ha_mono (Fin.le_def.2 (Nat.zero_le _)), fun i ↦ ?_⟩
  rw [hx₁_eq_block]
  split_ifs with hi0 hid
  · rfl
  · refine ha_eq_pref ⟨i.1 - k₀, by omega⟩ ?_
    change (i.1 - k₀) + 1 < d - k₀
    have hi_ge : k₀ ≤ i.1 := Nat.le_of_not_lt hi0
    omega
  · have hid_ge : d ≤ i.1 + 1 := Nat.le_of_not_lt hid
    have hi_last : m - 1 = i.1 - k₀ := by dsimp [m]; omega
    change a ⟨i.1 - k₀, _⟩ = a ⟨m - 1, _⟩
    congr 1; exact Fin.ext hi_last.symm

/-- Lemma 3.6 (`\label{lemma:k2=1}`, `flat.tex:122-162`): for all `2 ≤ d`, `1/2 < α`, and
`α ≠ 1`, any global extremizer `x ∈ flatSphere d` agrees up to permutation and sign with a
three-value block vector having `k₂ = 1` (`k₀` entries `-s₀`, `d - k₀ - 1` entries `s₁`, and one
entry `s₂`, with `1 ≤ k₀ ≤ d - 1`, `0 < s₀`, `0 ≤ s₁ ≤ s₂`, and `0 < s₁` whenever `x` has no zero
coordinate). -/
theorem flat_k2_eq_one {α : ℝ} (hα : 1 / 2 < α) (hα1 : α ≠ 1) {d : ℕ} (hd : 2 ≤ d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ flatSphere d)
    (hextr : (α < 1 ∧ ∀ y ∈ flatSphere d, lpPow α x ≤ lpPow α y) ∨
      (1 < α ∧ ∀ y ∈ flatSphere d, lpPow α y ≤ lpPow α x)) :
    ∃ x', IsUpToPermNeg x x' ∧ ∃ (k₀ : ℕ) (s₀ s₁ s₂ : ℝ),
      1 ≤ k₀ ∧ k₀ ≤ d - 1 ∧ 0 < s₀ ∧ 0 ≤ s₁ ∧ s₁ ≤ s₂ ∧
      ((∀ j : Fin d, x.ofLp j ≠ 0) → 0 < s₁) ∧
      ∀ i : Fin d, x'.ofLp i =
        if i.1 < k₀ then -s₀ else if i.1 + 1 < d then s₁ else s₂ := by
  by_cases hzero : ∃ k : Fin d, x.ofLp k = 0
  · obtain ⟨hperm, _⟩ := flat_zero_coord_extremizer hα hα1 hd hx hzero hextr
    let s : ℝ := (Real.sqrt 2)⁻¹
    let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦
      if i.1 < 1 then -s else if i.1 + 1 < d then 0 else s
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let il : Fin d := ⟨d - 1, by omega⟩
    have h01 : i0 ≠ i1 := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, i1] at this; omega
    have h0l : i0 ≠ il := fun h ↦ by have := congr_arg Fin.val h; dsimp [i0, il] at this; omega
    let σ : Equiv.Perm (Fin d) :=
      if hd2 : d = 2 then Equiv.refl _ else (Equiv.swap i0 il).trans (Equiv.swap i1 i0)
    have hperm_pair : IsUpToPermNeg (pairDiffVec d hd) x' := by
      rw [isUpToPermNeg_iff]
      refine ⟨σ, if d = 2 then -1 else 1, by split_ifs <;> simp, fun j ↦ ?_⟩
      rw [pairDiffVec_apply]
      by_cases hd2 : d = 2
      · subst hd2
        have hσ_eq : σ = Equiv.refl _ := dite_eq_left rfl
        rw [ite_eq_left rfl, hσ_eq, Equiv.refl_apply]
        change (if j.1 = 0 then s else if j.1 = 1 then -s else 0) =
          -1 * (if j.1 < 1 then -s else if j.1 + 1 < 2 then 0 else s)
        fin_cases j <;> simp [s]
      · have h1l : i1 ≠ il := fun h ↦ by
          have := congr_arg Fin.val h; dsimp [i1, il] at this; omega
        have hσ_eq : σ = (Equiv.swap i0 il).trans (Equiv.swap i1 i0) := dite_eq_right hd2
        rw [ite_eq_right hd2, one_mul]
        change (if j.1 = 0 then s else if j.1 = 1 then -s else 0) =
          if (σ j).1 < 1 then -s else if (σ j).1 + 1 < d then 0 else s
        have hσ0 : σ i0 = il := by
          rw [hσ_eq, Equiv.trans_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h1l.symm h0l.symm]
        have hσ1 : σ i1 = i0 := by
          rw [hσ_eq, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01.symm h1l,
            Equiv.swap_apply_left]
        by_cases hj0 : j = i0
        · subst hj0
          rw [hσ0, ite_eq_left_iff.mpr (by simp [i0]), ite_eq_right_iff.mpr (by simp [il]; omega),
            ite_eq_right_iff.mpr (by simp [il]; omega)]
        · by_cases hj1 : j = i1
          · subst hj1
            rw [hσ1, ite_eq_right_iff.mpr (by simp [i1]), ite_eq_left_iff.mpr (by simp [i1]),
              ite_eq_left_iff.mpr (by simp [i0])]
          · have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hj1' : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            have hval : (σ j).1 ≠ 0 ∧ (σ j).1 + 1 < d := by
              by_cases hjl : j = il
              · subst hjl
                have hσl : σ il = i1 := by
                  rw [hσ_eq, Equiv.trans_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
                rw [hσl]; simp only [i1]; omega
              · have hσj : σ j = j := by
                  rw [hσ_eq, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hj0 hjl,
                    Equiv.swap_apply_of_ne_of_ne hj1 hj0]
                rw [hσj]
                have hne_l : j.1 ≠ d - 1 := fun h ↦ hjl (Fin.ext h)
                omega
            have hnot1 : ¬ (σ j).1 < 1 := by omega
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0'),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hj1'),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1),
              ite_eq_left_iff.mpr (fun h ↦ absurd hval.2 h)]
    refine ⟨x', hperm.trans hperm_pair, 1, s, 0, s, le_rfl, by omega,
      inv_pos.2 (Real.sqrt_pos.2 zero_lt_two), le_rfl,
      (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)).le,
      fun hnz ↦ False.elim (by obtain ⟨k, hk⟩ := hzero; exact hnz k hk), fun _ ↦ rfl⟩
  · push Not at hzero
    rcases eq_or_lt_of_le hd with rfl | hd3
    · obtain ⟨hperm, _⟩ := flat_dim_two_eq (by linarith : α ≠ 0) hx
      let s : ℝ := (Real.sqrt 2)⁻¹
      let x' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
        if i.1 < 1 then -s else if i.1 + 1 < 2 then s else s
      have hperm_pair : IsUpToPermNeg (pairDiffVec 2 (by omega)) x' := by
        rw [isUpToPermNeg_iff]
        refine ⟨Equiv.swap 0 1, 1, Or.inl rfl, fun j ↦ ?_⟩
        rw [one_mul, pairDiffVec_apply]
        fin_cases j
        · simp [x', s, Equiv.swap_apply_left]
        · simp [x', s, Equiv.swap_apply_right]
      refine ⟨x', hperm.trans hperm_pair, 1, s, s, s, le_rfl, by omega,
        inv_pos.2 (Real.sqrt_pos.2 zero_lt_two),
        (inv_pos.2 (Real.sqrt_pos.2 zero_lt_two)).le, le_rfl,
        fun _ ↦ inv_pos.2 (Real.sqrt_pos.2 zero_lt_two), fun _ ↦ rfl⟩
    · obtain ⟨x', hperm, k₀, s₀, s₁, s₂, hk0_ge, hk0_le, hs₀, hs₁, hs₁₂, hform⟩ :=
        flat_k2_eq_one_of_no_zero hα hα1 hd3 hx hzero hextr
      exact ⟨x', hperm, k₀, s₀, s₁, s₂, hk0_ge, hk0_le, hs₀, hs₁.le, hs₁₂, fun _ ↦ hs₁, hform⟩

end Papers.arxiv_2606_14698
end
end
