module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21181.AnchorCriterion
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.MonomialCharts
public import Papers.arxiv_2610_21181.ReinhardtAndExamples

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2610_21181.FiniteStages

/-!
# Transcendental Cone `Γ_π`, Block Criterion, and Non-Axis Block Example

This module formalizes Examples 5.5 and 5.7 and Proposition 5.6 from Section 5
of Duong Thi Thuy Van and Kieu Phuong Chi, *Oka-Weil approximation theorem for polynomials with
exponents in compact convex sets in $\mathbb{R}^n$* (`arXiv:2610.21181`).

## Main declarations

* `Papers.arxiv_2610_21181.not_isPolyhedralCone_piCone`,
  `Papers.arxiv_2610_21181.coneOfSet_piConeCap_eq`,
  `Papers.arxiv_2610_21181.hasAnchorConditionA1_piCone`,
  `Papers.arxiv_2610_21181.hasAnchorConditionA2_piCone`,
  `Papers.arxiv_2610_21181.piPolydiscSet`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_piCone`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_piPolydiscSet`: Example 5.5.
* `Papers.arxiv_2610_21181.sliceSet`,
  `Papers.arxiv_2610_21181.coordProjFinset`,
  `Papers.arxiv_2610_21181.HasBlockConditionB1`,
  `Papers.arxiv_2610_21181.HasBlockConditionB2`,
  `Papers.arxiv_2610_21181.block_criterion`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_block_criterion`: Proposition 5.6.
* `Papers.arxiv_2610_21181.nonempty_interior_blockCone`,
  `Papers.arxiv_2610_21181.not_isPolyhedralCone_blockCone`,
  `Papers.arxiv_2610_21181.coneOfSet_blockConeCap_eq`,
  `Papers.arxiv_2610_21181.blockMonomialEquiv`,
  `Papers.arxiv_2610_21181.hasBlockConditionB1_blockCone`,
  `Papers.arxiv_2610_21181.hasBlockConditionB2_blockCone`,
  `Papers.arxiv_2610_21181.blockProjBidisc`,
  `Papers.arxiv_2610_21181.blockPolydiscSet`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_of_blockCone_proj_subset`,
  `Papers.arxiv_2610_21181.hasOkaWeilProperty_blockPolydiscSet`: Example 5.7.

## Source correspondence

* Section 5: `not_isPolyhedralCone_piCone`, `piConeCap`,
  `coneOfSet_piConeCap_eq`, `hasAnchorConditionA1_piCone`, `hasAnchorConditionA2_piCone`,
  `piPolydiscSet`, `isCompact_piPolydiscSet`, `isAlgConvex_piPolydiscSet`,
  `exists_mem_piPolydiscSet_coord_zero`, `hasOkaWeilProperty_piCone`,
  `hasOkaWeilProperty_piPolydiscSet`.
* Section 5: `sliceSet`, `coordProjFinset`, `HasBlockConditionB1`,
  `HasBlockConditionB2`, `block_criterion`, `hasOkaWeilProperty_of_block_criterion`.
* Section 5: `nonempty_interior_blockCone`, `not_isPolyhedralCone_blockCone`,
  `blockConeCap`, `coneOfSet_blockConeCap_eq`, `blockMonomialEquiv`,
  `hasBlockConditionB1_blockCone`, `hasBlockConditionB2_blockCone`, `blockProjBidisc`,
  `isCompact_blockProjBidisc`, `blockProjBidisc_subset_torus`, `isAlgConvex_blockProjBidisc`,
  `hasOkaWeilProperty_of_blockCone_proj_subset`, `blockPolydiscSet`, `isCompact_blockPolydiscSet`,
  `isAlgConvex_blockPolydiscSet`, `exists_mem_blockPolydiscSet_coord_two_zero`,
  `hasOkaWeilProperty_blockPolydiscSet`.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter Metric MvPolynomial Real Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Example 5.5: Transcendental Cone `Γ_π` -/

section PiConeExample

private lemma piCone_boundary_proportional {n : ℕ} [NeZero n] {a b : Fin n → ℝ}
    (ha : a ∈ piCone n) (hb : b ∈ piCone n)
    (hbd : (a + b) 0 = Real.pi * Real.sqrt (∑ j : Fin (n - 1), (a + b) (succFin j) ^ 2)) :
    ∀ j l : Fin (n - 1), a (succFin j) * b (succFin l) = a (succFin l) * b (succFin j) := by
  let S_a : ℝ := ∑ j : Fin (n - 1), a (succFin j) ^ 2
  let S_b : ℝ := ∑ j : Fin (n - 1), b (succFin j) ^ 2
  let I_ab : ℝ := ∑ j : Fin (n - 1), a (succFin j) * b (succFin j)
  have hS_ab : ∑ j : Fin (n - 1), (a + b) (succFin j) ^ 2 = S_a + 2 * I_ab + S_b := by
    dsimp only [S_a, S_b, I_ab]
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hSa_nn : 0 ≤ S_a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSb_nn : 0 ≤ S_b := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hCS : I_ab ^ 2 ≤ S_a * S_b := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hI_le : I_ab ≤ Real.sqrt S_a * Real.sqrt S_b := by
    rcases le_or_gt I_ab 0 with hI0 | hI0
    · exact hI0.trans (by positivity)
    · have hsq : I_ab ^ 2 ≤ (Real.sqrt S_a * Real.sqrt S_b) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hSa_nn, Real.sq_sqrt hSb_nn]; exact hCS
      rw [← abs_of_pos hI0,
        ← abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg S_a) (Real.sqrt_nonneg S_b))]
      exact sq_le_sq.mp hsq
  have hsqrt_le : Real.sqrt (S_a + 2 * I_ab + S_b) ≤ Real.sqrt S_a + Real.sqrt S_b := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt S_a + Real.sqrt S_b)]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, Real.sq_sqrt hSa_nn, Real.sq_sqrt hSb_nn]
    linarith
  have hpi_le : Real.pi * Real.sqrt (S_a + 2 * I_ab + S_b) ≤
      Real.pi * Real.sqrt S_a + Real.pi * Real.sqrt S_b := by
    nlinarith [Real.pi_pos]
  have ha0 : Real.pi * Real.sqrt S_a ≤ a 0 := ha.2
  have hb0 : Real.pi * Real.sqrt S_b ≤ b 0 := hb.2
  have heq_pi : Real.pi * Real.sqrt (S_a + 2 * I_ab + S_b) =
      Real.pi * Real.sqrt S_a + Real.pi * Real.sqrt S_b := by
    rw [← hS_ab, ← hbd] at hpi_le
    rw [← hS_ab, ← hbd]
    exact le_antisymm hpi_le (by simp only [Pi.add_apply]; linarith)
  have hsqrt_eq : Real.sqrt (S_a + 2 * I_ab + S_b) = Real.sqrt S_a + Real.sqrt S_b :=
    mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hI_eq : I_ab = Real.sqrt S_a * Real.sqrt S_b := by
    have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) hsqrt_eq
    rw [Real.sq_sqrt (by rw [← hS_ab]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), add_sq,
      Real.sq_sqrt hSa_nn, Real.sq_sqrt hSb_nn] at hsq
    linarith
  have hCS_eq : S_a * S_b - I_ab ^ 2 = 0 := by
    rw [hI_eq, mul_pow, Real.sq_sqrt hSa_nn, Real.sq_sqrt hSb_nn, sub_self]
  have hlagrange :
      ∑ j : Fin (n - 1), ∑ l : Fin (n - 1),
        (a (succFin j) * b (succFin l) - a (succFin l) * b (succFin j)) ^ 2 = 0 := by
    have hsq1 :
        ∑ x : Fin (n - 1), ∑ y : Fin (n - 1), (a (succFin x) * b (succFin y)) ^ 2 = S_a * S_b := by
      simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
    have hsq2 :
        ∑ x : Fin (n - 1), ∑ y : Fin (n - 1), (a (succFin y) * b (succFin x)) ^ 2 = S_a * S_b := by
      rw [Finset.sum_comm]; exact hsq1
    have hmix :
        ∑ x : Fin (n - 1), ∑ y : Fin (n - 1),
          2 * (a (succFin x) * b (succFin y)) * (a (succFin y) * b (succFin x)) =
          2 * I_ab ^ 2 := by
      dsimp only [I_ab]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    have hid :
        ∑ j : Fin (n - 1), ∑ l : Fin (n - 1),
          (a (succFin j) * b (succFin l) - a (succFin l) * b (succFin j)) ^ 2 =
          2 * (S_a * S_b - I_ab ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq1, hsq2, hmix]
      ring
    rw [hid, hCS_eq, mul_zero]
  have hterm : ∀ j l : Fin (n - 1),
      (a (succFin j) * b (succFin l) - a (succFin l) * b (succFin j)) ^ 2 = 0 := by
    intro j l
    have hj : ∑ i : Fin (n - 1),
        (a (succFin j) * b (succFin i) - a (succFin i) * b (succFin j)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        hlagrange j (Finset.mem_univ j)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hj l (Finset.mem_univ l)
  intro j l
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 (hterm j l))

/-- **Example 5.5**: For `n ≥ 3`, `Γ_π` is not a polyhedral cone. -/
theorem not_isPolyhedralCone_piCone {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    ¬ IsPolyhedralCone (piCone n : Set (Fin n → ℝ)) := by
  rintro ⟨m, v, hC⟩
  have hv : ∀ i : Fin m, v i ∈ piCone n := fun i ↦ by
    rw [← SetLike.mem_coe, hC]; exact ConvexCone.subset_hull ⟨i, rfl⟩
  let j0 : Fin (n - 1) := ⟨0, by omega⟩
  let j1 : Fin (n - 1) := ⟨1, by omega⟩
  have hs0 : succFin j0 = ⟨1, by omega⟩ := rfl
  have hs1 : succFin j1 = ⟨2, by omega⟩ := rfl
  let r (k : ℕ) : Fin n → ℝ := fun i ↦
    if i = 0 then Real.pi * (((k : ℝ) + 1) ^ 2 + 1)
    else if i = succFin j0 then ((k : ℝ) + 1) ^ 2 - 1
    else if i = succFin j1 then 2 * ((k : ℝ) + 1)
    else 0
  have hr_sum (k : ℕ) :
      ∑ j : Fin (n - 1), r k (succFin j) ^ 2 = (((k : ℝ) + 1) ^ 2 + 1) ^ 2 := by
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    have hsplit :
        ∑ j : Fin (n - 1), r k (succFin j) ^ 2 =
          r k (succFin j0) ^ 2 + r k (succFin j1) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj01.symm, Finset.mem_univ j1⟩)]
      have hzero : ∑ j ∈ (Finset.univ.erase j0).erase j1, r k (succFin j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne0 : succFin j ≠ 0 := succFin_ne_zero j
        have hne1 : succFin j ≠ succFin j0 :=
          fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1 (succFin_injective h)
        have hne2 : succFin j ≠ succFin j1 :=
          fun h ↦ (Finset.mem_erase.1 hj).1 (succFin_injective h)
        simp [r, hne0, hne1, hne2]
      rw [hzero, add_zero]
    rw [hsplit]
    have hsne : succFin j1 ≠ succFin j0 := fun h ↦ hj01 (succFin_injective h).symm
    have hr1 : r k (succFin j0) = ((k : ℝ) + 1) ^ 2 - 1 := by
      simp [r, succFin_ne_zero j0]
    have hr2 : r k (succFin j1) = 2 * ((k : ℝ) + 1) := by
      simp [r, succFin_ne_zero j1, hsne]
    rw [hr1, hr2]; ring
  have hr_mem (k : ℕ) : r k ∈ piCone n := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · dsimp [r]; split_ifs with h0 h1 h2
      · positivity
      · nlinarith [show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith [Nat.cast_nonneg (α := ℝ) k]]
      · positivity
      · exact le_rfl
    · rw [hr_sum, Real.sqrt_sq (by positivity)]; simp [r]
  have hr_bd (k : ℕ) :
      r k 0 = Real.pi * Real.sqrt (∑ j : Fin (n - 1), r k (succFin j) ^ 2) := by
    rw [hr_sum, Real.sqrt_sq (by positivity)]; simp [r]
  have hmem_comb : ∀ k : ℕ, ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ r k = ∑ i, c i • v i := by
    intro k
    let Kcone : ConvexCone ℝ (Fin n → ℝ) :=
      { carrier := {x | ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
        smul_mem' := fun a ha _ ⟨c, hc, hx⟩ ↦ ⟨fun i ↦ a * c i,
          fun i ↦ mul_nonneg ha.le (hc i), by rw [hx, Finset.smul_sum]; simp [smul_smul]⟩
        add_mem' := fun _ ⟨c₁, hc₁, hx₁⟩ _ ⟨c₂, hc₂, hx₂⟩ ↦ ⟨fun i ↦ c₁ i + c₂ i,
          fun i ↦ add_nonneg (hc₁ i) (hc₂ i), by
            rw [hx₁, hx₂, ← Finset.sum_add_distrib]; simp [add_smul]⟩ }
    refine (ConvexCone.hull_min (s := Set.range v) (C := Kcone) ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
    · rw [← SetLike.mem_coe, ← hC]; exact hr_mem k
  have hex_idx : ∀ k : ℕ, ∃ i : Fin m,
      0 < v i (succFin j1) ∧
      v i (succFin j0) * (2 * ((k : ℝ) + 1)) = v i (succFin j1) * (((k : ℝ) + 1) ^ 2 - 1) := by
    intro k; obtain ⟨c, hc, hrk⟩ := hmem_comb k
    have hj01 : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
    have hsne : succFin j1 ≠ succFin j0 := fun h ↦ hj01 (succFin_injective h).symm
    have hrk2 : r k (succFin j1) = 2 * ((k : ℝ) + 1) := by simp [r, succFin_ne_zero j1, hsne]
    have hrk1 : r k (succFin j0) = ((k : ℝ) + 1) ^ 2 - 1 := by simp [r, succFin_ne_zero j0]
    have hex2 : ∃ i, 0 < c i * v i (succFin j1) := by
      by_contra hall; push Not at hall
      have hsum2 : r k (succFin j1) = ∑ i, c i * v i (succFin j1) := by rw [hrk]; simp
      linarith [show (0 : ℝ) < r k (succFin j1) by rw [hrk2]; positivity,
        (Finset.sum_nonpos fun i _ ↦ hall i : ∑ i : Fin m, c i * v i (succFin j1) ≤ 0)]
    obtain ⟨i, hci_vi⟩ := hex2
    have hci_pos : 0 < c i := lt_of_le_of_ne (hc i) fun h0 ↦ by simp [← h0] at hci_vi
    have hvi2 : 0 < v i (succFin j1) := (mul_pos_iff_of_pos_left hci_pos).1 hci_vi
    refine ⟨i, hvi2, ?_⟩
    let a : Fin n → ℝ := c i • v i
    let b : Fin n → ℝ := ∑ l ∈ Finset.univ.erase i, c l • v l
    have hab_eq : a + b = r k := by
      dsimp [a, b]
      rw [Finset.add_sum_erase Finset.univ (fun l ↦ c l • v l) (Finset.mem_univ i), ← hrk]
    have hb_mem : b ∈ piCone n := by
      have hsub_cone : ∀ t : Finset (Fin m), (∑ l ∈ t, c l • v l) ∈ piCone n := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using (isExponentCone_piCone n).zero_mem
        | insert l t' hl ih =>
          rw [Finset.sum_insert hl]; rcases (hc l).eq_or_lt with h0 | hpos
          · simp [← h0, ih]
          · exact (piCone n).add_mem ((piCone n).smul_mem hpos (hv l)) ih
      exact hsub_cone _
    have hprop := piCone_boundary_proportional
      ((piCone n).smul_mem hci_pos (hv i)) hb_mem (by rw [hab_eq]; exact hr_bd k) j0 j1
    have hprop2 : a (succFin j0) * r k (succFin j1) = a (succFin j1) * r k (succFin j0) := by
      rw [show r k (succFin j1) = a (succFin j1) + b (succFin j1) by rw [← hab_eq]; rfl,
        show r k (succFin j0) = a (succFin j0) + b (succFin j0) by rw [← hab_eq]; rfl]
      nlinarith
    dsimp [a] at hprop2
    rw [hrk1, hrk2] at hprop2
    exact mul_left_cancel₀ hci_pos.ne' (by linarith)
  choose f hf2 hfeq using hex_idx
  obtain ⟨k₁, k₂, hne, hfk⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h1 := hfeq k₁; have h2 := hfeq k₂; rw [hfk] at h1
  have hprod :
      (((k₁ : ℝ) + 1) ^ 2 - 1) * (2 * ((k₂ : ℝ) + 1)) =
        (((k₂ : ℝ) + 1) ^ 2 - 1) * (2 * ((k₁ : ℝ) + 1)) := by
    have hpos := (hf2 k₂).ne'
    have hmul : v (f k₂) (succFin j1) *
        ((((k₁ : ℝ) + 1) ^ 2 - 1) * (2 * ((k₂ : ℝ) + 1)) -
         (((k₂ : ℝ) + 1) ^ 2 - 1) * (2 * ((k₁ : ℝ) + 1))) = 0 := by
      linear_combination (2 * ((k₂ : ℝ) + 1)) * h1.symm - (2 * ((k₁ : ℝ) + 1)) * h2.symm
    exact sub_eq_zero.1 ((mul_eq_zero.1 hmul).resolve_left hpos)
  have hfac : (((k₁ : ℝ) + 1) - ((k₂ : ℝ) + 1)) *
      (((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1) + 1) = 0 := by linarith
  have hpos_fac : 0 < ((k₁ : ℝ) + 1) * ((k₂ : ℝ) + 1) + 1 := by positivity
  have hkeq : (k₁ : ℝ) + 1 = (k₂ : ℝ) + 1 :=
    sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right hpos_fac.ne')
  exact hne (Nat.cast_injective (add_right_cancel hkeq))

/-- Compact convex cross-section `S = Γ_π ∩ {x : ∑ i, x_i ≤ 1}` generating `Γ_π`. -/
noncomputable def piConeCap (n : ℕ) [NeZero n] : Set (Fin n → ℝ) :=
  {x ∈ (piCone n : Set (Fin n → ℝ)) | ∑ i : Fin n, x i ≤ 1}

/-- **Example 5.5**: `Γ_π = ℝ₊ (Γ_π ∩ {∑ i, x_i ≤ 1})`. -/
theorem coneOfSet_piConeCap_eq (n : ℕ) [NeZero n] : coneOfSet (piConeCap n) = piCone n := by
  have h0 : (0 : Fin n → ℝ) ∈ piConeCap n :=
    ⟨(isExponentCone_piCone n).zero_mem, by simp⟩
  have hlin : IsLinearMap ℝ (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    { map_add := fun x y ↦ Finset.sum_add_distrib
      map_smul := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] }
  have hconv : Convex ℝ (piConeCap n) :=
    (piCone n).convex.inter (convex_halfSpace_le hlin 1)
  refine le_antisymm (ConvexCone.hull_min fun _ hx ↦ hx.1) fun x hx ↦ ?_
  refine (mem_coneOfSet_of_convex hconv h0).2 ?_
  let t : ℝ := ∑ i : Fin n, x i + 1
  have hsum_nn : 0 ≤ ∑ i : Fin n, x i :=
    Finset.sum_nonneg fun i _ ↦ (isExponentCone_piCone n).subset_positiveOrthant hx i
  have ht : 0 < t := by linarith
  refine ⟨t, t⁻¹ • x, ht.le, ⟨(piCone n).smul_mem (inv_pos.2 ht) hx, ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [inv_mul_le_iff₀ ht]; linarith
  · rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- Condition `(A1)` holds for `Γ_π` with anchor index `I = {0}` and `m_{0,k} = 4`. -/
theorem hasAnchorConditionA1_piCone (n : ℕ) [NeZero n] :
    HasAnchorConditionA1 (piCone n) {(0 : Fin n)} :=
  ⟨by rintro i rfl; exact single_zero_mem_piCone n,
   by rintro i rfl k _; exact ⟨4, by norm_num, four_single_zero_add_mem_piCone k⟩⟩

/-- Condition `(A2)` holds for `Γ_π` with anchor index `I = {0}` by transcendence of `π`. -/
theorem hasAnchorConditionA2_piCone (n : ℕ) [NeZero n] :
    HasAnchorConditionA2 (piCone n) (isExponentCone_piCone n).zero_mem {(0 : Fin n)} := by
  intro α hα hne; obtain ⟨δ, hδ, hsub⟩ := piCone_anchor_strict hα hne
  exact ⟨0, Set.mem_singleton 0, δ, hδ, hsub⟩

/-- The `Γ_π`-convex set `{z ∈ ℂⁿ : |z₀ - c| ≤ r, |z₀⁴ z_{j+1}| ≤ s_j}`. -/
def piPolydiscSet {n : ℕ} [NeZero n] (c : ℂ) (r : ℝ) (s : Fin (n - 1) → ℝ) :
    Set (Fin n → ℂ) :=
  {z : Fin n → ℂ | ‖z 0 - c‖ ≤ r ∧ ∀ j : Fin (n - 1), ‖z 0 ^ 4 * z (succFin j)‖ ≤ s j}

/-- `piPolydiscSet c r s` is compact for `0 < r < ‖c‖` and `s_j > 0`. -/
theorem isCompact_piPolydiscSet {n : ℕ} [NeZero n] {c : ℂ} {r : ℝ} {s : Fin (n - 1) → ℝ}
    (hr0 : 0 < r) (hrc : r < ‖c‖) (hs : ∀ j : Fin (n - 1), 0 < s j) :
    IsCompact (piPolydiscSet c r s) := by
  have hclosed : IsClosed (piPolydiscSet c r s) := by
    rw [show piPolydiscSet c r s = {z : Fin n → ℂ | ‖z 0 - c‖ ≤ r} ∩
        ⋂ j : Fin (n - 1), {z : Fin n → ℂ | ‖z 0 ^ 4 * z (succFin j)‖ ≤ s j} by
      ext z; simp [piPolydiscSet]]
    exact (isClosed_le ((continuous_apply 0).sub continuous_const).norm continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_le
        (((continuous_apply 0).pow 4).mul (continuous_apply (succFin j))).norm continuous_const)
  have hlow : 0 < ‖c‖ - r := sub_pos.2 hrc
  let R : ℝ := (r + ‖c‖) + ∑ j : Fin (n - 1), s j / (‖c‖ - r) ^ 4
  have hR : 0 ≤ R := add_nonneg (by linarith [norm_nonneg c])
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (hs j).le (pow_nonneg hlow.le 4))
  refine isCompact_of_isClosed_coord_le hclosed hR fun z hz i ↦ ?_
  have hz0_le : ‖z 0‖ ≤ r + ‖c‖ := by have := norm_sub_norm_le (z 0) c; linarith [hz.1]
  have hz0_ge : ‖c‖ - r ≤ ‖z 0‖ := by
    have := norm_sub_norm_le c (z 0); rw [norm_sub_rev] at this; linarith [hz.1]
  by_cases hi0 : i = 0
  · subst hi0
    have := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
      div_nonneg (hs j).le (pow_nonneg hlow.le 4)
    dsimp [R]; linarith
  · have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
    let j : Fin (n - 1) := ⟨(i : ℕ) - 1, by omega⟩
    have hj_eq : succFin j = i := Fin.ext (by change (j : ℕ) + 1 = (i : ℕ); dsimp [j]; omega)
    have hprod := hz.2 j; rw [hj_eq, norm_mul, norm_pow] at hprod
    have hzi_le : ‖z i‖ ≤ s j / (‖c‖ - r) ^ 4 := (le_div_iff₀ (pow_pos hlow 4)).2 <| by
      nlinarith [pow_le_pow_left₀ hlow.le hz0_ge 4, norm_nonneg (z i)]
    have hle_sum := Finset.single_le_sum (f := fun l ↦ s l / (‖c‖ - r) ^ 4)
      (fun l _ ↦ div_nonneg (hs l).le (pow_nonneg hlow.le 4)) (Finset.mem_univ j)
    dsimp [R]; linarith

/-- `piPolydiscSet c r s` is `Γ_π`-convex. -/
theorem isAlgConvex_piPolydiscSet {n : ℕ} [NeZero n] (c : ℂ) (r : ℝ) (s : Fin (n - 1) → ℝ) :
    IsAlgConvex (polyCone (piCone n) (isExponentCone_piCone n).zero_mem)
      (piPolydiscSet c r s) := by
  let g : Fin n → (Fin n →₀ ℕ) := fun i ↦
    if i = 0 then Finsupp.single 0 1 else 4 • Finsupp.single 0 1 + Finsupp.single i 1
  refine isAlgConvex_of_monomialMap_preimage (g := g) (fun i ↦ ?_)
    ((TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 0 - C c) r).inter
      (TauCeti.isPolynomiallyConvex_iInter fun j ↦
        TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X (succFin j)) (s j))) ?_
  · dsimp only [g]; split_ifs with hi
    · subst hi; rw [toRealVec_single_one]; exact single_zero_mem_piCone n
    · rw [toRealVec_add, toRealVec_nsmul, toRealVec_single_one, toRealVec_single_one]
      exact four_single_zero_add_mem_piCone i
  · ext z
    have hg0 : eval z (monomial (g 0) (1 : ℂ)) = z 0 := by simp [g, eval_monomial]
    have hgsucc (j : Fin (n - 1)) :
        eval z (monomial (g (succFin j)) (1 : ℂ)) = z 0 ^ 4 * z (succFin j) := by
      rw [show monomial (g (succFin j)) (1 : ℂ) = X 0 ^ 4 * X (succFin j) by
        simp only [g, succFin_ne_zero j, ↓reduceIte, X, monomial_pow, one_pow,
          monomial_mul_monomial, mul_one], map_mul, map_pow, eval_X, eval_X]
    simp [piPolydiscSet, monomialMap_apply, hg0, hgsucc]

/-- `piPolydiscSet c r s` meets the intersection of all coordinate hyperplanes `{z_{j+1} = 0}`. -/
theorem exists_mem_piPolydiscSet_coord_zero {n : ℕ} [NeZero n] {c : ℂ} {r : ℝ}
    {s : Fin (n - 1) → ℝ} (hr0 : 0 < r) (hs : ∀ j : Fin (n - 1), 0 < s j) :
    ∃ z ∈ piPolydiscSet c r s, ∀ j : Fin (n - 1), z (succFin j) = 0 :=
  ⟨Pi.single 0 c,
   ⟨by simp [hr0.le], fun j ↦ by simp [Pi.single_eq_of_ne (succFin_ne_zero j), (hs j).le]⟩,
   fun j ↦ Pi.single_eq_of_ne (succFin_ne_zero j) c⟩

/-- **Example 5.5**: For `n ≥ 2`, the Oka--Weil property for `𝒫^{Γ_π}` holds
on every compact `Γ_π`-convex set `K ⊆ ℂⁿ`. -/
theorem hasOkaWeilProperty_piCone {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone (piCone n) (isExponentCone_piCone n).zero_mem) K) :
    HasOkaWeilProperty (piCone n) (isExponentCone_piCone n).zero_mem K := by
  have hIuniv : ({(0 : Fin n)} : Set (Fin n)) ≠ Set.univ := fun h ↦ by
    have hmem : (⟨1, by omega⟩ : Fin n) ∈ ({(0 : Fin n)} : Set (Fin n)) :=
      h.symm ▸ Set.mem_univ _
    simp [Fin.ext_iff] at hmem
  obtain ⟨B₀, hB₀_le, hB₀_fg, hB₀_cpt⟩ := anchor_theorem_part_b (isExponentCone_piCone n)
    hIuniv (hasAnchorConditionA1_piCone n) (hasAnchorConditionA2_piCone n) hK hKconv
  exact hasOkaWeilProperty_of_exists_fg_compact_algHull (isExponentCone_piCone n) hK hKconv
    ⟨B₀, hB₀_fg, hB₀_le, hB₀_cpt⟩

/-- **Example 5.5**: For `n ≥ 2`, `0 < r < ‖c‖`, and `s_j > 0`, the Oka--Weil
property for `𝒫^{Γ_π}` holds on `piPolydiscSet c r s`. -/
theorem hasOkaWeilProperty_piPolydiscSet {n : ℕ} (hn : 2 ≤ n) [NeZero n]
    {c : ℂ} {r : ℝ} {s : Fin (n - 1) → ℝ}
    (hr0 : 0 < r) (hrc : r < ‖c‖) (hs : ∀ j : Fin (n - 1), 0 < s j) :
    HasOkaWeilProperty (piCone n) (isExponentCone_piCone n).zero_mem (piPolydiscSet c r s) :=
  hasOkaWeilProperty_piCone hn (isCompact_piPolydiscSet hr0 hrc hs)
    (isAlgConvex_piPolydiscSet c r s)

end PiConeExample

/-! ### Block Restriction, Conditions `(B1)`--`(B2)`, and Proposition 5.6 -/

section BlockCriterion

variable {n : ℕ}

/-- Embed `ℝ^{|J|}` into `ℝⁿ` on coordinates in `J`, extended by `0` outside `J`. -/
noncomputable def embedFinset (J : Finset (Fin n)) (y : Fin J.card → ℝ) : Fin n → ℝ :=
  fun i ↦ if hi : i ∈ J then y (J.equivFin ⟨i, hi⟩) else 0

/-- Coordinate projection `ℂⁿ → ℂ^{|J|}` along `J.equivFin`. -/
noncomputable def coordProjFinset (J : Finset (Fin n)) (z : Fin n → ℂ) : Fin J.card → ℂ :=
  fun j ↦ z (J.equivFin.symm j).1

@[simp]
theorem coordProjFinset_apply (J : Finset (Fin n)) (z : Fin n → ℂ) (j : Fin J.card) :
    coordProjFinset J z j = z (J.equivFin.symm j).1 := rfl

private noncomputable def realProjFinset (J : Finset (Fin n)) (x : Fin n → ℝ) : Fin J.card → ℝ :=
  fun j ↦ x (J.equivFin.symm j).1

/-- Embed `Fin J.card →₀ ℕ` into `Fin n →₀ ℕ` by `J.equivFin.symm`. -/
noncomputable def embedFinsuppFinset (J : Finset (Fin n)) :
    (Fin J.card →₀ ℕ) →+ (Fin n →₀ ℕ) :=
  Finsupp.mapDomain.addMonoidHom fun j : Fin J.card ↦ (J.equivFin.symm j).1

/-- Pull back polynomials in `|J|` variables to `n` variables along `J.equivFin.symm`. -/
noncomputable def liftPolyFinset (J : Finset (Fin n)) :
    MvPolynomial (Fin J.card) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  MvPolynomial.rename fun j : Fin J.card ↦ (J.equivFin.symm j).1

/-- The coordinate slice `S_J = {y ∈ ℝ^{|J|} : embedFinset J y ∈ S}` (`Section 5`). -/
def sliceSet (J : Finset (Fin n)) (S : Set (Fin n → ℝ)) : Set (Fin J.card → ℝ) :=
  {y : Fin J.card → ℝ | embedFinset J y ∈ S}

private lemma embedFinset_zero (J : Finset (Fin n)) : embedFinset J 0 = 0 := by
  ext i; simp [embedFinset]

private lemma embedFinset_add (J : Finset (Fin n)) (y₁ y₂ : Fin J.card → ℝ) :
    embedFinset J (y₁ + y₂) = embedFinset J y₁ + embedFinset J y₂ := by
  ext i; by_cases hi : i ∈ J <;> simp [embedFinset, hi]

private lemma embedFinset_smul (J : Finset (Fin n)) (c : ℝ) (y : Fin J.card → ℝ) :
    embedFinset J (c • y) = c • embedFinset J y := by
  ext i; by_cases hi : i ∈ J <;> simp [embedFinset, hi]

private lemma realProjFinset_embedFinset (J : Finset (Fin n)) (y : Fin J.card → ℝ) :
    realProjFinset J (embedFinset J y) = y := by ext j; simp [realProjFinset, embedFinset]

private lemma continuous_embedFinset (J : Finset (Fin n)) : Continuous (embedFinset J) :=
  continuous_pi fun i ↦ by
    by_cases hi : i ∈ J
    · simp only [embedFinset, hi, ↓reduceDIte]; exact continuous_apply _
    · simp only [embedFinset, hi, ↓reduceDIte]; exact continuous_const

/-- If `0 ∈ S`, then `0 ∈ sliceSet J S`. -/
lemma zero_mem_sliceSet {J : Finset (Fin n)} {S : Set (Fin n → ℝ)}
    (hS0 : (0 : Fin n → ℝ) ∈ S) : (0 : Fin J.card → ℝ) ∈ sliceSet J S := by
  simpa [sliceSet, embedFinset_zero] using hS0

/-- If `S` is convex, then `sliceSet J S` is convex. -/
lemma convex_sliceSet {J : Finset (Fin n)} {S : Set (Fin n → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (sliceSet J S) := fun _ hy₁ _ hy₂ a b ha hb hab ↦ by
  change embedFinset J _ ∈ S; rw [embedFinset_add, embedFinset_smul, embedFinset_smul]
  exact hS hy₁ hy₂ ha hb hab

/-- If `S` is compact, then `sliceSet J S` is compact. -/
lemma isCompact_sliceSet {J : Finset (Fin n)} {S : Set (Fin n → ℝ)} (hScmp : IsCompact S) :
    IsCompact (sliceSet J S) := by
  obtain ⟨R, hR⟩ := hScmp.isBounded.subset_closedBall (0 : Fin n → ℝ)
  refine Metric.isCompact_of_isClosed_isBounded (hScmp.isClosed.preimage (continuous_embedFinset J))
    ((Metric.isBounded_iff_subset_closedBall 0).2 ⟨max 0 R, fun y hy ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_left 0 R)]; intro j
  have hmem : ‖embedFinset J y‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hy
  exact (by simpa [embedFinset] using norm_le_pi_norm (embedFinset J y) (J.equivFin.symm j).1 :
    ‖y j‖ ≤ ‖embedFinset J y‖).trans (hmem.trans (le_max_right 0 R))

/-- If `S ⊆ ℝ₊ⁿ`, then `sliceSet J S ⊆ ℝ₊^{|J|}`. -/
lemma sliceSet_subset_positiveOrthant {J : Finset (Fin n)} {S : Set (Fin n → ℝ)}
    (hSpos : S ⊆ positiveOrthant n) : sliceSet J S ⊆ positiveOrthant J.card :=
  fun _ hy j ↦ by simpa [embedFinset] using hSpos hy (J.equivFin.symm j).1

/-- Membership in `coneOfSet (sliceSet J S)` matches embedding into `coneOfSet S`. -/
lemma mem_coneOfSet_sliceSet_iff {J : Finset (Fin n)} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) {y : Fin J.card → ℝ} :
    y ∈ coneOfSet (sliceSet J S) ↔ embedFinset J y ∈ coneOfSet S := by
  rw [mem_coneOfSet_of_convex (convex_sliceSet hSconv) (zero_mem_sliceSet hS0),
    mem_coneOfSet_of_convex hSconv hS0]
  refine ⟨fun ⟨t, s, ht, hs, heq⟩ ↦ ⟨t, embedFinset J s, ht, hs, heq ▸ embedFinset_smul J t s⟩, ?_⟩
  rintro ⟨t, s, ht, hs, heq⟩; rcases ht.eq_or_lt with rfl | htpos
  · rw [zero_smul] at heq
    have hy0 : y = 0 := by rw [← realProjFinset_embedFinset J y, heq]; ext j; simp [realProjFinset]
    exact ⟨0, 0, le_rfl, zero_mem_sliceSet hS0, by simp [hy0]⟩
  · refine ⟨t, t⁻¹ • y, htpos.le, ?_, by rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]⟩
    change embedFinset J (t⁻¹ • y) ∈ S
    rwa [embedFinset_smul, heq, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]

private lemma embedFinsuppFinset_apply (J : Finset (Fin n)) (β : Fin J.card →₀ ℕ) (i : Fin n) :
    embedFinsuppFinset J β i = if hi : i ∈ J then β (J.equivFin ⟨i, hi⟩) else 0 := by
  let f : Fin J.card → Fin n := fun j ↦ (J.equivFin.symm j).1
  have hinj : Function.Injective f := Subtype.val_injective.comp J.equivFin.symm.injective
  simp only [embedFinsuppFinset, Finsupp.mapDomain.addMonoidHom_apply]
  by_cases hi : i ∈ J
  · rw [dite_eq_left hi]; conv_lhs => rw [show i = f (J.equivFin ⟨i, hi⟩) by simp [f]]
    exact Finsupp.mapDomain_apply_of_injective hinj β _
  · rw [dite_eq_right hi]
    exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ ↦ hi (hj ▸ (J.equivFin.symm j).2)

/-- `toRealVec` intertwines `embedFinsuppFinset J` with `embedFinset J`. -/
lemma toRealVec_embedFinsuppFinset (J : Finset (Fin n)) (β : Fin J.card →₀ ℕ) :
    toRealVec (embedFinsuppFinset J β) = embedFinset J (toRealVec β) := by
  ext i; simp only [toRealVec_apply, embedFinsuppFinset_apply, embedFinset]; split_ifs <;> simp

/-- `embedFinsuppFinset J` recovers multi-indices supported inside `J` from `comapDomain`. -/
lemma embedFinsuppFinset_comapDomain (J : Finset (Fin n)) (α : Fin n →₀ ℕ)
    (hsupp : ∀ i ∉ J, α i = 0) :
    embedFinsuppFinset J (α.comapDomain (fun j : Fin J.card ↦ (J.equivFin.symm j).1)
      (Subtype.val_injective.comp J.equivFin.symm.injective).injOn) = α := by
  ext i; rw [embedFinsuppFinset_apply]; by_cases hi : i ∈ J <;> simp [hi, hsupp]

/-- Evaluating `liftPolyFinset J Q` at `z` equals evaluating `Q` at `coordProjFinset J z`. -/
lemma eval_liftPolyFinset (J : Finset (Fin n)) (Q : MvPolynomial (Fin J.card) ℂ)
    (z : Fin n → ℂ) : eval z (liftPolyFinset J Q) = eval (coordProjFinset J z) Q := by
  simp [liftPolyFinset, eval_rename]; rfl

/-- `liftPolyFinset J` maps `𝒫^{S_J}` into `𝒫^S`. -/
lemma liftPolyFinset_mem_polyCone {J : Finset (Fin n)} {S : Set (Fin n → ℝ)}
    (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S) {Q : MvPolynomial (Fin J.card) ℂ}
    (hQ : Q ∈ polyCone (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0))) :
    liftPolyFinset J Q ∈ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0) := by
  refine mem_polyCone_iff.2 fun α hα ↦ ?_; rw [Q.as_sum, map_sum] at hα
  obtain ⟨β, hβQ, hαβ⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hα)
  rw [show liftPolyFinset J (monomial β (Q.coeff β)) =
      monomial (embedFinsuppFinset J β) (Q.coeff β) by
    simp [liftPolyFinset, embedFinsuppFinset, rename_monomial], support_monomial] at hαβ
  split_ifs at hαβ with hc0
  · simp at hαβ
  · simp only [Finset.mem_singleton] at hαβ; subst hαβ
    rw [toRealVec_embedFinsuppFinset, ← mem_coneOfSet_sliceSet_iff hSconv hS0]
    exact (mem_polyCone_iff.1 hQ) β hβQ

/-- **Condition `(B1)` (`Section 5`)**: `M_J = M_Γ ∩ ℝ^J` spans `ℝ^J`. -/
def HasBlockConditionB1 (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (J : Finset (Fin n)) : Prop :=
  Submodule.span ℝ
    (toRealVec '' {α ∈ coneMonoid Γ h0 | toRealVec α ∈ coordSubspace (J : Set (Fin n))}) =
    coordSubmodule (J : Set (Fin n))

/-- **Condition `(B2)` (`Section 5`)**: For every `k ∉ J` there exists `α^{(k)} ∈ M_Γ` supported
in `J ∪ {k}` with `α^{(k)}_k > 0`. -/
def HasBlockConditionB2 (Γ : ConvexCone ℝ (Fin n → ℝ)) (h0 : (0 : Fin n → ℝ) ∈ Γ)
    (J : Finset (Fin n)) : Prop :=
  ∀ k ∉ J, ∃ α ∈ coneMonoid Γ h0,
    toRealVec α ∈ coordSubspace (insert k (J : Set (Fin n))) ∧ 0 < α k

private lemma nonempty_interior_coneOfSet_sliceSet_of_hasBlockConditionB1
    {S : Set (Fin n → ℝ)} (hSconv : Convex ℝ S) (hS0 : (0 : Fin n → ℝ) ∈ S)
    (hSpos : S ⊆ positiveOrthant n) {J : Finset (Fin n)}
    (hB1 : HasBlockConditionB1 (coneOfSet S) (ConvexCone.subset_hull hS0) J) :
    (interior (coneOfSet (sliceSet J S) : Set (Fin J.card → ℝ))).Nonempty := by
  let ΓJ := coneOfSet (sliceSet J S)
  have h0J : (0 : Fin J.card → ℝ) ∈ ΓJ := ConvexCone.subset_hull (zero_mem_sliceSet hS0)
  have hΓJ : IsExponentCone ΓJ :=
    isExponentCone_coneOfSet (zero_mem_sliceSet (J := J) hS0)
      (sliceSet_subset_positiveOrthant (J := J) hSpos)
  let z1 : Fin J.card → ℂ := fun _ ↦ 1
  have hsupp : supportIndices z1 = Set.univ := by ext j; simp [z1]
  have hspan_J : Submodule.span ℝ (toRealVec '' (coneMonoid ΓJ h0J : Set (Fin J.card →₀ ℕ))) =
      ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ ?_
    have hy_coord : embedFinset J y ∈ coordSubmodule (J : Set (Fin n)) := fun i hi ↦ by
      simp only [embedFinset]; exact dite_eq_right (fun h ↦ hi h)
    rw [← hB1, Finsupp.mem_span_iff_linearCombination] at hy_coord; obtain ⟨c, hc⟩ := hy_coord
    rw [(realProjFinset_embedFinset J y).symm, ← hc, Finsupp.linearCombination_apply, Finsupp.sum,
      show realProjFinset J (∑ a ∈ c.support, c a • a.1) =
        ∑ a ∈ c.support, c a • realProjFinset J a.1 by
          ext j; simp [realProjFinset, Finset.sum_apply]]
    refine sum_mem fun u _ ↦ ?_; rcases u.2 with ⟨α, ⟨hαΓ, hαJ⟩, hu_eq⟩
    let β : Fin J.card →₀ ℕ := α.comapDomain (fun j : Fin J.card ↦ (J.equivFin.symm j).1)
      (Subtype.val_injective.comp J.equivFin.symm.injective).injOn
    have hβ_embed : embedFinsuppFinset J β = α :=
      embedFinsuppFinset_comapDomain J α fun i hi ↦ Nat.cast_eq_zero.1 (hαJ i hi)
    have hβ_mem : β ∈ coneMonoid ΓJ h0J := by
      rw [mem_coneMonoid_iff]; change toRealVec β ∈ coneOfSet (sliceSet J S)
      rwa [mem_coneOfSet_sliceSet_iff hSconv hS0, ← toRealVec_embedFinsuppFinset, hβ_embed]
    rw [← hu_eq, ← hβ_embed, toRealVec_embedFinsuppFinset, realProjFinset_embedFinset]
    exact Submodule.smul_mem _ (c u) (Submodule.subset_span ⟨β, hβ_mem, rfl⟩)
  obtain ⟨β, hβ, _⟩ := mem_goodLocus_iff.1 <| (mem_goodLocusCone_iff_span_and_extension hΓJ).2
    ⟨by have hset : {α ∈ coneMonoid ΓJ h0J | toRealVec α ∈ coordSubspace (supportIndices z1)} =
          (coneMonoid ΓJ h0J : Set (Fin J.card →₀ ℕ)) := by ext α; simp [hsupp]
        have htop : coordSubmodule (Set.univ : Set (Fin J.card)) = ⊤ :=
          eq_top_iff.2 fun _ _ i hi ↦ absurd (Set.mem_univ i) hi
        rw [hset, hspan_J, ← coordSubmodule_eq_span_single, hsupp, htop],
     fun j hj ↦ absurd (Set.mem_univ j) (hsupp ▸ hj)⟩
  exact nonempty_interior_of_nonempty_goodExponentsCone ⟨β, hβ⟩

/-- **Proposition 5.6 (`\label{prop:block}`, Block criterion)**: Let `S ⊆ ℝ₊ⁿ` be compact convex
with `0 ∈ S`, `J ⊆ {1, …, n}` (generalizing `∅ ≠ J ⊊ {1, …, n}`), assume `(B1)` and `(B2)`, and
assume that the `S_J`-hull `H_J` of `pr_J(K)` is a compact subset of `(ℂ*)^J`. Then `K̂^ℬ` is
compact for some finitely generated monomial algebra `ℬ ⊆ 𝒫^S`; in particular, if `K` is
`S`-convex, the Oka--Weil property holds on `K`. -/
theorem block_criterion (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin n → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {J : Finset (Fin n)}
    (hB1 : HasBlockConditionB1 (coneOfSet S) (ConvexCone.subset_hull hS0) J)
    (hB2 : HasBlockConditionB2 (coneOfSet S) (ConvexCone.subset_hull hS0) J)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hHJ_cpt : IsCompact (algHull (polyCone (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0))) (coordProjFinset J '' K)))
    (hHJ_torus : algHull (polyCone (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0))) (coordProjFinset J '' K) ⊆
      {w : Fin J.card → ℂ | ∀ j : Fin J.card, w j ≠ 0}) :
    (∃ B ≤ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0),
      IsFGMonomialAlgebra B ∧ IsCompact (algHull B K)) ∧
    (IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K →
      HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K) := by
  classical
  suffices hres : ∃ B ≤ polyCone (coneOfSet S) (ConvexCone.subset_hull hS0),
      IsFGMonomialAlgebra B ∧ IsCompact (algHull B K) from
    ⟨hres, fun hKconv ↦ by
      obtain ⟨B, hle, hfg, hcpt⟩ := hres
      exact hasOkaWeilProperty_of_exists_fg_compact_algHull
        (isExponentCone_coneOfSet hS0 hSpos) hK hKconv ⟨B, hfg, hle, hcpt⟩⟩
  let Γ := coneOfSet S; have hS0' : (0 : Fin n → ℝ) ∈ Γ := ConvexCone.subset_hull hS0
  let SJ := sliceSet J S; let ΓJ := coneOfSet SJ
  have hSJ0 : (0 : Fin J.card → ℝ) ∈ SJ := zero_mem_sliceSet hS0
  have hSJ0' : (0 : Fin J.card → ℝ) ∈ ΓJ := ConvexCone.subset_hull hSJ0
  obtain ⟨⟨βJ, hβJ_good, hβJ_pos, qJ, hqJ_mem, hcertJ⟩, _⟩ :=
    torus_corona_certificate_and_finite_stage hSig (isCompact_sliceSet hScmp)
      (convex_sliceSet hSconv) hSJ0 (sliceSet_subset_positiveOrthant hSpos)
      (nonempty_interior_coneOfSet_sliceSet_of_hasBlockConditionB1 hSconv hS0 hSpos hB1)
      hHJ_cpt hHJ_torus (algHull_algHull (polyCone ΓJ hSJ0') (coordProjFinset J '' K))
  let β := embedFinsuppFinset J βJ
  let β_plus (j : Fin J.card) := embedFinsuppFinset J (βJ + Finsupp.single j 1)
  let q := liftPolyFinset J qJ
  have hq_mem : q ∈ polyCone Γ hS0' := liftPolyFinset_mem_polyCone hSconv hS0 hqJ_mem
  choose αk hαk_mem hαk_supp hαk_pos using fun (k : Fin n) (hk : k ∉ J) ↦ hB2 k hk
  let outsideFinset : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k ∉ J
  have hout_mem (k : outsideFinset) : k.1 ∉ J := (Finset.mem_filter.1 k.2).2
  let G : Finset (Fin n →₀ ℕ) := insert 0 (insert β ((Finset.univ.image β_plus) ∪
    (q.support ∪ outsideFinset.attach.image fun k ↦ αk k.1 (hout_mem k))))
  let B := adjoinFinset G
  refine ⟨B, adjoin_finset_le_polyCone fun γ hγ ↦ ?_, fgMonomialAlgebra_of_finset G, ?_⟩
  · simp only [G, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hγ
    rcases hγ with rfl | rfl | ⟨j, rfl⟩ | hγq | ⟨k, _, rfl⟩
    · simpa using hS0'
    · rw [toRealVec_embedFinsuppFinset, ← mem_coneOfSet_sliceSet_iff hSconv hS0]
      exact (mem_goodExponentsCone_iff.1 hβJ_good).1
    · rw [toRealVec_embedFinsuppFinset, ← mem_coneOfSet_sliceSet_iff hSconv hS0]
      exact (mem_goodExponentsCone_iff.1 hβJ_good).2 j
    · exact (mem_polyCone_iff.1 hq_mem) γ hγq
    · exact hαk_mem k.1 (hout_mem k)
  · rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact isCompact_algHull_empty _
    · choose Cα hCα_pos hCα using fun k : outsideFinset ↦ exists_sup_bound_on_compact hK hKne
        (fun z ↦ ‖eval z (monomial (αk k.1 (hout_mem k)) (1 : ℂ))‖) (continuous_eval _).norm
      have hq_mem_B : q ∈ B := poly_mem_adjoin_finset fun γ hγ ↦ by simp [G, hγ]
      have hmβ : monomial β (1 : ℂ) = liftPolyFinset J (monomial βJ (1 : ℂ)) := by
        simp [β, liftPolyFinset, embedFinsuppFinset, rename_monomial]
      have hmβp (j : Fin J.card) :
          monomial (β_plus j) (1 : ℂ) =
            liftPolyFinset J (monomial (βJ + Finsupp.single j 1) (1 : ℂ)) := by
        simp [β_plus, liftPolyFinset, embedFinsuppFinset, rename_monomial]
      obtain ⟨c_low, M_up, hc_low_pos, hM_pos, hbnd⟩ := corona_algHull_bounds hKne hHJ_cpt
        (subset_algHull _ _) hβJ_pos hcertJ
        (B.sub_mem B.one_mem (B.mul_mem
          (monomial_mem_adjoin_finset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
          hq_mem_B)) hq_mem_B
        (fun u ↦ by rw [map_sub, map_one, map_mul, hmβ, eval_liftPolyFinset, eval_liftPolyFinset])
        (fun u ↦ eval_liftPolyFinset J qJ u)
        (p_step := fun j ↦ monomial (β_plus j) (1 : ℂ))
        (fun _ ↦ monomial_mem_adjoin_finset (by simp [G]))
        (fun j u ↦ by rw [hmβp j, eval_liftPolyFinset])
      let term (k : outsideFinset) : ℝ :=
        (Cα k / ∏ i ∈ J, c_low ^ (αk k.1 (hout_mem k) i)) ^
          ((1 : ℝ) / (αk k.1 (hout_mem k) k.1 : ℝ))
      have hterm_nn (k : outsideFinset) : 0 ≤ term k := Real.rpow_nonneg
        (div_nonneg (hCα_pos k).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hc_low_pos.le _)) _
      let R_out : ℝ := ∑ k : outsideFinset, term k
      have hR_out : 0 ≤ R_out := Finset.sum_nonneg fun k _ ↦ hterm_nn k
      refine isCompact_algHull_of_coord_le (by positivity : 0 ≤ M_up + R_out) fun z hz i ↦ ?_
      by_cases hiJ : i ∈ J
      · rw [show z i = coordProjFinset J z (J.equivFin ⟨i, hiJ⟩) by simp]
        exact ((hbnd z hz _).2).trans (le_add_of_nonneg_right hR_out)
      · let k : outsideFinset := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hiJ⟩⟩
        let α := αk k.1 (hout_mem k)
        have heval_α : ‖eval z (monomial α (1 : ℂ))‖ = ‖z i‖ ^ (α i) * ∏ l ∈ J, ‖z l‖ ^ (α l) := by
          rw [eval_monomial, one_mul, Finsupp.prod_of_support_subset _ (s := insert i J)
            (fun l hl ↦ by
              by_contra hnot
              exact Finsupp.mem_support_iff.1 hl (Nat.cast_eq_zero.1
                (hαk_supp k.1 (hout_mem k) l fun h ↦ hnot (Finset.mem_insert.2 (by
                  simpa [k] using h)))))
            _ (fun _ _ ↦ pow_zero _), Finset.prod_insert hiJ, norm_mul, norm_prod]
          simp [norm_pow]
        have hJprod_pos : 0 < ∏ l ∈ J, c_low ^ (α l) :=
          Finset.prod_pos fun _ _ ↦ pow_pos hc_low_pos _
        have hJprod_le : ∏ l ∈ J, c_low ^ (α l) ≤ ∏ l ∈ J, ‖z l‖ ^ (α l) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hc_low_pos.le _) fun l hl ↦ by
            rw [show z l = coordProjFinset J z (J.equivFin ⟨l, hl⟩) by simp]
            exact pow_le_pow_left₀ hc_low_pos.le (hbnd z hz _).1 _
        have hzi_pow : ‖z i‖ ^ (α i) ≤ Cα k / ∏ l ∈ J, c_low ^ (α l) :=
          (le_div_iff₀ hJprod_pos).2 <| by
            have hb := (mem_algHull_iff.1 hz) _ (monomial_mem_adjoin_finset (by simp [G]))
              (Cα k) (hCα k)
            nlinarith [heval_α, pow_nonneg (norm_nonneg (z i)) (α i)]
        have hαi_pos : 0 < α i := hαk_pos k.1 (hout_mem k)
        refine (le_of_pow_le_pow_left₀ hαi_pos.ne' (hterm_nn k) (hzi_pow.trans_eq ?_)).trans
          ((Finset.single_le_sum (fun m _ ↦ hterm_nn m) (Finset.mem_univ k)).trans
            (le_add_of_nonneg_left hM_pos.le))
        dsimp only [term, k, α]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hCα_pos _).le hJprod_pos.le),
          one_div_mul_cancel (Nat.cast_ne_zero.2 hαi_pos.ne'), Real.rpow_one]

/-- **Proposition 5.6 (`\label{prop:block}`, Oka--Weil conclusion)**: Under the hypotheses of
`block_criterion`, if `K` is `S`-convex, then the Oka--Weil property for `𝒫^S` holds on `K`. -/
theorem hasOkaWeilProperty_of_block_criterion (hSig : SigurdardottirTorusOkaWeilProp)
    {S : Set (Fin n → ℝ)} (hScmp : IsCompact S) (hSconv : Convex ℝ S)
    (hS0 : (0 : Fin n → ℝ) ∈ S) (hSpos : S ⊆ positiveOrthant n)
    {J : Finset (Fin n)}
    (hB1 : HasBlockConditionB1 (coneOfSet S) (ConvexCone.subset_hull hS0) J)
    (hB2 : HasBlockConditionB2 (coneOfSet S) (ConvexCone.subset_hull hS0) J)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hHJ_cpt : IsCompact (algHull (polyCone (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0))) (coordProjFinset J '' K)))
    (hHJ_torus : algHull (polyCone (coneOfSet (sliceSet J S))
      (ConvexCone.subset_hull (zero_mem_sliceSet hS0))) (coordProjFinset J '' K) ⊆
      {w : Fin J.card → ℂ | ∀ j : Fin J.card, w j ≠ 0})
    (hKconv : IsAlgConvex (polyCone (coneOfSet S) (ConvexCone.subset_hull hS0)) K) :
    HasOkaWeilProperty (coneOfSet S) (ConvexCone.subset_hull hS0) K :=
  (block_criterion hSig hScmp hSconv hS0 hSpos hB1 hB2 hK hHJ_cpt hHJ_torus).2 hKconv

end BlockCriterion

/-! ### Example 5.7: Cone Without Coordinate Axes -/

section BlockConeExample

/-- **Example 5.7**: `blockCone` has nonempty interior in `ℝ³`. -/
theorem nonempty_interior_blockCone :
    (interior (blockCone : Set (Fin 3 → ℝ))).Nonempty := by
  refine ⟨![5, 2, 1], mem_interior.2 ⟨Metric.ball (![5, 2, 1] : Fin 3 → ℝ) (1 / 10),
    fun x hx ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
  have hc (i : Fin 3) : |x i - (![5, 2, 1] : Fin 3 → ℝ) i| < 1 / 10 := by
    simpa [Real.dist_eq] using (dist_le_pi_dist x (![5, 2, 1] : Fin 3 → ℝ) i).trans_lt hx
  have h0 := abs_sub_lt_iff.1 (hc 0); have h1 := abs_sub_lt_iff.1 (hc 1)
  have h2 := abs_sub_lt_iff.1 (hc 2)
  change x 0 - 5 < 1 / 10 ∧ 5 - x 0 < 1 / 10 at h0
  change x 1 - 2 < 1 / 10 ∧ 2 - x 1 < 1 / 10 at h1
  change x 2 - 1 < 1 / 10 ∧ 1 - x 2 < 1 / 10 at h2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hsq : (11 / 10 : ℝ) ^ 2 ≤ x 0 * x 1 := by nlinarith
  have hsqrt : (11 / 10 : ℝ) ≤ Real.sqrt (x 0 * x 1) := by
    calc (11 / 10 : ℝ) = Real.sqrt ((11 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt (x 0 * x 1) := Real.sqrt_le_sqrt hsq
  linarith

private lemma blockCone_boundary_proportional {a b : Fin 3 → ℝ}
    (ha : a ∈ blockCone) (hb : b ∈ blockCone)
    (hbd : (a + b) 2 = Real.sqrt ((a + b) 0 * (a + b) 1)) :
    a 0 * b 1 = b 0 * a 1 := by
  simp only [Pi.add_apply] at hbd
  have hsqrt_le : Real.sqrt (a 0 * a 1) + Real.sqrt (b 0 * b 1) ≤
      Real.sqrt ((a 0 + b 0) * (a 1 + b 1)) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      Real.sqrt_le_sqrt_iff (mul_nonneg (add_nonneg ha.1 hb.1) (add_nonneg ha.2.1 hb.2.1)),
      add_sq, Real.sq_sqrt (mul_nonneg ha.1 ha.2.1), Real.sq_sqrt (mul_nonneg hb.1 hb.2.1),
      mul_assoc, ← Real.sqrt_mul (mul_nonneg ha.1 ha.2.1)]
    have hmul : Real.sqrt (a 0 * a 1 * (b 0 * b 1)) =
        Real.sqrt (a 0 * b 1) * Real.sqrt (b 0 * a 1) := by
      rw [← Real.sqrt_mul (mul_nonneg ha.1 hb.2.1)]; congr 1; ring
    have h2 := two_mul_le_add_sq (Real.sqrt (a 0 * b 1)) (Real.sqrt (b 0 * a 1))
    rw [Real.sq_sqrt (mul_nonneg ha.1 hb.2.1), Real.sq_sqrt (mul_nonneg hb.1 ha.2.1)] at h2
    nlinarith
  have heq : Real.sqrt (a 0 * a 1) + Real.sqrt (b 0 * b 1) =
      Real.sqrt ((a 0 + b 0) * (a 1 + b 1)) :=
    le_antisymm hsqrt_le (by linarith [ha.2.2.2.2.2, hb.2.2.2.2.2])
  have hsq := congr_arg (fun t : ℝ ↦ t ^ 2) heq
  have hmul : Real.sqrt (a 0 * a 1 * (b 0 * b 1)) =
      Real.sqrt (a 0 * b 1) * Real.sqrt (b 0 * a 1) := by
    rw [← Real.sqrt_mul (mul_nonneg ha.1 hb.2.1)]; congr 1; ring
  rw [Real.sq_sqrt (mul_nonneg (add_nonneg ha.1 hb.1) (add_nonneg ha.2.1 hb.2.1)), add_sq,
    Real.sq_sqrt (mul_nonneg ha.1 ha.2.1), Real.sq_sqrt (mul_nonneg hb.1 hb.2.1),
    mul_assoc, ← Real.sqrt_mul (mul_nonneg ha.1 ha.2.1), hmul, ← mul_assoc] at hsq
  have hmid : Real.sqrt (a 0 * b 1) = Real.sqrt (b 0 * a 1) := by
    have hdiff : (Real.sqrt (a 0 * b 1) - Real.sqrt (b 0 * a 1)) ^ 2 = 0 := by
      nlinarith [Real.sq_sqrt (mul_nonneg ha.1 hb.2.1), Real.sq_sqrt (mul_nonneg hb.1 ha.2.1),
        sub_sq (Real.sqrt (a 0 * b 1)) (Real.sqrt (b 0 * a 1))]
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hdiff)
  have hsq2 := congr_arg (fun t : ℝ ↦ t ^ 2) hmid
  rwa [Real.sq_sqrt (mul_nonneg ha.1 hb.2.1), Real.sq_sqrt (mul_nonneg hb.1 ha.2.1)] at hsq2

/-- **Example 5.7**: `blockCone` is not a polyhedral cone. -/
theorem not_isPolyhedralCone_blockCone :
    ¬ IsPolyhedralCone (blockCone : Set (Fin 3 → ℝ)) := by
  rintro ⟨m, v, hC⟩
  have hv : ∀ i : Fin m, v i ∈ blockCone := fun i ↦ by
    rw [← SetLike.mem_coe, hC]; exact ConvexCone.subset_hull ⟨i, rfl⟩
  let u (k : ℕ) : ℝ := (3 : ℝ) / 2 + 1 / (5 * ((k : ℝ) + 1))
  let r (k : ℕ) : Fin 3 → ℝ := ![u k ^ 2, 1, u k]
  have hu_bounds (k : ℕ) : (3 : ℝ) / 2 < u k ∧ u k ≤ 17 / 10 := by
    have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpos : (0 : ℝ) < 1 / (5 * ((k : ℝ) + 1)) := by positivity
    have hle : 1 / (5 * ((k : ℝ) + 1)) ≤ 1 / 5 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hr_mem (k : ℕ) : r k ∈ blockCone := by
    obtain ⟨hlo, hhi⟩ := hu_bounds k
    refine ⟨sq_nonneg _, zero_le_one, by dsimp [r]; linarith, ?_, ?_, ?_⟩
    · change 2 * 1 ≤ u k ^ 2; nlinarith
    · change u k ^ 2 ≤ 3 * 1; nlinarith
    · change u k ≤ Real.sqrt (u k ^ 2 * 1); rw [mul_one, Real.sqrt_sq (by linarith)]
  have hr_bd (k : ℕ) : r k 2 = Real.sqrt (r k 0 * r k 1) := by
    have hpos := (hu_bounds k).1
    change u k = Real.sqrt (u k ^ 2 * 1); rw [mul_one, Real.sqrt_sq (by linarith)]
  have hmem_comb : ∀ k : ℕ, ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ r k = ∑ i, c i • v i := by
    intro k
    let Kcone : ConvexCone ℝ (Fin 3 → ℝ) :=
      { carrier := {x | ∃ c : Fin m → ℝ, (∀ i, 0 ≤ c i) ∧ x = ∑ i, c i • v i}
        smul_mem' := fun a ha _ ⟨c, hc, hx⟩ ↦ ⟨fun i ↦ a * c i,
          fun i ↦ mul_nonneg ha.le (hc i), by rw [hx, Finset.smul_sum]; simp [smul_smul]⟩
        add_mem' := fun _ ⟨c₁, hc₁, hx₁⟩ _ ⟨c₂, hc₂, hx₂⟩ ↦ ⟨fun i ↦ c₁ i + c₂ i,
          fun i ↦ add_nonneg (hc₁ i) (hc₂ i), by
            rw [hx₁, hx₂, ← Finset.sum_add_distrib]; simp [add_smul]⟩ }
    refine (ConvexCone.hull_min (s := Set.range v) (C := Kcone) ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
    · rw [← SetLike.mem_coe, ← hC]; exact hr_mem k
  have hex_idx : ∀ k : ℕ, ∃ i : Fin m, 0 < v i 1 ∧ v i 0 = u k ^ 2 * v i 1 := by
    intro k; obtain ⟨c, hc, hrk⟩ := hmem_comb k
    have hex1 : ∃ i, 0 < c i * v i 1 := by
      by_contra hall; push Not at hall
      have hsum1 : r k 1 = ∑ i, c i * v i 1 := by rw [hrk]; simp
      linarith [show r k 1 = 1 from rfl,
        (Finset.sum_nonpos fun i _ ↦ hall i : ∑ i : Fin m, c i * v i 1 ≤ 0)]
    obtain ⟨i, hci_vi⟩ := hex1
    have hci_pos : 0 < c i := lt_of_le_of_ne (hc i) fun h0 ↦ by simp [← h0] at hci_vi
    have hvi1 : 0 < v i 1 := (mul_pos_iff_of_pos_left hci_pos).1 hci_vi
    refine ⟨i, hvi1, ?_⟩
    let a : Fin 3 → ℝ := c i • v i
    let b : Fin 3 → ℝ := ∑ l ∈ Finset.univ.erase i, c l • v l
    have hab_eq : a + b = r k := by
      dsimp [a, b]
      rw [Finset.add_sum_erase Finset.univ (fun l ↦ c l • v l) (Finset.mem_univ i), ← hrk]
    have hb_mem : b ∈ blockCone := by
      have hsub_cone : ∀ t : Finset (Fin m), (∑ l ∈ t, c l • v l) ∈ blockCone := by
        intro t; induction t using Finset.induction_on with
        | empty => simpa using isExponentCone_blockCone.zero_mem
        | insert l t' hl ih =>
          rw [Finset.sum_insert hl]; rcases (hc l).eq_or_lt with h0 | hpos
          · simp [← h0, ih]
          · exact blockCone.add_mem (blockCone.smul_mem hpos (hv l)) ih
      exact hsub_cone _
    have hprop := blockCone_boundary_proportional
      (blockCone.smul_mem hci_pos (hv i)) hb_mem (by rw [hab_eq]; exact hr_bd k)
    have hprop2 : a 0 * r k 1 = r k 0 * a 1 := by
      rw [show r k 1 = a 1 + b 1 by rw [← hab_eq]; rfl,
        show r k 0 = a 0 + b 0 by rw [← hab_eq]; rfl]
      nlinarith
    dsimp [a] at hprop2
    simp only [show r k 1 = 1 from rfl, show r k 0 = u k ^ 2 from rfl, mul_one] at hprop2
    exact mul_left_cancel₀ hci_pos.ne' (by linarith)
  choose f hf1 hfeq using hex_idx
  obtain ⟨k₁, k₂, hne, hfk⟩ := Finite.exists_ne_map_eq_of_infinite f
  have h1 := hfeq k₁; have h2 := hfeq k₂; rw [hfk] at h1
  have hsq : u k₁ ^ 2 = u k₂ ^ 2 := mul_right_cancel₀ (hf1 k₂).ne' (h1.symm.trans h2)
  have hu_eq : u k₁ = u k₂ := by
    nlinarith [(hu_bounds k₁).1, (hu_bounds k₂).1]
  have hk_eq : (k₁ : ℝ) = (k₂ : ℝ) := by
    have hinv : 1 / (5 * ((k₁ : ℝ) + 1)) = 1 / (5 * ((k₂ : ℝ) + 1)) := by
      dsimp [u] at hu_eq; linarith
    have hden : 5 * ((k₁ : ℝ) + 1) = 5 * ((k₂ : ℝ) + 1) := by
      simpa using congr_arg Inv.inv hinv
    linarith
  exact hne (Nat.cast_injective hk_eq)

/-- Compact convex cross-section `S = blockCone ∩ {x : x₀ + x₁ + x₂ ≤ 1}` generating `blockCone`. -/
noncomputable def blockConeCap : Set (Fin 3 → ℝ) :=
  {x ∈ (blockCone : Set (Fin 3 → ℝ)) | x 0 + x 1 + x 2 ≤ 1}

/-- Zero lies in `blockConeCap`. -/
theorem zero_mem_blockConeCap : (0 : Fin 3 → ℝ) ∈ blockConeCap :=
  ⟨isExponentCone_blockCone.zero_mem, by simp⟩

private lemma blockConeCap_subset_positiveOrthant : blockConeCap ⊆ positiveOrthant 3 :=
  fun _ hx ↦ isExponentCone_blockCone.subset_positiveOrthant hx.1

private lemma convex_blockConeCap : Convex ℝ blockConeCap := by
  have hlin : IsLinearMap ℝ (fun x : Fin 3 → ℝ ↦ x 0 + x 1 + x 2) :=
    { map_add := fun x y ↦ by simp; ring
      map_smul := fun c x ↦ by simp; ring }
  exact blockCone.convex.inter (convex_halfSpace_le hlin 1)

private lemma isCompact_blockConeCap : IsCompact blockConeCap := by
  have hcl : IsClosed blockConeCap := by
    change IsClosed ((blockCone : Set (Fin 3 → ℝ)) ∩ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 ≤ 1})
    exact isClosed_blockCone.inter
      (isClosed_le (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
        continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℝ)]; refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i; have hpos := hx.1; have hsum := hx.2
  fin_cases i
  · change ‖x 0‖ ≤ 1; rw [Real.norm_of_nonneg hpos.1]; linarith [hpos.2.1, hpos.2.2.1]
  · change ‖x 1‖ ≤ 1; rw [Real.norm_of_nonneg hpos.2.1]; linarith [hpos.1, hpos.2.2.1]
  · change ‖x 2‖ ≤ 1; rw [Real.norm_of_nonneg hpos.2.2.1]; linarith [hpos.1, hpos.2.1]

/-- **Example 5.7**: `blockCone = ℝ₊ (blockCone ∩ {x₀ + x₁ + x₂ ≤ 1})`. -/
theorem coneOfSet_blockConeCap_eq : coneOfSet blockConeCap = blockCone := by
  refine le_antisymm (ConvexCone.hull_min fun _ hx ↦ hx.1) fun x hx ↦ ?_
  refine (mem_coneOfSet_of_convex convex_blockConeCap zero_mem_blockConeCap).2 ?_
  let t : ℝ := x 0 + x 1 + x 2 + 1
  have ht : 0 < t := by linarith [hx.1, hx.2.1, hx.2.2.1]
  refine ⟨t, t⁻¹ • x, ht.le, ⟨blockCone.smul_mem (inv_pos.2 ht) hx, ?_⟩,
    by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]⟩
  change t⁻¹ * x 0 + t⁻¹ * x 1 + t⁻¹ * x 2 ≤ 1
  rw [← mul_add, ← mul_add, inv_mul_le_iff₀ ht]; linarith

/-- **Example 5.7**: Explicit monomial bijection
`(z₁² z₂, z₁³ z₂, z₁² z₂ z₃) : {z₁ z₂ ≠ 0} ≃ {u v ≠ 0} × ℂ` with inverse
`(v / u, u³ / v², w / u)`. -/
noncomputable def blockMonomialEquiv :
    {z : Fin 3 → ℂ // z 0 * z 1 ≠ 0} ≃ {p : Fin 3 → ℂ // p 0 * p 1 ≠ 0} where
  toFun z := ⟨![z.1 0 ^ 2 * z.1 1, z.1 0 ^ 3 * z.1 1, z.1 0 ^ 2 * z.1 1 * z.1 2], by
    have hz0 : z.1 0 ≠ 0 := left_ne_zero_of_mul z.2
    have hz1 : z.1 1 ≠ 0 := right_ne_zero_of_mul z.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz0) hz1)
      (mul_ne_zero (pow_ne_zero 3 hz0) hz1)⟩
  invFun p := ⟨![p.1 1 / p.1 0, p.1 0 ^ 3 / p.1 1 ^ 2, p.1 2 / p.1 0], by
    have hp0 : p.1 0 ≠ 0 := left_ne_zero_of_mul p.2
    have hp1 : p.1 1 ≠ 0 := right_ne_zero_of_mul p.2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_ne_zero (div_ne_zero hp1 hp0) (div_ne_zero (pow_ne_zero 3 hp0) (pow_ne_zero 2 hp1))⟩
  left_inv z := by
    have hz0 : z.1 0 ≠ 0 := left_ne_zero_of_mul z.2
    have hz1 : z.1 1 ≠ 0 := right_ne_zero_of_mul z.2
    ext i; fin_cases i
    · change z.1 0 ^ 3 * z.1 1 / (z.1 0 ^ 2 * z.1 1) = z.1 0; field_simp [hz0, hz1]
    · change (z.1 0 ^ 2 * z.1 1) ^ 3 / (z.1 0 ^ 3 * z.1 1) ^ 2 = z.1 1; field_simp [hz0, hz1]
    · change z.1 0 ^ 2 * z.1 1 * z.1 2 / (z.1 0 ^ 2 * z.1 1) = z.1 2; field_simp [hz0, hz1]
  right_inv p := by
    have hp0 : p.1 0 ≠ 0 := left_ne_zero_of_mul p.2
    have hp1 : p.1 1 ≠ 0 := right_ne_zero_of_mul p.2
    ext i; fin_cases i
    · change (p.1 1 / p.1 0) ^ 2 * (p.1 0 ^ 3 / p.1 1 ^ 2) = p.1 0; field_simp [hp0, hp1]
    · change (p.1 1 / p.1 0) ^ 3 * (p.1 0 ^ 3 / p.1 1 ^ 2) = p.1 1; field_simp [hp0, hp1]
    · change (p.1 1 / p.1 0) ^ 2 * (p.1 0 ^ 3 / p.1 1 ^ 2) * (p.1 2 / p.1 0) = p.1 2
      field_simp [hp0, hp1]

@[simp]
theorem blockMonomialEquiv_apply (z : {z : Fin 3 → ℂ // z 0 * z 1 ≠ 0}) :
    (blockMonomialEquiv z).1 =
      ![z.1 0 ^ 2 * z.1 1, z.1 0 ^ 3 * z.1 1, z.1 0 ^ 2 * z.1 1 * z.1 2] := rfl

@[simp]
theorem blockMonomialEquiv_symm_apply (p : {p : Fin 3 → ℂ // p 0 * p 1 ≠ 0}) :
    (blockMonomialEquiv.symm p).1 =
      ![p.1 1 / p.1 0, p.1 0 ^ 3 / p.1 1 ^ 2, p.1 2 / p.1 0] := rfl

/-- Condition `(B1)` holds for `blockCone` with block `J = {0, 1}`. -/
theorem hasBlockConditionB1_blockCone :
    HasBlockConditionB1 blockCone isExponentCone_blockCone.zero_mem
      ({0, 1} : Finset (Fin 3)) := by
  let α₁ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![2, 1, 0]
  let α₂ : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![3, 1, 0]
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨_, ⟨_, h⟩, rfl⟩; exact h)) ?_
  rw [coordSubmodule_eq_span_single, Submodule.span_le]; rintro _ ⟨⟨j, hj⟩, rfl⟩
  dsimp only
  have hv₁ : toRealVec α₁ ∈ Submodule.span ℝ (toRealVec ''
      {α ∈ coneMonoid blockCone isExponentCone_blockCone.zero_mem |
        toRealVec α ∈ coordSubspace (({0, 1} : Finset (Fin 3)) : Set (Fin 3))}) :=
    Submodule.subset_span ⟨α₁, ⟨blockCone_lattice_witnesses.1,
      fun i hi ↦ by fin_cases i <;> simp_all [α₁]⟩, rfl⟩
  have hv₂ : toRealVec α₂ ∈ Submodule.span ℝ (toRealVec ''
      {α ∈ coneMonoid blockCone isExponentCone_blockCone.zero_mem |
        toRealVec α ∈ coordSubspace (({0, 1} : Finset (Fin 3)) : Set (Fin 3))}) :=
    Submodule.subset_span ⟨α₂, ⟨blockCone_lattice_witnesses.2.1,
      fun i hi ↦ by fin_cases i <;> simp_all [α₂]⟩, rfl⟩
  fin_cases j
  · change (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ∈ _
    rw [show (Pi.single (0 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) = toRealVec α₂ - toRealVec α₁ by
      ext i; fin_cases i <;> simp [α₁, α₂]; norm_num]
    exact Submodule.sub_mem _ hv₂ hv₁
  · change (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) ∈ _
    rw [show (Pi.single (1 : Fin 3) (1 : ℝ) : Fin 3 → ℝ) =
        (3 : ℝ) • toRealVec α₁ - (2 : ℝ) • toRealVec α₂ by
      ext i; fin_cases i <;> simp [α₁, α₂]; all_goals norm_num]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ 3 hv₁) (Submodule.smul_mem _ 2 hv₂)
  · simp at hj

/-- Condition `(B2)` holds for `blockCone` with block `J = {0, 1}`. -/
theorem hasBlockConditionB2_blockCone :
    HasBlockConditionB2 blockCone isExponentCone_blockCone.zero_mem
      ({0, 1} : Finset (Fin 3)) := by
  intro k hk; fin_cases k
  · simp at hk
  · simp at hk
  · exact ⟨Finsupp.equivFunOnFinite.symm ![2, 1, 1], blockCone_lattice_witnesses.2.2,
      fun i hi ↦ by fin_cases i; all_goals simp at hi, by decide⟩

/-- First block coordinate index in `Fin ({0, 1} : Finset (Fin 3)).card`. -/
noncomputable def blockJ0 : Fin ({0, 1} : Finset (Fin 3)).card :=
  ({0, 1} : Finset (Fin 3)).equivFin ⟨0, by simp⟩

/-- Second block coordinate index in `Fin ({0, 1} : Finset (Fin 3)).card`. -/
noncomputable def blockJ1 : Fin ({0, 1} : Finset (Fin 3)).card :=
  ({0, 1} : Finset (Fin 3)).equivFin ⟨1, by simp⟩

private lemma blockJ0_ne_blockJ1 : blockJ0 ≠ blockJ1 := fun h ↦ by
  have := congr_arg (fun j ↦ (({0, 1} : Finset (Fin 3)).equivFin.symm j).1) h
  simp [blockJ0, blockJ1] at this

private lemma block_coord_cases (j : Fin ({0, 1} : Finset (Fin 3)).card) :
    j = blockJ0 ∨ j = blockJ1 := by
  have hmem := (({0, 1} : Finset (Fin 3)).equivFin.symm j).2
  rcases Finset.mem_insert.1 hmem with h0 | h1
  · left; apply ({0, 1} : Finset (Fin 3)).equivFin.symm.injective
    apply Subtype.ext; simp [blockJ0, h0]
  · right; have h1' : (({0, 1} : Finset (Fin 3)).equivFin.symm j).1 = 1 :=
      Finset.mem_singleton.1 h1
    apply ({0, 1} : Finset (Fin 3)).equivFin.symm.injective
    apply Subtype.ext; simp [blockJ1, h1']

/-- The projected bidisc `Q = {w ∈ ℂ^{0,1} : |w₀² w₁ - c₁| ≤ r₁, |w₀³ w₁ - c₂| ≤ r₂}`. -/
def blockProjBidisc (c₁ c₂ : ℂ) (r₁ r₂ : ℝ) :
    Set (Fin ({0, 1} : Finset (Fin 3)).card → ℂ) :=
  {w | ‖w blockJ0 ^ 2 * w blockJ1 - c₁‖ ≤ r₁ ∧ ‖w blockJ0 ^ 3 * w blockJ1 - c₂‖ ≤ r₂}

/-- `blockProjBidisc c₁ c₂ r₁ r₂` is compact for `0 < r₁ < ‖c₁‖` and `0 < r₂ < ‖c₂‖`. -/
theorem isCompact_blockProjBidisc {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hrc₁ : r₁ < ‖c₁‖) (hr₂ : 0 < r₂) (hrc₂ : r₂ < ‖c₂‖) :
    IsCompact (blockProjBidisc c₁ c₂ r₁ r₂) := by
  have hclosed : IsClosed (blockProjBidisc c₁ c₂ r₁ r₂) := by
    change IsClosed
      ({w : Fin ({0, 1} : Finset (Fin 3)).card → ℂ | ‖w blockJ0 ^ 2 * w blockJ1 - c₁‖ ≤ r₁} ∩
        {w | ‖w blockJ0 ^ 3 * w blockJ1 - c₂‖ ≤ r₂})
    exact (isClosed_le ((((continuous_apply blockJ0).pow 2).mul
      (continuous_apply blockJ1)).sub continuous_const).norm continuous_const).inter
      (isClosed_le ((((continuous_apply blockJ0).pow 3).mul
        (continuous_apply blockJ1)).sub continuous_const).norm continuous_const)
  have hlow₁ : 0 < ‖c₁‖ - r₁ := sub_pos.2 hrc₁; have hlow₂ : 0 < ‖c₂‖ - r₂ := sub_pos.2 hrc₂
  let R : ℝ := (r₂ + ‖c₂‖) / (‖c₁‖ - r₁) + (r₁ + ‖c₁‖) ^ 3 / (‖c₂‖ - r₂) ^ 2
  have hb0 : 0 ≤ (r₂ + ‖c₂‖) / (‖c₁‖ - r₁) :=
    div_nonneg (by linarith [norm_nonneg c₂]) hlow₁.le
  have hb1 : 0 ≤ (r₁ + ‖c₁‖) ^ 3 / (‖c₂‖ - r₂) ^ 2 :=
    div_nonneg (pow_nonneg (by linarith [norm_nonneg c₁]) 3) (pow_nonneg hlow₂.le 2)
  refine isCompact_of_isClosed_coord_le hclosed (R := R) (add_nonneg hb0 hb1) fun w hw j ↦ ?_
  have hu_le : ‖w blockJ0 ^ 2 * w blockJ1‖ ≤ r₁ + ‖c₁‖ := by
    have := norm_sub_norm_le (w blockJ0 ^ 2 * w blockJ1) c₁; linarith [hw.1]
  have hv_ge : ‖c₂‖ - r₂ ≤ ‖w blockJ0 ^ 3 * w blockJ1‖ := by
    have := norm_sub_norm_le c₂ (w blockJ0 ^ 3 * w blockJ1); rw [norm_sub_rev] at this
    linarith [hw.2]
  have hu_ge : ‖c₁‖ - r₁ ≤ ‖w blockJ0 ^ 2 * w blockJ1‖ := by
    have := norm_sub_norm_le c₁ (w blockJ0 ^ 2 * w blockJ1); rw [norm_sub_rev] at this
    linarith [hw.1]
  have hv_le : ‖w blockJ0 ^ 3 * w blockJ1‖ ≤ r₂ + ‖c₂‖ := by
    have := norm_sub_norm_le (w blockJ0 ^ 3 * w blockJ1) c₂; linarith [hw.2]
  have hw0 : ‖w blockJ0‖ ≤ (r₂ + ‖c₂‖) / (‖c₁‖ - r₁) := (le_div_iff₀ hlow₁).2 <| by
    have hmul : ‖w blockJ0‖ * ‖w blockJ0 ^ 2 * w blockJ1‖ = ‖w blockJ0 ^ 3 * w blockJ1‖ := by
      rw [← norm_mul]; congr 1; ring
    nlinarith [norm_nonneg (w blockJ0)]
  have hw1 : ‖w blockJ1‖ ≤ (r₁ + ‖c₁‖) ^ 3 / (‖c₂‖ - r₂) ^ 2 :=
    (le_div_iff₀ (pow_pos hlow₂ 2)).2 <| by
      have hmul : ‖w blockJ1‖ * ‖w blockJ0 ^ 3 * w blockJ1‖ ^ 2 =
          ‖w blockJ0 ^ 2 * w blockJ1‖ ^ 3 := by
        rw [← norm_pow, ← norm_pow, ← norm_mul]; congr 1; ring
      nlinarith [pow_le_pow_left₀ hlow₂.le hv_ge 2, pow_le_pow_left₀ (norm_nonneg _) hu_le 3,
        norm_nonneg (w blockJ1)]
  rcases block_coord_cases j with rfl | rfl
  · exact hw0.trans (by dsimp [R]; linarith)
  · exact hw1.trans (by dsimp [R]; linarith)

/-- `blockProjBidisc c₁ c₂ r₁ r₂` is contained in `(ℂ*)^{0,1}` when `r₁ < ‖c₁‖`. -/
theorem blockProjBidisc_subset_torus {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hrc₁ : r₁ < ‖c₁‖) :
    blockProjBidisc c₁ c₂ r₁ r₂ ⊆
      {w : Fin ({0, 1} : Finset (Fin 3)).card → ℂ | ∀ j, w j ≠ 0} := by
  intro w hw j hzj
  have hu_ge : 0 < ‖w blockJ0 ^ 2 * w blockJ1‖ := by
    have := norm_sub_norm_le c₁ (w blockJ0 ^ 2 * w blockJ1); rw [norm_sub_rev] at this
    linarith [hw.1]
  rcases block_coord_cases j with rfl | rfl
  · rw [hzj] at hu_ge; simp at hu_ge
  · rw [hzj] at hu_ge; simp at hu_ge

/-- `blockProjBidisc c₁ c₂ r₁ r₂` is `S_{0,1}`-convex for `S = blockConeCap`. -/
theorem isAlgConvex_blockProjBidisc (c₁ c₂ : ℂ) (r₁ r₂ : ℝ) :
    IsAlgConvex
      (polyCone (coneOfSet (sliceSet ({0, 1} : Finset (Fin 3)) blockConeCap))
        (ConvexCone.subset_hull (zero_mem_sliceSet zero_mem_blockConeCap)))
      (blockProjBidisc c₁ c₂ r₁ r₂) := by
  let g : Fin 2 → (Fin ({0, 1} : Finset (Fin 3)).card →₀ ℕ) :=
    ![2 • Finsupp.single blockJ0 1 + Finsupp.single blockJ1 1,
      3 • Finsupp.single blockJ0 1 + Finsupp.single blockJ1 1]
  have hemb0 : embedFinset ({0, 1} : Finset (Fin 3)) (toRealVec (g 0)) = ![2, 1, 0] := by
    ext i; fin_cases i
    · change toRealVec (g 0) blockJ0 = 2
      simp [g, blockJ0_ne_blockJ1.symm]
    · change toRealVec (g 0) blockJ1 = 1
      simp [g, blockJ0_ne_blockJ1]
    · simp [embedFinset]
  have hemb1 : embedFinset ({0, 1} : Finset (Fin 3)) (toRealVec (g 1)) = ![3, 1, 0] := by
    ext i; fin_cases i
    · change toRealVec (g 1) blockJ0 = 3
      simp [g, blockJ0_ne_blockJ1.symm]
    · change toRealVec (g 1) blockJ1 = 1
      simp [g, blockJ0_ne_blockJ1]
    · simp [embedFinset]
  refine isAlgConvex_of_monomialMap_preimage (g := g) (fun k ↦ ?_)
    ((TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 0 - C c₁) r₁).inter
      (TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 1 - C c₂) r₂)) ?_
  · rw [mem_coneOfSet_sliceSet_iff convex_blockConeCap zero_mem_blockConeCap,
      coneOfSet_blockConeCap_eq]
    fin_cases k
    · change embedFinset {0, 1} (toRealVec (g 0)) ∈ blockCone
      rw [hemb0]; refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
      change (0 : ℝ) ≤ Real.sqrt (2 * 1); positivity
    · change embedFinset {0, 1} (toRealVec (g 1)) ∈ blockCone
      rw [hemb1]; refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, ?_⟩
      change (0 : ℝ) ≤ Real.sqrt (3 * 1); positivity
  · ext w
    have hg0 : monomial (g 0) (1 : ℂ) = X blockJ0 ^ 2 * X blockJ1 := by
      simp only [g, Matrix.cons_val_zero, X, monomial_pow, one_pow, monomial_mul_monomial, mul_one]
    have hg1 : monomial (g 1) (1 : ℂ) = X blockJ0 ^ 3 * X blockJ1 := by
      simp only [g, Matrix.cons_val_one, Matrix.cons_val_zero, X, monomial_pow, one_pow,
        monomial_mul_monomial, mul_one]
    have hev0 : eval w (monomial (g 0) (1 : ℂ)) = w blockJ0 ^ 2 * w blockJ1 := by
      rw [hg0]; simp
    have hev1 : eval w (monomial (g 1) (1 : ℂ)) = w blockJ0 ^ 3 * w blockJ1 := by
      rw [hg1]; simp
    simp [blockProjBidisc, monomialMap_apply, hev0, hev1]

/-- **Example 5.7 (`\label{ex:block}`, general `K` corollary)**: Assuming
`SigurdardottirTorusOkaWeilProp`, every compact `blockCone`-convex set `K ⊂ ℂ³` whose projection
`pr_{0,1}(K)` lies in `blockProjBidisc c₁ c₂ r₁ r₂` (`0 < r_j < ‖c_j‖`) satisfies the
Oka--Weil property for `𝒫^{blockCone}`. -/
theorem hasOkaWeilProperty_of_blockCone_proj_subset (hSig : SigurdardottirTorusOkaWeilProp)
    {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hrc₁ : r₁ < ‖c₁‖) (hr₂ : 0 < r₂) (hrc₂ : r₂ < ‖c₂‖)
    {K : Set (Fin 3 → ℂ)} (hK : IsCompact K)
    (hKconv : IsAlgConvex (polyCone blockCone isExponentCone_blockCone.zero_mem) K)
    (hproj : coordProjFinset ({0, 1} : Finset (Fin 3)) '' K ⊆ blockProjBidisc c₁ c₂ r₁ r₂) :
    HasOkaWeilProperty blockCone isExponentCone_blockCone.zero_mem K := by
  have hpoly_eq :
      polyCone (coneOfSet blockConeCap) (ConvexCone.subset_hull zero_mem_blockConeCap) =
        polyCone blockCone isExponentCone_blockCone.zero_mem := by
    ext p; simp [mem_polyCone_iff, coneOfSet_blockConeCap_eq]
  have hB1 : HasBlockConditionB1 (coneOfSet blockConeCap)
      (ConvexCone.subset_hull zero_mem_blockConeCap) ({0, 1} : Finset (Fin 3)) := by
    have hset :
        {α ∈ coneMonoid (coneOfSet blockConeCap) (ConvexCone.subset_hull zero_mem_blockConeCap) |
          toRealVec α ∈ coordSubspace (({0, 1} : Finset (Fin 3)) : Set (Fin 3))} =
        {α ∈ coneMonoid blockCone isExponentCone_blockCone.zero_mem |
          toRealVec α ∈ coordSubspace (({0, 1} : Finset (Fin 3)) : Set (Fin 3))} := by
      ext α; simp [mem_coneMonoid_iff, coneOfSet_blockConeCap_eq]
    dsimp only [HasBlockConditionB1]; rw [hset]
    exact hasBlockConditionB1_blockCone
  have hB2 : HasBlockConditionB2 (coneOfSet blockConeCap)
      (ConvexCone.subset_hull zero_mem_blockConeCap) ({0, 1} : Finset (Fin 3)) := by
    intro k hk
    obtain ⟨α, hα, hsupp, hpos⟩ := hasBlockConditionB2_blockCone k hk
    refine ⟨α, mem_coneMonoid_iff.2 ?_, hsupp, hpos⟩
    rw [coneOfSet_blockConeCap_eq]
    exact mem_coneMonoid_iff.1 hα
  have hQ_sub : algHull
      (polyCone (coneOfSet (sliceSet ({0, 1} : Finset (Fin 3)) blockConeCap))
        (ConvexCone.subset_hull (zero_mem_sliceSet zero_mem_blockConeCap)))
      (coordProjFinset ({0, 1} : Finset (Fin 3)) '' K) ⊆ blockProjBidisc c₁ c₂ r₁ r₂ :=
    (algHull_mono hproj).trans (isAlgConvex_blockProjBidisc c₁ c₂ r₁ r₂).le
  have hHJ_cpt : IsCompact (algHull
      (polyCone (coneOfSet (sliceSet ({0, 1} : Finset (Fin 3)) blockConeCap))
        (ConvexCone.subset_hull (zero_mem_sliceSet zero_mem_blockConeCap)))
      (coordProjFinset ({0, 1} : Finset (Fin 3)) '' K)) :=
    (isCompact_blockProjBidisc hr₁ hrc₁ hr₂ hrc₂).of_isClosed_subset
      (isClosed_algHull _ _) hQ_sub
  have hHJ_torus := hQ_sub.trans (blockProjBidisc_subset_torus hrc₁)
  have hKconv' : IsAlgConvex
      (polyCone (coneOfSet blockConeCap) (ConvexCone.subset_hull zero_mem_blockConeCap)) K := by
    rwa [hpoly_eq]
  have how := hasOkaWeilProperty_of_block_criterion hSig isCompact_blockConeCap
    convex_blockConeCap zero_mem_blockConeCap blockConeCap_subset_positiveOrthant
    hB1 hB2 hK hHJ_cpt hHJ_torus hKconv'
  intro Ω f hΩ hKΩ hf ε hε
  obtain ⟨p, hp, hp_app⟩ := how Ω f hΩ hKΩ hf ε hε
  exact ⟨p, hpoly_eq ▸ hp, hp_app⟩

/-- The `blockCone`-convex set `{z ∈ ℂ³ : |z₁² z₂ - c₁| ≤ r₁, |z₁³ z₂ - c₂| ≤ r₂, |z₁² z₂ z₃| ≤
s}`. -/
def blockPolydiscSet (c₁ c₂ : ℂ) (r₁ r₂ s : ℝ) : Set (Fin 3 → ℂ) :=
  {z : Fin 3 → ℂ |
    ‖z 0 ^ 2 * z 1 - c₁‖ ≤ r₁ ∧ ‖z 0 ^ 3 * z 1 - c₂‖ ≤ r₂ ∧ ‖z 0 ^ 2 * z 1 * z 2‖ ≤ s}

/-- `blockPolydiscSet c₁ c₂ r₁ r₂ s` is compact for `0 < r_j < ‖c_j‖` and `0 < s`. -/
theorem isCompact_blockPolydiscSet {c₁ c₂ : ℂ} {r₁ r₂ s : ℝ}
    (hr₁ : 0 < r₁) (hrc₁ : r₁ < ‖c₁‖) (hr₂ : 0 < r₂) (hrc₂ : r₂ < ‖c₂‖) (hs : 0 < s) :
    IsCompact (blockPolydiscSet c₁ c₂ r₁ r₂ s) := by
  have hclosed : IsClosed (blockPolydiscSet c₁ c₂ r₁ r₂ s) := by
    rw [show blockPolydiscSet c₁ c₂ r₁ r₂ s =
        ({z : Fin 3 → ℂ | ‖z 0 ^ 2 * z 1 - c₁‖ ≤ r₁} ∩
          {z : Fin 3 → ℂ | ‖z 0 ^ 3 * z 1 - c₂‖ ≤ r₂}) ∩
          {z : Fin 3 → ℂ | ‖z 0 ^ 2 * z 1 * z 2‖ ≤ s} by
      ext z; simp [blockPolydiscSet, and_assoc]]
    exact ((isClosed_le (((((continuous_apply 0).pow 2).mul (continuous_apply 1)).sub
        continuous_const).norm) continuous_const).inter
      (isClosed_le (((((continuous_apply 0).pow 3).mul (continuous_apply 1)).sub
        continuous_const).norm) continuous_const)).inter
      (isClosed_le (((((continuous_apply 0).pow 2).mul (continuous_apply 1)).mul
        (continuous_apply 2)).norm) continuous_const)
  have hlow₁ : 0 < ‖c₁‖ - r₁ := sub_pos.2 hrc₁; have hlow₂ : 0 < ‖c₂‖ - r₂ := sub_pos.2 hrc₂
  let R : ℝ :=
    (r₂ + ‖c₂‖) / (‖c₁‖ - r₁) + (r₁ + ‖c₁‖) ^ 3 / (‖c₂‖ - r₂) ^ 2 + s / (‖c₁‖ - r₁)
  have hb0 : 0 ≤ (r₂ + ‖c₂‖) / (‖c₁‖ - r₁) :=
    div_nonneg (by linarith [norm_nonneg c₂]) hlow₁.le
  have hb1 : 0 ≤ (r₁ + ‖c₁‖) ^ 3 / (‖c₂‖ - r₂) ^ 2 :=
    div_nonneg (pow_nonneg (by linarith [norm_nonneg c₁]) 3) (pow_nonneg hlow₂.le 2)
  have hb2 : 0 ≤ s / (‖c₁‖ - r₁) := div_nonneg hs.le hlow₁.le
  refine isCompact_of_isClosed_coord_le hclosed (R := R) (add_nonneg (add_nonneg hb0 hb1) hb2)
    fun z hz i ↦ ?_
  have hu_le : ‖z 0 ^ 2 * z 1‖ ≤ r₁ + ‖c₁‖ := by
    have := norm_sub_norm_le (z 0 ^ 2 * z 1) c₁; linarith [hz.1]
  have hu_ge : ‖c₁‖ - r₁ ≤ ‖z 0 ^ 2 * z 1‖ := by
    have := norm_sub_norm_le c₁ (z 0 ^ 2 * z 1); rw [norm_sub_rev] at this; linarith [hz.1]
  have hv_le : ‖z 0 ^ 3 * z 1‖ ≤ r₂ + ‖c₂‖ := by
    have := norm_sub_norm_le (z 0 ^ 3 * z 1) c₂; linarith [hz.2.1]
  have hv_ge : ‖c₂‖ - r₂ ≤ ‖z 0 ^ 3 * z 1‖ := by
    have := norm_sub_norm_le c₂ (z 0 ^ 3 * z 1); rw [norm_sub_rev] at this; linarith [hz.2.1]
  have hz0 : ‖z 0‖ ≤ (r₂ + ‖c₂‖) / (‖c₁‖ - r₁) := (le_div_iff₀ hlow₁).2 <| by
    have hmul : ‖z 0‖ * ‖z 0 ^ 2 * z 1‖ = ‖z 0 ^ 3 * z 1‖ := by rw [← norm_mul]; congr 1; ring
    nlinarith [norm_nonneg (z 0)]
  have hz1 : ‖z 1‖ ≤ (r₁ + ‖c₁‖) ^ 3 / (‖c₂‖ - r₂) ^ 2 := (le_div_iff₀ (pow_pos hlow₂ 2)).2 <| by
    have hmul : ‖z 1‖ * ‖z 0 ^ 3 * z 1‖ ^ 2 = ‖z 0 ^ 2 * z 1‖ ^ 3 := by
      rw [← norm_pow, ← norm_pow, ← norm_mul]; congr 1; ring
    nlinarith [pow_le_pow_left₀ hlow₂.le hv_ge 2, pow_le_pow_left₀ (norm_nonneg _) hu_le 3,
      norm_nonneg (z 1)]
  have hz2 : ‖z 2‖ ≤ s / (‖c₁‖ - r₁) := (le_div_iff₀ hlow₁).2 <| by
    have hmul : ‖z 2‖ * ‖z 0 ^ 2 * z 1‖ = ‖z 0 ^ 2 * z 1 * z 2‖ := by rw [← norm_mul]; congr 1; ring
    nlinarith [norm_nonneg (z 2), hz.2.2]
  fin_cases i
  · exact hz0.trans (by dsimp only [R]; linarith)
  · exact hz1.trans (by dsimp only [R]; linarith)
  · exact hz2.trans (by dsimp only [R]; linarith)

/-- `blockPolydiscSet c₁ c₂ r₁ r₂ s` is `blockCone`-convex. -/
theorem isAlgConvex_blockPolydiscSet (c₁ c₂ : ℂ) (r₁ r₂ s : ℝ) :
    IsAlgConvex (polyCone blockCone isExponentCone_blockCone.zero_mem)
      (blockPolydiscSet c₁ c₂ r₁ r₂ s) := by
  let g : Fin 3 → (Fin 3 →₀ ℕ) := ![Finsupp.equivFunOnFinite.symm ![2, 1, 0],
    Finsupp.equivFunOnFinite.symm ![3, 1, 0], Finsupp.equivFunOnFinite.symm ![2, 1, 1]]
  refine isAlgConvex_of_monomialMap_preimage (g := g)
    (fun i ↦ by fin_cases i <;> [exact blockCone_lattice_witnesses.1;
      exact blockCone_lattice_witnesses.2.1; exact blockCone_lattice_witnesses.2.2])
    (((TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 0 - C c₁) r₁).inter
      (TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 1 - C c₂) r₂)).inter
      (TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 2) s)) ?_
  ext z; simp [blockPolydiscSet, monomialMap_apply, g, eval_monomial, Fin.prod_univ_three,
    and_assoc]

/-- `blockPolydiscSet c₁ c₂ r₁ r₂ s` meets the hyperplane `{z₂ = 0}`. -/
theorem exists_mem_blockPolydiscSet_coord_two_zero {c₁ c₂ : ℂ} {r₁ r₂ s : ℝ}
    (hr₁ : 0 < r₁) (hrc₁ : r₁ < ‖c₁‖) (hr₂ : 0 < r₂) (hrc₂ : r₂ < ‖c₂‖) (hs : 0 < s) :
    ∃ z ∈ blockPolydiscSet c₁ c₂ r₁ r₂ s, z 2 = 0 := by
  have hc₁ : c₁ ≠ 0 := norm_pos_iff.1 (by linarith)
  have hc₂ : c₂ ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨![c₂ / c₁, c₁ ^ 3 / c₂ ^ 2, 0], ⟨?_, ?_, by simp [hs.le]⟩, rfl⟩
  · change ‖(c₂ / c₁) ^ 2 * (c₁ ^ 3 / c₂ ^ 2) - c₁‖ ≤ r₁
    rw [show (c₂ / c₁) ^ 2 * (c₁ ^ 3 / c₂ ^ 2) = c₁ by field_simp [hc₁, hc₂]]; simp [hr₁.le]
  · change ‖(c₂ / c₁) ^ 3 * (c₁ ^ 3 / c₂ ^ 2) - c₂‖ ≤ r₂
    rw [show (c₂ / c₁) ^ 3 * (c₁ ^ 3 / c₂ ^ 2) = c₂ by field_simp [hc₁, hc₂]]; simp [hr₂.le]

/-- **Example 5.7**: The Oka--Weil property for `𝒫^Γ` holds on
`blockPolydiscSet c₁ c₂ r₁ r₂ s`. -/
theorem hasOkaWeilProperty_blockPolydiscSet {c₁ c₂ : ℂ} {r₁ r₂ s : ℝ}
    (hr₁ : 0 < r₁) (hrc₁ : r₁ < ‖c₁‖) (hr₂ : 0 < r₂) (hrc₂ : r₂ < ‖c₂‖) (hs : 0 < s) :
    HasOkaWeilProperty blockCone isExponentCone_blockCone.zero_mem
      (blockPolydiscSet c₁ c₂ r₁ r₂ s) := by
  let g : Fin 3 → (Fin 3 →₀ ℕ) := ![Finsupp.equivFunOnFinite.symm ![2, 1, 0],
    Finsupp.equivFunOnFinite.symm ![3, 1, 0], Finsupp.equivFunOnFinite.symm ![2, 1, 1]]
  let B : Subalgebra ℂ (MvPolynomial (Fin 3) ℂ) :=
    Algebra.adjoin ℂ (Set.range fun i : Fin 3 ↦ monomial (g i) (1 : ℂ))
  let P : Set (Fin 3 → ℂ) :=
    ({w : Fin 3 → ℂ | ‖eval w (X 0 - C c₁)‖ ≤ r₁} ∩
      {w : Fin 3 → ℂ | ‖eval w (X 1 - C c₂)‖ ≤ r₂}) ∩
      {w : Fin 3 → ℂ | ‖eval w (X 2)‖ ≤ s}
  have hP_poly : TauCeti.IsPolynomiallyConvex P :=
    ((TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 0 - C c₁) r₁).inter
      (TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 1 - C c₂) r₂)).inter
      (TauCeti.isPolynomiallyConvex_setOfPred_norm_eval_le (X 2) s)
  have hK_pre : blockPolydiscSet c₁ c₂ r₁ r₂ s = monomialMap g ⁻¹' P := by
    ext z
    simp [blockPolydiscSet, P, monomialMap_apply, g, eval_monomial, Fin.prod_univ_three, and_assoc]
  have hB_le : B ≤ polyCone blockCone isExponentCone_blockCone.zero_mem := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    refine monomial_mem_polyCone ?_ 1
    fin_cases i
    · exact blockCone_lattice_witnesses.1
    · exact blockCone_lattice_witnesses.2.1
    · exact blockCone_lattice_witnesses.2.2
  have hB_hull : algHull B (blockPolydiscSet c₁ c₂ r₁ r₂ s) = blockPolydiscSet c₁ c₂ r₁ r₂ s := by
    refine (subset_algHull _ _).antisymm' fun z hz ↦ ?_
    rw [algHull_eq_preimage_polynomialHull rfl, hK_pre] at hz
    rw [hK_pre]
    exact ((TauCeti.polynomialHull_mono (Set.image_preimage_subset _ _)).trans
      (TauCeti.isPolynomiallyConvex_iff.mp hP_poly)) hz
  have hK_cpt := isCompact_blockPolydiscSet hr₁ hrc₁ hr₂ hrc₂ hs
  refine hasOkaWeilProperty_of_exists_fg_compact_algHull isExponentCone_blockCone hK_cpt
    (isAlgConvex_blockPolydiscSet c₁ c₂ r₁ r₂ s) ⟨B, ⟨3, g, rfl⟩, hB_le, ?_⟩
  rwa [hB_hull]

end BlockConeExample

end Papers.arxiv_2610_21181
