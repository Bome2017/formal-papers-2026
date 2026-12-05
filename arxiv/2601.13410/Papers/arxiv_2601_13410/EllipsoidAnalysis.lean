module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, Auguste H. Gezalyan, David
   M. Mount, "Classifiers in High Dimensional Hilbert Metrics", arXiv:2601.13410,
   https://arxiv.org/abs/2601.13410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_13410.EllipsoidLoewner
import CslibFrontier.Foundations.Data.List.DotProduct
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Soundness and Completeness of the Fixed-Point Integer Ellipsoid Decider

Completes the finite-precision analysis of `lpFeasible : List LinearInequality → Bool` by proving
the separation oracle specification, full loop invariant (`EllipInv`), uniform integer entry
bounds for polynomial-time complexity, and exact correctness
`lpFeasible C = true ↔ C ∈ LPFeasibility` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2601_13410.decodeCenter`, `Papers.arxiv_2601_13410.decodeShape`,
  `Papers.arxiv_2601_13410.decodeIntVec`: fixed-point real interpretations of integer states.
* `Papers.arxiv_2601_13410.EllipInv`: inductive invariant tracking containment, volume decay,
  and Loewner eigenvalue bounds.

## Main results

* `Papers.arxiv_2601_13410.ellipInv_iterate`,
  `Papers.arxiv_2601_13410.ellipState_entry_bounds`: uniform invariant and entry-magnitude
  bounds across all iterations.
* `Papers.arxiv_2601_13410.lpFeasible_eq_true_iff`: `lpFeasible C = true ↔ C ∈ LPFeasibility`.
-/

public section

namespace Papers.arxiv_2601_13410

open Matrix MeasureTheory Finset Cslib.Complexity Mathlib.Tactic.Matrix
open scoped MatrixOrder

/-! ### Part 5: Decoding Fixed-Point Integer States and Proving the Loop Invariant -/

/-- Decode the integer vector `u` of fixed-point scale `2^(-p)` into `Fin n → ℝ`. -/
noncomputable def decodeCenter (P : EllipParams) (u : List ℤ) : Fin P.numVars → ℝ :=
  fun i => (u.getD i.val 0 : ℝ) / (2 : ℝ) ^ P.precBits

/-- Decode the integer matrix `S` of fixed-point scale `2^(-p)` into `Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def decodeShape (P : EllipParams) (S : List (List ℤ)) :
    Matrix (Fin P.numVars) (Fin P.numVars) ℝ :=
  Matrix.of fun i j => ((S.getD i.val []).getD j.val 0 : ℝ) / (2 : ℝ) ^ P.precBits

/-- Convert a list of integers to a `Fin n → ℝ` vector. -/
def decodeIntVec (n : ℕ) (a : List ℤ) : Fin n → ℝ :=
  fun j => (a.getD j.val 0 : ℝ)

/-- Helper: `getD` on `(List.range n).map f` at an in-bounds index `k < n`. -/
private theorem getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]

/-- Helper: `ListMatrix.dotProduct n a b` equals the `Fin n` dot product. -/
private theorem listDotProduct_eq_fin_dotProduct (n : ℕ) (a b : List ℤ) :
    ListMatrix.dotProduct n a b = ∑ j : Fin n, a.getD j.val 0 * b.getD j.val 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range,
    Fin.sum_univ_eq_sum_range (fun j => a.getD j 0 * b.getD j 0)]
  have hsum : ∀ (k : ℕ) (f : ℕ → ℤ), ((List.range k).map f).sum = ∑ j ∈ Finset.range k, f j := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]
  exact hsum n (fun j => a.getD j 0 * b.getD j 0)

/-- Soundness of `ellipSepOracle`:
- `none` certifies `decodeCenter P u ∈ perturbedSet C`.
- `some a` gives `a.length = n`, `|a j| ≤ 2^bBits`, and separates `decodeCenter P u` from
  `perturbedSet C` strictly (`a ⬝ᵥ x < a ⬝ᵥ c` for every `x ∈ perturbedSet C`). -/
theorem ellipSepOracle_spec (C : List LinearInequality) (u : List ℤ) :
    let P := ellipParamsOf C
    let c := decodeCenter P u
    match ellipSepOracle C P u with
    | none => c ∈ perturbedSet C
    | some a =>
      a.length = P.numVars ∧
      (∀ j : Fin P.numVars, |a.getD j.val 0| ≤ ((2 ^ lpCoeffBits C : ℕ) : ℤ)) ∧
      ∀ x ∈ perturbedSet C, decodeIntVec P.numVars a ⬝ᵥ x < decodeIntVec P.numVars a ⬝ᵥ c := by
  set P := ellipParamsOf C
  set c := decodeCenter P u
  have hpowP_pos : (0 : ℝ) < (2 : ℝ) ^ P.precBits := by positivity
  have hpowR_pos : (0 : ℝ) < (2 : ℝ) ^ P.radExp := by positivity
  have h2b : (1 : ℤ) ≤ ((2 ^ lpCoeffBits C : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  dsimp only
  rw [ellipSepOracle_eq_find]
  dsimp only
  cases hfind1 : (List.range P.numVars).find?
      (fun j => decide ((((2 ^ P.solExp : ℕ) : ℤ) + 1) * (2 ^ P.precBits : ℕ) < u.getD j 0)) with
  | some j =>
    have hj_mem : j ∈ List.range P.numVars := List.mem_of_find?_eq_some hfind1
    have hj_lt : j < P.numVars := List.mem_range.mp hj_mem
    have hj_gt : (((2 ^ P.solExp : ℕ) : ℤ) + 1) * (2 ^ P.precBits : ℕ) < u.getD j 0 := by
      have h := List.find?_some hfind1
      simp only [decide_eq_true_eq] at h
      exact h
    refine ⟨unitIntVec_length P.numVars j 1, fun k => ?_, fun x hx => ?_⟩
    · rw [unitIntVec_getD]
      split_ifs
      · simpa only [abs_one] using h2b
      · rw [abs_zero]; positivity
    · have hdot (v : Fin P.numVars → ℝ) :
          decodeIntVec P.numVars (unitIntVec P.numVars j 1) ⬝ᵥ v = v ⟨j, hj_lt⟩ := by
        simp only [dotProduct, decodeIntVec, unitIntVec_getD]
        rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
        · simp [hj_lt]
        · intro k _ hkj
          have hk_ne : k.val ≠ j := fun h => hkj (Fin.ext h)
          simp [k.isLt, hk_ne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hdot x, hdot c]
      have hxj : x ⟨j, hj_lt⟩ ≤ ((2 ^ P.solExp : ℕ) : ℝ) + 1 := (abs_le.mp (hx.1 ⟨j, hj_lt⟩)).2
      have hcj : ((2 ^ P.solExp : ℕ) : ℝ) + 1 < c ⟨j, hj_lt⟩ := by
        simp only [c, decodeCenter, lt_div_iff₀ hpowP_pos]
        have hgtR : (((((2 ^ P.solExp : ℕ) : ℤ) + 1) * ((2 ^ P.precBits : ℕ) : ℤ) : ℤ) : ℝ) <
            (u.getD j 0 : ℝ) := Int.cast_lt.mpr hj_gt
        rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_natCast] at hgtR
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using hgtR
      linarith only [hxj, hcj]
  | none =>
    cases hfind2 : (List.range P.numVars).find?
        (fun j => decide ((((2 ^ P.solExp : ℕ) : ℤ) +
          1) * (2 ^ P.precBits : ℕ) < -(u.getD j 0))) with
    | some j =>
      have hj_mem : j ∈ List.range P.numVars := List.mem_of_find?_eq_some hfind2
      have hj_lt : j < P.numVars := List.mem_range.mp hj_mem
      have hj_gt : (((2 ^ P.solExp : ℕ) : ℤ) + 1) * (2 ^ P.precBits : ℕ) < -(u.getD j 0) := by
        have h := List.find?_some hfind2
        simp only [decide_eq_true_eq] at h
        exact h
      refine ⟨unitIntVec_length P.numVars j (-1), fun k => ?_, fun x hx => ?_⟩
      · rw [unitIntVec_getD]
        split_ifs
        · simpa only [abs_neg, abs_one] using h2b
        · rw [abs_zero]; positivity
      · have hdot (v : Fin P.numVars → ℝ) :
            decodeIntVec P.numVars (unitIntVec P.numVars j (-1)) ⬝ᵥ v = -v ⟨j, hj_lt⟩ := by
          simp only [dotProduct, decodeIntVec, unitIntVec_getD]
          rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
          · simp [hj_lt]
          · intro k _ hkj
            have hk_ne : k.val ≠ j := fun h => hkj (Fin.ext h)
            simp [k.isLt, hk_ne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hdot x, hdot c]
        have hxj : -(((2 ^ P.solExp : ℕ) : ℝ) + 1) ≤ x ⟨j, hj_lt⟩ :=
          (abs_le.mp (hx.1 ⟨j, hj_lt⟩)).1
        have hcj : ((2 ^ P.solExp : ℕ) : ℝ) + 1 < -c ⟨j, hj_lt⟩ := by
          simp only [c, decodeCenter, ← neg_div, lt_div_iff₀ hpowP_pos]
          have hgtR : (((((2 ^ P.solExp : ℕ) : ℤ) + 1) * ((2 ^ P.precBits : ℕ) : ℤ) : ℤ) : ℝ) <
              ((-(u.getD j 0) : ℤ) : ℝ) := Int.cast_lt.mpr hj_gt
          rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_neg, Int.cast_natCast,
            Int.cast_natCast] at hgtR
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using hgtR
        linarith only [hxj, hcj]
    | none =>
      cases hfind3 : C.find? (fun ineq =>
          decide ((((2 ^ P.radExp : ℕ) : ℤ) * ineq.bound + 1) * (2 ^ P.precBits : ℕ) <
            ((2 ^ P.radExp : ℕ) : ℤ) * ListMatrix.dotProduct P.numVars ineq.coeffs u)) with
      | some ineq =>
        have hineq_mem : ineq ∈ C := List.mem_of_find?_eq_some hfind3
        have hineq_gt : (((2 ^ P.radExp : ℕ) : ℤ) * ineq.bound + 1) * (2 ^ P.precBits : ℕ) <
            ((2 ^ P.radExp : ℕ) : ℤ) * ListMatrix.dotProduct P.numVars ineq.coeffs u := by
          have h := List.find?_some hfind3
          simp only [decide_eq_true_eq] at h
          exact h
        refine ⟨by simp, fun k => ?_, fun x hx => ?_⟩
        · rw [getD_map_range P.numVars _ 0 k.isLt]
          by_cases hk : k.val < ineq.coeffs.length
          · exact abs_le_two_pow_lpCoeffBits hineq_mem
              (Or.inl (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk))
          · rw [List.getD_eq_default _ _ (not_lt.mp hk), abs_zero]; positivity
        · obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hineq_mem
          have hxi := hx.2 ⟨idx, hidx⟩
          have hdot_x : decodeIntVec P.numVars
              ((List.range P.numVars).map fun j => C[idx].coeffs.getD j 0) ⬝ᵥ x =
              ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨idx, hidx⟩ := by
            simp only [dotProduct, mulVec, decodeIntVec, LPFeasibility.matrix, map_apply, of_apply]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [getD_map_range P.numVars _ 0 j.isLt]
          have hdot_c : decodeIntVec P.numVars
              ((List.range P.numVars).map fun j => C[idx].coeffs.getD j 0) ⬝ᵥ c =
              ((ListMatrix.dotProduct P.numVars C[idx].coeffs u : ℤ)
                : ℝ) / (2 : ℝ) ^ P.precBits := by
            rw [listDotProduct_eq_fin_dotProduct, Int.cast_sum, Finset.sum_div]
            simp only [dotProduct, decodeIntVec, c, decodeCenter, Int.cast_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [getD_map_range P.numVars _ 0 j.isLt, mul_div_assoc]
          rw [hdot_x, hdot_c]
          have hgtR : (((2 : ℝ) ^ P.radExp) * (C[idx].bound : ℝ) + 1) * (2 : ℝ) ^ P.precBits <
              (2 : ℝ) ^ P.radExp * ((ListMatrix.dotProduct P.numVars C[idx].coeffs u : ℤ) : ℝ) := by
            have h0 := Int.cast_lt (R := ℝ).mpr hineq_gt
            rw [Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_one,
              Int.cast_natCast, Int.cast_natCast] at h0
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using h0
          have hcb_lt : (C[idx].bound : ℝ) + ((2 : ℝ) ^ P.radExp)⁻¹ <
              ((ListMatrix.dotProduct P.numVars C[idx].coeffs u : ℤ)
                : ℝ) / (2 : ℝ) ^ P.precBits := by
            rw [lt_div_iff₀ hpowP_pos]
            have hdiv := (div_lt_iff₀ hpowR_pos).mpr (hgtR.trans_eq (mul_comm _ _))
            have hsimp : (((2 : ℝ) ^ P.radExp) * (C[idx].bound : ℝ) + 1) * (2 : ℝ) ^ P.precBits /
                (2 : ℝ) ^ P.radExp = ((C[idx].bound : ℝ) + ((2 : ℝ) ^ P.radExp)⁻¹) *
                (2 : ℝ) ^ P.precBits := by
              field_simp [hpowR_pos.ne']
            linarith only [hdiv, hsimp]
          have hrhs_eq : (LPFeasibility.rhs C ⟨idx, hidx⟩ : ℝ) = (C[idx].bound : ℝ) := rfl
          linarith only [hxi, hcb_lt, hrhs_eq]
      | none =>
        refine ⟨fun j => ?_, fun i => ?_⟩
        · have h1 : ¬((((2 ^ P.solExp : ℕ) : ℤ) + 1) * (2 ^ P.precBits : ℕ) < u.getD j.val 0) := by
            have h := List.find?_eq_none.mp hfind1 j.val (List.mem_range.mpr j.isLt)
            simp only [decide_eq_true_eq] at h
            exact h
          have h2 : ¬((((2 ^ P.solExp : ℕ) : ℤ) +
            1) * (2 ^ P.precBits : ℕ) < -(u.getD j.val 0)) := by
            have h := List.find?_eq_none.mp hfind2 j.val (List.mem_range.mpr j.isLt)
            simp only [decide_eq_true_eq] at h
            exact h
          rw [abs_le]
          constructor
          · change -(((2 ^ P.solExp : ℕ) : ℝ) + 1) ≤ (u.getD j.val 0 : ℝ) / (2 : ℝ) ^ P.precBits
            rw [le_div_iff₀ hpowP_pos]
            have hZ : -((((2 ^ P.solExp : ℕ) : ℤ) + 1) * (2 ^ P.precBits : ℕ)) ≤
              u.getD j.val 0 := by
              omega
            have hR := Int.cast_le (R := ℝ).mpr hZ
            rw [Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast,
              Int.cast_natCast, ← neg_mul] at hR
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR
          · change (u.getD j.val 0 : ℝ) / (2 : ℝ) ^ P.precBits ≤ ((2 ^ P.solExp : ℕ) : ℝ) + 1
            rw [div_le_iff₀ hpowP_pos]
            have hZ : u.getD j.val 0 ≤ (((2 ^ P.solExp : ℕ) : ℤ) + 1) * (2 ^ P.precBits : ℕ) := by
              omega
            have hR := Int.cast_le (R := ℝ).mpr hZ
            rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast, Int.cast_natCast] at hR
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using hR
        · have h3 : ¬((((2 ^ P.radExp : ℕ) : ℤ) * C[i.1].bound + 1) * (2 ^ P.precBits : ℕ) <
              ((2 ^ P.radExp : ℕ) : ℤ) * ListMatrix.dotProduct P.numVars C[i.1].coeffs u) := by
            have h := List.find?_eq_none.mp hfind3 C[i.1] (List.getElem_mem i.2)
            simp only [decide_eq_true_eq] at h
            exact h
          have hleR :
              (2 : ℝ) ^ P.radExp * ((ListMatrix.dotProduct P.numVars C[i.1].coeffs u : ℤ) : ℝ) ≤
              (((2 : ℝ) ^ P.radExp) * (C[i.1].bound : ℝ) + 1) * (2 : ℝ) ^ P.precBits := by
            have h0 := Int.cast_le (R := ℝ).mpr (not_lt.mp h3)
            rw [Int.cast_mul, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_one,
              Int.cast_natCast, Int.cast_natCast] at h0
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using h0
          have hdot_c : ((LPFeasibility.matrix C P.numVars).map (Int.cast : ℤ → ℝ) *ᵥ c) i =
              ((ListMatrix.dotProduct P.numVars C[i.1].coeffs u : ℤ)
                : ℝ) / (2 : ℝ) ^ P.precBits := by
            rw [listDotProduct_eq_fin_dotProduct, Int.cast_sum, Finset.sum_div]
            simp only [mulVec, dotProduct, LPFeasibility.matrix, map_apply, of_apply, c,
              decodeCenter, Int.cast_mul]
            refine Finset.sum_congr rfl fun j _ => by rw [mul_div_assoc]
          rw [hdot_c, div_le_iff₀ hpowP_pos]
          have hsimp : (((2 : ℝ) ^ P.radExp) * (C[i.1].bound : ℝ) + 1) * (2 : ℝ) ^ P.precBits /
              (2 : ℝ) ^ P.radExp = ((LPFeasibility.rhs C i : ℝ) + ((2 : ℝ) ^ P.radExp)⁻¹) *
              (2 : ℝ) ^ P.precBits := by
            simp only [LPFeasibility.rhs]; field_simp [hpowR_pos.ne']
          have hdiv := (le_div_iff₀ hpowR_pos).mpr ((mul_comm _ _).trans_le hleR)
          linarith only [hdiv, hsimp]

/-- Loop invariant after `k ≤ P.numIters` iterations of `ellipStep C P`:
records structural lengths, positive-definiteness and eigenvalue sandwich of `A_k`, center norm
bound (ensuring bounded integer encodings), containment of `perturbedSet C`, and either `found`
or exponential volume decay. -/
structure EllipInv (C : List LinearInequality) (k : ℕ) (st : EllipState) : Prop where
  u_len : st.2.1.length = (ellipParamsOf C).numVars
  S_len : st.2.2.length = (ellipParamsOf C).numVars
  S_row_len : ∀ r ∈ st.2.2, r.length = (ellipParamsOf C).numVars
  S_symm : ∀ i j : Fin (ellipParamsOf C).numVars,
    (st.2.2.getD i.val []).getD j.val 0 = (st.2.2.getD j.val []).getD i.val 0
  A_pd : (decodeShape (ellipParamsOf C) st.2.2).PosDef
  eig_lo : (decodeShape (ellipParamsOf C) st.2.2 -
    (((4 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ (ellipParamsOf C).radExp) ^ 2) •
      (1 : Matrix (Fin (ellipParamsOf C).numVars) (Fin (ellipParamsOf C).numVars) ℝ)).PosSemidef
  eig_hi : ((((2 : ℝ) ^ k) * ((2 : ℝ) ^ (ellipParamsOf C).radExp) ^ 2) •
      (1 : Matrix (Fin (ellipParamsOf C).numVars) (Fin (ellipParamsOf C).numVars) ℝ) -
    decodeShape (ellipParamsOf C) st.2.2).PosSemidef
  center_bound : ∀ i : Fin (ellipParamsOf C).numVars,
    |(decodeCenter (ellipParamsOf C) st.2.1) i| ≤
      (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (ellipParamsOf C).radExp + 2 * (k : ℝ)
  found_sound : st.1 = true → decodeCenter (ellipParamsOf C) st.2.1 ∈ perturbedSet C
  contain : st.1 = false →
    perturbedSet C ⊆ ellipsoid (decodeShape (ellipParamsOf C) st.2.2)
      (decodeCenter (ellipParamsOf C) st.2.1)
  vol_decay : st.1 = false → (perturbedSet C).Nonempty →
    volume (ellipsoid (decodeShape (ellipParamsOf C) st.2.2)
      (decodeCenter (ellipParamsOf C) st.2.1)) ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) / (3 * (((ellipParamsOf C).numVars : ℝ) + 1)))) *
        volume (ellipsoid ((((2 : ℝ) ^ (ellipParamsOf C).radExp) ^ 2) •
          (1 : Matrix (Fin (ellipParamsOf C).numVars) (Fin (ellipParamsOf C).numVars) ℝ)) 0)

/-- The initial state `ellipInit (ellipParamsOf C)` satisfies `EllipInv C 0`. -/
theorem ellipInv_init (C : List LinearInequality) :
    EllipInv C 0 (ellipInit (ellipParamsOf C)) := by
  set P := ellipParamsOf C
  have hinit_row (i : Fin P.numVars) :
      (ellipInit P).2.2.getD i.val [] =
        (List.range P.numVars).map
          (fun j => if i.val = j then ((2 ^ (P.precBits + 2 * P.radExp) : ℕ) : ℤ) else 0) := by
    rw [ellipInit_shape, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
      List.getElem_range]
  have hinit_ent (i j : Fin P.numVars) :
      ((ellipInit P).2.2.getD i.val []).getD j.val 0 =
        if i.val = j.val then ((2 ^ (P.precBits + 2 * P.radExp) : ℕ) : ℤ) else 0 := by
    rw [hinit_row i, List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_map,
      List.getElem_range]
  have hshape : decodeShape P (ellipInit P).2.2 =
      (((2 : ℝ) ^ P.radExp) ^ 2) • (1 : Matrix (Fin P.numVars) (Fin P.numVars) ℝ) := by
    ext i j
    simp only [decodeShape, of_apply, hinit_ent i j, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one, Int.cast_natCast]
      rw [pow_add, mul_comm 2 P.radExp, pow_mul]
      push_cast
      exact mul_div_cancel_left₀ _ (by positivity)
    · have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [hij, hval]
  have hcenter : decodeCenter P (ellipInit P).2.1 = 0 := by
    funext i
    simp only [decodeCenter, ellipInit_center, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_replicate]
    simp
  refine ⟨by rw [ellipInit_center, List.length_replicate],
    by rw [ellipInit_shape, List.length_map, List.length_range],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [ellipInit_shape] at hr
    simp only [List.mem_map, List.mem_range] at hr
    rcases hr with ⟨i, _, rfl⟩
    simp only [List.length_map, List.length_range]; rfl
  · intro i j
    rw [hinit_ent i j, hinit_ent j i]
    by_cases h : i.val = j.val <;> simp [h, eq_comm]
  · rw [hshape]; exact PosDef.sq_smul_one (by positivity)
  · rw [hshape, pow_zero, inv_one, one_mul, sub_self]; exact PosSemidef.zero
  · rw [hshape, pow_zero, one_mul, sub_self]; exact PosSemidef.zero
  · intro i; rw [hcenter, Pi.zero_apply, abs_zero]; positivity
  · intro h; rw [ellipInit_found] at h; exact (Bool.false_ne_true h).elim
  · intro _
    rw [hshape, hcenter, ellipsoid_sq_smul_one (by positivity)]
    simp only [sub_zero]
    by_cases hC : C ∈ LPFeasibility
    · exact (perturbedSet_ball_sandwich hC).2
    · rw [perturbedSet_eq_empty_of_notMem hC]; exact Set.empty_subset _
  · intro _ _
    rw [hshape, hcenter]
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact le_rfl

/-- Helper: integer `ediv` rounds a real quotient to within `1`. -/
private theorem abs_ediv_sub_div_le_one (a : ℤ) {d : ℤ} (hd : 0 < d) :
    |((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmod1 : (0 : ℤ) ≤ a % d := Int.emod_nonneg a hd.ne'
  have hmod2 : a % d < d := Int.emod_lt_of_pos a hd
  have hdiv : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hdiff : ((a / d : ℤ) : ℝ) - (a : ℝ) / (d : ℝ) = -((a % d : ℤ) : ℝ) / (d : ℝ) := by
    have hdivR : (d : ℝ) * ((a / d : ℤ) : ℝ) + ((a % d : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast hdiv
    field_simp [hdR.ne']
    linarith
  rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by exact_mod_cast hmod1), abs_of_pos hdR,
    div_le_one hdR]
  exact_mod_cast hmod2.le

/-- Entry magnitude bound derived from the spectral upper bound `A ⪯ lam • 1`. -/
private theorem abs_entry_le_of_eig_hi {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) {lam : ℝ}
    (hhi : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef) (i j : Fin n) :
    |A i j| ≤ lam := by
  have hsingle (k l : Fin n) : Pi.single k (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single l (1 : ℝ)) = A k l := by
    simp [mulVec_single, single_dotProduct]
  have hdiag (k : Fin n) : A k k ≤ lam := by
    have hnn := hhi.dotProduct_mulVec_nonneg (Pi.single k 1)
    rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, single_dotProduct, Pi.single_eq_same, one_mul, mul_one, hsingle k k,
      sub_nonneg] at hnn
    exact hnn
  have hpos_i : 0 < A i i := by
    have h := hA.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
      (by intro h0; simpa using congrFun h0 i)
    rwa [star_trivial, hsingle i i] at h
  have hpos_j : 0 < A j j := by
    have h := hA.dotProduct_mulVec_pos (x := Pi.single j (1 : ℝ))
      (by intro h0; simpa using congrFun h0 j)
    rwa [star_trivial, hsingle j j] at h
  have hsym : A j i = A i j := by
    have := congrFun (congrFun hA.isHermitian.isSymm.eq i) j
    simpa using this
  have hdet2 : (A i j) ^ 2 ≤ A i i * A j j := by
    set v : Fin n → ℝ := (A j j) • Pi.single i 1 - (A i j) • Pi.single j 1
    have hnn := hA.posSemidef.dotProduct_mulVec_nonneg v
    have hcalc : v ⬝ᵥ (A *ᵥ v) = A j j * (A i i * A j j - (A i j) ^ 2) := by
      simp only [v, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hsingle, hsym]
      ring
    rw [star_trivial, hcalc] at hnn
    nlinarith
  have habs_sq : |A i j| ^ 2 ≤ lam ^ 2 := by
    rw [sq_abs]
    have hlam_nn : 0 ≤ lam := hpos_i.le.trans (hdiag i)
    nlinarith [hdiag i, hdiag j]
  have hlam_nn : 0 ≤ lam := hpos_i.le.trans (hdiag i)
  nlinarith [abs_nonneg (A i j)]

/-- Helper: `n + 1 ≤ 2 ^ n` for all `n ≥ 2`. -/
private theorem nat_add_one_le_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ 2 ^ n := by
  induction hn with
  | refl => norm_num
  | step _ ih => rw [pow_succ]; omega

/-- Helper for `ellipInv_step`: symmetry and Loewner sandwich `(1 + α) A_ex ⪯ A' ⪯ (1 + 2 α) A_ex`
for the integer-rounded shape matrix `S'` produced by one ellipsoid cut step. -/
private theorem ellipStep_shape_bounds (P : EllipParams) (hn2 : 2 ≤ P.numVars)
    (hp_ge : 2 * P.numIters + 5 * P.numVars + 14 ≤ P.precBits)
    {S : List (List ℤ)} {v : List ℤ} {q : ℤ} {aR : Fin P.numVars → ℝ}
    (hS_symm : ∀ i j : Fin P.numVars,
      (S.getD i.val []).getD j.val 0 = (S.getD j.val []).getD i.val 0)
    (hv_eq : ∀ i : Fin P.numVars,
      (v.getD i.val 0 : ℝ) = (2 : ℝ) ^ P.precBits * (decodeShape P S *ᵥ aR) i)
    (hq_eq : (q : ℝ) = (2 : ℝ) ^ P.precBits * (aR ⬝ᵥ (decodeShape P S *ᵥ aR)))
    (hq_pos : 0 < q)
    (hA_ex_pd : (centralCutShape (decodeShape P S) aR).PosDef)
    (hA_ex_lo_N : (centralCutShape (decodeShape P S) aR -
      ((2 : ℝ) ^ (2 * P.numIters))⁻¹ • 1).PosSemidef) :
    let n := P.numVars
    let nZ : ℤ := (n : ℤ)
    let numM : ℤ := (16 * nZ * (nZ + 1) + 3) * (nZ * nZ)
    let denM : ℤ := 16 * nZ * (nZ + 1) * (nZ * nZ - 1)
    let sDen : ℤ := denM * (nZ + 1) * q
    let S' : List (List ℤ) := (List.range n).map fun i =>
      let row := S.getD i []
      let vi := v.getD i 0
      (List.range n).map fun j =>
        (numM * ((nZ + 1) * q * row.getD j 0 - 2 * vi * v.getD j 0)) / sDen
    let A_ex := centralCutShape (decodeShape P S) aR
    let α : ℝ := 1 / (8 * (n : ℝ) * ((n : ℝ) + 1))
    (∀ i j : Fin n, (S'.getD i.val []).getD j.val 0 = (S'.getD j.val []).getD i.val 0) ∧
    (decodeShape P S' - (1 + α) • A_ex).PosSemidef ∧
    ((1 + 2 * α) • A_ex - decodeShape P S').PosSemidef := by
  let n := P.numVars
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hpowP_pos : (0 : ℝ) < (2 : ℝ) ^ P.precBits := by positivity
  set nZ : ℤ := (n : ℤ)
  set numM : ℤ := (16 * nZ * (nZ + 1) + 3) * (nZ * nZ)
  set denM : ℤ := 16 * nZ * (nZ + 1) * (nZ * nZ - 1)
  set sDen : ℤ := denM * (nZ + 1) * q
  set S' : List (List ℤ) := (List.range n).map fun i =>
    let row := S.getD i []
    let vi := v.getD i 0
    (List.range n).map fun j =>
      (numM * ((nZ + 1) * q * row.getD j 0 - 2 * vi * v.getD j 0)) / sDen
  let A := decodeShape P S
  let A' := decodeShape P S'
  let A_ex := centralCutShape A aR
  set α : ℝ := 1 / (8 * (n : ℝ) * ((n : ℝ) + 1))
  have hS'_ij (i j : Fin n) :
      (S'.getD i.val []).getD j.val 0 =
        (numM * ((nZ + 1) * q * (S.getD i.val []).getD j.val 0 -
          2 * v.getD i.val 0 * v.getD j.val 0)) / sDen := by
    simp only [S']
    rw [getD_map_range n _ [] i.isLt, getD_map_range n _ 0 j.isLt]
  have hS'_symm : ∀ i j : Fin n,
      (S'.getD i.val []).getD j.val 0 = (S'.getD j.val []).getD i.val 0 := by
    intro i j
    rw [hS'_ij i j, hS'_ij j i, hS_symm i j]
    ring_nf
  have hdenM_pos : 0 < denM := by
    have hnZ : (2 : ℤ) ≤ nZ := Int.ofNat_le.mpr hn2
    have h1 : 0 < nZ * nZ - 1 := by nlinarith only [hnZ]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hnZ]))
      (by linarith only [hnZ])) h1
  have hsDen_pos : 0 < sDen := by
    have hnZ : (2 : ℤ) ≤ nZ := Int.ofNat_le.mpr hn2
    exact mul_pos (mul_pos hdenM_pos (by linarith only [hnZ])) hq_pos
  let A_mid : Matrix (Fin n) (Fin n) ℝ := (1 + (3 / 2 : ℝ) * α) • A_ex
  have hA'_err : ∀ i j : Fin n, |A' i j - A_mid i j| ≤ ((2 : ℝ) ^ P.precBits)⁻¹ := by
    intro i j
    have hS'_ij' := hS'_ij i j
    have hAmid_eq : (2 : ℝ) ^ P.precBits * A_mid i j =
        ((numM * ((nZ + 1) * q * (S.getD i.val []).getD j.val 0 -
          2 * v.getD i.val 0 * v.getD j.val 0) : ℤ) : ℝ) / (sDen : ℝ) := by
      have hshape2 := centralCutShape_of_two_le_card A aR (by simpa using hn2)
      have hqR_pos : 0 < aR ⬝ᵥ (A *ᵥ aR) := by
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        rw [hq_eq] at hq0
        exact pos_of_mul_pos_right hq0 hpowP_pos.le
      have hAmid_ij : A_mid i j =
          (1 + (3 / 2 : ℝ) * α) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) *
            (A i j - (2 / ((n : ℝ) + 1)) *
              (((A *ᵥ aR) i * (A *ᵥ aR) j) / (aR ⬝ᵥ (A *ᵥ aR)))) := by
        simp only [A_mid, A_ex, hshape2, Matrix.smul_apply, Matrix.sub_apply,
          Matrix.vecMulVec_apply, centralCutDir, Pi.smul_apply, smul_eq_mul, Fintype.card_fin]
        field_simp [(Real.sqrt_pos.mpr hqR_pos).ne']
        rw [Real.sq_sqrt hqR_pos.le]
        ring
      rw [hAmid_ij]
      have hratio : (1 + (3 / 2 : ℝ) * α) * ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) =
          (numM : ℝ) / (denM : ℝ) := by
        simp only [α, numM, denM, nZ]
        push_cast
        have h1 : (n : ℝ) ≠ 0 := by linarith only [hn2R]
        have h2 : (n : ℝ) + 1 ≠ 0 := by linarith only [hn2R]
        have h3 : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith only [hn2R]
        field_simp [h1, h2, h3]
        ring
      rw [hratio]
      have hS_ij : ((S.getD i.val []).getD j.val 0 : ℝ) = (2 : ℝ) ^ P.precBits * A i j := by
        simp only [A, decodeShape, of_apply, mul_div_cancel₀ _ hpowP_pos.ne']
      have hdenM_ne : (denM : ℝ) ≠ 0 := by exact_mod_cast hdenM_pos.ne'
      have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith only [hn2R]
      simp only [sDen, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_ofNat,
        nZ, Int.cast_natCast, hS_ij, hv_eq i, hv_eq j, hq_eq]
      dsimp only [A] at hqR_pos ⊢
      field_simp [hdenM_ne, hq_ne, hn1_ne, hqR_pos.ne', hpowP_pos.ne']
    have hround := abs_ediv_sub_div_le_one
      (numM * ((nZ + 1) * q * (S.getD i.val []).getD j.val 0 -
        2 * v.getD i.val 0 * v.getD j.val 0)) hsDen_pos
    rw [← hS'_ij', ← hAmid_eq] at hround
    have hdiff : A' i j - A_mid i j =
        (((S'.getD i.val []).getD j.val 0 : ℝ) - (2 : ℝ) ^ P.precBits * A_mid i j) /
          (2 : ℝ) ^ P.precBits := by
      simp only [A', decodeShape, of_apply]
      field_simp [hpowP_pos.ne']
    rw [hdiff, abs_div, abs_of_pos hpowP_pos, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_right hround (by positivity)).trans (by rw [one_mul])
  have hA'_herm : A'.IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, A', decodeShape, of_apply]
    rw [hS'_symm j i]
  have hn_err_le : (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ ≤
      (α / 2) * ((2 : ℝ) ^ (2 * P.numIters))⁻¹ := by
    have hnat : 16 * n ^ 2 * (n + 1) * 2 ^ (2 * P.numIters) ≤ 2 ^ P.precBits := by
      have h1 : 16 * n ^ 2 * (n + 1) ≤ 2 ^ (5 * n + 14) := by
        have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow hn2
        calc 16 * n ^ 2 * (n + 1) ≤ 16 * (n + 1) ^ 3 := by nlinarith
          _ ≤ 16 * (2 ^ n) ^ 3 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hn_pow 3)
          _ = 2 ^ (3 * n + 4) := by
              rw [← pow_mul, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; ring
          _ ≤ 2 ^ (5 * n + 14) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 16 * n ^ 2 * (n + 1) * 2 ^ (2 * P.numIters)
          ≤ 2 ^ (5 * n + 14) * 2 ^ (2 * P.numIters) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ (2 * P.numIters + 5 * n + 14) := by rw [← pow_add]; congr 1; ring
        _ ≤ 2 ^ P.precBits := Nat.pow_le_pow_right (by norm_num) hp_ge
    have hnatR : 16 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * P.numIters) ≤
        (2 : ℝ) ^ P.precBits := by exact_mod_cast hnat
    have hden_pos : (0 : ℝ) < 16 * (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * P.numIters) := by
      positivity
    rw [show (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ = (n : ℝ) / (2 : ℝ) ^ P.precBits by ring,
      show (α / 2) * ((2 : ℝ) ^ (2 * P.numIters))⁻¹ =
        1 / (16 * (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * P.numIters)) by
          simp only [α]; field_simp; ring,
      div_le_div_iff₀ hpowP_pos hden_pos]
    have hmul : (n : ℝ) * (16 * (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * P.numIters)) =
        16 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * P.numIters) := by ring
    linarith only [hnatR, hmul]
  have hlo_A' : (A' - (1 + α) • A_ex).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, hA'_herm.eq,
        hA_ex_pd.isHermitian.eq]
    · simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      have hpert := abs_dotProduct_mulVec_le_of_entry_le (by positivity) hA'_err w
      simp only [Fintype.card_fin] at hpert
      have hlo_w := hA_ex_lo_N.dotProduct_mulVec_nonneg w
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hlo_w
      have hdiff_w : w ⬝ᵥ (A' *ᵥ w) - (1 + (3 / 2 : ℝ) * α) * (w ⬝ᵥ (A_ex *ᵥ w)) =
          w ⬝ᵥ ((A' - A_mid) *ᵥ w) := by
        simp only [A_mid, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1 : -((n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ * (w ⬝ᵥ w)) ≤ w ⬝ᵥ ((A' - A_mid) *ᵥ w) :=
        (abs_le.mp hpert).1
      have h2 : (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ * (w ⬝ᵥ w) ≤
          (α / 2) * (w ⬝ᵥ (A_ex *ᵥ w)) := by
        have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
        calc (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ * (w ⬝ᵥ w)
            ≤ (α / 2) * ((2 : ℝ) ^ (2 * P.numIters))⁻¹ * (w ⬝ᵥ w) :=
              mul_le_mul_of_nonneg_right hn_err_le hww
          _ = (α / 2) * (((2 : ℝ) ^ (2 * P.numIters))⁻¹ * (w ⬝ᵥ w)) := by ring
          _ ≤ (α / 2) * (w ⬝ᵥ (A_ex *ᵥ w)) := mul_le_mul_of_nonneg_left hlo_w (by positivity)
      linarith only [hdiff_w, h1, h2]
  have hhi_A' : ((1 + 2 * α) • A_ex - A').PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
    · rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, star_trivial, hA'_herm.eq,
        hA_ex_pd.isHermitian.eq]
    · simp only [star_trivial, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg]
      have hpert := abs_dotProduct_mulVec_le_of_entry_le (by positivity) hA'_err w
      simp only [Fintype.card_fin] at hpert
      have hlo_w := hA_ex_lo_N.dotProduct_mulVec_nonneg w
      rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
        smul_eq_mul, sub_nonneg] at hlo_w
      have hdiff_w : w ⬝ᵥ (A' *ᵥ w) - (1 + (3 / 2 : ℝ) * α) * (w ⬝ᵥ (A_ex *ᵥ w)) =
          w ⬝ᵥ ((A' - A_mid) *ᵥ w) := by
        simp only [A_mid, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
      have h1 : w ⬝ᵥ ((A' - A_mid) *ᵥ w) ≤ (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ * (w ⬝ᵥ w) :=
        (abs_le.mp hpert).2
      have h2 : (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ * (w ⬝ᵥ w) ≤
          (α / 2) * (w ⬝ᵥ (A_ex *ᵥ w)) := by
        have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
        calc (n : ℝ) * ((2 : ℝ) ^ P.precBits)⁻¹ * (w ⬝ᵥ w)
            ≤ (α / 2) * ((2 : ℝ) ^ (2 * P.numIters))⁻¹ * (w ⬝ᵥ w) :=
              mul_le_mul_of_nonneg_right hn_err_le hww
          _ = (α / 2) * (((2 : ℝ) ^ (2 * P.numIters))⁻¹ * (w ⬝ᵥ w)) := by ring
          _ ≤ (α / 2) * (w ⬝ᵥ (A_ex *ᵥ w)) := mul_le_mul_of_nonneg_left hlo_w (by positivity)
      linarith only [hdiff_w, h1, h2]
  exact ⟨hS'_symm, hlo_A', hhi_A'⟩

/-- Helper for `ellipInv_step`: coordinatewise and quadratic-form rounding error bounds for the
integer-rounded center `u'` produced by one ellipsoid cut step. -/
private theorem ellipStep_center_bounds (P : EllipParams) (bBits k : ℕ)
    (hn2 : 2 ≤ P.numVars) (hk : k < P.numIters) (hb_le_L0 : bBits ≤ P.sizeScale)
    (hp_ge : 2 * P.numIters + 5 * P.numVars + 14 ≤ P.precBits)
    (hsqrt_ge : 2 + P.numVars + P.precBits + P.numIters + 2 * P.radExp + P.sizeScale ≤ P.sqrtBits)
    {u a v : List ℤ} {S : List (List ℤ)} {q : ℤ}
    (ha_bd : ∀ j : Fin P.numVars, |a.getD j.val 0| ≤ ((2 ^ bBits : ℕ) : ℤ))
    (hA_pd : (decodeShape P S).PosDef)
    (heig_hi : (((2 : ℝ) ^ k * ((2 : ℝ) ^ P.radExp) ^ 2) • 1 - decodeShape P S).PosSemidef)
    (hv_eq : ∀ i : Fin P.numVars,
      (v.getD i.val 0 : ℝ) = (2 : ℝ) ^ P.precBits * (decodeShape P S *ᵥ decodeIntVec P.numVars a) i)
    (hq_eq : (q : ℝ) = (2 : ℝ) ^ P.precBits *
      (decodeIntVec P.numVars a ⬝ᵥ (decodeShape P S *ᵥ decodeIntVec P.numVars a)))
    (hq_ge : (1 : ℝ) ≤ (q : ℝ))
    (hA_ex_pd : (centralCutShape (decodeShape P S) (decodeIntVec P.numVars a)).PosDef)
    (hA_ex_lo_N : (centralCutShape (decodeShape P S) (decodeIntVec P.numVars a) -
      ((2 : ℝ) ^ (2 * P.numIters))⁻¹ • 1).PosSemidef) :
    let n := P.numVars
    let s : ℕ := Nat.sqrt (q.toNat * 2 ^ (P.precBits + 2 * P.sqrtBits))
    let powShift : ℤ := ((2 ^ (P.precBits + P.sqrtBits) : ℕ) : ℤ)
    let cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (s : ℤ)
    let u' : List ℤ := (List.range n).map fun i => u.getD i 0 - (v.getD i 0 * powShift) / cDen
    let A_ex := centralCutShape (decodeShape P S) (decodeIntVec n a)
    let c_ex := centralCutCenter (decodeShape P S) (decodeCenter P u) (decodeIntVec n a)
    let c' := decodeCenter P u'
    let α : ℝ := 1 / (8 * (n : ℝ) * ((n : ℝ) + 1))
    (∀ i : Fin n, |c' i - c_ex i| ≤ 2 * ((2 : ℝ) ^ P.precBits)⁻¹) ∧
    (c_ex - c') ⬝ᵥ (A_ex⁻¹ *ᵥ (c_ex - c')) ≤ (α / 3) ^ 2 := by
  let n := P.numVars
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hpowP_pos : (0 : ℝ) < (2 : ℝ) ^ P.precBits := by positivity
  set R : ℝ := (2 : ℝ) ^ P.radExp
  let A := decodeShape P S
  let c := decodeCenter P u
  let aR : Fin n → ℝ := decodeIntVec n a
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := by linarith only [hq_ge]
    exact_mod_cast this
  set M_nat : ℕ := q.toNat * 2 ^ (P.precBits + 2 * P.sqrtBits)
  set s : ℕ := Nat.sqrt M_nat
  have hs_pos : 0 < s :=
    Nat.sqrt_pos.mpr (Nat.mul_pos (by omega) (Nat.two_pow_pos (P.precBits + 2 * P.sqrtBits)))
  set powShift : ℤ := ((2 ^ (P.precBits + P.sqrtBits) : ℕ) : ℤ)
  set cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (s : ℤ)
  set u' : List ℤ := (List.range n).map fun i => u.getD i 0 - (v.getD i 0 * powShift) / cDen
  let A_ex := centralCutShape A aR
  let c_ex := centralCutCenter A c aR
  let c' := decodeCenter P u'
  set α : ℝ := 1 / (8 * (n : ℝ) * ((n : ℝ) + 1))
  have hc'_err_coord (i : Fin n) : |c' i - c_ex i| ≤ 2 * ((2 : ℝ) ^ P.precBits)⁻¹ := by
    have hcDen_pos : 0 < cDen := mul_pos (by positivity) (by exact_mod_cast hs_pos)
    have hu'_i : u'.getD i.val 0 = u.getD i.val 0 - (v.getD i.val 0 * powShift) / cDen := by
      simp only [u']; exact getD_map_range n _ 0 i.isLt
    have hM_real : (M_nat : ℝ) = (q : ℝ) * (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) := by
      simp only [M_nat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hq_nat : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hq_pos.le
      rw [hq_nat]
    have hsqrtM : √(M_nat : ℝ) = (2 : ℝ) ^ P.sqrtBits * √((2 : ℝ) ^ P.precBits * (q : ℝ)) := by
      rw [hM_real, show (q : ℝ) * (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) =
          ((2 : ℝ) ^ P.sqrtBits) ^ 2 * ((2 : ℝ) ^ P.precBits * (q : ℝ)) by
        rw [pow_add, mul_comm 2 P.sqrtBits, pow_mul]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hcex_scaled : (2 : ℝ) ^ P.precBits * c_ex i =
        (u.getD i.val 0 : ℝ) -
          ((v.getD i.val 0 * powShift : ℤ) : ℝ) / (((n : ℝ) + 1) * √(M_nat : ℝ)) := by
      have hqR_pos : 0 < aR ⬝ᵥ (A *ᵥ aR) := by
        have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
        rw [hq_eq] at hq0
        exact pos_of_mul_pos_right hq0 hpowP_pos.le
      have hsqrt2p : √((2 : ℝ) ^ P.precBits * (q : ℝ)) =
          (2 : ℝ) ^ P.precBits * √(aR ⬝ᵥ (A *ᵥ aR)) := by
        rw [hq_eq, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      have hpowShiftR : (powShift : ℝ) = (2 : ℝ) ^ P.precBits * (2 : ℝ) ^ P.sqrtBits := by
        simp only [powShift]; rw [pow_add]; push_cast; rfl
      have hsq_ne : √(aR ⬝ᵥ (A *ᵥ aR)) ≠ 0 := (Real.sqrt_pos.mpr hqR_pos).ne'
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith only [hn2R]
      simp only [c_ex, centralCutCenter, centralCutDir, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Fintype.card_fin, c, decodeCenter, Int.cast_mul, hpowShiftR, hv_eq i,
        hsqrtM, hsqrt2p]
      rw [mul_sub, mul_div_cancel₀ _ hpowP_pos.ne']
      field_simp [hpowP_pos.ne', (by positivity : (2 : ℝ) ^ P.sqrtBits ≠ 0), hsq_ne, hn1_ne]
      dsimp only [n]
      ring
    have herr1 := abs_ediv_sub_div_le_one (v.getD i.val 0 * powShift) hcDen_pos
    have hv_abs : |(v.getD i.val 0 : ℝ)| ≤
        (2 : ℝ) ^ P.precBits * (n : ℝ) * ((2 : ℝ) ^ k * R ^ 2) * ((2 ^ bBits : ℕ) : ℝ) := by
      rw [hv_eq i, abs_mul, abs_of_pos hpowP_pos]
      have hmul_le : |(A *ᵥ aR) i| ≤
          (n : ℝ) * ((2 : ℝ) ^ k * R ^ 2) * ((2 ^ bBits : ℕ) : ℝ) := by
        simp only [mulVec, dotProduct]
        calc |∑ j : Fin n, A i j * aR j| ≤ ∑ j : Fin n, |A i j * aR j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, ((2 : ℝ) ^ k * R ^ 2) * ((2 ^ bBits : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              have haR_bd : |aR j| ≤ ((2 ^ bBits : ℕ) : ℝ) := by
                have h0 := Int.cast_le (R := ℝ).mpr (ha_bd j)
                rwa [Int.cast_abs, Int.cast_natCast] at h0
              exact mul_le_mul (abs_entry_le_of_eig_hi hA_pd heig_hi i j) haR_bd
                (abs_nonneg _) (by positivity)
          _ = (n : ℝ) * ((2 : ℝ) ^ k * R ^ 2) * ((2 ^ bBits : ℕ) : ℝ) := by
              simp [mul_assoc]
      exact (mul_le_mul_of_nonneg_left hmul_le hpowP_pos.le).trans_eq (by ring)
    have herr2 : |((v.getD i.val 0 * powShift : ℤ) : ℝ) / (cDen : ℝ) -
        ((v.getD i.val 0 * powShift : ℤ) : ℝ) / (((n : ℝ) + 1) * √(M_nat : ℝ))| ≤ 1 := by
      have hs_le : (s : ℝ) ≤ √(M_nat : ℝ) := Real.nat_sqrt_le_real_sqrt
      have hs_lt : √(M_nat : ℝ) - (s : ℝ) ≤ 1 := by
        linarith only [Real.real_sqrt_le_nat_sqrt_succ (a := M_nat)]
      have hsR_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
      have hsqM_pos : 0 < √(M_nat : ℝ) := hsR_pos.trans_le hs_le
      have hden_pos' : 0 < ((n : ℝ) + 1) * (s : ℝ) * √(M_nat : ℝ) :=
        mul_pos (mul_pos (by linarith only [hn2R]) hsR_pos) hsqM_pos
      have hcDenR : (cDen : ℝ) = ((n : ℝ) + 1) * (s : ℝ) := by simp [cDen]
      rw [hcDenR]
      have hdiff : ((v.getD i.val 0 * powShift : ℤ) : ℝ) / (((n : ℝ) + 1) * (s : ℝ)) -
          ((v.getD i.val 0 * powShift : ℤ) : ℝ) / (((n : ℝ) + 1) * √(M_nat : ℝ)) =
          ((v.getD i.val 0 * powShift : ℤ) : ℝ) * (√(M_nat : ℝ) - (s : ℝ)) /
            (((n : ℝ) + 1) * (s : ℝ) * √(M_nat : ℝ)) := by
        field_simp [(by linarith only [hn2R] : (n : ℝ) + 1 ≠ 0), hsR_pos.ne', hsqM_pos.ne']
      rw [hdiff, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_le), abs_of_pos hden_pos']
      have hs2_ge : (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) ≤ 4 * ((s : ℝ) * √(M_nat : ℝ)) := by
        have h1 : (M_nat : ℝ) < ((s : ℝ) + 1) ^ 2 := by exact_mod_cast Nat.lt_succ_sqrt' M_nat
        have h2 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
          have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
          linarith only [this]
        have h3 : (M_nat : ℝ) ≤ 4 * (s : ℝ) ^ 2 := by nlinarith only [h1, h2, hsR_pos]
        have h4 : (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) ≤ (M_nat : ℝ) := by
          rw [hM_real]
          nlinarith only [hq_ge, show (0 : ℝ) < (2 : ℝ) ^ (P.precBits +
            2 * P.sqrtBits) by positivity]
        nlinarith only [h3, h4, mul_le_mul_of_nonneg_left hs_le hsR_pos.le]
      have hden_ge : (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) / 4 ≤
          ((n : ℝ) + 1) * (s : ℝ) * √(M_nat : ℝ) := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hn2R]
        have h2 : (s : ℝ) * √(M_nat : ℝ) ≤ ((n : ℝ) + 1) * ((s : ℝ) * √(M_nat : ℝ)) :=
          le_mul_of_one_le_left (by positivity) h1
        linarith only [hs2_ge, h2]
      have hnum_le : |((v.getD i.val 0 * powShift : ℤ) : ℝ)| * (√(M_nat : ℝ) - (s : ℝ)) ≤
          (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) / 4 := by
        have hpowS : |(powShift : ℝ)| = (2 : ℝ) ^ (P.precBits + P.sqrtBits) := by
          rw [show (powShift : ℝ) = (2 : ℝ) ^ (P.precBits + P.sqrtBits) by
            simp only [powShift]; push_cast; rfl]
          exact abs_of_pos (by positivity)
        rw [Int.cast_mul, abs_mul, hpowS]
        have hmul1 : |(v.getD i.val 0 : ℝ)| * (2 : ℝ) ^ (P.precBits + P.sqrtBits) *
            (√(M_nat : ℝ) - (s : ℝ)) ≤
            |(v.getD i.val 0 : ℝ)| * (2 : ℝ) ^ (P.precBits + P.sqrtBits) :=
          mul_le_of_le_one_right (by positivity) hs_lt
        refine hmul1.trans ?_
        have h4v : 4 * |(v.getD i.val 0 : ℝ)| ≤ (2 : ℝ) ^ P.sqrtBits := by
          have hnat : 4 * (n * 2 ^ P.precBits * 2 ^ k * (2 ^ P.radExp) ^ 2 * 2 ^ bBits) ≤
              2 ^ P.sqrtBits := by
            have hn_le : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
            have hk_le : 2 ^ k ≤ 2 ^ P.numIters := Nat.pow_le_pow_right (by norm_num) hk.le
            have hb_le : 2 ^ bBits ≤ 2 ^ P.sizeScale :=
              Nat.pow_le_pow_right (by norm_num) hb_le_L0
            calc 4 * (n * 2 ^ P.precBits * 2 ^ k * (2 ^ P.radExp) ^ 2 * 2 ^ bBits)
                ≤ 4 * (2 ^ n * 2 ^ P.precBits * 2 ^ P.numIters *
                    2 ^ (2 * P.radExp) * 2 ^ P.sizeScale) := by
                  rw [← pow_mul, mul_comm P.radExp 2]
                  exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul_right _
                    (Nat.mul_le_mul (Nat.mul_le_mul_right _ hn_le) hk_le)) hb_le)
              _ = 2 ^ (2 + n + P.precBits + P.numIters + 2 * P.radExp + P.sizeScale) := by
                  rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
                  simp only [← pow_add]; congr 1; ring
              _ ≤ 2 ^ P.sqrtBits := Nat.pow_le_pow_right (by norm_num) hsqrt_ge
          have hnatR : 4 * ((2 : ℝ) ^ P.precBits * (n : ℝ) * ((2 : ℝ) ^ k * R ^ 2) *
              ((2 ^ bBits : ℕ) : ℝ)) ≤ (2 : ℝ) ^ P.sqrtBits := by
            have h0 : ((4 * (n * 2 ^ P.precBits * 2 ^ k * (2 ^ P.radExp) ^ 2 *
                2 ^ bBits) : ℕ) : ℝ) ≤ ((2 ^ P.sqrtBits : ℕ) : ℝ) := by exact_mod_cast hnat
            push_cast at h0 ⊢
            simp only [R]
            linarith only [h0]
          linarith only [hv_abs, hnatR]
        have hpow_split : (2 : ℝ) ^ (P.precBits + 2 * P.sqrtBits) =
            (2 : ℝ) ^ P.sqrtBits * (2 : ℝ) ^ (P.precBits + P.sqrtBits) := by
          rw [← pow_add]; congr 1; ring
        rw [hpow_split]
        nlinarith only [h4v, show (0 : ℝ) < (2 : ℝ) ^ (P.precBits + P.sqrtBits) by positivity]
      exact (div_le_one hden_pos').mpr (hnum_le.trans hden_ge)
    have hdiff_scaled : (2 : ℝ) ^ P.precBits * (c' i - c_ex i) =
        -(((((v.getD i.val 0 * powShift) / cDen : ℤ) : ℝ) -
            ((v.getD i.val 0 * powShift : ℤ) : ℝ) / (cDen : ℝ)) +
          (((v.getD i.val 0 * powShift : ℤ) : ℝ) / (cDen : ℝ) -
            ((v.getD i.val 0 * powShift : ℤ) : ℝ) / (((n : ℝ) + 1) * √(M_nat : ℝ)))) := by
      have hc'i : (2 : ℝ) ^ P.precBits * c' i = (u'.getD i.val 0 : ℝ) := by
        simp only [c', decodeCenter, mul_div_cancel₀ _ hpowP_pos.ne']
      rw [mul_sub, hc'i, hcex_scaled, hu'_i, Int.cast_sub]
      ring
    have habs_scaled : |(2 : ℝ) ^ P.precBits * (c' i - c_ex i)| ≤ 2 := by
      rw [hdiff_scaled, abs_neg]
      exact (abs_add_le _ _).trans (by linarith only [herr1, herr2])
    rw [abs_mul, abs_of_pos hpowP_pos] at habs_scaled
    rw [← div_eq_mul_inv, le_div_iff₀' hpowP_pos]
    exact habs_scaled
  have hc_err : (c_ex - c') ⬝ᵥ (A_ex⁻¹ *ᵥ (c_ex - c')) ≤ (α / 3) ^ 2 := by
    have hinv_le := inv_sub_inv_posSemidef
      (PosDef.one.smul (by positivity : (0 : ℝ) < ((2 : ℝ) ^ (2 * P.numIters))⁻¹))
      hA_ex_pd hA_ex_lo_N
    have hinv_smul : (((2 : ℝ) ^ (2 * P.numIters))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
        ((2 : ℝ) ^ (2 * P.numIters)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, Matrix.one_mul, mul_inv_cancel₀ (by positivity), one_smul]
    have hq_le : (c_ex - c') ⬝ᵥ (A_ex⁻¹ *ᵥ (c_ex - c')) ≤
        (2 : ℝ) ^ (2 * P.numIters) * ((c_ex - c') ⬝ᵥ (c_ex - c')) := by
      have hnn := hinv_le.dotProduct_mulVec_nonneg (c_ex - c')
      rw [star_trivial, sub_mulVec, hinv_smul, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, sub_nonneg] at hnn
      exact hnn
    have hdot_le : (c_ex - c') ⬝ᵥ (c_ex - c') ≤ (n : ℝ) * (2 * ((2 : ℝ) ^ P.precBits)⁻¹) ^ 2 := by
      calc (c_ex - c') ⬝ᵥ (c_ex - c') = ∑ i : Fin n, (c' i - c_ex i) ^ 2 := by
            simp only [dotProduct, Pi.sub_apply]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ _i : Fin n, (2 * ((2 : ℝ) ^ P.precBits)⁻¹) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hc'_err_coord i) 2
        _ = (n : ℝ) * (2 * ((2 : ℝ) ^ P.precBits)⁻¹) ^ 2 := by simp
    have hbd : (2 : ℝ) ^ (2 * P.numIters) * ((n : ℝ) * (2 * ((2 : ℝ) ^ P.precBits)⁻¹) ^ 2) ≤
        (α / 3) ^ 2 := by
      simp only [α]
      have h1 : (2 : ℝ) ^ (2 * P.numIters) * ((n : ℝ) * (2 * ((2 : ℝ) ^ P.precBits)⁻¹) ^ 2) =
          (4 * (n : ℝ) * (2 : ℝ) ^ (2 * P.numIters)) / ((2 : ℝ) ^ (2 * P.precBits)) := by
        rw [mul_pow, inv_pow, ← pow_mul, mul_comm P.precBits 2]; ring
      have h2 : (1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) / 3) ^ 2 =
          1 / (576 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2) := by field_simp; ring
      rw [h1, h2, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hnat : 4 * n * 2 ^ (2 * P.numIters) * (576 * n ^ 2 * (n + 1) ^ 2) ≤
          2 ^ (2 * P.precBits) := by
        have hn_pow : n + 1 ≤ 2 ^ n := nat_add_one_le_two_pow hn2
        have hpoly : 2304 * n ^ 3 * (n + 1) ^ 2 ≤ 2 ^ (10 * n + 28) := by
          have hn3 : n ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ n) 3
          calc 2304 * n ^ 3 * (n + 1) ^ 2
              ≤ 4096 * (n + 1) ^ 3 * (n + 1) ^ 2 := by gcongr; norm_num
            _ = 4096 * (n + 1) ^ 5 := by ring
            _ ≤ 4096 * (2 ^ n) ^ 5 := Nat.mul_le_mul_left 4096 (Nat.pow_le_pow_left hn_pow 5)
            _ = 2 ^ (5 * n + 12) := by
                rw [← pow_mul, show (4096 : ℕ) = 2 ^ 12 by norm_num, ← pow_add]; congr 1; ring
            _ ≤ 2 ^ (10 * n + 28) := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc 4 * n * 2 ^ (2 * P.numIters) * (576 * n ^ 2 * (n + 1) ^ 2)
            = 2304 * n ^ 3 * (n + 1) ^ 2 * 2 ^ (2 * P.numIters) := by ring
          _ ≤ 2 ^ (10 * n + 28) * 2 ^ (2 * P.numIters) := Nat.mul_le_mul_right _ hpoly
          _ = 2 ^ (2 * P.numIters + 10 * n + 28) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (2 * P.precBits) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    exact hq_le.trans ((mul_le_mul_of_nonneg_left hdot_le (by positivity)).trans hbd)
  exact ⟨hc'_err_coord, hc_err⟩

/-- **Inductive preservation of `EllipInv`** for every step `k < P.numIters`. -/
theorem ellipInv_step (C : List LinearInequality) {k : ℕ} {st : EllipState}
    (hk : k < (ellipParamsOf C).numIters) (hinv : EllipInv C k st) :
    EllipInv C (k + 1) (ellipStep C (ellipParamsOf C) st) := by
  set P := ellipParamsOf C
  have hn2 : 2 ≤ P.numVars := two_le_lpNumVars C
  have hnR : (2 : ℝ) ≤ (P.numVars : ℝ) := by exact_mod_cast hn2
  have hpowP_pos : (0 : ℝ) < (2 : ℝ) ^ P.precBits := by positivity
  set R : ℝ := (2 : ℝ) ^ P.radExp
  have hR_ge1 : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
  have hR2_ge1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
  -- Helper: weaken `EllipInv C k st` to `EllipInv C (k + 1) st` when state stays unchanged
  -- (only used when `st.1 = true`, or when `perturbedSet C = ∅`).
  have hweaken_true (ht : st.1 = true) : EllipInv C (k + 1) st := by
    refine ⟨hinv.u_len, hinv.S_len, hinv.S_row_len, hinv.S_symm, hinv.A_pd, ?_, ?_, ?_,
      hinv.found_sound, fun hf => absurd ht (by simp [hf]), fun hf _ => absurd ht (by simp [hf])⟩
    · have hle : ((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2 ≤ ((4 : ℝ) ^ k)⁻¹ * R ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      have hdiff : decodeShape P st.2.2 - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1 =
          (decodeShape P st.2.2 - (((4 : ℝ) ^ k)⁻¹ * R ^ 2) • 1) +
            ((((4 : ℝ) ^ k)⁻¹ * R ^ 2) - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2)) • 1 := by
        rw [sub_smul]; abel
      rw [hdiff]
      exact hinv.eig_lo.add (PosSemidef.one.smul (by linarith))
    · have hle : (2 : ℝ) ^ k * R ^ 2 ≤ (2 : ℝ) ^ (k + 1) * R ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)
      have hdiff : ((2 : ℝ) ^ (k + 1) * R ^ 2) • 1 - decodeShape P st.2.2 =
          (((2 : ℝ) ^ k * R ^ 2) • 1 - decodeShape P st.2.2) +
            ((2 : ℝ) ^ (k + 1) * R ^ 2 - (2 : ℝ) ^ k * R ^ 2) • 1 := by
        rw [sub_smul]; abel
      rw [hdiff]
      exact hinv.eig_hi.add (PosSemidef.one.smul (by linarith))
    · intro i
      have := hinv.center_bound i
      have h2k : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      push_cast
      nlinarith
  -- Case 1: already found.
  by_cases hfound : st.1 = true
  · rw [ellipStep_of_found C P hfound]
    exact hweaken_true hfound
  have hfoundF : st.1 = false := Bool.eq_false_iff.mpr hfound
  rw [ellipStep_of_not_found C P hfoundF]
  dsimp only
  have horacle := ellipSepOracle_spec C st.2.1
  dsimp only at horacle
  cases hsep : ellipSepOracle C P st.2.1 with
  | none =>
    rw [hsep] at horacle
    refine ⟨hinv.u_len, hinv.S_len, hinv.S_row_len, hinv.S_symm, hinv.A_pd, ?_, ?_, ?_,
      fun _ => horacle, fun hf => by simp at hf, fun hf _ => by simp at hf⟩
    · have hle : ((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2 ≤ ((4 : ℝ) ^ k)⁻¹ * R ^ 2 :=
        mul_le_mul_of_nonneg_right
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
          (by positivity)
      have hdiff : decodeShape P st.2.2 - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1 =
          (decodeShape P st.2.2 - (((4 : ℝ) ^ k)⁻¹ * R ^ 2) • 1) +
            ((((4 : ℝ) ^ k)⁻¹ * R ^ 2) - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2)) • 1 := by
        rw [sub_smul]; abel
      rw [hdiff]
      exact hinv.eig_lo.add (PosSemidef.one.smul (by linarith))
    · have hle : (2 : ℝ) ^ k * R ^ 2 ≤ (2 : ℝ) ^ (k + 1) * R ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by positivity)
      have hdiff : ((2 : ℝ) ^ (k + 1) * R ^ 2) • 1 - decodeShape P st.2.2 =
          (((2 : ℝ) ^ k * R ^ 2) • 1 - decodeShape P st.2.2) +
            ((2 : ℝ) ^ (k + 1) * R ^ 2 - (2 : ℝ) ^ k * R ^ 2) • 1 := by
        rw [sub_smul]; abel
      rw [hdiff]
      exact hinv.eig_hi.add (PosSemidef.one.smul (by linarith))
    · intro i
      have := hinv.center_bound i
      have h2k : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
      push_cast
      nlinarith
  | some a =>
    rw [hsep] at horacle
    obtain ⟨ha_len, ha_bd, ha_sep⟩ := horacle
    set A := decodeShape P st.2.2
    set c := decodeCenter P st.2.1
    set aR : Fin P.numVars → ℝ := decodeIntVec P.numVars a
    set v : List ℤ := (List.range P.numVars).map fun i =>
      ListMatrix.dotProduct P.numVars (st.2.2.getD i []) a
    set q : ℤ := ListMatrix.dotProduct P.numVars a v
    have hv_eq (i : Fin P.numVars) : (v.getD i.val 0 : ℝ) = (2 : ℝ) ^ P.precBits * (A *ᵥ aR) i := by
      rw [List.getD_eq_getElem _ _ (by simp [v, i.isLt]), List.getElem_map, List.getElem_range,
        listDotProduct_eq_fin_dotProduct, Int.cast_sum]
      simp only [mulVec, dotProduct, A, decodeShape, of_apply, aR, decodeIntVec, Finset.mul_sum,
        Int.cast_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hpowP_pos.ne']
    have hq_eq : (q : ℝ) = (2 : ℝ) ^ P.precBits * (aR ⬝ᵥ (A *ᵥ aR)) := by
      simp only [q]
      rw [listDotProduct_eq_fin_dotProduct, Int.cast_sum]
      simp only [dotProduct, Finset.mul_sum, Int.cast_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv_eq i]; simp only [aR, decodeIntVec]; ring
    by_cases ha0 : aR = 0
    · have hempty : perturbedSet C = ∅ := by
        ext x; simp only [Set.mem_empty_iff_false, iff_false]
        intro hx
        have hlt := ha_sep x hx
        rw [ha0, zero_dotProduct, zero_dotProduct] at hlt
        exact lt_irrefl 0 hlt
      have hq0 : q = 0 := by
        have : (q : ℝ) = 0 := by rw [hq_eq, ha0, zero_dotProduct, mul_zero]
        exact_mod_cast this
      change EllipInv C (k + 1) (if q ≤ 0 then st else _)
      simp only [hq0, le_refl, ↓reduceIte]
      refine ⟨hinv.u_len, hinv.S_len, hinv.S_row_len, hinv.S_symm, hinv.A_pd, ?_, ?_, ?_,
        hinv.found_sound, fun _ => by rw [hempty]; exact Set.empty_subset _,
        fun _ hne => absurd (hempty ▸ hne) Set.not_nonempty_empty⟩
      · have hle : ((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2 ≤ ((4 : ℝ) ^ k)⁻¹ * R ^ 2 :=
          mul_le_mul_of_nonneg_right
            (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
            (by positivity)
        have hdiff : A - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1 =
            (A - (((4 : ℝ) ^ k)⁻¹ * R ^ 2) • 1) +
              ((((4 : ℝ) ^ k)⁻¹ * R ^ 2) - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2)) • 1 := by
          rw [sub_smul]; abel
        rw [hdiff]
        exact hinv.eig_lo.add (PosSemidef.one.smul (by linarith))
      · have hle : (2 : ℝ) ^ k * R ^ 2 ≤ (2 : ℝ) ^ (k + 1) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
            (by positivity)
        have hdiff : ((2 : ℝ) ^ (k + 1) * R ^ 2) • 1 - A =
            (((2 : ℝ) ^ k * R ^ 2) • 1 - A) +
              ((2 : ℝ) ^ (k + 1) * R ^ 2 - (2 : ℝ) ^ k * R ^ 2) • 1 := by
          rw [sub_smul]; abel
        rw [hdiff]
        exact hinv.eig_hi.add (PosSemidef.one.smul (by linarith))
      · intro i
        have := hinv.center_bound i
        have h2k : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 2) :=
          pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
        push_cast
        nlinarith
    · -- Main case: `aR ≠ 0`.
      -- Since `a` has integer coordinates and `aR ≠ 0`, `aR ⬝ᵥ aR ≥ 1`.
      have ha_sq : (1 : ℝ) ≤ aR ⬝ᵥ aR := by
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha0
        have hj_int : a.getD j₀.val 0 ≠ 0 := fun h =>
          hj₀ (by simp only [aR, decodeIntVec, h, Int.cast_zero, Pi.zero_apply])
        have hj_sq : (1 : ℝ) ≤ (aR j₀) ^ 2 := by
          have h1 : (1 : ℤ) ≤ (a.getD j₀.val 0) ^ 2 := by
            have := Int.one_le_abs hj_int; nlinarith [sq_abs (a.getD j₀.val 0)]
          simp only [aR, decodeIntVec]
          exact_mod_cast h1
        have hterm : (aR j₀) ^ 2 ≤ aR ⬝ᵥ aR := by
          rw [sq]
          exact Finset.single_le_sum (fun j _ => mul_self_nonneg (aR j)) (Finset.mem_univ j₀)
        linarith
      have hquad_lo : ((4 : ℝ) ^ k)⁻¹ * R ^ 2 ≤ aR ⬝ᵥ (A *ᵥ aR) := by
        have hnn := hinv.eig_lo.dotProduct_mulVec_nonneg aR
        rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
          smul_eq_mul, sub_nonneg] at hnn
        have h1 : ((4 : ℝ) ^ k)⁻¹ * R ^ 2 * 1 ≤ ((4 : ℝ) ^ k)⁻¹ * R ^ 2 * (aR ⬝ᵥ aR) :=
          mul_le_mul_of_nonneg_left ha_sq (by positivity)
        linarith
      have h4k_le : (4 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (2 * P.numIters) := by
        have h1 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * (k + 1)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        rw [h1]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hquad_ge_inv : ((2 : ℝ) ^ (2 * P.numIters))⁻¹ ≤ aR ⬝ᵥ (A *ᵥ aR) := by
        have h1 : ((4 : ℝ) ^ (k + 1))⁻¹ ≤ ((4 : ℝ) ^ k)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
        have h2 : ((2 : ℝ) ^ (2 * P.numIters))⁻¹ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ :=
          inv_anti₀ (by positivity) h4k_le
        have h3 : ((4 : ℝ) ^ k)⁻¹ * 1 ≤ ((4 : ℝ) ^ k)⁻¹ * R ^ 2 :=
          mul_le_mul_of_nonneg_left hR2_ge1 (by positivity)
        linarith
      have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by
        rw [hq_eq]
        have h2p : (2 : ℝ) ^ (2 * P.numIters) ≤ (2 : ℝ) ^ P.precBits :=
          pow_le_pow_right₀ (by norm_num) (by dsimp only [P]; rw [ellipParamsOf_precBits]; omega)
        have h1 : (2 : ℝ) ^ P.precBits * ((2 : ℝ) ^ (2 * P.numIters))⁻¹ ≥ 1 := by
          rw [ge_iff_le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact h2p
        have h2 : (2 : ℝ) ^ P.precBits * ((2 : ℝ) ^ (2 * P.numIters))⁻¹ ≤
            (2 : ℝ) ^ P.precBits * (aR ⬝ᵥ (A *ᵥ aR)) :=
          mul_le_mul_of_nonneg_left hquad_ge_inv (by positivity)
        linarith
      have hq_pos : 0 < q := by
        have : (0 : ℝ) < (q : ℝ) := by linarith
        exact_mod_cast this
      set s : ℕ := Nat.sqrt (q.toNat * 2 ^ (P.precBits + 2 * P.sqrtBits))
      have hq_toNat_pos : 0 < q.toNat := by omega
      have hs_pos : 0 < s :=
        Nat.sqrt_pos.mpr (Nat.mul_pos hq_toNat_pos (Nat.two_pow_pos (P.precBits + 2 * P.sqrtBits)))
      have hq_not_le : ¬ (q ≤ 0) := not_le.mpr hq_pos
      have hs_ne0 : s ≠ 0 := hs_pos.ne'
      -- Name the new integer state `(u', S')` and its decoded real versions `(c', A')`.
      let n := P.numVars
      set powShift : ℤ := ((2 ^ (P.precBits + P.sqrtBits) : ℕ) : ℤ)
      set cDen : ℤ := ((n + 1 : ℕ) : ℤ) * (s : ℤ)
      set u' : List ℤ :=
        (List.range n).map fun i => st.2.1.getD i 0 - (v.getD i 0 * powShift) / cDen
      set nZ : ℤ := (n : ℤ)
      set numM : ℤ := (16 * nZ * (nZ + 1) + 3) * (nZ * nZ)
      set denM : ℤ := 16 * nZ * (nZ + 1) * (nZ * nZ - 1)
      set sDen : ℤ := denM * (nZ + 1) * q
      set S' : List (List ℤ) := (List.range n).map fun i =>
        let row := st.2.2.getD i []
        let vi := v.getD i 0
        (List.range n).map fun j =>
          (numM * ((nZ + 1) * q * row.getD j 0 - 2 * vi * v.getD j 0)) / sDen
      change EllipInv C (k + 1) (if q ≤ 0 then st else if s = 0 then st else (false, u', S'))
      simp only [hq_not_le, hs_ne0, ↓reduceIte]
      set c' := decodeCenter P u'
      set A' := decodeShape P S'
      set A_ex := centralCutShape A aR
      set c_ex := centralCutCenter A c aR
      set α : ℝ := 1 / (8 * (n : ℝ) * ((n : ℝ) + 1))
      have hα_pos : 0 < α := by positivity
      have hA_pd : A.PosDef := hinv.A_pd
      have hA_ex_pd : A_ex.PosDef := hA_pd.centralCutShape ha0
      -- Exact lower bound on `A_ex`: `2^(-2N) • 1 ⪯ (4^(-(k+1)) R²) • 1 ⪯ (1/4) A ⪯ A_ex`.
      have hA_ex_lo_step := centralCutShape_loewner_bounds hA_pd ha0 (by simpa using hn2)
      have heig_lo : (A - (((4 : ℝ) ^ k)⁻¹ * R ^ 2) • 1).PosSemidef := hinv.eig_lo
      have hA_ex_lo_k : (A_ex - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1).PosSemidef := by
        have h1 : (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) =
            (1 / 4 : ℝ) • ((((4 : ℝ) ^ k)⁻¹ * R ^ 2) • 1) := by
          rw [smul_smul]; congr 1; rw [pow_succ, mul_inv]; ring
        have hdiff : A_ex - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1 =
            (A_ex - (1 / 4 : ℝ) • A) + (1 / 4 : ℝ) • (A - (((4 : ℝ) ^ k)⁻¹ * R ^ 2) • 1) := by
          rw [h1, smul_sub]; abel
        rw [hdiff]
        exact hA_ex_lo_step.1.add (heig_lo.smul (by norm_num))
      have hA_ex_lo_N : (A_ex - ((2 : ℝ) ^ (2 * P.numIters))⁻¹ • 1).PosSemidef := by
        have hle : ((2 : ℝ) ^ (2 * P.numIters))⁻¹ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2 := by
          have h1 : ((2 : ℝ) ^ (2 * P.numIters))⁻¹ ≤ ((4 : ℝ) ^ (k + 1))⁻¹ :=
            inv_anti₀ (by positivity) h4k_le
          have h2 : ((4 : ℝ) ^ (k + 1))⁻¹ * 1 ≤ ((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2 :=
            mul_le_mul_of_nonneg_left hR2_ge1 (by positivity)
          linarith
        have hdiff : A_ex - ((2 : ℝ) ^ (2 * P.numIters))⁻¹ • 1 =
            (A_ex - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1) +
              ((((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) - ((2 : ℝ) ^ (2 * P.numIters))⁻¹) • 1 := by
          rw [sub_smul]; abel
        rw [hdiff]
        exact hA_ex_lo_k.add (PosSemidef.one.smul (by linarith))
      have hp_ge : 2 * P.numIters + 5 * P.numVars + 14 ≤ P.precBits := by
        dsimp only [P]; rw [ellipParamsOf_precBits]
      have hb_le_L0 : lpCoeffBits C ≤ P.sizeScale := by
        dsimp only [P]; rw [ellipParamsOf_sizeScale]; omega
      have hsqrt_ge : 2 + P.numVars + P.precBits + P.numIters + 2 * P.radExp + P.sizeScale ≤
          P.sqrtBits := by dsimp only [P]; rw [ellipParamsOf_sqrtBits]; omega
      obtain ⟨hS'_symm, hlo_A', hhi_A'⟩ :=
        ellipStep_shape_bounds P hn2 hp_ge hinv.S_symm hv_eq hq_eq hq_pos hA_ex_pd hA_ex_lo_N
      obtain ⟨hc'_err_coord, hc_err⟩ :=
        ellipStep_center_bounds P (lpCoeffBits C) k hn2 hk hb_le_L0 hp_ge hsqrt_ge ha_bd hinv.A_pd
          hinv.eig_hi hv_eq hq_eq hq_ge hA_ex_pd hA_ex_lo_N
      -- Apply `perturbedStep_properties`!
      have hpert := perturbedStep_properties hinv.A_pd ha0 (by simpa using hn2)
        (by simpa only [Fintype.card_fin] using hlo_A')
        (by simpa only [Fintype.card_fin] using hhi_A')
        (by simpa only [Fintype.card_fin] using hc_err)
      refine ⟨by simp only [u', List.length_map, List.length_range]; rfl,
        by simp only [S', List.length_map, List.length_range]; rfl,
        ?_, hS'_symm, hpert.1, ?_, ?_, ?_, fun h => by simp at h, ?_, ?_⟩
      · intro row hrow
        simp only [S', List.mem_map, List.mem_range] at hrow
        rcases hrow with ⟨i, _, rfl⟩
        simp only [List.length_map, List.length_range]; rfl
      · -- `eig_lo` at `k + 1`: `A' ⪰ (1 + α) A_ex ⪰ A_ex ⪰ (4^(-(k+1)) R²) • 1`.
        have hdiff : A' - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1 =
            (A' - (1 + α) • A_ex) + α • A_ex + (A_ex - (((4 : ℝ) ^ (k + 1))⁻¹ * R ^ 2) • 1) := by
          rw [add_smul, one_smul]; abel
        rw [hdiff]
        exact (hlo_A'.add (hA_ex_pd.posSemidef.smul hα_pos.le)).add hA_ex_lo_k
      · -- `eig_hi` at `k + 1`: `A' ⪯ (1 + 2 α) A_ex ⪯ (25/24)(4/3) A ⪯ 2 A ⪯ (2^(k+1) R²) • 1`.
        have hα_le : α ≤ 1 / 48 := by
          simp only [α]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hnR]
        have hcoef : (1 + 2 * α) * (4 / 3 : ℝ) ≤ 2 := by linarith only [hα_le]
        have hA_le_2k : ((2 : ℝ) ^ (k + 1) * R ^ 2) • 1 - A' =
            ((1 + 2 * α) • A_ex - A') +
            (1 + 2 * α) • ((4 / 3 : ℝ) • A - A_ex) +
            (2 - (1 + 2 * α) * (4 / 3 : ℝ)) • A +
            (2 : ℝ) • (((2 : ℝ) ^ k * R ^ 2) • 1 - A) := by
          simp only [smul_sub, sub_smul, smul_smul]
          rw [pow_succ (2 : ℝ) k]
          have : (2 : ℝ) * ((2 : ℝ) ^ k * R ^ 2) = (2 : ℝ) ^ k * 2 * R ^ 2 := by ring
          rw [this]; abel
        rw [hA_le_2k]
        exact ((hhi_A'.add (hA_ex_lo_step.2.smul (by linarith only [hα_pos]))).add
          (hinv.A_pd.posSemidef.smul (by linarith only [hcoef]))).add
          (hinv.eig_hi.smul (by norm_num))
      · -- `center_bound` at `k + 1`.
        intro i
        have h1 := hc'_err_coord i
        have h2 : |c' i - c_ex i| ≤ 2 := h1.trans (by
          have : ((2 : ℝ) ^ P.precBits)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
          linarith only [this])
        have hb_sq := norm_centralCutDir_sq_le hinv.A_pd hinv.eig_hi ha0
        have hb_i : |centralCutDir A aR i| ≤ (2 : ℝ) ^ k * R := by
          have hsq : (centralCutDir A aR i) ^ 2 ≤ ((2 : ℝ) ^ k * R) ^ 2 := by
            have hterm : (centralCutDir A aR i) ^ 2 ≤ centralCutDir A aR ⬝ᵥ centralCutDir A aR := by
              rw [sq]
              exact Finset.single_le_sum (fun j _ => mul_self_nonneg (centralCutDir A aR j))
                (Finset.mem_univ i)
            have hrhs : (2 : ℝ) ^ k * R ^ 2 ≤ ((2 : ℝ) ^ k * R) ^ 2 := by
              rw [mul_pow, ← pow_mul (2 : ℝ) k 2]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k ≤ k * 2))
                (sq_nonneg R)
            exact hterm.trans (hb_sq.trans hrhs)
          have hsq2 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at hsq2
        have hstep_c : |c_ex i - c i| ≤ (2 : ℝ) ^ k * R := by
          have heq : c_ex i - c i = -(((n : ℝ) + 1)⁻¹ * centralCutDir A aR i) := by
            simp only [c_ex, centralCutCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Fintype.card_fin]; ring
          rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity)]
          have hinv1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hnR])
          exact (mul_le_of_le_one_left (abs_nonneg _) hinv1).trans hb_i
        have hprev := hinv.center_bound i
        have htri : |c' i| ≤ |c' i - c_ex i| + |c_ex i - c i| + |c i| := by
          have heq : c' i = (c' i - c_ex i) + (c_ex i - c i) + c i := by ring
          calc |c' i| = |(c' i - c_ex i) + (c_ex i - c i) + c i| := congrArg abs heq
            _ ≤ |(c' i - c_ex i) + (c_ex i - c i)| + |c i| := abs_add_le _ _
            _ ≤ |c' i - c_ex i| + |c_ex i - c i| + |c i| := by gcongr; exact abs_add_le _ _
        have hpow_add : (2 : ℝ) ^ (k + 1) * R + (2 : ℝ) ^ k * R ≤ (2 : ℝ) ^ (k + 2) * R := by
          have h2a : (2 : ℝ) ^ (k + 2) = (2 : ℝ) ^ (k + 1) + (2 : ℝ) ^ (k + 1) := by
            rw [pow_succ]; ring
          have h2b : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
          nlinarith only [h2a, h2b, hR_ge1]
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
        linarith only [h2, hstep_c, hprev, htri, hpow_add, hcast]
      · -- `contain` at `k + 1`.
        intro _ x hx
        exact hpert.2.1 ⟨hinv.contain hfoundF hx, (ha_sep x hx).le⟩
      · -- `vol_decay` at `k + 1`.
        intro _ hne
        let E0 : Set (Fin P.numVars → ℝ) :=
          ((((2 : ℝ) ^ P.radExp) ^ 2 • (1 : Matrix (Fin P.numVars) (Fin P.numVars) ℝ)).ellipsoid 0)
        calc volume (A'.ellipsoid c')
            ≤ ENNReal.ofReal (Real.exp (-1 / (3 * ((n : ℝ) + 1)))) * volume (A.ellipsoid c) := by
              simpa only [Fintype.card_fin] using hpert.2.2
          _ ≤ ENNReal.ofReal (Real.exp (-1 / (3 * ((n : ℝ) + 1)))) *
                (ENNReal.ofReal (Real.exp (-(k : ℝ) / (3 * ((n : ℝ) + 1)))) * volume E0) := by
              gcongr; exact hinv.vol_decay hfoundF hne
          _ = ENNReal.ofReal (Real.exp (-((k + 1 : ℕ) : ℝ) / (3 * ((n : ℝ) + 1)))) *
                volume E0 := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 3; push_cast; ring

/-- Every reachable iterate `i ≤ P.numIters` satisfies `EllipInv C i`. -/
theorem ellipInv_iterate (C : List LinearInequality) {i : ℕ}
    (hi : i ≤ (ellipParamsOf C).numIters) :
    EllipInv C i ((ellipStep C (ellipParamsOf C))^[i] (ellipInit (ellipParamsOf C))) := by
  induction i with
  | zero => simpa using ellipInv_init C
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ellipInv_step C (by omega) (ih (by omega))

/-- Uniform integer entry-magnitude bound across all `i ≤ P.numIters` iterations, needed to bound
the encoded state length in `ComputableInPolyTime.iterateWith`. -/
theorem ellipState_entry_bounds (C : List LinearInequality) {i : ℕ}
    (hi : i ≤ (ellipParamsOf C).numIters) :
    let P := ellipParamsOf C
    let st := (ellipStep C P)^[i] (ellipInit P)
    let B_st : ℕ := 2 ^ (P.precBits + P.numIters + 2 * P.radExp + 4)
    st.2.1.length = P.numVars ∧
    st.2.2.length = P.numVars ∧
    (∀ r ∈ st.2.2, r.length = P.numVars) ∧
    (∀ z ∈ st.2.1, |z| ≤ (B_st : ℤ)) ∧
    (∀ r ∈ st.2.2, ∀ z ∈ r, |z| ≤ (B_st : ℤ)) := by
  set P := ellipParamsOf C
  set st := (ellipStep C P)^[i] (ellipInit P)
  set B_st : ℕ := 2 ^ (P.precBits + P.numIters + 2 * P.radExp + 4)
  have hinv := ellipInv_iterate C hi
  have hpowP_pos : (0 : ℝ) < (2 : ℝ) ^ P.precBits := by positivity
  refine ⟨hinv.u_len, hinv.S_len, hinv.S_row_len, ?_, ?_⟩
  · intro z hz
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
    have hidx' : idx < P.numVars := hinv.u_len ▸ hidx
    have hbd : |(st.2.1[idx] : ℝ)| ≤
        ((2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ P.radExp + 2 * (i : ℝ)) * (2 : ℝ) ^ P.precBits := by
      have h0 := hinv.center_bound ⟨idx, hidx'⟩
      change |(st.2.1.getD idx 0 : ℝ) / (2 : ℝ) ^ P.precBits| ≤ _ at h0
      rwa [List.getD_eq_getElem _ _ hidx, abs_div, abs_of_pos hpowP_pos,
        div_le_iff₀ hpowP_pos] at h0
    have hle : ((2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ P.radExp + 2 * (i : ℝ)) * (2 : ℝ) ^ P.precBits ≤
        (B_st : ℝ) := by
      have hi_le : (i : ℝ) ≤ (2 : ℝ) ^ P.numIters := by
        exact_mod_cast hi.trans Nat.lt_two_pow_self.le
      have h2i : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ (P.numIters + 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hR1 : (1 : ℝ) ≤ (2 : ℝ) ^ P.radExp := one_le_pow₀ (by norm_num)
      have hR2 : (2 : ℝ) ^ P.radExp ≤ ((2 : ℝ) ^ P.radExp) ^ 2 := by nlinarith
      have hsum : (2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ P.radExp + 2 * (i : ℝ) ≤
          (2 : ℝ) ^ (P.numIters + 2 * P.radExp + 4) := by
        have h1 : (2 : ℝ) ^ (P.numIters + 1) * (2 : ℝ) ^ P.radExp + 2 * (2 : ℝ) ^ P.numIters ≤
            4 * (2 : ℝ) ^ P.numIters * ((2 : ℝ) ^ P.radExp) ^ 2 := by
          have : (2 : ℝ) ^ (P.numIters + 1) = 2 * (2 : ℝ) ^ P.numIters := by rw [pow_succ]; ring
          rw [this]; nlinarith [show (0 : ℝ) < (2 : ℝ) ^ P.numIters by positivity]
        have h2 : 4 * (2 : ℝ) ^ P.numIters * ((2 : ℝ) ^ P.radExp) ^ 2 ≤
            (2 : ℝ) ^ (P.numIters + 2 * P.radExp + 4) := by
          have heq : 4 * (2 : ℝ) ^ P.numIters * ((2 : ℝ) ^ P.radExp) ^ 2 =
              (2 : ℝ) ^ (P.numIters + 2 * P.radExp + 2) := by
            rw [← pow_mul, mul_comm P.radExp 2, show (4 : ℝ) = 2 ^ 2 by norm_num]
            simp only [← pow_add]; congr 1; ring
          rw [heq]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        nlinarith
      calc ((2 : ℝ) ^ (i + 1) * (2 : ℝ) ^ P.radExp + 2 * (i : ℝ)) * (2 : ℝ) ^ P.precBits
          ≤ (2 : ℝ) ^ (P.numIters + 2 * P.radExp + 4) * (2 : ℝ) ^ P.precBits :=
            mul_le_mul_of_nonneg_right hsum hpowP_pos.le
        _ = (B_st : ℝ) := by
            simp only [B_st, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]; congr 1; ring
    have habsR : |(st.2.1[idx] : ℝ)| ≤ (B_st : ℝ) := hbd.trans hle
    exact_mod_cast habsR
  · intro r hr z hz
    obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hz
    have hi1' : i1 < P.numVars := hinv.S_len ▸ hi1
    have hj1' : j1 < P.numVars := (hinv.S_row_len _ (List.getElem_mem hi1)) ▸ hj1
    have hbd : |(st.2.2[i1][j1] : ℝ)| ≤
        (2 : ℝ) ^ i * ((2 : ℝ) ^ P.radExp) ^ 2 * (2 : ℝ) ^ P.precBits := by
      have h0 := abs_entry_le_of_eig_hi hinv.A_pd hinv.eig_hi ⟨i1, hi1'⟩ ⟨j1, hj1'⟩
      change |((st.2.2.getD i1 []).getD j1 0 : ℝ) / (2 : ℝ) ^ P.precBits| ≤ _ at h0
      rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hj1, abs_div,
        abs_of_pos hpowP_pos, div_le_iff₀ hpowP_pos] at h0
    have hle : (2 : ℝ) ^ i * ((2 : ℝ) ^ P.radExp) ^ 2 * (2 : ℝ) ^ P.precBits ≤ (B_st : ℝ) := by
      have h1 : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ P.numIters := pow_le_pow_right₀ (by norm_num) hi
      calc (2 : ℝ) ^ i * ((2 : ℝ) ^ P.radExp) ^ 2 * (2 : ℝ) ^ P.precBits
          ≤ (2 : ℝ) ^ P.numIters * ((2 : ℝ) ^ P.radExp) ^ 2 * (2 : ℝ) ^ P.precBits :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) hpowP_pos.le
        _ = (2 : ℝ) ^ (P.precBits + P.numIters + 2 * P.radExp) := by
            rw [← pow_mul, mul_comm P.radExp 2]; simp only [← pow_add]; congr 1; ring
        _ ≤ (B_st : ℝ) := by
            simp only [B_st, Nat.cast_pow, Nat.cast_ofNat]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
    have habsR : |(st.2.2[i1][j1] : ℝ)| ≤ (B_st : ℝ) := hbd.trans hle
    exact_mod_cast habsR

/-- **Correctness of the finite-precision Khachiyan ellipsoid decider**:
`lpFeasible C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`. -/
theorem lpFeasible_eq_true_iff (C : List LinearInequality) :
    lpFeasible C = true ↔ C ∈ LPFeasibility := by
  by_cases hempty : C.isEmpty
  · have hnil : C = [] := List.isEmpty_iff.mp hempty
    subst hnil
    rw [lpFeasible_eq_ite]
    simp [LPFeasibility]
  · rw [lpFeasible_eq_ite, ite_eq_right_iff.mpr fun h => (hempty h).elim, ellipRun_eq_iterate]
    set P := ellipParamsOf C
    have hinv := ellipInv_iterate C (le_refl P.numIters)
    constructor
    · intro htrue
      by_contra hnot
      have hmem := hinv.found_sound htrue
      rw [perturbedSet_eq_empty_of_notMem hnot] at hmem
      exact hmem
    · intro hmem
      by_contra hfalse
      have hF : ((ellipStep C P)^[P.numIters] (ellipInit P)).1 = false :=
        Bool.eq_false_iff.mpr hfalse
      obtain ⟨⟨z, hball⟩, _⟩ := perturbedSet_ball_sandwich hmem
      set ρ : ℝ := ((2 : ℝ) ^ (P.solExp + 3 * P.sizeScale + 4))⁻¹
      set R : ℝ := (2 : ℝ) ^ P.radExp
      have hρ_pos : 0 < ρ := by positivity
      have hR_pos : 0 < R := by positivity
      have hne : (perturbedSet C).Nonempty :=
        ⟨z, hball (by simp only [Set.mem_ofPred_eq, sub_self, zero_dotProduct]; positivity)⟩
      have hvol_le :
          volume (ellipsoid ((ρ ^ 2) • (1 : Matrix (Fin P.numVars) (Fin P.numVars) ℝ)) z) ≤
          ENNReal.ofReal (Real.exp (-(P.numIters : ℝ) / (3 * ((P.numVars : ℝ) + 1)))) *
            volume (ellipsoid ((R ^ 2) • (1 : Matrix (Fin P.numVars) (Fin P.numVars) ℝ)) 0) := by
        rw [ellipsoid_sq_smul_one hρ_pos.ne']
        exact (measure_mono (hball.trans (hinv.contain hF))).trans (hinv.vol_decay hF hne)
      rw [volume_ellipsoid_sq_smul_one hρ_pos, volume_ellipsoid_sq_smul_one hR_pos,
        ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol_le
      have hreal : ρ ^ P.numVars ≤
          Real.exp (-(P.numIters : ℝ) / (3 * ((P.numVars : ℝ) + 1))) * R ^ P.numVars := by
        have h1 := (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
          volume_ellipsoid_one_zero_lt_top.ne).mp hvol_le
        simp only [Fintype.card_fin] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      have hlog := Real.log_le_log (by positivity) hreal
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
        Real.log_pow] at hlog
      have hR_div_ρ : Real.log R - Real.log ρ =
          ((2 * P.solExp + 4 * P.sizeScale + 6 : ℕ) : ℝ) * Real.log 2 := by
        simp only [R, ρ, Real.log_inv, Real.log_pow, sub_neg_eq_add]
        push_cast
        have : P.radExp = P.solExp + P.sizeScale + 2 := rfl
        rw [this]
        push_cast
        ring
      have hlog2_lt1 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have hN_le : (P.numIters : ℝ) ≤
          3 * ((P.numVars : ℝ) + 1) * (P.numVars : ℝ) *
            ((2 * P.solExp + 4 * P.sizeScale + 6 : ℕ) : ℝ) := by
        have h1 : (P.numIters : ℝ) / (3 * ((P.numVars : ℝ) + 1)) ≤
            (P.numVars : ℝ) * (Real.log R - Real.log ρ) := by
          rw [neg_div] at hlog; linarith
        rw [div_le_iff₀ (by positivity), hR_div_ρ] at h1
        have h2 : (P.numVars : ℝ) * (((2 * P.solExp + 4 * P.sizeScale + 6 : ℕ) : ℝ) * Real.log 2) *
            (3 * ((P.numVars : ℝ) + 1)) ≤
            3 * ((P.numVars : ℝ) + 1) * (P.numVars : ℝ) *
              ((2 * P.solExp + 4 * P.sizeScale + 6 : ℕ) : ℝ) := by
          have hnn : 0 ≤ 3 * ((P.numVars : ℝ) + 1) * (P.numVars : ℝ) *
              ((2 * P.solExp + 4 * P.sizeScale + 6 : ℕ) : ℝ) := by positivity
          nlinarith
        linarith
      have hN_def : (P.numIters : ℝ) =
          3 * (P.numVars : ℝ) * ((P.numVars : ℝ) + 1) *
            ((2 * P.solExp + 4 * P.sizeScale + 6 : ℕ) : ℝ) + 1 := by
        dsimp only [P]; rw [ellipParamsOf_numIters]; push_cast; ring
      linarith

end Papers.arxiv_2601_13410

