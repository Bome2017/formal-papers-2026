module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Koshevoy, Vadim Schechtman, Alexander
   Varchenko, "Quaternities, correspondences, and tetrahedron equations (Summa tetralogiae)",
   arXiv:2601.18039, https://arxiv.org/abs/2601.18039. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18039.BerensteinZelevinsky
public import Papers.arxiv_2601_18039.Combinatorics
public import Papers.arxiv_2601_18039.FlaconOperation
public import Papers.arxiv_2601_18039.LongProducts
public import Papers.arxiv_2601_18039.MatrixEmbed
public import Papers.arxiv_2601_18039.Quaternity
public import Papers.arxiv_2601_18039.SergeevEvolution
public import Papers.arxiv_2601_18039.SmallerCorrespondence
public import Papers.arxiv_2601_18039.SmallerSonnet
public import Papers.arxiv_2601_18039.SonnetEquation18
public import Papers.arxiv_2601_18039.TripleOperation
public import Papers.arxiv_2601_18039.WronskianEvolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples for `arXiv:2601.18039`

This module provides compiling Lean 4 counterexamples on genuine carriers satisfying all standing
and local hypotheses of `bz-wronskians6.tex` for every
statement discrepancy documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2601_18039.erratum_a42_card_ne_14` (§1.2, §6.6).
* `Papers.arxiv_2601_18039.erratum_intermediate_longProduct_not_cUpperBorel` (§1.7).
* `Papers.arxiv_2601_18039.erratum_last_flagNormalizedBasis_coeff` (§2.2).
* `Papers.arxiv_2601_18039.erratum_wronskian_bzOpVec_coeff`,
  `Papers.arxiv_2601_18039.erratum_wronskian_ode_no_poly_solution` (§3.3–3.6).
* `Papers.arxiv_2601_18039.erratum_smaller_spurious_constraints_and_15d_fiber`,
  `Papers.arxiv_2601_18039.erratum_smaller_SR_a2_and_b1_ne_b3` (§7).
* `Papers.arxiv_2601_18039.erratum_lusztig_CMinus_a4a6_typo` (§9).
* `Papers.arxiv_2601_18039.erratum_flacon_sergeevBeta_specialization`,
  `Papers.arxiv_2601_18039.erratum_flacon_tail_prefactor_swap` (§10).
* `Papers.arxiv_2601_18039.erratum_permutDecomp_and_wronskianCoord_leftPerm` (§12.3–12.5, §13.2).

## Source correspondence

* Compiled `bz-wronskians6.tex` (`L183–3530`), Items 1–9 of
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2601_18039

open AlgebraicGeometry Matrix Polynomial TauCeti
open scoped PowerSeries

/-! ### 1. Cardinality of $A(4, 2)$ (§1.2, §6.6) -/

/-- The 14 reduced decompositions of $w_0(4)$ appearing along the chains $C_+$ and $C_-$ in
`bz-wronskians6.tex:292–311`. -/
def chainWordsA42 : List A42Obj :=
  [.w121321, .w212321, .w213231, .w231231, .w231213, .w232123, .w323123,
   .w321323, .w123121, .w123212, .w132312, .w132132, .w312132, .w321232]

/-- Disproof of $|A(4, 2)| = 14$ (`L258`, `L340`, `L1088`): `RedDecomp 4` has cardinality `16`,
and `(213213)` and `(312312)` are distinct valid elements omitted from the 14-element list
`chainWordsA42`. -/
theorem erratum_a42_card_ne_14 :
    Nat.card (RedDecomp 4) = 16 ∧
      Nat.card (RedDecomp 4) ≠ 14 ∧
      chainWordsA42.length = 14 ∧
      A42Obj.w213213 ∉ chainWordsA42 ∧
      A42Obj.w312312 ∉ chainWordsA42 ∧
      a42ObjEquivRedDecompFour .w213213 ≠ a42ObjEquivRedDecompFour .w312312 := by
  refine ⟨natCard_redDecomp_four, by rw [natCard_redDecomp_four]; decide, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro h
    exact absurd (a42ObjEquivRedDecompFour.injective h) (by decide)

/-! ### 2. Intermediate Products Along Reduced Decompositions (§1.7) -/

private lemma longProductGL_three_one_matrix :
    let u := minRedDecomp 3
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚˣ := fun _ ↦ 1
    let c : ℕ → ℚˣ := fun _ ↦ 1
    (longProductGL 3 u.1 a b c 1 : Matrix (Fin 3) (Fin 3) ℚ) =
      !![1, 1, 0; 1, 0, 0; 0, 0, 1] := by
  intro u a b c
  have hu : u.1 = [0, 1, 0] := by
    dsimp only [u]; rw [minRedDecomp_three]; rfl
  rw [coe_longProductGL, hu]
  have hsucc := longProductMat_succ_of_lt (R := ℚ) 3 ([0, 1, 0] : List (Fin 2)) a
    (fun m ↦ (b m : ℚ)) (fun m ↦ (c m : ℚ)) (k := 0) (by decide)
  trans longProductMat 3 ([0, 1, 0] : List (Fin 2)) a
      (fun m ↦ (b m : ℚ)) (fun m ↦ (c m : ℚ)) 0 *
      phiEmbed 3 (([0, 1, 0] : List (Fin 2))[0]) (matThreeParam (a 0) (b 0 : ℚ) (c 0 : ℚ))
  · exact hsucc
  · rw [longProductMat_zero, one_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phiEmbed_def, matThreeParam_def, a, b, c]

/-- Disproof of the intermediate-step claim in §1.7 (`L456–457`): for `n = 3`, `minRedDecomp 3`,
and `A_i = matThreeParamGL 1 1 1 ∈ cUpperBorel 2 ℚ`, the intermediate product `B_1` has
`(B_1 : Matrix (Fin 3) (Fin 3) ℚ) 2 2 = 1 ≠ 0` and therefore does not lie in `cUpperBorel 3 ℚ`,
while the full product `B_3` does. -/
theorem erratum_intermediate_longProduct_not_cUpperBorel :
    let u := minRedDecomp 3
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚˣ := fun _ ↦ 1
    let c : ℕ → ℚˣ := fun _ ↦ 1
    (∀ j, matThreeParamGL (a j) (b j) (c j) ∈ cUpperBorel 2 ℚ) ∧
      (longProductGL 3 u.1 a b c 1 : Matrix (Fin 3) (Fin 3) ℚ) 2 2 = 1 ∧
      longProductGL 3 u.1 a b c 1 ∉ cUpperBorel 3 ℚ ∧
      longProductGL 3 u.1 a b c 3 ∈ cUpperBorel 3 ℚ := by
  intro u a b c
  have hmat := longProductGL_three_one_matrix
  have h22 : (longProductGL 3 u.1 a b c 1 : Matrix (Fin 3) (Fin 3) ℚ) 2 2 = 1 := by
    rw [hmat]; norm_num
  have hu_len : u.1.length = 3 := by
    dsimp only [u]; rw [minRedDecomp_three]; rfl
  refine ⟨fun j ↦ matThreeParamGL_mem_cUpperBorel (a j) (b j) (c j), h22, ?_, ?_⟩
  · intro hmem
    have h0 := hmem.1 2 2 (by decide)
    rw [h22] at h0
    norm_num at h0
  · simpa [u, hu_len] using longProduct_mem_cUpperBorel 3 u a b c

/-! ### 3. Last Element of a $c$-Normalized Basis (§2.2) -/

/-- Disproof of the `u_{r+1} = c_r x^r / r!` typo at `L555`: for `r = 1` and `c = ![1, 2]` on the
admissible standard Taylor flag, the unique `c`-normalized basis satisfies
`(u (Fin.last 1) : ℚ[X]) = C 2 * X ≠ C (c 0 / 1!) * X`. -/
theorem erratum_last_flagNormalizedBasis_coeff :
    let b := (Polynomial.degreeLT.basis ℚ 2).unitsSMul
      (fun j ↦ Units.mk0 (j.val.factorial : ℚ)⁻¹
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val))))
    let L := Module.CompleteFlag.ofBasis b
    let c : Fin 2 → ℚˣ := ![1, Units.mk0 2 (by norm_num)]
    IsAdmissibleFlag L ∧
      ∀ u : Fin 2 → PolyDegLE ℚ 1, IsFlagNormalizedBasis L c u →
        (u (Fin.last 1) : ℚ[X]) = Polynomial.C (2 : ℚ) * Polynomial.X ∧
          (u (Fin.last 1) : ℚ[X]) ≠
            Polynomial.C (((c 0 : ℚˣ) : ℚ) / ((1 : ℕ).factorial : ℚ)) * Polynomial.X ^ 1 := by
  intro b L c
  refine ⟨stdTaylorFlag_isAdmissible ℚ 1, fun u hu ↦ ?_⟩
  have hlast := hu.apply_last
  have hlast_eq : (u (Fin.last 1) : ℚ[X]) = Polynomial.C (2 : ℚ) * Polynomial.X := by
    simpa [c, Fin.last] using hlast
  refine ⟨hlast_eq, ?_⟩
  rw [hlast_eq]
  intro h
  have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h
  simp [c] at hc

/-! ### 4. Wronskian Action and Polynomial ODE Discrepancies (§3.3–3.6) -/

/-- Disproof of the `a f_{i+1}` factor and duplicated `x` entry in `L676`, `L704`, `L726`, `L730`,
and `L739`: on `u = stdNormalizedCollection ℚ 2` (`Wr(u) = (1, 1, 1)`) with `a = 2` and `b = 3`,
`Wr(A_2(2) u)_3 = 1 ≠ 2`, `(A_2(2) u)_2 ≠ x`, and `Wr(A_1(3) A_2(2) u)_3 = 1 ≠ 2`. -/
theorem erratum_wronskian_bzOpVec_coeff :
    let u := stdNormalizedCollection ℚ 2
    let a : ℚˣ := Units.mk0 2 (by norm_num)
    let b : ℚˣ := Units.mk0 3 (by norm_num)
    u ∈ NormalizedCollectionSet ℚ 2 ∧
      wronskianSeq (bzOpVec 1 a u) 2 = 1 ∧
      wronskianSeq (bzOpVec 1 a u) 2 ≠ (a : ℚ) • wronskianSeq u 2 ∧
      (bzOpVec 1 a u 1 : ℚ[X]) ≠ Polynomial.X ∧
      wronskianSeq (bzOpVec 0 b (bzOpVec 1 a u)) 2 = 1 ∧
      wronskianSeq (bzOpVec 0 b (bzOpVec 1 a u)) 2 ≠ (a : ℚ) • wronskianSeq u 2 := by
  intro u a b
  have hex := bzOpVec_std_examples (K := ℚ) (r := 2) (by omega) a b
  dsimp only at hex
  have hu2 : wronskianSeq u 2 = 1 := wronskianSeq_stdNormalizedCollection 2 2
  have hw1 : wronskianSeq (bzOpVec 1 a u) 2 = 1 := hex.2.1.2.2
  have hw2 : wronskianSeq (bzOpVec 0 b (bzOpVec 1 a u)) 2 = 1 := hex.2.2.2.2.2
  have hv1 : (bzOpVec 1 a u 1 : ℚ[X]) =
      Polynomial.C ((a⁻¹ : ℚˣ) : ℚ) * Polynomial.X +
        Polynomial.C (2⁻¹ : ℚ) * Polynomial.X ^ 2 := hex.1.2.1
  refine ⟨stdNormalizedCollection_mem ℚ 2, hw1, ?_, ?_, hw2, ?_⟩
  · rw [hw1, hu2]
    intro h
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) h
    norm_num [a] at h0
  · rw [hv1]
    intro h
    have h2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h
    simp [Polynomial.coeff_X] at h2
  · rw [hw2, hu2]
    intro h
    have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) h
    norm_num [a] at h0

/-- Disproof of polynomial solvability on general `W_{r+1}` in `L690–697`: for `r = 2` and
`f = ![1, 1 + X^2, 1] ∈ wronskianSpace ℚ 2`, no polynomial `h : ℚ[X]` solves `Wr(f_1, h) = f_0 f_2`
(whereas a unique solution exists in `ℚ⟦X⟧` by `existsUnique_powerSeries_wronskian_ode`). -/
theorem erratum_wronskian_ode_no_poly_solution :
    let f : Fin 3 → ℚ[X] := ![1, 1 + Polynomial.X ^ 2, 1]
    f ∈ wronskianSpace ℚ 2 ∧
      (¬ ∃ h : ℚ[X],
        (Polynomial.derivative' : Derivation ℚ ℚ[X] ℚ[X]).wronskian ![f 1, h] = f 0 * f 2) ∧
      ∃! h : ℚ⟦X⟧,
        (PowerSeries.derivative : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧).wronskian
            ![((f 1 : ℚ[X]) : ℚ⟦X⟧), h] = ((f 0 * f 2 : ℚ[X]) : ℚ⟦X⟧) ∧
          PowerSeries.constantCoeff h = 0 := by
  intro f
  refine ⟨fun j ↦ by fin_cases j <;> simp [f], ?_, ?_⟩
  · rintro ⟨h, hh⟩
    rw [Derivation.wronskian_pair] at hh
    change (1 + Polynomial.X ^ 2) * Polynomial.derivative h -
        h * Polynomial.derivative (1 + Polynomial.X ^ 2) = 1 * 1 at hh
    rw [mul_one] at hh
    have hder : Polynomial.derivative (1 + Polynomial.X ^ 2 : ℚ[X]) = 2 * Polynomial.X := by
      simp
      ring
    rw [hder] at hh
    by_cases h0 : h = 0
    · simp [h0] at hh
    · set d := h.natDegree
      have hhd_ne : h.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h0
      have hc_d1 :
          ((1 + Polynomial.X ^ 2) * Polynomial.derivative h - h * (2 * Polynomial.X)).coeff
            (d + 1) =
            ((d : ℚ) - 2) * h.coeff d := by
        have h1 : ((1 + Polynomial.X ^ 2) * Polynomial.derivative h).coeff (d + 1) =
            (Polynomial.derivative h).coeff (d + 1) +
              (Polynomial.X ^ 2 * Polynomial.derivative h).coeff (d + 1) := by
          rw [add_mul, one_mul, Polynomial.coeff_add]
        have hder_deg : (Polynomial.derivative h).natDegree < d + 1 := by
          by_cases hd0 : d = 0
          · have : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
            rw [this, Polynomial.derivative_C]
            simp
          · exact lt_trans (Polynomial.natDegree_derivative_lt (by omega)) (Nat.lt_succ_self d)
        have hder_top : (Polynomial.derivative h).coeff (d + 1) = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt hder_deg
        have hX2 : (Polynomial.X ^ 2 * Polynomial.derivative h).coeff (d + 1) =
            (d : ℚ) * h.coeff d := by
          by_cases hd0 : d = 0
          · have hC : h = Polynomial.C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
            rw [hd0, hC, Polynomial.derivative_C]
            simp
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hd0
            rw [hm, show m.succ + 1 = m + 2 by omega, Polynomial.coeff_X_pow_mul,
              Polynomial.coeff_derivative]
            push_cast
            ring
        have h2X : (h * (2 * Polynomial.X)).coeff (d + 1) = 2 * h.coeff d := by
          have : h * (2 * Polynomial.X) = Polynomial.C (2 : ℚ) * (h * Polynomial.X) := by
            simp only [map_ofNat]
            ring
          rw [this, Polynomial.coeff_C_mul, Polynomial.coeff_mul_X]
        rw [Polynomial.coeff_sub, h1, hder_top, zero_add, hX2, h2X]
        ring
      have h1_d1 : (1 : ℚ[X]).coeff (d + 1) = 0 := by
        rw [Polynomial.coeff_one, ite_eq_right]
        exact fun h' ↦ absurd h'.symm (Nat.zero_ne_add_one d)
      have hc_eq : ((d : ℚ) - 2) * h.coeff d = 0 := by
        rw [← hc_d1, hh, h1_d1]
      rw [mul_eq_zero] at hc_eq
      have hd_eq : d = 2 := by
        have hd_cast : ((d : ℚ) - 2) = 0 := hc_eq.resolve_right hhd_ne
        have : (d : ℚ) = (2 : ℕ) := by linear_combination hd_cast
        exact_mod_cast this
      have hdeg2 : h.natDegree = 2 := hd_eq
      have h_expand : h = Polynomial.C (h.coeff 0) + Polynomial.C (h.coeff 1) * Polynomial.X +
          Polynomial.C (h.coeff 2) * Polynomial.X ^ 2 := by
        ext k
        rcases lt_or_ge k 3 with hk | hk
        · interval_cases k <;> simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
            show k ≠ 0 by omega, show 1 ≠ k by omega, show k ≠ 2 by omega]
      have h0coeff := congrArg (fun p : ℚ[X] ↦ p.coeff 0) hh
      have h2coeff := congrArg (fun p : ℚ[X] ↦ p.coeff 2) hh
      have hh_explicit :
          (1 + Polynomial.X ^ 2) * Polynomial.derivative h - h * (2 * Polynomial.X) =
            Polynomial.C (h.coeff 1) +
              Polynomial.C (2 * h.coeff 2 - 2 * h.coeff 0) * Polynomial.X -
              Polynomial.C (h.coeff 1) * Polynomial.X ^ 2 := by
        nth_rw 1 2 [h_expand]
        simp only [Polynomial.derivative_add, Polynomial.derivative_C, zero_add,
          Polynomial.derivative_X, mul_one, Polynomial.derivative_mul, Polynomial.derivative_X_pow,
          Polynomial.C_sub, Polynomial.C_mul, Nat.cast_ofNat, map_ofNat]
        ring
      rw [hh_explicit] at h0coeff h2coeff
      simp [Polynomial.coeff_C, Polynomial.coeff_one] at h0coeff h2coeff
      linarith
  · exact existsUnique_powerSeries_wronskian_ode ((f 1 : ℚ[X]) : ℚ⟦X⟧)
      ((f 0 * f 2 : ℚ[X]) : ℚ⟦X⟧) (by simp [f])

/-! ### 5. Two-Parameter Sonnet Constraints and 15-Dimensional Fiber (§7) -/

/-- Disproof of the spurious constraints `(1b1)`, `(2b2)`, `(4a1)`, `(4b2)`, the `a_2^{vii}`,
`b_1^{vii}`, `b_4^{vii}` formula typos (`L1748`, `L1973`, `L1980`, `L2005`, `L2021`, `L2028`),
and the claim `f_+, f_- ≃_{bir} \mathbb{A}^{12}` (`L2166–2167`): over `x = 1`, `u = ![2, 3, 1, 2]`
and `v = smallUpperToLower x u = ![1, 2, 4, 3/2]` satisfy `(x, z) ∈ smallCPlusOpen ℚ ∩
smallCMinusOpen ℚ` while violating all four constraints and the misprinted formulas (both `L1980`
and `L2028`), and four distinct points over the same `x` demonstrate the 3-dimensional fiber. -/
theorem erratum_smaller_spurious_constraints_and_15d_fiber :
    let x : Fin 12 → ℚ := fun _ ↦ 1
    let u : Fin 4 → ℚ := ![2, 3, 1, 2]
    let v := smallUpperToLower x u
    let z := smallUpper12 x u
    (x, u) ∈ smallUpper12Dom ℚ ∧
      (x, v) ∈ smallLower12Dom ℚ ∧
      (x, z) ∈ smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ ∧
      v = ![1, 2, 4, 3 / 2] ∧
      u 3 ≠ x 10 * x 7 * x 9 * x 11 / (x 1 * x 3 * x 5) ∧
      u 1 ≠ x 8 * x 7 / x 11 ∧
      v 3 ≠ x 4 * x 1 * x 3 / (x 9 * x 11) ∧
      v 2 ≠ x 0 * x 11 / x 7 ∧
      z 2 ≠ u 0 * u 1 * u 2 * (x 8 * x 5 + x 4 * x 10 * x 11) / (x 4 * x 8 * x 10 * x 7) ∧
      z 1 ≠ x 1 ∧
      z 7 ≠ x 0 * x 4 * x 10 ^ 2 * x 7 * x 9 * x 11 ^ 2 /
        (v 1 * v 3 ^ 2 * x 3 * x 5 * (x 8 * x 5 + x 4 * x 10 * x 11)) ∧
      z 7 ≠ x 0 * x 4 * x 10 ^ 2 * x 7 * x 9 * x 11 ^ 2 /
        (v 1 ^ 2 * v 3 * x 3 * x 5 * (x 8 * x 5 + x 4 * x 10 * x 11)) ∧
      ∃ w1 w2 w3 w4 : Fin 15 → ℚ,
        w1 ∈ smallUpper15Dom ℚ ∧ w2 ∈ smallUpper15Dom ℚ ∧
        w3 ∈ smallUpper15Dom ℚ ∧ w4 ∈ smallUpper15Dom ℚ ∧
        smallUpper15 w1 ∈ pairFinEquiv 12 12 ℚ '' (smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ) ∧
        smallUpper15 w2 ∈ pairFinEquiv 12 12 ℚ '' (smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ) ∧
        smallUpper15 w3 ∈ pairFinEquiv 12 12 ℚ '' (smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ) ∧
        smallUpper15 w4 ∈ pairFinEquiv 12 12 ℚ '' (smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ) ∧
        smallUpper15 w1 ≠ smallUpper15 w2 ∧ smallUpper15 w1 ≠ smallUpper15 w3 ∧
        smallUpper15 w1 ≠ smallUpper15 w4 ∧
        (∀ i : Fin 12, smallUpper15 w1 ⟨i.val, by omega⟩ = x i ∧
          smallUpper15 w2 ⟨i.val, by omega⟩ = x i ∧
          smallUpper15 w3 ⟨i.val, by omega⟩ = x i ∧
          smallUpper15 w4 ⟨i.val, by omega⟩ = x i) := by
  intro x u v z
  have hx_nz : ∀ i : Fin 12, x i ≠ 0 := fun _ ↦ one_ne_zero
  have hu_nz : ∀ j : Fin 4, u j ≠ 0 := fun j ↦ by
    fin_cases j <;> simp [u]
  have hp1 : smallP1 x ≠ 0 := by norm_num [x, smallP1_def]
  have hp2 : smallP2 x ≠ 0 := by norm_num [x, smallP2_def]
  have hp3 : smallP3 x ≠ 0 := by norm_num [x, smallP3_def]
  have hp4 : smallP4 x ≠ 0 := by norm_num [x, smallP4_def]
  have hp5 : smallP5 x ≠ 0 := by norm_num [x, smallP5_def]
  have hu_dom : (x, u) ∈ smallUpper12Dom ℚ := ⟨hx_nz, hu_nz, hp1, hp2, hp3, hp5⟩
  have hv_pair := smallLower12_smallUpperToLower hu_dom hp4
  have hv_eq : v = ![1, 2, 4, 3 / 2] := by
    ext j
    fin_cases j <;> norm_num [v, smallUpperToLower_def, x, u, smallP2_def]
  have hz_closed : z = smallUpper12Closed x u := smallUpper12_eq_closed hx_nz hu_nz
  refine ⟨hu_dom, hv_pair.1,
    ⟨mem_smallCPlusOpen_iff.mpr ⟨u, hu_dom, rfl⟩,
      mem_smallCMinusOpen_iff.mpr ⟨v, hv_pair.1, hv_pair.2.symm⟩⟩,
    hv_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [u, x]
  · simp [u, x]
  · rw [hv_eq]; norm_num [x]
  · rw [hv_eq]; norm_num [x]
  · rw [hz_closed]; norm_num [smallUpper12Closed_def, smallP2_def, u, x]
  · rw [hz_closed]; norm_num [smallUpper12Closed_def, u, x]
  · rw [hz_closed, hv_eq]; norm_num [smallUpper12Closed_def, u, x]
  · rw [hz_closed, hv_eq]; norm_num [smallUpper12Closed_def, u, x]
  · let mkW : ℚ → ℚ → ℚ → (Fin 15 → ℚ) := fun p1 p2 p3 i ↦
      if i.val = 12 then p1 else if i.val = 13 then p2 else if i.val = 14 then p3 else 1
    let w1 := mkW 1 1 1
    let w2 := mkW 2 1 1
    let w3 := mkW 1 2 1
    let w4 := mkW 1 1 2
    have hmem_fn : ∀ p1 p2 p3 : ℚ, p1 ≠ 0 → p2 ≠ 0 → p3 ≠ 0 →
        mkW p1 p2 p3 ∈ smallUpper15Dom ℚ ∧
          smallUpper15 (mkW p1 p2 p3) ∈
            pairFinEquiv 12 12 ℚ '' (smallCPlusOpen ℚ ∩ smallCMinusOpen ℚ) := by
      intro p1 p2 p3 hp1' hp2' hp3'
      have hx_eq : (fun i : Fin 12 ↦ mkW p1 p2 p3 ⟨i.val, by omega⟩) = x := by
        ext i; simp [mkW, x, show i.val ≠ 12 by omega, show i.val ≠ 13 by omega,
          show i.val ≠ 14 by omega]
      have hvec : (![1, mkW p1 p2 p3 12, mkW p1 p2 p3 13, mkW p1 p2 p3 14] : Fin 4 → ℚ) =
          ![1, p1, p2, p3] := by
        ext j; fin_cases j <;> simp [mkW]
      have hdom : mkW p1 p2 p3 ∈ smallUpper15Dom ℚ := by
        change (fun i : Fin 12 ↦ mkW p1 p2 p3 ⟨i.val, by omega⟩,
          ![1, mkW p1 p2 p3 12, mkW p1 p2 p3 13, mkW p1 p2 p3 14]) ∈ smallUpper12Dom ℚ
        rw [hx_eq, hvec]
        refine ⟨hx_nz, fun j ↦ by fin_cases j <;> simp [hp1', hp2', hp3'],
          hp1, hp2, hp3, hp5⟩
      refine ⟨hdom, ?_⟩
      have hlow := smallLower12_smallUpperToLower hdom (by rw [hx_eq]; exact hp4)
      refine ⟨(fun i ↦ mkW p1 p2 p3 ⟨i.val, by omega⟩,
        smallUpper12 (fun i ↦ mkW p1 p2 p3 ⟨i.val, by omega⟩)
          ![1, mkW p1 p2 p3 12, mkW p1 p2 p3 13, mkW p1 p2 p3 14]),
        ⟨mem_smallCPlusOpen_iff.mpr ⟨_, hdom, rfl⟩,
          mem_smallCMinusOpen_iff.mpr ⟨_, hlow.1, hlow.2.symm⟩⟩, rfl⟩
    have hw1 := hmem_fn 1 1 1 one_ne_zero one_ne_zero one_ne_zero
    have hw2 := hmem_fn 2 1 1 (by norm_num) one_ne_zero one_ne_zero
    have hw3 := hmem_fn 1 2 1 one_ne_zero (by norm_num) one_ne_zero
    have hw4 := hmem_fn 1 1 2 one_ne_zero one_ne_zero (by norm_num)
    refine ⟨w1, w2, w3, w4, hw1.1, hw2.1, hw3.1, hw4.1, hw1.2, hw2.2, hw3.2, hw4.2,
      ?_, ?_, ?_, ?_⟩
    · intro h
      have heq := smallUpper15_injOn ℚ hw1.1 hw2.1 h
      have h12 := congrFun heq 12
      norm_num [w1, w2, mkW] at h12
    · intro h
      have heq := smallUpper15_injOn ℚ hw1.1 hw3.1 h
      have h13 := congrFun heq 13
      norm_num [w1, w3, mkW] at h13
    · intro h
      have heq := smallUpper15_injOn ℚ hw1.1 hw4.1 h
      have h14 := congrFun heq 14
      norm_num [w1, w4, mkW] at h14
    · intro i
      simp [smallUpper15_apply, w1, w2, w3, w4, mkW, x,
        show i.val < 12 from i.isLt, show i.val ≠ 12 by omega,
        show i.val ≠ 13 by omega, show i.val ≠ 14 by omega]

/-! ### 6. Quasi-Inverse Composition $SR$ (§7.28) -/

/-- Disproof of the `a''_2 = a_2 b_1 / b_3` formula and superfluous `b_1 = b_3` assumption in
`L2196–2199`: at `x = of6 1 2 1 1 1 1` (with `b_1 = 2 ≠ 1 = b_3`), `y = smallRStep x 1`,
`z = smallSStep y 1`, we have `(x, y) ∈ SmallROpen ℚ`, `(y, z) ∈ smallSOpen ℚ`, `z 0 = x 0`, and
`z = x`, whereas `x 2 * x 1 / x 5 = 2 ≠ 1 = z 2`. -/
theorem erratum_smaller_SR_a2_and_b1_ne_b3 :
    let x : Fin 6 → ℚ := of6 1 2 1 1 1 1
    let y : Fin 6 → ℚ := smallRStep x 1
    let z : Fin 6 → ℚ := smallSStep y 1
    (x, y) ∈ SmallROpen ℚ ∧
      (y, z) ∈ smallSOpen ℚ ∧
      x 1 ≠ x 5 ∧
      z 0 = x 0 ∧
      z = x ∧
      z 2 ≠ x 2 * x 1 / x 5 := by
  intro x y z
  let u : Fin 7 → ℚ := fun i ↦ if hi : i.val < 6 then x ⟨i.val, hi⟩ else 1
  have hu : u ∈ smallRParamDom ℚ := ⟨fun i ↦ by fin_cases i <;> norm_num [u, x],
    by norm_num [u, x]⟩
  have hR : (x, y) ∈ SmallROpen ℚ := by
    rw [smallROpen_eq_image_smallRParam]
    refine ⟨u, hu, ?_⟩
    ext i <;> simp [smallRParam_def, u, x, y]
  have hy_nz : ∀ i : Fin 6, y i ≠ 0 := hR.2.2
  have hS : (y, z) ∈ smallSOpen ℚ := ⟨hy_nz, fun i ↦ by
    fin_cases i <;> norm_num [z, smallSStep_def, y, smallRStep_def, x], rfl⟩
  have hz0 : z 0 = x 0 := rfl
  have hid := smallS_comp_smallR_id hR hS hz0
  refine ⟨hR, hS, by norm_num [x], hz0, hid, ?_⟩
  rw [hid]
  norm_num [x]

/-! ### 7. Lusztig $C_-$ Formula Typo $a_4 a_6$ for $a_4 a_5$ (§9) -/

/-- Disproof of the `a_4 a_6` typo in three coordinates of `C_-` at `L2846–2850`: at
`a = of6 1 1 1 1 2 1 ∈ lusztigPlusDom ℚ ∩ lusztigMinusDom ℚ`, `(lusztigCMinus a) 5 = 1 / 5 ≠
1 / 4 = a_1 a_2 a_3 / (a_1 a_2 + a_1 a_5 + a_4 a_6)`. -/
theorem erratum_lusztig_CMinus_a4a6_typo :
    let a : Fin 6 → ℚ := of6 1 1 1 1 2 1
    a ∈ lusztigPlusDom ℚ ∧
      a ∈ lusztigMinusDom ℚ ∧
      lusztigCPlus a = lusztigCMinus a ∧
      (lusztigCMinus a) 5 = 1 / 5 ∧
      (lusztigCMinus a) 5 ≠ a 0 * a 1 * a 2 / (a 0 * a 1 + a 0 * a 4 + a 3 * a 5) := by
  intro a
  have h03 : a 0 + a 3 ≠ 0 := by norm_num [a]
  have h35 : a 3 + a 5 ≠ 0 := by norm_num [a]
  have hL1 : a 0 + a 3 + a 5 ≠ 0 := by norm_num [a]
  have hD1 : a 1 * a 3 + a 1 * a 5 + a 4 * a 5 ≠ 0 := by norm_num [a]
  have hD2 : a 0 * a 1 + a 0 * a 4 + a 3 * a 4 ≠ 0 := by norm_num [a]
  have hmin := lusztigCMinus_eq h03 hL1 hD1 hD2
  have h5 : (lusztigCMinus a) 5 = 1 / 5 := by
    rw [hmin]; norm_num [a]
  refine ⟨⟨h35, hL1, hD1, hD2⟩, ⟨h03, hL1, hD1, hD2⟩,
    lusztigCPlus_eq_lusztigCMinus h03 h35 hL1 hD1 hD2, h5, ?_⟩
  rw [h5]
  norm_num [a]

/-! ### 8. Two-Parametric Upper Diagonal Sergeev $(\beta)$ Specialization (§10) -/

/-- Disproof of the `c' = a + b / c` formula in `L2970–2972`: at `(a, b, c, x, y, z) =
(2, 1, 2, 1, 1, 1)` over `ℚ`, substituting `c' = a + b / c = 5 / 2` into `flaconR` violates
the `(bc/(a + bc), ac, c', 1, 1, 1)` target in coordinates `0, 3, 4, 5`, whereas the repaired
value `c' = a b / (a c + b) = 2 / 5` yields `(c + b / a, a c, c', 1, 1, 1)`. -/
theorem erratum_flacon_sergeevBeta_specialization :
    let a : ℚ := 2
    let b : ℚ := 1
    let c : ℚ := 2
    let c_paper := a + b / c
    let c_rep := a * b / (a * c + b)
    flaconR a b c 1 1 1 c_paper 0 ≠ b * c / (a + b * c) ∧
      flaconR a b c 1 1 1 c_paper 3 ≠ 1 ∧
      flaconR a b c 1 1 1 c_paper 4 ≠ 1 ∧
      flaconR a b c 1 1 1 c_paper 5 ≠ 1 ∧
      flaconR a b c 1 1 1 c_rep =
        of6 (c + b / a) (a * c) c_rep 1 1 1 := by
  intro a b c c_paper c_rep
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [flaconR_def, a, b, c, c_paper]
  · norm_num [flaconR_def, a, b, c, c_paper]
  · norm_num [flaconR_def, a, b, c, c_paper]
  · norm_num [flaconR_def, a, b, c, c_paper]
  · exact flaconR_sergeevBeta_repaired (K := ℚ) (by norm_num [a]) (by norm_num [b])
      (by norm_num [a, b, c])

/-- Disproof of the swapped third/fourth prefactors in `(upper2)` (`L3040`) and `(lower2)`
(`L3050`): at `p = 1` over `ℚ` with `(cp, ep, fp, db) = (1, 2, 3, 1)` and
`(f1, e1, d1, fb1) = (1, 2, 3, 2)`, the third/fourth tail outputs disagree with the printed
prefactors while matching `flaconUpper_tail_eq` and `flaconLower_tail_eq`. -/
theorem erratum_flacon_tail_prefactor_swap :
    let p : Fin 12 → ℚ := fun _ ↦ 1
    let uTail := flaconUpper p 1 2 3 1
    let lTail := flaconLower p 1 2 3 2
    uTail 8 ≠ 3 / (2 ^ 2 * 1) * flaconUpperP p 2 ∧
      uTail 9 ≠ 3 * flaconUpperP p 3 ∧
      lTail 8 ≠ 1 * 3 / (2 * 2) * flaconLowerR p 2 ∧
      lTail 9 ≠ 1 * 3 * flaconLowerR p 3 ∧
      uTail 8 = 3 * flaconUpperP p 2 ∧
      uTail 9 = 3 / (1 * 2 ^ 2) * flaconUpperP p 3 := by
  intro p uTail lTail
  have hu : uTail = flaconUpperClosed p 1 2 3 1 :=
    flaconUpper_eq_flaconUpperClosed one_ne_zero one_ne_zero one_ne_zero one_ne_zero
      one_ne_zero one_ne_zero (by norm_num) (by norm_num) one_ne_zero
      (by norm_num [flaconU1_def, p]) (by norm_num [flaconD1_def, p])
      (by norm_num [flaconD2_def, p]) (by norm_num [flaconD3_def, p])
  have hl : lTail = flaconLowerClosed p 1 2 3 2 :=
    flaconLower_eq_flaconLowerClosed one_ne_zero one_ne_zero one_ne_zero one_ne_zero
      one_ne_zero one_ne_zero (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [flaconL2_def, p]) (by norm_num [flaconD1_def, p])
      (by norm_num [flaconD2_def, p]) (by norm_num [flaconD3_def, p])
  rw [hu, hl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [flaconOf12_def, flaconUpperClosed_def, flaconLowerClosed_def, flaconUpperP_def,
      flaconLowerR_def, flaconD1_def, flaconD2_def, flaconD3_def, p]

/-! ### 9. Truncated Long-Product Left Permutation and Wronskian Coordinates (§12.3–12.5, §13.2) -/

/-- Disproof of the `ι(w_k)` left-permutation formula in `L3379`, `L3396`, and `L3429`: for
`n = 3`, `u = minRedDecomp 3`, `k = 1`, and `a_i = b_i = c_i = 1`, `ι(w_1) A(a)_{≤ 1}` does not lie
in `cUpperBorel 3 ℚ` (its `(2, 2)` entry equals `1 ≠ 0`), and the resulting first coordinate on
`(v_3, v_2, v_1)` has vanishing constant term `0` (whereas `wronskianCoord` with `w_0(3) w_1⁻¹`
does not vanish at `0`). -/
theorem erratum_permutDecomp_and_wronskianCoord_leftPerm :
    let u := minRedDecomp 3
    let a : ℕ → ℚ := fun _ ↦ 1
    let b : ℕ → ℚˣ := fun _ ↦ 1
    let c : ℕ → ℚˣ := fun _ ↦ 1
    let w1 := (TauCeti.permCoxeterSystem 3).wordProd (u.1.take 1)
    let wRep := Fin.revPerm * w1⁻¹
    let v := stdNormalizedCollection ℚ 2
    let vWrong := matMulVec
      ((TauCeti.permutationGL (k := ℚ) w1 * longProductGL 3 u.1 a b c 1 *
        antiDiagPermGL 3 ℚ : GL (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ) v
    w1 ≠ wRep ∧
      ((TauCeti.permutationGL (k := ℚ) w1 * longProductGL 3 u.1 a b c 1 : GL (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) 2 2 = 1 ∧
      TauCeti.permutationGL (k := ℚ) w1 * longProductGL 3 u.1 a b c 1 ∉ cUpperBorel 3 ℚ ∧
      TauCeti.permutationGL (k := ℚ) wRep * longProductGL 3 u.1 a b c 1 ∈ cUpperBorel 3 ℚ ∧
      (vWrong 0 : ℚ[X]).eval 0 = 0 ∧
      (wronskianCoord 3 u a b c v 1 0).eval 0 ≠ 0 := by
  intro u a b c w1 wRep v vWrong
  have hu : u.1 = [0, 1, 0] := by
    dsimp only [u]; rw [minRedDecomp_three]; rfl
  have hw1_eq : w1 = TauCeti.BraidGroup.transposition (n := 3) 0 := by
    dsimp only [w1]
    rw [hu, List.take_succ_cons, List.take_zero, CoxeterSystem.wordProd_cons,
      CoxeterSystem.wordProd_nil, mul_one, TauCeti.permCoxeterSystem_simple]
  have hswap : w1 = Equiv.swap (0 : Fin 3) 1 := by
    rw [hw1_eq, TauCeti.BraidGroup.transposition_eq_swap]
    congr 1
    · exact Fin.ext (TauCeti.BraidGroup.val_strand 0)
    · exact Fin.ext (TauCeti.BraidGroup.val_strandSucc 0)
  have hne : w1 ≠ wRep := by
    intro h
    have h1 := congrFun (congrArg DFunLike.coe h) (1 : Fin 3)
    dsimp only [wRep] at h1
    rw [hswap, Equiv.Perm.mul_apply, Equiv.swap_inv, Equiv.swap_apply_right,
      Fin.revPerm_apply] at h1
    revert h1; decide
  have hmem_rep :
      TauCeti.permutationGL (k := ℚ) wRep * longProductGL 3 u.1 a b c 1 ∈ cUpperBorel 3 ℚ :=
    (perm_mul_longProductGL_mem_cUpperBorel_iff 3 u a b c 1 wRep).mpr rfl
  have hnot_mem :
      TauCeti.permutationGL (k := ℚ) w1 * longProductGL 3 u.1 a b c 1 ∉ cUpperBorel 3 ℚ := by
    rw [perm_mul_longProductGL_mem_cUpperBorel_iff]
    exact hne
  have hB1 : (longProductGL 3 u.1 a b c 1 : Matrix (Fin 3) (Fin 3) ℚ) =
      !![1, 1, 0; 1, 0, 0; 0, 0, 1] := longProductGL_three_one_matrix
  have hpermMat : (TauCeti.permutationGL (k := ℚ) w1 : Matrix (Fin 3) (Fin 3) ℚ) =
      !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
    ext i j
    rw [TauCeti.permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply]
    simp only [Option.mem_def, Option.some_inj, hswap]
    fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hprodMat :
      ((TauCeti.permutationGL (k := ℚ) w1 * longProductGL 3 u.1 a b c 1 : GL (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) = !![1, 0, 0; 1, 1, 0; 0, 0, 1] := by
    rw [Units.val_mul, hpermMat, hB1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hwrong0 : vWrong 0 = v 2 := by
    dsimp only [vWrong]
    rw [matMulVec_apply, Fin.sum_univ_three, Units.val_mul, hprodMat]
    simp [Matrix.mul_apply]
  refine ⟨hne, ?_, hnot_mem, hmem_rep, ?_, ?_⟩
  · rw [hprodMat]; norm_num
  · rw [hwrong0]
    have hv2 : (v 2 : ℚ[X]) = stdMonomial ℚ 2 := coe_stdNormalizedCollection (2 : Fin 3)
    rw [hv2, stdMonomial_def]
    simp
  · exact wronskianCoord_eval_zero_ne_zero 3 u a b c v ⟨fun i ↦
      ⟨((isNormalizedCollection_std ℚ 2).normalized i).1,
        by rw [((isNormalizedCollection_std ℚ 2).normalized i).2]; exact one_ne_zero⟩⟩ 1 0

end Papers.arxiv_2601_18039
