module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piyush Sao, "Fast Evaluation of Truncated
   Neumann Series by Low-Product Radix Kernels", arXiv:2602.11843v1,
   https://arxiv.org/abs/2602.11843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11843.Radix15

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix B Radix-15 Circuit, Rounding Discrepancy, and 7-Decimal Refinement

Formalizes Section 4.2 (`src/radix15.tex:51-78`) and Appendix B (`src/appendixradix15.tex`) of
Piyush Sao, *Fast Evaluation of Truncated Neumann Series by Low-Product Radix Kernels*
(`arXiv:2602.11843v1`), under standard Lean axioms.

## Main declarations

- `radix15PrintedParams`, `radix15Printed_prefix_err_gt`: the exact 3-decimal rational circuit
  printed in Appendix B (`src/appendixradix15.tex:8-20`), together with a formal disproof of the
  literal prefix bound $< 9 \times 10^{-7}$ at degree $13$ (logged in
  `README.md#formalization-notes`).
- `radix15RefinedParams`, `radix15Refined_rounds_to_printed`, `radix15Refined_prefix_err_lt`,
  `radix15Refined_sum_sq_lt`, `radix15Refined_spillover`, `radix15Refined_error_lead`: a
  7-decimal rational refinement whose 28 parameters round to the identical 3-decimal Appendix B
  display while achieving prefix error $< 9 \times 10^{-7}$, squared residual
  $< 3 \times 10^{-12}$, spillover $0.1852 B^{15} + 0.4584 B^{16}$, and error-map leading
  coefficient $c \approx 0.815 < 1$.
-/

public section

namespace Papers.arxiv_2602_11843

open scoped Polynomial
open Polynomial Finset

/-! ### Exact Integer-Scaled Rational Evaluator -/

private def scaleParams (S : ℤ) (p : Radix15Params ℤ) : Radix15Params ℚ where
  l2 := fun i => (p.l2 i : ℚ) / (S : ℚ)
  r2 := fun i => (p.r2 i : ℚ) / (S : ℚ)
  l3 := fun i => (p.l3 i : ℚ) / (S : ℚ)
  r3 := fun i => (p.r3 i : ℚ) / (S : ℚ)
  l4 := fun i => (p.l4 i : ℚ) / (S : ℚ)
  r4 := fun i => (p.r4 i : ℚ) / (S : ℚ)
  γ := fun i => (p.γ i : ℚ) / (S : ℚ)

private def conv17Int (a b : Fin 17 → ℤ) : Fin 17 → ℤ :=
  fun k => ∑ i : Fin 17, if h : (i : ℕ) ≤ (k : ℕ) then
    a i * b ⟨(k : ℕ) - (i : ℕ), by omega⟩ else 0

private def basisI17Int : Fin 17 → ℤ := fun k => if k.val = 0 then 1 else 0
private def basisB17Int : Fin 17 → ℤ := fun k => if k.val = 1 then 1 else 0
private def basisP117Int : Fin 17 → ℤ := fun k => if k.val = 2 then 1 else 0

private def evalCoeffsScaledInt (S : ℤ) (p : Radix15Params ℤ) : Fin 17 → ℤ :=
  let vI : Fin 17 → ℤ := basisI17Int
  let vB : Fin 17 → ℤ := basisB17Int
  let vP1 : Fin 17 → ℤ := basisP117Int
  let vL2 := fun k => p.l2 0 * vI k + p.l2 1 * vB k + p.l2 2 * vP1 k
  let vR2 := fun k => p.r2 0 * vI k + p.r2 1 * vB k + p.r2 2 * vP1 k
  let vP2 := conv17Int vL2 vR2
  let vL3 := fun k => S ^ 2 * (p.l3 0 * vI k + p.l3 1 * vB k + p.l3 2 * vP1 k) + p.l3 3 * vP2 k
  let vR3 := fun k => S ^ 2 * (p.r3 0 * vI k + p.r3 1 * vB k + p.r3 2 * vP1 k) + p.r3 3 * vP2 k
  let vP3 := conv17Int vL3 vR3
  let vL4 := fun k =>
    S ^ 6 * (p.l4 0 * vI k + p.l4 1 * vB k + p.l4 2 * vP1 k) +
      S ^ 4 * (p.l4 3 * vP2 k) + p.l4 4 * vP3 k
  let vR4 := fun k =>
    S ^ 6 * (p.r4 0 * vI k + p.r4 1 * vB k + p.r4 2 * vP1 k) +
      S ^ 4 * (p.r4 3 * vP2 k) + p.r4 4 * vP3 k
  let vP4 := conv17Int vL4 vR4
  fun k =>
    S ^ 14 * vI k + S ^ 13 * (p.γ 0 * vB k + p.γ 1 * vP1 k) +
      S ^ 11 * (p.γ 2 * vP2 k) + S ^ 7 * (p.γ 3 * vP3 k) + vP4 k

private lemma conv17_cast_div {a b : Fin 17 → ℤ} {c d : ℚ} (k : Fin 17) :
    radix15Conv17 (fun i => (a i : ℚ) / c) (fun i => (b i : ℚ) / d) k =
      ((conv17Int a b k : ℤ) : ℚ) / (c * d) := by
  simp only [radix15Conv17_apply, conv17Int, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · push_cast
    ring
  · simp

private lemma basisI17_cast (k : Fin 17) :
    ((basisI17Int k : ℤ) : ℚ) = radix15BasisI17 (R := ℚ) k := by
  simp [basisI17Int, radix15BasisI17_apply]

private lemma basisB17_cast (k : Fin 17) :
    ((basisB17Int k : ℤ) : ℚ) = radix15BasisB17 (R := ℚ) k := by
  simp [basisB17Int, radix15BasisB17_apply]

private lemma basisP117_cast (k : Fin 17) :
    ((basisP117Int k : ℤ) : ℚ) = radix15BasisP117 (R := ℚ) k := by
  simp [basisP117Int, radix15BasisP117_apply]

private lemma evalCoeffs_scaleParams {S : ℤ} (hS : S ≠ 0) (p : Radix15Params ℤ) (k : Fin 17) :
    (scaleParams S p).evalCoeffs k = (evalCoeffsScaledInt S p k : ℚ) / (S : ℚ) ^ 14 := by
  have hSq : (S : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hS
  let vI : Fin 17 → ℤ := basisI17Int
  let vB : Fin 17 → ℤ := basisB17Int
  let vP1 : Fin 17 → ℤ := basisP117Int
  let vL2 : Fin 17 → ℤ := fun j => p.l2 0 * vI j + p.l2 1 * vB j + p.l2 2 * vP1 j
  let vR2 : Fin 17 → ℤ := fun j => p.r2 0 * vI j + p.r2 1 * vB j + p.r2 2 * vP1 j
  let vP2 : Fin 17 → ℤ := conv17Int vL2 vR2
  let vL3 : Fin 17 → ℤ := fun j =>
    S ^ 2 * (p.l3 0 * vI j + p.l3 1 * vB j + p.l3 2 * vP1 j) + p.l3 3 * vP2 j
  let vR3 : Fin 17 → ℤ := fun j =>
    S ^ 2 * (p.r3 0 * vI j + p.r3 1 * vB j + p.r3 2 * vP1 j) + p.r3 3 * vP2 j
  let vP3 : Fin 17 → ℤ := conv17Int vL3 vR3
  let vL4 : Fin 17 → ℤ := fun j =>
    S ^ 6 * (p.l4 0 * vI j + p.l4 1 * vB j + p.l4 2 * vP1 j) +
      S ^ 4 * (p.l4 3 * vP2 j) + p.l4 4 * vP3 j
  let vR4 : Fin 17 → ℤ := fun j =>
    S ^ 6 * (p.r4 0 * vI j + p.r4 1 * vB j + p.r4 2 * vP1 j) +
      S ^ 4 * (p.r4 3 * vP2 j) + p.r4 4 * vP3 j
  let vP4 : Fin 17 → ℤ := conv17Int vL4 vR4
  have hL2 : ∀ j,
      (scaleParams S p).l2 0 * radix15BasisI17 j + (scaleParams S p).l2 1 * radix15BasisB17 j +
        (scaleParams S p).l2 2 * radix15BasisP117 j = (vL2 j : ℚ) / (S : ℚ) := fun j => by
    simp only [scaleParams, vL2, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
    push_cast
    field_simp [hSq]
    rfl
  have hR2 : ∀ j,
      (scaleParams S p).r2 0 * radix15BasisI17 j + (scaleParams S p).r2 1 * radix15BasisB17 j +
        (scaleParams S p).r2 2 * radix15BasisP117 j = (vR2 j : ℚ) / (S : ℚ) := fun j => by
    simp only [scaleParams, vR2, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
    push_cast
    field_simp [hSq]
    rfl
  have hP2 : ∀ j,
      radix15Conv17 (fun j => (vL2 j : ℚ) / (S : ℚ)) (fun j => (vR2 j : ℚ) / (S : ℚ)) j =
        (vP2 j : ℚ) / (S : ℚ) ^ 2 := fun j => by
    rw [conv17_cast_div, sq]
  have hL3 : ∀ j,
      (scaleParams S p).l3 0 * radix15BasisI17 j + (scaleParams S p).l3 1 * radix15BasisB17 j +
        (scaleParams S p).l3 2 * radix15BasisP117 j +
        (scaleParams S p).l3 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2) =
        (vL3 j : ℚ) / (S : ℚ) ^ 3 := fun j => by
    simp only [scaleParams, vL3, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
    push_cast
    field_simp [hSq]
    rfl
  have hR3 : ∀ j,
      (scaleParams S p).r3 0 * radix15BasisI17 j + (scaleParams S p).r3 1 * radix15BasisB17 j +
        (scaleParams S p).r3 2 * radix15BasisP117 j +
        (scaleParams S p).r3 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2) =
        (vR3 j : ℚ) / (S : ℚ) ^ 3 := fun j => by
    simp only [scaleParams, vR3, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
    push_cast
    field_simp [hSq]
    rfl
  have hP3 : ∀ j,
      radix15Conv17 (fun j => (vL3 j : ℚ) / (S : ℚ) ^ 3)
        (fun j => (vR3 j : ℚ) / (S : ℚ) ^ 3) j = (vP3 j : ℚ) / (S : ℚ) ^ 6 := fun j => by
    rw [conv17_cast_div]
    ring
  have hL4 : ∀ j,
      (scaleParams S p).l4 0 * radix15BasisI17 j + (scaleParams S p).l4 1 * radix15BasisB17 j +
        (scaleParams S p).l4 2 * radix15BasisP117 j +
        (scaleParams S p).l4 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2) +
        (scaleParams S p).l4 4 * ((vP3 j : ℚ) / (S : ℚ) ^ 6) =
        (vL4 j : ℚ) / (S : ℚ) ^ 7 := fun j => by
    simp only [scaleParams, vL4, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
    push_cast
    field_simp [hSq]
    rfl
  have hR4 : ∀ j,
      (scaleParams S p).r4 0 * radix15BasisI17 j + (scaleParams S p).r4 1 * radix15BasisB17 j +
        (scaleParams S p).r4 2 * radix15BasisP117 j +
        (scaleParams S p).r4 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2) +
        (scaleParams S p).r4 4 * ((vP3 j : ℚ) / (S : ℚ) ^ 6) =
        (vR4 j : ℚ) / (S : ℚ) ^ 7 := fun j => by
    simp only [scaleParams, vR4, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
    push_cast
    field_simp [hSq]
    rfl
  have hP4 : ∀ j,
      radix15Conv17 (fun j => (vL4 j : ℚ) / (S : ℚ) ^ 7)
        (fun j => (vR4 j : ℚ) / (S : ℚ) ^ 7) j = (vP4 j : ℚ) / (S : ℚ) ^ 14 := fun j => by
    rw [conv17_cast_div]
    ring
  rw [Radix15Params.evalCoeffs_def]
  dsimp only [evalCoeffsScaledInt]
  have hL2_f :
      (fun j => (scaleParams S p).l2 0 * radix15BasisI17 j +
        (scaleParams S p).l2 1 * radix15BasisB17 j +
        (scaleParams S p).l2 2 * radix15BasisP117 j) =
      fun j => (vL2 j : ℚ) / (S : ℚ) := funext hL2
  have hR2_f :
      (fun j => (scaleParams S p).r2 0 * radix15BasisI17 j +
        (scaleParams S p).r2 1 * radix15BasisB17 j +
        (scaleParams S p).r2 2 * radix15BasisP117 j) =
      fun j => (vR2 j : ℚ) / (S : ℚ) := funext hR2
  rw [hL2_f, hR2_f]
  have hP2_f :
      radix15Conv17 (fun j => (vL2 j : ℚ) / (S : ℚ)) (fun j => (vR2 j : ℚ) / (S : ℚ)) =
      fun j => (vP2 j : ℚ) / (S : ℚ) ^ 2 := funext hP2
  rw [hP2_f]
  have hL3_f :
      (fun j => (scaleParams S p).l3 0 * radix15BasisI17 j +
        (scaleParams S p).l3 1 * radix15BasisB17 j +
        (scaleParams S p).l3 2 * radix15BasisP117 j +
        (scaleParams S p).l3 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2)) =
      fun j => (vL3 j : ℚ) / (S : ℚ) ^ 3 := funext hL3
  have hR3_f :
      (fun j => (scaleParams S p).r3 0 * radix15BasisI17 j +
        (scaleParams S p).r3 1 * radix15BasisB17 j +
        (scaleParams S p).r3 2 * radix15BasisP117 j +
        (scaleParams S p).r3 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2)) =
      fun j => (vR3 j : ℚ) / (S : ℚ) ^ 3 := funext hR3
  rw [hL3_f, hR3_f]
  have hP3_f :
      radix15Conv17 (fun j => (vL3 j : ℚ) / (S : ℚ) ^ 3)
        (fun j => (vR3 j : ℚ) / (S : ℚ) ^ 3) =
      fun j => (vP3 j : ℚ) / (S : ℚ) ^ 6 := funext hP3
  rw [hP3_f]
  have hL4_f :
      (fun j => (scaleParams S p).l4 0 * radix15BasisI17 j +
        (scaleParams S p).l4 1 * radix15BasisB17 j +
        (scaleParams S p).l4 2 * radix15BasisP117 j +
        (scaleParams S p).l4 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2) +
        (scaleParams S p).l4 4 * ((vP3 j : ℚ) / (S : ℚ) ^ 6)) =
      fun j => (vL4 j : ℚ) / (S : ℚ) ^ 7 := funext hL4
  have hR4_f :
      (fun j => (scaleParams S p).r4 0 * radix15BasisI17 j +
        (scaleParams S p).r4 1 * radix15BasisB17 j +
        (scaleParams S p).r4 2 * radix15BasisP117 j +
        (scaleParams S p).r4 3 * ((vP2 j : ℚ) / (S : ℚ) ^ 2) +
        (scaleParams S p).r4 4 * ((vP3 j : ℚ) / (S : ℚ) ^ 6)) =
      fun j => (vR4 j : ℚ) / (S : ℚ) ^ 7 := funext hR4
  rw [hL4_f, hR4_f, hP4 k]
  simp only [scaleParams, ← basisI17_cast, ← basisB17_cast, ← basisP117_cast]
  push_cast
  field_simp [hSq]
  ring

private lemma rat_div_sub_one_abs_gt {N D a b : ℤ} (hD : 0 < D) (hb : 0 < b)
    (h : a * D < b * |N - D|) :
    (a : ℚ) / (b : ℚ) < |(N : ℚ) / (D : ℚ) - 1| := by
  have hDq : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD
  have hbq : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hb
  have hsub : (N : ℚ) / (D : ℚ) - 1 = ((N - D : ℤ) : ℚ) / (D : ℚ) := by
    push_cast
    field_simp [hDq.ne']
  rw [hsub, abs_div, abs_of_pos hDq, div_lt_div_iff₀ hbq hDq]
  have hcast : ((a * D : ℤ) : ℚ) < ((b * |N - D| : ℤ) : ℚ) := Int.cast_lt.mpr h
  push_cast at hcast
  rw [Int.cast_sub]
  linarith

private lemma rat_div_sub_one_abs_lt {N D a b : ℤ} (hD : 0 < D) (hb : 0 < b)
    (h : b * |N - D| < a * D) :
    |(N : ℚ) / (D : ℚ) - 1| < (a : ℚ) / (b : ℚ) := by
  have hDq : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD
  have hbq : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hb
  have hsub : (N : ℚ) / (D : ℚ) - 1 = ((N - D : ℤ) : ℚ) / (D : ℚ) := by
    push_cast
    field_simp [hDq.ne']
  rw [hsub, abs_div, abs_of_pos hDq, div_lt_div_iff₀ hDq hbq]
  have hcast : ((b * |N - D| : ℤ) : ℚ) < ((a * D : ℤ) : ℚ) := Int.cast_lt.mpr h
  push_cast at hcast
  rw [Int.cast_sub]
  linarith

private lemma rat_lt_div_of_int {N D a b : ℤ} (hD : 0 < D) (hb : 0 < b)
    (h : a * D < b * N) :
    (a : ℚ) / (b : ℚ) < (N : ℚ) / (D : ℚ) := by
  have hDq : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD
  have hbq : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hb
  rw [div_lt_div_iff₀ hbq hDq]
  have hcast : ((a * D : ℤ) : ℚ) < ((b * N : ℤ) : ℚ) := Int.cast_lt.mpr h
  push_cast at hcast
  linarith

private lemma rat_div_lt_of_int {N D a b : ℤ} (hD : 0 < D) (hb : 0 < b)
    (h : b * N < a * D) :
    (N : ℚ) / (D : ℚ) < (a : ℚ) / (b : ℚ) := by
  have hDq : (0 : ℚ) < (D : ℚ) := Int.cast_pos.mpr hD
  have hbq : (0 : ℚ) < (b : ℚ) := Int.cast_pos.mpr hb
  rw [div_lt_div_iff₀ hDq hbq]
  have hcast : ((b * N : ℤ) : ℚ) < ((a * D : ℤ) : ℚ) := Int.cast_lt.mpr h
  push_cast at hcast
  linarith

/-! ### Appendix B Printed 3-Decimal Circuit and Display-Rounding Discrepancy -/

private def radix15PrintedInt : Radix15Params ℤ where
  l2 := ![238, 241, 1574]
  r2 := ![48, -47, 889]
  l3 := ![263, 919, 842, 819]
  r3 := ![184, 68, 134, -1405]
  l4 := ![-5, -1385, 22, 122, 275]
  r4 := ![-701, 602, -624, -137, 328]
  γ := ![78, 1778, 664, -24]

/-- Exact 3-decimal rational parameters printed in Appendix B (`src/appendixradix15.tex:8-20`). -/
def radix15PrintedParams : Radix15Params ℚ :=
  scaleParams 1000 radix15PrintedInt

/-- Display-rounding erratum disproof (`src/appendixradix15.tex:8-24`,
`README.md#formalization-notes`):
evaluating the literal 3-decimal parameters printed in Appendix B yields a degree-$13$ coefficient
deviation exceeding $2.83 \times 10^{-3}$, violating the bound $< 9 \times 10^{-7}$ claimed on
lines 22--24 (caused by rounding the underlying L-BFGS-B parameters to 3 decimal places). -/
theorem radix15Printed_prefix_err_gt :
    (283 / 100000 : ℚ) < |radix15PrintedParams.evalPoly.coeff 13 - 1| ∧
      (9 / 10000000 : ℚ) < |radix15PrintedParams.evalPoly.coeff 13 - 1| := by
  have h13 :
      radix15PrintedParams.evalPoly.coeff 13 =
        (evalCoeffsScaledInt 1000 radix15PrintedInt ⟨13, by omega⟩ : ℚ) /
          (((1000 : ℤ) ^ 14 : ℤ) : ℚ) := by
    rw [Radix15Params.evalPoly_coeff]
    simp only [show (13 : ℕ) < 17 by omega, ↓reduceDIte]
    rw [radix15PrintedParams, evalCoeffs_scaleParams (by norm_num)]
    push_cast
    rfl
  have hint :
      283 * (1000 : ℤ) ^ 14 <
        100000 * |evalCoeffsScaledInt 1000 radix15PrintedInt ⟨13, by omega⟩ - (1000 : ℤ) ^ 14| := by
    decide
  have hq : (283 / 100000 : ℚ) < |radix15PrintedParams.evalPoly.coeff 13 - 1| := by
    rw [h13]
    simpa using rat_div_sub_one_abs_gt (by norm_num) (by norm_num) hint
  exact ⟨hq, by linarith⟩

/-! ### 7-Decimal Rational Refinement Matching Appendix B to 3 Decimal Places -/

private def radix15RefinedInt : Radix15Params ℤ where
  l2 := ![2379856, 2413215, 15739456]
  r2 := ![477942, -465032, 8890242]
  l3 := ![2629815, 9188085, 8420740, 8192307]
  r3 := ![1838767, 682262, 1341550, -14050406]
  l4 := ![-45843, -13850126, 219358, 1221440, 2748464]
  r4 := ![-7010841, 6016001, -6240766, -1371045, 3283321]
  γ := ![779975, 17781980, 6635639, -241532]

/-- A 7-decimal rational refinement of Appendix B (`src/appendixradix15.tex:8-20`):
every parameter lies within $5 \times 10^{-4}$ of the corresponding printed 3-decimal entry
(hence rounds to the identical 3-decimal display), while achieving prefix error
$< 9 \times 10^{-7}$ and squared residual $< 3 \times 10^{-12}$. -/
def radix15RefinedParams : Radix15Params ℚ :=
  scaleParams (10 ^ 7) radix15RefinedInt

private lemma rat_abs_sub_lt_of_int {a b : ℤ}
    (h : |a - 10 ^ 4 * b| < 5000) :
    |(a : ℚ) / (((10 ^ 7 : ℤ) : ℚ)) - (b : ℚ) / (((1000 : ℤ) : ℚ))| < 1 / 2000 := by
  have hsub :
      (a : ℚ) / (((10 ^ 7 : ℤ) : ℚ)) - (b : ℚ) / (((1000 : ℤ) : ℚ)) =
        ((a - 10 ^ 4 * b : ℤ) : ℚ) / (10 ^ 7 : ℚ) := by
    push_cast
    ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 10 ^ 7), ← Int.cast_abs,
    div_lt_div_iff₀ (by norm_num) (by norm_num)]
  have hcast : ((|a - 10 ^ 4 * b| : ℤ) : ℚ) < (5000 : ℚ) := by exact_mod_cast h
  linarith

/-- Every one of the 28 parameters of `radix15RefinedParams` lies strictly within $0.0005$ of the
printed 3-decimal parameter in `radix15PrintedParams`, so rounding to 3 decimal places reproduces
Appendix B verbatim. -/
theorem radix15Refined_rounds_to_printed :
    (∀ i : Fin 3, |radix15RefinedParams.l2 i - radix15PrintedParams.l2 i| < 1 / 2000) ∧
    (∀ i : Fin 3, |radix15RefinedParams.r2 i - radix15PrintedParams.r2 i| < 1 / 2000) ∧
    (∀ i : Fin 4, |radix15RefinedParams.l3 i - radix15PrintedParams.l3 i| < 1 / 2000) ∧
    (∀ i : Fin 4, |radix15RefinedParams.r3 i - radix15PrintedParams.r3 i| < 1 / 2000) ∧
    (∀ i : Fin 5, |radix15RefinedParams.l4 i - radix15PrintedParams.l4 i| < 1 / 2000) ∧
    (∀ i : Fin 5, |radix15RefinedParams.r4 i - radix15PrintedParams.r4 i| < 1 / 2000) ∧
    (∀ i : Fin 4, |radix15RefinedParams.γ i - radix15PrintedParams.γ i| < 1 / 2000) := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)
  · exact rat_abs_sub_lt_of_int (by fin_cases i <;> decide)

/-- Display-rounding erratum repair (`src/radix15.tex:59-60`, `src/appendixradix15.tex:22-24`):
the 7-decimal rational refinement satisfies $\max_{0 \le j \le 14} |[\widetilde{T}_{15}]_j - 1|
< 9 \times 10^{-7}$ (in fact $< 3 \times 10^{-7}$). -/
theorem radix15Refined_prefix_err_lt :
    ∀ j : Fin 15, |radix15RefinedParams.evalPoly.coeff j - 1| < 9 / 10 ^ 7 := by
  have hall :
      ∀ j : Fin 15,
        (10 ^ 7 : ℤ) *
            |evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨j.1, by omega⟩ - (10 ^ 7 : ℤ) ^ 14| <
          9 * (10 ^ 7 : ℤ) ^ 14 := by
    decide
  intro j
  have hj17 : (j : ℕ) < 17 := by omega
  have hcoeff :
      radix15RefinedParams.evalPoly.coeff j =
        (evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨j.1, hj17⟩ : ℚ) /
          (((10 ^ 7 : ℤ) ^ 14 : ℤ) : ℚ) := by
    rw [Radix15Params.evalPoly_coeff]
    simp only [hj17, ↓reduceDIte]
    rw [radix15RefinedParams, evalCoeffs_scaleParams (by norm_num)]
    push_cast
    rfl
  have h9 : (9 : ℚ) / 10 ^ 7 = ((9 : ℤ) : ℚ) / (((10 ^ 7 : ℤ) : ℚ)) := by norm_num
  rw [hcoeff, h9]
  exact rat_div_sub_one_abs_lt (by norm_num) (by norm_num) (hall j)

/-- Squared prefix residual bound (`src/radix15.tex:54-58`):
$\sum_{j=0}^{14} ([\widetilde{T}_{15}]_j - 1)^2 < 3 \times 10^{-12}$. -/
theorem radix15Refined_sum_sq_lt :
    ∑ j : Fin 15, (radix15RefinedParams.evalPoly.coeff j - 1) ^ 2 < 3 / 10 ^ 12 := by
  have hpos : (0 : ℚ) < (((10 ^ 7 : ℤ) ^ 14 : ℤ) : ℚ) := by norm_num
  have hsq :
      ∑ j : Fin 15, (radix15RefinedParams.evalPoly.coeff j - 1) ^ 2 =
        ((∑ j : Fin 15,
          (evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨j, by omega⟩ -
            (10 ^ 7 : ℤ) ^ 14) ^ 2 : ℤ) : ℚ) /
          ((((10 ^ 7 : ℤ) ^ 14) ^ 2 : ℤ) : ℚ) := by
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj17 : (j : ℕ) < 17 := by omega
    rw [Radix15Params.evalPoly_coeff]
    simp only [hj17, ↓reduceDIte]
    rw [radix15RefinedParams, evalCoeffs_scaleParams (by norm_num)]
    push_cast
    field_simp [hpos.ne']
    ring
  have hint :
      (10 ^ 12 : ℤ) *
        (∑ j : Fin 15,
          (evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨j, by omega⟩ -
            (10 ^ 7 : ℤ) ^ 14) ^ 2) <
        3 * ((10 ^ 7 : ℤ) ^ 14) ^ 2 := by
    decide
  have h3 : (3 : ℚ) / 10 ^ 12 = ((3 : ℤ) : ℚ) / (((10 ^ 12 : ℤ) : ℚ)) := by norm_num
  rw [hsq, h3]
  exact rat_div_lt_of_int (by norm_num) (by norm_num) hint

/-- Spillover structure of the refined radix-15 kernel (`src/radix15.tex:66-68`,
`src/appendixradix15.tex:25`): $[\widetilde{T}_{15}]_{15} \in (0.185, 0.186)$,
$[\widetilde{T}_{15}]_{16} \in (0.458, 0.459)$, and all higher coefficients vanish. -/
theorem radix15Refined_spillover :
    (185 / 1000 : ℚ) < radix15RefinedParams.evalPoly.coeff 15 ∧
    radix15RefinedParams.evalPoly.coeff 15 < 186 / 1000 ∧
    (458 / 1000 : ℚ) < radix15RefinedParams.evalPoly.coeff 16 ∧
    radix15RefinedParams.evalPoly.coeff 16 < 459 / 1000 ∧
    ∀ j, 17 ≤ j → radix15RefinedParams.evalPoly.coeff j = 0 := by
  have h15 :
      radix15RefinedParams.evalPoly.coeff 15 =
        (evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨15, by omega⟩ : ℚ) /
          (((10 ^ 7 : ℤ) ^ 14 : ℤ) : ℚ) := by
    rw [Radix15Params.evalPoly_coeff]
    simp only [show (15 : ℕ) < 17 by omega, ↓reduceDIte]
    rw [radix15RefinedParams, evalCoeffs_scaleParams (by norm_num)]
    push_cast
    rfl
  have h16 :
      radix15RefinedParams.evalPoly.coeff 16 =
        (evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨16, by omega⟩ : ℚ) /
          (((10 ^ 7 : ℤ) ^ 14 : ℤ) : ℚ) := by
    rw [Radix15Params.evalPoly_coeff]
    simp only [show (16 : ℕ) < 17 by omega, ↓reduceDIte]
    rw [radix15RefinedParams, evalCoeffs_scaleParams (by norm_num)]
    push_cast
    rfl
  have h15_lo :
      185 * (10 ^ 7 : ℤ) ^ 14 <
        1000 * evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨15, by omega⟩ := by
    decide
  have h15_hi :
      1000 * evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨15, by omega⟩ <
        186 * (10 ^ 7 : ℤ) ^ 14 := by
    decide
  have h16_lo :
      458 * (10 ^ 7 : ℤ) ^ 14 <
        1000 * evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨16, by omega⟩ := by
    decide
  have h16_hi :
      1000 * evalCoeffsScaledInt (10 ^ 7) radix15RefinedInt ⟨16, by omega⟩ <
        459 * (10 ^ 7 : ℤ) ^ 14 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h15]; simpa using rat_lt_div_of_int (by norm_num) (by norm_num) h15_lo
  · rw [h15]; simpa using rat_div_lt_of_int (by norm_num) (by norm_num) h15_hi
  · rw [h16]; simpa using rat_lt_div_of_int (by norm_num) (by norm_num) h16_lo
  · rw [h16]; simpa using rat_div_lt_of_int (by norm_num) (by norm_num) h16_hi
  · intro j hj
    rw [Radix15Params.evalPoly_coeff]
    have hnot : ¬ j < 17 := by omega
    simp only [hnot, ↓reduceDIte]

/-- Leading error-map coefficient $c = 1 - [\widetilde{T}_{15}]_{15}$ (`src/radix15.tex:72-74`,
`src/generalradix.tex:144-145`, `src/appendixradix15.tex:26-27`):
$c \in (0.814, 0.815)$, so $|c| < 1$ (satisfying Remark 5.8 analytic stability). -/
theorem radix15Refined_error_lead :
    (814 / 1000 : ℚ) < 1 - radix15RefinedParams.evalPoly.coeff 15 ∧
    1 - radix15RefinedParams.evalPoly.coeff 15 < 815 / 1000 ∧
    |(1 - radix15RefinedParams.evalPoly.coeff 15 : ℚ)| < 1 := by
  obtain ⟨hlo, hhi, _, _, _⟩ := radix15Refined_spillover
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

end Papers.arxiv_2602_11843

end
