/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, "The size of the
   spanning-tree spectrum of simple graphs", arXiv:2605.25088 (v1),
   https://arxiv.org/abs/2605.25088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.LowDimTopology.Plumbing.HirzebruchJung

/-!
# Continuants, Tridiagonal Determinants, and Minus Continued Fractions

This module develops the continuant theory used in Vishesh Jain's *The Size of the
Spanning-Tree Spectrum of Simple Graphs* (`arXiv:2605.25088`,
`main.tex`, Section 2), bridging the paper's
minus-sign continuants, tridiagonal continuant matrices, and minus continued fractions to the
reusable infrastructure in `TauCeti` (`PaperLib.LowDimTopology.Plumbing.HirzebruchJung`)
and `Matrix.subNegOneTridiag` (`PaperLib.LinearAlgebra.Determinant.UpperHessenberg`).

## Main declarations

- `Papers.arxiv_2605_25088.continuant`, `Papers.arxiv_2605_25088.continuantVec`,
  `Papers.arxiv_2605_25088.continuantPrefix`: recursive minus-sign continuants on `ℕ → ℤ` and
  finite vectors `Fin r → ℤ`, with `continuant_eq_minusContinuant_reverse` and
  `continuant_eq_minusContinuant` linking them to `TauCeti.minusContinuant`.
- `Papers.arxiv_2605_25088.tridiagContinuant`, `Papers.arxiv_2605_25088.det_tridiagContinuant`:
  symmetric tridiagonal continuant matrix `T_r(x_1, \dots, x_r)` via `Matrix.subNegOneTridiag`
  and its determinantal evaluation `det (tridiagContinuant x r) = continuant x r`.
- `Papers.arxiv_2605_25088.minusContFract`, `Papers.arxiv_2605_25088.minusContFract_eq_hjFraction`:
  finite minus continued fraction `[x_r, \dots, x_1]_-` and its identification with
  `TauCeti.hjFraction`.
- `Papers.arxiv_2605_25088.continuant_pos`, `Papers.arxiv_2605_25088.continuant_lt_succ`,
  `Papers.arxiv_2605_25088.continuant_monotonicity`,
  `Papers.arxiv_2605_25088.continuant_monotonicity_sub_two`,
  `Papers.arxiv_2605_25088.continuant_div_eq_minusContFract`,
  `Papers.arxiv_2605_25088.continuantPrefixPair_injOn`,
  `Papers.arxiv_2605_25088.continuantPair_injOn`: positivity, strict monotonicity, ratio evaluation,
  and injectivity of `(K_r, K_{r-1})` on sequences with entries `≥ 2`.
- `Papers.arxiv_2605_25088.add_one_le_continuant`,
  `Papers.arxiv_2605_25088.one_le_continuant_and_le_prod`,
  `Papers.arxiv_2605_25088.continuant_two_le_le_prod`,
  `Papers.arxiv_2605_25088.continuantVec_pos`,
  `Papers.arxiv_2605_25088.continuantVec_one_le_and_le_prod`,
  `Papers.arxiv_2605_25088.continuantPrefix_pos`,
  `Papers.arxiv_2605_25088.continuantPrefix_one_le_and_le_prod`: linear lower bounds and product
  upper bounds `1 ≤ K_r ≤ ∏ x_i`.
- `Papers.arxiv_2605_25088.continuant_witness_fin_three`,
  `Papers.arxiv_2605_25088.continuant_lt_succ_sharpness_one`: non-vacuity witness for `![3, 4, 2]`
  and sharpness witness showing monotonicity and positivity fail at entry `1`.

## Source correspondence

Section 2 (`sec:prelims`) of `main.tex`:

- `eq:continuant` (lines 374–397): `continuant`, `continuantVec`, `continuantPrefix`,
  `tridiagContinuant`, `det_tridiagContinuant`.
- `[x_r, \dots, x_1]_-` (lines 402–407): `minusContFract`, `minusContFract_eq_hjFraction`.
- `eq:continuant-monotonicity` (lines 433–444): `continuant_monotonicity`,
  `continuant_monotonicity_sub_two`.
- `lem:continuant-reconstruction` (lines 409–490): `continuant_pos`, `continuant_lt_succ`,
  `continuant_div_eq_minusContFract`, `continuantPrefixPair_injOn`, `continuantPair_injOn`.
- `lem:continuant-product-bound` (lines 496–509): `add_one_le_continuant`,
  `one_le_continuant_and_le_prod`, `continuant_two_le_le_prod`, `continuantVec_pos`,
  `continuantVec_one_le_and_le_prod`, `continuantPrefix_pos`,
  `continuantPrefix_one_le_and_le_prod`.
-/

@[expose] public section

namespace Papers.arxiv_2605_25088

/-! ### 1. Continuant recurrence, finite vectors, and `TauCeti` bridge -/

section ContinuantDef

/-- The minus-sign **continuant** `K_r(x_0, \dots, x_{r-1})` of an integer sequence `x : ℕ → ℤ`,
defined recursively by `K_0 = 1`, `K_1 = x 0`, and
`K_{k+2} = x (k + 1) * K_{k+1} - K_k`. -/
def continuant (x : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => x 0
  | k + 2 => x (k + 1) * continuant x (k + 1) - continuant x k

/-- Recursive defining equation for `continuant`. -/
theorem continuant_def (x : ℕ → ℤ) (r : ℕ) :
    continuant x r =
      match r with
      | 0 => 1
      | 1 => x 0
      | k + 2 => x (k + 1) * continuant x (k + 1) - continuant x k := by
  cases r with
  | zero => rfl
  | succ n => cases n with | zero => rfl | succ k => rfl

/-- The continuant of length `0` is `1`. -/
@[simp, grind =]
theorem continuant_zero (x : ℕ → ℤ) : continuant x 0 = 1 := rfl

/-- The continuant of length `1` is `x 0`. -/
@[simp, grind =]
theorem continuant_one (x : ℕ → ℤ) : continuant x 1 = x 0 := rfl

/-- Two-step recurrence `continuant x (k + 2) = x (k + 1) * continuant x (k + 1) - continuant x k`.
-/
@[simp, grind =]
theorem continuant_add_two (x : ℕ → ℤ) (k : ℕ) :
    continuant x (k + 2) = x (k + 1) * continuant x (k + 1) - continuant x k := rfl

/-- Congruence: `continuant x r` depends only on the prefix values `x k` for `k < r`. -/
theorem continuant_congr {x y : ℕ → ℤ} {r : ℕ} (h : ∀ k < r, x k = y k) :
    continuant x r = continuant y r := by
  induction r using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [h 0 Nat.zero_lt_one]
  | more k ih0 ih1 =>
    simp only [continuant_add_two]
    rw [ih0 (fun j hj ↦ h j (by omega)), ih1 (fun j hj ↦ h j (by omega)), h (k + 1) (by omega)]

private lemma list_ofFn_reverse_succ_succ (x : ℕ → ℤ) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 2) ↦ x i).reverse =
      x (k + 1) :: x k :: (List.ofFn fun i : Fin k ↦ x i).reverse := by
  have h1 : (List.ofFn fun i : Fin (k + 1) ↦ x i) =
      (List.ofFn fun i : Fin k ↦ x i) ++ [x k] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  have h2 : (List.ofFn fun i : Fin (k + 2) ↦ x i) =
      (List.ofFn fun i : Fin (k + 1) ↦ x i) ++ [x (k + 1)] := by
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl
  rw [h2, List.reverse_append, h1, List.reverse_append]
  rfl

/-- Bridge to `TauCeti`: `continuant x r` equals `TauCeti.minusContinuant` on the reversed prefix
list `[x (r - 1), ..., x 0]`. -/
theorem continuant_eq_minusContinuant_reverse (x : ℕ → ℤ) (r : ℕ) :
    continuant x r = TauCeti.minusContinuant (List.ofFn fun i : Fin r ↦ x i).reverse := by
  induction r using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [list_ofFn_reverse_succ_succ, TauCeti.minusContinuant_cons_cons, continuant_add_two]
    have h1 : (List.ofFn fun i : Fin (k + 1) ↦ x i).reverse =
        x k :: (List.ofFn fun i : Fin k ↦ x i).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
      rfl
    rw [← h1, ← ih1, ← ih0]

/-- Reversal-invariant `TauCeti` bridge: `continuant x r = TauCeti.minusContinuant (List.ofFn _)`.
-/
theorem continuant_eq_minusContinuant (x : ℕ → ℤ) (r : ℕ) :
    continuant x r = TauCeti.minusContinuant (List.ofFn fun i : Fin r ↦ x i) := by
  rw [continuant_eq_minusContinuant_reverse, TauCeti.minusContinuant_reverse]

/-- The minus-sign continuant of a finite vector `x : Fin r → ℤ`, obtained by extending `x` by `0`
beyond `r`. -/
def continuantVec {r : ℕ} (x : Fin r → ℤ) : ℤ :=
  continuant (fun k ↦ if h : k < r then x ⟨k, h⟩ else 0) r

/-- Defining equation for `continuantVec`. -/
theorem continuantVec_def {r : ℕ} (x : Fin r → ℤ) :
    continuantVec x = continuant (fun k ↦ if h : k < r then x ⟨k, h⟩ else 0) r := rfl

/-- The continuant of a length-`0` vector is `1`. -/
@[simp, grind =]
theorem continuantVec_zero (x : Fin 0 → ℤ) : continuantVec x = 1 := rfl

/-- The continuant of a length-`1` vector `x` is `x 0`. -/
@[simp, grind =]
theorem continuantVec_one (x : Fin 1 → ℤ) : continuantVec x = x 0 := by
  simp [continuantVec_def]

/-- Two-step recurrence for `continuantVec` on `Fin (k + 2) → ℤ`. -/
@[simp, grind =]
theorem continuantVec_add_two {k : ℕ} (x : Fin (k + 2) → ℤ) :
    continuantVec x =
      x (Fin.last (k + 1)) * continuantVec (fun i : Fin (k + 1) ↦ x i.castSucc) -
        continuantVec (fun i : Fin k ↦ x i.castSucc.castSucc) := by
  rw [continuantVec_def, continuant_add_two]
  have hlast : (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) := rfl
  have hval : (if h : k + 1 < k + 2 then x ⟨k + 1, h⟩ else 0) = x (Fin.last (k + 1)) := by
    rw [dite_eq_left (by omega), hlast]
  have h1 : continuant (fun j ↦ if h : j < k + 2 then x ⟨j, h⟩ else 0) (k + 1) =
      continuantVec (fun i : Fin (k + 1) ↦ x i.castSucc) := by
    rw [continuantVec_def]
    refine continuant_congr fun j hj ↦ ?_
    rw [dite_eq_left (by omega), dite_eq_left hj]
    rfl
  have h0 : continuant (fun j ↦ if h : j < k + 2 then x ⟨j, h⟩ else 0) k =
      continuantVec (fun i : Fin k ↦ x i.castSucc.castSucc) := by
    rw [continuantVec_def]
    refine continuant_congr fun j hj ↦ ?_
    rw [dite_eq_left (by omega), dite_eq_left hj]
    rfl
  rw [hval, h1, h0]

/-- `TauCeti` bridge for `continuantVec` on the reversed list `(List.ofFn x).reverse`. -/
theorem continuantVec_eq_minusContinuant_reverse {r : ℕ} (x : Fin r → ℤ) :
    continuantVec x = TauCeti.minusContinuant (List.ofFn x).reverse := by
  rw [continuantVec_def, continuant_eq_minusContinuant_reverse]
  have hfn : (List.ofFn fun i : Fin r ↦ if h : (i : ℕ) < r then x ⟨i, h⟩ else 0) =
      List.ofFn x := by
    congr 1; funext i; rw [dite_eq_left i.isLt]
  rw [hfn]

/-- Reversal-invariant `TauCeti` bridge: `continuantVec x = TauCeti.minusContinuant (List.ofFn x)`.
-/
theorem continuantVec_eq_minusContinuant {r : ℕ} (x : Fin r → ℤ) :
    continuantVec x = TauCeti.minusContinuant (List.ofFn x) := by
  rw [continuantVec_eq_minusContinuant_reverse, TauCeti.minusContinuant_reverse]

/-- The `r`-th prefix continuant `K_r(w_0, \dots, w_{r-1})` of a finite word `w : Fin m → ℤ`. -/
def continuantPrefix {m : ℕ} (w : Fin m → ℤ) (r : ℕ) : ℤ :=
  continuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) r

/-- Defining equation for `continuantPrefix`. -/
theorem continuantPrefix_def {m : ℕ} (w : Fin m → ℤ) (r : ℕ) :
    continuantPrefix w r = continuant (fun k ↦ if h : k < m then w ⟨k, h⟩ else 0) r := rfl

/-- The `0`-th prefix continuant is `1`. -/
@[simp, grind =]
theorem continuantPrefix_zero {m : ℕ} (w : Fin m → ℤ) : continuantPrefix w 0 = 1 := rfl

/-- When `0 < m`, the `1`-st prefix continuant is `w ⟨0, hm⟩`. -/
theorem continuantPrefix_one {m : ℕ} (w : Fin m → ℤ) (hm : 0 < m) :
    continuantPrefix w 1 = w ⟨0, hm⟩ := by
  rw [continuantPrefix_def, continuant_one, dite_eq_left hm]

/-- On a nonempty word `w : Fin (m + 1) → ℤ`, the `1`-st prefix continuant is `w 0`. -/
@[simp, grind =]
theorem continuantPrefix_one_succ {m : ℕ} (w : Fin (m + 1) → ℤ) :
    continuantPrefix w 1 = w 0 :=
  continuantPrefix_one w (Nat.zero_lt_succ m)

/-- When `k + 1 < m`, the prefix continuants satisfy the two-step continuant recurrence. -/
theorem continuantPrefix_add_two {m : ℕ} (w : Fin m → ℤ) {k : ℕ} (hk : k + 1 < m) :
    continuantPrefix w (k + 2) =
      w ⟨k + 1, hk⟩ * continuantPrefix w (k + 1) - continuantPrefix w k := by
  rw [continuantPrefix_def, continuant_add_two, dite_eq_left hk]
  rfl

/-- Compatibility between `continuantPrefix` at `r = m` and `continuantVec`. -/
theorem continuantPrefix_eq_continuantVec_self {m : ℕ} (w : Fin m → ℤ) :
    continuantPrefix w m = continuantVec w := rfl

/-- Compatibility between `continuantPrefix` at `m - 1` and `continuantVec` on the initial
`(m - 1)`-subvector. -/
theorem continuantPrefix_sub_one_eq {m : ℕ} (w : Fin m → ℤ) :
    continuantPrefix w (m - 1) =
      continuantVec (fun i : Fin (m - 1) ↦ w (Fin.castLE (Nat.sub_le m 1) i)) := by
  rw [continuantPrefix_def, continuantVec_def]
  refine continuant_congr fun k hk ↦ ?_
  rw [dite_eq_left (by omega), dite_eq_left hk]
  rfl

/-- `TauCeti` bridge for `continuantPrefix` when `r ≤ m` on the reversed subvector list. -/
theorem continuantPrefix_eq_minusContinuant_reverse {m r : ℕ} (w : Fin m → ℤ) (hrm : r ≤ m) :
    continuantPrefix w r =
      TauCeti.minusContinuant (List.ofFn fun i : Fin r ↦ w (Fin.castLE hrm i)).reverse := by
  have hsub : continuantPrefix w r = continuantVec (fun i : Fin r ↦ w (Fin.castLE hrm i)) := by
    rw [continuantPrefix_def, continuantVec_def]
    refine continuant_congr fun k hk ↦ ?_
    rw [dite_eq_left (by omega), dite_eq_left hk]
    rfl
  rw [hsub, continuantVec_eq_minusContinuant_reverse]

/-- Reversal-invariant `TauCeti` bridge for `continuantPrefix` when `r ≤ m`. -/
theorem continuantPrefix_eq_minusContinuant {m r : ℕ} (w : Fin m → ℤ) (hrm : r ≤ m) :
    continuantPrefix w r =
      TauCeti.minusContinuant (List.ofFn fun i : Fin r ↦ w (Fin.castLE hrm i)) := by
  rw [continuantPrefix_eq_minusContinuant_reverse w hrm, TauCeti.minusContinuant_reverse]

end ContinuantDef

/-! ### 2. Tridiagonal continuant matrices -/

section Tridiagonal

/-- The `r × r` symmetric tridiagonal continuant matrix `T_r(x_0, \dots, x_{r-1})` with diagonal
entries `x i` and off-diagonal entries `-1` on both sub- and superdiagonals, realized as
`Matrix.subNegOneTridiag x (fun _ ↦ -1) r`. -/
def tridiagContinuant (x : ℕ → ℤ) (r : ℕ) : Matrix (Fin r) (Fin r) ℤ :=
  Matrix.subNegOneTridiag x (fun _ ↦ (-1 : ℤ)) r

/-- Defining equation for `tridiagContinuant`. -/
theorem tridiagContinuant_def (x : ℕ → ℤ) (r : ℕ) :
    tridiagContinuant x r = Matrix.subNegOneTridiag x (fun _ ↦ (-1 : ℤ)) r := rfl

/-- Entrywise evaluation of `tridiagContinuant`. -/
@[simp, grind =]
theorem tridiagContinuant_apply (x : ℕ → ℤ) {r : ℕ} (i j : Fin r) :
    tridiagContinuant x r i j =
      if (i : ℕ) = j then x i
      else if (i : ℕ) + 1 = j then -1
      else if (i : ℕ) = (j : ℕ) + 1 then -1
      else 0 := by
  rw [tridiagContinuant_def, Matrix.subNegOneTridiag_apply]

/-- Leading `k × k` principal submatrix stability for `tridiagContinuant`. -/
@[simp, grind =]
theorem tridiagContinuant_submatrix_castLE (x : ℕ → ℤ) {k r : ℕ} (h : k ≤ r) :
    (tridiagContinuant x r).submatrix (Fin.castLE h) (Fin.castLE h) =
      tridiagContinuant x k := by
  rw [tridiagContinuant_def, tridiagContinuant_def, Matrix.submatrix_castLE_subNegOneTridiag]

/-- **Determinantal continuant formula**: the determinant of `tridiagContinuant x r` equals
`continuant x r`. -/
theorem det_tridiagContinuant (x : ℕ → ℤ) (r : ℕ) :
    (tridiagContinuant x r).det = continuant x r := by
  rw [tridiagContinuant_def]
  exact Matrix.det_subNegOneTridiag_eq_of_threeTerm (continuant_zero x)
    (fun _ ↦ continuant_one x) fun k _ ↦ by
      rw [continuant_add_two]; ring

end Tridiagonal

/-! ### 3. Minus continued fractions and Hirzebruch–Jung bridge -/

section MinusContFract

/-- The finite **minus continued fraction** `[x_{r-1}, \dots, x_0]_-` evaluated in `ℚ`, with
`minusContFract x 1 = x 0` and
`minusContFract x (k + 2) = x (k + 1) - (minusContFract x (k + 1))⁻¹` (`0 ↦ 0` unused junk). -/
def minusContFract (x : ℕ → ℤ) : ℕ → ℚ
  | 0 => 0
  | 1 => (x 0 : ℚ)
  | k + 2 => (x (k + 1) : ℚ) - (minusContFract x (k + 1))⁻¹

/-- Recursive defining equation for `minusContFract`. -/
theorem minusContFract_def (x : ℕ → ℤ) (r : ℕ) :
    minusContFract x r =
      match r with
      | 0 => 0
      | 1 => (x 0 : ℚ)
      | k + 2 => (x (k + 1) : ℚ) - (minusContFract x (k + 1))⁻¹ := by
  cases r with
  | zero => rfl
  | succ n => cases n with | zero => rfl | succ k => rfl

/-- Base case `minusContFract x 1 = (x 0 : ℚ)`. -/
@[simp, grind =]
theorem minusContFract_one (x : ℕ → ℤ) : minusContFract x 1 = (x 0 : ℚ) := rfl

/-- Recursive step `minusContFract x (k + 2) = x (k + 1) - (minusContFract x (k + 1))⁻¹`. -/
@[simp, grind =]
theorem minusContFract_add_two (x : ℕ → ℤ) (k : ℕ) :
    minusContFract x (k + 2) = (x (k + 1) : ℚ) - (minusContFract x (k + 1))⁻¹ := rfl

/-- **Hirzebruch–Jung continued fraction bridge**: for `1 ≤ r` and `∀ k < r, 2 ≤ x k`,
`minusContFract x r` coincides with `TauCeti.hjFraction` of the reversed prefix list. -/
theorem minusContFract_eq_hjFraction {x : ℕ → ℤ} {r : ℕ} (hr : 1 ≤ r)
    (hx : ∀ k < r, 2 ≤ x k) :
    minusContFract x r = TauCeti.hjFraction (List.ofFn fun i : Fin r ↦ x i).reverse := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction m with
  | zero =>
    have hrev : (List.ofFn fun i : Fin 1 ↦ x i).reverse = [x 0] := by simp
    rw [zero_add, minusContFract_one, hrev, TauCeti.hjFraction_singleton]
  | succ k ih =>
    have ih' := ih (by omega) fun j hj ↦ hx j (by omega)
    have hk_rev : (List.ofFn fun i : Fin (k + 1) ↦ x i).reverse =
        x k :: (List.ofFn fun i : Fin k ↦ x i).reverse := by
      rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
      rfl
    have hmem : ∀ z ∈ x k :: (List.ofFn fun i : Fin k ↦ x i).reverse, 2 ≤ z := by
      intro z hz
      rw [← hk_rev, List.mem_reverse, List.mem_ofFn] at hz
      obtain ⟨j, rfl⟩ := hz
      exact hx j (by omega)
    rw [show k + 1 + 1 = k + 2 from rfl]
    have hstep := TauCeti.hjFraction_cons_cons (x (k + 1)) (x k)
      (List.ofFn fun i : Fin k ↦ x i).reverse hmem
    rw [list_ofFn_reverse_succ_succ, hstep, ← hk_rev, ← ih', minusContFract_add_two]

end MinusContFract

/-! ### 4. Monotonicity, ratio formula, and reconstruction -/

section Reconstruction

/-- **Positivity**: if `2 ≤ x k` for all `k < r`, then `0 < continuant x r`. -/
theorem continuant_pos {x : ℕ → ℤ} {r : ℕ} (hx : ∀ k < r, 2 ≤ x k) :
    0 < continuant x r := by
  rw [continuant_eq_minusContinuant]
  refine TauCeti.minusContinuant_pos fun a ha ↦ ?_
  rw [List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact hx i i.isLt

/-- **Strict monotonicity**: if `2 ≤ x k` for all `k ≤ i`, then
`continuant x i < continuant x (i + 1)`. -/
theorem continuant_lt_succ {x : ℕ → ℤ} {i : ℕ} (hx : ∀ k ≤ i, 2 ≤ x k) :
    continuant x i < continuant x (i + 1) := by
  have hrev : (List.ofFn fun j : Fin (i + 1) ↦ x j).reverse =
      x i :: (List.ofFn fun j : Fin i ↦ x j).reverse := by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    rfl
  rw [continuant_eq_minusContinuant_reverse, continuant_eq_minusContinuant_reverse, hrev]
  refine TauCeti.minusContinuant_lt_cons (hx i le_rfl) fun a ha ↦ ?_
  rw [List.mem_reverse, List.mem_ofFn] at ha
  obtain ⟨j, rfl⟩ := ha
  exact hx j (by omega)

/-- **Continuant monotonicity** (0-indexed prefix form): for `1 ≤ i ≤ r` and `∀ k < r, 2 ≤ x k`,
`0 ≤ continuant x (i - 1) < continuant x i`. -/
theorem continuant_monotonicity {x : ℕ → ℤ} {i r : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    (hx : ∀ k < r, 2 ≤ x k) :
    0 ≤ continuant x (i - 1) ∧ continuant x (i - 1) < continuant x i := by
  have hnonneg : 0 ≤ continuant x (i - 1) :=
    (continuant_pos fun k hk ↦ hx k (by omega)).le
  have hlt : continuant x (i - 1) < continuant x i := by
    have hsucc : continuant x (i - 1) < continuant x ((i - 1) + 1) :=
      continuant_lt_succ fun k hk ↦ hx k (by omega)
    rwa [Nat.sub_add_cancel hi] at hsucc
  exact ⟨hnonneg, hlt⟩

/-- **Continuant monotonicity** (`i - 2 < i - 1` indexing): for `2 ≤ i ≤ r + 1` and
`∀ k < r, 2 ≤ x k`, `0 ≤ continuant x (i - 2) < continuant x (i - 1)`. -/
theorem continuant_monotonicity_sub_two {x : ℕ → ℤ} {i r : ℕ} (hi : 2 ≤ i) (hir : i ≤ r + 1)
    (hx : ∀ k < r, 2 ≤ x k) :
    0 ≤ continuant x (i - 2) ∧ continuant x (i - 2) < continuant x (i - 1) := by
  simpa [Nat.sub_sub] using continuant_monotonicity (by omega : 1 ≤ i - 1) (by omega) hx

/-- **Continued-fraction ratio formula**: for `1 ≤ i ≤ r` and `∀ k < r, 2 ≤ x k`,
`(continuant x i : ℚ) / (continuant x (i - 1) : ℚ) = minusContFract x i`. -/
theorem continuant_div_eq_minusContFract {x : ℕ → ℤ} {i r : ℕ} (hi : 1 ≤ i) (hir : i ≤ r)
    (hx : ∀ k < r, 2 ≤ x k) :
    (continuant x i : ℚ) / (continuant x (i - 1) : ℚ) = minusContFract x i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have htail : ((List.ofFn fun j : Fin (m + 1) ↦ x j).reverse).tail =
      (List.ofFn fun j : Fin m ↦ x j).reverse := by
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
    rfl
  rw [continuant_eq_minusContinuant_reverse x (m + 1),
    continuant_eq_minusContinuant_reverse x (m + 1 - 1), Nat.add_sub_cancel, ← htail,
    ← TauCeti.hjFraction_def]
  exact (minusContFract_eq_hjFraction (r := m + 1) (by omega) fun k hk ↦ hx k (by omega)).symm

private lemma list_ofFn_reverse_ne_nil {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℤ) :
    (List.ofFn x).reverse ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_reverse, List.length_ofFn, List.length_nil] at hlen
  omega

private lemma list_ofFn_reverse_tail_of_one_le {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℤ) :
    (List.ofFn x).reverse.tail =
      (List.ofFn fun i : Fin (r - 1) ↦ x (Fin.castLE (Nat.sub_le r 1) i)).reverse := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hr
  subst hm
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append]
  rfl

/-- **Continuant reconstruction injectivity** (`continuantPrefix` form): for `1 ≤ r`, the map
`x ↦ (continuantPrefix x r, continuantPrefix x (r - 1))` is injective on
`{x : Fin r → ℤ | ∀ i, 2 ≤ x i}`. -/
theorem continuantPrefixPair_injOn {r : ℕ} (hr : 1 ≤ r) :
    Set.InjOn (fun x : Fin r → ℤ ↦ (continuantPrefix x r, continuantPrefix x (r - 1)))
      {x : Fin r → ℤ | ∀ i, 2 ≤ x i} := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hp_eq : continuantPrefix x₁ r = continuantPrefix x₂ r := (Prod.ext_iff.mp heq).1
  have hq_eq : continuantPrefix x₁ (r - 1) = continuantPrefix x₂ (r - 1) :=
    (Prod.ext_iff.mp heq).2
  have hne₁ := list_ofFn_reverse_ne_nil hr x₁
  have hne₂ := list_ofFn_reverse_ne_nil hr x₂
  have hmem₁ : ∀ a ∈ (List.ofFn x₁).reverse, 2 ≤ a := by
    intro a ha; rw [List.mem_reverse, List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact hx₁ i
  have hmem₂ : ∀ a ∈ (List.ofFn x₂).reverse, 2 ≤ a := by
    intro a ha; rw [List.mem_reverse, List.mem_ofFn] at ha; obtain ⟨i, rfl⟩ := ha; exact hx₂ i
  have hK₁ : continuantPrefix x₁ r = TauCeti.minusContinuant (List.ofFn x₁).reverse := by
    rw [continuantPrefix_eq_continuantVec_self, continuantVec_eq_minusContinuant_reverse]
  have hK₂ : continuantPrefix x₂ r = TauCeti.minusContinuant (List.ofFn x₂).reverse := by
    rw [continuantPrefix_eq_continuantVec_self, continuantVec_eq_minusContinuant_reverse]
  have hKtail₁ : continuantPrefix x₁ (r - 1) =
      TauCeti.minusContinuant (List.ofFn x₁).reverse.tail := by
    rw [continuantPrefix_sub_one_eq, continuantVec_eq_minusContinuant_reverse,
      ← list_ofFn_reverse_tail_of_one_le hr]
  have hKtail₂ : continuantPrefix x₂ (r - 1) =
      TauCeti.minusContinuant (List.ofFn x₂).reverse.tail := by
    rw [continuantPrefix_sub_one_eq, continuantVec_eq_minusContinuant_reverse,
      ← list_ofFn_reverse_tail_of_one_le hr]
  have hrev_eq : (List.ofFn x₁).reverse = (List.ofFn x₂).reverse :=
    TauCeti.eq_of_minusContinuant_eq_of_two_le hne₁ hmem₁ hne₂ hmem₂
      (hK₁.symm.trans (hp_eq.trans hK₂)) (hKtail₁.symm.trans (hq_eq.trans hKtail₂))
  have hof_eq : List.ofFn x₁ = List.ofFn x₂ := List.reverse_injective hrev_eq
  funext i
  have hget := congrArg (fun l : List ℤ ↦ l[i.1]?) hof_eq
  simpa [List.getElem?_ofFn] using hget

/-- **Continuant reconstruction injectivity** (`continuantVec` form): for `1 ≤ r`, the map
`x ↦ (continuantVec x, continuantVec (fun i : Fin (r - 1) ↦ x ⟨i.1, by omega⟩))` is injective on
`{x : Fin r → ℤ | ∀ i, 2 ≤ x i}`. -/
theorem continuantPair_injOn {r : ℕ} (hr : 1 ≤ r) :
    Set.InjOn
      (fun x : Fin r → ℤ ↦
        (continuantVec x, continuantVec (fun i : Fin (r - 1) ↦ x ⟨i.1, by omega⟩)))
      {x : Fin r → ℤ | ∀ i, 2 ≤ x i} := by
  intro x₁ hx₁ x₂ hx₂ heq
  refine continuantPrefixPair_injOn hr hx₁ hx₂ ?_
  ext <;> simp only [continuantPrefix_eq_continuantVec_self, continuantPrefix_sub_one_eq]
  · exact (Prod.ext_iff.mp heq).1
  · exact (Prod.ext_iff.mp heq).2

end Reconstruction

/-! ### 5. Growth and product bounds -/

section GrowthBounds

/-- **Linear lower bound**: if `∀ k < r, 2 ≤ x k`, then `(r : ℤ) + 1 ≤ continuant x r`. -/
theorem add_one_le_continuant {x : ℕ → ℤ} {r : ℕ} (hx : ∀ k < r, 2 ≤ x k) :
    (r : ℤ) + 1 ≤ continuant x r := by
  rw [continuant_eq_minusContinuant]
  have hlen := TauCeti.length_add_one_le_minusContinuant (l := List.ofFn fun i : Fin r ↦ x i)
    fun a ha ↦ by
      rw [List.mem_ofFn] at ha
      obtain ⟨i, rfl⟩ := ha
      exact hx i i.isLt
  simpa using hlen

/-- **Product bound (`r ≥ 0`)**: if `∀ k < r, 2 ≤ x k`, then
`1 ≤ continuant x r ∧ continuant x r ≤ ∏ i : Fin r, x i`. -/
theorem one_le_continuant_and_le_prod {x : ℕ → ℤ} {r : ℕ} (hx : ∀ k < r, 2 ≤ x k) :
    1 ≤ continuant x r ∧ continuant x r ≤ ∏ i : Fin r, x i := by
  refine ⟨(continuant_pos hx), ?_⟩
  induction r with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ k =>
      have hk_pos : 0 ≤ continuant x k := (continuant_pos fun j hj ↦ hx j (by omega)).le
      have hx_nonneg : 0 ≤ x (k + 1) := by have := hx (k + 1) (by omega); omega
      have ih_succ : continuant x (k + 1) ≤ ∏ i : Fin (k + 1), x i :=
        ih fun j hj ↦ hx j (by omega)
      rw [continuant_add_two, Fin.prod_univ_castSucc]
      have hmul : x (k + 1) * continuant x (k + 1) ≤ (∏ i : Fin (k + 1), x i) * x (k + 1) := by
        rw [mul_comm (∏ i : Fin (k + 1), x i)]
        exact mul_le_mul_of_nonneg_left ih_succ hx_nonneg
      exact (sub_le_self _ hk_pos).trans hmul

/-- **Product bound** (`1 ≤ r` form): for `1 ≤ r` and `∀ k < r, 2 ≤ x k`,
`1 ≤ continuant x r ∧ continuant x r ≤ ∏ i : Fin r, x i`. -/
theorem continuant_two_le_le_prod {x : ℕ → ℤ} {r : ℕ} (hr : 1 ≤ r) (hx : ∀ k < r, 2 ≤ x k) :
    1 ≤ continuant x r ∧ continuant x r ≤ ∏ i : Fin r, x i := by
  cases r with
  | zero => exact absurd hr (by decide)
  | succ m => exact one_le_continuant_and_le_prod hx

/-- Positivity of `continuantVec x` when every entry satisfies `2 ≤ x i`. -/
theorem continuantVec_pos {r : ℕ} {x : Fin r → ℤ} (hx : ∀ i, 2 ≤ x i) :
    0 < continuantVec x := by
  rw [continuantVec_def]
  refine continuant_pos fun k hk ↦ ?_
  rw [dite_eq_left hk]
  exact hx ⟨k, hk⟩

/-- Product bound for `continuantVec x`: when `∀ i, 2 ≤ x i`,
`1 ≤ continuantVec x ∧ continuantVec x ≤ ∏ i : Fin r, x i`. -/
theorem continuantVec_one_le_and_le_prod {r : ℕ} {x : Fin r → ℤ} (hx : ∀ i, 2 ≤ x i) :
    1 ≤ continuantVec x ∧ continuantVec x ≤ ∏ i : Fin r, x i := by
  rw [continuantVec_def]
  have h := one_le_continuant_and_le_prod (x := fun k ↦ if h : k < r then x ⟨k, h⟩ else 0)
    fun k hk ↦ by rw [dite_eq_left hk]; exact hx ⟨k, hk⟩
  have hprod : (∏ i : Fin r, if h : (i : ℕ) < r then x ⟨i, h⟩ else 0) = ∏ i : Fin r, x i :=
    Finset.prod_congr rfl fun i _ ↦ dite_eq_left i.isLt
  rwa [hprod] at h

/-- Positivity of `continuantPrefix w r` when `r ≤ m` and `∀ i, 2 ≤ w i`. -/
theorem continuantPrefix_pos {m r : ℕ} {w : Fin m → ℤ} (hrm : r ≤ m) (hw : ∀ i, 2 ≤ w i) :
    0 < continuantPrefix w r := by
  rw [continuantPrefix_def]
  refine continuant_pos fun k hk ↦ ?_
  rw [dite_eq_left (by omega)]
  exact hw ⟨k, by omega⟩

/-- Product bound for `continuantPrefix w r` when `r ≤ m` and `∀ i, 2 ≤ w i`. -/
theorem continuantPrefix_one_le_and_le_prod {m r : ℕ} {w : Fin m → ℤ} (hrm : r ≤ m)
    (hw : ∀ i, 2 ≤ w i) :
    1 ≤ continuantPrefix w r ∧
      continuantPrefix w r ≤ ∏ i : Fin r, w (Fin.castLE hrm i) := by
  have hsub : continuantPrefix w r = continuantVec (fun i : Fin r ↦ w (Fin.castLE hrm i)) := by
    rw [continuantPrefix_def, continuantVec_def]
    refine continuant_congr fun k hk ↦ ?_
    rw [dite_eq_left (by omega), dite_eq_left hk]
    rfl
  rw [hsub]
  exact continuantVec_one_le_and_le_prod fun i ↦ hw (Fin.castLE hrm i)

end GrowthBounds

/-! ### 6. Non-vacuity and sharpness witnesses over `ℤ` and `ℚ` -/

section Witnesses

/-- Active non-vacuity witness on `w = ![3, 4, 2]`: verifies `continuantVec w = 19`,
`continuantVec (fun i : Fin 2 ↦ w i.castSucc) = 11`, tridiagonal determinant `19`, and minus
continued fraction `[2, 4, 3]_- = 19 / 11`. -/
theorem continuant_witness_fin_three :
    let w : Fin 3 → ℤ := ![3, 4, 2]
    let x : ℕ → ℤ := fun k ↦ if h : k < 3 then w ⟨k, h⟩ else 0
    continuantVec w = 19 ∧
      continuantVec (fun i : Fin 2 ↦ w i.castSucc) = 11 ∧
      (tridiagContinuant x 3).det = 19 ∧
      minusContFract x 3 = 19 / 11 := by
  intro w x
  have h11 : continuant x 2 = 11 := by
    rw [continuant_add_two, continuant_one, continuant_zero]
    norm_num [x, w]
  have h19 : continuant x 3 = 19 := by
    rw [continuant_add_two, h11, continuant_one]
    norm_num [x, w]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h19
  · have h2 : continuantVec (fun i : Fin 2 ↦ w i.castSucc) = continuant x 2 := by
      rw [continuantVec_def]
      refine continuant_congr fun k hk ↦ ?_
      dsimp only [x]
      rw [dite_eq_left hk, dite_eq_left (by omega)]
      rfl
    exact h2.trans h11
  · rw [det_tridiagContinuant, h19]
  · rw [minusContFract_add_two, minusContFract_add_two, minusContFract_one]
    norm_num [x, w]

/-- Sharpness witness for `2 ≤ x k`: when `x := fun _ ↦ (1 : ℤ)` (entries equal to `1`),
`continuant x 1 = 1` and `continuant x 2 = 0 < continuant x 1`, showing both positivity and strict
monotonicity fail. -/
theorem continuant_lt_succ_sharpness_one :
    let x : ℕ → ℤ := fun _ ↦ 1
    continuant x 1 = 1 ∧ continuant x 2 = 0 ∧ continuant x 2 < continuant x 1 := by
  intro x
  have h1 : continuant x 1 = 1 := rfl
  have h2 : continuant x 2 = 0 := by
    rw [continuant_add_two, continuant_one, continuant_zero]
    norm_num [x]
  exact ⟨h1, h2, by omega⟩

end Witnesses

end Papers.arxiv_2605_25088
