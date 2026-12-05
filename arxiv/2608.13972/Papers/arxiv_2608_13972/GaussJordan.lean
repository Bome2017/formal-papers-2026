module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.AlgRAM
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable `O(n³)` Gauss–Jordan Linear System Solver in `AlgRAM K`

Helper module for Lemma 2.3 (`lem:n^3`, `main.tex:355-379`) of Hiroshi Hirai, *Horospherically
convex optimization for fractional subspace packing and its applications* (`arXiv:2608.13972`),
implementing Gauss–Jordan elimination `solveMatrixProg V S` solving `V * M = S` (`M = V⁻¹ * S`)
in `O(n² (n + k))` field operations and `0` rational operations.

## Main definitions

* `Papers.arxiv_2608_13972.solveMatrixProg`: executable Gauss–Jordan solver in `AlgRAM K`.

## Main results

* `Papers.arxiv_2608_13972.evalRAM_solveMatrixProg`: exact correctness `V⁻¹ * S`.
* `Papers.arxiv_2608_13972.fieldOps_solveMatrixProg_le`: `≤ n * (2 n² + 2 n k + 2 n + k + 1)`.
* `Papers.arxiv_2608_13972.ratOps_solveMatrixProg`: `0` rational operations.
-/

public section

namespace Papers.arxiv_2608_13972

open Matrix Finset

section AdaptedBasis

variable {K : Type} [Field K] [DecidableEq K]

/-- Scale row `p` of an `n × m` matrix by scalar `s` in `AlgRAM K` (`m` field ops). -/
private def scaleRowProg {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p : Fin n) (s : K) :
    AlgRAM K (Matrix (Fin n) (Fin m) K) :=
  foldlRAM (fun acc j => do
    let val ← doMulK s (M p j)
    pure (Matrix.of fun i l => if i = p ∧ l = j then val else acc i l)) M (List.finRange m)

/-- Subtract `factor` times row `p` from row `r` of an `n × m` matrix (`2 m` field ops). -/
private def elimRowProg {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p r : Fin n) (factor : K) :
    AlgRAM K (Matrix (Fin n) (Fin m) K) :=
  foldlRAM (fun acc j => do
    let prod ← doMulK factor (M p j)
    let diff ← doSubK (M r j) prod
    pure (Matrix.of fun i l => if i = r ∧ l = j then diff else acc i l)) M (List.finRange m)

/-- Search for the first row `i ≥ r` with `A i r ≠ 0` (`≤ n` field ops). -/
private def findPivotRowProg {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (r : Fin n) :
    AlgRAM K (Option (Fin n)) :=
  foldlRAM (fun acc i =>
    match acc with
    | some p => pure (some p)
    | none =>
      if r ≤ i then do
        let z ← doEqK (A i r) 0
        pure (if z then none else some i)
      else pure none) none (List.finRange n)

/-- Swap rows `r` and `p` of a matrix (pure index permutation, 0 field ops). -/
private def swapRows {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (r p : Fin n) :
    Matrix (Fin n) (Fin m) K :=
  Matrix.of fun i j => M (Equiv.swap r p i) j

/-- One Gauss–Jordan elimination stage on augmented `(A | B)` at column `r`. -/
private def gjStageProg {n k : ℕ} (AB : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin k) K)
    (r : Fin n) : AlgRAM K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin k) K) := do
  let optP ← findPivotRowProg AB.1 r
  match optP with
  | none => pure AB
  | some p => do
    let A1 := swapRows AB.1 r p
    let B1 := swapRows AB.2 r p
    let invPiv ← doDivK 1 (A1 r r)
    let A2 ← scaleRowProg A1 r invPiv
    let B2 ← scaleRowProg B1 r invPiv
    foldlRAM (fun acc i =>
      if i = r then pure acc
      else do
        let f := acc.1 i r
        let A3 ← elimRowProg acc.1 r i f
        let B3 ← elimRowProg acc.2 r i f
        pure (A3, B3)) (A2, B2) (List.finRange n)

/-- Full Gauss–Jordan elimination solving `V * M = S` for `M = V⁻¹ * S`. -/
def solveMatrixProg {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin n) (Fin k) K) : AlgRAM K (Matrix (Fin n) (Fin k) K) := do
  let res ← foldlRAM gjStageProg (V, S) (List.finRange n)
  pure res.2


/-! #### Exact evaluation lemmas for the helper programs -/

private theorem evalRAM_scaleRowProg {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p : Fin n) (s : K) :
    evalRAM (scaleRowProg M p s) = Matrix.of fun i j => if i = p then s * M p j else M i j := by
  unfold scaleRowProg
  rw [evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin m)) (acc : Matrix (Fin n) (Fin m) K),
      xs.Nodup →
      (xs.foldl (fun a j => Matrix.of fun i l =>
        if i = p ∧ l = j then s * M p j else a i l) acc) =
      Matrix.of fun i l => if i = p ∧ l ∈ xs then s * M p l else acc i l by
    have h := this (List.finRange m) M (List.nodup_finRange m)
    convert h using 1
    · congr 1; funext a j; simp
    · ext i l; simp [List.mem_finRange]
  intro xs
  induction xs with
  | nil => intro acc _; ext i l; simp
  | cons j xs ih =>
    intro acc hnd
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [ih _ hnd.2]
    ext i l
    simp only [Matrix.of_apply, List.mem_cons]
    by_cases hl : l ∈ xs
    · have hlj : l ≠ j := fun h => hnd.1 (h ▸ hl)
      by_cases hi : i = p <;> simp [hi, hl, hlj]
    · by_cases hi : i = p <;> by_cases hlj : l = j <;> simp [hi, hl, hlj]

private theorem evalRAM_elimRowProg {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p r : Fin n)
    (factor : K) :
    evalRAM (elimRowProg M p r factor) =
      Matrix.of fun i j => if i = r then M r j - factor * M p j else M i j := by
  unfold elimRowProg
  rw [evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin m)) (acc : Matrix (Fin n) (Fin m) K),
      xs.Nodup →
      (xs.foldl (fun a j => Matrix.of fun i l =>
        if i = r ∧ l = j then M r j - factor * M p j else a i l) acc) =
      Matrix.of fun i l => if i = r ∧ l ∈ xs then M r l - factor * M p l else acc i l by
    have h := this (List.finRange m) M (List.nodup_finRange m)
    convert h using 1
    · congr 1; funext a j; simp
    · ext i l; simp [List.mem_finRange]
  intro xs
  induction xs with
  | nil => intro acc _; ext i l; simp
  | cons j xs ih =>
    intro acc hnd
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rw [ih _ hnd.2]
    ext i l
    simp only [Matrix.of_apply, List.mem_cons]
    by_cases hl : l ∈ xs
    · have hlj : l ≠ j := fun h => hnd.1 (h ▸ hl)
      by_cases hi : i = r <;> simp [hi, hl, hlj]
    · by_cases hi : i = r <;> by_cases hlj : l = j <;> simp [hi, hl, hlj]

private theorem evalRAM_findPivotRowProg_some {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (r : Fin n)
    (hex : ∃ i : Fin n, r ≤ i ∧ A i r ≠ 0) :
    ∃ p : Fin n, evalRAM (findPivotRowProg A r) = some p ∧ r ≤ p ∧ A p r ≠ 0 := by
  unfold findPivotRowProg
  rw [evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin n)) (acc : Option (Fin n)),
      (∀ p, acc = some p → r ≤ p ∧ A p r ≠ 0) →
      (acc.isSome ∨ ∃ i ∈ xs, r ≤ i ∧ A i r ≠ 0) →
      ∃ p, xs.foldl (fun a i =>
        evalRAM (K := K) (match a with
          | some p => pure (some p)
          | none =>
            if r ≤ i then do
              let z ← doEqK (A i r) 0
              pure (if z then none else some i)
            else pure none)) acc = some p ∧ r ≤ p ∧ A p r ≠ 0 by
    obtain ⟨i, hi, hne⟩ := hex
    exact this (List.finRange n) none (fun _ h => by cases h)
      (Or.inr ⟨i, List.mem_finRange i, hi, hne⟩)
  intro xs
  induction xs with
  | nil =>
    intro acc hacc hne
    rcases hne with hsome | ⟨i, hi, _⟩
    · cases acc with
      | none => simp at hsome
      | some p => exact ⟨p, rfl, hacc p rfl⟩
    · simp at hi
  | cons i xs ih =>
    intro acc hacc hne
    simp only [List.foldl_cons]
    cases acc with
    | some p =>
      simp only [evalRAM_pure]
      exact ih (some p) (fun _ h => by cases h; exact hacc p rfl) (Or.inl rfl)
    | none =>
      by_cases hir : r ≤ i
      · by_cases h0 : A i r = 0
        · have hstep : evalRAM (K := K) (if r ≤ i then do
              let z ← doEqK (A i r) 0
              pure (if z then none else some i)
            else pure none) = none := by simp [hir, h0]
          rw [hstep]
          refine ih none (fun _ h => by cases h) (Or.inr ?_)
          rcases hne with hsome | ⟨j, hj, hjr, hjne⟩
          · simp at hsome
          · rw [List.mem_cons] at hj
            rcases hj with rfl | hj
            · exact (hjne h0).elim
            · exact ⟨j, hj, hjr, hjne⟩
        · have hstep : evalRAM (K := K) (if r ≤ i then do
              let z ← doEqK (A i r) 0
              pure (if z then none else some i)
            else pure none) = some i := by simp [hir, h0]
          rw [hstep]
          exact ih (some i) (fun _ h => by cases h; exact ⟨hir, h0⟩) (Or.inl rfl)
      · have hstep : evalRAM (K := K) (if r ≤ i then do
            let z ← doEqK (A i r) 0
            pure (if z then none else some i)
          else pure none) = none := by simp [hir]
        rw [hstep]
        refine ih none (fun _ h => by cases h) (Or.inr ?_)
        rcases hne with hsome | ⟨j, hj, hjr, hjne⟩
        · simp at hsome
        · rw [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact (hir hjr).elim
          · exact ⟨j, hj, hjr, hjne⟩


/-! #### Matrix operation invariance and Gauss–Jordan correctness -/

private def swapMatrix {n : ℕ} (r p : Fin n) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if j = Equiv.swap r p i then 1 else 0

omit [DecidableEq K] in
private theorem swapMatrix_sq {n : ℕ} (r p : Fin n) :
    swapMatrix (K := K) r p * swapMatrix r p = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap r p i)]
  · simp only [swapMatrix, Matrix.of_apply, ↓reduceIte, one_mul, Equiv.swap_apply_self]
    by_cases h : i = j <;> simp [h, eq_comm]
  · intro l _ hl; simp [swapMatrix, hl]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [DecidableEq K] in
private theorem isUnit_det_swapMatrix {n : ℕ} (r p : Fin n) :
    IsUnit (swapMatrix (K := K) r p).det :=
  isUnit_det_of_left_inverse (swapMatrix_sq r p)

omit [DecidableEq K] in
private theorem swapRows_eq_mul {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (r p : Fin n) :
    swapRows M r p = swapMatrix r p * M := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap r p i)]
  · simp [swapRows, swapMatrix]
  · intro l _ hl; simp [swapMatrix, hl]
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [DecidableEq K] in
private theorem scaleRow_eq_mul {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p : Fin n) (s : K) :
    (Matrix.of fun i j => if i = p then s * M p j else M i j) =
      Matrix.diagonal (fun i => if i = p then s else 1) * M := by
  ext i j
  by_cases hi : i = p <;> simp [Matrix.diagonal_mul, hi]

omit [DecidableEq K] in
private theorem elimRow_eq_mul {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p r : Fin n)
    (f : K) :
    (Matrix.of fun i j => if i = r then M r j - f * M p j else M i j) =
      (1 - Matrix.single r p f) * M := by
  ext i j
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ l : Fin n, Matrix.single r p f i l * M l j =
      if i = r then f * M p j else 0 := by
    rw [Finset.sum_eq_single p]
    · by_cases hi : i = r
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    · intro l _ hlp; simp [hlp.symm]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  rw [hsum]
  by_cases hi : i = r <;> simp [hi]

omit [DecidableEq K] in
private theorem isUnit_det_sub_single {n : ℕ} {r p : Fin n} (hpr : r ≠ p) (f : K) :
    IsUnit (1 - Matrix.single r p f : Matrix (Fin n) (Fin n) K).det := by
  have hsq : (Matrix.single r p f : Matrix (Fin n) (Fin n) K) * Matrix.single r p f = 0 := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : l = p
    · subst h1; simp [Matrix.single_apply, hpr]
    · simp [Matrix.single_apply, Ne.symm h1]
  have hinv : (1 + Matrix.single r p f : Matrix (Fin n) (Fin n) K) *
      (1 - Matrix.single r p f) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hsq, sub_zero, sub_add_cancel]
  exact isUnit_det_of_left_inverse hinv

/-- Gauss–Jordan invariant after processing the first `t` columns `0, …, t - 1`. -/
private structure GJInv {n k : ℕ} (V : Matrix (Fin n) (Fin n) K) (S : Matrix (Fin n) (Fin k) K)
    (t : ℕ) (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin k) K) : Prop where
  exists_P : ∃ P : Matrix (Fin n) (Fin n) K, IsUnit P.det ∧ A = P * V ∧ B = P * S
  cols_eq_one : ∀ i j : Fin n, j.val < t → A i j = if i = j then 1 else 0

private theorem gjStage_preserves {n k : ℕ} {V : Matrix (Fin n) (Fin n) K}
    {S : Matrix (Fin n) (Fin k) K} (hV : IsUnit V.det)
    {r : Fin n} {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin k) K}
    (hinv : GJInv V S r.val A B) :
    let res := evalRAM (gjStageProg (A, B) r)
    GJInv V S (r.val + 1) res.1 res.2 := by
  obtain ⟨P, hPdet, hAPV, hBPS⟩ := hinv.exists_P
  -- Show there exists a pivot row `i ≥ r` with `A i r ≠ 0` (since `A` is invertible and rows
  -- `< r` equal standard basis vectors on columns `< r`; if `A i r = 0` for all `i ≥ r`, then
  -- column `r` lies in the span of columns `0, …, r - 1`, contradicting `IsUnit A.det`).
  have hAdet : IsUnit A.det := by rw [hAPV, Matrix.det_mul]; exact hPdet.mul hV
  have hex_piv : ∃ i : Fin n, r ≤ i ∧ A i r ≠ 0 := by
    by_contra hall
    push Not at hall
    -- `w` with `w j = A j r` (`j < r`), `w r = -1`, `w j = 0` (`j > r`) satisfies `A *ᵥ w = 0`.
    let w : Fin n → K := fun j => if j < r then A j r else if j = r then -1 else 0
    have hw_ne : w ≠ 0 := by
      intro h0
      have := congrFun h0 r
      simp [w] at this
    have hAw : A *ᵥ w = 0 := by
      funext i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsplit : ∑ j : Fin n, A i j * w j =
          (∑ j ∈ Finset.univ.filter (· < r), A i j * A j r) + A i r * (-1) := by
        have h1 : ∀ j : Fin n, A i j * w j =
            (if j < r then A i j * A j r else 0) + (if j = r then A i r * (-1) else 0) := by
          intro j
          by_cases hlt : j < r
          · simp [w, hlt, ne_of_lt hlt]
          · by_cases heq : j = r
            · subst heq; simp [w]
            · simp [w, hlt, heq]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']
        simp
      rw [hsplit]
      by_cases hir : i < r
      · rw [Finset.sum_eq_single i]
        · rw [hinv.cols_eq_one i i hir]; simp
        · intro j hj hji
          have hjlt : j < r := (Finset.mem_filter.mp hj).2
          rw [hinv.cols_eq_one i j hjlt]
          simp [Ne.symm hji]
        · intro hi; exact (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hir⟩)).elim
      · have hir' : r ≤ i := not_lt.mp hir
        have hzero : A i r = 0 := hall i hir'
        have hsum0 : ∑ j ∈ Finset.univ.filter (· < r), A i j * A j r = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : j < r := (Finset.mem_filter.mp hj).2
          have hne : i ≠ j := ne_of_gt (lt_of_lt_of_le hjlt hir')
          rw [hinv.cols_eq_one i j hjlt]
          simp [hne]
        rw [hsum0, hzero]; ring
    have hzero : w = 0 := by
      have hmul := congrArg (A⁻¹ *ᵥ ·) hAw
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      exact hmul
    exact hw_ne hzero
  obtain ⟨p, hp_eq, hpr, hApr⟩ := evalRAM_findPivotRowProg_some A r hex_piv
  dsimp only
  unfold gjStageProg
  simp only [evalRAM_bind, hp_eq]
  set A1 := swapRows A r p
  set B1 := swapRows B r p
  have hP1 : ∃ P1 : Matrix (Fin n) (Fin n) K, IsUnit P1.det ∧ A1 = P1 * V ∧ B1 = P1 * S := by
    refine ⟨swapMatrix r p * P, ?_, ?_, ?_⟩
    · rw [Matrix.det_mul]; exact (isUnit_det_swapMatrix r p).mul hPdet
    · rw [Matrix.mul_assoc, ← hAPV]; exact swapRows_eq_mul A r p
    · rw [Matrix.mul_assoc, ← hBPS]; exact swapRows_eq_mul B r p
  have hA1_rr : A1 r r ≠ 0 := by simpa [A1, swapRows] using hApr
  have hA1_cols : ∀ i j : Fin n, j.val < r.val → A1 i j = if i = j then 1 else 0 := by
    intro i j hj
    simp only [A1, swapRows, Matrix.of_apply]
    rw [hinv.cols_eq_one (Equiv.swap r p i) j hj]
    have hjr : j ≠ r := Fin.ne_of_lt hj
    have hjp : j ≠ p := Fin.ne_of_lt (lt_of_lt_of_le hj hpr)
    have hiff : Equiv.swap r p i = j ↔ i = j := by
      constructor
      · intro h
        have := congrArg (Equiv.swap r p) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hjr hjp] at this
        exact this
      · rintro rfl; exact Equiv.swap_apply_of_ne_of_ne hjr hjp
    simp [hiff]
  set invPiv : K := 1 / A1 r r
  set A2 := evalRAM (scaleRowProg A1 r invPiv)
  set B2 := evalRAM (scaleRowProg B1 r invPiv)
  have hA2_eq : A2 = Matrix.of fun i j => if i = r then invPiv * A1 r j else A1 i j :=
    evalRAM_scaleRowProg A1 r invPiv
  have hB2_eq : B2 = Matrix.of fun i j => if i = r then invPiv * B1 r j else B1 i j :=
    evalRAM_scaleRowProg B1 r invPiv
  have hinvPiv_ne : invPiv ≠ 0 := div_ne_zero one_ne_zero hA1_rr
  have hP2 : ∃ P2 : Matrix (Fin n) (Fin n) K, IsUnit P2.det ∧ A2 = P2 * V ∧ B2 = P2 * S := by
    obtain ⟨P1, hP1d, hA1P, hB1P⟩ := hP1
    let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => if i = r then invPiv else 1
    have hDdet : IsUnit D.det := by
      rw [Matrix.det_diagonal]
      refine isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
      by_cases hi : i = r <;> simp [hi, hinvPiv_ne]
    refine ⟨D * P1, by rw [Matrix.det_mul]; exact hDdet.mul hP1d, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← hA1P, hA2_eq]; exact scaleRow_eq_mul A1 r invPiv
    · rw [Matrix.mul_assoc, ← hB1P, hB2_eq]; exact scaleRow_eq_mul B1 r invPiv
  have hA2_rr : A2 r r = 1 := by
    rw [hA2_eq]; simp [invPiv, one_div, inv_mul_cancel₀ hA1_rr]
  have hA2_cols : ∀ i j : Fin n, j.val < r.val → A2 i j = if i = j then 1 else 0 := by
    intro i j hj
    rw [hA2_eq, Matrix.of_apply]
    by_cases hi : i = r
    · subst hi
      simp [hA1_cols i j hj, Fin.ne_of_gt hj]
    · simp [hi, hA1_cols i j hj]
  -- Now trace the inner elimination loop over `i ∈ List.finRange n`.
  rw [evalRAM_doDivK, evalRAM_foldlRAM]
  suffices ∀ (xs : List (Fin n)) (st : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin k) K),
      (∃ Q : Matrix (Fin n) (Fin n) K, IsUnit Q.det ∧ st.1 = Q * V ∧ st.2 = Q * S) →
      (∀ i j : Fin n, j.val < r.val → st.1 i j = if i = j then 1 else 0) →
      st.1 r r = 1 →
      (∀ i : Fin n, i ∉ xs → i ≠ r → st.1 i r = 0) →
      let out := xs.foldl (fun acc i => evalRAM (K := K) (if i = r then pure acc else do
        let A3 ← elimRowProg acc.1 r i (acc.1 i r)
        let B3 ← elimRowProg acc.2 r i (acc.1 i r)
        pure (A3, B3))) st
      (∃ Q : Matrix (Fin n) (Fin n) K, IsUnit Q.det ∧ out.1 = Q * V ∧ out.2 = Q * S) ∧
      (∀ i j : Fin n, j.val < r.val + 1 → out.1 i j = if i = j then 1 else 0) by
    have hfin := this (List.finRange n) (A2, B2) hP2 hA2_cols hA2_rr
      (fun i hi => (hi (List.mem_finRange i)).elim)
    exact ⟨hfin.1, hfin.2⟩
  intro xs
  induction xs with
  | nil =>
    intro st hQ hcols hrr hrest
    refine ⟨hQ, fun i j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hcols i j hlt
    · have hjr : j = r := Fin.ext heq
      subst hjr
      by_cases hi : i = j
      · subst hi; simp [hrr]
      · simp [hi, hrest i (by simp) hi]
  | cons i₀ xs ih =>
    intro st hQ hcols hrr hrest
    simp only [List.foldl_cons]
    by_cases hir : i₀ = r
    · simp only [hir, ↓reduceIte, evalRAM_pure]
      refine ih st hQ hcols hrr fun i hi hne => ?_
      exact hrest i (by simp [List.mem_cons, hi, hir ▸ hne]) hne
    · simp only [hir, ↓reduceIte, evalRAM_bind, evalRAM_pure]
      set f := st.1 i₀ r
      set A3 := evalRAM (elimRowProg st.1 r i₀ f)
      set B3 := evalRAM (elimRowProg st.2 r i₀ f)
      have hA3_eq : A3 =
          Matrix.of fun i j => if i = i₀ then st.1 i₀ j - f * st.1 r j else st.1 i j :=
        evalRAM_elimRowProg st.1 r i₀ f
      have hB3_eq : B3 =
          Matrix.of fun i j => if i = i₀ then st.2 i₀ j - f * st.2 r j else st.2 i j :=
        evalRAM_elimRowProg st.2 r i₀ f
      have hQ' : ∃ Q' : Matrix (Fin n) (Fin n) K, IsUnit Q'.det ∧ A3 = Q' * V ∧ B3 = Q' * S := by
        obtain ⟨Q, hQd, hst1, hst2⟩ := hQ
        refine ⟨(1 - Matrix.single i₀ r f) * Q, ?_, ?_, ?_⟩
        · rw [Matrix.det_mul]; exact (isUnit_det_sub_single hir f).mul hQd
        · rw [Matrix.mul_assoc, ← hst1, hA3_eq]; exact elimRow_eq_mul st.1 r i₀ f
        · rw [Matrix.mul_assoc, ← hst2, hB3_eq]; exact elimRow_eq_mul st.2 r i₀ f
      have hcols' : ∀ i j : Fin n, j.val < r.val → A3 i j = if i = j then 1 else 0 := by
        intro i j hj
        rw [hA3_eq, Matrix.of_apply]
        by_cases hi : i = i₀
        · subst hi
          simp [hcols r j hj, Fin.ne_of_gt hj, hcols i j hj]
        · simp [hi, hcols i j hj]
      have hrr' : A3 r r = 1 := by
        rw [hA3_eq, Matrix.of_apply]
        simp [Ne.symm hir, hrr]
      have hrest' : ∀ i : Fin n, i ∉ xs → i ≠ r → A3 i r = 0 := by
        intro i hi hne
        rw [hA3_eq, Matrix.of_apply]
        by_cases hii₀ : i = i₀
        · subst hii₀
          simp [f, hrr]
        · simp [hii₀, hrest i (by simp [List.mem_cons, hi, hii₀]) hne]
      exact ih (A3, B3) hQ' hcols' hrr' hrest'

/-- `solveMatrixProg V S` computes `V⁻¹ * S` whenever `V` is invertible. -/
theorem evalRAM_solveMatrixProg {n k : ℕ} {V : Matrix (Fin n) (Fin n) K}
    (hV : IsUnit V.det) (S : Matrix (Fin n) (Fin k) K) :
    evalRAM (solveMatrixProg V S) = V⁻¹ * S := by
  unfold solveMatrixProg
  rw [evalRAM_bind, evalRAM_pure, evalRAM_foldlRAM]
  have hstep : ∀ (t : ℕ) (ht : t ≤ n),
      let res := ((List.finRange n).take t).foldl (fun acc r => evalRAM (gjStageProg acc r)) (V, S)
      GJInv V S t res.1 res.2 := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨⟨1, by simp, by simp, by simp⟩, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      intro ht
      have hlt : t < n := Nat.lt_of_succ_le ht
      have htake : (List.finRange n).take (t + 1) =
          (List.finRange n).take t ++ [⟨t, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hlt])]
        simp
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact gjStage_preserves hV (r := ⟨t, hlt⟩) (ih (Nat.le_of_succ_le ht))
  have hfull := hstep n le_rfl
  rw [show (List.finRange n).take n = List.finRange n by simp] at hfull
  obtain ⟨P, -, hAPV, hBPS⟩ := hfull.exists_P
  have hA1 :
      ((List.finRange n).foldl (fun acc r => evalRAM (gjStageProg acc r)) (V, S)).1 = 1 := by
    ext i j
    rw [hfull.cols_eq_one i j j.isLt, Matrix.one_apply]
  have hPV : P * V = 1 := hAPV.symm.trans hA1
  have hPeq : P = V⁻¹ := by
    calc P = P * (V * V⁻¹) := by rw [Matrix.mul_nonsing_inv V hV, Matrix.mul_one]
      _ = (P * V) * V⁻¹ := by rw [Matrix.mul_assoc]
      _ = V⁻¹ := by rw [hPV, Matrix.one_mul]
  rw [hBPS, hPeq]


/-! #### `O(n³)` field-operation bound and `0` rational-operation bound for Lemma 2.3 -/

private theorem fieldOps_scaleRowProg_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p : Fin n)
    (s : K) : fieldOps (scaleRowProg M p s) ≤ m := by
  unfold scaleRowProg
  have h := fieldOps_foldlRAM_le (K := K) (B := 1)
    (fun acc j => do
      let val ← doMulK s (M p j)
      pure (Matrix.of fun i l => if i = p ∧ l = j then val else acc i l))
    (fun _ _ => by simp) M (List.finRange m)
  simpa using h

private theorem fieldOps_elimRowProg_le {n m : ℕ} (M : Matrix (Fin n) (Fin m) K) (p r : Fin n)
    (f : K) : fieldOps (elimRowProg M p r f) ≤ 2 * m := by
  unfold elimRowProg
  have h := fieldOps_foldlRAM_le (K := K) (B := 2)
    (fun acc j => do
      let prod ← doMulK f (M p j)
      let diff ← doSubK (M r j) prod
      pure (Matrix.of fun i l => if i = r ∧ l = j then diff else acc i l))
    (fun _ _ => by simp) M (List.finRange m)
  simpa [mul_comm] using h

private theorem fieldOps_findPivotRowProg_le {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (r : Fin n) :
    fieldOps (findPivotRowProg A r) ≤ n := by
  unfold findPivotRowProg
  have h := fieldOps_foldlRAM_le (K := K) (B := 1)
    (fun acc i =>
      match acc with
      | some p => pure (some p)
      | none =>
        if r ≤ i then do
          let z ← doEqK (A i r) 0
          pure (if z then none else some i)
        else pure none)
    (fun acc i => by
      cases acc with
      | some p => simp
      | none => split_ifs <;> simp) none (List.finRange n)
  simpa using h

private theorem fieldOps_gjStageProg_le {n k : ℕ}
    (AB : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin k) K) (r : Fin n) :
    fieldOps (gjStageProg AB r) ≤ 2 * n ^ 2 + 2 * n * k + 2 * n + k + 1 := by
  unfold gjStageProg
  rw [fieldOps_bind]
  have h1 := fieldOps_findPivotRowProg_le AB.1 r
  cases evalRAM (findPivotRowProg AB.1 r) with
  | none =>
    simp only [fieldOps_pure, add_zero]
    omega
  | some p =>
    simp only [fieldOps_bind, fieldOps_doDivK, evalRAM_doDivK]
    have h2 := fieldOps_scaleRowProg_le (swapRows AB.1 r p) r (1 / swapRows AB.1 r p r r)
    have h3 := fieldOps_scaleRowProg_le (swapRows AB.2 r p) r (1 / swapRows AB.1 r p r r)
    have h4 := fieldOps_foldlRAM_le (K := K) (B := 2 * n + 2 * k)
      (fun acc i =>
        if i = r then pure acc
        else do
          let A3 ← elimRowProg acc.1 r i (acc.1 i r)
          let B3 ← elimRowProg acc.2 r i (acc.1 i r)
          pure (A3, B3))
      (fun acc i => by
        split_ifs
        · simp
        · simp only [fieldOps_bind, fieldOps_pure, add_zero]
          exact Nat.add_le_add (fieldOps_elimRowProg_le _ _ _ _) (fieldOps_elimRowProg_le _ _ _ _))
      (evalRAM (scaleRowProg (swapRows AB.1 r p) r (1 / swapRows AB.1 r p r r)),
       evalRAM (scaleRowProg (swapRows AB.2 r p) r (1 / swapRows AB.1 r p r r)))
      (List.finRange n)
    simp only [List.length_finRange] at h4
    have hmul : n * (2 * n + 2 * k) = 2 * n ^ 2 + 2 * n * k := by ring
    omega

theorem fieldOps_solveMatrixProg_le {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin n) (Fin k) K) :
    fieldOps (solveMatrixProg V S) ≤ n * (2 * n ^ 2 + 2 * n * k + 2 * n + k + 1) := by
  unfold solveMatrixProg
  simp only [fieldOps_bind, fieldOps_pure, add_zero]
  have h1 := fieldOps_foldlRAM_le (K := K) gjStageProg (2 * n ^ 2 + 2 * n * k + 2 * n + k + 1)
    fieldOps_gjStageProg_le (V, S) (List.finRange n)
  simpa using h1

theorem ratOps_solveMatrixProg {n k : ℕ} (V : Matrix (Fin n) (Fin n) K)
    (S : Matrix (Fin n) (Fin k) K) :
    ratOps (solveMatrixProg V S) = 0 := by
  have hscale : ∀ {a b} (M : Matrix (Fin a) (Fin b) K) p s, ratOps (scaleRowProg M p s) = 0 := by
    intro a b M p s
    unfold scaleRowProg
    exact Nat.eq_zero_of_le_zero <| by
      simpa using ratOps_foldlRAM_le (K := K) (B := 0)
        (fun acc j => do
          let val ← doMulK s (M p j)
          pure (Matrix.of fun i l => if i = p ∧ l = j then val else acc i l))
        (fun _ _ => by simp) M (List.finRange b)
  have helimR : ∀ {a b} (M : Matrix (Fin a) (Fin b) K) p r f,
      ratOps (elimRowProg M p r f) = 0 := by
    intro a b M p r f
    unfold elimRowProg
    exact Nat.eq_zero_of_le_zero <| by
      simpa using ratOps_foldlRAM_le (K := K) (B := 0)
        (fun acc j => do
          let prod ← doMulK f (M p j)
          let diff ← doSubK (M r j) prod
          pure (Matrix.of fun i l => if i = r ∧ l = j then diff else acc i l))
        (fun _ _ => by simp) M (List.finRange b)
  have hfindR : ∀ {a} (A : Matrix (Fin a) (Fin a) K) r, ratOps (findPivotRowProg A r) = 0 := by
    intro a A r
    unfold findPivotRowProg
    exact Nat.eq_zero_of_le_zero <| by
      simpa using ratOps_foldlRAM_le (K := K) (B := 0)
        (fun acc i => match acc with
          | some p => pure (some p)
          | none =>
            if r ≤ i then do
              let z ← doEqK (A i r) 0
              pure (if z then none else some i)
            else pure none)
        (fun acc i => by
          cases acc with
          | some _ => simp
          | none => split_ifs <;> simp) none (List.finRange a)
  have hgj : ∀ (AB : Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin k) K) r,
      ratOps (gjStageProg AB r) = 0 := by
    intro AB r
    unfold gjStageProg
    rw [ratOps_bind, hfindR, zero_add]
    cases evalRAM (findPivotRowProg AB.1 r) with
    | none => simp
    | some p =>
      simp only [ratOps_bind, ratOps_doDivK, hscale, zero_add]
      exact Nat.eq_zero_of_le_zero <| by
        simpa using ratOps_foldlRAM_le (K := K) (B := 0)
          (fun acc i => if i = r then pure acc else do
            let A3 ← elimRowProg acc.1 r i (acc.1 i r)
            let B3 ← elimRowProg acc.2 r i (acc.1 i r)
            pure (A3, B3))
          (fun acc i => by split_ifs <;> simp [helimR])
          (evalRAM (scaleRowProg (swapRows AB.1 r p) r (1 / swapRows AB.1 r p r r)),
           evalRAM (scaleRowProg (swapRows AB.2 r p) r (1 / swapRows AB.1 r p r r)))
          (List.finRange n)
  unfold solveMatrixProg
  simp only [ratOps_bind, ratOps_pure, add_zero]
  have hle := ratOps_foldlRAM_le (K := K) gjStageProg 0
    (fun a r => by rw [hgj]) (V, S) (List.finRange n)
  omega

end AdaptedBasis

end Papers.arxiv_2608_13972
