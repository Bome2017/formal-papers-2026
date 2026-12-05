module

/-
Source paper attribution (adapted work):
Title: Recurrences for permutations with long increasing subsequences
Authors / Creators: Manuel Kauers, Chen Wang
Source: arXiv:2609.02220v1 (submitted 2026-09-02, updated 2026-09-03),
https://arxiv.org/abs/2609.02220v1
Copyright © 2026 Manuel Kauers, Chen Wang (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
This work is provided without warranties (disclaimer of warranties, Section 5 of CC BY 4.0).
Adapted work: AI-generated Lean 4 formalization modified and adapted from the source preprint.
No endorsement by the original authors or licensors is implied.
-/

public import Papers.arxiv_2609_02220.BivariateDFinite

import Mathlib.Tactic.LinearCombination

/-!
# Creative Telescoping for `b_{n,k}` and Proof of Conjecture 17 (`b_{2n, n}`)

This module formalizes the proof of Conjecture 17 of Kauers and Koutschan (`arXiv:2303.02793`)
from Section 1 of Kauers and Wang, *Recurrences for permutations with long increasing subsequences*
(`arXiv:2609.02220v1`, submitted 2026-09-02, updated 2026-09-03):

1. **Creative telescoping for $b_{n,k}$ (`PermLIS.bTilde_eq_lisGeCount`)**:
   - `PermLIS.bTilde` satisfies $\tilde{b}_{n,k} - \tilde{b}_{n,k+1} = \tilde{a}_{n,k}$ for all
     $n \ge 1, k \ge 0$ (`PermLIS.bTilde_sub_succ`) and $b_{n,k} = \tilde{b}_{n,k}$ for all
     $n \ge 1$ with $n \le 2k$.
2. **Proof of Conjecture 17 (`PermLIS.lisGeCount_diag_conjecture17`,
   `PermLIS.isDFinite_lisGeCount_diag`)**:
   - Constructs the primitive order-4 degree-21 integer polynomial recurrence satisfied by
     $(b_{2n, n})_{n \ge 0}$ for every $n \ge 0$ (verified via `4 × 4` holonomic transition
     matrices and kernel `decide` over univariate integer polynomials) and concludes that
     `PowerSeries.mk (fun n ↦ (lisGeCount (2 * n) n : ℚ))` is `PowerSeries.IsDFinite ℚ`.

## Main declarations

* `PermLIS.bTilde`, `PermLIS.bTilde_def`, `PermLIS.bTilde_sub_succ`, `PermLIS.bTilde_eq_lisGeCount`
* `PermLIS.conjecture17Poly`, `PermLIS.conjecture17Poly_last_ne_zero`,
  `PermLIS.lisGeCount_diag_conjecture17`, `PermLIS.isDFinite_lisGeCount_diag`

## Source correspondence

* Section 1 (`main.tex:105-123`, proof of Conjecture 17 of Kauers and Koutschan,
  `arXiv:2303.02793`, OEIS A269021): `PermLIS.bTilde`, `PermLIS.bTilde_sub_succ`,
  `PermLIS.bTilde_eq_lisGeCount`, `PermLIS.conjecture17Poly`,
  `PermLIS.conjecture17Poly_last_ne_zero`, `PermLIS.lisGeCount_diag_conjecture17`,
  `PermLIS.isDFinite_lisGeCount_diag`.

-/

public section

namespace Papers.arxiv_2609_02220.PermLIS

/-! ### Creative Telescoping for `b_{n,k}` (`PermLIS.bTilde`) -/

/-- Creative-telescoping rational extension $\tilde{b}_{n,k}$ matching $b_{n,k}$ on $n \ge 1,
n \le 2k$. -/
def bTilde (n k : ℕ) : ℚ :=
  2 * ((n : ℚ) + 1) * aTilde n k + (1 + (k : ℚ) + n + 2 * n * k) * aTilde n (k + 1) -
    (2 * (n : ℚ) + 1) * aTilde n (k + 2) - (2 * (k : ℚ) + 1) * aTilde (n + 1) (k + 1)

/-- Defining equation for `PermLIS.bTilde`. -/
theorem bTilde_def (n k : ℕ) :
    bTilde n k =
      2 * ((n : ℚ) + 1) * aTilde n k + (1 + (k : ℚ) + n + 2 * n * k) * aTilde n (k + 1) -
        (2 * (n : ℚ) + 1) * aTilde n (k + 2) - (2 * (k : ℚ) + 1) * aTilde (n + 1) (k + 1) :=
  (rfl)

/-- Telescoping step identity: for all `n ≥ 1` and `k ≥ 0`,
$\tilde{b}_{n,k} - \tilde{b}_{n,k+1} = \tilde{a}_{n,k}$. -/
theorem bTilde_sub_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    bTilde n k - bTilde n (k + 1) = aTilde n k := by
  have hcomb :
      bTilde n k - bTilde n (k + 1) - aTilde n k =
        -(2 * (n : ℚ) + 1) * rec1Q aTilde n (k + 1) -
          (2 * (n : ℚ) + 1) * rec1Q aTilde n (k + 2) +
          (2 * (n : ℚ) + 1) * rec2Q aTilde (n - 1) (k + 1) -
          2 * rec2Q aTilde n (k + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [bTilde_def, rec1Q_def, rec2Q_def, Nat.add_sub_cancel]
    push_cast
    ring
  rw [rec1Q_aTilde hn (by omega), rec1Q_aTilde hn (by omega),
    rec2Q_aTilde_pos (n - 1) (by omega), rec2Q_aTilde_pos n (by omega)] at hcomb
  linarith

/-- For `n ≥ 1` and `n ≤ 2k`, `bTilde n k` equals `lisGeCount n k`. -/
theorem bTilde_eq_lisGeCount {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ 2 * k) :
    bTilde n k = (lisGeCount n k : ℚ) := by
  have hk : 1 ≤ k := by omega
  have hupper : ∀ m ≥ n + 1, bTilde n m = 0 := fun m hm ↦ by
    rw [bTilde_def, aTilde_eq_zero_of_lt (by omega : n < m),
      aTilde_eq_zero_of_lt (by omega : n < m + 1),
      aTilde_eq_zero_of_lt (by omega : n < m + 2),
      aTilde_eq_zero_of_lt (by omega : n + 1 < m + 1)]
    ring
  rcases le_or_gt (n + 1) k with hk_big | hk_le
  · have hzero : (lisGeCount n k : ℚ) = 0 := by
      rw [lisGeCount_eq_sum_lisCount n hk, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        Nat.cast_zero]
    rw [hupper k hk_big, hzero]
  · obtain ⟨d, hd⟩ : ∃ d, k + d = n + 1 := ⟨n + 1 - k, by omega⟩
    induction d generalizing k with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (show k + d ≤ n + 1 by omega) with heq | hlt
      · omega
      · have hk1_le : k + 1 ≤ n + 1 := by omega
        have hstep := bTilde_sub_succ hn k
        have hl := lisGeCount_sub_succ n hk
        have hsub : bTilde n (k + 1) = (lisGeCount n (k + 1) : ℚ) := by
          rcases eq_or_lt_of_le hk1_le with heq' | hlt'
          · rw [heq', hupper (n + 1) le_rfl, lisGeCount_eq_sum_lisCount n (by omega),
              Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.cast_zero]
          · exact ih (k := k + 1) (by omega) (by omega) hlt' (by omega)
        rw [hsub, aTilde_eq_lisCount hnk] at hstep
        have hlq : (lisGeCount n k : ℚ) = (lisCount n k : ℚ) + (lisGeCount n (k + 1) : ℚ) := by
          exact_mod_cast hl
        linarith

/-! ### `PolyZ` Arithmetic, Holonomic Transition Matrices, and Conjecture 17 -/

private abbrev PolyZ := List ℤ

private def polyTrim : PolyZ → PolyZ
  | [] => []
  | a :: t =>
    let t' := polyTrim t
    if t' = [] ∧ a = 0 then [] else a :: t'

private def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private def polyNeg : PolyZ → PolyZ := List.map (-·)

private def polyScale (c : ℤ) : PolyZ → PolyZ := List.map (c * ·)

private def polyMulAux : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMulAux p q)

private def polyMul (p q : PolyZ) : PolyZ :=
  match q with
  | [] => []
  | _ => polyMulAux p q

private def polyEval (p : PolyZ) (x : ℚ) : ℚ :=
  List.foldr (fun (a : ℤ) (acc : ℚ) ↦ (a : ℚ) + x * acc) 0 p

private def polyShift (p : PolyZ) (s : ℤ) : PolyZ :=
  polyTrim (p.foldr (fun a acc ↦ polyAdd [a] (polyMul [s, 1] acc)) [])

private lemma polyEval_trim (p : PolyZ) (x : ℚ) : polyEval (polyTrim p) x = polyEval p x := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    dsimp only [polyTrim]
    split_ifs with h
    · rcases h with ⟨ht, rfl⟩
      have iht : polyEval [] x = polyEval t x := ht ▸ ih
      change polyEval [] x = (0 : ℚ) + x * polyEval t x
      rw [← iht]
      simp [polyEval]
    · simp only [polyEval, List.foldr_cons] at ih ⊢
      rw [ih]

private lemma polyEval_eq_zero_of_trim (p : PolyZ) (h : polyTrim p = []) (x : ℚ) :
    polyEval p x = 0 := by
  rw [← polyEval_trim, h]; rfl

private lemma polyEval_add (p q : PolyZ) (x : ℚ) :
    polyEval (polyAdd p q) x = polyEval p x + polyEval q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, List.foldr_cons] at ih ⊢
      rw [ih]
      push_cast
      ring

private lemma polyEval_scale (c : ℤ) (p : PolyZ) (x : ℚ) :
    polyEval (polyScale c p) x = (c : ℚ) * polyEval p x := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    simp only [polyScale, List.map_cons, polyEval, List.foldr_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

private lemma polyEval_mulAux (p q : PolyZ) (x : ℚ) :
    polyEval (polyMulAux p q) x = polyEval p x * polyEval q x := by
  induction p with
  | nil => simp [polyMulAux, polyEval]
  | cons a p ih =>
    simp only [polyMulAux, polyEval_add, polyEval_scale]
    change (a : ℚ) * polyEval q x + (0 + x * polyEval (polyMulAux p q) x) =
      ((a : ℚ) + x * polyEval p x) * polyEval q x
    rw [ih]
    ring

private lemma polyEval_mul (p q : PolyZ) (x : ℚ) :
    polyEval (polyMul p q) x = polyEval p x * polyEval q x := by
  cases q with
  | nil => simp [polyMul, polyEval]
  | cons b q => exact polyEval_mulAux p (b :: q) x

private lemma polyEval_shift (p : PolyZ) (s : ℤ) (x : ℚ) :
    polyEval (polyShift p s) x = polyEval p (x + s) := by
  rw [polyShift, polyEval_trim]
  induction p with
  | nil => simp [polyEval]
  | cons a p ih =>
    have hstep :
        polyEval (List.foldr (fun a acc ↦ polyAdd [a] (polyMul [s, 1] acc)) [] (a :: p)) x =
          polyEval [a] x +
            polyEval [s, 1] x *
              polyEval (List.foldr (fun a acc ↦ polyAdd [a] (polyMul [s, 1] acc)) [] p) x := by
      simp only [List.foldr_cons, polyEval_add, polyEval_mul]
    rw [hstep, ih]
    simp only [polyEval, List.foldr_cons, List.foldr_nil]
    push_cast
    ring

private structure Vec4 where
  v0 : PolyZ
  v1 : PolyZ
  v2 : PolyZ
  v3 : PolyZ

private def Vec4.get (v : Vec4) (i : Fin 4) : PolyZ :=
  match i.1 with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | _ => v.v3

private def Vec4.ofFn (f : Fin 4 → PolyZ) : Vec4 :=
  ⟨polyTrim (f 0), polyTrim (f 1), polyTrim (f 2), polyTrim (f 3)⟩

private lemma Vec4.get_ofFn (f : Fin 4 → PolyZ) (i : Fin 4) (x : ℚ) :
    polyEval ((Vec4.ofFn f).get i) x = polyEval (f i) x := by
  fin_cases i <;> simp [Vec4.get, Vec4.ofFn, polyEval_trim]

private structure Mat4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4

private def Mat4.get (A : Mat4) (i j : Fin 4) : PolyZ :=
  (match i.1 with
  | 0 => A.r0
  | 1 => A.r1
  | 2 => A.r2
  | _ => A.r3).get j

private def Mat4.ofFn (f : Fin 4 → Fin 4 → PolyZ) : Mat4 :=
  ⟨Vec4.ofFn (f 0), Vec4.ofFn (f 1), Vec4.ofFn (f 2), Vec4.ofFn (f 3)⟩

private lemma Mat4.get_ofFn (f : Fin 4 → Fin 4 → PolyZ) (i j : Fin 4) (x : ℚ) :
    polyEval ((Mat4.ofFn f).get i j) x = polyEval (f i j) x := by
  fin_cases i <;> simp [Mat4.get, Mat4.ofFn, Vec4.get_ofFn]

private def pMatMul (A B : Mat4) : Mat4 :=
  Mat4.ofFn fun i j ↦
    (List.finRange 4).foldl (fun acc r ↦ polyAdd acc (polyMul (A.get i r) (B.get r j))) []

private def pVecMat (v : Vec4) (A : Mat4) : Vec4 :=
  Vec4.ofFn fun j ↦
    (List.finRange 4).foldl (fun acc i ↦ polyAdd acc (polyMul (v.get i) (A.get i j))) []

private def pMatShift (A : Mat4) (s : ℤ) : Mat4 :=
  Mat4.ofFn fun i j ↦ polyShift (A.get i j) s

private def pVecShift (v : Vec4) (s : ℤ) : Vec4 :=
  Vec4.ofFn fun i ↦ polyShift (v.get i) s

private lemma polyEval_foldl_add (f : Fin 4 → PolyZ) (x : ℚ) :
    polyEval ((List.finRange 4).foldl (fun acc r ↦ polyAdd acc (f r)) []) x =
      ∑ r : Fin 4, polyEval (f r) x := by
  have hfr : List.finRange 4 = [0, 1, 2, 3] := rfl
  rw [hfr]
  simp only [List.foldl_cons, List.foldl_nil, polyEval_add, Fin.sum_univ_four]
  simp [polyEval]

private lemma polyEval_pMatMul (A B : Mat4) (i j : Fin 4) (x : ℚ) :
    polyEval ((pMatMul A B).get i j) x =
      ∑ r : Fin 4, polyEval (A.get i r) x * polyEval (B.get r j) x := by
  rw [pMatMul, Mat4.get_ofFn, polyEval_foldl_add]
  exact Finset.sum_congr rfl fun r _ ↦ polyEval_mul _ _ x

private lemma polyEval_pVecMat (v : Vec4) (A : Mat4) (j : Fin 4) (x : ℚ) :
    polyEval ((pVecMat v A).get j) x =
      ∑ i : Fin 4, polyEval (v.get i) x * polyEval (A.get i j) x := by
  rw [pVecMat, Vec4.get_ofFn, polyEval_foldl_add]
  exact Finset.sum_congr rfl fun i _ ↦ polyEval_mul _ _ x

/-! #### 4-Vector Step Relations for `(n, k)` -/

private def stateVec (n k : ℕ) (i : Fin 4) : ℚ :=
  match i.1 with
  | 0 => aTilde n k
  | 1 => aTilde n (k + 1)
  | 2 => aTilde n (k + 2)
  | _ => aTilde (n + 1) k

private def m1Den (n k : ℕ) : ℚ :=
  ((n : ℚ) + k + 1) * ((n : ℚ) + k + 2) * ((n : ℚ) - k + 2)

private def m2Den (n k : ℕ) : ℚ :=
  ((n : ℚ) + 1) ^ 2 * ((n : ℚ) + k + 1) * ((n : ℚ) + k + 2)

private def m1Num (n k : ℚ) (i j : Fin 4) : ℚ :=
  match i.1, j.1 with
  | 0, 3 => (n + k + 1) * (n + k + 2) * (n - k + 2)
  | 0, _ => 0
  | 1, 0 => (n + k + 2) * (n - k + 2) * (n + 1) ^ 2
  | 1, 1 => (n + k + 2) * (n - k + 2) * (n + 1) ^ 2
  | 1, 2 => 0
  | 1, _ => (n + k + 2) * (n - k + 2) * (k - n - 1)
  | 2, 0 => -(n - k + 2) * (n - k) * (n + 1) ^ 2
  | 2, 1 => (n - k + 2) * ((n + k + 1) * (n + 1) ^ 2 - (n - k) * (n + 1) ^ 2)
  | 2, 2 => (n - k + 2) * (n + k + 1) * (n + 1) ^ 2
  | 2, _ => -(n - k + 2) * (n - k) * (k - n - 1)
  | _, 0 => (n + k + 2) * (((n + 2) ^ 2 - (2 * n + 1) * (n + k + 2) + (n - k)) * (n + 1) ^ 2)
  | _, 1 => (n + k + 2) *
      ((n + 2) ^ 2 * (n + 1) ^ 2 - ((n + k + 1) * (n + 1) ^ 2 - (n - k) * (n + 1) ^ 2) +
        (n + k + 1) * (n + k + 2) * (n + 1) ^ 2 - (2 * n + 1) * (n + k + 2) * (n + 1) ^ 2)
  | _, 2 => -(n + k + 2) * (n + k + 1) * (n + 1) ^ 2
  | _, _ => (n + k + 2) *
      ((n + k + 1) * (n + 2) ^ 2 + ((n + 2) ^ 2 - (2 * n + 1) * (n + k + 2) + (n - k)) *
        (k - n - 1) - (n + k + 1) * (n + k + 2))

private def m2Num (n k : ℚ) (i j : Fin 4) : ℚ :=
  match i.1, j.1 with
  | 0, 1 => (n + 1) ^ 2 * (n + k + 1) * (n + k + 2)
  | 0, _ => 0
  | 1, 2 => (n + 1) ^ 2 * (n + k + 1) * (n + k + 2)
  | 1, _ => 0
  | 2, 0 => -(n + 1) ^ 2 *
      ((n - k - 1) * (n - k) - (n + k + 3) * (2 * n + 1) * (n - k) +
        (n + k + 3) * (n + k + 2) - (n + 2) ^ 2 * (n + k + 2 - (n - k)) +
        (n - k + 1) * (-(n - k) + (2 * n + 1) * (n + k + 2)))
  | 2, 1 => (n + 1) ^ 2 *
      ((n - k - 1) * (n + k + 1 - (n - k)) -
        (n + k + 3) * (2 * n + 1) * (n + k + 1 - (n - k)) -
        (n + k + 3) * (n + k + 2) +
        (n + 2) ^ 2 * (n + k + 2 + n + k + 1 - (n - k)) -
        (n - k + 1) * (n + k + 1 - (n - k) - (n + k + 1) * (n + k + 2) +
          (2 * n + 1) * (n + k + 2)))
  | 2, 2 => (n + k + 1) * (n + 1) ^ 2 *
      ((n - k - 1) + (n + k + 3) * (n + k + 2) - (n + k + 3) * (2 * n + 1) +
        (n + 2) ^ 2 - (n - k + 1) - (n + k + 2))
  | 2, _ => (k - n - 1) *
      (-(n - k - 1) * (n - k) + (n + k + 3) * (2 * n + 1) * (n - k) -
        (n + k + 3) * (n + k + 2) + (n + 2) ^ 2 * (n + k + 2 - (n - k)) -
        (n - k + 1) * (-(n - k) + (2 * n + 1) * (n + k + 2))) -
      (n - k + 1) * (n + k + 1) * (n + k + 2)
  | _, 0 => (n + 1) ^ 2 * (n + k + 2) * (n + 1) ^ 2
  | _, 1 => (n + 1) ^ 2 * (n + k + 2) * (n + 1) ^ 2
  | _, 2 => 0
  | _, _ => (n + 1) ^ 2 * (n + k + 2) * (k - n - 1)

private lemma stateVec_step_n {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (i : Fin 4) :
    m1Den n k * stateVec (n + 1) k i = ∑ j : Fin 4, m1Num n k i j * stateVec n k j := by
  have hr2_00 : rec2Q aTilde n k = 0 := rec2Q_aTilde_pos n hk
  have hr2_01 : rec2Q aTilde n (k + 1) = 0 := rec2Q_aTilde_pos n (by omega)
  have hr1_11 : rec1Q aTilde (n + 1) (k + 1) = 0 := rec1Q_aTilde (by omega) (by omega)
  have hr2_10 : rec2Q aTilde (n + 1) k = 0 := rec2Q_aTilde_pos (n + 1) hk
  simp only [rec1Q_def, rec2Q_def, Nat.add_sub_cancel] at hr2_00 hr2_01 hr1_11 hr2_10
  have hv0 : (0 : Fin 4).1 = 0 := rfl
  have hv1 : (1 : Fin 4).1 = 1 := rfl
  have hv2 : (2 : Fin 4).1 = 2 := rfl
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  fin_cases i <;>
    rw [Fin.sum_univ_four] <;>
    dsimp only [stateVec, m1Den, m1Num] <;>
    simp only [hv0, hv1, hv2, hv3]
  · ring
  · have h : ((n : ℚ) + k + 1) * aTilde (n + 1) (k + 1) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n k + aTilde n (k + 1)) -
          ((n : ℚ) - k + 1) * aTilde (n + 1) k := by linarith
    linear_combination (((n : ℚ) + k + 2) * ((n : ℚ) - k + 2)) * h
  · have h1 : ((n : ℚ) + k + 1) * aTilde (n + 1) (k + 1) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n k + aTilde n (k + 1)) -
          ((n : ℚ) - k + 1) * aTilde (n + 1) k := by linarith
    have h2 : ((n : ℚ) + k + 2) * aTilde (n + 1) (k + 2) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n (k + 1) + aTilde n (k + 2)) -
          ((n : ℚ) - k) * aTilde (n + 1) (k + 1) := by push_cast at hr2_01; linarith
    linear_combination -(((n : ℚ) - k + 2) * ((n : ℚ) - k)) * h1 +
      (((n : ℚ) - k + 2) * ((n : ℚ) + k + 1)) * h2
  · have h1 : ((n : ℚ) + k + 1) * aTilde (n + 1) (k + 1) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n k + aTilde n (k + 1)) -
          ((n : ℚ) - k + 1) * aTilde (n + 1) k := by linarith
    have h2 : ((n : ℚ) + k + 2) * aTilde (n + 1) (k + 2) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n (k + 1) + aTilde n (k + 2)) -
          ((n : ℚ) - k) * aTilde (n + 1) (k + 1) := by push_cast at hr2_01; linarith
    have h3 : aTilde (n + 2) (k + 1) =
        -((n : ℚ) + 1) ^ 2 * aTilde n (k + 1) + aTilde (n + 1) (k + 2) +
          (2 * (n : ℚ) + 1) * aTilde (n + 1) (k + 1) + aTilde (n + 1) k := by
      push_cast at hr1_11; linarith
    have h4 : ((n : ℚ) - k + 2) * aTilde (n + 2) k =
        ((n : ℚ) + 2) ^ 2 * (aTilde (n + 1) k + aTilde (n + 1) (k + 1)) -
          ((n : ℚ) + k + 2) * aTilde (n + 2) (k + 1) := by push_cast at hr2_10; linarith
    linear_combination (((n : ℚ) + k + 2) * (((n : ℚ) + 2) ^ 2 - (2 * (n : ℚ) + 1) *
        ((n : ℚ) + k + 2) + ((n : ℚ) - k))) * h1 -
      ((n : ℚ) + k + 2) * ((n : ℚ) + k + 1) * h2 -
      ((n : ℚ) + k + 1) * ((n : ℚ) + k + 2) ^ 2 * h3 +
      ((n : ℚ) + k + 1) * ((n : ℚ) + k + 2) * h4

private lemma stateVec_step_k {n k : ℕ} (hk : 1 ≤ k) (i : Fin 4) :
    m2Den n k * stateVec n (k + 1) i = ∑ j : Fin 4, m2Num n k i j * stateVec n k j := by
  have hr2_00 : rec2Q aTilde n k = 0 := rec2Q_aTilde_pos n hk
  have hr2_01 : rec2Q aTilde n (k + 1) = 0 := rec2Q_aTilde_pos n (by omega)
  have hr2_02 : rec2Q aTilde n (k + 2) = 0 := rec2Q_aTilde_pos n (by omega)
  have hr1_11 : rec1Q aTilde (n + 1) (k + 1) = 0 := rec1Q_aTilde (by omega) (by omega)
  have hr1_12 : rec1Q aTilde (n + 1) (k + 2) = 0 := rec1Q_aTilde (by omega) (by omega)
  have hr2_11 : rec2Q aTilde (n + 1) (k + 1) = 0 := rec2Q_aTilde_pos (n + 1) (by omega)
  simp only [rec1Q_def, rec2Q_def, Nat.add_sub_cancel,
    show k + 2 - 1 = k + 1 by omega] at hr2_00 hr2_01 hr2_02 hr1_11 hr1_12 hr2_11
  have hv0 : (0 : Fin 4).1 = 0 := rfl
  have hv1 : (1 : Fin 4).1 = 1 := rfl
  have hv2 : (2 : Fin 4).1 = 2 := rfl
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  fin_cases i <;>
    rw [Fin.sum_univ_four] <;>
    dsimp only [stateVec, m2Den, m2Num] <;>
    simp only [hv0, hv1, hv2, hv3]
  · ring
  · ring
  · rw [show (k + 1) + 2 = k + 3 by omega, show (k + 1) + 1 = k + 2 by omega]
    have h1 : ((n : ℚ) + k + 1) * aTilde (n + 1) (k + 1) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n k + aTilde n (k + 1)) -
          ((n : ℚ) - k + 1) * aTilde (n + 1) k := by linarith
    have h2 : ((n : ℚ) + k + 2) * aTilde (n + 1) (k + 2) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n (k + 1) + aTilde n (k + 2)) -
          ((n : ℚ) - k) * aTilde (n + 1) (k + 1) := by push_cast at hr2_01; linarith
    have h3 : aTilde (n + 2) (k + 1) =
        -((n : ℚ) + 1) ^ 2 * aTilde n (k + 1) + aTilde (n + 1) (k + 2) +
          (2 * (n : ℚ) + 1) * aTilde (n + 1) (k + 1) + aTilde (n + 1) k := by
      push_cast at hr1_11; linarith
    have h4 : ((n : ℚ) + k + 3) * aTilde (n + 1) (k + 3) =
        ((n : ℚ) + k + 3) * (((n : ℚ) + 1) ^ 2 * aTilde n (k + 2) -
          (2 * (n : ℚ) + 1) * aTilde (n + 1) (k + 2) - aTilde (n + 1) (k + 1)) +
        ((n : ℚ) + 2) ^ 2 * (aTilde (n + 1) (k + 1) + aTilde (n + 1) (k + 2)) -
        ((n : ℚ) - k + 1) * aTilde (n + 2) (k + 1) := by
      rw [show k + 1 + 1 = k + 2 by omega] at hr2_11
      rw [show k + 2 + 1 = k + 3 by omega] at hr1_12
      rw [show n + 1 + 1 = n + 2 from rfl] at hr1_12 hr2_11
      push_cast at hr1_12 hr2_11
      linear_combination -((n : ℚ) + k + 3) * hr1_12 - hr2_11
    have h5 : ((n : ℚ) + 1) ^ 2 * aTilde n (k + 3) =
        -((n : ℚ) + 1) ^ 2 * aTilde n (k + 2) + ((n : ℚ) - k - 1) * aTilde (n + 1) (k + 2) +
          ((n : ℚ) + k + 3) * aTilde (n + 1) (k + 3) := by
      rw [show k + 2 + 1 = k + 3 by omega] at hr2_02
      push_cast at hr2_02; linarith
    linear_combination (((n : ℚ) + k + 1) * ((n : ℚ) + k + 2)) * h5 +
      (((n : ℚ) + k + 1) * ((n : ℚ) + k + 2)) * h4 -
      (((n : ℚ) - k + 1) * ((n : ℚ) + k + 1) * ((n : ℚ) + k + 2)) * h3 +
      (((n : ℚ) + k + 1) * (((n : ℚ) - k - 1) - (n + k + 3) * (2 * n + 1) + (n + 2) ^ 2 -
        (n - k + 1))) * h2 +
      (-((n : ℚ) - k) * (((n : ℚ) - k - 1) - (n + k + 3) * (2 * n + 1) + (n + 2) ^ 2 -
        (n - k + 1)) - ((n : ℚ) + k + 2) * ((n + k + 3) - (n + 2) ^ 2 +
          (n - k + 1) * (2 * n + 1))) * h1
  · have h1 : ((n : ℚ) + k + 1) * aTilde (n + 1) (k + 1) =
        ((n : ℚ) + 1) ^ 2 * (aTilde n k + aTilde n (k + 1)) -
          ((n : ℚ) - k + 1) * aTilde (n + 1) k := by linarith
    linear_combination (((n : ℚ) + 1) ^ 2 * ((n : ℚ) + k + 2)) * h1

private def bNumEval (n k : ℚ) (j : Fin 4) : ℚ :=
  match j.1 with
  | 0 => (n + k + 1) * (2 * (n + 1)) - (2 * k + 1) * (n + 1) ^ 2
  | 1 => (n + k + 1) * (1 + k + n + 2 * n * k) - (2 * k + 1) * (n + 1) ^ 2
  | 2 => (n + k + 1) * (-(2 * n + 1))
  | _ => -(2 * k + 1) * (k - n - 1)

private lemma bTilde_eq_dot_stateVec {n k : ℕ} (hk : 1 ≤ k) :
    ((n : ℚ) + k + 1) * bTilde n k = ∑ j : Fin 4, bNumEval n k j * stateVec n k j := by
  have hr2 := rec2Q_aTilde_pos n hk
  rw [rec2Q_def] at hr2
  have h : ((n : ℚ) + k + 1) * aTilde (n + 1) (k + 1) =
      ((n : ℚ) + 1) ^ 2 * (aTilde n k + aTilde n (k + 1)) -
        ((n : ℚ) - k + 1) * aTilde (n + 1) k := by linarith
  have hv0 : (0 : Fin 4).1 = 0 := rfl
  have hv1 : (1 : Fin 4).1 = 1 := rfl
  have hv2 : (2 : Fin 4).1 = 2 := rfl
  have hv3 : (3 : Fin 4).1 = 3 := rfl
  rw [bTilde_def, Fin.sum_univ_four]
  dsimp only [bNumEval, stateVec]
  simp only [hv0, hv1, hv2, hv3]
  linear_combination -(2 * (k : ℚ) + 1) * h

/-! #### `PolyZ` Diagonal Transition and Conjecture 17 Coefficients -/

private def pSub (p q : PolyZ) : PolyZ := polyAdd p (polyNeg q)
private def pSq (p : PolyZ) : PolyZ := polyMul p p

private lemma polyEval_neg (p : PolyZ) (x : ℚ) : polyEval (polyNeg p) x = -polyEval p x := by
  induction p with
  | nil => simp [polyNeg, polyEval]
  | cons a p ih =>
    simp only [polyNeg, List.map_cons, polyEval, List.foldr_cons] at ih ⊢
    rw [ih]; push_cast; ring

private lemma polyEval_sub (p q : PolyZ) (x : ℚ) :
    polyEval (pSub p q) x = polyEval p x - polyEval q x := by
  rw [pSub, polyEval_add, polyEval_neg, sub_eq_add_neg]

private lemma polyEval_sq (p : PolyZ) (x : ℚ) : polyEval (pSq p) x = (polyEval p x) ^ 2 := by
  rw [pSq, polyEval_mul, sq]

private def pM1Den (nP kP : PolyZ) : PolyZ :=
  polyMul (polyAdd nP (polyAdd kP [1]))
    (polyMul (polyAdd nP (polyAdd kP [2])) (polyAdd (pSub nP kP) [2]))

private def pM2Den (nP kP : PolyZ) : PolyZ :=
  polyMul (pSq (polyAdd nP [1]))
    (polyMul (polyAdd nP (polyAdd kP [1])) (polyAdd nP (polyAdd kP [2])))

private def pM1Mat (nP kP : PolyZ) : Mat4 :=
  let nk1 := polyAdd nP (polyAdd kP [1])
  let nk2 := polyAdd nP (polyAdd kP [2])
  let nmk2 := polyAdd (pSub nP kP) [2]
  let nmk := pSub nP kP
  let n1sq := pSq (polyAdd nP [1])
  let n2sq := pSq (polyAdd nP [2])
  let twon1 := polyAdd (polyScale 2 nP) [1]
  let kn1 := pSub kP (polyAdd nP [1])
  let d := pM1Den nP kP
  Mat4.ofFn fun i j ↦ match i.1, j.1 with
  | 0, 3 => d
  | 0, _ => []
  | 1, 0 => polyMul (polyMul nk2 nmk2) n1sq
  | 1, 1 => polyMul (polyMul nk2 nmk2) n1sq
  | 1, 2 => []
  | 1, _ => polyMul (polyMul nk2 nmk2) kn1
  | 2, 0 => polyNeg (polyMul nmk2 (polyMul nmk n1sq))
  | 2, 1 => polyMul nmk2 (pSub (polyMul nk1 n1sq) (polyMul nmk n1sq))
  | 2, 2 => polyMul nmk2 (polyMul nk1 n1sq)
  | 2, _ => polyNeg (polyMul nmk2 (polyMul nmk kn1))
  | _, 0 => polyMul nk2 (polyMul (polyAdd (pSub n2sq (polyMul twon1 nk2)) nmk) n1sq)
  | _, 1 => polyMul nk2 (pSub (polyAdd (pSub (polyMul n2sq n1sq)
      (pSub (polyMul nk1 n1sq) (polyMul nmk n1sq))) (polyMul nk1 (polyMul nk2 n1sq)))
      (polyMul twon1 (polyMul nk2 n1sq)))
  | _, 2 => polyNeg (polyMul nk2 (polyMul nk1 n1sq))
  | _, _ => polyMul nk2 (pSub (polyAdd (polyMul nk1 n2sq)
      (polyMul (polyAdd (pSub n2sq (polyMul twon1 nk2)) nmk) kn1))
      (polyMul nk1 nk2))

private def pM2Mat (nP kP : PolyZ) : Mat4 :=
  let nk1 := polyAdd nP (polyAdd kP [1])
  let nk2 := polyAdd nP (polyAdd kP [2])
  let nk3 := polyAdd nP (polyAdd kP [3])
  let nmk := pSub nP kP
  let nmk1 := pSub nmk [1]
  let nmkp1 := polyAdd nmk [1]
  let n1sq := pSq (polyAdd nP [1])
  let n2sq := pSq (polyAdd nP [2])
  let twon1 := polyAdd (polyScale 2 nP) [1]
  let kn1 := pSub kP (polyAdd nP [1])
  let d := pM2Den nP kP
  Mat4.ofFn fun i j ↦ match i.1, j.1 with
  | 0, 1 => d
  | 0, _ => []
  | 1, 2 => d
  | 1, _ => []
  | 2, 0 => polyNeg (polyMul n1sq (polyAdd (pSub (polyAdd (pSub (polyMul nmk1 nmk)
      (polyMul (polyMul nk3 twon1) nmk)) (polyMul nk3 nk2))
      (polyMul n2sq (pSub nk2 nmk))) (polyMul nmkp1
      (polyAdd (polyNeg nmk) (polyMul twon1 nk2)))))
  | 2, 1 => polyMul n1sq (pSub (polyAdd (pSub (pSub (polyMul nmk1 (pSub nk1 nmk))
      (polyMul (polyMul nk3 twon1) (pSub nk1 nmk))) (polyMul nk3 nk2))
      (polyMul n2sq (pSub (polyAdd nk2 nk1) nmk)))
      (polyMul nmkp1 (polyAdd (pSub (pSub nk1 nmk) (polyMul nk1 nk2))
      (polyMul twon1 nk2))))
  | 2, 2 => polyMul nk1 (polyMul n1sq (pSub (pSub (polyAdd (pSub (polyAdd nmk1
      (polyMul nk3 nk2)) (polyMul nk3 twon1)) n2sq) nmkp1) nk2))
  | 2, _ => pSub (polyMul kn1 (pSub (polyAdd (pSub (polyAdd
      (polyNeg (polyMul nmk1 nmk)) (polyMul (polyMul nk3 twon1) nmk))
      (polyMul nk3 nk2)) (polyMul n2sq (pSub nk2 nmk)))
      (polyMul nmkp1 (polyAdd (polyNeg nmk) (polyMul twon1 nk2)))))
      (polyMul nmkp1 (polyMul nk1 nk2))
  | _, 0 => polyMul n1sq (polyMul nk2 n1sq)
  | _, 1 => polyMul n1sq (polyMul nk2 n1sq)
  | _, 2 => []
  | _, _ => polyMul n1sq (polyMul nk2 kn1)

private def pBVec (nP kP : PolyZ) : Vec4 :=
  let nk1 := polyAdd nP (polyAdd kP [1])
  let n1 := polyAdd nP [1]
  let n1sq := pSq n1
  let twok1 := polyAdd (polyScale 2 kP) [1]
  let twon1 := polyAdd (polyScale 2 nP) [1]
  let kn1 := pSub kP n1
  let c0 := polyScale 2 n1
  let c1 := polyAdd [1] (polyAdd kP (polyAdd nP (polyScale 2 (polyMul nP kP))))
  Vec4.ofFn fun j ↦ match j.1 with
  | 0 => pSub (polyMul nk1 c0) (polyMul twok1 n1sq)
  | 1 => pSub (polyMul nk1 c1) (polyMul twok1 n1sq)
  | 2 => polyMul nk1 (polyNeg twon1)
  | _ => polyNeg (polyMul twok1 kn1)

private lemma pM1Den_eval (r : ℕ) (m : ℕ) :
    polyEval (pM1Den [↑r, 2] [0, 1]) m = m1Den (2 * m + r) m := by
  simp only [pM1Den, polyEval_mul, polyEval_add, polyEval_sub]
  simp only [polyEval, List.foldr_cons, List.foldr_nil, m1Den]
  push_cast
  ring

private lemma pM2Den_eval (r : ℕ) (m : ℕ) :
    polyEval (pM2Den [↑r, 2] [0, 1]) m = m2Den (2 * m + r) m := by
  simp only [pM2Den, polyEval_mul, polyEval_sq, polyEval_add]
  simp only [polyEval, List.foldr_cons, List.foldr_nil, m2Den]
  push_cast
  ring

private lemma pM1Mat_eval (r : ℕ) (m : ℕ) (i j : Fin 4) :
    polyEval ((pM1Mat [↑r, 2] [0, 1]).get i j) m = m1Num (2 * m + r) m i j := by
  rw [pM1Mat, Mat4.get_ofFn]
  fin_cases i <;> fin_cases j <;>
    dsimp only [pM1Den, m1Num] <;>
    simp only [polyEval_mul, polyEval_neg, polyEval_add, polyEval_sub,
      polyEval_scale, polyEval_sq] <;>
    simp only [polyEval, List.foldr_cons, List.foldr_nil] <;>
    · push_cast; ring

private lemma pM2Mat_eval (r : ℕ) (m : ℕ) (i j : Fin 4) :
    polyEval ((pM2Mat [↑r, 2] [0, 1]).get i j) m = m2Num (2 * m + r) m i j := by
  rw [pM2Mat, Mat4.get_ofFn]
  fin_cases i <;> fin_cases j <;>
    dsimp only [pM2Den, m2Num] <;>
    simp only [polyEval_mul, polyEval_neg, polyEval_add, polyEval_sub,
      polyEval_scale, polyEval_sq] <;>
    simp only [polyEval, List.foldr_cons, List.foldr_nil] <;>
    · push_cast; ring

private lemma pBVec_eval (m : ℕ) (j : Fin 4) :
    polyEval ((pBVec [0, 2] [0, 1]).get j) m = bNumEval (2 * m) m j := by
  rw [pBVec, Vec4.get_ofFn]
  fin_cases j <;>
    dsimp only [bNumEval] <;>
    simp only [polyEval_mul, polyEval_neg, polyEval_add, polyEval_sub,
      polyEval_scale, polyEval_sq] <;>
    simp only [polyEval, List.foldr_cons, List.foldr_nil] <;>
    · push_cast; ring

private def pStepS : Mat4 :=
  pMatMul (pM2Mat [2, 2] [0, 1]) (pMatMul (pM1Mat [1, 2] [0, 1]) (pM1Mat [0, 2] [0, 1]))

private def pStepDS : PolyZ :=
  polyTrim (polyMul (pM2Den [2, 2] [0, 1])
    (polyMul (pM1Den [1, 2] [0, 1]) (pM1Den [0, 2] [0, 1])))

private lemma pStepDS_eval (m : ℕ) :
    polyEval pStepDS m = m2Den (2 * m + 2) m * (m1Den (2 * m + 1) m * m1Den (2 * m) m) := by
  have hd2 : polyEval (pM2Den [2, 2] [0, 1]) m = m2Den (2 * m + 2) m := pM2Den_eval 2 m
  have hd1 : polyEval (pM1Den [1, 2] [0, 1]) m = m1Den (2 * m + 1) m := pM1Den_eval 1 m
  have hd0 : polyEval (pM1Den [0, 2] [0, 1]) m = m1Den (2 * m) m := by
    simpa using pM1Den_eval 0 m
  rw [pStepDS, polyEval_trim, polyEval_mul, polyEval_mul, hd2, hd1, hd0]

private lemma pStepDS_ne_zero {m : ℕ} (hm : 1 ≤ m) : polyEval pStepDS m ≠ 0 := by
  rw [pStepDS_eval, m2Den, m1Den, m1Den]
  have h1 : (0 : ℚ) < (2 * m + 2 : ℕ) - (m : ℚ) + 2 := by
    have : m ≤ 2 * m + 2 := by omega
    have : (m : ℚ) ≤ (2 * m + 2 : ℕ) := by exact_mod_cast this
    linarith
  have h2 : (0 : ℚ) < (2 * m + 1 : ℕ) - (m : ℚ) + 2 := by
    have : m ≤ 2 * m + 1 := by omega
    have : (m : ℚ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast this
    linarith
  have h3 : (0 : ℚ) < (2 * m : ℕ) - (m : ℚ) + 2 := by
    have : m ≤ 2 * m := by omega
    have : (m : ℚ) ≤ (2 * m : ℕ) := by exact_mod_cast this
    linarith
  positivity

private lemma stateVec_step_diag {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) :
    polyEval pStepDS m * stateVec (2 * (m + 1)) (m + 1) i =
      ∑ j : Fin 4, polyEval (pStepS.get i j) m * stateVec (2 * m) m j := by
  have h2 : ∀ a b, polyEval ((pM2Mat [2, 2] [0, 1]).get a b) m = m2Num (2 * m + 2) m a b :=
    pM2Mat_eval 2 m
  have h1 : ∀ a b, polyEval ((pM1Mat [1, 2] [0, 1]).get a b) m = m1Num (2 * m + 1) m a b :=
    pM1Mat_eval 1 m
  have h0 : ∀ a b, polyEval ((pM1Mat [0, 2] [0, 1]).get a b) m = m1Num (2 * m) m a b :=
    fun a b ↦ by simpa using pM1Mat_eval 0 m a b
  have hk_step : m2Den (2 * m + 2) m * stateVec (2 * m + 2) (m + 1) i =
      ∑ r : Fin 4, m2Num (2 * m + 2) m i r * stateVec (2 * m + 2) m r := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      stateVec_step_k (n := 2 * m + 2) (k := m) hm i
  have hn2_step : ∀ r, m1Den (2 * m + 1) m * stateVec (2 * m + 1 + 1) m r =
      ∑ s : Fin 4, m1Num (2 * m + 1) m r s * stateVec (2 * m + 1) m s := by
    intro r
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
      stateVec_step_n (n := 2 * m + 1) (k := m) (by omega) hm r
  have hn1_step : ∀ s, m1Den (2 * m) m * stateVec (2 * m + 1) m s =
      ∑ j : Fin 4, m1Num (2 * m) m s j * stateVec (2 * m) m j := by
    intro s
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      stateVec_step_n (n := 2 * m) (k := m) (by omega) hm s
  rw [show 2 * (m + 1) = 2 * m + 2 by omega, pStepDS_eval, pStepS]
  simp_rw [polyEval_pMatMul, h2, h1, h0]
  calc
    m2Den (2 * m + 2) m * (m1Den (2 * m + 1) m * m1Den (2 * m) m) *
        stateVec (2 * m + 2) (m + 1) i
      = m1Den (2 * m + 1) m * m1Den (2 * m) m *
          (m2Den (2 * m + 2) m * stateVec (2 * m + 2) (m + 1) i) := by ring
    _ = m1Den (2 * m + 1) m * m1Den (2 * m) m *
          ∑ r : Fin 4, m2Num (2 * m + 2) m i r * stateVec (2 * m + 2) m r := by
        rw [hk_step]
    _ = ∑ r : Fin 4, m2Num (2 * m + 2) m i r *
          (m1Den (2 * m) m * (m1Den (2 * m + 1) m * stateVec (2 * m + 1 + 1) m r)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    _ = ∑ r : Fin 4, m2Num (2 * m + 2) m i r *
          (m1Den (2 * m) m * ∑ s : Fin 4, m1Num (2 * m + 1) m r s * stateVec (2 * m + 1) m s) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hn2_step r]
    _ = ∑ r : Fin 4, m2Num (2 * m + 2) m i r *
          ∑ s : Fin 4, m1Num (2 * m + 1) m r s *
            (m1Den (2 * m) m * stateVec (2 * m + 1) m s) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_; ring
    _ = ∑ r : Fin 4, m2Num (2 * m + 2) m i r *
          ∑ s : Fin 4, m1Num (2 * m + 1) m r s *
            ∑ j : Fin 4, m1Num (2 * m) m s j * stateVec (2 * m) m j := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hn1_step s]
    _ = ∑ j : Fin 4, (∑ r : Fin 4, m2Num (2 * m + 2) m i r *
          ∑ s : Fin 4, m1Num (2 * m + 1) m r s * m1Num (2 * m) m s j) * stateVec (2 * m) m j := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        conv_lhs => enter [2, r]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ by ring

private def pMatId : Mat4 := Mat4.ofFn fun i j ↦ if i = j then [1] else []

private def diagIterMat : ℕ → Mat4
  | 0 => pMatId
  | j + 1 => pMatMul (pMatShift pStepS j) (diagIterMat j)

private def diagIterDen : ℕ → PolyZ
  | 0 => [1]
  | j + 1 => polyTrim (polyMul (polyShift pStepDS j) (diagIterDen j))

private lemma diagIterMat_spec (j : ℕ) {m : ℕ} (hm : 1 ≤ m) (i : Fin 4) :
    polyEval (diagIterDen j) m * stateVec (2 * (m + j)) (m + j) i =
      ∑ c : Fin 4, polyEval ((diagIterMat j).get i c) m * stateVec (2 * m) m c := by
  induction j generalizing i with
  | zero =>
    rw [diagIterDen, diagIterMat, pMatId, Nat.add_zero]
    simp_rw [Mat4.get_ofFn]
    rw [Finset.sum_eq_single i]
    · simp [polyEval]
    · intro c _ hci; simp [hci.symm, polyEval]
    · intro h; exact absurd (Finset.mem_univ i) h
  | succ j ih =>
    rw [diagIterDen, polyEval_trim, diagIterMat, polyEval_mul, polyEval_shift]
    simp_rw [polyEval_pMatMul, pMatShift, Mat4.get_ofFn, polyEval_shift]
    have hstep := stateVec_step_diag (m := m + j) (by omega) i
    have hm_cast : ((m + j : ℕ) : ℚ) = (m : ℚ) + (j : ℤ) := by push_cast; ring
    rw [show m + (j + 1) = (m + j) + 1 by omega]
    calc
      polyEval pStepDS ((m : ℚ) + (j : ℤ)) * polyEval (diagIterDen j) m *
          stateVec (2 * (m + j + 1)) (m + j + 1) i
        = polyEval (diagIterDen j) m *
            (polyEval pStepDS (m + j : ℕ) * stateVec (2 * ((m + j) + 1)) ((m + j) + 1) i) := by
          rw [hm_cast]; ring
      _ = polyEval (diagIterDen j) m *
            ∑ r : Fin 4, polyEval (pStepS.get i r) ((m : ℚ) + (j : ℤ)) *
              stateVec (2 * (m + j)) (m + j) r := by rw [hstep, hm_cast]
      _ = ∑ r : Fin 4, polyEval (pStepS.get i r) ((m : ℚ) + (j : ℤ)) *
            (polyEval (diagIterDen j) m * stateVec (2 * (m + j)) (m + j) r) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
      _ = ∑ r : Fin 4, polyEval (pStepS.get i r) ((m : ℚ) + (j : ℤ)) *
            ∑ c : Fin 4, polyEval ((diagIterMat j).get r c) m * stateVec (2 * m) m c := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [ih r]
      _ = ∑ c : Fin 4, (∑ r : Fin 4,
            polyEval (pStepS.get i r) ((m : ℚ) + (j : ℤ)) *
              polyEval ((diagIterMat j).get r c) m) *
            stateVec (2 * m) m c := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          ring

private def d11DiagPoly (j : ℕ) : PolyZ := polyShift [1, 3] j

private def tailDSPoly : Fin 5 → PolyZ
  | 0 => polyTrim (polyMul (polyShift pStepDS 3) (polyMul (polyShift pStepDS 2)
      (polyMul (polyShift pStepDS 1) (polyShift pStepDS 0))))
  | 1 => polyTrim (polyMul (polyShift pStepDS 3)
      (polyMul (polyShift pStepDS 2) (polyShift pStepDS 1)))
  | 2 => polyTrim (polyMul (polyShift pStepDS 3) (polyShift pStepDS 2))
  | 3 => polyShift pStepDS 3
  | 4 => [1]

private def rowScaledPoly (j : Fin 5) : Vec4 :=
  let bShifted := pVecShift (pBVec [0, 2] [0, 1]) j.1
  let vec := pVecMat bShifted (diagIterMat j.1)
  let tailDS := tailDSPoly j
  let otherD11 : PolyZ :=
    polyTrim ((List.finRange 5).foldl
      (fun acc i ↦ if i = j then acc else polyMul acc (d11DiagPoly i.1)) [1])
  let mult := polyTrim (polyMul tailDS otherD11)
  Vec4.ofFn fun c ↦ polyMul mult (vec.get c)

private def totDenPoly : PolyZ :=
  polyMul (diagIterDen 4)
    ((List.finRange 5).foldl (fun acc i ↦ polyMul acc (d11DiagPoly i.1)) [1])

private lemma diagIterDen_four_eq_prod (j : Fin 5) (x : ℚ) :
    polyEval (diagIterDen 4) x =
      polyEval (tailDSPoly j) x * polyEval (diagIterDen j.1) x := by
  fin_cases j <;>
    simp only [tailDSPoly, diagIterDen, polyEval_trim, polyEval_mul] <;>
    · simp only [polyEval, List.foldr_cons, List.foldr_nil]
      push_cast
      ring

private lemma foldl_d11DiagPoly_eq_mul (j : Fin 5) (x : ℚ) :
    polyEval ((List.finRange 5).foldl (fun acc i ↦ polyMul acc (d11DiagPoly i.1)) [1]) x =
      polyEval (d11DiagPoly j.1) x *
        polyEval ((List.finRange 5).foldl
          (fun acc i ↦ if i = j then acc else polyMul acc (d11DiagPoly i.1)) [1]) x := by
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
  rw [hfr]
  fin_cases j <;>
    simp only [List.foldl_cons, List.foldl_nil] <;>
    norm_num <;>
    simp only [polyEval_mul] <;>
    ring

private lemma totDenPoly_ne_zero {m : ℕ} (hm : 1 ≤ m) : polyEval totDenPoly m ≠ 0 := by
  have hds (t : ℤ) (ht : 0 ≤ t) : polyEval (polyShift pStepDS t) m ≠ 0 := by
    rw [polyEval_shift]
    have h := pStepDS_ne_zero (m := m + t.toNat) (by omega)
    have ht' : (t.toNat : ℚ) = (t : ℚ) := by exact_mod_cast Int.toNat_of_nonneg ht
    have hcast : ((m + t.toNat : ℕ) : ℚ) = (m : ℚ) + (t : ℚ) := by rw [Nat.cast_add, ht']
    rwa [hcast] at h
  have hd11 (i : ℕ) : polyEval (d11DiagPoly i) m ≠ 0 := by
    rw [d11DiagPoly, polyEval_shift, polyEval, List.foldr_cons, List.foldr_cons, List.foldr_nil]
    positivity
  have h1 : polyEval [1] m ≠ 0 := by simp [polyEval]
  have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
  rw [totDenPoly, hfr, polyEval_mul]
  apply mul_ne_zero
  · simp only [diagIterDen, polyEval_trim, polyEval_mul]
    exact mul_ne_zero (hds 3 (by omega)) (mul_ne_zero (hds 2 (by omega))
      (mul_ne_zero (hds 1 (by omega)) (mul_ne_zero (hds 0 (by omega)) h1)))
  · simp only [List.foldl_cons, List.foldl_nil, polyEval_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 (hd11 0))
      (hd11 1)) (hd11 2)) (hd11 3)) (hd11 4)

private lemma rowScaledPoly_spec (j : Fin 5) {m : ℕ} (hm : 1 ≤ m) :
    polyEval totDenPoly m * bTilde (2 * (m + j.1)) (m + j.1) =
      ∑ c : Fin 4, polyEval ((rowScaledPoly j).get c) m * stateVec (2 * m) m c := by
  have hb := bTilde_eq_dot_stateVec (n := 2 * (m + j.1)) (k := m + j.1) (by omega)
  have hd11 : ((2 * (m + j.1) : ℕ) : ℚ) + (m + j.1 : ℕ) + 1 =
      polyEval (d11DiagPoly j.1) m := by
    rw [d11DiagPoly, polyEval_shift, polyEval, List.foldr_cons, List.foldr_cons, List.foldr_nil]
    push_cast; ring
  have hbEval (r : Fin 4) :
      bNumEval (2 * (m + j.1) : ℕ) (m + j.1 : ℕ) r =
        polyEval ((pVecShift (pBVec [0, 2] [0, 1]) j.1).get r) m := by
    rw [pVecShift, Vec4.get_ofFn, polyEval_shift]
    rw [show (m : ℚ) + ((j.1 : ℕ) : ℤ) = ((m + j.1 : ℕ) : ℚ) by push_cast; rfl,
      pBVec_eval (m + j.1) r]
    congr 1; push_cast; ring
  rw [hd11] at hb
  rw [totDenPoly, polyEval_mul, diagIterDen_four_eq_prod j, foldl_d11DiagPoly_eq_mul j]
  set tail := polyEval (tailDSPoly j) m
  set other := polyEval ((List.finRange 5).foldl
    (fun acc i ↦ if i = j then acc else polyMul acc (d11DiagPoly i.1)) [1]) m
  calc
    (tail * polyEval (diagIterDen j.1) m) * (polyEval (d11DiagPoly j.1) m * other) *
        bTilde (2 * (m + j.1)) (m + j.1)
      = (tail * other) * (polyEval (diagIterDen j.1) m *
          (polyEval (d11DiagPoly j.1) m * bTilde (2 * (m + j.1)) (m + j.1))) := by ring
    _ = (tail * other) * (polyEval (diagIterDen j.1) m *
          ∑ r : Fin 4, polyEval ((pVecShift (pBVec [0, 2] [0, 1]) j.1).get r) m *
            stateVec (2 * (m + j.1)) (m + j.1) r) := by
        rw [hb]; congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [hbEval r]
    _ = (tail * other) * ∑ r : Fin 4,
          polyEval ((pVecShift (pBVec [0, 2] [0, 1]) j.1).get r) m *
            (polyEval (diagIterDen j.1) m * stateVec (2 * (m + j.1)) (m + j.1) r) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    _ = (tail * other) * ∑ r : Fin 4,
          polyEval ((pVecShift (pBVec [0, 2] [0, 1]) j.1).get r) m *
            ∑ c : Fin 4, polyEval ((diagIterMat j.1).get r c) m * stateVec (2 * m) m c := by
        congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [diagIterMat_spec j.1 hm r]
    _ = ∑ c : Fin 4,
          (tail * other * polyEval ((pVecMat (pVecShift (pBVec [0, 2] [0, 1]) j.1)
            (diagIterMat j.1)).get c) m) * stateVec (2 * m) m c := by
        simp_rw [polyEval_pVecMat, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
        ring
    _ = ∑ c : Fin 4, polyEval ((rowScaledPoly j).get c) m * stateVec (2 * m) m c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [rowScaledPoly, Vec4.get_ofFn, polyEval_mul, polyEval_trim, polyEval_mul, polyEval_trim]

private def conj17List : Fin 5 → PolyZ
  | 0 => [94998528000, 1463684198400, 10293302100480, 44053232273920, 129065105827712,
      275971184318976, 448149882466496, 567515326534144, 570677114273600, 461330891824128,
      302196850871360, 161099262705152, 69962924768064, 24696634639360, 7044835693312,
      1607526882304, 288808008704, 39877844992, 4076081152, 289914880, 12779520, 262144]
  | 1 => [239459328000, 851205715200, -2099910113280, -20586079186752, -65194277144320,
      -125450305626848, -169071055038224, -169944390391856, -131878942584240, -80646042536528,
      -39333747617456, -15394386577552, -4840529161808, -1218638399056, -243590345536,
      -38100385152, -4556681984, -401745152, -24570880, -929792, -16384]
  | 2 => [-75140208000, -369006456000, -522524456960, 665124205264, 3819315829640,
      7398938790792, 8912326817932, 7586276752416, 4813195967836, 2338765850568,
      882548274548, 260014605984, 59702792428, 10587567456, 1423927920, 140657088, 9642752,
      410624, 8192]
  | 3 => [2600484000, 12720199680, 21624996480, 1557439740, -55345804604, -110095871882,
      -120008214078, -87532009076, -45641586148, -17495132870, -4977166762, -1047437752,
      -160521192, -17355888, -1249600, -53504, -1024]
  | 4 => [-15264000, -72946080, -124878744, -31431384, 219507006, 417533082, 402006033,
      246409440, 102460062, 29351094, 5712687, 721140, 53136, 1728]

private lemma conj17_poly_identity (c : Fin 4) :
    polyTrim ((List.finRange 5).foldl
      (fun acc j ↦ polyAdd acc (polyMul (conj17List j) ((rowScaledPoly j).get c))) []) = [] := by
  fin_cases c <;> decide +kernel

/-- The five univariate rational polynomials `C₀, …, C₄ ∈ ℚ[X]` (of degrees 21, 20, 18, 16, 13)
defining the primitive order-4 polynomial recurrence for the diagonal cumulative sequence
$b_{2n, n}$. -/
noncomputable def conjecture17Poly (j : Fin 5) : Polynomial ℚ :=
  List.foldr (fun (a : ℤ) (acc : Polynomial ℚ) ↦ Polynomial.C (a : ℚ) + Polynomial.X * acc)
    0 (conj17List j)

private lemma conjecture17Poly_eval (j : Fin 5) (x : ℚ) :
    (conjecture17Poly j).eval x = polyEval (conj17List j) x := by
  rw [conjecture17Poly]
  induction (conj17List j) with
  | nil => simp [polyEval]
  | cons a t ih =>
    simp only [List.foldr_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at ih ⊢
    rw [ih]
    rfl

/-- The leading polynomial `conjecture17Poly 4` is nonzero. -/
theorem conjecture17Poly_last_ne_zero : conjecture17Poly (Fin.last 4) ≠ 0 := by
  intro h
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Fin.last, conjecture17Poly_eval, Polynomial.eval_zero] at h0
  simp only [conj17List, polyEval, List.foldr_cons, List.foldr_nil] at h0
  norm_num at h0

private lemma lisGeCount_small_diag :
    lisGeCount 0 0 = 1 ∧ lisGeCount 2 1 = 2 ∧ lisGeCount 4 2 = 23 ∧
      lisGeCount 6 3 = 588 ∧ lisGeCount 8 4 = 24553 := by
  have ha0 : ∀ {n k}, n < k → aTilde n k = 0 := fun h ↦ aTilde_eq_zero_of_lt h
  have had : ∀ {n}, 1 ≤ n → aTilde n n = 1 := fun {n} hn ↦ by
    rw [aTilde_eq_lisCount (by omega), show (n : ℤ) = (n : ℕ) from rfl, lisCount_diag hn]
    norm_num
  have has : ∀ {n}, 1 ≤ n → aTilde (n + 1) n = (n : ℚ) ^ 2 := fun {n} hn ↦ by
    rw [aTilde_eq_lisCount (by omega), show (n : ℤ) = (n : ℕ) from rfl, lisCount_subdiag hn]
    push_cast; ring
  have ha42 : aTilde 4 2 = 13 := by
    rw [aTilde_eq_lisCount (by omega), show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl, lisCount_four_two]
    norm_num
  have ha53 : aTilde 5 3 = 61 := by
    rw [aTilde_eq_lisCount (by omega), show ((3 : ℕ) : ℤ) = (3 : ℤ) from rfl, lisCount_five_three]
    norm_num
  have ha21 : aTilde 2 1 = 1 := by rw [has (n := 1) le_rfl]; norm_num
  have ha32 : aTilde 3 2 = 4 := by rw [has (n := 2) (by omega)]; norm_num
  have ha43 : aTilde 4 3 = 9 := by rw [has (n := 3) (by omega)]; norm_num
  have ha54 : aTilde 5 4 = 16 := by rw [has (n := 4) (by omega)]; norm_num
  have ha65 : aTilde 6 5 = 25 := by rw [has (n := 5) (by omega)]; norm_num
  have ha76 : aTilde 7 6 = 36 := by rw [has (n := 6) (by omega)]; norm_num
  have ha64 : aTilde 6 4 = 181 := by
    have h := rec1Q_aTilde (n := 5) (k := 4) (by omega) (by omega)
    rw [rec1Q_def, had (n := 4) (by omega), had (n := 5) (by omega), ha54, ha53] at h
    norm_num at h; linarith
  have ha63 : aTilde 6 3 = 381 := by
    have h := rec2Q_aTilde_pos 5 (k := 3) (by omega)
    rw [rec2Q_def, ha53, ha54, ha64] at h
    norm_num at h; linarith
  have ha74 : aTilde 7 4 = 1821 := by
    have h := rec1Q_aTilde (n := 6) (k := 4) (by omega) (by omega)
    rw [rec1Q_def, ha54, ha65, ha64, ha63] at h
    norm_num at h; linarith
  have ha75 : aTilde 7 5 = 421 := by
    have h := rec1Q_aTilde (n := 6) (k := 5) (by omega) (by omega)
    rw [rec1Q_def, had (n := 5) (by omega), had (n := 6) (by omega), ha65, ha64] at h
    norm_num at h; linarith
  have ha86 : aTilde 8 6 = 841 := by
    have h := rec1Q_aTilde (n := 7) (k := 6) (by omega) (by omega)
    rw [rec1Q_def, had (n := 6) (by omega), had (n := 7) (by omega), ha76, ha75] at h
    norm_num at h; linarith
  have ha85 : aTilde 8 5 = 6105 := by
    have h := rec1Q_aTilde (n := 7) (k := 5) (by omega) (by omega)
    rw [rec1Q_def, ha65, ha76, ha75, ha74] at h
    norm_num at h; linarith
  have ha84 : aTilde 8 4 = 17557 := by
    have h := rec2Q_aTilde_pos 7 (k := 4) (by omega)
    rw [rec2Q_def, ha74, ha75, ha85] at h
    norm_num at h; linarith
  have ha95 : aTilde 9 5 = 83029 := by
    have h := rec1Q_aTilde (n := 8) (k := 5) (by omega) (by omega)
    rw [rec1Q_def, ha75, ha86, ha85, ha84] at h
    norm_num at h; linarith
  have hb21 : (lisGeCount 2 1 : ℚ) = 2 := by
    rw [← bTilde_eq_lisGeCount (by omega) (by omega), bTilde_def, ha21,
      had (n := 2) (by omega), ha0 (by omega : 2 < 3), ha32]
    norm_num
  have hb42 : (lisGeCount 4 2 : ℚ) = 23 := by
    rw [← bTilde_eq_lisGeCount (by omega) (by omega), bTilde_def, ha42, ha43,
      had (n := 4) (by omega), ha53]
    norm_num
  have hb63 : (lisGeCount 6 3 : ℚ) = 588 := by
    rw [← bTilde_eq_lisGeCount (by omega) (by omega), bTilde_def, ha63, ha64, ha65, ha74]
    norm_num
  have hb84 : (lisGeCount 8 4 : ℚ) = 24553 := by
    rw [← bTilde_eq_lisGeCount (by omega) (by omega), bTilde_def, ha84, ha85, ha86, ha95]
    norm_num
  exact ⟨lisGeCount_zero_zero, by exact_mod_cast hb21, by exact_mod_cast hb42,
    by exact_mod_cast hb63, by exact_mod_cast hb84⟩

/-- **Order-4 polynomial recurrence for the diagonal cumulative sequence $b_{2n, n}$**:
for every $n \ge 0$, $\sum_{j=0}^4 C_j(n) b_{2(n+j), n+j} = 0$, where `C_j = conjecture17Poly j`. -/
theorem lisGeCount_diag_conjecture17 (n : ℕ) :
    ∑ j : Fin 5, (conjecture17Poly j).eval (n : ℚ) *
      (lisGeCount (2 * (n + j)) (n + j) : ℚ) = 0 := by
  simp_rw [conjecture17Poly_eval]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h0, h1, h2, h3, h4⟩ := lisGeCount_small_diag
    rw [Fin.sum_univ_five]
    have hv0 : (0 : Fin 5).1 = 0 := rfl
    have hv1 : (1 : Fin 5).1 = 1 := rfl
    have hv2 : (2 : Fin 5).1 = 2 := rfl
    have hv3 : (3 : Fin 5).1 = 3 := rfl
    have hv4 : (4 : Fin 5).1 = 4 := rfl
    rw [hv0, hv1, hv2, hv3, hv4]
    simp only [Nat.cast_zero, zero_add, Nat.reduceMul, h0, h1, h2, h3, h4,
      conj17List, polyEval, List.foldr_cons, List.foldr_nil]
    norm_num
  · have hb (j : Fin 5) : (lisGeCount (2 * (n + j)) (n + j) : ℚ) = bTilde (2 * (n + j)) (n + j) :=
      (bTilde_eq_lisGeCount (by omega) (by omega)).symm
    simp_rw [hb]
    have hden : polyEval totDenPoly n ≠ 0 := totDenPoly_ne_zero hn
    refine mul_left_cancel₀ hden ?_
    rw [mul_zero, Finset.mul_sum]
    have hsum :
        (∑ j : Fin 5, polyEval totDenPoly n *
            (polyEval (conj17List j) n * bTilde (2 * (n + j)) (n + j))) =
          ∑ c : Fin 4, polyEval ((List.finRange 5).foldl
            (fun acc j ↦ polyAdd acc (polyMul (conj17List j) ((rowScaledPoly j).get c))) []) n *
            stateVec (2 * n) n c := by
      have hterm (j : Fin 5) :
          polyEval totDenPoly n * (polyEval (conj17List j) n * bTilde (2 * (n + j)) (n + j)) =
            ∑ c : Fin 4, polyEval (conj17List j) n * polyEval ((rowScaledPoly j).get c) n *
              stateVec (2 * n) n c := by
        rw [show polyEval totDenPoly n * (polyEval (conj17List j) n *
            bTilde (2 * (n + j)) (n + j)) = polyEval (conj17List j) n *
            (polyEval totDenPoly n * bTilde (2 * (n + j)) (n + j)) by ring,
          rowScaledPoly_spec j hn, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      have hfr : List.finRange 5 = [0, 1, 2, 3, 4] := rfl
      rw [hfr]
      simp only [List.foldl_cons, List.foldl_nil, Fin.sum_univ_five, polyEval_add, polyEval_mul]
      simp only [polyEval, List.foldr_nil]
      ring
    rw [hsum]
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [polyEval_eq_zero_of_trim _ (conj17_poly_identity c), zero_mul]

/-- The diagonal generating series $\sum_{n \ge 0} b_{2n, n} x^n$ is D-finite
(`PowerSeries.IsDFinite`) over $\mathbb{Q}$. -/
theorem isDFinite_lisGeCount_diag :
    PowerSeries.IsDFinite ℚ (PowerSeries.mk fun n ↦ (lisGeCount (2 * n) n : ℚ)) := by
  refine PowerSeries.isDFinite_iff_pRecursive.mpr
    ⟨4, conjecture17Poly, conjecture17Poly_last_ne_zero, fun n ↦ ?_⟩
  simp only [PowerSeries.coeff_mk, smul_eq_mul]
  simpa only [Nat.mul_add] using lisGeCount_diag_conjecture17 n

end Papers.arxiv_2609_02220.PermLIS
