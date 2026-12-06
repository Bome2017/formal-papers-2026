/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.StepEnsemble

/-!
# Sound Log-Depth Verifier for Discrete Step-Function WT-Triple Ensembles

Tree-structured sparse-zero and constant-midblock vector verifier `NatVec` checking rational
discrete step-function matrix witnesses `(p, G, HL, HR)` with denominators `(Dp, Dg, Dh)`,
together with soundness theorems reducing header and gridpoint-chunk checks to
`IsStrongWTTriple (υ : ℝ) ((numA : ℝ) / denA) ((numB : ℝ) / denB)`.

## Main declarations

* `Papers.arxiv_2610_36207.NatVec`: tree-structured natural-number vector representation with
  `O(1)` zero blocks, constant middle blocks, and logarithmic-depth `drop`/`dot`.
* `Papers.arxiv_2610_36207.checkStrongWTHeader`,
  `Papers.arxiv_2610_36207.checkSlideTreeVec`: computable boolean verifiers for ensemble
  normalization, $L^2$ bounds, and gridpoint convolution inequalities.
* `Papers.arxiv_2610_36207.natVec_range_of_header`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_of_natVec_checks`: soundness theorems yielding
  `IsStrongWTTriple (υ : ℝ) ((numA : ℝ) / denA) ((numB : ℝ) / denB)`.

## Source correspondence

Supports Section 6 (Eq. (22)--Eq. (27))
and Appendix Claims 5 and 6 of
`main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

/-- Tree-structured natural-number vector with `O(1)` zero blocks, constant blocks, short list
chunks, and length-cached concatenation nodes. -/
inductive NatVec : Type
  | zero : ℕ → NatVec
  | const : ℕ → ℕ → NatVec
  | chunk : ℕ → List ℕ → NatVec
  | join : ℕ → NatVec → NatVec → NatVec

/-- Cached length of a `NatVec`. -/
@[expose, nolint defsWithUnderscore]
def NatVec.len : NatVec → ℕ
  | zero n => n
  | const n _ => n
  | chunk n _ => n
  | join n _ _ => n

/-- Sum of entries of a short list. -/
@[expose, nolint defsWithUnderscore]
def NatVec.sumList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + sumList xs

/-- Sum of squares of a short list. -/
@[expose, nolint defsWithUnderscore]
def NatVec.sumSqList : List ℕ → ℕ
  | [] => 0
  | x :: xs => x * x + sumSqList xs

/-- Prefix sum of the first `n` entries of a short list. -/
@[expose, nolint defsWithUnderscore]
def NatVec.sumTake : List ℕ → ℕ → ℕ
  | [], _ => 0
  | _, 0 => 0
  | x :: xs, n + 1 => x + sumTake xs n

/-- Dot product of two short lists over the shorter prefix. -/
@[expose, nolint defsWithUnderscore]
def NatVec.dotList : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotList xs ys

/-- Structural well-formedness check verifying cached lengths in `NatVec`. -/
@[expose, nolint defsWithUnderscore]
def NatVec.wf : NatVec → Bool
  | zero _ => true
  | const _ _ => true
  | chunk n xs => xs.length == n
  | join n l r => l.wf && r.wf && n == l.len + r.len

/-- Sum of all entries in a `NatVec`. -/
@[expose, nolint defsWithUnderscore]
def NatVec.sum : NatVec → ℕ
  | zero _ => 0
  | const n c => n * c
  | chunk _ xs => sumList xs
  | join _ l r => l.sum + r.sum

/-- Sum of squares of all entries in a `NatVec`. -/
@[expose, nolint defsWithUnderscore]
def NatVec.sumSq : NatVec → ℕ
  | zero _ => 0
  | const n c => n * (c * c)
  | chunk _ xs => sumSqList xs
  | join _ l r => l.sumSq + r.sumSq

/-- Drop the first `k` entries of a `NatVec` in logarithmic depth. -/
@[expose, nolint defsWithUnderscore]
def NatVec.drop : ℕ → NatVec → NatVec
  | 0, v => v
  | k, zero n => zero (n - k)
  | k, const n c => const (n - k) c
  | k, chunk n xs => chunk (n - k) (xs.drop k)
  | k, join tot l r =>
    let ll := l.len
    if k < ll then join (tot - k) (l.drop k) r
    else r.drop (k - ll)

/-- Sum of the first `n` entries of a `NatVec`. -/
@[expose, nolint defsWithUnderscore]
def NatVec.takeSum : NatVec → ℕ → ℕ
  | zero _, _ => 0
  | const m c, n => min m n * c
  | chunk _ xs, n => sumTake xs n
  | join _ l r, n =>
    let ll := l.len
    if n ≤ ll then l.takeSum n
    else l.sum + r.takeSum (n - ll)

/-- Inner product of a short list `xs` against a `NatVec`. -/
@[expose, nolint defsWithUnderscore]
def NatVec.dotListVec : List ℕ → NatVec → ℕ
  | [], _ => 0
  | _, zero _ => 0
  | xs, const m c => sumTake xs m * c
  | xs, chunk _ ys => dotList xs ys
  | xs, join _ hl hr =>
    let ll := hl.len
    if xs.length ≤ ll then dotListVec xs hl
    else dotListVec (xs.take ll) hl + dotListVec (xs.drop ll) hr

/-- Inner product `∑ a < g.len, g[a] * h[a]` in logarithmic depth. -/
@[expose, nolint defsWithUnderscore]
def NatVec.dot : NatVec → NatVec → ℕ
  | zero _, _ => 0
  | _, zero _ => 0
  | const n c, h => c * h.takeSum n
  | chunk _ xs, h => dotListVec xs h
  | join _ l r, h => l.dot h + r.dot (h.drop l.len)

/-- Probability-weighted sum of squares across `NatVec` rows. -/
@[expose, nolint defsWithUnderscore]
def weightedSumSqVec (acc : ℕ) : List ℕ → List NatVec → ℕ
  | pi :: ps, v :: vs => weightedSumSqVec (acc + pi * v.sumSq) ps vs
  | _, _ => acc

/-- Probability-weighted inner product across `NatVec` rows. -/
@[expose, nolint defsWithUnderscore]
def weightedDotVec (acc : ℕ) : List ℕ → List NatVec → List NatVec → ℕ
  | pi :: ps, g :: gs, h :: hs => weightedDotVec (acc + pi * g.dot h) ps gs hs
  | _, _, _ => acc

/-- Assemble full `3 * N`-bin `NatVec` tables from `N`-bin left and right tails and constant
middle value `Dh`. -/
@[expose, nolint defsWithUnderscore]
def assembleVecTables (N Dh : ℕ) (HL HR : List NatVec) : List NatVec :=
  List.zipWith (fun l r ↦ NatVec.join (3 * N) l (NatVec.join (2 * N) (NatVec.const N Dh) r))
    HL HR

/-- Boolean verifier for ensemble dimensions, probability normalization, `G` row sums, and
weighted $L^2$ bounds of `(p, G, HL, HR)`. -/
@[expose, nolint defsWithUnderscore]
def checkStrongWTHeader (K N υ Dp Dg Dh numA denA numB denB : ℕ)
    (p : List ℕ) (G HL HR : List NatVec) : Bool :=
  let H := assembleVecTables N Dh HL HR
  (0 < K) && (0 < N) && (0 < υ) && (0 < Dp) && (0 < Dg) && (0 < Dh) &&
  (0 < numA) && (0 < denA) && (0 < numB) && (0 < denB) &&
  (p.length == K) && (NatVec.sumList p == Dp) &&
  (G.length == K) && (HL.length == K) && (HR.length == K) &&
  G.all (fun row ↦ row.wf && row.len == N && υ * row.sum == N * Dg) &&
  HL.all (fun row ↦ row.wf && row.len == N) &&
  HR.all (fun row ↦ row.wf && row.len == N) &&
  (υ * weightedSumSqVec 0 p H * denA ≤
    (2 * υ * denA + numA) * (N * Dp * Dh * Dh)) &&
  (υ * weightedSumSqVec 0 p G * denB ≤ numB * (N * Dp * Dg * Dg))

/-- Binary-split verifier checking `rhs ≤ υ * weightedDotVec 0 p G (H.map (NatVec.drop j))` for
`0 ≤ j < min rem (2^d)`. -/
@[expose, nolint defsWithUnderscore]
def checkSlideTreeVec (rhs υ : ℕ) (p : List ℕ) (G : List NatVec) :
    ℕ → List NatVec → ℕ → Bool
  | 0, _, 0 => true
  | 0, H, _ + 1 => rhs ≤ υ * weightedDotVec 0 p G H
  | d + 1, H, rem =>
    let half := 2 ^ d
    if rem ≤ half then checkSlideTreeVec rhs υ p G d H rem
    else checkSlideTreeVec rhs υ p G d H half &&
      checkSlideTreeVec rhs υ p G d (H.map (NatVec.drop half)) (rem - half)

end Papers.arxiv_2610_36207

public section Soundness

namespace Papers.arxiv_2610_36207

/-- Denotation of a `NatVec` as a `List ℕ` for the soundness proofs. -/
@[nolint defsWithUnderscore]
def NatVec.toList : NatVec → List ℕ
  | zero n => List.replicate n 0
  | const n c => List.replicate n c
  | chunk _ xs => xs
  | join _ l r => l.toList ++ r.toList

private lemma getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma getD_replicate_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

private lemma getD_drop_nat (xs : List ℕ) (k i : ℕ) :
    (xs.drop k).getD i 0 = xs.getD (k + i) 0 := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.drop_succ_cons, ih xs, Nat.succ_add]
      simp

private lemma getD_append_left {xs ys : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  rw [getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi,
    ← getD_eq_getElem xs 0 hi]

private lemma getD_append_right {xs ys : List ℕ} {i : ℕ} :
    (xs ++ ys).getD (xs.length + i) 0 = ys.getD i 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.length_cons, Nat.succ_add]
    simpa using ih

private lemma sum_fin_split {m k n : ℕ} (h : m + k = n) (f : ℕ → ℕ) :
    (∑ i : Fin n, f i.1) = (∑ i : Fin m, f i.1) + ∑ j : Fin k, f (m + j.1) := by
  subst h
  exact Fin.sum_univ_add (fun i : Fin (m + k) ↦ f i.1)

private lemma sumList_eq (xs : List ℕ) :
    NatVec.sumList xs = ∑ a : Fin xs.length, xs.getD a.1 0 := by
  induction xs with
  | nil => simp [NatVec.sumList]
  | cons x xs ih =>
    rw [NatVec.sumList, ih, List.length_cons, Fin.sum_univ_succ]
    simp

private lemma sumSqList_eq (xs : List ℕ) :
    NatVec.sumSqList xs = ∑ a : Fin xs.length, xs.getD a.1 0 ^ 2 := by
  induction xs with
  | nil => simp [NatVec.sumSqList]
  | cons x xs ih =>
    rw [NatVec.sumSqList, ih, List.length_cons, Fin.sum_univ_succ]
    simp [sq]

private lemma sumTake_eq (xs : List ℕ) (n : ℕ) :
    NatVec.sumTake xs n = ∑ a : Fin n, xs.getD a.1 0 := by
  induction xs generalizing n with
  | nil => simp [NatVec.sumTake]
  | cons x xs ih =>
    cases n with
    | zero => simp [NatVec.sumTake]
    | succ n =>
      rw [NatVec.sumTake, ih n, Fin.sum_univ_succ]
      simp

private lemma dotList_eq (xs ys : List ℕ) :
    NatVec.dotList xs ys = ∑ a : Fin xs.length, xs.getD a.1 0 * ys.getD a.1 0 := by
  induction xs generalizing ys with
  | nil => simp [NatVec.dotList]
  | cons x xs ih =>
    cases ys with
    | nil => simp [NatVec.dotList]
    | cons y ys =>
      rw [NatVec.dotList, ih ys, List.length_cons, Fin.sum_univ_succ]
      simp

private lemma sum_fin_replicate (n m c : ℕ) :
    (∑ a : Fin n, (List.replicate m c).getD a.1 0) = min m n * c := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_succ, Nat.succ_min_succ, Nat.succ_mul]
      simp only [Fin.val_zero, List.replicate_succ, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, ih m]
      omega

private lemma sum_fin_replicate_sq (n c : ℕ) :
    (∑ a : Fin n, (List.replicate n c).getD a.1 0 ^ 2) = n * (c * c) := by
  have hcongr : ∑ a : Fin n, (List.replicate n c).getD a.1 0 ^ 2 = ∑ _ : Fin n, c * c := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [getD_eq_getElem _ _ (by simp), List.getElem_replicate]
    ring
  rw [hcongr, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma sum_fin_mul_replicate (xs : List ℕ) (m c : ℕ) :
    (∑ a : Fin xs.length, xs.getD a.1 0 * (List.replicate m c).getD a.1 0) =
      NatVec.sumTake xs m * c := by
  rw [sumTake_eq]
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [List.length_cons, Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.replicate_succ, List.getD_cons_zero, Fin.val_succ,
        List.getD_cons_succ, ih m]
      ring

private lemma NatVec.toList_length (v : NatVec) (hwf : v.wf = true) :
    v.toList.length = v.len := by
  induction v with
  | zero n => simp [NatVec.toList, NatVec.len]
  | const n c => simp [NatVec.toList, NatVec.len]
  | chunk n xs =>
    simp only [NatVec.wf, beq_iff_eq] at hwf
    simpa [NatVec.toList, NatVec.len] using hwf
  | join n l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    simp [NatVec.toList, NatVec.len, ihl hwf.1.1, ihr hwf.1.2, hwf.2]

private lemma NatVec.sum_eq (v : NatVec) (hwf : v.wf = true) :
    v.sum = ∑ a : Fin v.len, v.toList.getD a.1 0 := by
  induction v with
  | zero n =>
    simp only [NatVec.sum, NatVec.len, NatVec.toList, getD_replicate_zero, Finset.sum_const_zero]
  | const n c =>
    rw [NatVec.sum, NatVec.len, NatVec.toList, sum_fin_replicate n n c, min_self]
  | chunk n xs =>
    simp only [NatVec.wf, beq_iff_eq] at hwf
    rw [NatVec.sum, sumList_eq, NatVec.len, NatVec.toList, ← hwf]
  | join n l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    have hll : l.toList.length = l.len := l.toList_length hwf.1.1
    rw [NatVec.sum, ihl hwf.1.1, ihr hwf.1.2, NatVec.len, hwf.2, NatVec.toList]
    rw [sum_fin_split rfl (fun a ↦ (l.toList ++ r.toList).getD a 0)]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (getD_append_left (by omega)).symm
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hll, getD_append_right]

private lemma NatVec.sumSq_eq (v : NatVec) (hwf : v.wf = true) :
    v.sumSq = ∑ a : Fin v.len, v.toList.getD a.1 0 ^ 2 := by
  induction v with
  | zero n =>
    simp only [NatVec.sumSq, NatVec.len, NatVec.toList, getD_replicate_zero,
      zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
  | const n c =>
    exact (sum_fin_replicate_sq n c).symm
  | chunk n xs =>
    simp only [NatVec.wf, beq_iff_eq] at hwf
    rw [NatVec.sumSq, sumSqList_eq, NatVec.len, NatVec.toList, ← hwf]
  | join n l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    have hll : l.toList.length = l.len := l.toList_length hwf.1.1
    rw [NatVec.sumSq, ihl hwf.1.1, ihr hwf.1.2, NatVec.len, hwf.2, NatVec.toList]
    rw [sum_fin_split rfl (fun a ↦ (l.toList ++ r.toList).getD a 0 ^ 2)]
    congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [getD_append_left (by omega)]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← hll, getD_append_right]

private lemma NatVec.wf_and_len_drop (v : NatVec) (hwf : v.wf = true) (k : ℕ) :
    (v.drop k).wf = true ∧ (v.drop k).len = v.len - k := by
  induction v generalizing k with
  | zero n =>
    cases k <;> simp [NatVec.drop, NatVec.wf, NatVec.len]
  | const n c =>
    cases k <;> simp [NatVec.drop, NatVec.wf, NatVec.len]
  | chunk n xs =>
    simp only [NatVec.wf, beq_iff_eq] at hwf
    cases k <;> simp [NatVec.drop, NatVec.wf, NatVec.len, hwf]
  | join n l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    cases k with
    | zero =>
      simp [NatVec.drop, NatVec.wf, NatVec.len, hwf.1.1, hwf.1.2, hwf.2]
    | succ k' =>
      simp only [NatVec.drop]
      split_ifs with hlt
      · obtain ⟨hwl, hlenl⟩ := ihl hwf.1.1 (k' + 1)
        refine ⟨?_, by simp [NatVec.len]⟩
        simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨hwl, hwf.1.2⟩, by rw [hlenl, hwf.2]; omega⟩
      · obtain ⟨hwr, hlenr⟩ := ihr hwf.1.2 (k' + 1 - l.len)
        refine ⟨hwr, ?_⟩
        rw [hlenr, NatVec.len, hwf.2]
        omega

private lemma NatVec.toList_drop (v : NatVec) (hwf : v.wf = true) (k : ℕ) :
    (v.drop k).toList = v.toList.drop k := by
  induction v generalizing k with
  | zero n =>
    cases k <;> simp [NatVec.drop, NatVec.toList]
  | const n c =>
    cases k <;> simp [NatVec.drop, NatVec.toList]
  | chunk n xs =>
    cases k <;> simp [NatVec.drop, NatVec.toList]
  | join n l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    have hll : l.toList.length = l.len := l.toList_length hwf.1.1
    cases k with
    | zero => simp [NatVec.drop]
    | succ k' =>
      simp only [NatVec.drop]
      rw [NatVec.toList, List.drop_append]
      split_ifs with hlt
      · have hle : k' + 1 ≤ l.toList.length := by omega
        have hnil : k' + 1 - l.toList.length = 0 := by omega
        rw [NatVec.toList, ihl hwf.1.1 (k' + 1), hnil, List.drop_zero]
      · have hnil : l.toList.drop (k' + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [ihr hwf.1.2 (k' + 1 - l.len), hnil, List.nil_append, hll]

private lemma NatVec.takeSum_eq (v : NatVec) (hwf : v.wf = true) (n : ℕ) :
    v.takeSum n = ∑ a : Fin n, v.toList.getD a.1 0 := by
  induction v generalizing n with
  | zero m =>
    simp only [NatVec.takeSum, NatVec.toList, getD_replicate_zero, Finset.sum_const_zero]
  | const m c =>
    exact (sum_fin_replicate n m c).symm
  | chunk m xs =>
    exact sumTake_eq xs n
  | join tot l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    have hll : l.toList.length = l.len := l.toList_length hwf.1.1
    simp only [NatVec.takeSum]
    rw [NatVec.toList]
    split_ifs with hn
    · rw [ihl hwf.1.1 n]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      exact (getD_append_left (by omega)).symm
    · have hle : l.len + (n - l.len) = n := by omega
      rw [l.sum_eq hwf.1.1, ihr hwf.1.2 (n - l.len),
        sum_fin_split hle (fun a ↦ (l.toList ++ r.toList).getD a 0)]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact (getD_append_left (by omega)).symm
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hadd : l.toList.length + b.1 = l.len + b.1 := by rw [hll]
        rw [← hadd, getD_append_right]

private lemma NatVec.dotListVec_eq (h : NatVec) (hwf : h.wf = true) (xs : List ℕ) :
    NatVec.dotListVec xs h = ∑ a : Fin xs.length, xs.getD a.1 0 * h.toList.getD a.1 0 := by
  induction h generalizing xs with
  | zero m =>
    cases xs with
    | nil => simp [NatVec.dotListVec]
    | cons x xs' =>
      simp only [NatVec.dotListVec, NatVec.toList, getD_replicate_zero, mul_zero,
        Finset.sum_const_zero]
  | const m c =>
    cases xs with
    | nil => simp [NatVec.dotListVec]
    | cons x xs' =>
      simpa [NatVec.dotListVec, NatVec.toList] using
        (sum_fin_mul_replicate (x :: xs') m c).symm
  | chunk m ys =>
    cases xs with
    | nil => simp [NatVec.dotListVec]
    | cons x xs' => exact dotList_eq (x :: xs') ys
  | join tot hl hr ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwf
    have hll : hl.toList.length = hl.len := hl.toList_length hwf.1.1
    cases xs with
    | nil => simp [NatVec.dotListVec]
    | cons x xs' =>
      simp only [NatVec.dotListVec]
      set xs := x :: xs'
      rw [NatVec.toList]
      split_ifs with hle
      · rw [ihl hwf.1.1 xs]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [getD_append_left (by omega)]
      · have hsplit : hl.len + (xs.length - hl.len) = xs.length := by omega
        have htake_len : (xs.take hl.len).length = hl.len := by simp; omega
        have hdrop_len : (xs.drop hl.len).length = xs.length - hl.len := by simp
        have hs1 : (∑ a : Fin (xs.take hl.len).length,
            (xs.take hl.len).getD a.1 0 * hl.toList.getD a.1 0) =
            ∑ i : Fin hl.len, xs.getD i.1 0 * (hl.toList ++ hr.toList).getD i.1 0 := by
          have hs_eq : (∑ a : Fin (xs.take hl.len).length,
              (xs.take hl.len).getD a.1 0 * hl.toList.getD a.1 0) =
              ∑ i : Fin hl.len, (xs.take hl.len).getD i.1 0 * hl.toList.getD i.1 0 := by
            generalize (xs.take hl.len).length = m at htake_len ⊢; subst htake_len; rfl
          rw [hs_eq]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have ha : a.1 < xs.length := by omega
          rw [getD_append_left (by omega),
            getD_eq_getElem (xs.take hl.len) 0 (by simp; omega),
            List.getElem_take, ← getD_eq_getElem xs 0 ha]
        have hs2 : (∑ b : Fin (xs.drop hl.len).length,
            (xs.drop hl.len).getD b.1 0 * hr.toList.getD b.1 0) =
            ∑ j : Fin (xs.length - hl.len),
              xs.getD (hl.len + j.1) 0 * (hl.toList ++ hr.toList).getD (hl.len + j.1) 0 := by
          have hs_eq : (∑ b : Fin (xs.drop hl.len).length,
              (xs.drop hl.len).getD b.1 0 * hr.toList.getD b.1 0) =
              ∑ j : Fin (xs.length - hl.len),
                (xs.drop hl.len).getD j.1 0 * hr.toList.getD j.1 0 := by
            generalize (xs.drop hl.len).length = m at hdrop_len ⊢; subst hdrop_len; rfl
          rw [hs_eq]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hb : hl.len + b.1 < xs.length := by omega
          have hadd : hl.toList.length + b.1 = hl.len + b.1 := by rw [hll]
          rw [← hadd, getD_append_right, hll,
            getD_eq_getElem (xs.drop hl.len) 0 (by simp),
            List.getElem_drop, ← getD_eq_getElem xs 0 hb]
        rw [ihl hwf.1.1 (xs.take hl.len), ihr hwf.1.2 (xs.drop hl.len),
          sum_fin_split hsplit (fun a ↦ xs.getD a 0 * (hl.toList ++ hr.toList).getD a 0),
          hs1, hs2]

private lemma NatVec.dot_eq (g h : NatVec) (hwfg : g.wf = true) (hwfh : h.wf = true) :
    g.dot h = ∑ a : Fin g.len, g.toList.getD a.1 0 * h.toList.getD a.1 0 := by
  induction g generalizing h with
  | zero n =>
    simp only [NatVec.dot, NatVec.len, NatVec.toList, getD_replicate_zero, zero_mul,
      Finset.sum_const_zero]
  | const n c =>
    have hconst (a : Fin n) : (NatVec.const n c).toList.getD a.1 0 = c := by
      rw [NatVec.toList, getD_eq_getElem _ _ (by simp), List.getElem_replicate]
    cases h with
    | zero m =>
      simp only [NatVec.dot, NatVec.len, NatVec.toList, getD_replicate_zero, mul_zero,
        Finset.sum_const_zero]
    | const m d =>
      simp only [NatVec.dot]
      rw [NatVec.takeSum_eq _ hwfh n, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hconst a]
    | chunk m ys =>
      simp only [NatVec.dot]
      rw [NatVec.takeSum_eq _ hwfh n, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hconst a]
    | join m hl hr =>
      simp only [NatVec.dot]
      rw [NatVec.takeSum_eq _ hwfh n, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hconst a]
  | chunk n xs =>
    simp only [NatVec.wf, beq_iff_eq] at hwfg
    cases h with
    | zero m =>
      simp only [NatVec.dot, NatVec.toList, getD_replicate_zero, mul_zero,
        Finset.sum_const_zero]
    | const m d =>
      simp only [NatVec.dot]; rw [NatVec.dotListVec_eq _ hwfh xs, NatVec.len, ← hwfg]; rfl
    | chunk m ys =>
      simp only [NatVec.dot]; rw [NatVec.dotListVec_eq _ hwfh xs, NatVec.len, ← hwfg]; rfl
    | join m hl hr =>
      simp only [NatVec.dot]; rw [NatVec.dotListVec_eq _ hwfh xs, NatVec.len, ← hwfg]; rfl
  | join tot l r ihl ihr =>
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq] at hwfg
    have hll : l.toList.length = l.len := l.toList_length hwfg.1.1
    have hdrop_wf : (h.drop l.len).wf = true := (h.wf_and_len_drop hwfh l.len).1
    have hdrop_list : (h.drop l.len).toList = h.toList.drop l.len :=
      h.toList_drop hwfh l.len
    have hbody : l.dot h + r.dot (h.drop l.len) =
        ∑ a : Fin tot, (l.toList ++ r.toList).getD a.1 0 * h.toList.getD a.1 0 := by
      rw [ihl h hwfg.1.1 hwfh, ihr (h.drop l.len) hwfg.1.2 hdrop_wf,
        sum_fin_split hwfg.2.symm (fun a ↦ (l.toList ++ r.toList).getD a 0 * h.toList.getD a 0)]
      congr 1
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [getD_append_left (by omega)]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hadd : l.toList.length + b.1 = l.len + b.1 := by rw [hll]
        rw [← hadd, getD_append_right, hll, hdrop_list, getD_drop_nat]
    cases h with
    | zero m =>
      simp only [NatVec.dot, NatVec.toList, getD_replicate_zero, mul_zero,
        Finset.sum_const_zero]
    | const m d => exact hbody
    | chunk m ys => exact hbody
    | join m hl hr => exact hbody

private lemma weightedSumSqVec_eq (acc : ℕ) (p : List ℕ) (M : List NatVec)
    (hp : p.length = M.length) (hwf : ∀ v ∈ M, v.wf = true) :
    weightedSumSqVec acc p M =
      acc + ∑ i : Fin p.length, p.getD i.1 0 *
        ∑ j : Fin (M.getD i.1 (.zero 0)).len,
          (M.getD i.1 (.zero 0)).toList.getD j.1 0 ^ 2 := by
  induction p generalizing acc M with
  | nil =>
    cases M with
    | nil => simp [weightedSumSqVec]
    | cons _ _ => simp at hp
  | cons pi ps ih =>
    cases M with
    | nil => simp at hp
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hp
      have hvwf : v.wf = true := hwf v (by simp)
      have hvswf : ∀ u ∈ vs, u.wf = true := fun u hu ↦ hwf u (by simp [hu])
      rw [weightedSumSqVec, ih _ vs hp hvswf, v.sumSq_eq hvwf]
      conv_rhs => simp only [List.length_cons]; rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
      exact Nat.add_assoc _ _ _

private lemma weightedDotVec_eq (acc : ℕ) (p : List ℕ) (G H : List NatVec)
    (hpG : p.length = G.length) (hpH : p.length = H.length)
    (hwfG : ∀ v ∈ G, v.wf = true) (hwfH : ∀ v ∈ H, v.wf = true) :
    weightedDotVec acc p G H =
      acc + ∑ i : Fin p.length, p.getD i.1 0 *
        ∑ a : Fin (G.getD i.1 (.zero 0)).len,
          (G.getD i.1 (.zero 0)).toList.getD a.1 0 *
            (H.getD i.1 (.zero 0)).toList.getD a.1 0 := by
  induction p generalizing acc G H with
  | nil =>
    cases G with
    | nil =>
      cases H with
      | nil => simp [weightedDotVec]
      | cons _ _ => simp at hpH
    | cons _ _ => simp at hpG
  | cons pi ps ih =>
    cases G with
    | nil => simp at hpG
    | cons g gs =>
      cases H with
      | nil => simp at hpH
      | cons h hs =>
        simp only [List.length_cons, Nat.succ.injEq] at hpG hpH
        have hgwf : g.wf = true := hwfG g (by simp)
        have hhwf : h.wf = true := hwfH h (by simp)
        have hgswf : ∀ u ∈ gs, u.wf = true := fun u hu ↦ hwfG u (by simp [hu])
        have hhswf : ∀ u ∈ hs, u.wf = true := fun u hu ↦ hwfH u (by simp [hu])
        rw [weightedDotVec, ih _ gs hs hpG hpH hgswf hhswf, g.dot_eq h hgwf hhwf]
        conv_rhs => simp only [List.length_cons]; rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        exact Nat.add_assoc _ _ _

private lemma checkSlideTreeVec_sound (rhs υ : ℕ) (p : List ℕ) (G : List NatVec)
    (hpG : p.length = G.length) (hwfG : ∀ v ∈ G, v.wf = true) :
    ∀ (d rem : ℕ) (H' : List NatVec), p.length = H'.length → (∀ v ∈ H', v.wf = true) →
      checkSlideTreeVec rhs υ p G d H' rem = true →
      ∀ k : ℕ, k < min rem (2 ^ d) →
        rhs ≤ υ * ∑ i : Fin p.length, p.getD i.1 0 *
          ∑ a : Fin (G.getD i.1 (.zero 0)).len,
            (G.getD i.1 (.zero 0)).toList.getD a.1 0 *
              (H'.getD i.1 (.zero 0)).toList.getD (k + a.1) 0 := by
  intro d
  induction d with
  | zero =>
    intro rem H' hpH' hwfH' hc k hk
    cases rem with
    | zero => simp at hk
    | succ r =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      dsimp [checkSlideTreeVec] at hc
      simp only [decide_eq_true_eq] at hc
      rw [weightedDotVec_eq 0 p G H' hpG hpH' hwfG hwfH', zero_add] at hc
      simpa only [zero_add] using hc
  | succ d ih =>
    intro rem H' hpH' hwfH' hc k hk
    dsimp [checkSlideTreeVec] at hc
    split_ifs at hc with hle
    · have hk' : k < min rem (2 ^ d) := by
        have : min rem (2 ^ (d + 1)) = rem :=
          Nat.min_eq_left (hle.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at hk
        exact lt_min hk (hk.trans_le hle)
      exact ih rem H' hpH' hwfH' hc k hk'
    · rw [Bool.and_eq_true] at hc
      rcases lt_or_ge k (2 ^ d) with hk1 | hk2
      · exact ih (2 ^ d) H' hpH' hwfH' hc.1 k (lt_min hk1 hk1)
      · have hsub : k - 2 ^ d < min (rem - 2 ^ d) (2 ^ d) := by
          have hp2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ, mul_two]
          omega
        have hp2_len : p.length = (H'.map (NatVec.drop (2 ^ d))).length := by simp [hpH']
        have hwf2 : ∀ v ∈ H'.map (NatVec.drop (2 ^ d)), v.wf = true := by
          intro v hv
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          exact (u.wf_and_len_drop (hwfH' u hu) (2 ^ d)).1
        have hstep := ih (rem - 2 ^ d) (H'.map (NatVec.drop (2 ^ d))) hp2_len hwf2 hc.2
          (k - 2 ^ d) hsub
        refine hstep.trans_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        congr 1
        have hiH' : i.1 < H'.length := by omega
        have hiM : i.1 < (H'.map (NatVec.drop (2 ^ d))).length := by simpa using hiH'
        have hu : H'.getD i.1 (.zero 0) ∈ H' := by
          rw [getD_eq_getElem _ _ hiH']; exact List.getElem_mem hiH'
        rw [getD_eq_getElem (H'.map (NatVec.drop (2 ^ d))) (.zero 0) hiM, List.getElem_map,
          ← getD_eq_getElem H' (.zero 0) hiH', NatVec.toList_drop _ (hwfH' _ hu),
          getD_drop_nat, show 2 ^ d + (k - 2 ^ d + a.1) = k + a.1 by omega]

private lemma assembleVecTables_length (N Dh : ℕ) (HL HR : List NatVec) :
    (assembleVecTables N Dh HL HR).length = min HL.length HR.length := by
  simp [assembleVecTables]

private lemma assembleVecTables_getD (N Dh : ℕ) (HL HR : List NatVec) {i : ℕ}
    (hiL : i < HL.length) (hiR : i < HR.length) :
    (assembleVecTables N Dh HL HR).getD i (.zero 0) =
      NatVec.join (3 * N) (HL.getD i (.zero 0))
        (NatVec.join (2 * N) (NatVec.const N Dh) (HR.getD i (.zero 0))) := by
  rw [getD_eq_getElem _ _ (by rw [assembleVecTables_length]; omega)]
  simp [assembleVecTables, List.getElem_zipWith, ← getD_eq_getElem HL (.zero 0) hiL,
    ← getD_eq_getElem HR (.zero 0) hiR]

private lemma getD_mid_assembleVec (N Dh : ℕ) (l r : NatVec) (hl : l.toList.length = N)
    {j : ℕ} (hj1 : N ≤ j) (hj2 : j < 2 * N) :
    (NatVec.join (3 * N) l (NatVec.join (2 * N) (NatVec.const N Dh) r)).toList.getD j 0 = Dh := by
  simp only [NatVec.toList]
  rw [getD_eq_getElem _ _ (by simp [hl]; omega),
    List.getElem_append_right (by omega),
    List.getElem_append_left (by simp [hl]; omega),
    List.getElem_replicate]

private lemma sum_finCongr_nat {m n : ℕ} (h : m = n) (f : ℕ → ℕ) :
    (∑ i : Fin m, f i.1) = ∑ i : Fin n, f i.1 := by
  subst h; rfl

/-- Convenience soundness helper combining `checkStrongWTHeader` with a range check via
`checkSlideTreeVec` starting at offset `off`. -/
theorem natVec_range_of_header {K N υ Dp Dg Dh numA denA numB denB : ℕ}
    {p : List ℕ} {G HL HR : List NatVec}
    (hhdr : checkStrongWTHeader K N υ Dp Dg Dh numA denA numB denB p G HL HR = true)
    (off d rem : ℕ)
    (hcheck : checkSlideTreeVec (N * Dp * Dg * Dh) υ p G d
      ((assembleVecTables N Dh HL HR).map (NatVec.drop off)) rem = true) :
    ∀ j : ℕ, off ≤ j → j < off + min rem (2 ^ d) →
      N * Dp * Dg * Dh ≤
        υ * ∑ i : Fin p.length, p.getD i.1 0 *
          ∑ a : Fin (G.getD i.1 (.zero 0)).len,
            (G.getD i.1 (.zero 0)).toList.getD a.1 0 *
              ((assembleVecTables N Dh HL HR).getD i.1 (.zero 0)).toList.getD (j + a.1) 0 := by
  dsimp [checkStrongWTHeader] at hhdr
  set H := assembleVecTables N Dh HL HR
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hp_len⟩, _⟩, hG_len⟩, hHL_len⟩, hHR_len⟩, hG_rows⟩, hHL_rows⟩, hHR_rows⟩, _⟩, _⟩
  have hwfG : ∀ v ∈ G, v.wf = true := fun v hv ↦ (hG_rows v hv).1.1
  have hH_len : H.length = K := by
    dsimp [H]; rw [assembleVecTables_length, hHL_len, hHR_len, min_self]
  have hwfH : ∀ v ∈ H, v.wf = true := by
    intro v hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨i, hi, rfl⟩
    have hiK : i < K := by omega
    rw [← getD_eq_getElem H (.zero 0) hi, assembleVecTables_getD N Dh HL HR (by omega) (by omega)]
    have hLm : HL.getD i (.zero 0) ∈ HL := by
      rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hRm : HR.getD i (.zero 0) ∈ HR := by
      rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hLw := hHL_rows _ hLm
    have hRw := hHR_rows _ hRm
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨hLw.1, ⟨⟨trivial, hRw.1⟩, ?_⟩⟩, ?_⟩
    · change 2 * N = N + (HR.getD i (.zero 0)).len; rw [hRw.2]; omega
    · change 3 * N = (HL.getD i (.zero 0)).len + 2 * N; rw [hLw.2]; omega
  have hp2 : p.length = (H.map (NatVec.drop off)).length := by simp; omega
  have hwf2 : ∀ v ∈ H.map (NatVec.drop off), v.wf = true := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact (u.wf_and_len_drop (hwfH u hu) off).1
  intro j hj1 hj2
  have hstep := checkSlideTreeVec_sound (N * Dp * Dg * Dh) υ p G (by omega) hwfG d rem
    (H.map (NatVec.drop off)) hp2 hwf2 hcheck (j - off) (by omega)
  refine hstep.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hiH : i.1 < H.length := by omega
  have hiM : i.1 < (H.map (NatVec.drop off)).length := by simpa using hiH
  have hu : H.getD i.1 (.zero 0) ∈ H := by
    rw [getD_eq_getElem _ _ hiH]; exact List.getElem_mem hiH
  rw [getD_eq_getElem (H.map (NatVec.drop off)) (.zero 0) hiM, List.getElem_map,
    ← getD_eq_getElem H (.zero 0) hiH, NatVec.toList_drop _ (hwfH _ hu),
    getD_drop_nat, show off + (j - off + a.1) = j + a.1 by omega]

/-- Top-level soundness theorem: combining `checkStrongWTHeader` with gridpoint convolution
inequalities for all `j < 2 * N + 1` yields `IsStrongWTTriple (υ : ℝ) (numA / denA) (numB / denB)`.
-/
theorem isStrongWTTriple_of_natVec_checks {K N υ Dp Dg Dh numA denA numB denB : ℕ}
    {p : List ℕ} {G HL HR : List NatVec}
    (hhdr : checkStrongWTHeader K N υ Dp Dg Dh numA denA numB denB p G HL HR = true)
    (hconv : ∀ j : ℕ, j < 2 * N + 1 →
      N * Dp * Dg * Dh ≤
        υ * ∑ i : Fin p.length, p.getD i.1 0 *
          ∑ a : Fin (G.getD i.1 (.zero 0)).len,
            (G.getD i.1 (.zero 0)).toList.getD a.1 0 *
              ((assembleVecTables N Dh HL HR).getD i.1 (.zero 0)).toList.getD (j + a.1) 0) :
    IsStrongWTTriple (υ : ℝ) ((numA : ℝ) / (denA : ℝ)) ((numB : ℝ) / (denB : ℝ)) := by
  dsimp [checkStrongWTHeader] at hhdr
  set H := assembleVecTables N Dh HL HR
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hK, hN⟩, hυ⟩, hDp⟩, hDg⟩, hDh⟩,
    hnumA⟩, hdenA⟩, hnumB⟩, hdenB⟩, hp_len⟩, hp_sum⟩, hG_len⟩, hHL_len⟩, hHR_len⟩,
    hG_rows⟩, hHL_rows⟩, hHR_rows⟩, hA_nat⟩, hB_nat⟩
  have hH_len : H.length = K := by
    dsimp [H]; rw [assembleVecTables_length, hHL_len, hHR_len, min_self]
  have hwfG : ∀ v ∈ G, v.wf = true := fun v hv ↦ (hG_rows v hv).1.1
  have hG_row_len (i : Fin K) : (G.getD i.1 (.zero 0)).len = N := by
    have hi : i.1 < G.length := by omega
    have hmem : G.getD i.1 (.zero 0) ∈ G := by
      rw [getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (hG_rows _ hmem).1.2
  have hG_row_sum (i : Fin K) : υ * (G.getD i.1 (.zero 0)).sum = N * Dg := by
    have hi : i.1 < G.length := by omega
    have hmem : G.getD i.1 (.zero 0) ∈ G := by
      rw [getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact (hG_rows _ hmem).2
  have hHL_row_props (i : Fin K) :
      (HL.getD i.1 (.zero 0)).wf = true ∧ (HL.getD i.1 (.zero 0)).len = N := by
    have hi : i.1 < HL.length := by omega
    have hmem : HL.getD i.1 (.zero 0) ∈ HL := by
      rw [getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact hHL_rows _ hmem
  have hHR_row_props (i : Fin K) :
      (HR.getD i.1 (.zero 0)).wf = true ∧ (HR.getD i.1 (.zero 0)).len = N := by
    have hi : i.1 < HR.length := by omega
    have hmem : HR.getD i.1 (.zero 0) ∈ HR := by
      rw [getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    exact hHR_rows _ hmem
  have hH_row_eq (i : Fin K) :
      H.getD i.1 (.zero 0) =
        NatVec.join (3 * N) (HL.getD i.1 (.zero 0))
          (NatVec.join (2 * N) (NatVec.const N Dh) (HR.getD i.1 (.zero 0))) := by
    dsimp [H]; exact assembleVecTables_getD N Dh HL HR (by omega) (by omega)
  have hwfH : ∀ v ∈ H, v.wf = true := by
    intro v hv
    rw [List.mem_iff_getElem] at hv
    rcases hv with ⟨i, hi, rfl⟩
    have hiK : i < K := by omega
    rw [← getD_eq_getElem H (.zero 0) hi, hH_row_eq ⟨i, hiK⟩]
    simp only [NatVec.wf, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨(hHL_row_props ⟨i, hiK⟩).1, ⟨⟨trivial, (hHR_row_props ⟨i, hiK⟩).1⟩, ?_⟩⟩, ?_⟩
    · change 2 * N = N + (HR.getD i (.zero 0)).len
      rw [(hHR_row_props ⟨i, hiK⟩).2]; omega
    · change 3 * N = (HL.getD i (.zero 0)).len + 2 * N
      rw [(hHL_row_props ⟨i, hiK⟩).2]; omega
  have hH_row_len (i : Fin K) : (H.getD i.1 (.zero 0)).len = 3 * N := by
    rw [hH_row_eq i]; rfl
  let pVec : Fin K → ℝ := fun i ↦ (p.getD i.1 0 : ℝ) / (Dp : ℝ)
  let gMat : Fin K → Fin N → ℝ :=
    fun i a ↦ ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) / (Dg : ℝ)
  let hMat : Fin K → Fin (3 * N) → ℝ :=
    fun i j ↦ ((H.getD i.1 (.zero 0)).toList.getD j.1 0 : ℝ) / (Dh : ℝ)
  have hDp_pos : (0 : ℝ) < (Dp : ℝ) := by exact_mod_cast hDp
  have hDg_pos : (0 : ℝ) < (Dg : ℝ) := by exact_mod_cast hDg
  have hDh_pos : (0 : ℝ) < (Dh : ℝ) := by exact_mod_cast hDh
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdenA_pos : (0 : ℝ) < (denA : ℝ) := by exact_mod_cast hdenA
  have hdenB_pos : (0 : ℝ) < (denB : ℝ) := by exact_mod_cast hdenB
  have hυ_pos : (0 : ℝ) < (υ : ℝ) := by exact_mod_cast hυ
  have hα_pos : (0 : ℝ) < (numA : ℝ) / (denA : ℝ) :=
    div_pos (by exact_mod_cast hnumA) hdenA_pos
  have hβ_pos : (0 : ℝ) < (numB : ℝ) / (denB : ℝ) :=
    div_pos (by exact_mod_cast hnumB) hdenB_pos
  have hp_nonneg : ∀ i, 0 ≤ pVec i := fun i ↦ by dsimp [pVec]; positivity
  have hp_sum : ∑ i : Fin K, pVec i = 1 := by
    dsimp [pVec]
    rw [← Finset.sum_div]
    have hnat : ∑ i : Fin K, p.getD i.1 0 = Dp := by
      rw [sumList_eq] at hp_sum
      exact (sum_finCongr_nat hp_len (fun i ↦ p.getD i 0)).symm.trans hp_sum
    have hreal : (∑ i : Fin K, (p.getD i.1 0 : ℝ)) = (Dp : ℝ) := by
      exact_mod_cast hnat
    rw [hreal, div_self hDp_pos.ne']
  have hH_mid : ∀ (i : Fin K) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → hMat i j = 1 := by
    intro i j hj1 hj2
    dsimp [hMat]
    have hLlen : (HL.getD i.1 (.zero 0)).toList.length = N := by
      rw [(HL.getD i.1 (.zero 0)).toList_length (hHL_row_props i).1, (hHL_row_props i).2]
    rw [hH_row_eq i, getD_mid_assembleVec N Dh (HL.getD i.1 (.zero 0)) (HR.getD i.1 (.zero 0))
      hLlen hj1 hj2, div_self hDh_pos.ne']
  have hG_norm : ∀ i : Fin K, ∑ a : Fin N, gMat i a * ((υ : ℝ) / (N : ℝ)) = 1 := by
    intro i
    dsimp [gMat]
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have hGmem : G.getD i.1 (.zero 0) ∈ G := by
      rw [getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
    have hmul_nat : υ * ∑ a : Fin N, (G.getD i.1 (.zero 0)).toList.getD a.1 0 = N * Dg := by
      have hs := hG_row_sum i
      rw [(G.getD i.1 (.zero 0)).sum_eq (hwfG _ hGmem)] at hs
      exact (congrArg (υ * ·) (sum_finCongr_nat (hG_row_len i)
        (fun a ↦ (G.getD i.1 (.zero 0)).toList.getD a 0)).symm).trans hs
    have hmul_real : (υ : ℝ) * (∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ)) =
        (N : ℝ) * (Dg : ℝ) := by
      exact_mod_cast hmul_nat
    calc (∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ)) / (Dg : ℝ) *
            ((υ : ℝ) / (N : ℝ))
        = ((υ : ℝ) * ∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ)) /
            ((N : ℝ) * (Dg : ℝ)) := by ring
      _ = ((N : ℝ) * (Dg : ℝ)) / ((N : ℝ) * (Dg : ℝ)) := by rw [hmul_real]
      _ = 1 := div_self (mul_pos hN_pos hDg_pos).ne'
  have hG_nonneg : ∀ i j, 0 ≤ gMat i j := fun i j ↦ by dsimp [gMat]; positivity
  have hH_nonneg : ∀ i j, 0 ≤ hMat i j := fun i j ↦ by dsimp [hMat]; positivity
  have hA_le : ∑ i : Fin K, pVec i * (∑ j : Fin (3 * N), hMat i j ^ 2) * ((υ : ℝ) / (N : ℝ)) ≤
      2 * (υ : ℝ) + (numA : ℝ) / (denA : ℝ) := by
    have hnat_eq : ∑ i : Fin K, p.getD i.1 0 *
        ∑ j : Fin (3 * N), (H.getD i.1 (.zero 0)).toList.getD j.1 0 ^ 2 =
          weightedSumSqVec 0 p H := by
      rw [weightedSumSqVec_eq 0 p H (by omega) hwfH, zero_add,
        ← sum_finCongr_nat hp_len.symm (fun i ↦
          p.getD i 0 * ∑ j : Fin (H.getD i (.zero 0)).len,
            (H.getD i (.zero 0)).toList.getD j.1 0 ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact (sum_finCongr_nat (hH_row_len i)
        (fun j ↦ (H.getD i.1 (.zero 0)).toList.getD j 0 ^ 2)).symm
    have hsum_eq :
        ∑ i : Fin K, pVec i * (∑ j : Fin (3 * N), hMat i j ^ 2) * ((υ : ℝ) / (N : ℝ)) =
          ((υ : ℝ) * (weightedSumSqVec 0 p H : ℝ)) /
            ((N : ℝ) * (Dp : ℝ) * (Dh : ℝ) * (Dh : ℝ)) := by
      dsimp [pVec, hMat]
      have hterm (i : Fin K) :
          (p.getD i.1 0 : ℝ) / (Dp : ℝ) *
              (∑ j : Fin (3 * N), (((H.getD i.1 (.zero 0)).toList.getD j.1 0 : ℝ) / (Dh : ℝ)) ^ 2) *
              ((υ : ℝ) / (N : ℝ)) =
            (υ : ℝ) * ((p.getD i.1 0 : ℝ) *
              ∑ j : Fin (3 * N), ((H.getD i.1 (.zero 0)).toList.getD j.1 0 : ℝ) ^ 2) /
              ((N : ℝ) * (Dp : ℝ) * (Dh : ℝ) * (Dh : ℝ)) := by
        simp_rw [div_pow, ← Finset.sum_div]
        rw [show (Dh : ℝ) ^ 2 = (Dh : ℝ) * (Dh : ℝ) by ring]
        ring
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
      congr 2
      exact_mod_cast hnat_eq
    have hden_pos : (0 : ℝ) < (N : ℝ) * (Dp : ℝ) * (Dh : ℝ) * (Dh : ℝ) := by positivity
    have hA_real : ((υ : ℝ) * (weightedSumSqVec 0 p H : ℝ)) * (denA : ℝ) ≤
        (2 * (υ : ℝ) * (denA : ℝ) + (numA : ℝ)) *
          ((N : ℝ) * (Dp : ℝ) * (Dh : ℝ) * (Dh : ℝ)) := by
      exact_mod_cast hA_nat
    rw [hsum_eq, div_le_iff₀ hden_pos,
      show (2 * (υ : ℝ) + (numA : ℝ) / (denA : ℝ)) =
        (2 * (υ : ℝ) * (denA : ℝ) + (numA : ℝ)) / (denA : ℝ) by field_simp [hdenA_pos.ne'],
      div_mul_eq_mul_div, le_div_iff₀ hdenA_pos]
    exact hA_real
  have hB_le : ∑ i : Fin K, pVec i * (∑ a : Fin N, gMat i a ^ 2) * ((υ : ℝ) / (N : ℝ)) ≤
      (numB : ℝ) / (denB : ℝ) := by
    have hnat_eq : ∑ i : Fin K, p.getD i.1 0 *
        ∑ a : Fin N, (G.getD i.1 (.zero 0)).toList.getD a.1 0 ^ 2 =
          weightedSumSqVec 0 p G := by
      rw [weightedSumSqVec_eq 0 p G (by omega) hwfG, zero_add,
        ← sum_finCongr_nat hp_len.symm (fun i ↦
          p.getD i 0 * ∑ a : Fin (G.getD i (.zero 0)).len,
            (G.getD i (.zero 0)).toList.getD a.1 0 ^ 2)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact (sum_finCongr_nat (hG_row_len i)
        (fun a ↦ (G.getD i.1 (.zero 0)).toList.getD a 0 ^ 2)).symm
    have hsum_eq :
        ∑ i : Fin K, pVec i * (∑ a : Fin N, gMat i a ^ 2) * ((υ : ℝ) / (N : ℝ)) =
          ((υ : ℝ) * (weightedSumSqVec 0 p G : ℝ)) /
            ((N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dg : ℝ)) := by
      dsimp [pVec, gMat]
      have hterm (i : Fin K) :
          (p.getD i.1 0 : ℝ) / (Dp : ℝ) *
              (∑ a : Fin N, (((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) / (Dg : ℝ)) ^ 2) *
              ((υ : ℝ) / (N : ℝ)) =
            (υ : ℝ) * ((p.getD i.1 0 : ℝ) *
              ∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) ^ 2) /
              ((N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dg : ℝ)) := by
        simp_rw [div_pow, ← Finset.sum_div]
        rw [show (Dg : ℝ) ^ 2 = (Dg : ℝ) * (Dg : ℝ) by ring]
        ring
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
      congr 2
      exact_mod_cast hnat_eq
    have hden_pos : (0 : ℝ) < (N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dg : ℝ) := by positivity
    have hB_real : ((υ : ℝ) * (weightedSumSqVec 0 p G : ℝ)) * (denB : ℝ) ≤
        (numB : ℝ) * ((N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dg : ℝ)) := by
      exact_mod_cast hB_nat
    rw [hsum_eq, div_le_iff₀ hden_pos, div_mul_eq_mul_div, le_div_iff₀ hdenB_pos]
    exact hB_real
  have hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin K, pVec i * (∑ a : Fin N, gMat i a * hMat i ⟨j.1 + a.1, by omega⟩) *
        ((υ : ℝ) / (N : ℝ)) := by
    intro j
    have hj_nat := hconv j.1 j.2
    have hdot_eq :
        (∑ i : Fin p.length, p.getD i.1 0 *
          ∑ a : Fin (G.getD i.1 (.zero 0)).len,
            (G.getD i.1 (.zero 0)).toList.getD a.1 0 *
              (H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0) =
          ∑ i : Fin K, p.getD i.1 0 *
            ∑ a : Fin N, (G.getD i.1 (.zero 0)).toList.getD a.1 0 *
              (H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 := by
      rw [← sum_finCongr_nat hp_len.symm (fun i ↦
        p.getD i 0 * ∑ a : Fin (G.getD i (.zero 0)).len,
          (G.getD i (.zero 0)).toList.getD a.1 0 *
            (H.getD i (.zero 0)).toList.getD (j.1 + a.1) 0)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      exact sum_finCongr_nat (hG_row_len i)
        (fun a ↦ (G.getD i.1 (.zero 0)).toList.getD a 0 *
          (H.getD i.1 (.zero 0)).toList.getD (j.1 + a) 0)
    rw [hdot_eq] at hj_nat
    have hj_real : (N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dh : ℝ) ≤
        (υ : ℝ) * ∑ i : Fin K, (p.getD i.1 0 : ℝ) *
          ∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) *
            ((H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 : ℝ) := by
      exact_mod_cast hj_nat
    have hden_pos : (0 : ℝ) < (N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dh : ℝ) := by positivity
    have hrhs_eq :
        ∑ i : Fin K, pVec i * (∑ a : Fin N, gMat i a * hMat i ⟨j.1 + a.1, by omega⟩) *
            ((υ : ℝ) / (N : ℝ)) =
          ((υ : ℝ) * ∑ i : Fin K, (p.getD i.1 0 : ℝ) *
            ∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) *
              ((H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 : ℝ)) /
            ((N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dh : ℝ)) := by
      dsimp [pVec, gMat, hMat]
      have hterm (i : Fin K) :
          (p.getD i.1 0 : ℝ) / (Dp : ℝ) *
              (∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) / (Dg : ℝ) *
                (((H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 : ℝ) / (Dh : ℝ))) *
              ((υ : ℝ) / (N : ℝ)) =
            (υ : ℝ) * ((p.getD i.1 0 : ℝ) *
              ∑ a : Fin N, ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) *
                ((H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 : ℝ)) /
              ((N : ℝ) * (Dp : ℝ) * (Dg : ℝ) * (Dh : ℝ)) := by
        have hin (a : Fin N) :
            ((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) / (Dg : ℝ) *
                (((H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 : ℝ) / (Dh : ℝ)) =
              (((G.getD i.1 (.zero 0)).toList.getD a.1 0 : ℝ) *
                ((H.getD i.1 (.zero 0)).toList.getD (j.1 + a.1) 0 : ℝ)) /
                ((Dg : ℝ) * (Dh : ℝ)) := by
          ring
        simp_rw [hin, ← Finset.sum_div]
        ring
      simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hrhs_eq, one_le_div hden_pos]
    exact hj_real
  exact isStrongWTTriple_of_discrete_matrices hK hN hυ_pos hα_pos hβ_pos hp_nonneg hp_sum hH_mid
    hG_norm hG_nonneg hH_nonneg hA_le hB_le hconv_grid

end Papers.arxiv_2610_36207

end Soundness
