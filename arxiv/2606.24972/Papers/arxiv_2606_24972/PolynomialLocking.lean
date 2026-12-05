module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.CarriesWindows
public import PaperLib.Algebra.Polynomial.DividedDifference
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Word Carry Recurrence, Binomial Vandermonde Determinants, and Polynomial Locking

This module establishes the algebraic carry-graph recurrence along gap words, degree and
denominator-clearing invariance along `graphStep` and `graphWalk`, binomial-Vandermonde determinant
identities and Cramer-rule denominator bounds, and polynomial locking on repeated gap-word prefix
occurrences, following `arXiv:2606.24972v4` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.24972».wordCorrectionPoly`,
  `Papers.«arxiv-2606.24972».graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly`,
  `Papers.«arxiv-2606.24972».carrySeq_word_recurrence`,
  `Papers.«arxiv-2606.24972».carrySeq_eq_eval_graphWalk`: word-level carry correction polynomial
  $F_p$, closed-form `graphWalk` identity, and carry recurrence $R_y + Q F_p(y) = b^G R_x$.
- `Papers.«arxiv-2606.24972».det_ringChoose_mul_prod_factorial`,
  `Papers.«arxiv-2606.24972».det_ringChoose_bounds_and_cramer`,
  `Papers.«arxiv-2606.24972».det_augmented_ringChoose_eq_zero`: binomial Vandermonde determinant
  formula, Cramer-rule interpolant bounds, and augmented carry-determinant vanishing.
- `Papers.«arxiv-2606.24972».exists_lockedGraph_of_word_recurrence`,
  `Papers.«arxiv-2606.24972».exists_lockedGraph`: unique polynomial locking on repeated prefix
  occurrences.

## Source correspondence

- `EP260_v5.tex`, lines 440–492 (`arXiv:2606.24972v4`).

-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Word carry recurrence and graph walk algebra -/

/-- Word-level carry correction polynomial
$F_p(y) = \sum_{j=1}^r b^{G - G_j} w(y - (G - G_j))$ associated to a gap word `gs`. -/
noncomputable def wordCorrectionPoly (b : ℕ) (w : ℚ[X]) (gs : List ℕ) : ℚ[X] :=
  gs.foldl (fun (F : ℚ[X]) (g : ℕ) ↦ ((b : ℚ) ^ g) • F.comp (X - C (g : ℚ)) + w) 0

/-- Unfolding identity for `wordCorrectionPoly`. -/
theorem wordCorrectionPoly_def (b : ℕ) (w : ℚ[X]) (gs : List ℕ) :
    wordCorrectionPoly b w gs =
      gs.foldl (fun (F : ℚ[X]) (g : ℕ) ↦ ((b : ℚ) ^ g) • F.comp (X - C (g : ℚ)) + w) 0 := by
  rfl

/-- Correction polynomial of the empty gap word vanishes. -/
@[simp]
theorem wordCorrectionPoly_nil (b : ℕ) (w : ℚ[X]) : wordCorrectionPoly b w [] = 0 := by rfl

/-- Appending a single gap `g` transforms `wordCorrectionPoly` by $F \mapsto b^g F(X - g) + w$. -/
@[simp]
theorem wordCorrectionPoly_snoc (b : ℕ) (w : ℚ[X]) (gs : List ℕ) (g : ℕ) :
    wordCorrectionPoly b w (gs ++ [g]) =
      ((b : ℚ) ^ g) • (wordCorrectionPoly b w gs).comp (X - C (g : ℚ)) + w := by
  rw [wordCorrectionPoly_def, wordCorrectionPoly_def, List.foldl_append]; rfl

/-- Prepending a gap `g` shifts `w` by the remaining span of `gs`. -/
theorem wordCorrectionPoly_cons (b : ℕ) (w : ℚ[X]) (g : ℕ) (gs : List ℕ) :
    wordCorrectionPoly b w (g :: gs) =
      ((b : ℚ) ^ wordSpan gs) • w.comp (X - C (wordSpan gs : ℚ)) +
        wordCorrectionPoly b w gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    rw [show g :: ([] : List ℕ) = [] ++ [g] from rfl, wordCorrectionPoly_snoc,
      wordCorrectionPoly_nil, wordSpan_nil]
    simp
  | append_singleton gs h ih =>
    rw [show g :: (gs ++ [h]) = (g :: gs) ++ [h] from rfl, wordCorrectionPoly_snoc, ih,
      wordCorrectionPoly_snoc, wordSpan_append]
    simp only [wordSpan_cons, wordSpan_nil, add_zero]
    rw [Polynomial.add_comp, Polynomial.smul_comp, Polynomial.comp_assoc]
    have hsub : (X - C (wordSpan gs : ℚ)).comp (X - C (h : ℚ)) =
        X - C ((wordSpan gs + h : ℕ) : ℚ) := by simp [sub_eq_add_neg, add_assoc]
    rw [hsub, smul_add, smul_smul, ← pow_add, add_comm h (wordSpan gs)]; abel

/-- Explicit sum expansion $F_p(y) = \sum_{j=1}^r b^{G - G_j} w(y - (G - G_j))$ of
`wordCorrectionPoly`. -/
theorem eval_wordCorrectionPoly (b : ℕ) (w : ℚ[X]) (gs : List ℕ) (y : ℚ) :
    (wordCorrectionPoly b w gs).eval y =
      ∑ j : Fin gs.length,
        (b : ℚ) ^ (wordSpan gs - wordSpan (gs.take (j.val + 1))) *
          w.eval (y - ((wordSpan gs - wordSpan (gs.take (j.val + 1)) : ℕ) : ℚ)) := by
  induction gs using List.reverseRecOn generalizing y with
  | nil => simp
  | append_singleton gs g ih =>
    rw [wordCorrectionPoly_snoc]
    simp only [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul]
    rw [ih (y - (g : ℚ)), Finset.mul_sum]
    have hlen : (gs ++ [g]).length = gs.length + 1 := by simp
    let e : Fin (gs.length + 1) ≃ Fin (gs ++ [g]).length := (Fin.castOrderIso hlen).symm.toEquiv
    have he_val : ∀ x : Fin (gs.length + 1), (e x).val = x.val := fun _ ↦ rfl
    rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
    simp only [he_val, Fin.val_castSucc, Fin.val_last]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htake : (gs ++ [g]).take (j.val + 1) = gs.take (j.val + 1) :=
        List.take_append_of_le_length (Nat.succ_le_of_lt j.isLt)
      have hle : wordSpan (gs.take (j.val + 1)) ≤ wordSpan gs := by
        have hsplit := congr_arg wordSpan (List.take_append_drop (j.val + 1) gs)
        rw [wordSpan_append] at hsplit; omega
      have hspan : wordSpan (gs ++ [g]) - wordSpan ((gs ++ [g]).take (j.val + 1)) =
          (wordSpan gs - wordSpan (gs.take (j.val + 1))) + g := by
        rw [htake, wordSpan_append, wordSpan_cons, wordSpan_nil, add_zero]; omega
      have hy_eq : y - (g : ℚ) - ((wordSpan gs - wordSpan (gs.take (j.val + 1)) : ℕ) : ℚ) =
          y - ((wordSpan gs - wordSpan (gs.take (j.val + 1)) + g : ℕ) : ℚ) := by
        push_cast; ring
      rw [hspan, pow_add, hy_eq]; ring
    · have htake : (gs ++ [g]).take (gs.length + 1) = gs ++ [g] := by
        rw [← hlen, List.take_length]
      rw [htake, Nat.sub_self, pow_zero, one_mul, Nat.cast_zero, sub_zero]

private theorem natDegree_comp_X_sub_C_le {P : ℚ[X]} {d : ℕ} (hP : P.natDegree ≤ d) (c : ℚ) :
    (P.comp (X - C c)).natDegree ≤ d :=
  Polynomial.natDegree_comp_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one]; exact hP)

/-- Degree bound $\deg F_p \le d$ whenever $\deg w \le d$. -/
theorem natDegree_wordCorrectionPoly_le (b : ℕ) {w : ℚ[X]} {d : ℕ} (hw : w.natDegree ≤ d)
    (gs : List ℕ) : (wordCorrectionPoly b w gs).natDegree ≤ d := by
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [wordCorrectionPoly_snoc]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_smul_le _ _).trans (natDegree_comp_X_sub_C_le ih _)) hw)

private theorem comp_X_sub_C_nat_mem_intValuedInt {P : ℚ[X]} (hP : P ∈ Polynomial.intValuedInt)
    (g : ℕ) : P.comp (X - C (g : ℚ)) ∈ Polynomial.intValuedInt := by
  have hg : (C (g : ℚ) : ℚ[X]) ∈ Polynomial.intValuedInt := by simp
  exact Polynomial.comp_mem_intValued hP (Subalgebra.sub_mem _ Polynomial.X_mem_intValued hg)

private theorem intCast_smul_mem_intValuedInt {P : ℚ[X]} (c : ℤ)
    (hP : P ∈ Polynomial.intValuedInt) : (c : ℚ) • P ∈ Polynomial.intValuedInt := by
  rw [Algebra.smul_def, Polynomial.algebraMap_eq]
  exact Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued (S := ℚ) c) hP

/-- If $w$ is integer-valued on $\mathbb{Z}$, then `wordCorrectionPoly b w gs` is integer-valued
on $\mathbb{Z}$. -/
theorem wordCorrectionPoly_mem_intValuedInt (b : ℕ) {w : ℚ[X]} (hw : w ∈ Polynomial.intValuedInt)
    (gs : List ℕ) : wordCorrectionPoly b w gs ∈ Polynomial.intValuedInt := by
  induction gs using List.reverseRecOn with
  | nil => rw [wordCorrectionPoly_nil]; exact Subalgebra.zero_mem _
  | append_singleton gs g ih =>
    rw [wordCorrectionPoly_snoc]
    have hpow : ((b : ℚ) ^ g) • (wordCorrectionPoly b w gs).comp (X - C (g : ℚ)) ∈
        Polynomial.intValuedInt := by
      simpa using intCast_smul_mem_intValuedInt ((b ^ g : ℕ) : ℤ)
        (comp_X_sub_C_nat_mem_intValuedInt ih g)
    exact Subalgebra.add_mem _ hpow hw

/-- Closed-form expression of `graphWalk` in terms of the total span $G$ and
`wordCorrectionPoly`. -/
theorem graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly (b Q : ℕ) (w P : ℚ[X]) (gs : List ℕ) :
    graphWalk b Q w P gs =
      ((b : ℚ) ^ wordSpan gs) • P.comp (X - C (wordSpan gs : ℚ)) -
        (Q : ℚ) • wordCorrectionPoly b w gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [wordCorrectionPoly_nil]
  | append_singleton gs g ih =>
    rw [graphWalk_append, graphWalk_cons, graphWalk_nil, ih, graphStep_def,
      wordCorrectionPoly_snoc, wordSpan_append, wordSpan_cons, wordSpan_nil, add_zero,
      Polynomial.sub_comp, Polynomial.smul_comp, Polynomial.smul_comp, Polynomial.comp_assoc]
    have hsub : (X - C (wordSpan gs : ℚ)).comp (X - C (g : ℚ)) =
        X - C ((wordSpan gs + g : ℕ) : ℚ) := by simp [sub_eq_add_neg, add_assoc]
    rw [hsub]; ext k
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul, pow_add, Nat.cast_add]; ring

/-- Single-gap carry-graph transform preserves degree bound $\le d$. -/
theorem natDegree_graphStep_le (b Q : ℕ) {w P : ℚ[X]} {d : ℕ} (hw : w.natDegree ≤ d)
    (hP : P.natDegree ≤ d) (g : ℕ) : (graphStep b Q w P g).natDegree ≤ d := by
  rw [graphStep_def]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_smul_le _ _).trans (natDegree_comp_X_sub_C_le hP _))
    ((Polynomial.natDegree_smul_le _ _).trans hw))

/-- Iterated carry-graph walk preserves degree bound $\le d$. -/
theorem natDegree_graphWalk_le (b Q : ℕ) {w P : ℚ[X]} {d : ℕ} (hw : w.natDegree ≤ d)
    (hP : P.natDegree ≤ d) (gs : List ℕ) : (graphWalk b Q w P gs).natDegree ≤ d := by
  induction gs generalizing P with
  | nil => simp [hP]
  | cons g gs ih => rw [graphWalk_cons]; exact ih (natDegree_graphStep_le b Q hw hP g)

/-- Clearing integer denominator $T$ is preserved across a single `graphStep`. -/
theorem intValuedInt_smul_graphStep (b Q : ℕ) {w P : ℚ[X]} {T : ℤ}
    (hw : w ∈ Polynomial.intValuedInt) (hP : (T : ℚ) • P ∈ Polynomial.intValuedInt) (g : ℕ) :
    (T : ℚ) • graphStep b Q w P g ∈ Polynomial.intValuedInt := by
  rw [graphStep_def, smul_sub]
  have h1 : (T : ℚ) • (((b : ℚ) ^ g) • P.comp (X - C (g : ℚ))) =
      (((b ^ g : ℕ) : ℤ) : ℚ) • (((T : ℚ) • P).comp (X - C (g : ℚ))) := by
    rw [Polynomial.smul_comp, smul_comm]; push_cast; rfl
  have h2 : (T : ℚ) • ((Q : ℚ) • w) = ((T * (Q : ℤ) : ℤ) : ℚ) • w := by
    rw [smul_smul]; push_cast; rfl
  rw [h1, h2]
  exact Subalgebra.sub_mem _
    (intCast_smul_mem_intValuedInt ((b ^ g : ℕ) : ℤ) (comp_X_sub_C_nat_mem_intValuedInt hP g))
    (intCast_smul_mem_intValuedInt (T * (Q : ℤ)) hw)

/-- Clearing integer denominator $T$ is preserved along any `graphWalk`. -/
theorem intValuedInt_smul_graphWalk (b Q : ℕ) {w P : ℚ[X]} {T : ℤ}
    (hw : w ∈ Polynomial.intValuedInt) (hP : (T : ℚ) • P ∈ Polynomial.intValuedInt)
    (gs : List ℕ) : (T : ℚ) • graphWalk b Q w P gs ∈ Polynomial.intValuedInt := by
  induction gs generalizing P with
  | nil => simpa using hP
  | cons g gs ih => rw [graphWalk_cons]; exact ih (intValuedInt_smul_graphStep b Q hw hP g)

/-- Adding $a_k$ to the span of `windowWord S k r` reaches $a_{k+r}$. -/
theorem supportEnum_add_wordSpan_windowWord {S : Set ℕ} (hS : S.Infinite) (k r : ℕ) :
    supportEnum S k + wordSpan (windowWord S k r) = supportEnum S (k + r) := by
  have hle : supportEnum S k ≤ supportEnum S (k + r) :=
    (supportEnum_strictMono hS).monotone (Nat.le_add_right k r)
  rw [wordSpan_windowWord hS k r, windowSpan_def]
  omega

private theorem carrySeq_supportGap {b : ℕ} (hb : 2 ≤ b) (Q : ℕ) (w : ℚ[X]) {S : Set ℕ}
    (hS : S.Infinite) (k : ℕ) :
    carrySeq b Q w S (supportEnum S (k + 1)) +
        (Q : ℝ) * Rat.cast (w.eval ((supportEnum S (k + 1) : ℕ) : ℚ)) =
      (b : ℝ) ^ supportGap S k * carrySeq b Q w S (supportEnum S k) := by
  classical
  have hg_pos := supportGap_pos hS k
  have hadd := supportEnum_add_supportGap hS k
  have hquiet : ∀ t : ℕ, t < supportGap S k →
      carrySeq b Q w S (supportEnum S k + t) =
        (b : ℝ) ^ t * carrySeq b Q w S (supportEnum S k) := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hnot : (supportEnum S k + t) + 1 ∉ S :=
        notMem_Ioo_supportEnum hS k (by omega) (by omega)
      have hstep := carrySeq_succ hb Q w S (supportEnum S k + t)
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, sub_zero,
        ih (Nat.lt_of_succ_lt ht)] at hstep
      rw [show supportEnum S k + (t + 1) = (supportEnum S k + t) + 1 by omega, hstep, pow_succ']
      ring
  have hlast : (supportEnum S k + (supportGap S k - 1)) + 1 = supportEnum S (k + 1) := by omega
  have hstep := carrySeq_succ hb Q w S (supportEnum S k + (supportGap S k - 1))
  rw [hlast, ite_eq_left_iff.mpr fun h ↦ (h (supportEnum_mem hS (k + 1))).elim,
    hquiet (supportGap S k - 1) (by omega)] at hstep
  have hpow : (b : ℝ) * ((b : ℝ) ^ (supportGap S k - 1) * carrySeq b Q w S (supportEnum S k)) =
      (b : ℝ) ^ supportGap S k * carrySeq b Q w S (supportEnum S k) := by
    conv_rhs => rw [← Nat.sub_add_cancel hg_pos, pow_succ']
    ring
  linarith

/-- Word-level carry recurrence $R_y + Q F_p(y) = b^G R_x$ for $x = a_k$,
`gs = windowWord S k r`, and $y = x + G = a_{k+r}$. -/
theorem carrySeq_word_recurrence {b : ℕ} (hb : 2 ≤ b) (Q : ℕ) (w : ℚ[X]) {S : Set ℕ}
    (hS : S.Infinite) (k r : ℕ) :
    carrySeq b Q w S (supportEnum S k + wordSpan (windowWord S k r)) +
        (Q : ℝ) *
          Rat.cast
            ((wordCorrectionPoly b w (windowWord S k r)).eval
              ((supportEnum S k + wordSpan (windowWord S k r) : ℕ) : ℚ)) =
      (b : ℝ) ^ wordSpan (windowWord S k r) * carrySeq b Q w S (supportEnum S k) := by
  induction r with
  | zero => simp [windowWord_def, wordCorrectionPoly_nil]
  | succ r ih =>
    have hsnoc : windowWord S k (r + 1) = windowWord S k r ++ [supportGap S (k + r)] := by
      rw [windowWord_def, windowWord_def, List.range_succ, List.map_append]; rfl
    set gs := windowWord S k r
    set g := supportGap S (k + r)
    have hy := supportEnum_add_wordSpan_windowWord hS k r
    have hy' : supportEnum S k + wordSpan (gs ++ [g]) = supportEnum S (k + r + 1) := by
      rw [wordSpan_append, wordSpan_cons, wordSpan_nil, add_zero, ← add_assoc, hy,
        supportEnum_add_supportGap hS (k + r)]
    rw [hsnoc, hy', wordCorrectionPoly_snoc]
    have hsub_y : ((supportEnum S (k + r + 1) : ℕ) : ℚ) - (g : ℚ) =
        ((supportEnum S k + wordSpan gs : ℕ) : ℚ) := by
      have h1 := supportEnum_add_supportGap hS (k + r)
      rw [hy, ← h1, Nat.cast_add]; ring
    simp only [Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, smul_eq_mul, hsub_y,
      Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    have hstep := carrySeq_supportGap hb Q w hS (k + r)
    calc
      carrySeq b Q w S (supportEnum S (k + r + 1)) +
          (Q : ℝ) * ((b : ℝ) ^ g * Rat.cast ((wordCorrectionPoly b w gs).eval
            ((supportEnum S k + wordSpan gs : ℕ) : ℚ)) +
            Rat.cast (w.eval ((supportEnum S (k + r + 1) : ℕ) : ℚ)))
        = (carrySeq b Q w S (supportEnum S (k + r + 1)) +
            (Q : ℝ) * Rat.cast (w.eval ((supportEnum S (k + r + 1) : ℕ) : ℚ))) +
          (b : ℝ) ^ g * ((Q : ℝ) * Rat.cast ((wordCorrectionPoly b w gs).eval
            ((supportEnum S k + wordSpan gs : ℕ) : ℚ))) := by ring
      _ = (b : ℝ) ^ g * (carrySeq b Q w S (supportEnum S k + wordSpan gs) +
            (Q : ℝ) * Rat.cast ((wordCorrectionPoly b w gs).eval
              ((supportEnum S k + wordSpan gs : ℕ) : ℚ))) := by rw [hstep, ← hy]; ring
      _ = (b : ℝ) ^ wordSpan (gs ++ [g]) * carrySeq b Q w S (supportEnum S k) := by
            rw [ih, wordSpan_append, wordSpan_cons, wordSpan_nil, add_zero, pow_add]; ring

/-- If $R_x = P(x)$ at $x = a_k$, then after `gs = windowWord S k r` the carry value at
$y = x + G$ lies on the transformed graph `graphWalk b Q w P gs`. -/
theorem carrySeq_eq_eval_graphWalk {b : ℕ} (hb : 2 ≤ b) (Q : ℕ) (w P : ℚ[X]) {S : Set ℕ}
    (hS : S.Infinite) (k r : ℕ)
    (hx : carrySeq b Q w S (supportEnum S k) = Rat.cast (P.eval ((supportEnum S k : ℕ) : ℚ))) :
    carrySeq b Q w S (supportEnum S k + wordSpan (windowWord S k r)) =
      Rat.cast
        ((graphWalk b Q w P (windowWord S k r)).eval
          ((supportEnum S k + wordSpan (windowWord S k r) : ℕ) : ℚ)) := by
  have hrec := carrySeq_word_recurrence hb Q w hS k r
  rw [hx] at hrec
  rw [graphWalk_eq_pow_smul_comp_sub_wordCorrectionPoly]
  set G := wordSpan (windowWord S k r)
  have hsub : ((supportEnum S k + G : ℕ) : ℚ) - (G : ℚ) = ((supportEnum S k : ℕ) : ℚ) := by
    push_cast; ring
  simp only [Polynomial.eval_sub, Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_C, smul_eq_mul, hsub, Rat.cast_sub, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_natCast]
  linarith

/-! ### Binomial Vandermonde determinant and polynomial locking -/

/-- Binomial Vandermonde determinant identity
$\det(\binom{y_i}{j})_{0 \le i, j \le d} \cdot \prod_{j=1}^d j! =
  \prod_{0 \le i < j \le d} (y_j - y_i)$. -/
theorem det_ringChoose_mul_prod_factorial {d : ℕ} (y : Fin (d + 1) → ℤ) :
    (((Matrix.of fun i j : Fin (d + 1) ↦ Ring.choose (y i) j.val).det : ℤ) : ℚ) *
        ∏ j ∈ Finset.Icc 1 d, (j.factorial : ℚ) =
      ((Lagrange.vandermondeProd y : ℤ) : ℚ) := by
  let x : Fin (d + 1) → ℚ := fun i ↦ (y i : ℚ)
  let M_Q : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    Matrix.of fun i j ↦ (binomialPoly j.val).eval (x i)
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℚ :=
    Matrix.of fun k j ↦ (binomialPoly j.val).coeff k.val
  have hM_cast :
      (((Matrix.of fun i j : Fin (d + 1) ↦ Ring.choose (y i) j.val).det : ℤ) : ℚ) = M_Q.det := by
    have hmat : ((Matrix.of fun i j : Fin (d + 1) ↦ Ring.choose (y i) j.val).map
        (Int.castRingHom ℚ)) = M_Q := by
      ext i j; simp [M_Q, x, eval_intCast_binomialPoly]
    rw [← hmat]; exact RingHom.map_det (Int.castRingHom ℚ) _
  have hmul : M_Q = Matrix.vandermonde x * U := by
    ext i j
    simp only [M_Q, U, Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply]
    have hdeg : (binomialPoly j.val).natDegree < d + 1 := by
      rw [natDegree_binomialPoly]; exact j.isLt
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hU_tri : U.BlockTriangular id := fun k j hjk ↦ by
    simp only [U, Matrix.of_apply]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_binomialPoly]; exact hjk)
  have hU_det : U.det = ∏ j : Fin (d + 1), (j.val.factorial : ℚ)⁻¹ := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    exact Finset.prod_congr rfl fun j _ ↦ by simp [U, coeff_binomialPoly_self]
  have hprod_eq : (∏ j : Fin (d + 1), (j.val.factorial : ℚ)) =
      ∏ j ∈ Finset.Icc 1 d, (j.factorial : ℚ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ (j.factorial : ℚ)) (d + 1)]
    have hsplit : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert (by simp)]; simp
  have hprod_ne : (∏ j ∈ Finset.Icc 1 d, (j.factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hvand : (Matrix.vandermonde x).det = ((Lagrange.vandermondeProd y : ℤ) : ℚ) := by
    rw [← Lagrange.vandermondeProd_eq_det_vandermonde]; simp [Lagrange.vandermondeProd_apply, x]
  rw [hM_cast, hmul, Matrix.det_mul, mul_assoc, hU_det, Finset.prod_inv_distrib, hprod_eq,
    inv_mul_cancel₀ hprod_ne, mul_one, hvand]

private theorem vandermondeProd_pos_and_le_pow {d W : ℕ} {y : Fin (d + 1) → ℤ}
    (hy : StrictMono y) (hW : y (Fin.last d) - y 0 ≤ (W : ℤ)) :
    1 ≤ Lagrange.vandermondeProd y ∧ Lagrange.vandermondeProd y ≤ (W : ℤ) ^ triangularDim d := by
  have hpos : 0 < Lagrange.vandermondeProd y := by
    rw [Lagrange.vandermondeProd_apply]
    refine Finset.prod_pos fun r _ ↦ Finset.prod_pos fun s hs ↦ ?_
    have hlt := hy (Finset.mem_filter.mp hs).2; omega
  refine ⟨by omega, ?_⟩
  by_cases hd : d = 0
  · subst hd
    have hcard : Lagrange.vandermondeProd y = 1 := by
      rw [Lagrange.vandermondeProd_apply]
      exact Finset.prod_eq_one fun r _ ↦ Finset.prod_eq_one fun s hs ↦
        absurd (Finset.mem_filter.mp hs).2 (by omega)
    rw [hcard, triangularDim_def]; norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    have habs := Lagrange.abs_vandermondeProd_le_pow (K := k) hy.monotone
      (by exact_mod_cast hW : (y (Fin.last (k + 1)) : ℝ) - (y 0 : ℝ) ≤ (W : ℝ))
    have hexp : (k + 2) * (k + 1) / 2 = triangularDim (k + 1) := by
      rw [triangularDim_def, Nat.mul_comm]
    rw [hexp, abs_of_pos (by exact_mod_cast hpos)] at habs
    exact_mod_cast habs

/-- Bounds $1 \le T \le W^s$ on the binomial Vandermonde determinant and Cramer-rule denominator
clearing $T P \in \mathrm{Int}_d(\mathbb{Z})$ for the degree-$\le d$ interpolant at $d+1$ sorted
integers. -/
theorem det_ringChoose_bounds_and_cramer {d W : ℕ} {y : Fin (d + 1) → ℤ} (hy : StrictMono y)
    (hW : y (Fin.last d) - y 0 ≤ (W : ℤ)) (R_val : Fin (d + 1) → ℤ) :
    let T : ℤ := (Matrix.of fun i j : Fin (d + 1) ↦ Ring.choose (y i) j.val).det
    let P : ℚ[X] :=
      Lagrange.interpolate Finset.univ (fun i : Fin (d + 1) ↦ (y i : ℚ))
        (fun i : Fin (d + 1) ↦ (R_val i : ℚ))
    1 ≤ T ∧ T ≤ (W : ℤ) ^ triangularDim d ∧ P.natDegree ≤ d ∧
      (∀ i : Fin (d + 1), P.eval (y i : ℚ) = (R_val i : ℚ)) ∧
      (T : ℚ) • P ∈ Polynomial.intValuedInt := by
  intro T P
  have hdet_int : T * ∏ j ∈ Finset.Icc 1 d, (j.factorial : ℤ) = Lagrange.vandermondeProd y := by
    exact_mod_cast det_ringChoose_mul_prod_factorial y
  have hfac_pos : (1 : ℤ) ≤ ∏ j ∈ Finset.Icc 1 d, (j.factorial : ℤ) := by
    have hp : (0 : ℤ) < ∏ j ∈ Finset.Icc 1 d, (j.factorial : ℤ) :=
      Finset.prod_pos fun j _ ↦ by exact_mod_cast Nat.factorial_pos j
    omega
  obtain ⟨hv_pos, hv_le⟩ := vandermondeProd_pos_and_le_pow hy hW
  have hT_pos : 1 ≤ T := by
    by_contra hle; push Not at hle
    have hnp : T * ∏ j ∈ Finset.Icc 1 d, (j.factorial : ℤ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega : T ≤ 0) (by omega)
    omega
  have hT_le : T ≤ (W : ℤ) ^ triangularDim d := by
    have := mul_le_mul_of_nonneg_left hfac_pos (by omega : 0 ≤ T); linarith
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := Matrix.of fun i j ↦ Ring.choose (y i) j.val
  let c : Fin (d + 1) → ℤ := M.adjugate.mulVec R_val
  let Q_poly : ℚ[X] := ∑ j : Fin (d + 1), C (c j : ℚ) * binomialPoly j.val
  let P₀ : ℚ[X] := ((T : ℚ)⁻¹) • Q_poly
  have hT_ne : (T : ℚ) ≠ 0 := by exact_mod_cast (by omega : T ≠ 0)
  have hQ_int : Q_poly ∈ Polynomial.intValuedInt :=
    Subalgebra.sum_mem _ fun j _ ↦
      Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued (S := ℚ) (c j))
        (binomialPoly_mem_intValuedInt j.val)
  have hQ_deg : Q_poly.natDegree ≤ d :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [natDegree_binomialPoly]; exact Nat.le_of_lt_succ j.isLt)
  have hP₀_deg : P₀.natDegree ≤ d := (Polynomial.natDegree_smul_le _ _).trans hQ_deg
  have hMc : M.mulVec c = T • R_val := by
    dsimp [c]; rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hP₀_eval : ∀ i : Fin (d + 1), P₀.eval (y i : ℚ) = (R_val i : ℚ) := fun i ↦ by
    have hQi : Q_poly.eval (y i : ℚ) = (T : ℚ) * (R_val i : ℚ) := by
      dsimp [Q_poly]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        eval_intCast_binomialPoly]
      have hi_q : (∑ j : Fin (d + 1), ((Ring.choose (y i) j.val : ℤ) : ℚ) * (c j : ℚ)) =
          (T : ℚ) * (R_val i : ℚ) := by exact_mod_cast congr_fun hMc i
      rw [← hi_q]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp [P₀, hQi, inv_mul_cancel_left₀ hT_ne]
  have hinj : Set.InjOn (fun i : Fin (d + 1) ↦ (y i : ℚ)) (Finset.univ : Finset (Fin (d + 1))) :=
    (Int.cast_injective.comp hy.injective).injOn
  have hdeg_lt : P₀.degree < ↑((Finset.univ : Finset (Fin (d + 1))).card) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP₀_deg))
  have hP_eq : P = P₀ :=
    (Lagrange.eq_interpolate_of_eval_eq _ hinj hdeg_lt fun i _ ↦ hP₀_eval i).symm
  rw [hP_eq]
  refine ⟨hT_pos, hT_le, hP₀_deg, hP₀_eval, ?_⟩
  have hTP₀ : (T : ℚ) • P₀ = Q_poly := by
    dsimp [P₀]; rw [smul_smul, mul_inv_cancel₀ hT_ne, one_smul]
  rwa [hTP₀]

/-- Augmented $(d+2) \times (d+2)$ binomial-carry determinant vanishes whenever each row satisfies
$b^G \mid R_{y_i} + Q F_p(y_i)$ and $(d+2) B_R W^s < b^G$. -/
theorem det_augmented_ringChoose_eq_zero {b d G W : ℕ} {B_R : ℝ} {F_Q : ℚ[X]}
    (hFQ_int : F_Q ∈ Polynomial.intValuedInt) (hFQ_deg : F_Q.natDegree ≤ d)
    {y R_y : Fin (d + 2) → ℤ} (hy : StrictMono y)
    (hW : y (Fin.last (d + 1)) - y 0 ≤ (W : ℤ))
    (hBR : ∀ i : Fin (d + 2), |(R_y i : ℝ)| ≤ B_R)
    (hdvd : ∀ i : Fin (d + 2),
      ∃ R_x : ℤ, (R_y i : ℚ) + F_Q.eval (y i : ℚ) = ((b : ℚ) ^ G) * (R_x : ℚ))
    (hgap : (d + 2 : ℝ) * B_R * (W : ℝ) ^ triangularDim d < (b : ℝ) ^ G) :
    (Matrix.of fun i j : Fin (d + 2) ↦
      if j = Fin.last (d + 1) then R_y i else Ring.choose (y i) j.val).det = 0 := by
  let A_mat : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
    Matrix.of fun i j ↦ if j = Fin.last (d + 1) then R_y i else Ring.choose (y i) j.val
  have hB_nonneg : 0 ≤ B_R := (abs_nonneg (R_y 0 : ℝ)).trans (hBR 0)
  have hc_ex := (mem_intValuedInt_iff_newtonCoeff hFQ_deg).mp hFQ_int
  choose c hc using fun k : Fin (d + 1) ↦ hc_ex k.val (Nat.le_of_lt_succ k.isLt)
  have hFQ_sum : F_Q = ∑ k : Fin (d + 1), C (c k : ℚ) * binomialPoly k.val := by
    rw [eq_sum_newtonCoeff_binomialPoly hFQ_deg, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← hc k]
  choose R_x hRx using hdvd
  have hRx_int : ∀ i : Fin (d + 2),
      R_y i + ∑ k : Fin (d + 1), Ring.choose (y i) k.val * c k =
        ((b : ℤ) ^ G) * R_x i := fun i ↦ by
    have hq := hRx i; rw [hFQ_sum] at hq
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      eval_intCast_binomialPoly] at hq
    exact_mod_cast (show ((R_y i + ∑ k : Fin (d + 1), Ring.choose (y i) k.val * c k : ℤ) : ℚ) =
      ((((b : ℤ) ^ G) * R_x i : ℤ) : ℚ) by
        push_cast; rw [← hq]; congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring)
  let E : Matrix (Fin (d + 2)) (Fin (d + 2)) ℤ :=
    Matrix.of fun k j ↦
      if k = j then 1
      else if hk : k.val < d + 1 ∧ j = Fin.last (d + 1) then c ⟨k.val, hk.1⟩ else 0
  have hE_tri : E.BlockTriangular id := fun k j hjk ↦ by
    have hkj : k ≠ j := ne_of_gt (show j < k from hjk)
    have hj_ne : j ≠ Fin.last (d + 1) := fun hj ↦ not_lt_of_ge (Fin.le_last k) (hj ▸ hjk)
    simp [E, hkj, hj_ne]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]; exact Finset.prod_eq_one fun k _ ↦ by simp [E]
  have hAE_eq : A_mat * E = A_mat.updateCol (Fin.last (d + 1)) (((b : ℤ) ^ G) • R_x) := by
    ext i j
    by_cases hj : j = Fin.last (d + 1)
    · subst hj; simp only [Matrix.mul_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ k : Fin (d + 1), A_mat i k.castSucc * E k.castSucc (Fin.last (d + 1))) =
          ∑ k : Fin (d + 1), Ring.choose (y i) k.val * c k :=
        Finset.sum_congr rfl fun k _ ↦ by
          simp [A_mat, E, Fin.castSucc_ne_last k, Nat.not_lt.mpr (Nat.le_of_lt_succ k.isLt)]
      have h2 : A_mat i (Fin.last (d + 1)) * E (Fin.last (d + 1)) (Fin.last (d + 1)) = R_y i := by
        simp [A_mat, E]
      rw [h1, h2, add_comm, hRx_int i]
    · simp only [Matrix.mul_apply, Matrix.updateCol_ne hj]
      rw [Finset.sum_eq_single j]
      · simp [E]
      · intro k _ hkj; simp [E, hkj, hj]
      · intro hj_mem; exact (hj_mem (Finset.mem_univ j)).elim
  have hdvd_det : ((b : ℤ) ^ G) ∣ A_mat.det :=
    ⟨(A_mat.updateCol (Fin.last (d + 1)) R_x).det, by
      rw [← mul_one A_mat.det, ← hE_det, ← Matrix.det_mul, hAE_eq, Matrix.det_updateCol_smul]⟩
  have habs_det : |(A_mat.det : ℝ)| ≤ (d + 2 : ℝ) * B_R * (W : ℝ) ^ triangularDim d := by
    rw [Matrix.det_succ_column A_mat (Fin.last (d + 1)), Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i : Fin (d + 2),
        |(((-1 : ℤ) ^ (i.val + (Fin.last (d + 1)).val) * A_mat i (Fin.last (d + 1)) *
            (A_mat.submatrix i.succAbove (Fin.last (d + 1)).succAbove).det : ℤ) : ℝ)| ≤
          B_R * (W : ℝ) ^ triangularDim d := fun i ↦ by
      have hminor_eq : A_mat.submatrix i.succAbove (Fin.last (d + 1)).succAbove =
          Matrix.of fun r k : Fin (d + 1) ↦ Ring.choose (y (i.succAbove r)) k.val := by
        ext r k; simp [A_mat, Fin.succAbove_last, Fin.castSucc_ne_last k]
      have hy_sub : StrictMono (fun r : Fin (d + 1) ↦ y (i.succAbove r)) :=
        hy.comp (Fin.strictMono_succAbove i)
      have hW_sub : y (i.succAbove (Fin.last d)) - y (i.succAbove 0) ≤ (W : ℤ) := by
        linarith [hy.monotone (Fin.le_last (i.succAbove (Fin.last d))),
          hy.monotone (Fin.zero_le (i.succAbove 0))]
      obtain ⟨hT1, hTW, -⟩ := det_ringChoose_bounds_and_cramer hy_sub hW_sub (fun _ ↦ 0)
      rw [Int.cast_mul, Int.cast_mul, hminor_eq, abs_mul, abs_mul]
      have hsign : |(((-1 : ℤ) ^ (i.val + (Fin.last (d + 1)).val) : ℤ) : ℝ)| = 1 := by simp
      have hcol : |(A_mat i (Fin.last (d + 1)) : ℝ)| ≤ B_R := by simpa [A_mat] using hBR i
      have hmin_abs : |(((Matrix.of fun r k : Fin (d + 1) ↦
          Ring.choose (y (i.succAbove r)) k.val).det : ℤ) : ℝ)| ≤
          (W : ℝ) ^ triangularDim d := by
        have hmin_nn : (0 : ℝ) ≤ (((Matrix.of fun r k : Fin (d + 1) ↦
            Ring.choose (y (i.succAbove r)) k.val).det : ℤ) : ℝ) := by
          exact_mod_cast (by linarith : (0 : ℤ) ≤ _)
        rw [abs_of_nonneg hmin_nn]; exact_mod_cast hTW
      rw [hsign, one_mul]; exact mul_le_mul hcol hmin_abs (abs_nonneg _) hB_nonneg
    calc
      ∑ i : Fin (d + 2),
          |(((-1 : ℤ) ^ (i.val + (Fin.last (d + 1)).val) * A_mat i (Fin.last (d + 1)) *
              (A_mat.submatrix i.succAbove (Fin.last (d + 1)).succAbove).det : ℤ) : ℝ)|
        ≤ ∑ _i : Fin (d + 2), B_R * (W : ℝ) ^ triangularDim d := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (d + 2 : ℝ) * B_R * (W : ℝ) ^ triangularDim d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rcases hdvd_det with ⟨k_mul, hk_mul⟩
  by_cases hk0 : k_mul = 0
  · change A_mat.det = 0; rw [hk_mul, hk0, mul_zero]
  · exfalso
    have hk_abs : (1 : ℝ) ≤ |(k_mul : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hge : (b : ℝ) ^ G ≤ |(A_mat.det : ℝ)| := by
      have hcast : (A_mat.det : ℝ) = (b : ℝ) ^ G * (k_mul : ℝ) := by exact_mod_cast hk_mul
      have hpow_nn : (0 : ℝ) ≤ (b : ℝ) ^ G := pow_nonneg (Nat.cast_nonneg b) G
      rw [hcast, abs_mul, abs_of_nonneg hpow_nn]
      nlinarith
    linarith

/-- Polynomial locking from the word carry recurrence: if `occ.card ≥ d + 2` occurrences of a
word of span $G$ lie in an interval of width $W$ with integral carries bounded by $B_R$ and
$(d+2) B_R W^s < b^G$, then all terminal points $y = x + G$ lie on a unique graph $P_p$ of degree
at most $d$ with $T_p P_p \in \mathrm{Int}_d(\mathbb{Z})$ and $1 \le T_p \le W^s$. -/
theorem exists_lockedGraph_of_word_recurrence {b Q d W : ℕ} {B_R : ℝ} {w : ℚ[X]} {S : Set ℕ}
    {gs : List ℕ} {occ : Finset ℕ}
    (hw_int : w ∈ Polynomial.intValuedInt) (hw_deg : w.natDegree ≤ d)
    (hcard : d + 2 ≤ occ.card)
    (hRy : ∀ x ∈ occ, ∃ R_y : ℤ,
      carrySeq b Q w S (x + wordSpan gs) = (R_y : ℝ) ∧ |(R_y : ℝ)| ≤ B_R)
    (hRx : ∀ x ∈ occ, ∃ R_x : ℤ, carrySeq b Q w S x = (R_x : ℝ))
    (hrec : ∀ x ∈ occ,
      carrySeq b Q w S (x + wordSpan gs) +
          (Q : ℝ) *
            Rat.cast ((wordCorrectionPoly b w gs).eval ((x + wordSpan gs : ℕ) : ℚ)) =
        (b : ℝ) ^ wordSpan gs * carrySeq b Q w S x)
    (hwidth : ∀ x₁ ∈ occ, ∀ x₂ ∈ occ, |(x₁ : ℤ) - (x₂ : ℤ)| ≤ (W : ℤ))
    (hgap : (d + 2 : ℝ) * B_R * (W : ℝ) ^ triangularDim d < (b : ℝ) ^ wordSpan gs) :
    ∃! P_p : ℚ[X],
      P_p.natDegree ≤ d ∧
        (∀ x ∈ occ,
          carrySeq b Q w S (x + wordSpan gs) =
            Rat.cast (P_p.eval ((x + wordSpan gs : ℕ) : ℚ))) ∧
        ∃ T_p : ℤ,
          1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
            (T_p : ℚ) • P_p ∈ Polynomial.intValuedInt := by
  classical
  set G := wordSpan gs
  let R_y_fn : ℕ → ℤ := fun x ↦ if hx : x ∈ occ then (hRy x hx).choose else 0
  have hRy_eq : ∀ x (hx : x ∈ occ), carrySeq b Q w S (x + G) = (R_y_fn x : ℝ) := fun x hx ↦ by
    simp only [R_y_fn, hx, ↓reduceDIte]; exact (hRy x hx).choose_spec.1
  have hRy_bd : ∀ x (hx : x ∈ occ), |(R_y_fn x : ℝ)| ≤ B_R := fun x hx ↦ by
    simp only [R_y_fn, hx, ↓reduceDIte]; exact (hRy x hx).choose_spec.2
  let F_Q : ℚ[X] := (Q : ℚ) • wordCorrectionPoly b w gs
  have hFQ_int : F_Q ∈ Polynomial.intValuedInt :=
    intCast_smul_mem_intValuedInt (Q : ℤ) (wordCorrectionPoly_mem_intValuedInt b hw_int gs)
  have hFQ_deg : F_Q.natDegree ≤ d :=
    (Polynomial.natDegree_smul_le _ _).trans (natDegree_wordCorrectionPoly_le b hw_deg gs)
  have hdvd_occ : ∀ x ∈ occ, ∃ R_x_val : ℤ,
      (R_y_fn x : ℚ) + F_Q.eval ((x + G : ℕ) : ℚ) = ((b : ℚ) ^ G) * (R_x_val : ℚ) := fun x hx ↦ by
    rcases hRx x hx with ⟨Rx_v, hRx_v⟩
    refine ⟨Rx_v, Rat.cast_injective (α := ℝ) ?_⟩
    have hr := hrec x hx
    rw [hRy_eq x hx, hRx_v] at hr
    simpa [F_Q, Polynomial.eval_smul, smul_eq_mul] using hr
  let e_occ : Fin occ.card ↪o ℕ := occ.orderEmbOfFin rfl
  let x₀ : Fin (d + 1) → ℕ := fun k ↦ e_occ ⟨k.val, by omega⟩
  have hx₀_mem : ∀ k : Fin (d + 1), x₀ k ∈ occ := fun k ↦ occ.orderEmbOfFin_mem rfl _
  have hx₀_mono : StrictMono x₀ := fun _ _ hk ↦ e_occ.strictMono hk
  let y₀ : Fin (d + 1) → ℤ := fun k ↦ ((x₀ k + G : ℕ) : ℤ)
  have hy₀_mono : StrictMono y₀ := fun _ _ hk ↦ by have := hx₀_mono hk; dsimp [y₀]; omega
  have hy₀_W : y₀ (Fin.last d) - y₀ 0 ≤ (W : ℤ) := by
    have hw0 := hwidth (x₀ (Fin.last d)) (hx₀_mem _) (x₀ 0) (hx₀_mem _)
    have hsub : y₀ (Fin.last d) - y₀ 0 = (x₀ (Fin.last d) : ℤ) - (x₀ 0 : ℤ) := by
      dsimp [y₀]; omega
    rw [hsub]; exact le_of_abs_le hw0
  obtain ⟨hT1, hTW, hP_deg, hP_eval0, hTP_int⟩ :=
    det_ringChoose_bounds_and_cramer hy₀_mono hy₀_W (fun k ↦ R_y_fn (x₀ k))
  set T_p : ℤ := (Matrix.of fun i j : Fin (d + 1) ↦ Ring.choose (y₀ i) j.val).det
  set P_p : ℚ[X] :=
    Lagrange.interpolate Finset.univ (fun i : Fin (d + 1) ↦ (y₀ i : ℚ))
      (fun i : Fin (d + 1) ↦ (R_y_fn (x₀ i) : ℚ))
  have hP_all : ∀ x ∈ occ, carrySeq b Q w S (x + G) = Rat.cast (P_p.eval ((x + G : ℕ) : ℚ)) := by
    intro x hx
    rw [hRy_eq x hx]
    suffices hq : P_p.eval ((x + G : ℕ) : ℚ) = (R_y_fn x : ℚ) by rw [hq, Rat.cast_intCast]
    let S₀ : Finset ℕ := Finset.univ.image x₀
    by_cases hxS₀ : x ∈ S₀
    · rcases Finset.mem_image.mp hxS₀ with ⟨k, _, rfl⟩
      simpa [y₀] using hP_eval0 k
    · let S₁ : Finset ℕ := insert x S₀
      have hS₀_card : S₀.card = d + 1 := by
        rw [Finset.card_image_of_injective _ hx₀_mono.injective,
          Finset.card_univ, Fintype.card_fin]
      have hS₁_card : S₁.card = d + 2 := by rw [Finset.card_insert_of_notMem hxS₀, hS₀_card]
      have hS₁_sub : S₁ ⊆ occ := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz₀
        · exact hx
        · rcases Finset.mem_image.mp hz₀ with ⟨k, _, rfl⟩; exact hx₀_mem k
      let e₁ : Fin (d + 2) ↪o ℕ := S₁.orderEmbOfFin hS₁_card
      have he₁_mem : ∀ i : Fin (d + 2), e₁ i ∈ occ :=
        fun i ↦ hS₁_sub (S₁.orderEmbOfFin_mem hS₁_card i)
      let y₁ : Fin (d + 2) → ℤ := fun i ↦ ((e₁ i + G : ℕ) : ℤ)
      have hy₁_mono : StrictMono y₁ := fun _ _ hi ↦ by have := e₁.strictMono hi; dsimp [y₁]; omega
      have hy₁_W : y₁ (Fin.last (d + 1)) - y₁ 0 ≤ (W : ℤ) := by
        have hw1 := hwidth (e₁ (Fin.last (d + 1))) (he₁_mem _) (e₁ 0) (he₁_mem _)
        have hsub : y₁ (Fin.last (d + 1)) - y₁ 0 =
            (e₁ (Fin.last (d + 1)) : ℤ) - (e₁ 0 : ℤ) := by dsimp [y₁]; omega
        rw [hsub]; exact le_of_abs_le hw1
      have hdet0 := det_augmented_ringChoose_eq_zero hFQ_int hFQ_deg hy₁_mono hy₁_W
        (fun i ↦ hRy_bd (e₁ i) (he₁_mem i))
        (fun i ↦ by simpa [y₁] using hdvd_occ (e₁ i) (he₁_mem i)) hgap
      obtain ⟨i_x, hi_x⟩ : ∃ i_x : Fin (d + 2), e₁ i_x = x := by
        have hx_coe : x ∈ (S₁ : Set ℕ) := Finset.mem_insert_self x S₀
        rwa [← S₁.range_orderEmbOfFin hS₁_card] at hx_coe
      have hsub_eq_x₀ : (fun r : Fin (d + 1) ↦ e₁ (i_x.succAbove r)) = x₀ := by
        have hmono_l : StrictMono (fun r : Fin (d + 1) ↦ e₁ (i_x.succAbove r)) :=
          e₁.strictMono.comp (Fin.strictMono_succAbove i_x)
        have himg_eq : Finset.univ.image (fun r : Fin (d + 1) ↦ e₁ (i_x.succAbove r)) = S₀ := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
            rcases Finset.mem_insert.mp (S₁.orderEmbOfFin_mem hS₁_card _) with hzx | hzS₀
            · exact (Fin.succAbove_ne i_x r (e₁.injective (hzx.trans hi_x.symm))).elim
            · exact hzS₀
          · rw [hS₀_card, Finset.card_image_of_injective _ hmono_l.injective, Finset.card_univ,
              Fintype.card_fin]
        exact (Finset.orderEmbOfFin_unique (s := S₀) hS₀_card
          (fun r ↦ by rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r))
          hmono_l).trans
          (Finset.orderEmbOfFin_unique (s := S₀) hS₀_card
            (fun r ↦ Finset.mem_image_of_mem x₀ (Finset.mem_univ r)) hx₀_mono).symm
      let M₁ : Matrix (Fin (d + 2)) (Fin (d + 2)) ℚ :=
        (Int.castRingHom ℚ).mapMatrix
          (Matrix.of fun i j : Fin (d + 2) ↦
            if j = Fin.last (d + 1) then R_y_fn (e₁ i) else Ring.choose (y₁ i) j.val)
      have hM₁_det : M₁.det = 0 := by rw [← RingHom.map_det (Int.castRingHom ℚ), hdet0, map_zero]
      let E_P : Matrix (Fin (d + 2)) (Fin (d + 2)) ℚ :=
        Matrix.of fun k j ↦
          if k = j then 1
          else if j = Fin.last (d + 1) then -newtonCoeff P_p k.val else 0
      have hP_sum : P_p = ∑ k : Fin (d + 1), C (newtonCoeff P_p k.val) * binomialPoly k.val := by
        rw [Fin.sum_univ_eq_sum_range (fun k ↦ C (newtonCoeff P_p k) * binomialPoly k) (d + 1)]
        exact eq_sum_newtonCoeff_binomialPoly hP_deg
      let res : Fin (d + 2) → ℚ := fun i ↦ (R_y_fn (e₁ i) : ℚ) - P_p.eval (y₁ i : ℚ)
      have hM₁E_eq : M₁ * E_P = M₁.updateCol (Fin.last (d + 1)) res := by
        ext i j
        by_cases hj : j = Fin.last (d + 1)
        · subst hj; simp only [Matrix.mul_apply, Matrix.updateCol_self, res]
          rw [Fin.sum_univ_castSucc]
          have hsum_k : (∑ k : Fin (d + 1), M₁ i k.castSucc * E_P k.castSucc (Fin.last (d + 1))) =
              -P_p.eval (y₁ i : ℚ) := by
            conv_rhs => rw [hP_sum]
            simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
              eval_intCast_binomialPoly, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [M₁, E_P, Fin.castSucc_ne_last k]; ring
          have hlast_k : M₁ i (Fin.last (d + 1)) * E_P (Fin.last (d + 1)) (Fin.last (d + 1)) =
              (R_y_fn (e₁ i) : ℚ) := by simp [M₁, E_P]
          rw [hsum_k, hlast_k]; ring
        · simp only [Matrix.mul_apply, Matrix.updateCol_ne hj]
          rw [Finset.sum_eq_single j]
          · simp [E_P]
          · intro k _ hkj; simp [E_P, hkj, hj]
          · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      have hres_zero_ne : ∀ i : Fin (d + 2), i ≠ i_x → res i = 0 := fun i hi_ne ↦ by
        have he₁_S₀ : e₁ i ∈ S₀ := by
          rcases Finset.mem_insert.mp (S₁.orderEmbOfFin_mem hS₁_card i) with hzx | hzS₀
          · exact (hi_ne (e₁.injective (hzx.trans hi_x.symm))).elim
          · exact hzS₀
        rcases Finset.mem_image.mp he₁_S₀ with ⟨k, _, hk⟩
        dsimp [res, y₁]; rw [← hk]
        have hev := hP_eval0 k; dsimp [y₀] at hev; rw [hev, sub_self]
      have hdet_exp : (M₁.updateCol (Fin.last (d + 1)) res).det =
          (-1 : ℚ) ^ (i_x.val + (Fin.last (d + 1)).val) * res i_x * (T_p : ℚ) := by
        rw [Matrix.det_succ_column _ (Fin.last (d + 1)), Finset.sum_eq_single i_x]
        · simp only [Matrix.updateCol_self]
          have hsub_mat : (M₁.updateCol (Fin.last (d + 1)) res).submatrix
              i_x.succAbove (Fin.last (d + 1)).succAbove =
              (Int.castRingHom ℚ).mapMatrix
                (Matrix.of fun r k : Fin (d + 1) ↦ Ring.choose (y₀ r) k.val) := by
            ext r k
            simp [M₁, y₁, y₀, Fin.succAbove_last, Fin.castSucc_ne_last k, congr_fun hsub_eq_x₀ r]
          rw [hsub_mat, ← RingHom.map_det (Int.castRingHom ℚ)]
          rfl
        · intro i _ hi_ne; simp [hres_zero_ne i hi_ne]
        · intro hmem; exact (hmem (Finset.mem_univ i_x)).elim
      have hzero : (-1 : ℚ) ^ (i_x.val + (Fin.last (d + 1)).val) * res i_x * (T_p : ℚ) = 0 := by
        rw [← hdet_exp, ← hM₁E_eq, Matrix.det_mul, hM₁_det, zero_mul]
      have hT_ne : (T_p : ℚ) ≠ 0 := by exact_mod_cast (by omega : T_p ≠ 0)
      have hsign_ne : (-1 : ℚ) ^ (i_x.val + (Fin.last (d + 1)).val) ≠ 0 :=
        pow_ne_zero _ (by norm_num)
      have hres_ix : res i_x = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hT_ne)).resolve_left hsign_ne
      dsimp [res, y₁] at hres_ix; rw [hi_x] at hres_ix
      exact (sub_eq_zero.mp hres_ix).symm
  refine ⟨P_p, ⟨hP_deg, hP_all, T_p, hT1, hTW, hTP_int⟩, ?_⟩
  rintro Q_p ⟨hQ_deg, hQ_all, -⟩
  have hinj0 :
      Set.InjOn (fun k : Fin (d + 1) ↦ (y₀ k : ℚ)) (Finset.univ : Finset (Fin (d + 1))) :=
    (Int.cast_injective.comp hy₀_mono.injective).injOn
  have hQ_deg_lt : Q_p.degree < ↑((Finset.univ : Finset (Fin (d + 1))).card) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hQ_deg))
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj0 hQ_deg_lt fun k _ ↦ ?_
  have hk := hQ_all (x₀ k) (hx₀_mem k)
  rw [hRy_eq (x₀ k) (hx₀_mem k)] at hk
  exact Rat.cast_injective (by simpa [y₀] using hk.symm)

/-- Polynomial locking for a nonrare gap-word prefix `gs` occurring at `occ.card ≥ d + 2`
support points in an interval of width $W$. -/
theorem exists_lockedGraph {b Q d W : ℕ} {B_R : ℝ} {w : ℚ[X]} {S : Set ℕ} {gs : List ℕ}
    {occ : Finset ℕ} (hb : 2 ≤ b) (hS : S.Infinite)
    (hw_int : w ∈ Polynomial.intValuedInt) (hw_deg : w.natDegree ≤ d)
    (hcard : d + 2 ≤ occ.card)
    (hocc_word : ∀ x ∈ occ, ∃ k : ℕ, x = supportEnum S k ∧ windowWord S k gs.length = gs)
    (hRy : ∀ x ∈ occ, ∃ R_y : ℤ,
      carrySeq b Q w S (x + wordSpan gs) = (R_y : ℝ) ∧ |(R_y : ℝ)| ≤ B_R)
    (hRx : ∀ x ∈ occ, ∃ R_x : ℤ, carrySeq b Q w S x = (R_x : ℝ))
    (hwidth : ∀ x₁ ∈ occ, ∀ x₂ ∈ occ, |(x₁ : ℤ) - (x₂ : ℤ)| ≤ (W : ℤ))
    (hgap : (d + 2 : ℝ) * B_R * (W : ℝ) ^ triangularDim d < (b : ℝ) ^ wordSpan gs) :
    ∃! P_p : ℚ[X],
      P_p.natDegree ≤ d ∧
        (∀ x ∈ occ,
          carrySeq b Q w S (x + wordSpan gs) =
            Rat.cast (P_p.eval ((x + wordSpan gs : ℕ) : ℚ))) ∧
        ∃ T_p : ℤ,
          1 ≤ T_p ∧ T_p ≤ (W : ℤ) ^ triangularDim d ∧
            (T_p : ℚ) • P_p ∈ Polynomial.intValuedInt := by
  refine exists_lockedGraph_of_word_recurrence hw_int hw_deg hcard hRy hRx (fun x hx ↦ ?_)
    hwidth hgap
  rcases hocc_word x hx with ⟨k, rfl, hgs⟩
  simpa [hgs] using carrySeq_word_recurrence hb Q w hS k gs.length

end Papers.arxiv_2606_24972
