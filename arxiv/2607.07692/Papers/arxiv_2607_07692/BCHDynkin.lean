module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Arnal, F. Casas, J. L. Ruiz-Benito,
   "Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary
   problems", arXiv:2607.07692 (v1), https://arxiv.org/abs/2607.07692. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07692.BCHDynkinWordSeries
public import Papers.arxiv_2607_07692.BCHTwoOperators
public import Papers.arxiv_2607_07692.LieExpressions

import PaperLib.Algebra.Lie.Zassenhaus.FormalODE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# Dynkin's Explicit Baker--Campbell--Hausdorff Formula

This module formalizes Dynkin's explicit right-nested commutator expansion (`BBCHZ.tex:104-112`,
repaired `\label{eq.1.2}`) for the `n`-th Baker--Campbell--Hausdorff homogeneous Lie polynomial
`Φ_n(A, B)` and proves `bchPhi n A B = dynkinBchPhi n A B` for all `n ≥ 1` and all elements
`A, B` of an arbitrary real associative algebra `𝒜`.

## Main declarations

* `Papers.arxiv_2607_07692.dynkinBchExpr`, `Papers.arxiv_2607_07692.dynkinBchExpr_deg`:
  syntactic right-nested commutator expansion of `Φ_n(A, B)` and degree-`n` invariant.
* `Papers.arxiv_2607_07692.dynkinBchPhi`, `Papers.arxiv_2607_07692.dynkinBchPhi_def`:
  evaluation of Dynkin's explicit `n`-th BCH polynomial in a real algebra.
* `Papers.arxiv_2607_07692.bchPhi_eq_dynkinBchPhi`: equality `bchPhi n A B = dynkinBchPhi n A B`
  for all `n ≥ 1`.

## Source correspondence

* `BBCHZ.tex:104-112` (repaired `\label{eq.1.2}`).

## Formalization Notes

* `BBCHZ.tex:104-112`: the preprint fixes `n` pairs `(p_i, q_i)` with
  `p_i + q_i > 0` instead of summing over `1 ≤ k ≤ n` pairs `(p_1, q_1), ..., (p_k, q_k)` with
  `p_i + q_i > 0` and `\sum_{i=1}^k (p_i + q_i) = n`.
-/

public section

namespace Papers.arxiv_2607_07692

section DynkinFormula

open TauCeti TauCeti.WordSeries FormalTimeSeries
open scoped Nat

private theorem coeff_finset_sum {ι' ι R : Type*} [CommSemiring R]
    (s : Finset ι') (f : ι' → WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (∑ x ∈ s, f x) = ∑ x ∈ s, coeff w (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]

private theorem sum_Icc_eq_range'_sum {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f k = ((List.range' a (b + 1 - a)).map f).sum := by
  by_cases hab : a ≤ b
  · have hset : (List.range' a (b + 1 - a)).toFinset = Finset.Icc a b := by
      ext k; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
    rw [← hset, List.sum_toFinset _ (List.nodup_range' (s := a) (n := b + 1 - a)
      (step := 1) Nat.one_pos)]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, show b + 1 - a = 0 by omega]; simp

private theorem sum_flatMap_eq_sum_map_sum {α M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List M) :
    (l.flatMap g).sum = (l.map fun x => (g x).sum).sum := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp [List.flatMap_cons, List.sum_append, ih]

private def boundedPosPairs (n : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 n).flatMap fun m =>
    (List.range (m + 1)).map fun p => (p, m - p)

private def unconstrainedPairTuples (k n : ℕ) : List (List (ℕ × ℕ)) :=
  match k with
  | 0 => [ [] ]
  | k + 1 =>
    (boundedPosPairs n).flatMap fun pq =>
      (unconstrainedPairTuples k n).map (pq :: ·)

private def pairListSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (p, q) :: rest => p + q + pairListSum rest

private def pairListFactProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, q) :: rest => p ! * q ! * pairListFactProd rest

private def pairListToBools : List (ℕ × ℕ) → List Bool
  | [] => []
  | (p, q) :: rest =>
    List.replicate p true ++ List.replicate q false ++ pairListToBools rest

private theorem pairListToBools_length (ts : List (ℕ × ℕ)) :
    (pairListToBools ts).length = pairListSum ts := by
  induction ts with
  | nil => rfl
  | cons pq rest ih =>
    rcases pq with ⟨p, q⟩
    simp only [pairListToBools, pairListSum, List.length_append, List.length_replicate, ih]

private def boolsToRightNested : List Bool → Option BinaryLieExpr.RightNestedWord
  | [] => none
  | b :: rest => some ⟨b, rest⟩

private theorem boolsToRightNested_len {bs : List Bool} {w : BinaryLieExpr.RightNestedWord}
    (h : boolsToRightNested bs = some w) : w.len = bs.length := by
  cases bs with
  | nil => simp [boolsToRightNested] at h
  | cons b rest =>
    simp only [boolsToRightNested, Option.some.injEq] at h
    subst h
    rw [BinaryLieExpr.RightNestedWord.len_def]
    dsimp only
    rw [List.length_cons]
    omega

private def dynkinPairTuples (k n : ℕ) : List (List (ℕ × ℕ)) :=
  (unconstrainedPairTuples k n).filter fun ts => pairListSum ts == n

private theorem mem_dynkinPairTuples_sum {k n : ℕ} {ts : List (ℕ × ℕ)}
    (hts : ts ∈ dynkinPairTuples k n) : pairListSum ts = n := by
  rw [dynkinPairTuples, List.mem_filter, beq_iff_eq] at hts
  exact hts.2

/-- Explicit syntactic Dynkin expansion of the `n`-th Baker--Campbell--Hausdorff homogeneous Lie
polynomial `Φ_n(A, B)` (`BBCHZ.tex:104-112`, repaired `\label{eq.1.2}`) as a `ℚ`-linear
combination of right-nested commutator words `A^{p₁} B^{q₁} ⋯ A^{p_k} B^{q_k}` over `1 ≤ k ≤ n`
and `k`-tuples `((p₁, q₁), ..., (p_k, q_k))` with `1 ≤ p_i + q_i` and `∑ (p_i + q_i) = n`. -/
def dynkinBchExpr (n : ℕ) : List (ℚ × BinaryLieExpr.RightNestedWord) :=
  (List.range' 1 n).flatMap fun k =>
    (dynkinPairTuples k n).filterMap fun ts =>
      (boolsToRightNested (pairListToBools ts)).map fun w =>
        (((-1 : ℚ) ^ (k - 1)) / ((k : ℚ) * (n : ℚ) * (pairListFactProd ts : ℚ)), w)

/-- Every right-nested commutator word in `dynkinBchExpr n` (`n ≥ 1`) has exact length `n`. -/
theorem dynkinBchExpr_deg {n : ℕ} (_hn : 1 ≤ n) :
    ∀ p ∈ dynkinBchExpr n, p.2.len = n := by
  intro p hp
  rw [dynkinBchExpr] at hp
  simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at hp
  rcases hp with ⟨k, _, ts, hts, w, hw, _, rfl⟩
  rw [boolsToRightNested_len hw, pairListToBools_length, mem_dynkinPairTuples_sum hts]

/-- Evaluates Dynkin's explicit `n`-th homogeneous BCH Lie polynomial (`BBCHZ.tex:104-112`,
repaired `\label{eq.1.2}`) in a real algebra. -/
noncomputable def dynkinBchPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) : 𝒜 :=
  ((dynkinBchExpr n).map fun p => (p.1 : ℝ) • p.2.eval A B).sum

/-- Definitional equation for `dynkinBchPhi`. -/
theorem dynkinBchPhi_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) :
    dynkinBchPhi n A B =
      ((dynkinBchExpr n).map fun p => (p.1 : ℝ) • p.2.eval A B).sum := by
  rw [dynkinBchPhi]

private def evalWordList {𝒜 : Type*} [Ring 𝒜] (A B : 𝒜) : List (Fin 2) → 𝒜
  | [] => 0
  | i :: rest => BinaryLieExpr.evalRightNestedTail A B (i == 0) (rest.map (· == 0))

private noncomputable def wordsOfLen (n : ℕ) : Finset (FreeMonoid (Fin 2)) :=
  ((finite_words_length_lt (Fin 2) (n + 1)).toFinset).filter
    fun w => w.toList.length = n

private theorem mem_wordsOfLen {n : ℕ} {w : FreeMonoid (Fin 2)} :
    w ∈ wordsOfLen n ↔ w.toList.length = n := by
  simp only [wordsOfLen, Finset.mem_filter, Set.Finite.mem_toFinset]
  change w.toList.length < n + 1 ∧ w.toList.length = n ↔ w.toList.length = n
  omega

private noncomputable def dynkinEval {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (S : WordSeries (Fin 2) ℚ) : 𝒜 :=
  ∑ w ∈ wordsOfLen n, ((coeff w S : ℚ) : ℝ) • evalWordList A B w.toList

private theorem dynkinEval_add {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (S T : WordSeries (Fin 2) ℚ) :
    dynkinEval n A B (S + T) = dynkinEval n A B S + dynkinEval n A B T := by
  rw [dynkinEval, dynkinEval, dynkinEval]
  simp only [coeff_add, Rat.cast_add, add_smul, Finset.sum_add_distrib]

private theorem dynkinEval_sub {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (S T : WordSeries (Fin 2) ℚ) :
    dynkinEval n A B (S - T) = dynkinEval n A B S - dynkinEval n A B T := by
  rw [dynkinEval, dynkinEval, dynkinEval]
  simp only [sub_eq_add_neg, coeff_add, coeff_neg, Rat.cast_add, Rat.cast_neg, add_smul, neg_smul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]

private theorem dynkinEval_smul {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (q : ℚ) (S : WordSeries (Fin 2) ℚ) :
    dynkinEval n A B (q • S) = (q : ℝ) • dynkinEval n A B S := by
  rw [dynkinEval, dynkinEval]
  simp only [coeff_smul, smul_eq_mul, Rat.cast_mul, mul_smul, Finset.smul_sum]

private theorem dynkinEval_list_sum {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (L : List (WordSeries (Fin 2) ℚ)) :
    dynkinEval n A B L.sum = (L.map (dynkinEval n A B)).sum := by
  induction L with
  | nil => simp [dynkinEval]
  | cons hd tl ih => rw [List.sum_cons, List.map_cons, List.sum_cons, dynkinEval_add, ih]

private theorem dynkinEval_finset_sum {ι' 𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (s : Finset ι') (f : ι' → WordSeries (Fin 2) ℚ) :
    dynkinEval n A B (∑ x ∈ s, f x) = ∑ x ∈ s, dynkinEval n A B (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dynkinEval]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dynkinEval_add, ih]

private theorem dynkinEval_monomial {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n : ℕ) (A B : 𝒜) (u : FreeMonoid (Fin 2)) (q : ℚ) :
    dynkinEval n A B (monomial u q) =
      if u.toList.length = n then (q : ℝ) • evalWordList A B u.toList else 0 := by
  classical
  rw [dynkinEval]
  by_cases hu : u.toList.length = n
  · rw [ite_eq_left hu, Finset.sum_eq_single u
      (fun w _ hwu => by simp [coeff_monomial, hwu])
      (fun hnot => (hnot (mem_wordsOfLen.mpr hu)).elim)]
    simp [coeff_monomial]
  · rw [ite_eq_right hu]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwu : w ≠ u := fun h => hu (h ▸ mem_wordsOfLen.mp hw)
    simp [coeff_monomial, hwu]

private theorem dynkinEval_X_mul {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) (i : Fin 2) {d : ℕ} (hd : 1 ≤ d) {S : WordSeries (Fin 2) ℚ}
    (hS : S.IsHomogeneous d) :
    dynkinEval (1 + d) A B (WordSeries.X i * S) =
      (if i = 0 then A else B) * dynkinEval d A B S -
        dynkinEval d A B S * (if i = 0 then A else B) := by
  have hsum : S = ∑ u ∈ wordsOfLen d, coeff u S • monomial u (1 : ℚ) := by
    ext w
    rw [coeff_finset_sum]
    by_cases hw : w.toList.length = d
    · rw [Finset.sum_eq_single w
        (fun u _ hu => by simp [coeff_smul, coeff_monomial, Ne.symm hu])
        (fun hnot => (hnot (mem_wordsOfLen.mpr hw)).elim)]
      simp [coeff_smul, coeff_monomial]
    · rw [((isHomogeneous_iff S d).mp hS) w hw]
      exact (Finset.sum_eq_zero fun u hu => by
        have hwu : w ≠ u := fun h => hw (h ▸ mem_wordsOfLen.mp hu)
        simp [coeff_smul, coeff_monomial, hwu]).symm
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [Finset.mul_sum, dynkinEval_finset_sum, dynkinEval_finset_sum,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu_len : u.toList.length = d := mem_wordsOfLen.mp hu
  obtain ⟨j, rest, hj⟩ := List.exists_cons_of_ne_nil (by
    intro hnil; rw [hnil, List.length_nil] at hu_len; omega : u.toList ≠ [])
  have hXmon : (WordSeries.X i : WordSeries (Fin 2) ℚ) = monomial (FreeMonoid.of i) 1 := by
    ext v; simp [coeff_X, coeff_monomial]
  have hXi : WordSeries.X i * (coeff u S • monomial u (1 : ℚ)) =
      coeff u S • monomial (FreeMonoid.of i * u) (1 : ℚ) := by
    rw [Algebra.mul_smul_comm, hXmon, monomial_mul_monomial, one_mul]
  have hlen_iu : (FreeMonoid.of i * u).toList.length = 1 + d := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, List.length_cons,
      hu_len, add_comm]
  rw [hXi, dynkinEval_smul, dynkinEval_smul, dynkinEval_monomial, dynkinEval_monomial,
    ite_eq_left hlen_iu, ite_eq_left hu_len, Rat.cast_one, one_smul]
  have heval : evalWordList A B (FreeMonoid.of i * u).toList =
      (if i = 0 then A else B) * evalWordList A B u.toList -
        evalWordList A B u.toList * (if i = 0 then A else B) := by
    rw [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append, hj,
      evalWordList, List.map_cons, BinaryLieExpr.evalRightNestedTail_cons, evalWordList]
    have hi : (if (i == 0) = true then A else B) = if i = 0 then A else B := by
      fin_cases i <;> rfl
    rw [hi]
  rw [heval, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, one_smul]

private theorem dynkinEval_evalBinaryLieWS_mul {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (A B : 𝒜) (e₁ : BinaryLieExpr) :
    ∀ {d : ℕ}, 1 ≤ d → ∀ {S : WordSeries (Fin 2) ℚ}, S.IsHomogeneous d →
      dynkinEval (e₁.deg + d) A B (evalBinaryLieWS e₁ * S) =
        e₁.eval A B * dynkinEval d A B S - dynkinEval d A B S * e₁.eval A B := by
  induction e₁ with
  | genA =>
    intro d hd S hS
    simpa [evalBinaryLieWS_genA, wsX0_def, BinaryLieExpr.deg_genA] using
      dynkinEval_X_mul A B 0 hd hS
  | genB =>
    intro d hd S hS
    simpa [evalBinaryLieWS_genB, wsX1_def, BinaryLieExpr.deg_genB] using
      dynkinEval_X_mul A B 1 hd hS
  | bracket a b iha ihb =>
    intro d hd S hS
    have ha_pos := evalBinaryLieWS_deg_pos a
    have hb_pos := evalBinaryLieWS_deg_pos b
    have hbS : (evalBinaryLieWS b * S).IsHomogeneous (b.deg + d) :=
      (evalBinaryLieWS_isHomogeneous b).mul hS
    have haS : (evalBinaryLieWS a * S).IsHomogeneous (a.deg + d) :=
      (evalBinaryLieWS_isHomogeneous a).mul hS
    have hsub : evalBinaryLieWS (BinaryLieExpr.bracket a b) * S =
        evalBinaryLieWS a * (evalBinaryLieWS b * S) -
          evalBinaryLieWS b * (evalBinaryLieWS a * S) := by
      rw [evalBinaryLieWS_bracket]; noncomm_ring
    rw [BinaryLieExpr.deg_bracket, hsub, dynkinEval_sub]
    have h1 : dynkinEval (a.deg + b.deg + d) A B (evalBinaryLieWS a * (evalBinaryLieWS b * S)) =
        a.eval A B * (b.eval A B * dynkinEval d A B S - dynkinEval d A B S * b.eval A B) -
          (b.eval A B * dynkinEval d A B S - dynkinEval d A B S * b.eval A B) * a.eval A B := by
      rw [show a.deg + b.deg + d = a.deg + (b.deg + d) by omega,
        iha (by omega) hbS, ihb hd hS]
    have h2 : dynkinEval (a.deg + b.deg + d) A B (evalBinaryLieWS b * (evalBinaryLieWS a * S)) =
        b.eval A B * (a.eval A B * dynkinEval d A B S - dynkinEval d A B S * a.eval A B) -
          (a.eval A B * dynkinEval d A B S - dynkinEval d A B S * a.eval A B) * b.eval A B := by
      rw [show a.deg + b.deg + d = b.deg + (a.deg + d) by omega,
        ihb (by omega) haS, iha hd hS]
    rw [h1, h2, BinaryLieExpr.eval_bracket]
    noncomm_ring

private theorem dynkinEval_evalBinaryLieWS {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (e : BinaryLieExpr) (A B : 𝒜) :
    dynkinEval e.deg A B (evalBinaryLieWS e) = (e.deg : ℝ) • e.eval A B := by
  have hXmon : ∀ x : Fin 2, (WordSeries.X x : WordSeries (Fin 2) ℚ) =
      monomial (FreeMonoid.of x) 1 := fun x => by
    ext v; simp [coeff_X, coeff_monomial]
  induction e with
  | genA =>
    have h1 : (FreeMonoid.of (0 : Fin 2)).toList.length = 1 := rfl
    rw [BinaryLieExpr.deg_genA, evalBinaryLieWS_genA, wsX0_def, hXmon 0, dynkinEval_monomial,
      ite_eq_left h1]
    simp [evalWordList]
  | genB =>
    have h1 : (FreeMonoid.of (1 : Fin 2)).toList.length = 1 := rfl
    rw [BinaryLieExpr.deg_genB, evalBinaryLieWS_genB, wsX1_def, hXmon 1, dynkinEval_monomial,
      ite_eq_left h1]
    simp [evalWordList]
  | bracket e₁ e₂ ih₁ ih₂ =>
    rw [BinaryLieExpr.deg_bracket, evalBinaryLieWS_bracket, dynkinEval_sub,
      dynkinEval_evalBinaryLieWS_mul A B e₁ (evalBinaryLieWS_deg_pos e₂)
        (evalBinaryLieWS_isHomogeneous e₂),
      show e₁.deg + e₂.deg = e₂.deg + e₁.deg by omega,
      dynkinEval_evalBinaryLieWS_mul A B e₂ (evalBinaryLieWS_deg_pos e₁)
        (evalBinaryLieWS_isHomogeneous e₁),
      ih₁, ih₂, BinaryLieExpr.eval_bracket, Nat.cast_add, add_smul]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
    abel

private theorem dynkinEval_bchSeriesWS {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {n : ℕ} (hn : 1 ≤ n) (A B : 𝒜) :
    dynkinEval n A B bchSeriesWS = (n : ℝ) • bchPhi n A B := by
  have hws : dynkinEval n A B bchSeriesWS = dynkinEval n A B (bchPhiWS n) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [coeff_bchSeriesWS_eq (mem_wordsOfLen.mp hw)]
  rw [hws, bchPhiWS_def, dynkinEval_list_sum, List.map_map, bchPhi_def, evalBinaryLieList_def]
  have hmap : ((bchPhiExpr n).map
        (dynkinEval n A B ∘ fun p => p.1 • evalBinaryLieWS p.2)) =
      (bchPhiExpr n).map fun p => (n : ℝ) • ((p.1 : ℝ) • p.2.eval A B) := by
    refine List.map_congr_left fun p hp => ?_
    have hdeg := bchPhiExpr_deg hn p hp
    simp only [Function.comp_def]
    rw [dynkinEval_smul, ← hdeg, dynkinEval_evalBinaryLieWS p.2 A B, hdeg, smul_comm]
  rw [hmap]
  induction bchPhiExpr n with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, ih, smul_add]

private def pairWord (p q : ℕ) : FreeMonoid (Fin 2) :=
  FreeMonoid.ofList (List.replicate p 0 ++ List.replicate q 1)

private def pairListToWord (ts : List (ℕ × ℕ)) : FreeMonoid (Fin 2) :=
  FreeMonoid.ofList ((pairListToBools ts).map fun b => if b then 0 else 1)

private theorem pairListToWord_nil : pairListToWord [] = 1 := rfl

private theorem pairListToWord_cons (p q : ℕ) (rest : List (ℕ × ℕ)) :
    pairListToWord ((p, q) :: rest) = pairWord p q * pairListToWord rest := by
  simp only [pairListToWord, pairListToBools, List.map_append, List.map_replicate,
    pairWord, FreeMonoid.ofList_append]
  rfl

private theorem pairListToWord_length (ts : List (ℕ × ℕ)) :
    (pairListToWord ts).toList.length = pairListSum ts := by
  simp [pairListToWord, pairListToBools_length]

private theorem wsX0_pow_mul_wsX1_pow (p q : ℕ) :
    wsX0 ^ p * wsX1 ^ q = monomial (pairWord p q) 1 := by
  have hpow : ∀ (x : Fin 2) (k : ℕ), (WordSeries.X x : WordSeries (Fin 2) ℚ) ^ k =
      monomial (FreeMonoid.ofList (List.replicate k x)) 1 := fun x k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', ih,
        show (WordSeries.X x : WordSeries (Fin 2) ℚ) = monomial (FreeMonoid.of x) 1 by
          ext v; simp [coeff_X, coeff_monomial],
        monomial_mul_monomial, mul_one, ← FreeMonoid.ofList_cons, ← List.replicate_succ]
  rw [wsX0_def, wsX1_def, hpow 0 p, hpow 1 q, monomial_mul_monomial, mul_one, pairWord,
    FreeMonoid.ofList_append]

private noncomputable def wsETrunc (n : ℕ) : WordSeries (Fin 2) ℚ :=
  ((boundedPosPairs n).map fun pq =>
    monomial (pairWord pq.1 pq.2) (1 / (((pq.1 !) * (pq.2 !)) : ℚ))).sum

private theorem wsExpSubOne_sub_wsETrunc_mem_filtration (n : ℕ) :
    (exp constantCoeff_wsX0 * exp constantCoeff_wsX1 - 1) - wsETrunc n ∈
      filtration (n + 1) := by
  have hfil1 : ∀ m : ℕ, tsMul (tsExp wsX0) (tsExp wsX1) m ∈ filtration m := fun m =>
    tsMul_mem_filtration
      (tsExp_mem_filtration (mem_filtration_one_iff.mpr constantCoeff_wsX0))
      (tsExp_mem_filtration (mem_filtration_one_iff.mpr constantCoeff_wsX1)) m
  have hexp : exp constantCoeff_wsX0 * exp constantCoeff_wsX1 =
      tsSumFiltered (tsMul (tsExp wsX0) (tsExp wsX1)) := by
    rw [← tsSumFiltered_tsExp constantCoeff_wsX0, ← tsSumFiltered_tsExp constantCoeff_wsX1,
      ← tsSumFiltered_tsMul
        (tsExp_mem_filtration (mem_filtration_one_iff.mpr constantCoeff_wsX0))
        (tsExp_mem_filtration (mem_filtration_one_iff.mpr constantCoeff_wsX1))]
  have hsum_eq : (∑ m ∈ Finset.Icc 1 n, tsMul (tsExp wsX0) (tsExp wsX1) m) = wsETrunc n := by
    rw [sum_Icc_eq_range'_sum, show n + 1 - 1 = n by omega, wsETrunc, boundedPosPairs,
      List.map_flatMap, sum_flatMap_eq_sum_map_sum]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    rw [tsMul_def, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hrange : ∀ (N : ℕ) (f : ℕ → WordSeries (Fin 2) ℚ),
        (∑ p ∈ Finset.range N, f p) = ((List.range N).map f).sum := fun N f => by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, List.range_succ, List.map_append,
          List.sum_append, ih]; simp
    rw [hrange (m + 1), List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_def, tsExp_def, Algebra.algebraMap_self_apply,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, wsX0_pow_mul_wsX1_pow]
    ext v
    simp [coeff_smul, coeff_monomial, one_div]
  rw [mem_filtration]
  intro w hw
  rw [sub_eq_add_neg, coeff_add, coeff_neg, add_eq_zero_iff_eq_neg, neg_neg,
    sub_eq_add_neg, coeff_add, coeff_neg, hexp,
    coeff_tsSumFiltered_eq_sum_of_le hfil1 (by omega : w.toList.length ≤ n),
    show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp), tsMul_zero_apply, tsExp_zero, tsExp_zero, mul_one,
    add_comm (coeff w 1), add_neg_cancel_right, ← hsum_eq, coeff_finset_sum]

private theorem pow_sub_pow_mem_filtration {A B : WordSeries (Fin 2) ℚ} {N : ℕ}
    (hAB : A - B ∈ filtration N) : ∀ k : ℕ, A ^ k - B ^ k ∈ filtration N
  | 0 => by simp
  | k + 1 => by
    have h : A ^ (k + 1) - B ^ (k + 1) = A ^ k * (A - B) + (A ^ k - B ^ k) * B := by
      noncomm_ring
    rw [h]
    exact Ideal.add_mem _ (mul_mem_filtration_left _ hAB)
      (mul_mem_filtration_right (pow_sub_pow_mem_filtration hAB k) B)

private theorem list_sum_mul_list_sum {R : Type*} [Ring R] (L₁ L₂ : List R) :
    L₁.sum * L₂.sum = (L₁.flatMap fun x => L₂.map fun y => x * y).sum := by
  induction L₁ with
  | nil => simp
  | cons x _ ih =>
    simp only [List.sum_cons, add_mul, List.flatMap_cons, List.sum_append, ih]
    congr 1
    clear ih
    induction L₂ with
    | nil => simp
    | cons y _ ihy => simp only [List.map_cons, List.sum_cons, mul_add, ihy]

private theorem wsETrunc_pow (n : ℕ) :
    ∀ k : ℕ, wsETrunc n ^ k =
      ((unconstrainedPairTuples k n).map fun ts =>
        monomial (pairListToWord ts) (1 / (pairListFactProd ts : ℚ))).sum
  | 0 => by
    simp only [pow_zero, unconstrainedPairTuples, pairListToWord_nil, pairListFactProd,
      Nat.cast_one, div_one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    ext w; simp [coeff_one, coeff_monomial]
  | k + 1 => by
    rw [pow_succ', wsETrunc_pow n k, wsETrunc, list_sum_mul_list_sum, unconstrainedPairTuples]
    simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    refine congrArg List.sum (List.flatMap_congr fun pq _ => ?_)
    refine List.map_congr_left fun ts _ => ?_
    rcases pq with ⟨p, q⟩
    rw [monomial_mul_monomial, pairListToWord_cons, pairListFactProd]
    simp only [Nat.cast_mul, one_div, mul_inv]

private theorem list_filter_map_sum {α M : Type*} [AddCommMonoid M]
    (L : List α) (p : α → Bool) (f : α → M) :
    ((L.filter p).map f).sum = (L.map fun x => if p x then f x else 0).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    cases hp : p hd
    · rw [List.filter_cons_of_neg (by rw [hp]; decide), List.map_cons, List.sum_cons, ih]
      simp [hp]
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ih]
      simp [hp]

private theorem dynkinEval_wsETrunc_pow {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (n k : ℕ) (A B : 𝒜) :
    dynkinEval n A B (wsETrunc n ^ k) =
      ((dynkinPairTuples k n).map fun ts =>
        ((1 / (pairListFactProd ts : ℚ)) : ℝ) •
          evalWordList A B (pairListToWord ts).toList).sum := by
  rw [wsETrunc_pow, dynkinEval_list_sum, List.map_map]
  have hmap : ((unconstrainedPairTuples k n).map
        (dynkinEval n A B ∘ fun ts =>
          monomial (pairListToWord ts) (1 / (pairListFactProd ts : ℚ)))) =
      (unconstrainedPairTuples k n).map fun ts =>
        if (pairListSum ts == n) then
          ((1 / (pairListFactProd ts : ℚ)) : ℝ) •
            evalWordList A B (pairListToWord ts).toList
        else 0 := by
    refine List.map_congr_left fun ts _ => ?_
    simp only [Function.comp_def, dynkinEval_monomial, pairListToWord_length, beq_iff_eq,
      Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [hmap, ← list_filter_map_sum, dynkinPairTuples]

private theorem dynkinEval_logOneAdd {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {n : ℕ} (hn : 1 ≤ n) (A B : 𝒜) :
    dynkinEval n A B (logOneAdd constantCoeff_wsExpSubOne) =
      (n : ℝ) • dynkinBchPhi n A B := by
  let E : WordSeries (Fin 2) ℚ := exp constantCoeff_wsX0 * exp constantCoeff_wsX1 - 1
  have hE_fil : E - wsETrunc n ∈ filtration (n + 1) :=
    wsExpSubOne_sub_wsETrunc_mem_filtration n
  have hlog : dynkinEval n A B (logOneAdd constantCoeff_wsExpSubOne) =
      ∑ k ∈ Finset.Icc 1 n, ((((-1 : ℚ) ^ (k - 1) / (k : ℚ)) : ℚ) : ℝ) •
        dynkinEval n A B (wsETrunc n ^ k) := by
    have hsum_ws : dynkinEval n A B (logOneAdd constantCoeff_wsExpSubOne) =
        dynkinEval n A B (∑ k ∈ Finset.Icc 1 n,
          ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) • (wsETrunc n ^ k)) := by
      refine Finset.sum_congr rfl fun w hw => ?_
      have hlen : w.toList.length = n := mem_wordsOfLen.mp hw
      congr 2
      rw [coeff_logOneAdd constantCoeff_wsExpSubOne w, hlen, coeff_finset_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpow_fil := (mem_filtration _ (n + 1)).mp
        (pow_sub_pow_mem_filtration hE_fil k : (E ^ k - (wsETrunc n) ^ k) ∈ filtration (n + 1))
        w (by omega)
      rw [sub_eq_add_neg, coeff_add, coeff_neg, add_eq_zero_iff_eq_neg, neg_neg] at hpow_fil
      rw [Algebra.algebraMap_self_apply, coeff_smul, smul_eq_mul, hpow_fil]
    rw [hsum_ws, dynkinEval_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact dynkinEval_smul n A B ((-1 : ℚ) ^ (k - 1) / (k : ℚ)) (wsETrunc n ^ k)
  rw [hlog, dynkinBchPhi_def, dynkinBchExpr, List.map_flatMap, sum_flatMap_eq_sum_map_sum,
    congrArg (List.range' 1) (by omega : n = n + 1 - 1),
    ← sum_Icc_eq_range'_sum 1 n, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dynkinEval_wsETrunc_pow]
  have hlist : ∀ L : List (List (ℕ × ℕ)), (∀ ts ∈ L, pairListSum ts = n) →
      ((((-1 : ℚ) ^ (k - 1) / (k : ℚ)) : ℚ) : ℝ) •
        (L.map fun ts => ((1 / (pairListFactProd ts : ℚ)) : ℝ) •
          evalWordList A B (pairListToWord ts).toList).sum =
      (n : ℝ) • ((L.filterMap fun ts =>
        (boolsToRightNested (pairListToBools ts)).map fun w =>
          (((-1 : ℚ) ^ (k - 1)) / ((k : ℚ) * (n : ℚ) * (pairListFactProd ts : ℚ)), w)
        ).map fun p => (p.1 : ℝ) • p.2.eval A B).sum := by
    intro L hL
    induction L with
    | nil => simp
    | cons ts rest ih =>
      have hts := hL ts List.mem_cons_self
      have hlen : (pairListToBools ts).length = n := (pairListToBools_length ts).trans hts
      obtain ⟨b, restB, hbs⟩ := List.exists_cons_of_ne_nil (by
        intro hnil; rw [hnil, List.length_nil] at hlen; omega : pairListToBools ts ≠ [])
      have heval : evalWordList A B (pairListToWord ts).toList =
          (⟨b, restB⟩ : BinaryLieExpr.RightNestedWord).eval A B := by
        rw [pairListToWord, FreeMonoid.toList_ofList, hbs]
        simp only [List.map_cons, evalWordList, BinaryLieExpr.RightNestedWord.eval_mk]
        have hb : ((if b then (0 : Fin 2) else 1) == 0) = b := by cases b <;> rfl
        have hrest : ((restB.map fun x => if x then (0 : Fin 2) else 1).map (· == 0)) =
            restB := by
          rw [List.map_map]
          exact List.map_id'' (fun (x : Bool) => by cases x <;> rfl) restB
        rw [hb, hrest]
      simp only [List.map_cons, List.sum_cons, List.filterMap_cons, hbs, boolsToRightNested,
        Option.map_some, smul_add, ih fun u hu => hL u (List.mem_cons_of_mem ts hu), heval]
      congr 1
      rw [smul_smul, smul_smul]
      congr 1
      push_cast
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
  simpa [Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast] using
    hlist (dynkinPairTuples k n) fun ts hts => mem_dynkinPairTuples_sum hts

/-- **Dynkin's explicit BCH formula (`BBCHZ.tex:104-112`, repaired `\label{eq.1.2}`)**:
for every `n ≥ 1` and `A, B` in a real algebra `𝒜`, the `n`-th homogeneous BCH polynomial
`bchPhi n A B` coincides with Dynkin's explicit right-nested commutator expansion
`dynkinBchPhi n A B`. -/
theorem bchPhi_eq_dynkinBchPhi {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {n : ℕ} (hn : 1 ≤ n) (A B : 𝒜) :
    bchPhi n A B = dynkinBchPhi n A B := by
  have hws : bchSeriesWS = logOneAdd constantCoeff_wsExpSubOne :=
    bchSeriesWS_eq_logOneAdd
  have h1 : dynkinEval n A B bchSeriesWS = (n : ℝ) • bchPhi n A B :=
    dynkinEval_bchSeriesWS hn A B
  have h2 : dynkinEval n A B (logOneAdd constantCoeff_wsExpSubOne) =
      (n : ℝ) • dynkinBchPhi n A B :=
    dynkinEval_logOneAdd hn A B
  rw [hws, h2] at h1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact (smul_right_inj hn0).mp h1.symm

end DynkinFormula

end Papers.arxiv_2607_07692
