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

public import Papers.arxiv_2607_07692.LieExpressions
public import Papers.arxiv_2607_07692.UnitaryEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Error Bounds for the Two-Operator Baker--Campbell--Hausdorff Formula

This module formalizes the recursive differential-equation construction of the two-operator
Baker--Campbell--Hausdorff (BCH) series, explicit Hall-basis formulas up to degree `5`, the
Lie--Trotter bound (`m = 1`), Theorem 1 (`m ≥ 2`), the `m = 2` bounds, Corollary 1, and the
leading error coefficient `C_{m+1}^[m]` from `arXiv:2607.07692v1` (Sections 1, 2.2, and 2.3).

## Main declarations

* `Papers.arxiv_2607_07692.bchPhiExpr`, `Papers.arxiv_2607_07692.bchPhi`,
  `Papers.arxiv_2607_07692.bchNonlinearF`, `Papers.arxiv_2607_07692.bchPhi_eq_rightNested`.
* `Papers.arxiv_2607_07692.bchTrunc`, `Papers.arxiv_2607_07692.bchTruncDeriv`,
  `Papers.arxiv_2607_07692.lie_trotter_bound`, `Papers.arxiv_2607_07692.bch_general_bound`.
* `Papers.arxiv_2607_07692.bch_bound_two_sharp`, `Papers.arxiv_2607_07692.bch_bound_two`,
  `Papers.arxiv_2607_07692.bch_refined_polynomial_bound`,
  `Papers.arxiv_2607_07692.bch_polynomial_bound`, `Papers.arxiv_2607_07692.bchLeadingCoeff`.

## Source correspondence

* Sections 1, 2.2, 2.3: eqs. `\label{bch.1}`, Theorem 1, Corollary 1, and `C_{m+1}^[m]`.

## Formalization Notes

* `BBCHZ.tex:322`: writes `1 / (n - 1)` for `1 / (n - 1)!`.
* `BBCHZ.tex:478`: omits the overall `-` sign relative to `\label{def_R}` and
  `\label{expre_r}` (norms in subsequent bounds are invariant under negation).
* `BBCHZ.tex:500-504`: bounding `\int_0^t ‖\mathcal{R}^[m](s)‖ ds` and
  `\int_0^t ‖\ad_{Z^[m]}^{m-1} \dot{Z}^[m]‖ ds` from Theorem 1 via the triangle inequality places
  the norm inside each degree-`j` summand, matching Appendix A and `C_{m+1}^[m]`.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section BCHCombinatorics

/-- Tests that an index tuple does not end with two equal indices (`i_{ℓ-1} ≠ i_ℓ` for `ℓ ≥ 2`). -/
def bchLastTwoNe : List ℕ → Bool
  | [] | [_] => true
  | [x, y] => x != y
  | _ :: y :: z :: rest => bchLastTwoNe (y :: z :: rest)

private theorem bchLastTwoNe_cons_of_two_le (a : ℕ) :
    ∀ {tl : List ℕ}, 2 ≤ tl.length → bchLastTwoNe (a :: tl) = bchLastTwoNe tl
  | _ :: _ :: _, _ => by rw [bchLastTwoNe]

private theorem bchLastTwoNe_eq_false_of_all_eq (c : ℕ) :
    ∀ {is : List ℕ}, 2 ≤ is.length → (∀ x ∈ is, x = c) → bchLastTwoNe is = false
  | [x, y], _, hall => by
    obtain rfl := hall x (by simp); obtain rfl := hall y (by simp); simp [bchLastTwoNe]
  | a :: y :: z :: rest, _, hall => by
    rw [bchLastTwoNe]
    exact bchLastTwoNe_eq_false_of_all_eq c (by simp) fun u hu => hall u (List.mem_cons_of_mem a hu)

private def boundedPosLists (m : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.nil]
  | ℓ + 1 => (List.range' 1 m).flatMap fun i => (boundedPosLists m ℓ).map (i :: ·)

private theorem mem_boundedPosLists {m ℓ : ℕ} {is : List ℕ} :
    is ∈ boundedPosLists m ℓ ↔ is.length = ℓ ∧ ∀ x ∈ is, 1 ≤ x ∧ x ≤ m := by
  induction ℓ generalizing is with
  | zero =>
    simp only [boundedPosLists, List.mem_singleton]
    exact ⟨fun h => by subst h; simp, fun ⟨h, _⟩ => List.eq_nil_of_length_eq_zero h⟩
  | succ ℓ ih =>
    simp only [boundedPosLists, List.mem_flatMap, List.mem_range'_1, List.mem_map]
    refine ⟨fun ⟨i, ⟨hi1, hi2⟩, tl, htl, h⟩ => ?_, fun ⟨hlen, hall⟩ => ?_⟩
    · subst h; rw [ih] at htl; refine ⟨by simp [htl.1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxtl; · exact ⟨hi1, by omega⟩
      exact htl.2 x hxtl
    · cases is with
      | nil => simp at hlen
      | cons i tl =>
        have hi := hall i List.mem_cons_self
        exact ⟨i, ⟨hi.1, by omega⟩, tl, ih.mpr ⟨by simpa using hlen,
          fun x hx => hall x (List.mem_cons_of_mem i hx)⟩, rfl⟩

private theorem sum_ge_len_of_pos :
    ∀ {is : List ℕ}, (∀ x ∈ is, 1 ≤ x) →
      is.length ≤ is.sum ∧ (is.sum = is.length ↔ ∀ x ∈ is, x = 1)
  | [], _ => ⟨le_rfl, by simp⟩
  | x :: tl, hpos => by
    have := hpos x List.mem_cons_self
    rcases sum_ge_len_of_pos (is := tl) fun y hy => hpos y (List.mem_cons_of_mem x hy) with
      ⟨hge, heq⟩
    simp only [List.length_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, ⟨fun _ => ⟨by omega, heq.mp (by omega)⟩, fun ⟨_, h1⟩ => by
      have := heq.mpr h1; omega⟩⟩

private theorem sum_le_mul_of_le (m : ℕ) :
    ∀ {is : List ℕ}, (∀ x ∈ is, x ≤ m) →
      is.sum ≤ is.length * m ∧ (is.sum = is.length * m ↔ ∀ x ∈ is, x = m)
  | [], _ => ⟨by simp, by simp⟩
  | x :: tl, hle => by
    have := hle x List.mem_cons_self
    rcases sum_le_mul_of_le m (is := tl) fun y hy => hle y (List.mem_cons_of_mem x hy) with
      ⟨hle', heq⟩
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul, List.mem_cons, forall_eq_or_imp]
    exact ⟨by omega, ⟨fun _ => ⟨by omega, heq.mp (by omega)⟩, fun ⟨_, hm⟩ => by
      have := heq.mpr hm; omega⟩⟩

/-- All `ℓ`-tuples `(i₁, ..., i_ℓ)` with `1 ≤ i_r ≤ m` and `i₁ + ⋯ + i_ℓ = S`. -/
def bchAllTuples (m ℓ S : ℕ) : List (List ℕ) :=
  (boundedPosLists m ℓ).filter fun is => is.sum == S

/-- All `ℓ`-tuples `(i₁, ..., i_ℓ)` in `{1, ..., m}` summing to `S` with `i_{ℓ-1} ≠ i_ℓ`. -/
def bchTuples (m ℓ S : ℕ) : List (List ℕ) := (bchAllTuples m ℓ S).filter bchLastTwoNe

theorem bchTuples_def (m ℓ S : ℕ) :
    bchTuples m ℓ S = (bchAllTuples m ℓ S).filter bchLastTwoNe := by rw [bchTuples]

theorem mem_bchAllTuples {m ℓ S : ℕ} {is : List ℕ} :
    is ∈ bchAllTuples m ℓ S ↔ is.length = ℓ ∧ (∀ x ∈ is, 1 ≤ x ∧ x ≤ m) ∧ is.sum = S := by
  rw [bchAllTuples]; simp only [List.mem_filter, mem_boundedPosLists, beq_iff_eq]; tauto

theorem mem_bchTuples {m ℓ S : ℕ} {is : List ℕ} :
    is ∈ bchTuples m ℓ S ↔
      is.length = ℓ ∧ (∀ x ∈ is, 1 ≤ x ∧ x ≤ m) ∧ is.sum = S ∧ bchLastTwoNe is = true := by
  simp only [bchTuples_def, List.mem_filter, mem_bchAllTuples]; tauto

private theorem filter_flatMap {α β : Type*} (l : List α) (g : α → List β) (p : β → Bool) :
    (l.flatMap g).filter p = l.flatMap fun x => (g x).filter p := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [List.flatMap_cons, List.filter_append, ih]

private theorem bchAllTuples_succ (m ℓ S : ℕ) :
    bchAllTuples m (ℓ + 1) S = (List.range' 1 m).flatMap fun i =>
      if i ≤ S then (bchAllTuples m ℓ (S - i)).map (i :: ·) else [] := by
  rw [bchAllTuples, boundedPosLists, filter_flatMap]; refine List.flatMap_congr fun i _ => ?_
  rw [bchAllTuples]; induction boundedPosLists m ℓ with
  | nil => split_ifs <;> rfl
  | cons hd tl ih =>
    by_cases his : i ≤ S
    · simp only [his, ↓reduceIte, List.map_cons, List.filter_cons, List.sum_cons, ih]
      rw [show (i + hd.sum == S) = (hd.sum == S - i) by simp only [beq_eq_beq]; omega]
      cases hd.sum == S - i <;> rfl
    · have hfalse : (i + hd.sum == S) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [his, ↓reduceIte, List.map_cons, List.filter_cons, List.sum_cons, hfalse, ih]; rfl

private theorem bchAllTuples_eq_nil_of_lt {m ℓ S : ℕ} (h : S < ℓ) : bchAllTuples m ℓ S = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro is his; rw [mem_bchAllTuples] at his
  have := (sum_ge_len_of_pos fun x hx => (his.2.1 x hx).1).1; omega

private theorem bchAllTuples_self {m : ℕ} (hm : 1 ≤ m) :
    ∀ ℓ : ℕ, bchAllTuples m ℓ ℓ = [List.replicate ℓ 1]
  | 0 => rfl
  | ℓ + 1 => by
    conv_lhs => rw [bchAllTuples_succ, show m = 1 + (m - 1) by omega, ← List.range'_append,
      List.flatMap_append]
    have htail : ((List.range' (1 + 1 * 1) (m - 1)).flatMap fun i =>
        if i ≤ ℓ + 1 then (bchAllTuples (1 + (m - 1)) ℓ (ℓ + 1 - i)).map (i :: ·) else []) =
        [] := by
      rw [List.eq_nil_iff_forall_not_mem]; simp only [List.mem_flatMap, List.mem_range'_1]
      rintro is ⟨i, ⟨hi, _⟩, his⟩; split_ifs at his
      · rw [bchAllTuples_eq_nil_of_lt (by omega)] at his; simp at his
      · simp at his
    rw [htail, List.append_nil, ← show m = 1 + (m - 1) by omega]
    simp [bchAllTuples_self hm ℓ, List.replicate_succ]

private theorem bchAllTuples_eq_of_le {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∀ {ℓ S : ℕ}, (1 ≤ ℓ → S + 1 ≤ m₁ + ℓ) → bchAllTuples m₂ ℓ S = bchAllTuples m₁ ℓ S
  | 0, _, _ => rfl
  | ℓ + 1, S, hS => by
    have hS' := hS (Nat.succ_pos ℓ)
    conv_lhs => rw [bchAllTuples_succ, show m₂ = m₁ + (m₂ - m₁) by omega, ← List.range'_append,
      List.flatMap_append]
    rw [bchAllTuples_succ]
    have htail : ((List.range' (1 + 1 * m₁) (m₂ - m₁)).flatMap fun i =>
        if i ≤ S then (bchAllTuples (m₁ + (m₂ - m₁)) ℓ (S - i)).map (i :: ·) else []) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]; simp only [List.mem_flatMap, List.mem_range'_1]
      rintro is ⟨i, ⟨hi, _⟩, his⟩; split_ifs at his
      · rw [bchAllTuples_eq_nil_of_lt (by omega)] at his; simp at his
      · simp at his
    rw [htail, List.append_nil, ← show m₂ = m₁ + (m₂ - m₁) by omega]
    refine List.flatMap_congr fun i hi => ?_; simp only [List.mem_range'_1] at hi; split_ifs
    · exact congrArg (List.map (i :: ·)) (bchAllTuples_eq_of_le hm fun _ => by omega)
    · rfl

private theorem bchTuples_eq_nil_of_sum_le {m ℓ S : ℕ} (hℓ : 2 ≤ ℓ) (hS : S ≤ ℓ) :
    bchTuples m ℓ S = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro is his; rw [mem_bchTuples] at his
  rcases his with ⟨hlen, hpos, hsum, hne⟩
  have ⟨_, heq⟩ := sum_ge_len_of_pos fun x hx => (hpos x hx).1
  rw [bchLastTwoNe_eq_false_of_all_eq 1 (by omega) (heq.mp (by omega))] at hne
  exact Bool.false_ne_true hne

private theorem bchTuples_eq_nil_of_mul_le {m ℓ S : ℕ} (hℓ : 2 ≤ ℓ) (hS : ℓ * m ≤ S) :
    bchTuples m ℓ S = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro is his; rw [mem_bchTuples] at his
  rcases his with ⟨hlen, hbd, hsum, hne⟩
  have ⟨hle, heq⟩ := sum_le_mul_of_le m fun x hx => (hbd x hx).2
  rw [hlen] at hle heq
  rw [bchLastTwoNe_eq_false_of_all_eq m (by omega) (heq.mp (by omega))] at hne
  exact Bool.false_ne_true hne

/-- Right-nested commutator `ad_{Φ_{i₁}} ⋯ ad_{Φ_{i_{ℓ-1}}} Φ_{i_ℓ}` for `[i₁, ..., i_ℓ]`. -/
def bchNestedAd {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) : List ℕ → 𝒜
  | [] => 0
  | [i] => Φ i
  | i :: j :: rest => Φ i * bchNestedAd Φ (j :: rest) - bchNestedAd Φ (j :: rest) * Φ i

@[simp] theorem bchNestedAd_nil {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) :
    bchNestedAd Φ [] = 0 := by
  rw [bchNestedAd]

@[simp] theorem bchNestedAd_singleton {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) (i : ℕ) :
    bchNestedAd Φ [i] = Φ i := by
  rw [bchNestedAd]

@[simp] theorem bchNestedAd_cons {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) (i j : ℕ)
    (rest : List ℕ) :
    bchNestedAd Φ (i :: j :: rest) =
      Φ i * bchNestedAd Φ (j :: rest) - bchNestedAd Φ (j :: rest) * Φ i := by
  rw [bchNestedAd]

private theorem bchNestedAd_eq_zero_of_lastTwoNe_false {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) :
    ∀ {is : List ℕ}, bchLastTwoNe is = false → bchNestedAd Φ is = 0
  | [], h | [_], h => by simp [bchLastTwoNe] at h
  | [x, y], h => by simp only [bchLastTwoNe, bne_eq_false_iff_eq] at h; subst h; simp [bchNestedAd]
  | a :: b :: c :: rest, h => by
    rw [bchLastTwoNe] at h
    rw [bchNestedAd, bchNestedAd_eq_zero_of_lastTwoNe_false Φ (is := b :: c :: rest) h]; simp

/-- Filtering out tuples with `i_{ℓ-1} = i_ℓ` leaves the evaluated commutator sum unchanged. -/
theorem sum_bchTuples_eq_sum_bchAllTuples {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (Φ : ℕ → 𝒜) (m ℓ S : ℕ) :
    ((bchTuples m ℓ S).map fun is => (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum =
      ((bchAllTuples m ℓ S).map fun is => (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum := by
  rw [bchTuples_def]
  suffices ∀ L : List (List ℕ),
      ((L.filter bchLastTwoNe).map fun is => (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum =
        (L.map fun is => (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum from this _
  intro L; induction L with
  | nil => rfl
  | cons hd tl ih =>
    cases hp : bchLastTwoNe hd
    · rw [List.filter_cons_of_neg (by rw [hp]; decide), List.map_cons, List.sum_cons,
        bchNestedAd_eq_zero_of_lastTwoNe_false Φ hp, smul_zero, zero_add, ih]
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        ih]

private theorem sum_Icc_eq_range'_sum {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f k = ((List.range' a (b + 1 - a)).map f).sum := by
  by_cases hab : a ≤ b
  · have hset : (List.range' a (b + 1 - a)).toFinset = Finset.Icc a b := by
      ext k; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
    rw [← hset, List.sum_toFinset _ (List.nodup_range' (s := a) (n := b + 1 - a)
      (step := 1) Nat.one_pos)]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, show b + 1 - a = 0 by omega]; simp

private def scaleLieList (q : ℚ) (L : List (ℚ × BinaryLieExpr)) : List (ℚ × BinaryLieExpr) :=
  L.map fun p => (q * p.1, p.2)

private def bracketLieLists (L₁ L₂ : List (ℚ × BinaryLieExpr)) : List (ℚ × BinaryLieExpr) :=
  L₁.flatMap fun p₁ => L₂.map fun p₂ => (p₁.1 * p₂.1, .bracket p₁.2 p₂.2)

private def nestedAdLieLists (E : ℕ → List (ℚ × BinaryLieExpr)) :
    List ℕ → List (ℚ × BinaryLieExpr)
  | [] => []
  | [i] => E i
  | i :: j :: rest => bracketLieLists (E i) (nestedAdLieLists E (j :: rest))

private theorem evalBinaryLieList_flatMap {α 𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (l : List α) (g : α → List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList (l.flatMap g) A B = (l.map fun x => evalBinaryLieList (g x) A B).sum := by
  induction l with
  | nil => simp [evalBinaryLieList_def]
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]; simp [evalBinaryLieList_def]

private theorem evalBinaryLieList_scaleLieList {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (q : ℚ) (L : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList (scaleLieList q L) A B = (q : ℝ) • evalBinaryLieList L A B := by
  rw [scaleLieList, evalBinaryLieList_def, evalBinaryLieList_def]
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul, smul_add, ih]

private theorem evalBinaryLieList_bracketLieLists {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (L₁ L₂ : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList (bracketLieLists L₁ L₂) A B =
      evalBinaryLieList L₁ A B * evalBinaryLieList L₂ A B -
        evalBinaryLieList L₂ A B * evalBinaryLieList L₁ A B := by
  have hinner : ∀ (hd₁ : ℚ × BinaryLieExpr) (M : List (ℚ × BinaryLieExpr)),
      evalBinaryLieList (M.map fun p₂ => (hd₁.1 * p₂.1, BinaryLieExpr.bracket hd₁.2 p₂.2)) A B =
        ((hd₁.1 : ℝ) • hd₁.2.eval A B) * evalBinaryLieList M A B -
          evalBinaryLieList M A B * ((hd₁.1 : ℝ) • hd₁.2.eval A B) := by
    intro hd₁ M; simp_rw [evalBinaryLieList_def]; induction M with
    | nil => simp
    | cons _ _ ih₂ =>
      simp only [List.map_cons, List.sum_cons, BinaryLieExpr.eval_bracket, Rat.cast_mul, ih₂,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, add_mul]; module
  rw [bracketLieLists, evalBinaryLieList_flatMap]; induction L₁ with
  | nil => simp [evalBinaryLieList_def]
  | cons hd₁ _ ih₁ =>
    simp only [List.map_cons, List.sum_cons]; rw [hinner, ih₁]
    simp_rw [evalBinaryLieList_def]; simp only [List.map_cons, List.sum_cons]; noncomm_ring

private theorem evalBinaryLieList_nestedAdLieLists {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (E : ℕ → List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    ∀ is : List ℕ, evalBinaryLieList (nestedAdLieLists E is) A B =
      bchNestedAd (fun i => evalBinaryLieList (E i) A B) is
  | [] => by simp [nestedAdLieLists, bchNestedAd, evalBinaryLieList_def]
  | [_] => by simp [nestedAdLieLists, bchNestedAd]
  | i :: j :: rest => by
    simp only [nestedAdLieLists, bchNestedAd, evalBinaryLieList_bracketLieLists,
      evalBinaryLieList_nestedAdLieLists E A B (j :: rest)]

private theorem scaleLieList_deg {q : ℚ} {L : List (ℚ × BinaryLieExpr)} {d : ℕ}
    (hL : ∀ p ∈ L, p.2.deg = d) : ∀ p ∈ scaleLieList q L, p.2.deg = d := by
  intro p hp; rcases List.mem_map.mp hp with ⟨r, hr, rfl⟩; exact hL r hr

private theorem nestedAdLieLists_deg (E : ℕ → List (ℚ × BinaryLieExpr)) :
    ∀ {is : List ℕ}, is ≠ [] → (∀ i ∈ is, ∀ p ∈ E i, p.2.deg = i) →
      ∀ p ∈ nestedAdLieLists E is, p.2.deg = is.sum
  | [], hne, _ => absurd rfl hne
  | [i], _, hdeg => fun p hp => by simpa [nestedAdLieLists] using hdeg i List.mem_cons_self p hp
  | i :: j :: rest, _, hdeg => fun p hp => by
    simp only [nestedAdLieLists, bracketLieLists, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    simp [hdeg i List.mem_cons_self p₁ hp₁, nestedAdLieLists_deg E (List.cons_ne_nil j rest)
      (fun u hu => hdeg u (List.mem_cons_of_mem i hu)) p₂ hp₂]

end BCHCombinatorics

section BCHSeries

private def bchPhiExprStep (prev : ℕ → List (ℚ × BinaryLieExpr)) (n : ℕ) :
    List (ℚ × BinaryLieExpr) :=
  scaleLieList (1 / (n : ℚ))
    ([(1 / ((n - 1)! : ℚ), BinaryLieExpr.adPowExpr (n - 1) .genA .genB)] ++
      (List.range' 2 (n - 2)).flatMap fun ℓ =>
        (bchTuples (n - 1) ℓ n).flatMap fun is =>
          scaleLieList (-((is.getLastD 0 : ℚ) / (ℓ ! : ℚ))) (nestedAdLieLists prev is))

private def bchPhiExprAux : ℕ → ℕ → List (ℚ × BinaryLieExpr)
  | 0 => fun _ => []
  | 1 => fun j => if j = 1 then [(1, .genA), (1, .genB)] else []
  | k + 2 =>
    let prev := bchPhiExprAux (k + 1)
    let cur := bchPhiExprStep prev (k + 2)
    fun j => if j = k + 2 then cur else prev j

/-- Syntactic homogeneous Lie polynomial `Φ_n(A, B)` as a `ℚ`-linear combination of formal Lie
bracket trees. -/
def bchPhiExpr (n : ℕ) : List (ℚ × BinaryLieExpr) := bchPhiExprAux n n

@[simp] theorem bchPhiExpr_zero : bchPhiExpr 0 = [] := by rw [bchPhiExpr, bchPhiExprAux]
@[simp] theorem bchPhiExpr_one : bchPhiExpr 1 = [(1, .genA), (1, .genB)] := by
  rw [bchPhiExpr, bchPhiExprAux]; simp

private theorem bchPhiExprAux_eq_of_le :
    ∀ {m j : ℕ}, j ≤ m → bchPhiExprAux m j = bchPhiExpr j
  | 0, j, hj => by cases j with | zero => rfl | succ _ => omega
  | 1, j, hj => by rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl
  | k + 2, j, hj => by
    by_cases hjeq : j = k + 2
    · subst hjeq; rfl
    · simp only [bchPhiExprAux, hjeq, ↓reduceIte]; exact bchPhiExprAux_eq_of_le (by omega)

private theorem nestedAdLieLists_congr {E₁ E₂ : ℕ → List (ℚ × BinaryLieExpr)} :
    ∀ {is : List ℕ}, (∀ i ∈ is, E₁ i = E₂ i) → nestedAdLieLists E₁ is = nestedAdLieLists E₂ is
  | [], _ => rfl
  | [i], h => by simp [nestedAdLieLists, h i List.mem_cons_self]
  | i :: j :: rest, h => by
    simp only [nestedAdLieLists, h i List.mem_cons_self,
      nestedAdLieLists_congr (is := j :: rest) fun u hu => h u (List.mem_cons_of_mem i hu)]

private theorem bchPhiExpr_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    bchPhiExpr n = bchPhiExprStep bchPhiExpr n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [bchPhiExpr, bchPhiExprAux]; simp only [↓reduceIte, bchPhiExprStep]; congr 2
  refine List.flatMap_congr fun ℓ _ => List.flatMap_congr fun is his => ?_
  rw [mem_bchTuples] at his
  exact congrArg _ (nestedAdLieLists_congr fun i hi => bchPhiExprAux_eq_of_le (his.2.1 i hi).2)

theorem bchPhiExpr_deg : ∀ {n : ℕ}, 1 ≤ n → ∀ p ∈ bchPhiExpr n, p.2.deg = n := by
  intro n hn; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · intro p hp; rw [bchPhiExpr_one] at hp
      rcases List.mem_cons.mp hp with rfl | hp'; · simp
      rcases List.mem_singleton.mp hp' with rfl; simp
    · rw [bchPhiExpr_of_two_le hn2, bchPhiExprStep]; refine scaleLieList_deg fun p hp => ?_
      rcases List.mem_append.mp hp with hlin | hnonlin
      · rcases List.mem_singleton.mp hlin with rfl; simp; omega
      · simp only [List.mem_flatMap] at hnonlin; rcases hnonlin with ⟨ℓ, hℓ, is, his, hp'⟩
        rw [mem_bchTuples] at his; refine scaleLieList_deg ?_ p hp'; rw [← his.2.2.1]
        refine nestedAdLieLists_deg bchPhiExpr ?_ fun i hi =>
          ih i (by have := (his.2.1 i hi).2; omega) (his.2.1 i hi).1
        intro hnil; rw [hnil] at his; simp only [List.length_nil] at his
        simp only [List.mem_range'_1] at hℓ; omega

/-- Explicit `ℚ`-linear combination of right-nested commutator words representing `Φ_n(A, B)`. -/
def bchPhiRightNested (n : ℕ) : List (ℚ × BinaryLieExpr.RightNestedWord) :=
  (bchPhiExpr n).flatMap fun p => p.2.toRightNested.map fun q => (p.1 * (q.1 : ℚ), q.2)

theorem bchPhiRightNested_def (n : ℕ) :
    bchPhiRightNested n =
      (bchPhiExpr n).flatMap fun p => p.2.toRightNested.map fun q => (p.1 * (q.1 : ℚ), q.2) := by
  rw [bchPhiRightNested]

theorem bchPhiRightNested_len {n : ℕ} (hn : 1 ≤ n) :
    ∀ p ∈ bchPhiRightNested n, p.2.len = n := by
  intro p hp; rw [bchPhiRightNested_def] at hp; simp only [List.mem_flatMap, List.mem_map] at hp
  rcases hp with ⟨r, hr, q, hq, rfl⟩; rw [r.2.toRightNested_len q hq, bchPhiExpr_deg hn r hr]

section AlgebraicBCH

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]

/-- Evaluates the `n`-th homogeneous BCH Lie polynomial `Φ_n(A, B)` in a real algebra. -/
noncomputable def bchPhi (n : ℕ) (A B : 𝒜) : 𝒜 := evalBinaryLieList (bchPhiExpr n) A B

theorem bchPhi_def (n : ℕ) (A B : 𝒜) : bchPhi n A B = evalBinaryLieList (bchPhiExpr n) A B := by
  rw [bchPhi]

@[simp] theorem bchPhi_zero (A B : 𝒜) : bchPhi 0 A B = 0 := by
  simp [bchPhi_def, evalBinaryLieList_def]

/-- Right-nested commutator expansion of `Φ_n(A, B)`. -/
theorem bchPhi_eq_rightNested (n : ℕ) (A B : 𝒜) :
    bchPhi n A B = ((bchPhiRightNested n).map fun p => (p.1 : ℝ) • p.2.eval A B).sum := by
  rw [bchPhi_def, evalBinaryLieList_def, bchPhiRightNested_def]; induction bchPhiExpr n with
  | nil => simp
  | cons hd _ ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, ← ih]; congr 1; rw [← hd.2.toRightNested_eval A B]
    induction hd.2.toRightNested with
    | nil => simp
    | cons _ _ ihq =>
      simp only [List.map_cons, List.sum_cons, smul_add, ihq, Rat.cast_mul, Rat.cast_intCast,
        mul_smul, Int.cast_smul_eq_zsmul]

/-- Commutator polynomial `ℱ_{n-1}(Φ₁, ..., Φ_{n-1})` in the ODE recursion.
-/
noncomputable def bchNonlinearF (n : ℕ) (Φ : ℕ → 𝒜) : 𝒜 :=
  ∑ ℓ ∈ Finset.Icc 2 (n - 1), (1 / (ℓ ! : ℝ)) •
    ((bchTuples (n - 1) ℓ n).map fun is => (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum

theorem bchNonlinearF_def (n : ℕ) (Φ : ℕ → 𝒜) :
    bchNonlinearF n Φ = ∑ ℓ ∈ Finset.Icc 2 (n - 1), (1 / (ℓ ! : ℝ)) •
      ((bchTuples (n - 1) ℓ n).map fun is => (is.getLastD 0 : ℝ) • bchNestedAd Φ is).sum := by
  rw [bchNonlinearF]

/-- Recursive ODE identity `(1 / (n - 1)!) • ad_A^(n - 1) B = n • Φ_n + ℱ_{n-1}` (`n ≥ 2`). -/
theorem adPow_eq_bchPhi_add_bchNonlinearF {n : ℕ} (hn : 2 ≤ n) (A B : 𝒜) :
    ((1 : ℝ) / ((n - 1)! : ℝ)) • adPow A (n - 1) B =
      (n : ℝ) • bchPhi n A B + bchNonlinearF n (fun j => bchPhi j A B) := by
  have hbch : bchPhi n A B = (1 / (n : ℝ)) • (((1 : ℝ) / ((n - 1)! : ℝ)) • adPow A (n - 1) B -
      bchNonlinearF n (fun j => bchPhi j A B)) := by
    have hlin : evalBinaryLieList
        [(1 / ((n - 1)! : ℚ), BinaryLieExpr.adPowExpr (n - 1) .genA .genB)] A B =
        ((1 : ℝ) / ((n - 1)! : ℝ)) • adPow A (n - 1) B := by simp [evalBinaryLieList_def]
    have sapp : ∀ L₁ L₂ : List (ℚ × BinaryLieExpr),
        evalBinaryLieList (L₁ ++ L₂) A B = evalBinaryLieList L₁ A B + evalBinaryLieList L₂ A B :=
      fun _ _ => by simp [evalBinaryLieList_def]
    rw [bchPhi_def, bchPhiExpr_of_two_le hn, bchPhiExprStep, evalBinaryLieList_scaleLieList, sapp,
      hlin]
    simp only [one_div, Rat.cast_inv, Rat.cast_natCast]; congr 1
    rw [sub_eq_add_neg, evalBinaryLieList_flatMap, bchNonlinearF_def, sum_Icc_eq_range'_sum,
      show n - 1 + 1 - 2 = n - 2 by omega]; congr 1
    have hneg : ∀ l : List ℕ, ∀ f : ℕ → 𝒜, -((l.map f).sum) = (l.map fun x => -f x).sum := by
      intro l f; induction l with
      | nil => simp
      | cons _ _ ih => simp [ih, neg_add_rev]; abel
    rw [hneg]; refine congrArg List.sum (List.map_congr_left fun ℓ _ => ?_)
    rw [evalBinaryLieList_flatMap]; induction bchTuples (n - 1) ℓ n with
    | nil => simp
    | cons is rest ihr =>
      rw [List.map_cons, List.sum_cons, ihr]
      simp only [List.map_cons, List.sum_cons, evalBinaryLieList_scaleLieList,
        evalBinaryLieList_nestedAdLieLists, ← bchPhi_def, Rat.cast_neg, Rat.cast_div,
        Rat.cast_natCast, one_div]; module
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hbch, smul_smul, mul_one_div_cancel hn0, one_smul, sub_add_cancel]

private theorem bchPhi_eq_of_sub {n : ℕ} (hn : 2 ≤ n) (A B X : 𝒜)
    (h : ((1 : ℝ) / ((n - 1)! : ℝ)) • adPow A (n - 1) B -
      bchNonlinearF n (fun j => bchPhi j A B) = (n : ℝ) • X) : bchPhi n A B = X := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := eq_sub_of_add_eq (adPow_eq_bchPhi_add_bchNonlinearF hn A B).symm
  rw [← inv_smul_smul₀ hn0 (bchPhi n A B), h1, h, inv_smul_smul₀ hn0 X]

@[simp] theorem bchPhi_one (A B : 𝒜) : bchPhi 1 A B = A + B := by
  simp [bchPhi_def, evalBinaryLieList_def]

theorem bchPhi_two (A B : 𝒜) : bchPhi 2 A B = (1 / 2 : ℝ) • (A * B - B * A) := by
  refine bchPhi_eq_of_sub le_rfl A B _ ?_
  simp only [bchNonlinearF_def, Nat.reduceSub, Finset.Icc_eq_empty_of_lt (by decide : 1 < 2),
    Finset.sum_empty, sub_zero, Nat.factorial_one, Nat.cast_one, div_one, one_smul, adPow_succ,
    adPow_zero, Nat.cast_ofNat]; module

theorem bchPhi_three (A B : 𝒜) :
    bchPhi 3 A B = (1 / 12 : ℝ) • (adPow A 2 B - adPow B 1 (A * B - B * A)) := by
  refine bchPhi_eq_of_sub (by decide) A B _ ?_
  rw [bchNonlinearF_def, show Finset.Icc 2 (3 - 1) = {2} by decide, Finset.sum_singleton,
    show bchTuples 2 2 3 = [ [1, 2], [2, 1] ] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getLastD_cons,
    List.getLastD_nil, bchNestedAd, bchPhi_one, bchPhi_two, Nat.reduceSub, Nat.factorial_two,
    Nat.cast_ofNat, Nat.cast_one, adPow_succ, adPow_zero, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; module

theorem bchPhi_four (A B : 𝒜) : bchPhi 4 A B = -(1 / 24 : ℝ) • adPow B 1 (adPow A 2 B) := by
  refine bchPhi_eq_of_sub (by decide) A B _ ?_
  rw [bchNonlinearF_def, show Finset.Icc 2 (4 - 1) = {2, 3} by decide, Finset.sum_pair (by decide),
    show bchTuples 3 2 4 = [ [1, 3], [3, 1] ] by decide,
    show bchTuples 3 3 4 = [ [1, 1, 2], [1, 2, 1] ] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.getLastD_cons,
    List.getLastD_nil, bchNestedAd, bchPhi_one, bchPhi_two, bchPhi_three, Nat.reduceSub,
    Nat.factorial, Nat.cast_ofNat, Nat.cast_one, adPow_succ, adPow_zero, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]; module

theorem bchPhi_five (A B : 𝒜) :
    bchPhi 5 A B =
      -(1 / 720 : ℝ) • adPow A 4 B - (1 / 180 : ℝ) • adPow B 1 (adPow A 3 B) +
        (1 / 180 : ℝ) • adPow B 2 (adPow A 2 B) + (1 / 720 : ℝ) • adPow B 3 (adPow A 1 B) -
        (1 / 120 : ℝ) • adPow (A * B - B * A) 1 (adPow A 2 B) -
        (1 / 360 : ℝ) • adPow (A * B - B * A) 1 (adPow B 1 (adPow A 1 B)) := by
  refine bchPhi_eq_of_sub (by decide) A B _ ?_
  rw [bchNonlinearF_def, sum_Icc_eq_range'_sum,
    show List.range' 2 (5 - 1 + 1 - 2) = [2, 3, 4] by decide]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    show bchTuples 4 2 5 = [ [1, 4], [2, 3], [3, 2], [4, 1] ] by decide,
    show bchTuples 4 3 5 = [ [1, 1, 3], [1, 3, 1], [2, 1, 2], [2, 2, 1] ] by decide,
    show bchTuples 4 4 5 = [ [1, 1, 1, 2], [1, 1, 2, 1] ] by decide,
    List.getLastD_cons, List.getLastD_nil, bchNestedAd, bchPhi_one, bchPhi_two, bchPhi_three,
    bchPhi_four, Nat.reduceSub, Nat.factorial, Nat.cast_ofNat, Nat.cast_one, adPow_succ, adPow_zero,
    neg_smul, mul_neg, neg_mul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, add_mul,
    mul_sub, sub_mul, mul_assoc]; module

/-- Truncated BCH series `Z^[m](tA, tB) = ∑_{j=1}^m t^j • Φ_j(A, B)`. -/
noncomputable def bchTrunc (m : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ j ∈ Finset.Icc 1 m, t ^ j • bchPhi j A B

theorem bchTrunc_def (m : ℕ) (t : ℝ) (A B : 𝒜) :
    bchTrunc m t A B = ∑ j ∈ Finset.Icc 1 m, t ^ j • bchPhi j A B := by rw [bchTrunc]

/-- Formal `t`-derivative `\dot{Z}^[m](tA, tB) = ∑_{j=1}^m (j * t^(j - 1)) • Φ_j(A, B)`. -/
noncomputable def bchTruncDeriv (m : ℕ) (t : ℝ) (A B : 𝒜) : 𝒜 :=
  ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * t ^ (j - 1)) • bchPhi j A B

theorem bchTruncDeriv_def (m : ℕ) (t : ℝ) (A B : 𝒜) :
    bchTruncDeriv m t A B = ∑ j ∈ Finset.Icc 1 m, ((j : ℝ) * t ^ (j - 1)) • bchPhi j A B := by
  rw [bchTruncDeriv]

@[simp] theorem bchTrunc_zero (m : ℕ) (A B : 𝒜) : bchTrunc m 0 A B = 0 := by
  rw [bchTrunc_def]; exact Finset.sum_eq_zero fun j hj => by
    rw [Finset.mem_Icc] at hj; rw [zero_pow (by omega), zero_smul]

theorem bchTrunc_one (t : ℝ) (A B : 𝒜) : bchTrunc 1 t A B = t • (A + B) := by simp [bchTrunc_def]

theorem bchTrunc_two (t : ℝ) (A B : 𝒜) :
    bchTrunc 2 t A B = t • (A + B) + (t ^ 2 / 2) • (A * B - B * A) := by
  rw [bchTrunc_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide), pow_one,
    bchPhi_one, bchPhi_two, smul_smul]; ring_nf

theorem bchTruncDeriv_two (t : ℝ) (A B : 𝒜) :
    bchTruncDeriv 2 t A B = (A + B) + t • (A * B - B * A) := by
  rw [bchTruncDeriv_def, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide),
    bchPhi_one, bchPhi_two]
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, smul_smul]; ring_nf

/-- Residual polynomial `ℛ^[m](s)` in Theorem 1. -/
noncomputable def bchResidual (m : ℕ) (s : ℝ) (A B : 𝒜) : 𝒜 :=
  A + ∑ k ∈ Finset.range m, (s ^ k / (k ! : ℝ)) • adPow A k B -
    ∑ k ∈ Finset.range (m - 1),
      (1 / ((k + 1)! : ℝ)) • adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B)

theorem bchResidual_def (m : ℕ) (s : ℝ) (A B : 𝒜) :
    bchResidual m s A B = A + ∑ k ∈ Finset.range m, (s ^ k / (k ! : ℝ)) • adPow A k B -
      ∑ k ∈ Finset.range (m - 1),
        (1 / ((k + 1)! : ℝ)) • adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B) := by
  rw [bchResidual]

theorem bchResidual_two (s : ℝ) (A B : 𝒜) : bchResidual 2 s A B = 0 := by
  rw [bchResidual_def, show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp only [Nat.reduceSub, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, one_smul, adPow_zero, pow_one, Nat.factorial_one, adPow_succ,
    bchTruncDeriv_two]; module

theorem adPow_bchTrunc_two (s : ℝ) (A B : 𝒜) :
    adPow (bchTrunc 2 s A B) 1 (bchTruncDeriv 2 s A B) =
      (s ^ 2 / 2) • (adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)) := by
  rw [bchTrunc_two, bchTruncDeriv_two]
  simp only [adPow_succ, adPow_zero, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add,
    add_mul, mul_sub, sub_mul, mul_assoc]; module

end AlgebraicBCH

end BCHSeries

section AnalyticEstimates

theorem bchPhi_mem_skewAdjoint {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜]
    [NormedAlgebra ℝ 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) (n : ℕ) :
    bchPhi n A B ∈ skewAdjoint 𝒜 := by
  rw [bchPhi_def, evalBinaryLieList_def]; induction bchPhiExpr n with
  | nil => exact zero_mem _
  | cons hd _ ih =>
    exact add_mem (smul_mem_skewAdjoint (BinaryLieExpr.eval_mem_skewAdjoint hA hB hd.2)) ih

theorem bchTrunc_mem_skewAdjoint {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜]
    [NormedAlgebra ℝ 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    (m : ℕ) (t : ℝ) : bchTrunc m t A B ∈ skewAdjoint 𝒜 := by
  rw [bchTrunc_def]; exact sum_mem fun j _ => smul_mem_skewAdjoint (bchPhi_mem_skewAdjoint hA hB j)

theorem bchTruncDeriv_mem_skewAdjoint {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [ContinuousStar 𝒜]
    [NormedAlgebra ℝ 𝒜] {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    (m : ℕ) (t : ℝ) : bchTruncDeriv m t A B ∈ skewAdjoint 𝒜 := by
  rw [bchTruncDeriv_def]
  exact sum_mem fun j _ => smul_mem_skewAdjoint (bchPhi_mem_skewAdjoint hA hB j)

theorem hasDerivAt_bchTrunc {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (m : ℕ) (t : ℝ) (A B : 𝒜) :
    HasDerivAt (fun s => bchTrunc m s A B) (bchTruncDeriv m t A B) t := by
  simp_rw [bchTrunc_def, bchTruncDeriv_def]
  exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_pow j t).smul_const (bchPhi j A B)

private theorem intervalIntegral_pow (n : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, s ^ n) = t ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (s ^ n) s :=
    fun s => ((hasDerivAt_pow (n + 1) s).div_const _).congr_deriv (by
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (Continuous.intervalIntegrable (by fun_prop) 0 t), zero_pow (Nat.succ_ne_zero n), zero_div,
    sub_zero]

/-- Exact differential equation `(d/ds)(exp (s • A) * exp (s • B)) = M₁(s) * F₁(s)`. -/
theorem hasDerivAt_exp_mul_exp {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]
    (A B : 𝒜) (s : ℝ) :
    HasDerivAt (fun u : ℝ => exp (u • A) * exp (u • B))
      ((A + exp (s • A) * B * exp (-s • A)) * (exp (s • A) * exp (s • B))) s := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  refine ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).mul
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s)).congr_deriv ?_
  have hinv : exp (-s • A) * exp (s • A) = 1 := by
    rw [neg_smul, ← exp_add_of_commute (Commute.refl (s • A)).neg_left, neg_add_cancel, exp_zero]
  calc A * exp (s • A) * exp (s • B) + exp (s • A) * (B * exp (s • B))
      = A * (exp (s • A) * exp (s • B)) + exp (s • A) * B * 1 * exp (s • B) := by noncomm_ring
    _ = A * (exp (s • A) * exp (s • B)) +
          exp (s • A) * B * (exp (-s • A) * exp (s • A)) * exp (s • B) := by rw [hinv]
    _ = (A + exp (s • A) * B * exp (-s • A)) * (exp (s • A) * exp (s • B)) := by noncomm_ring

section CStarBounds

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
  [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜]

private theorem genM1_mem_skewAdjoint {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) (s : ℝ) :
    A + exp (s • A) * B * exp (-s • A) ∈ skewAdjoint 𝒜 := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hstar : ∀ y ∈ skewAdjoint 𝒜, star (exp y) = exp (-y) := fun y hy =>
    left_inv_eq_right_inv (Unitary.mem_iff.mp (exp_mem_unitary_of_skewAdjoint hy)).1
      (by rw [← exp_add_of_commute (Commute.refl y).neg_right, add_neg_cancel, exp_zero])
  refine add_mem hA ?_; rw [skewAdjoint.mem_iff, star_mul, star_mul]
  have h1 : star (exp (s • A)) = exp (-s • A) := by
    simpa [neg_smul] using hstar _ (smul_mem_skewAdjoint hA)
  have h2 : star (exp (-s • A)) = exp (s • A) := by
    simpa [neg_smul] using hstar _ (smul_mem_skewAdjoint (r := -s) hA)
  rw [h1, h2, skewAdjoint.mem_iff.mp hB]; noncomm_ring

/-- **Lie--Trotter error bound (`m = 1`)**:
`‖exp (t • A) * exp (t • B) - exp (t • (A + B))‖ ≤ (t ^ 2 / 2) * ‖[A, B]‖`. -/
theorem lie_trotter_bound {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (t • (A + B))‖ ≤ (t ^ 2 / 2) * ‖A * B - B * A‖ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  let M₁ : ℝ → 𝒜 := fun s => A + exp (s • A) * B * exp (-s • A)
  have hM₁_cont : Continuous M₁ := by dsimp [M₁]; fun_prop
  have hg : Continuous fun s : ℝ => s * ‖A * B - B * A‖ := by fun_prop
  refine (unitary_ivp_diff_norm_le hM₁_cont continuous_const (genM1_mem_skewAdjoint hA hB)
    (fun _ => add_mem hA hB) (hasDerivAt_exp_mul_exp A B) (by simp)
    (fun s => hasDerivAt_exp_smul_const' (𝕂 := ℝ) (A + B) s) (by simp) ht).trans ?_
  refine (intervalIntegral.integral_mono_on ht
    ((hM₁_cont.sub continuous_const).norm.intervalIntegrable 0 t)
    (hg.intervalIntegrable 0 t) fun s hs => ?_).trans_eq ?_
  · have hdiff : M₁ s - (A + B) = s • taylorAdRemainder 1 s A B := by
      dsimp only [M₁]; rw [exp_smul_mul_exp_neg_smul_eq (n := 1) le_rfl s A B]
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, one_smul, adPow_zero, pow_one]; abel
    simp only [Pi.sub_apply]; rw [hdiff, norm_smul, Real.norm_of_nonneg hs.1]
    have hrem := norm_taylorAdRemainder_le le_rfl s hA B
    simp only [Nat.factorial_one, Nat.cast_one, div_one, one_mul, adPow_succ, adPow_zero] at hrem
    exact mul_le_mul_of_nonneg_left hrem hs.1
  · rw [intervalIntegral.integral_mul_const, show (fun s : ℝ => s) = (fun s : ℝ => s ^ 1) by
      ext s; simp, intervalIntegral_pow]; push_cast; ring

theorem lie_trotter_bchTrunc_bound {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 1 t A B)‖ ≤ (t ^ 2 / 2) * ‖A * B - B * A‖ := by
  rw [bchTrunc_one]; exact lie_trotter_bound hA hB ht

private theorem continuous_adPow {X ℬ : Type*} [TopologicalSpace X] [NormedRing ℬ]
    {f g : X → ℬ} (hf : Continuous f) (hg : Continuous g) :
    ∀ k : ℕ, Continuous fun x => adPow (f x) k (g x)
  | 0 => by simpa using hg
  | k + 1 => by
    simp_rw [adPow_succ]
    exact (hf.mul (continuous_adPow hf hg k)).sub ((continuous_adPow hf hg k).mul hf)

/-- **Theorem 1**:
Integral remainder bound for `‖exp (t • A) * exp (t • B) - exp (Z^[m](tA, tB))‖` (`m ≥ 2`). -/
theorem bch_general_bound {m : ℕ} (hm : 2 ≤ m) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc m t A B)‖ ≤
      (∫ s in (0 : ℝ)..t, ‖bchResidual m s A B‖) +
        (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ +
        (1 / (m ! : ℝ)) *
          ∫ s in (0 : ℝ)..t, ‖adPow (bchTrunc m s A B) (m - 1) (bchTruncDeriv m s A B)‖ := by
  let _ := TauCeti.normedAlgebraRatOfReal (R := 𝒜)
  have hZ : Continuous fun s => bchTrunc m s A B := by simp_rw [bchTrunc_def]; fun_prop
  have hZd : Continuous fun s => bchTruncDeriv m s A B := by simp_rw [bchTruncDeriv_def]; fun_prop
  let M₁ : ℝ → 𝒜 := fun s => A + exp (s • A) * B * exp (-s • A)
  let M₂ : ℝ → 𝒜 := fun s => dexpIntegral (bchTrunc m s A B) (bchTruncDeriv m s A B)
  have hM₁ : Continuous M₁ := by dsimp [M₁]; fun_prop
  have hM₂ : Continuous M₂ := continuous_dexpIntegral hZ hZd
  refine (unitary_ivp_diff_norm_le hM₁ hM₂ (genM1_mem_skewAdjoint hA hB)
    (fun s => dexpIntegral_mem_skewAdjoint (bchTrunc_mem_skewAdjoint hA hB m s)
      (bchTruncDeriv_mem_skewAdjoint hA hB m s))
    (hasDerivAt_exp_mul_exp A B) (by simp)
    (fun s => hasDerivAt_exp_comp (hasDerivAt_bchTrunc m s A B)) (by simp) ht).trans ?_
  let f₁ : ℝ → ℝ := fun s => ‖bchResidual m s A B‖
  let f₂ : ℝ → ℝ := fun s => s ^ m * ((1 / (m ! : ℝ)) * ‖adPow A m B‖)
  let f₃ : ℝ → ℝ := fun s =>
    (1 / (m ! : ℝ)) * ‖adPow (bchTrunc m s A B) (m - 1) (bchTruncDeriv m s A B)‖
  have hf₁ : Continuous f₁ := by
    have hc : ∀ k, Continuous fun s =>
        (1 / ((k + 1)! : ℝ)) • adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B) :=
      fun k => (continuous_adPow hZ hZd k).const_smul _
    dsimp [f₁]; simp_rw [bchResidual_def]; fun_prop
  have hf₂ : Continuous f₂ := by dsimp [f₂]; fun_prop
  have hf₃ : Continuous f₃ := continuous_const.mul ((continuous_adPow hZ hZd (m - 1)).norm)
  refine (intervalIntegral.integral_mono_on ht
    ((hM₁.sub hM₂).norm.intervalIntegrable (μ := volume) 0 t)
    (((hf₁.add hf₂).add hf₃).intervalIntegrable (μ := volume) 0 t) fun s hs => ?_).trans_eq ?_
  · have hdiff : M₁ s - M₂ s = bchResidual m s A B + s ^ m • taylorAdRemainder m s A B -
        ∫ x in (0 : ℝ)..1, x ^ (m - 1) •
          taylorAdRemainder (m - 1) x (bchTrunc m s A B) (bchTruncDeriv m s A B) := by
      dsimp only [M₁, M₂]; rw [exp_smul_mul_exp_neg_smul_eq (n := m) (by omega) s A B,
        dexpIntegral_eq_sum_add_remainder hm (bchTrunc m s A B) (bchTruncDeriv m s A B),
        bchResidual_def]; abel
    simp only [Pi.sub_apply, Pi.add_apply]; rw [hdiff]
    have htri1 := norm_sub_le (bchResidual m s A B + s ^ m • taylorAdRemainder m s A B)
      (∫ x in (0 : ℝ)..1, x ^ (m - 1) •
        taylorAdRemainder (m - 1) x (bchTrunc m s A B) (bchTruncDeriv m s A B))
    have htri2 := norm_add_le (bchResidual m s A B) (s ^ m • taylorAdRemainder m s A B)
    have hpow : 0 ≤ s ^ m := pow_nonneg hs.1 m
    have hG1 : ‖s ^ m • taylorAdRemainder m s A B‖ ≤ f₂ s := by
      rw [norm_smul, Real.norm_of_nonneg hpow]
      exact mul_le_mul_of_nonneg_left (norm_taylorAdRemainder_le (by omega) s hA B) hpow
    have hG2 := norm_integral_pow_smul_taylorAdRemainder_le hm
      (bchTrunc_mem_skewAdjoint hA hB m s) (bchTruncDeriv m s A B)
    dsimp only [f₁, f₃] at *; linarith
  · have hadd1 : (∫ u in (0 : ℝ)..t, (f₁ + f₂ + f₃) u) =
        (∫ u in (0 : ℝ)..t, (f₁ + f₂) u) + ∫ u in (0 : ℝ)..t, f₃ u :=
      intervalIntegral.integral_add ((hf₁.add hf₂).intervalIntegrable (μ := volume) 0 t)
        (hf₃.intervalIntegrable (μ := volume) 0 t)
    have hadd2 : (∫ u in (0 : ℝ)..t, (f₁ + f₂) u) =
        (∫ u in (0 : ℝ)..t, f₁ u) + ∫ u in (0 : ℝ)..t, f₂ u :=
      intervalIntegral.integral_add (hf₁.intervalIntegrable (μ := volume) 0 t)
        (hf₂.intervalIntegrable (μ := volume) 0 t)
    rw [hadd1, hadd2]; dsimp only [f₁, f₂, f₃]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
      intervalIntegral_pow]
    congr 1; congr 1; rw [Nat.factorial_succ, Nat.cast_mul]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmfac : ((m ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hmfac]

/-- **Sharp second-order BCH error bound**: -/
theorem bch_bound_two_sharp {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 2 t A B)‖ ≤
      (t ^ 3 / 6) * ‖adPow A 2 B‖ +
        (t ^ 3 / 12) * ‖adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)‖ := by
  refine (bch_general_bound (m := 2) le_rfl hA hB ht).trans_eq ?_
  simp only [Nat.reduceSub, bchResidual_two, norm_zero, intervalIntegral.integral_zero, zero_add,
    adPow_bchTrunc_two]
  have hcongr : (∫ s in (0 : ℝ)..t,
      ‖(s ^ 2 / 2) • (adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B))‖) =
      ∫ s in (0 : ℝ)..t,
        (s ^ 2 / 2) * ‖adPow A 2 B + (B * (A * B - B * A) - (A * B - B * A) * B)‖ :=
    intervalIntegral.integral_congr fun s _ => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hcongr]; simp only [div_eq_mul_inv, intervalIntegral.integral_mul_const, intervalIntegral_pow,
    Nat.factorial]; push_cast; ring

/-- **Triangle-inequality second-order BCH error bound**: -/
theorem bch_bound_two {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc 2 t A B)‖ ≤
      (t ^ 3 / 4) * ‖adPow A 2 B‖ + (t ^ 3 / 12) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖ := by
  refine (bch_bound_two_sharp hA hB ht).trans ?_
  have := norm_add_le (adPow A 2 B) (B * (A * B - B * A) - (A * B - B * A) * B)
  have : 0 ≤ t ^ 3 / 12 := by positivity
  nlinarith

/-- **Unit-time second-order BCH error bound**: -/
theorem bch_bound_two_unit {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    ‖exp A * exp B - exp (A + B + (1 / 2 : ℝ) • (A * B - B * A))‖ ≤
      (1 / 4 : ℝ) * ‖adPow A 2 B‖ + (1 / 12 : ℝ) * ‖B * (A * B - B * A) - (A * B - B * A) * B‖ := by
  have h := bch_bound_two hA hB zero_le_one; rw [bchTrunc_two] at h; simpa [one_smul] using h

end CStarBounds

end AnalyticEstimates

section PolynomialBounds

/-- Syntactic Lie-list representation of `f_j^{(k)}`. -/
def bchCoeffFExpr (m k j : ℕ) : List (ℚ × BinaryLieExpr) :=
  (bchTuples m (k + 1) (j + 1)).flatMap fun is =>
    scaleLieList (is.getLastD 0 : ℚ) (nestedAdLieLists bchPhiExpr is)

/-- Syntactic Lie-list representation of `r_j`. -/
def bchCoeffRExpr (m j : ℕ) : List (ℚ × BinaryLieExpr) :=
  (List.range' 2 (m - 2)).flatMap fun ℓ =>
    scaleLieList (1 / (ℓ ! : ℚ)) (bchCoeffFExpr m (ℓ - 1) j)

/-- Evaluated polynomial coefficient `f_j^{(k)}(A, B)`. -/
noncomputable def bchCoeffF {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (m k j : ℕ) (A B : 𝒜) : 𝒜 :=
  ((bchTuples m (k + 1) (j + 1)).map fun is =>
    (is.getLastD 0 : ℝ) • bchNestedAd (fun i => bchPhi i A B) is).sum

theorem bchCoeffF_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (m k j : ℕ) (A B : 𝒜) :
    bchCoeffF m k j A B = ((bchTuples m (k + 1) (j + 1)).map fun is =>
      (is.getLastD 0 : ℝ) • bchNestedAd (fun i => bchPhi i A B) is).sum := by rw [bchCoeffF]

/-- Evaluated residual coefficient `r_j(A, B)`. -/
noncomputable def bchCoeffR {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (m j : ℕ) (A B : 𝒜) : 𝒜 :=
  ∑ ℓ ∈ Finset.Icc 2 (m - 1), (1 / (ℓ ! : ℝ)) •
    ((bchTuples m ℓ (j + 1)).map fun is =>
      (is.getLastD 0 : ℝ) • bchNestedAd (fun i => bchPhi i A B) is).sum

theorem bchCoeffR_def {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (m j : ℕ) (A B : 𝒜) :
    bchCoeffR m j A B = ∑ ℓ ∈ Finset.Icc 2 (m - 1), (1 / (ℓ ! : ℝ)) •
      ((bchTuples m ℓ (j + 1)).map fun is =>
        (is.getLastD 0 : ℝ) • bchNestedAd (fun i => bchPhi i A B) is).sum := by rw [bchCoeffR]

private theorem evalBinaryLieList_bchCoeffFExpr {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (m k j : ℕ) (A B : 𝒜) :
    evalBinaryLieList (bchCoeffFExpr m k j) A B = bchCoeffF m k j A B := by
  rw [bchCoeffFExpr, evalBinaryLieList_flatMap, bchCoeffF_def]
  refine congrArg List.sum (List.map_congr_left fun is _ => ?_)
  rw [evalBinaryLieList_scaleLieList, evalBinaryLieList_nestedAdLieLists]; simp [bchPhi_def]

private theorem bchCoeffFExpr_deg (m k j : ℕ) : ∀ p ∈ bchCoeffFExpr m k j, p.2.deg = j + 1 := by
  intro p hp; rw [bchCoeffFExpr] at hp; simp only [List.mem_flatMap] at hp
  rcases hp with ⟨is, his, hp'⟩; rw [mem_bchTuples] at his
  refine scaleLieList_deg ?_ p hp'; rw [← his.2.2.1]
  refine nestedAdLieLists_deg bchPhiExpr ?_ (fun i hi => bchPhiExpr_deg (his.2.1 i hi).1)
  intro hnil; rw [hnil] at his; simp at his

private theorem evalBinaryLieList_bchCoeffRExpr {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (m j : ℕ) (A B : 𝒜) :
    evalBinaryLieList (bchCoeffRExpr m j) A B = bchCoeffR m j A B := by
  rw [bchCoeffRExpr, evalBinaryLieList_flatMap, bchCoeffR_def, sum_Icc_eq_range'_sum,
    show m - 1 + 1 - 2 = m - 2 by omega]
  refine congrArg List.sum (List.map_congr_left fun ℓ hℓ => ?_)
  simp only [List.mem_range'_1] at hℓ
  rw [evalBinaryLieList_scaleLieList, evalBinaryLieList_bchCoeffFExpr, bchCoeffF_def,
    show ℓ - 1 + 1 = ℓ by omega]
  simp only [one_div, Rat.cast_inv, Rat.cast_natCast]

private theorem bchCoeffRExpr_deg (m j : ℕ) : ∀ p ∈ bchCoeffRExpr m j, p.2.deg = j + 1 := by
  intro p hp; rw [bchCoeffRExpr] at hp; simp only [List.mem_flatMap] at hp
  rcases hp with ⟨ℓ, _, hp'⟩; exact scaleLieList_deg (bchCoeffFExpr_deg m (ℓ - 1) j) p hp'

private theorem comm_list_sum {𝒜 : Type*} [Ring 𝒜] (l₁ l₂ : List 𝒜) :
    l₁.sum * l₂.sum - l₂.sum * l₁.sum =
      (l₁.flatMap fun x => l₂.map fun y => x * y - y * x).sum := by
  induction l₁ with
  | nil => simp
  | cons x _ ih =>
    simp only [List.sum_cons, List.flatMap_cons, List.sum_append]
    have hinner : ∀ ys : List 𝒜, (ys.map fun y => x * y - y * x).sum = x * ys.sum - ys.sum * x := by
      intro ys; induction ys with
      | nil => simp
      | cons _ _ ihy => simp only [List.map_cons, List.sum_cons, ihy]; noncomm_ring
    rw [hinner, ← ih]; noncomm_ring

private theorem adPow_bchTrunc_eq_boundedPosLists {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (m k : ℕ) (s : ℝ) (A B : 𝒜) :
    adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B) =
      ((boundedPosLists m (k + 1)).map fun is =>
        ((is.getLastD 0 : ℝ) * s ^ (is.sum - 1)) •
          bchNestedAd (fun i => bchPhi i A B) is).sum := by
  induction k with
  | zero =>
    rw [adPow_zero, bchTruncDeriv_def, sum_Icc_eq_range'_sum, show m + 1 - 1 = m by omega,
      boundedPosLists]
    have hfm : ∀ l : List ℕ,
        (l.flatMap fun i => (boundedPosLists m 0).map (i :: ·)) = l.map fun i => [i] := by
      intro l; induction l with | nil => rfl | cons i _ ihr => exact congrArg ([i] :: ·) ihr
    rw [hfm, List.map_map]; exact congrArg List.sum (List.map_congr_left fun i _ => by
      simp [bchNestedAd])
  | succ k ih =>
    rw [adPow_succ, ih, bchTrunc_def, sum_Icc_eq_range'_sum, show m + 1 - 1 = m by omega,
      comm_list_sum, List.flatMap_map]
    conv_rhs => rw [boundedPosLists, List.map_flatMap]
    refine congrArg List.sum (List.flatMap_congr fun i _ => ?_)
    rw [List.map_map, List.map_map]; refine List.map_congr_left fun tl htl => ?_
    rw [mem_boundedPosLists] at htl; cases tl with
    | nil => simp at htl
    | cons j rest =>
      have := (htl.2 j List.mem_cons_self).1
      have hsum : (i :: j :: rest).sum - 1 = i + ((j :: rest).sum - 1) := by
        simp only [List.sum_cons]; omega
      simp only [Function.comp_def, List.getLastD_cons, hsum, pow_add, bchNestedAd,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_sub]
      exact congrArg₂ Sub.sub (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

private theorem list_sum_partition_by {α M : Type*} [AddCommMonoid M]
    (L : List α) (key : α → ℕ) (lo hi : ℕ)
    (hbd : ∀ x ∈ L, lo ≤ key x ∧ key x ≤ hi) (f : α → M) :
    (L.map f).sum = ∑ j ∈ Finset.Icc lo hi, ((L.filter fun x => key x == j).map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hhd : key hd ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr (hbd hd List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, ih fun x hx => hbd x (List.mem_cons_of_mem hd hx)]
    have hsplit : ∀ j ∈ Finset.Icc lo hi,
        (((hd :: tl).filter fun x => key x == j).map f).sum =
          (if j = key hd then f hd else 0) + ((tl.filter fun x => key x == j).map f).sum := by
      intro j _; rcases eq_or_ne (key hd) j with hkj | hkj
      · rw [List.filter_cons_of_pos (by simp [hkj]), List.map_cons, List.sum_cons,
          ite_eq_left_iff.mpr fun h => absurd hkj.symm h]
      · rw [List.filter_cons_of_neg (by simpa [beq_iff_eq] using hkj),
          ite_eq_right_iff.mpr fun h => absurd h.symm hkj, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [hhd]

/-- Polynomial expansion `ad_{Z^[m](s)}^k \dot{Z}^[m](s) = ∑_{j=k+1}^{(k+1)m-2} s^j • f_j^{(k)}`. -/
theorem adPow_bchTrunc_eq_sum_bchCoeffF {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {m k : ℕ} (hk : 1 ≤ k) (hm : 2 ≤ m) (s : ℝ) (A B : 𝒜) :
    adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B) =
      ∑ j ∈ Finset.Icc (k + 1) ((k + 1) * m - 2), s ^ j • bchCoeffF m k j A B := by
  have hkm : 4 ≤ (k + 1) * m := Nat.mul_le_mul (by omega : 2 ≤ k + 1) hm
  have hfull : adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B) =
      ∑ j ∈ Finset.Icc k ((k + 1) * m - 1), s ^ j • bchCoeffF m k j A B := by
    rw [adPow_bchTrunc_eq_boundedPosLists, list_sum_partition_by (boundedPosLists m (k + 1))
      (fun is => is.sum - 1) k ((k + 1) * m - 1)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : ((boundedPosLists m (k + 1)).filter fun is => is.sum - 1 == j) =
          bchAllTuples m (k + 1) (j + 1) := by
        rw [bchAllTuples]; refine List.filter_congr fun is his => ?_
        rw [mem_boundedPosLists] at his
        have := his.1 ▸ (sum_ge_len_of_pos fun x hx => (his.2 x hx).1).1
        simp only [beq_eq_beq]; omega
      rw [hfilt]
      have hpull : ∀ ts : List (List ℕ), (∀ is ∈ ts, is.sum = j + 1) →
          (ts.map fun is => ((is.getLastD 0 : ℝ) * s ^ (is.sum - 1)) •
            bchNestedAd (fun i => bchPhi i A B) is).sum =
          s ^ j • (ts.map fun is =>
            (is.getLastD 0 : ℝ) • bchNestedAd (fun i => bchPhi i A B) is).sum := by
        intro ts hts; induction ts with
        | nil => simp
        | cons is rest ihr =>
          rw [List.map_cons, List.sum_cons, ihr fun u hu => hts u (List.mem_cons_of_mem is hu),
            List.map_cons, List.sum_cons, hts is List.mem_cons_self, Nat.add_sub_cancel, smul_add,
            mul_comm _ (s ^ j), mul_smul]
      rw [hpull _ fun is his => (mem_bchAllTuples.mp his).2.2,
        ← sum_bchTuples_eq_sum_bchAllTuples, bchCoeffF_def]
    · intro is his; rw [mem_boundedPosLists] at his
      have h1 := (sum_ge_len_of_pos fun x hx => (his.2 x hx).1).1
      have h2 := (sum_le_mul_of_le m fun x hx => (his.2 x hx).2).1
      rw [his.1] at h1 h2; omega
  rw [hfull]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (Nat.le_succ k) (by omega)) ?_).symm
  intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2
  rcases (by omega : j = k ∨ j = (k + 1) * m - 1) with rfl | rfl
  · rw [bchCoeffF_def, bchTuples_eq_nil_of_sum_le (by omega) le_rfl]; simp
  · rw [bchCoeffF_def, show (k + 1) * m - 1 + 1 = (k + 1) * m by omega,
      bchTuples_eq_nil_of_mul_le (by omega) le_rfl]; simp

theorem adPow_bchTrunc_pred_eq_sum_bchCoeffF {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {m : ℕ} (hm : 2 ≤ m) (s : ℝ) (A B : 𝒜) :
    adPow (bchTrunc m s A B) (m - 1) (bchTruncDeriv m s A B) =
      ∑ j ∈ Finset.Icc m (m ^ 2 - 2), s ^ j • bchCoeffF m (m - 1) j A B := by
  simpa [show m - 1 + 1 = m by omega, sq] using
    adPow_bchTrunc_eq_sum_bchCoeffF (k := m - 1) (by omega) hm s A B

/-- Residual expansion `ℛ^[m](s) = -∑_{j=m}^{(m-1)m-2} s^j • r_j(A, B)`. -/
theorem bchResidual_eq_neg_sum_bchCoeffR {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {m : ℕ} (hm : 2 ≤ m) (s : ℝ) (A B : 𝒜) :
    bchResidual m s A B =
      -∑ j ∈ Finset.Icc m ((m - 1) * m - 2), s ^ j • bchCoeffR m j A B := by
  rcases eq_or_lt_of_le hm with rfl | hm3; · simp [bchResidual_two]
  have hN : m ≤ (m - 1) * m - 2 := by
    have := Nat.mul_le_mul_right m (show 2 ≤ m - 1 by omega); omega
  have hbchR : ∀ {j : ℕ}, j ≤ m - 1 →
      bchCoeffR m j A B = bchNonlinearF (j + 1) (fun i => bchPhi i A B) := fun {j} hjm => by
    rw [bchCoeffR_def, bchNonlinearF_def, Nat.add_sub_cancel,
      ← Finset.sum_subset (Finset.Icc_subset_Icc_right hjm)]
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_Icc] at hℓ; rw [bchTuples_def, bchTuples_def,
        bchAllTuples_eq_of_le (m₁ := j) (by omega) fun _ => by omega]
    · intro ℓ hℓ1 hℓ2; rw [Finset.mem_Icc] at hℓ1 hℓ2
      rw [bchTuples_eq_nil_of_sum_le hℓ1.1 (by omega)]; simp
  rw [bchResidual_def]
  have hpart1 : A + ∑ k ∈ Finset.range m, (s ^ k / (k ! : ℝ)) • adPow A k B =
      bchPhi 1 A B + ∑ j ∈ Finset.Icc 1 (m - 1), s ^ j • (((1 : ℝ) / (j ! : ℝ)) • adPow A j B) := by
    rw [show Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, adPow_zero,
      ← add_assoc, bchPhi_one]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_one_div, mul_smul])
  have hk0 : bchTruncDeriv m s A B = bchPhi 1 A B + ∑ j ∈ Finset.Icc 1 (m - 1),
      s ^ j • (((j + 1 : ℕ) : ℝ) • bchPhi (j + 1) A B) := by
    rw [bchTruncDeriv_def, show Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_smul]; congr 1
    refine Finset.sum_bij (fun i _ => i - 1) (fun i hi => by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ hi₁ _ hi₂ _ => by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj => ⟨j + 1, by rw [Finset.mem_Icc] at hj ⊢; omega, by omega⟩) fun i hi => ?_
    rw [Finset.mem_Icc] at hi; rw [show i - 1 + 1 = i by omega, mul_comm (i : ℝ), mul_smul]
  have hpart2 : ∑ k ∈ Finset.range (m - 1),
        (1 / ((k + 1)! : ℝ)) • adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B) =
      bchTruncDeriv m s A B + ∑ j ∈ Finset.Icc 1 ((m - 1) * m - 2), s ^ j • bchCoeffR m j A B := by
    rw [show Finset.range (m - 1) = insert 0 (Finset.Icc 1 (m - 2)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_smul, adPow_zero]; congr 1
    rw [show (∑ k ∈ Finset.Icc 1 (m - 2),
          (1 / ((k + 1)! : ℝ)) • adPow (bchTrunc m s A B) k (bchTruncDeriv m s A B)) =
        ∑ ℓ ∈ Finset.Icc 2 (m - 1),
          (1 / (ℓ ! : ℝ)) • adPow (bchTrunc m s A B) (ℓ - 1) (bchTruncDeriv m s A B) from
      Finset.sum_bij (fun k _ => k + 1) (fun k hk => by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => by omega) (fun ℓ hℓ => ⟨ℓ - 1, by rw [Finset.mem_Icc] at hℓ ⊢; omega,
          by rw [Finset.mem_Icc] at hℓ; omega⟩) (fun _ _ => by simp)]
    have hexp : ∀ ℓ ∈ Finset.Icc 2 (m - 1),
        (1 / (ℓ ! : ℝ)) • adPow (bchTrunc m s A B) (ℓ - 1) (bchTruncDeriv m s A B) =
          ∑ j ∈ Finset.Icc 1 ((m - 1) * m - 2),
            s ^ j • ((1 / (ℓ ! : ℝ)) • bchCoeffF m (ℓ - 1) j A B) := by
      intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ
      rw [adPow_bchTrunc_eq_sum_bchCoeffF (by omega) hm s A B, Finset.smul_sum,
        show ℓ - 1 + 1 = ℓ by omega]
      have hsub : Finset.Icc ℓ (ℓ * m - 2) ⊆ Finset.Icc 1 ((m - 1) * m - 2) :=
        Finset.Icc_subset_Icc (by omega) (by have := Nat.mul_le_mul_right m hℓ.2; omega)
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun j _ => smul_comm _ (s ^ j) _
      · intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; have := Nat.mul_le_mul hℓ.1 hm
        rcases (by omega : j + 1 ≤ ℓ ∨ ℓ * m ≤ j + 1) with hlow | hhigh
        · rw [bchCoeffF_def, show ℓ - 1 + 1 = ℓ by omega, bchTuples_eq_nil_of_sum_le hℓ.1 hlow]
          simp
        · rw [bchCoeffF_def, show ℓ - 1 + 1 = ℓ by omega, bchTuples_eq_nil_of_mul_le hℓ.1 hhigh]
          simp
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.smul_sum, bchCoeffR_def]; congr 1; refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_Icc] at hℓ; rw [bchCoeffF_def, show ℓ - 1 + 1 = ℓ by omega]
  have hsplit_j : ∑ j ∈ Finset.Icc 1 ((m - 1) * m - 2), s ^ j • bchCoeffR m j A B =
      (∑ j ∈ Finset.Icc 1 (m - 1), s ^ j • bchCoeffR m j A B) +
        ∑ j ∈ Finset.Icc m ((m - 1) * m - 2), s ^ j • bchCoeffR m j A B := by
    rw [show Finset.Icc 1 ((m - 1) * m - 2) =
        Finset.Icc 1 (m - 1) ∪ Finset.Icc m ((m - 1) * m - 2) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [Finset.mem_Icc] at h1 h2; omega)]
  have hcancel : ∑ j ∈ Finset.Icc 1 (m - 1), s ^ j • (((1 : ℝ) / (j ! : ℝ)) • adPow A j B) =
      (∑ j ∈ Finset.Icc 1 (m - 1), s ^ j • (((j + 1 : ℕ) : ℝ) • bchPhi (j + 1) A B)) +
        ∑ j ∈ Finset.Icc 1 (m - 1), s ^ j • bchCoeffR m j A B := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj; rw [← smul_add, hbchR hj.2]
    simpa [Nat.add_sub_cancel] using
      congrArg (s ^ j • ·) (adPow_eq_bchPhi_add_bchNonlinearF (n := j + 1) (by omega) A B)
  rw [hpart1, hpart2, hk0, hsplit_j, hcancel]; abel

private theorem integral_norm_poly_le {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (a b : ℕ) (c : ℕ → 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ‖∑ j ∈ Finset.Icc a b, s ^ j • c j‖) ≤
      ∑ j ∈ Finset.Icc (a + 1) (b + 1), (t ^ j / (j : ℝ)) * ‖c (j - 1)‖ := by
  let g : ℝ → ℝ := fun s => ∑ j ∈ Finset.Icc a b, s ^ j * ‖c j‖
  let G : ℝ → ℝ := fun s => ∑ j ∈ Finset.Icc a b, (s ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) * ‖c j‖
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hG : ∀ s, HasDerivAt G (g s) s := fun s => HasDerivAt.fun_sum fun j _ =>
    (((hasDerivAt_pow (j + 1) s).div_const _).mul_const ‖c j‖).congr_deriv (by
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))])
  refine (intervalIntegral.integral_mono_on ht
    (Continuous.intervalIntegrable (by fun_prop) 0 t)
    (hg.intervalIntegrable 0 t) fun s hs => ?_).trans_eq ?_
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 j)]
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
      (hg.intervalIntegrable 0 t)]
    have hG0 : G 0 = 0 := Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero j)]
    rw [hG0, sub_zero]; dsimp only [G]
    exact Finset.sum_bij (fun j _ => j + 1)
      (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega) (fun _ _ _ _ h => by omega)
      (fun k hk => ⟨k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega, by
        rw [Finset.mem_Icc] at hk; omega⟩) fun _ _ => by simp

/-- **Refined degree-wise polynomial error bound (`\label{ref_b}` / Appendix A `\label{B1_3}`)**: -/
theorem bch_refined_polynomial_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {m : ℕ} (hm : 2 ≤ m) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc m t A B)‖ ≤
      (∑ j ∈ Finset.Icc (m + 1) ((m - 1) * m - 1),
          (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖) +
        (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ +
        (1 / (m ! : ℝ)) * ∑ j ∈ Finset.Icc (m + 1) (m ^ 2 - 1),
          (t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖ := by
  refine (bch_general_bound hm hA hB ht).trans ?_
  simp_rw [bchResidual_eq_neg_sum_bchCoeffR hm, norm_neg, adPow_bchTrunc_pred_eq_sum_bchCoeffF hm]
  have h1 := integral_norm_poly_le m ((m - 1) * m - 2) (fun j => bchCoeffR m j A B) ht
  have h2 := integral_norm_poly_le m (m ^ 2 - 2) (fun j => bchCoeffF m (m - 1) j A B) ht
  have hub1 : (m - 1) * m - 2 + 1 = (m - 1) * m - 1 := by
    have := Nat.mul_le_mul (show 1 ≤ m - 1 by omega) hm; omega
  have hub2 : m ^ 2 - 2 + 1 = m ^ 2 - 1 := by have := (by nlinarith : 4 ≤ m ^ 2); omega
  rw [hub1] at h1; rw [hub2] at h2
  exact add_le_add (add_le_add h1 le_rfl) (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Unflattened syntactic Lie-polynomial norm list at degree `t^j` (`B_1^[m]` coefficient). -/
def bchPolyNormCoeffList (m j : ℕ) : List (ℚ × List (ℚ × BinaryLieExpr)) :=
  [(1 / (j : ℚ), if j ≤ (m - 1) * m - 1 then bchCoeffRExpr m (j - 1) else []),
   (1 / ((m + 1)! : ℚ), if j = m + 1 then [(1, BinaryLieExpr.adPowExpr m .genA .genB)] else []),
   (1 / ((m ! : ℚ) * (j : ℚ)), bchCoeffFExpr m (m - 1) (j - 1))]

/-- Definitional equation for `bchPolyNormCoeffList`. -/
theorem bchPolyNormCoeffList_def (m j : ℕ) :
    bchPolyNormCoeffList m j =
      [(1 / (j : ℚ), if j ≤ (m - 1) * m - 1 then bchCoeffRExpr m (j - 1) else []),
       (1 / ((m + 1)! : ℚ),
         if j = m + 1 then [(1, BinaryLieExpr.adPowExpr m .genA .genB)] else []),
       (1 / ((m ! : ℚ) * (j : ℚ)), bchCoeffFExpr m (m - 1) (j - 1))] := by
  rw [bchPolyNormCoeffList]

/-- Syntactic commutator-norm list for `C_j^[m](A, B)` in Corollary 1. -/
def bchBoundCoeffList (m j : ℕ) : List (ℚ × BinaryLieExpr) :=
  flattenPolyNormComb (bchPolyNormCoeffList m j)

theorem bchBoundCoeffList_def (m j : ℕ) :
    bchBoundCoeffList m j = flattenPolyNormComb (bchPolyNormCoeffList m j) := by
  rw [bchBoundCoeffList]

/-- Evaluated commutator-norm coefficient `C_j^[m](A, B)` in Corollary 1. -/
noncomputable def bchBoundCoeff {𝒜 : Type*} [NormedRing 𝒜]
    (m j : ℕ) (A B : 𝒜) : ℝ :=
  evalBinaryNormComb (bchBoundCoeffList m j) A B

theorem bchBoundCoeff_def {𝒜 : Type*} [NormedRing 𝒜] (m j : ℕ) (A B : 𝒜) :
    bchBoundCoeff m j A B = evalBinaryNormComb (bchBoundCoeffList m j) A B := by
  rw [bchBoundCoeff]

private theorem bchPolyNormCoeffList_mem {m j : ℕ} (hj : m + 1 ≤ j) :
    ∀ b ∈ bchPolyNormCoeffList m j, 0 ≤ b.1 ∧ ∀ p ∈ b.2, p.2.deg = j := by
  intro b hb; rw [bchPolyNormCoeffList] at hb; have hj1 : j - 1 + 1 = j := by omega
  rcases List.mem_cons.mp hb with rfl | hb2
  · exact ⟨by positivity, fun p hp => by
      split_ifs at hp; · rw [bchCoeffRExpr_deg _ _ p hp, hj1]
      simp at hp⟩
  rcases List.mem_cons.mp hb2 with rfl | hb3
  · exact ⟨by positivity, fun p hp => by
      split_ifs at hp with hjeq; · rcases List.mem_singleton.mp hp with rfl; simp [hjeq]
      simp at hp⟩
  rcases List.mem_singleton.mp hb3 with rfl
  exact ⟨by positivity, fun p hp => by rw [bchCoeffFExpr_deg _ _ _ p hp, hj1]⟩

theorem bchBoundCoeffList_mem {m j : ℕ} (hj : m + 1 ≤ j) :
    ∀ p ∈ bchBoundCoeffList m j, 0 ≤ p.1 ∧ p.2.deg = j :=
  flattenPolyNormComb_mem (bchPolyNormCoeffList m j) (bchPolyNormCoeffList_mem hj)

/-- **Corollary 1**:
`‖exp (t • A) * exp (t • B) - exp (Z^[m](tA, tB))‖ ≤ ∑_{j=m+1}^{m^2-1} t^j * C_j^[m](A, B)`. -/
theorem bch_polynomial_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {m : ℕ} (hm : 2 ≤ m) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp (t • A) * exp (t • B) - exp (bchTrunc m t A B)‖ ≤
      ∑ j ∈ Finset.Icc (m + 1) (m ^ 2 - 1), t ^ j * bchBoundCoeff m j A B := by
  refine (bch_refined_polynomial_bound hm hA hB ht).trans ?_
  have hexp : ∀ j : ℕ, t ^ j * evalBinaryPolyNormComb (bchPolyNormCoeffList m j) A B =
      (if j ≤ (m - 1) * m - 1 then (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖ else 0) +
      (if j = m + 1 then (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ else 0) +
      (1 / (m ! : ℝ)) * ((t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖) := by
    intro j; simp only [bchPolyNormCoeffList, evalBinaryPolyNormComb_def, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]
    have h1 : t ^ j * (((1 / (j : ℚ) : ℚ) : ℝ) *
        ‖evalBinaryLieList (if j ≤ (m - 1) * m - 1 then bchCoeffRExpr m (j - 1) else []) A B‖) =
        if j ≤ (m - 1) * m - 1 then (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖ else 0 := by
      split_ifs
      · rw [evalBinaryLieList_bchCoeffRExpr]; push_cast; ring
      · simp [evalBinaryLieList_def]
    have h2 : t ^ j * (((1 / ((m + 1)! : ℚ) : ℚ) : ℝ) * ‖evalBinaryLieList (if j = m + 1 then
          [(1, BinaryLieExpr.adPowExpr m .genA .genB)] else []) A B‖) =
        if j = m + 1 then (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ else 0 := by
      split_ifs with hje
      · subst hje; simp [evalBinaryLieList_def, div_eq_mul_inv, mul_assoc]
      · simp [evalBinaryLieList_def]
    have h3 : t ^ j * (((1 / ((m ! : ℚ) * (j : ℚ)) : ℚ) : ℝ) * ‖evalBinaryLieList
          (bchCoeffFExpr m (m - 1) (j - 1)) A B‖) =
        (1 / (m ! : ℝ)) * ((t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖) := by
      rw [evalBinaryLieList_bchCoeffFExpr]; push_cast; ring
    rw [h1, h2, h3, add_assoc]
  have hsum : (∑ j ∈ Finset.Icc (m + 1) ((m - 1) * m - 1),
        (t ^ j / (j : ℝ)) * ‖bchCoeffR m (j - 1) A B‖) +
      (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖ +
      (1 / (m ! : ℝ)) * ∑ j ∈ Finset.Icc (m + 1) (m ^ 2 - 1),
        (t ^ j / (j : ℝ)) * ‖bchCoeffF m (m - 1) (j - 1) A B‖ =
      ∑ j ∈ Finset.Icc (m + 1) (m ^ 2 - 1),
        t ^ j * evalBinaryPolyNormComb (bchPolyNormCoeffList m j) A B := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; congr 1; congr 1
    · have hsub : Finset.Icc (m + 1) ((m - 1) * m - 1) ⊆ Finset.Icc (m + 1) (m ^ 2 - 1) :=
        Finset.Icc_subset_Icc_right (by
          have : (m - 1) * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m (Nat.sub_le m 1)
          omega)
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; simp [hj.2]
      · intro j hj1 hjnot; rw [Finset.mem_Icc] at hj1
        simp only [Finset.mem_Icc, hj1.1, true_and] at hjnot; simp [hjnot]
    · have hm_mem : m + 1 ∈ Finset.Icc (m + 1) (m ^ 2 - 1) := by
        rw [Finset.mem_Icc]; have : m + 2 ≤ m ^ 2 := by nlinarith
        exact ⟨le_rfl, by omega⟩
      rw [Finset.sum_ite_eq' (Finset.Icc (m + 1) (m ^ 2 - 1)) (m + 1)
        (fun _ => (t ^ (m + 1) / ((m + 1)! : ℝ)) * ‖adPow A m B‖),
        ite_eq_left_iff.mpr fun h => absurd hm_mem h]
  rw [hsum]; refine Finset.sum_le_sum fun j hj => ?_; rw [Finset.mem_Icc] at hj
  rw [bchBoundCoeff_def, bchBoundCoeffList_def]
  exact mul_le_mul_of_nonneg_left
    (evalBinaryPolyNormComb_le_flatten _ (fun b hb => (bchPolyNormCoeffList_mem hj.1 b hb).1) A B)
    (pow_nonneg ht j)

private theorem bchNestedAd_replicate_pair {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) (a b : ℕ) :
    ∀ k : ℕ, bchNestedAd Φ (List.replicate k 1 ++ [a, b]) =
      adPow (Φ 1) k (Φ a * Φ b - Φ b * Φ a)
  | 0 => by simp [bchNestedAd]
  | k + 1 => by
    have hcons : ∀ {xs : List ℕ}, xs ≠ [] →
        bchNestedAd Φ (1 :: xs) = Φ 1 * bchNestedAd Φ xs - bchNestedAd Φ xs * Φ 1
      | [], h => absurd rfl h | _ :: _, _ => rfl
    rw [List.replicate_succ, List.cons_append, hcons (by simp),
      bchNestedAd_replicate_pair Φ a b k, adPow_succ]

private theorem getLastD_append_pair (a b : ℕ) :
    ∀ (xs : List ℕ) (d : ℕ), (xs ++ [a, b]).getLastD d = b
  | [], _ => rfl
  | x :: xs, _ => by rw [List.cons_append, List.getLastD_cons, getLastD_append_pair a b xs x]

private theorem bchTuples_self_succ {m : ℕ} (hm : 2 ≤ m) :
    bchTuples m m (m + 1) =
      [List.replicate (m - 2) 1 ++ [1, 2], List.replicate (m - 2) 1 ++ [2, 1] ] := by
  rw [bchTuples_def, bchAllTuples_eq_of_le (m₁ := 2) hm (fun _ => by omega), ← bchTuples_def]
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [bchTuples_def, bchAllTuples_succ, show List.range' 1 2 = [1, 2] by decide]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
      show 1 ≤ k + 1 + 1 by omega, show 2 ≤ k + 1 + 1 by omega, ↓reduceIte,
      show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 - 2 = k by omega,
      bchAllTuples_self (by decide : 1 ≤ 2) k, List.map_cons, List.map_nil, List.filter_append]
    have h2 : ([2 :: List.replicate k 1].filter bchLastTwoNe) = [] := by
      rw [List.filter_cons_of_neg, List.filter_nil]
      rw [bchLastTwoNe_cons_of_two_le 2 (by simp; omega),
        bchLastTwoNe_eq_false_of_all_eq 1 (by simp; omega)
          (fun x hx => (List.mem_replicate.mp hx).2)]
      decide
    have h1 : ∀ M : List (List ℕ), (∀ tl ∈ M, 2 ≤ tl.length) →
        ((M.map (1 :: ·)).filter bchLastTwoNe) = (M.filter bchLastTwoNe).map (1 :: ·) := by
      intro M hM; induction M with
      | nil => rfl
      | cons hd tl ihm =>
        simp only [List.map_cons, List.filter_cons,
          bchLastTwoNe_cons_of_two_le 1 (hM hd List.mem_cons_self)]
        cases bchLastTwoNe hd <;> simp [ihm fun u hu => hM u (List.mem_cons_of_mem hd hu)]
    rw [h2, List.append_nil, h1 _ fun tl htl => by rw [mem_bchAllTuples] at htl; omega,
      ← bchTuples_def, ih, show k + 1 - 2 = (k - 2) + 1 by omega]
    simp [List.replicate_succ]

/-- Leading adjoint coefficient `f_m^{(m-1)} = (1 / 2) • ad_{A + B}^(m - 1) [A, B]`. -/
theorem bchCoeffF_leading {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] {m : ℕ} (hm : 2 ≤ m) (A B : 𝒜) :
    bchCoeffF m (m - 1) m A B = (1 / 2 : ℝ) • adPow (A + B) (m - 1) (A * B - B * A) := by
  rw [bchCoeffF_def, show m - 1 + 1 = m by omega, bchTuples_self_succ hm]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    getLastD_append_pair, bchNestedAd_replicate_pair, bchPhi_one, bchPhi_two, Nat.cast_ofNat,
    Nat.cast_one, one_smul]
  have hneg : ((1 / 2 : ℝ) • (A * B - B * A)) * (A + B) -
      (A + B) * ((1 / 2 : ℝ) • (A * B - B * A)) =
      -adPow (A + B) 1 ((1 / 2 : ℝ) • (A * B - B * A)) := by
    simp only [adPow_succ, adPow_zero]; abel
  have hpos : (A + B) * ((1 / 2 : ℝ) • (A * B - B * A)) -
      ((1 / 2 : ℝ) • (A * B - B * A)) * (A + B) =
      adPow (A + B) 1 ((1 / 2 : ℝ) • (A * B - B * A)) := by simp [adPow_succ]
  rw [hpos, hneg, adPow_neg_right, ← adPow_add, show m - 2 + 1 = m - 1 by omega, adPow_smul_right]
  module

/-- Unflattened leading error-bound coefficient `C_{m+1}^[m]` of `t ^ (m + 1)`
(`BBCHZ.tex:527`). -/
noncomputable def bchLeadingCoeff {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜]
    (m : ℕ) (A B : 𝒜) : ℝ :=
  (1 / ((m + 1 : ℕ) : ℝ)) * ‖bchCoeffR m m A B‖ +
    (1 / ((m + 1)! : ℝ)) * (‖adPow A m B‖ + (1 / 2 : ℝ) * ‖adPow (A + B) (m - 1) (A * B - B * A)‖)

theorem bchLeadingCoeff_def {𝒜 : Type*} [NormedRing 𝒜] [Algebra ℝ 𝒜] (m : ℕ) (A B : 𝒜) :
    bchLeadingCoeff m A B = (1 / ((m + 1 : ℕ) : ℝ)) * ‖bchCoeffR m m A B‖ +
      (1 / ((m + 1)! : ℝ)) *
        (‖adPow A m B‖ + (1 / 2 : ℝ) * ‖adPow (A + B) (m - 1) (A * B - B * A)‖) := by
  rw [bchLeadingCoeff]

theorem evalBinaryPolyNormComb_leading {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    {m : ℕ} (hm : 2 ≤ m) (A B : 𝒜) :
    evalBinaryPolyNormComb (bchPolyNormCoeffList m (m + 1)) A B = bchLeadingCoeff m A B := by
  simp only [bchPolyNormCoeffList, evalBinaryPolyNormComb_def, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Nat.add_sub_cancel, ↓reduceIte,
    evalBinaryLieList_bchCoeffFExpr, bchCoeffF_leading hm, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), bchLeadingCoeff_def]
  have hr : ‖evalBinaryLieList (if m + 1 ≤ (m - 1) * m - 1 then bchCoeffRExpr m m else []) A B‖ =
      ‖bchCoeffR m m A B‖ := by
    rcases eq_or_lt_of_le hm with rfl | hm3
    · simp [evalBinaryLieList_def, bchCoeffR_def]
    · have hle : m + 1 ≤ (m - 1) * m - 1 := by
        have := Nat.mul_le_mul_right m (show 2 ≤ m - 1 by omega); omega
      simp [hle, evalBinaryLieList_bchCoeffRExpr]
  have ha : evalBinaryLieList [(1, BinaryLieExpr.adPowExpr m .genA .genB)] A B = adPow A m B := by
    simp [evalBinaryLieList_def]
  rw [hr, ha]; simp only [one_div, Rat.cast_inv, Rat.cast_mul, Rat.cast_natCast, Nat.factorial_succ,
    Nat.cast_mul]; ring

theorem bchLeadingCoeff_le_bchBoundCoeff {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    {m : ℕ} (hm : 2 ≤ m) (A B : 𝒜) :
    bchLeadingCoeff m A B ≤ bchBoundCoeff m (m + 1) A B := by
  rw [← evalBinaryPolyNormComb_leading hm, bchBoundCoeff_def, bchBoundCoeffList_def]
  exact evalBinaryPolyNormComb_le_flatten _ (fun b hb => (bchPolyNormCoeffList_mem le_rfl b hb).1)
    A B

end PolynomialBounds

end Papers.arxiv_2607_07692
