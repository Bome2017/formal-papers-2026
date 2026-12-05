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
public import Papers.arxiv_2607_07692.SymmetricBCH
public import Papers.arxiv_2607_07692.SymmetricBCHSeries

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2607_07692.MultiOperatorBCH
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Polynomial Error Bound for the Symmetric Baker--Campbell--Hausdorff Formula

This module formalizes Corollary 2 of `arXiv:2607.07692v1` (Section 5), proving that for odd
`p ≥ 3`, skew-adjoint generators `A, B`, and `t ≥ 0`, the symmetric BCH truncation error is
bounded by a polynomial `∑_{j=p+2}^{p^2+p-2} t^j S_j^{[p]}(A, B)` whose coefficients
`S_j^{[p]}(A, B)` are nonnegative rational linear combinations of norms of nested commutators
of exact degree `j`.

## Main declarations

* `Papers.arxiv_2607_07692.symBchPolyNormCoeffList`,
  `Papers.arxiv_2607_07692.symBchBoundCoeffList`,
  `Papers.arxiv_2607_07692.symBchBoundCoeffList_mem`,
  `Papers.arxiv_2607_07692.symBchBoundCoeff`: syntactic and evaluated degree-`j`
  commutator-norm coefficients `S_j^{[p]}(A, B)`.
* `Papers.arxiv_2607_07692.sym_bch_polynomial_bound`: Corollary 2 (`BBCHZ.tex:759-765`).

## Source correspondence

* `BBCHZ.tex` Section 5 (`lines 759-765`): Corollary 2 (`S_j^{[p]}(A, B)` and polynomial bound
  over `p + 2 ≤ j ≤ p^2 + p - 2` for odd `p ≥ 3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_07692

open NormedSpace MeasureTheory intervalIntegral
open scoped Nat Interval

section PolynomialBound

private theorem sum_range_eq_sum_range_ite {M : Type*} [AddCommMonoid M]
    {D N : ℕ} (hDN : D ≤ N) (f : ℕ → M) :
    ∑ i ∈ Finset.range D, f i = ∑ i ∈ Finset.range N, if i < D then f i else 0 := by
  rw [← Finset.sum_subset (Finset.range_mono hDN) (fun i _ h => by
    rw [Finset.mem_range] at h; simp [h])]
  exact Finset.sum_congr rfl fun i hi => by rw [Finset.mem_range] at hi; simp [hi]

private theorem sum_Icc_eq_sum_range_ite {M : Type*} [AddCommMonoid M]
    {a b N : ℕ} (hb : b < N) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ Finset.range N, if a ≤ j ∧ j ≤ b then f j else 0 := by
  have hsub : Finset.Icc a b ⊆ Finset.range N := fun j hj =>
    Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega)
  rw [← Finset.sum_subset hsub (fun j _ h => by
    rw [Finset.mem_Icc] at h; simp [h])]
  exact Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; simp [hj]

private theorem sum_Icc_subset_ite {M : Type*} [AddCommMonoid M]
    {a b A B : ℕ} (ha : A ≤ a) (hb : b ≤ B) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc a b, f j = ∑ j ∈ Finset.Icc A B, if a ≤ j ∧ j ≤ b then f j else 0 := by
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc ha hb) (fun j _ h => by
    rw [Finset.mem_Icc] at h; simp [h])]
  exact Finset.sum_congr rfl fun j hj => by rw [Finset.mem_Icc] at hj; simp [hj]

private theorem poly_coeff_eq_zero {M : Type*} [AddCommGroup M] [Module ℝ M] :
    ∀ (K : ℕ) (c : ℕ → M), (∀ s : ℝ, ∑ r ∈ Finset.range K, s ^ r • c r = 0) → ∀ r < K, c r = 0
  | 0, _, _, _, hr => by omega
  | K + 1, c, hc, r, hr => by
    have hdiff : ∀ s : ℝ,
        ∑ j ∈ Finset.range K, s ^ j • (((2 : ℝ) ^ K - (2 : ℝ) ^ j) • c j) = 0 := fun s => by
      have h3 : (2 : ℝ) ^ K • (∑ j ∈ Finset.range (K + 1), s ^ j • c j) -
          ∑ j ∈ Finset.range (K + 1), (2 * s) ^ j • c j = 0 := by
        rw [hc s, hc (2 * s), smul_zero, sub_self]
      rw [Finset.smul_sum, Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm,
        ← Finset.sum_sub_distrib, (show (2 : ℝ) ^ K • (s ^ K • c K) - (2 * s) ^ K • c K = 0 by
          rw [mul_pow, smul_smul, sub_self]), add_zero] at h3
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h3
      simp only [mul_pow, smul_smul, ← sub_smul]; congr 1; ring
    have hlt : ∀ j < K, c j = 0 := fun j hj =>
      (smul_eq_zero.mp (poly_coeff_eq_zero K _ hdiff j hj)).resolve_left
        (sub_ne_zero.mpr (ne_of_gt (pow_lt_pow_right₀ (by norm_num) hj)))
    by_cases hreq : r = K
    · rw [hreq]; have h1 := hc 1
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
        rw [hlt j (Finset.mem_range.mp hj), smul_zero])] at h1
      simpa using h1
    · exact hlt r (by omega)

private theorem poly_low_coeffs_eq_zero_of_neg_sum {M : Type*} [AddCommGroup M] [Module ℝ M]
    (m U D : ℕ) (c b d : ℕ → M)
    (heq : ∀ s : ℝ, (∑ r ∈ Finset.range m, s ^ r • c r) +
        s ^ m • (-∑ j ∈ Finset.range D, s ^ j • d j) =
      ∑ j ∈ Finset.Icc m U, s ^ j • b j) : ∀ r < m, c r = 0 := by
  let N := max (m + D) (U + 1)
  let f : ℕ → M := fun r => (if r < m then c r else 0) +
    (if m ≤ r ∧ r < m + D then -d (r - m) else 0) - (if m ≤ r ∧ r ≤ U then b r else 0)
  have hzero : ∀ s : ℝ, ∑ r ∈ Finset.range N, s ^ r • f r = 0 := fun s => by
    have h2 : (∑ r ∈ Finset.range N, if m ≤ r ∧ r < m + D then s ^ r • (-d (r - m)) else 0) =
        s ^ m • (-∑ j ∈ Finset.range D, s ^ j • d j) := by
      rw [← Finset.sum_subset (Finset.range_mono (by omega : m + D ≤ N)) (fun r _ hr => by
        rw [Finset.mem_range] at hr; simp [show ¬(r < m + D) by omega])]
      rw [Finset.sum_range_add, Finset.sum_eq_zero (fun r hr => by
        rw [Finset.mem_range] at hr; simp [show ¬(m ≤ r) by omega]), zero_add, smul_neg,
        Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; simp [hi, smul_smul, pow_add, smul_neg]
    have hsplit : ∑ r ∈ Finset.range N, s ^ r • f r = (∑ r ∈ Finset.range m, s ^ r • c r) +
        s ^ m • (-∑ j ∈ Finset.range D, s ^ j • d j) - ∑ j ∈ Finset.Icc m U, s ^ j • b j := by
      simp only [f, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_ite,
        smul_zero]
      rw [← sum_range_eq_sum_range_ite (by omega : m ≤ N), h2,
        ← sum_Icc_eq_sum_range_ite (by omega : U < N)]
    rw [hsplit, heq s, sub_self]
  intro r hr
  simpa [f, hr, show ¬(m ≤ r) by omega] using poly_coeff_eq_zero N f hzero r (by omega)

private def symLastTwoNe : List ℕ → Bool
  | [] | [_] => true | [x, y] => x != y | _ :: y :: z :: r => symLastTwoNe (y :: z :: r)

private theorem symLastTwoNe_eq_false_of_all_eq (c : ℕ) :
    ∀ {is : List ℕ}, 2 ≤ is.length → (∀ x ∈ is, x = c) → symLastTwoNe is = false
  | [x, y], _, hall => by
    obtain rfl := hall x (by simp); obtain rfl := hall y (by simp); simp [symLastTwoNe]
  | a :: y :: z :: r, _, hall =>
    (symLastTwoNe.eq_def .. ▸ symLastTwoNe_eq_false_of_all_eq c (by simp)
      fun u hu => hall u (List.mem_cons_of_mem a hu))

private def oddList (p : ℕ) : List ℕ := (List.range' 1 p).filter fun i => i % 2 == 1

private theorem mem_oddList {p i : ℕ} : i ∈ oddList p ↔ 1 ≤ i ∧ i ≤ p ∧ i % 2 = 1 := by
  simp only [oddList, List.mem_filter, List.mem_range'_1, beq_iff_eq]; omega

private def boundedOddLists (p : ℕ) : ℕ → List (List ℕ)
  | 0 => [List.nil]
  | ℓ + 1 => (oddList p).flatMap fun i => (boundedOddLists p ℓ).map (i :: ·)

private theorem mem_boundedOddLists {p ℓ : ℕ} {is : List ℕ} :
    is ∈ boundedOddLists p ℓ ↔ is.length = ℓ ∧ ∀ x ∈ is, 1 ≤ x ∧ x ≤ p ∧ x % 2 = 1 := by
  induction ℓ generalizing is with
  | zero =>
    simp only [boundedOddLists, List.mem_singleton]
    exact ⟨fun h => by subst h; simp, fun ⟨h, _⟩ => List.eq_nil_of_length_eq_zero h⟩
  | succ ℓ ih =>
    simp only [boundedOddLists, List.mem_flatMap, mem_oddList, List.mem_map]
    refine ⟨fun ⟨i, hi, tl, htl, h⟩ => ?_, fun ⟨hlen, hall⟩ => ?_⟩
    · subst h; rw [ih] at htl
      exact ⟨by simp [htl.1], fun x hx => (List.mem_cons.mp hx).elim (· ▸ hi) (htl.2 x)⟩
    · cases is with
      | nil => simp at hlen
      | cons i tl => exact ⟨i, hall i List.mem_cons_self, tl, ih.mpr ⟨by simpa using hlen,
          fun x hx => hall x (List.mem_cons_of_mem i hx)⟩, rfl⟩

private def symBchAllTuples (p ℓ S : ℕ) : List (List ℕ) :=
  (boundedOddLists p ℓ).filter fun is => is.sum == S

private def symBchTuples (p ℓ S : ℕ) : List (List ℕ) :=
  (symBchAllTuples p ℓ S).filter symLastTwoNe

private theorem mem_symBchAllTuples {p ℓ S : ℕ} {is : List ℕ} :
    is ∈ symBchAllTuples p ℓ S ↔
      is.length = ℓ ∧ (∀ x ∈ is, 1 ≤ x ∧ x ≤ p ∧ x % 2 = 1) ∧ is.sum = S := by
  rw [symBchAllTuples]; simp only [List.mem_filter, mem_boundedOddLists, beq_iff_eq]; tauto

private theorem mem_symBchTuples {p ℓ S : ℕ} {is : List ℕ} :
    is ∈ symBchTuples p ℓ S ↔ is.length = ℓ ∧ (∀ x ∈ is, 1 ≤ x ∧ x ≤ p ∧ x % 2 = 1) ∧
      is.sum = S ∧ symLastTwoNe is = true := by
  simp only [symBchTuples, List.mem_filter, mem_symBchAllTuples]; tauto

private theorem odd_sum_lower_cases :
    ∀ {is : List ℕ}, (∀ x ∈ is, 1 ≤ x ∧ x % 2 = 1) →
      (is.length ≤ is.sum) ∧ ((∀ x ∈ is, x = 1) ∨ is.length + 2 ≤ is.sum)
  | [], _ => ⟨le_rfl, Or.inl fun _ h => by simp at h⟩
  | x :: tl, h => by
    have hx := h x List.mem_cons_self
    rcases odd_sum_lower_cases fun y hy => h y (List.mem_cons_of_mem x hy) with ⟨hge, hdisj⟩
    refine ⟨by simp; omega, ?_⟩
    by_cases hx1 : x = 1
    · subst hx1; rcases hdisj with hall1 | hbig
      · exact Or.inl fun y hy => (List.mem_cons.mp hy).elim id (hall1 y)
      · exact Or.inr (by simp; omega)
    · exact Or.inr (by simp; omega)

private theorem odd_sum_upper_cases (p : ℕ) (hp2 : 2 ≤ p) (hp_odd : p % 2 = 1) :
    ∀ {is : List ℕ}, (∀ x ∈ is, x ≤ p ∧ x % 2 = 1) →
      (is.sum ≤ is.length * p) ∧ ((∀ x ∈ is, x = p) ∨ is.sum + 2 ≤ is.length * p)
  | [], _ => ⟨by simp, Or.inl fun _ h => by simp at h⟩
  | x :: tl, h => by
    have hx := h x List.mem_cons_self
    rcases odd_sum_upper_cases p hp2 hp_odd fun y hy => h y (List.mem_cons_of_mem x hy) with
      ⟨hle, hdisj⟩
    refine ⟨by simp [Nat.succ_mul]; omega, ?_⟩
    by_cases hxp : x = p
    · subst hxp; rcases hdisj with hallp | hsmall
      · exact Or.inl fun y hy => (List.mem_cons.mp hy).elim id (hallp y)
      · exact Or.inr (by simp [Nat.succ_mul]; omega)
    · exact Or.inr (by simp [Nat.succ_mul]; omega)

private theorem symBchTuples_eq_nil_of_sum_lt {p ℓ S : ℕ} (hℓ : 2 ≤ ℓ) (hS : S < ℓ + 2) :
    symBchTuples p ℓ S = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro is his; rw [mem_symBchTuples] at his
  rcases his with ⟨hlen, hbd, _, hne⟩
  rcases (odd_sum_lower_cases fun x hx => ⟨(hbd x hx).1, (hbd x hx).2.2⟩).2 with h1 | _
  · exact Bool.false_ne_true (symLastTwoNe_eq_false_of_all_eq 1 (by omega) h1 ▸ hne)
  · omega

private theorem symBchTuples_eq_nil_of_mul_lt {p ℓ S : ℕ} (hp2 : 2 ≤ p) (hp_odd : p % 2 = 1)
    (hℓ : 2 ≤ ℓ) (hS : ℓ * p - 1 ≤ S) : symBchTuples p ℓ S = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro is his; rw [mem_symBchTuples] at his
  rcases his with ⟨hlen, hbd, _, hne⟩; subst hlen
  rcases (odd_sum_upper_cases p hp2 hp_odd fun x hx => ⟨(hbd x hx).2.1, (hbd x hx).2.2⟩).2 with
      hp | _
  · exact Bool.false_ne_true (symLastTwoNe_eq_false_of_all_eq p (by omega) hp ▸ hne)
  · have := Nat.mul_le_mul hℓ hp2; omega

private def symNestedAd {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) : List ℕ → 𝒜
  | [] => 0
  | [i] => Φ i
  | i :: j :: rest => Φ i * symNestedAd Φ (j :: rest) - symNestedAd Φ (j :: rest) * Φ i

private theorem symNestedAd_eq_zero_of_lastTwoNe_false {𝒜 : Type*} [Ring 𝒜] (Φ : ℕ → 𝒜) :
    ∀ {is : List ℕ}, symLastTwoNe is = false → symNestedAd Φ is = 0
  | [], h | [_], h => by simp [symLastTwoNe] at h
  | [_, _], h => by
    simp only [symLastTwoNe, bne_eq_false_iff_eq] at h; subst h; simp [symNestedAd]
  | _ :: b :: c :: rest, h => by
    rw [symLastTwoNe] at h
    rw [symNestedAd, symNestedAd_eq_zero_of_lastTwoNe_false Φ (is := b :: c :: rest) h]; simp

private theorem sum_symBchTuples_eq_sum_symBchAllTuples {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (Φ : ℕ → 𝒜) (p ℓ S : ℕ) :
    ((symBchTuples p ℓ S).map fun is => (is.getLastD 0 : ℝ) • symNestedAd Φ is).sum =
      ((symBchAllTuples p ℓ S).map fun is => (is.getLastD 0 : ℝ) • symNestedAd Φ is).sum := by
  rw [symBchTuples]
  suffices ∀ L : List (List ℕ),
      ((L.filter symLastTwoNe).map fun is => (is.getLastD 0 : ℝ) • symNestedAd Φ is).sum =
        (L.map fun is => (is.getLastD 0 : ℝ) • symNestedAd Φ is).sum from this _
  intro L; induction L with
  | nil => rfl
  | cons hd _ ih =>
    cases hp : symLastTwoNe hd
    · rw [List.filter_cons_of_neg (by simp [hp]), List.map_cons, List.sum_cons,
        symNestedAd_eq_zero_of_lastTwoNe_false Φ hp, smul_zero, zero_add, ih]
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih]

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
  rw [scaleLieList, evalBinaryLieList_def, evalBinaryLieList_def]; induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Rat.cast_mul, mul_smul, smul_add, ih]

private theorem evalBinaryLieList_bracketLieLists {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (L₁ L₂ : List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    evalBinaryLieList (bracketLieLists L₁ L₂) A B =
      evalBinaryLieList L₁ A B * evalBinaryLieList L₂ A B -
        evalBinaryLieList L₂ A B * evalBinaryLieList L₁ A B := by
  have hinner : ∀ (hd₁ : ℚ × BinaryLieExpr) (M : List (ℚ × BinaryLieExpr)),
      evalBinaryLieList (M.map fun p₂ => (hd₁.1 * p₂.1, .bracket hd₁.2 p₂.2)) A B =
        ((hd₁.1 : ℝ) • hd₁.2.eval A B) * evalBinaryLieList M A B -
          evalBinaryLieList M A B * ((hd₁.1 : ℝ) • hd₁.2.eval A B) := fun hd₁ M => by
    simp_rw [evalBinaryLieList_def]; induction M with
    | nil => simp
    | cons _ _ ih₂ =>
      simp only [List.map_cons, List.sum_cons, BinaryLieExpr.eval_bracket, Rat.cast_mul, ih₂,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, add_mul]; module
  rw [bracketLieLists, evalBinaryLieList_flatMap]; induction L₁ with
  | nil => simp [evalBinaryLieList_def]
  | cons _ _ ih₁ =>
    simp only [List.map_cons, List.sum_cons]; rw [hinner, ih₁]
    simp_rw [evalBinaryLieList_def]; simp only [List.map_cons, List.sum_cons]; noncomm_ring

private theorem evalBinaryLieList_nestedAdLieLists {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (E : ℕ → List (ℚ × BinaryLieExpr)) (A B : 𝒜) :
    ∀ is : List ℕ, evalBinaryLieList (nestedAdLieLists E is) A B =
      symNestedAd (fun i => evalBinaryLieList (E i) A B) is
  | [] => by simp [nestedAdLieLists, symNestedAd, evalBinaryLieList_def]
  | [_] => by simp [nestedAdLieLists, symNestedAd]
  | _ :: j :: rest => by
    simp only [nestedAdLieLists, symNestedAd, evalBinaryLieList_bracketLieLists,
      evalBinaryLieList_nestedAdLieLists E A B (j :: rest)]

private theorem scaleLieList_deg {q : ℚ} {L : List (ℚ × BinaryLieExpr)} {d : ℕ}
    (hL : ∀ p ∈ L, p.2.deg = d) : ∀ p ∈ scaleLieList q L, p.2.deg = d := fun _ hp =>
  (List.mem_map.mp hp).elim fun r ⟨hr, h⟩ => h ▸ hL r hr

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

private def symBchCoeffFExpr (p k j : ℕ) : List (ℚ × BinaryLieExpr) :=
  (symBchTuples p (k + 1) (j + 1)).flatMap fun is =>
    scaleLieList (is.getLastD 0 : ℚ) (nestedAdLieLists symBchWExpr is)

private def symBchCoeffRExpr (p j : ℕ) : List (ℚ × BinaryLieExpr) :=
  (List.range' 2 (p - 1)).flatMap fun ℓ =>
    scaleLieList (1 / (ℓ ! : ℚ)) (symBchCoeffFExpr p (ℓ - 1) j)

private noncomputable def symBchCoeffF {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p k j : ℕ) (A B : 𝒜) : 𝒜 :=
  ((symBchTuples p (k + 1) (j + 1)).map fun is =>
    (is.getLastD 0 : ℝ) • symNestedAd (fun i => symBchW i A B) is).sum

private noncomputable def symBchCoeffR {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p j : ℕ) (A B : 𝒜) : 𝒜 :=
  ∑ ℓ ∈ Finset.Icc 2 p, (1 / (ℓ ! : ℝ)) • ((symBchTuples p ℓ (j + 1)).map fun is =>
    (is.getLastD 0 : ℝ) • symNestedAd (fun i => symBchW i A B) is).sum

private theorem evalBinaryLieList_symBchCoeffFExpr {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    (p k j : ℕ) (A B : 𝒜) :
    evalBinaryLieList (symBchCoeffFExpr p k j) A B = symBchCoeffF p k j A B := by
  rw [symBchCoeffFExpr, evalBinaryLieList_flatMap, symBchCoeffF]
  exact congrArg List.sum (List.map_congr_left fun is _ => by
    rw [evalBinaryLieList_scaleLieList, evalBinaryLieList_nestedAdLieLists]
    simp only [← symBchW_apply, Rat.cast_natCast])

private theorem symBchCoeffFExpr_deg (p k j : ℕ) :
    ∀ q ∈ symBchCoeffFExpr p k j, q.2.deg = j + 1 := fun q hq => by
  rw [symBchCoeffFExpr] at hq; simp only [List.mem_flatMap] at hq
  rcases hq with ⟨is, his, hq'⟩; rw [mem_symBchTuples] at his
  refine scaleLieList_deg ?_ q hq'; rw [← his.2.2.1]
  refine nestedAdLieLists_deg symBchWExpr ?_ (fun i hi => symBchWExpr_deg (his.2.1 i hi).1)
  intro hnil; rw [hnil] at his; simp at his

private theorem sum_Icc_eq_range'_sum {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc a b, f k = ((List.range' a (b + 1 - a)).map f).sum := by
  by_cases hab : a ≤ b
  · have hset : (List.range' a (b + 1 - a)).toFinset = Finset.Icc a b := by
      ext k; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]; omega
    rw [← hset, List.sum_toFinset _ (List.nodup_range' (s := a) (n := b + 1 - a)
      (step := 1) Nat.one_pos)]
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, show b + 1 - a = 0 by omega]; simp

private theorem evalBinaryLieList_symBchCoeffRExpr {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {p : ℕ} (hp : 1 ≤ p) (j : ℕ) (A B : 𝒜) :
    evalBinaryLieList (symBchCoeffRExpr p j) A B = symBchCoeffR p j A B := by
  rw [symBchCoeffRExpr, evalBinaryLieList_flatMap, symBchCoeffR, sum_Icc_eq_range'_sum,
    show p + 1 - 2 = p - 1 by omega]
  refine congrArg List.sum (List.map_congr_left fun ℓ hℓ => ?_)
  simp only [List.mem_range'_1] at hℓ
  rw [evalBinaryLieList_scaleLieList, evalBinaryLieList_symBchCoeffFExpr, symBchCoeffF,
    show ℓ - 1 + 1 = ℓ by omega]
  simp only [one_div, Rat.cast_inv, Rat.cast_natCast]

private theorem symBchCoeffRExpr_deg (p j : ℕ) :
    ∀ q ∈ symBchCoeffRExpr p j, q.2.deg = j + 1 := fun q hq => by
  rw [symBchCoeffRExpr] at hq; simp only [List.mem_flatMap] at hq
  rcases hq with ⟨ℓ, _, hq'⟩; exact scaleLieList_deg (symBchCoeffFExpr_deg p (ℓ - 1) j) q hq'

private def transPrefix2 : MultiLieExpr 2 → ℚ × BinaryLieExpr
  | .gen 0 => (1 / 2, .genA) | .gen 1 => (1, .genB)
  | .bracket e₁ e₂ =>
    let p₁ := transPrefix2 e₁; let p₂ := transPrefix2 e₂; (p₁.1 * p₂.1, .bracket p₁.2 p₂.2)

private theorem deg_transPrefix2 : ∀ e : MultiLieExpr 2, (transPrefix2 e).2.deg = e.deg
  | .gen 0 | .gen 1 => by simp [transPrefix2]
  | .bracket e₁ e₂ => by simp [transPrefix2, deg_transPrefix2 e₁, deg_transPrefix2 e₂]

private theorem eval_transPrefix2 {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (A B : 𝒜) :
    ∀ e : MultiLieExpr 2, ((transPrefix2 e).1 : ℝ) • (transPrefix2 e).2.eval A B =
      e.eval (fun i : Fin 2 => symGen A B ⟨i.1, by omega⟩)
  | .gen 0 | .gen 1 => by simp [transPrefix2]
  | .bracket e₁ e₂ => by
    have ih₁ := eval_transPrefix2 A B e₁; have ih₂ := eval_transPrefix2 A B e₂
    simp only [transPrefix2, Rat.cast_mul, BinaryLieExpr.eval_bracket, MultiLieExpr.eval_bracket,
      ← ih₁, ← ih₂, mul_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub]
    rw [smul_comm ((transPrefix2 e₁).1 : ℝ) ((transPrefix2 e₂).1 : ℝ)]

private def symC3TermExpr (p n : ℕ) : List (ℚ × BinaryLieExpr) :=
  (multiCExpr (N := 2) (p + 1 - n)).map fun (c, e) =>
    let q := transPrefix2 e; (c * q.1 * (1 / 2 : ℚ) ^ n, BinaryLieExpr.adPowExpr n .genA q.2)

private theorem symC3TermExpr_deg {p n : ℕ} (hn : n ≤ p + 1) :
    ∀ q ∈ symC3TermExpr p n, q.2.deg = p + 2 := fun q hq => by
  rw [symC3TermExpr] at hq; rcases List.mem_map.mp hq with ⟨⟨c, e⟩, he, rfl⟩
  simp only [BinaryLieExpr.deg_adPowExpr, BinaryLieExpr.deg_genA, mul_one, deg_transPrefix2,
    multiCExpr_deg (N := 2) (p + 1 - n) (c, e) he]; omega

private theorem eval_symC3TermExpr {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] (p n : ℕ) (A B : 𝒜) :
    evalBinaryLieList (symC3TermExpr p n) A B =
      adPow ((1 / 2 : ℝ) • A) n (multiCPrefix (symGen A B) 2 (by decide) (p + 1 - n)) := by
  rw [symC3TermExpr, evalBinaryLieList_def, List.map_map, multiCPrefix_apply,
    ← evalMultiLieList_multiCExpr _ (p + 1 - n), evalMultiLieList_def, adPow_smul_left]
  suffices ∀ L : List (ℚ × MultiLieExpr 2),
      (L.map fun x => ((x.1 * (transPrefix2 x.2).1 * (1 / 2 : ℚ) ^ n : ℚ) : ℝ) •
        (BinaryLieExpr.adPowExpr n .genA (transPrefix2 x.2).2).eval A B).sum =
      ((1 / 2 : ℝ) ^ n) • adPow A n ((L.map fun x => (x.1 : ℝ) •
        x.2.eval (fun i : Fin 2 => symGen A B ⟨i.1, by omega⟩)).sum) from this _
  intro L; induction L with
  | nil => simp
  | cons hd _ ih =>
    simp only [List.map_cons, List.sum_cons, adPow_add_right, smul_add]; rw [ih]; congr 1
    simp only [BinaryLieExpr.eval_adPowExpr, BinaryLieExpr.eval_genA,
      ← eval_transPrefix2 A B hd.2, Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat, adPow_smul_right, smul_smul]; congr 1; ring

/-- Unflattened syntactic Lie-polynomial norm list at degree `t^j` in Corollary 2. -/
def symBchPolyNormCoeffList (p j : ℕ) : List (ℚ × List (ℚ × BinaryLieExpr)) :=
  [(1 / (j : ℚ), if j ≤ p ^ 2 - 2 then symBchCoeffRExpr p (j - 1) else []),
   (1 / (2 * ((p + 2 : ℕ) : ℚ) * ((p + 1)! : ℚ)),
     if j = p + 2 then [(1, BinaryLieExpr.adPowExpr (p + 1) .genB .genA)] else []),
   (1 / (((p + 1)! : ℚ) * (j : ℚ)), if p + 3 ≤ j then symBchCoeffFExpr p p (j - 1) else [])] ++
  ((List.range' 1 (p + 1)).map fun n =>
    (1 / (((p + 2 : ℕ) : ℚ) * (n ! : ℚ)), if j = p + 2 then symC3TermExpr p n else []))

/-- Syntactic commutator-norm list for `S_j^{[p]}(A, B)` in Corollary 2 (`BBCHZ.tex:759-765`). -/
def symBchBoundCoeffList (p j : ℕ) : List (ℚ × BinaryLieExpr) :=
  flattenPolyNormComb (symBchPolyNormCoeffList p j)

/-- Definitional equation for `symBchBoundCoeffList`. -/
theorem symBchBoundCoeffList_def (p j : ℕ) :
    symBchBoundCoeffList p j = flattenPolyNormComb (symBchPolyNormCoeffList p j) := by
  rw [symBchBoundCoeffList]

private theorem symBchPolyNormCoeffList_mem {p j : ℕ} (hj : p + 2 ≤ j) :
    ∀ b ∈ symBchPolyNormCoeffList p j, 0 ≤ b.1 ∧ ∀ q ∈ b.2, q.2.deg = j := fun b hb => by
  rw [symBchPolyNormCoeffList] at hb; have hj1 : j - 1 + 1 = j := by omega
  rcases List.mem_append.mp hb with hhead | htail
  · rcases List.mem_cons.mp hhead with rfl | hb2
    · exact ⟨by positivity, fun q hq => by
        split_ifs at hq <;> [rw [symBchCoeffRExpr_deg _ _ q hq, hj1]; simp at hq]⟩
    rcases List.mem_cons.mp hb2 with rfl | hb3
    · exact ⟨by positivity, fun q hq => by
        split_ifs at hq with hje
        · rcases List.mem_singleton.mp hq with rfl; simp [hje]; omega
        · simp at hq⟩
    rcases List.mem_singleton.mp hb3 with rfl
    exact ⟨by positivity, fun q hq => by
      split_ifs at hq <;> [rw [symBchCoeffFExpr_deg _ _ _ q hq, hj1]; simp at hq]⟩
  · rcases List.mem_map.mp htail with ⟨n, hn, rfl⟩; rw [List.mem_range'_1] at hn
    exact ⟨by positivity, fun q hq => by
      split_ifs at hq with hje <;> [exact (symC3TermExpr_deg (by omega) q hq).trans hje.symm;
        simp at hq]⟩

/-- Every term in `symBchBoundCoeffList p j` (`p + 2 ≤ j`) has a nonnegative rational scalar and
exact commutator degree `j`. -/
theorem symBchBoundCoeffList_mem {p j : ℕ} (hj : p + 2 ≤ j) :
    ∀ q ∈ symBchBoundCoeffList p j, 0 ≤ q.1 ∧ q.2.deg = j :=
  flattenPolyNormComb_mem (symBchPolyNormCoeffList p j) (symBchPolyNormCoeffList_mem hj)

/-- Evaluated commutator-norm coefficient `S_j^{[p]}(A, B)` in Corollary 2
(`BBCHZ.tex:762-764`). -/
noncomputable def symBchBoundCoeff {𝒜 : Type*} [NormedRing 𝒜] (p j : ℕ) (A B : 𝒜) : ℝ :=
  evalBinaryNormComb (symBchBoundCoeffList p j) A B

/-- Definitional equation for `symBchBoundCoeff`. -/
theorem symBchBoundCoeff_def {𝒜 : Type*} [NormedRing 𝒜] (p j : ℕ) (A B : 𝒜) :
    symBchBoundCoeff p j A B = evalBinaryNormComb (symBchBoundCoeffList p j) A B := by
  rw [symBchBoundCoeff]

/-- Evaluation equation for `symBchBoundCoeff`. -/
@[simp]
theorem symBchBoundCoeff_apply {𝒜 : Type*} [NormedRing 𝒜] (p j : ℕ) (A B : 𝒜) :
    symBchBoundCoeff p j A B = evalBinaryNormComb (symBchBoundCoeffList p j) A B := by
  rw [symBchBoundCoeff_def]

private theorem comm_list_sum {𝒜 : Type*} [Ring 𝒜] (l₁ l₂ : List 𝒜) :
    l₁.sum * l₂.sum - l₂.sum * l₁.sum =
      (l₁.flatMap fun x => l₂.map fun y => x * y - y * x).sum := by
  induction l₁ with
  | nil => simp
  | cons x _ ih =>
    have hin : ∀ ys : List 𝒜, (ys.map fun y => x * y - y * x).sum = x * ys.sum - ys.sum * x :=
      fun ys => by induction ys with
        | nil => simp
        | cons _ _ ihy => simp only [List.map_cons, List.sum_cons, ihy]; noncomm_ring
    simp only [List.sum_cons, List.flatMap_cons, List.sum_append, hin, ← ih]; noncomm_ring

private theorem sum_Icc_oddList {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] (p : ℕ) {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜)
    (hB : B ∈ skewAdjoint 𝒜) (f : ℕ → 𝒜 → 𝒜) (hf0 : ∀ j, f j 0 = 0) :
    ∑ j ∈ Finset.Icc 1 p, f j (symBchW j A B) =
      ((oddList p).map fun j => f j (symBchW j A B)).sum := by
  have hzero : ∑ j ∈ Finset.Icc 1 p, f j (symBchW j A B) =
      ∑ j ∈ (Finset.Icc 1 p).filter (· % 2 = 1), f j (symBchW j A B) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => by
      rw [Finset.mem_Icc] at hj; rw [Finset.mem_filter] at hnot
      have : j % 2 ≠ 1 := fun h => hnot ⟨Finset.mem_Icc.mpr hj, h⟩
      rw [show j = 2 * (j / 2) by omega, symBchW_even_eq_zero hA hB (by omega), hf0]).symm
  have hset : (oddList p).toFinset = (Finset.Icc 1 p).filter (· % 2 = 1) := by
    ext j; simp only [List.mem_toFinset, mem_oddList, Finset.mem_filter, Finset.mem_Icc]; omega
  have hnodup : (oddList p).Nodup :=
    (List.nodup_range' (s := 1) (n := p) (step := 1) Nat.one_pos).filter _
  rw [hzero, ← hset, List.sum_toFinset _ hnodup]

private theorem adPow_symBchTrunc_eq_boundedOddLists {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜]
    [CStarRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] (p k : ℕ) (s : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    adPow (symBchTrunc p s A B) k (symBchTruncDeriv p s A B) =
      ((boundedOddLists p (k + 1)).map fun is => ((is.getLastD 0 : ℝ) * s ^ (is.sum - 1)) •
        symNestedAd (fun i => symBchW i A B) is).sum := by
  induction k with
  | zero =>
    rw [adPow_zero, symBchTruncDeriv_apply, sum_Icc_oddList p hA hB _ (fun _ => smul_zero _),
      boundedOddLists]
    have hfm : ∀ l : List ℕ,
        (l.flatMap fun i => (boundedOddLists p 0).map (i :: ·)) = l.map ([·]) := fun l => by
      induction l with | nil => rfl | cons i _ ihr => exact congrArg ([i] :: ·) ihr
    rw [hfm, List.map_map]; exact congrArg List.sum (List.map_congr_left fun i _ => by
      simp [symNestedAd])
  | succ k ih =>
    rw [adPow_succ, ih, symBchTrunc_apply, sum_Icc_oddList p hA hB _ (fun _ => smul_zero _),
      comm_list_sum, List.flatMap_map]; conv_rhs => rw [boundedOddLists, List.map_flatMap]
    refine congrArg List.sum (List.flatMap_congr fun i _ => ?_)
    rw [List.map_map, List.map_map]; refine List.map_congr_left fun tl htl => ?_
    rw [mem_boundedOddLists] at htl; cases tl with
    | nil => simp at htl
    | cons j rest =>
      have := (htl.2 j List.mem_cons_self).1
      have hsum : (i :: j :: rest).sum - 1 = i + ((j :: rest).sum - 1) := by simp; omega
      simp only [Function.comp_def, List.getLastD_cons, hsum, pow_add, symNestedAd,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_sub]
      exact congrArg₂ Sub.sub (congrArg (· • _) (by ring)) (congrArg (· • _) (by ring))

private theorem list_sum_partition_by {α M : Type*} [AddCommMonoid M]
    (L : List α) (key : α → ℕ) (lo hi : ℕ) (hbd : ∀ x ∈ L, lo ≤ key x ∧ key x ≤ hi)
    (f : α → M) :
    (L.map f).sum = ∑ j ∈ Finset.Icc lo hi, ((L.filter fun x => key x == j).map f).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    have hhd : key hd ∈ Finset.Icc lo hi := Finset.mem_Icc.mpr (hbd hd List.mem_cons_self)
    simp only [List.map_cons, List.sum_cons, ih fun x hx => hbd x (List.mem_cons_of_mem hd hx)]
    have hsplit : ∀ j ∈ Finset.Icc lo hi, (((hd :: tl).filter fun x => key x == j).map f).sum =
        (if j = key hd then f hd else 0) + ((tl.filter fun x => key x == j).map f).sum := by
      intro j _; rcases eq_or_ne (key hd) j with hkj | hkj
      · rw [List.filter_cons_of_pos (by simp [hkj]), List.map_cons, List.sum_cons,
          ite_eq_left_iff.mpr fun h => absurd hkj.symm h]
      · rw [List.filter_cons_of_neg (by simpa [beq_iff_eq] using hkj),
          ite_eq_right_iff.mpr fun h => absurd h.symm hkj, zero_add]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [hhd]

private theorem adPow_symBchTrunc_eq_sum_symBchCoeffF {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜]
    [CStarRing 𝒜] [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {p k : ℕ} (hp3 : 3 ≤ p)
    (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (s : ℝ) {A B : 𝒜}
    (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) :
    adPow (symBchTrunc p s A B) k (symBchTruncDeriv p s A B) =
      ∑ j ∈ Finset.Icc (k + 2) ((k + 1) * p - 3), s ^ j • symBchCoeffF p k j A B := by
  have hkp : 6 ≤ (k + 1) * p := Nat.mul_le_mul (by omega : 2 ≤ k + 1) hp3
  have hfull : adPow (symBchTrunc p s A B) k (symBchTruncDeriv p s A B) =
      ∑ j ∈ Finset.Icc k ((k + 1) * p - 1), s ^ j • symBchCoeffF p k j A B := by
    rw [adPow_symBchTrunc_eq_boundedOddLists p k s hA hB, list_sum_partition_by
      (boundedOddLists p (k + 1)) (fun is => is.sum - 1) k ((k + 1) * p - 1)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hfilt : ((boundedOddLists p (k + 1)).filter fun is => is.sum - 1 == j) =
          symBchAllTuples p (k + 1) (j + 1) := by
        rw [symBchAllTuples]; refine List.filter_congr fun is his => ?_
        rw [mem_boundedOddLists] at his
        have := his.1 ▸ (odd_sum_lower_cases fun x hx => ⟨(his.2 x hx).1, (his.2 x hx).2.2⟩).1
        simp only [beq_eq_beq]; omega
      have hpull : ∀ ts : List (List ℕ), (∀ is ∈ ts, is.sum = j + 1) →
          (ts.map fun is => ((is.getLastD 0 : ℝ) * s ^ (is.sum - 1)) •
            symNestedAd (fun i => symBchW i A B) is).sum =
          s ^ j • (ts.map fun is =>
            (is.getLastD 0 : ℝ) • symNestedAd (fun i => symBchW i A B) is).sum := fun ts hts => by
        induction ts with
        | nil => simp
        | cons is _ ihr =>
          rw [List.map_cons, List.sum_cons, ihr fun u hu => hts u (List.mem_cons_of_mem is hu),
            List.map_cons, List.sum_cons, hts is List.mem_cons_self, Nat.add_sub_cancel, smul_add,
            mul_comm _ (s ^ j), mul_smul]
      rw [hfilt, hpull _ fun is his => (mem_symBchAllTuples.mp his).2.2,
        ← sum_symBchTuples_eq_sum_symBchAllTuples, symBchCoeffF]
    · intro is his; rw [mem_boundedOddLists] at his
      have h1 := (odd_sum_lower_cases fun x hx => ⟨(his.2 x hx).1, (his.2 x hx).2.2⟩).1
      have h2 := (odd_sum_upper_cases p (by omega) hp_odd fun x hx =>
        ⟨(his.2 x hx).2.1, (his.2 x hx).2.2⟩).1; rw [his.1] at h1 h2; omega
  rw [hfull]
  refine (Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j h1 h2 => ?_).symm
  rw [Finset.mem_Icc] at h1 h2
  rcases (by omega : j < k + 2 ∨ (k + 1) * p - 2 ≤ j) with _ | _
  · rw [symBchCoeffF, symBchTuples_eq_nil_of_sum_lt (by omega) (by omega)]; simp
  · rw [symBchCoeffF, symBchTuples_eq_nil_of_mul_lt (by omega) hp_odd (by omega) (by omega)]; simp

private theorem sym_bch_residual_eq_neg_sum {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) (s : ℝ) :
    multiBchResidual (p + 1) s (symGen A B) =
      -∑ j ∈ Finset.Icc (p + 1) (p ^ 2 - 3), s ^ j • symBchCoeffR p j A B := by
  have hp4 : p + 4 ≤ p ^ 2 := by nlinarith
  let c0 : ℕ → 𝒜 := fun j => (if j ≤ p then multiC (symGen A B) j else 0) -
    (if j < p then ((j + 1 : ℕ) : ℝ) • symBchW (j + 1) A B else 0) -
    (if 3 ≤ j ∧ j ≤ p then symBchCoeffR p j A B else 0)
  have hexpand : ∀ r : ℝ, multiBchResidual (p + 1) r (symGen A B) =
      (∑ j ∈ Finset.range (p + 1), r ^ j • c0 j) -
        ∑ j ∈ Finset.Icc (p + 1) (p ^ 2 - 3), r ^ j • symBchCoeffR p j A B := fun r => by
    rw [multiBchResidual_apply, Nat.add_sub_cancel, ← symBchTrunc_eq_multiBchTrunc,
      ← symBchTruncDeriv_eq_multiBchTruncDeriv, symBchTrunc_succ_of_odd hp_odd hA hB r,
      symBchTruncDeriv_succ_of_odd hp_odd hA hB r]
    have hsplit_k : (∑ k ∈ Finset.range p,
          (1 / ((k + 1)! : ℝ)) • adPow (symBchTrunc p r A B) k (symBchTruncDeriv p r A B)) =
        symBchTruncDeriv p r A B + ∑ ℓ ∈ Finset.Icc 2 p,
          (1 / (ℓ ! : ℝ)) • adPow (symBchTrunc p r A B) (ℓ - 1) (symBchTruncDeriv p r A B) := by
      rw [show p = (p - 1) + 1 by omega, Finset.sum_range_succ']
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_smul, adPow_zero]
      rw [add_comm]; congr 1
      exact Finset.sum_bij (fun k _ => k + 2)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun _ _ _ _ h => by omega) (fun ℓ hℓ => ⟨ℓ - 2, Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hℓ; omega), by have := Finset.mem_Icc.mp hℓ; omega⟩)
        (fun _ _ => by simp)
    have hnonlin : (∑ ℓ ∈ Finset.Icc 2 p,
          (1 / (ℓ ! : ℝ)) • adPow (symBchTrunc p r A B) (ℓ - 1) (symBchTruncDeriv p r A B)) =
        ∑ j ∈ Finset.Icc 3 (p ^ 2 - 3), r ^ j • symBchCoeffR p j A B := by
      have hexp : ∀ ℓ ∈ Finset.Icc 2 p,
          (1 / (ℓ ! : ℝ)) • adPow (symBchTrunc p r A B) (ℓ - 1) (symBchTruncDeriv p r A B) =
            ∑ j ∈ Finset.Icc 3 (p ^ 2 - 3),
              r ^ j • ((1 / (ℓ ! : ℝ)) • symBchCoeffF p (ℓ - 1) j A B) := fun ℓ hℓ => by
        rw [Finset.mem_Icc] at hℓ
        rw [adPow_symBchTrunc_eq_sum_symBchCoeffF hp3 hp_odd (by omega) r hA hB, Finset.smul_sum,
          show ℓ - 1 + 1 = ℓ by omega]
        have hsub : Finset.Icc (ℓ - 1 + 2) (ℓ * p - 3) ⊆ Finset.Icc 3 (p ^ 2 - 3) :=
          Finset.Icc_subset_Icc (by omega)
            (by have := Nat.mul_le_mul_right p hℓ.2; rw [sq]; omega)
        rw [← Finset.sum_subset hsub]
        · exact Finset.sum_congr rfl fun j _ => smul_comm _ (r ^ j) _
        · intro j hj1 hj2; rw [Finset.mem_Icc] at hj1 hj2; have := Nat.mul_le_mul hℓ.1 hp3
          rcases (by omega : j < (ℓ - 1) + 2 ∨ ℓ * p - 2 ≤ j) with _ | _
          · rw [symBchCoeffF, show ℓ - 1 + 1 = ℓ by omega,
              symBchTuples_eq_nil_of_sum_lt hℓ.1 (by omega)]; simp
          · rw [symBchCoeffF, show ℓ - 1 + 1 = ℓ by omega,
              symBchTuples_eq_nil_of_mul_lt (by omega) hp_odd hℓ.1 (by omega)]; simp
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.smul_sum, symBchCoeffR]; congr 1
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_Icc] at hℓ; rw [symBchCoeffF, show ℓ - 1 + 1 = ℓ by omega]
    have hsplit_r : ∑ j ∈ Finset.Icc 3 (p ^ 2 - 3), r ^ j • symBchCoeffR p j A B =
        (∑ j ∈ Finset.Icc 3 p, r ^ j • symBchCoeffR p j A B) +
          ∑ j ∈ Finset.Icc (p + 1) (p ^ 2 - 3), r ^ j • symBchCoeffR p j A B := by
      have hsub : Finset.Icc 3 (p ^ 2 - 3) = Finset.Icc 3 p ∪ Finset.Icc (p + 1) (p ^ 2 - 3) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      rw [hsub, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 => by
        rw [Finset.mem_Icc] at h1 h2; omega)]
    have hC_range : ∑ j ∈ Finset.range (p + 1), r ^ j • multiC (symGen A B) j =
        ∑ j ∈ Finset.range (p + 1), if j ≤ p then r ^ j • multiC (symGen A B) j else 0 :=
      Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; simp [show j ≤ p by omega]
    have hTd_range : symBchTruncDeriv p r A B = ∑ j ∈ Finset.range (p + 1),
        if j < p then r ^ j • (((j + 1 : ℕ) : ℝ) • symBchW (j + 1) A B) else 0 := by
      rw [symBchTruncDeriv_apply, show (∑ j ∈ Finset.Icc 1 p,
          ((j : ℝ) * r ^ (j - 1)) • symBchW j A B) =
          ∑ j ∈ Finset.range p, r ^ j • (((j + 1 : ℕ) : ℝ) • symBchW (j + 1) A B) from
        Finset.sum_bij (fun j _ => j - 1)
          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
          (fun _ h1 _ h2 _ => by rw [Finset.mem_Icc] at h1 h2; omega)
          (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
          (fun j hj => by rw [Finset.mem_Icc] at hj
                          rw [show j - 1 + 1 = j by omega, mul_comm (j : ℝ), mul_smul]),
        sum_range_eq_sum_range_ite (Nat.le_succ p)]
    have hR_range : ∑ j ∈ Finset.Icc 3 p, r ^ j • symBchCoeffR p j A B =
        ∑ j ∈ Finset.range (p + 1), if 3 ≤ j ∧ j ≤ p then r ^ j • symBchCoeffR p j A B else 0 :=
      sum_Icc_eq_sum_range_ite (Nat.lt_succ_self p) _
    rw [hsplit_k, hnonlin, hsplit_r, hC_range, hTd_range, hR_range]
    have hcomb : (∑ j ∈ Finset.range (p + 1), r ^ j • c0 j) =
        (∑ j ∈ Finset.range (p + 1), if j ≤ p then r ^ j • multiC (symGen A B) j else 0) -
        (∑ j ∈ Finset.range (p + 1),
          if j < p then r ^ j • (((j + 1 : ℕ) : ℝ) • symBchW (j + 1) A B) else 0) -
        (∑ j ∈ Finset.range (p + 1),
          if 3 ≤ j ∧ j ≤ p then r ^ j • symBchCoeffR p j A B else 0) := by
      simp_rw [← Finset.sum_sub_distrib, c0, smul_sub]
      exact Finset.sum_congr rfl fun j _ => by simp only [smul_ite, smul_zero]
    rw [hcomb]; abel
  have hc0_zero : ∀ j < p + 1, c0 j = 0 := by
    let D := p ^ 2 - 2 - (p + 1)
    refine poly_low_coeffs_eq_zero_of_neg_sum (p + 1) (p * (p + 1) - 2) D c0
      (fun j => multiBchResidualCoeff (p + 1) (symGen A B) j)
      (fun j => symBchCoeffR p (p + 1 + j) A B) fun r => ?_
    have hres := multiBchResidual_eq_sum_Icc (N := 3) (m := p + 1) (by omega) r (symGen A B)
    rw [Nat.add_sub_cancel] at hres
    have hpull : r ^ (p + 1) • (-∑ j ∈ Finset.range D, r ^ j • symBchCoeffR p (p + 1 + j) A B) =
        -∑ j ∈ Finset.Icc (p + 1) (p ^ 2 - 3), r ^ j • symBchCoeffR p j A B := by
      rw [smul_neg, Finset.smul_sum]; congr 1
      exact Finset.sum_bij (fun j _ => p + 1 + j)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega) (fun j hj => ⟨j - (p + 1), Finset.mem_range.mpr
          (by have := Finset.mem_Icc.mp hj; omega), by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun _ _ => by rw [smul_smul, ← pow_add])
    rw [hpull, ← sub_eq_add_neg, ← hexpand r, hres]
  rw [hexpand s, Finset.sum_eq_zero (fun j hj => by
    rw [hc0_zero j (Finset.mem_range.mp hj), smul_zero]), zero_sub]

private theorem integral_norm_poly_le {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (a b : ℕ) (c : ℕ → 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ‖∑ j ∈ Finset.Icc a b, s ^ j • c j‖) ≤
      ∑ j ∈ Finset.Icc (a + 1) (b + 1), (t ^ j / (j : ℝ)) * ‖c (j - 1)‖ := by
  let g : ℝ → ℝ := fun s => ∑ j ∈ Finset.Icc a b, s ^ j * ‖c j‖
  let G : ℝ → ℝ := fun s => ∑ j ∈ Finset.Icc a b, (s ^ (j + 1) / ((j + 1 : ℕ) : ℝ)) * ‖c j‖
  have hG : ∀ s, HasDerivAt G (g s) s := fun s => HasDerivAt.fun_sum fun j _ =>
    (((hasDerivAt_pow (j + 1) s).div_const _).mul_const ‖c j‖).congr_deriv (by
      rw [Nat.add_sub_cancel, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))])
  refine (intervalIntegral.integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) 0 t)
    ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable 0 t) fun s hs =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        by rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hs.1 j)])).trans_eq ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
    ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable 0 t),
    (show G 0 = 0 from Finset.sum_eq_zero fun j _ => by simp [zero_pow (Nat.succ_ne_zero j)]),
    sub_zero]
  exact Finset.sum_bij (fun j _ => j + 1) (fun j hj => by rw [Finset.mem_Icc] at hj ⊢; omega)
    (fun _ _ _ _ h => by omega) (fun k hk => ⟨k - 1, by rw [Finset.mem_Icc] at hk ⊢; omega,
      by rw [Finset.mem_Icc] at hk; omega⟩) fun _ _ => by simp

private theorem integral_finset_sum_interval {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (a b : ℝ) (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b ∧
      (∑ i ∈ s, ∫ x in a..b, f i x) = ∫ x in a..b, ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i _ hi ih =>
    rcases ih fun j hj => hf j (Finset.mem_insert_of_mem hj) with ⟨hsum, heq⟩
    have hfi := hf i (Finset.mem_insert_self i _)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hfi.add hsum, by rw [heq, ← intervalIntegral.integral_add hfi hsum]⟩

/-- **Corollary 2 (`BBCHZ.tex:759-765`)**:
For `p ≥ 3` odd, skew-adjoint operators `A, B`, and `t ≥ 0`,
`‖exp((t/2) A) exp(t B) exp((t/2) A) - exp(W^{[p]}(tA, tB))‖ ≤`
`∑_{j=p+2}^{p^2+p-2} t^j S_j^{[p]}(A, B)`, where each `S_j^{[p]}(A, B)` is a nonnegative
rational linear combination of norms of nested commutators of exact degree `j` in `A` and `B`. -/
theorem sym_bch_polynomial_bound {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]
    [NormedAlgebra ℝ 𝒜] [CompleteSpace 𝒜] {p : ℕ} (hp3 : 3 ≤ p) (hp_odd : p % 2 = 1)
    {A B : 𝒜} (hA : A ∈ skewAdjoint 𝒜) (hB : B ∈ skewAdjoint 𝒜) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t / 2) • A) * exp (t • B) * exp ((t / 2) • A) - exp (symBchTrunc p t A B)‖ ≤
      ∑ j ∈ Finset.Icc (p + 2) (p ^ 2 + p - 2), t ^ j * symBchBoundCoeff p j A B := by
  have hp2 : 9 ≤ p ^ 2 := by nlinarith
  let I := Finset.Icc (p + 2) (p ^ 2 + p - 2)
  have hgen := sym_bch_general_bound (by omega : 1 ≤ p) hp_odd hA hB ht
  have hterm1 : (∫ s in (0 : ℝ)..t, ‖multiBchResidual (p + 1) s (symGen A B)‖) ≤
      ∑ j ∈ Finset.Icc (p + 2) (p ^ 2 - 2), (t ^ j / (j : ℝ)) * ‖symBchCoeffR p (j - 1) A B‖ := by
    simp_rw [sym_bch_residual_eq_neg_sum hp3 hp_odd hA hB, norm_neg]
    have h := integral_norm_poly_le (p + 1) (p ^ 2 - 3) (symBchCoeffR p · A B) ht
    rwa [show p ^ 2 - 3 + 1 = p ^ 2 - 2 by omega] at h
  have hterm2 : (1 / ((p + 1)! : ℝ)) * (∫ s in (0 : ℝ)..t,
        ‖adPow (symBchTrunc (p + 1) s A B) p (symBchTruncDeriv (p + 1) s A B)‖) ≤
      (1 / ((p + 1)! : ℝ)) * ∑ j ∈ Finset.Icc (p + 3) (p ^ 2 + p - 2),
        (t ^ j / (j : ℝ)) * ‖symBchCoeffF p p (j - 1) A B‖ := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [intervalIntegral.integral_congr (fun s _ => by
      rw [symBchTrunc_succ_of_odd hp_odd hA hB s, symBchTruncDeriv_succ_of_odd hp_odd hA hB s,
        adPow_symBchTrunc_eq_sum_symBchCoeffF hp3 hp_odd (by omega : 1 ≤ p) s hA hB])]
    have h := integral_norm_poly_le (p + 2) ((p + 1) * p - 3) (symBchCoeffF p p · A B) ht
    rwa [show (p + 1) * p - 3 + 1 = p ^ 2 + p - 2 by
      have : 12 ≤ (p + 1) * p := by nlinarith
      rw [add_mul, one_mul, sq]; omega] at h
  have hc3_int : (∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (p + 1), (σ ^ (n - 1) /
        ((n - 1)! : ℝ)) • adPow ((1 / 2 : ℝ) • A) n
          (multiCPrefix (symGen A B) 2 (by decide) (p + 1 - n))‖) ≤
      ∑ n ∈ Finset.Icc 1 (p + 1),
        (1 / (n ! : ℝ)) * ‖evalBinaryLieList (symC3TermExpr p n) A B‖ := by
    rw [intervalIntegral.integral_congr (fun σ _ => congrArg norm
      (Finset.sum_congr rfl fun n _ => congrArg _ (eval_symC3TermExpr p n A B).symm))]
    let g : ℝ → ℝ := fun σ => ∑ n ∈ Finset.Icc 1 (p + 1),
      (σ ^ (n - 1) / ((n - 1)! : ℝ)) * ‖evalBinaryLieList (symC3TermExpr p n) A B‖
    refine (intervalIntegral.integral_mono_on zero_le_one (Continuous.intervalIntegrable
      (by fun_prop) 0 1) ((by dsimp [g]; fun_prop : Continuous g).intervalIntegrable 0 1)
      fun σ hσ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (pow_nonneg hσ.1 _)
          (Nat.cast_nonneg _))])).trans_eq ?_
    rw [← (integral_finset_sum_interval (Finset.Icc 1 (p + 1)) 0 1 _ fun n _ =>
      Continuous.intervalIntegrable (by fun_prop) 0 1).2]
    refine Finset.sum_congr rfl fun n hn => ?_; rw [Finset.mem_Icc] at hn
    simp_rw [div_eq_mul_inv, mul_assoc, intervalIntegral.integral_mul_const]
    rw [integral_pow, zero_pow (Nat.succ_ne_zero (n - 1)), sub_zero]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one, one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hd0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have hfac0 : ((d ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hd0, hfac0]
  have hterm3 : (t ^ (p + 2) / ((p + 2 : ℕ) : ℝ)) *
        ((1 / (2 * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ +
          ∫ σ in (0 : ℝ)..1, ‖∑ n ∈ Finset.Icc 1 (p + 1), (σ ^ (n - 1) / ((n - 1)! : ℝ)) •
            adPow ((1 / 2 : ℝ) • A) n (multiCPrefix (symGen A B) 2 (by decide) (p + 1 - n))‖) ≤
      (t ^ (p + 2) / (2 * ((p + 2 : ℕ) : ℝ) * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ +
        ∑ n ∈ Finset.Icc 1 (p + 1), (t ^ (p + 2) / (((p + 2 : ℕ) : ℝ) * (n ! : ℝ))) *
          ‖evalBinaryLieList (symC3TermExpr p n) A B‖ := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hc3_int)
      (div_nonneg (pow_nonneg ht (p + 2)) (Nat.cast_nonneg _))).trans_eq ?_
    rw [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun n _ => by ring)
  have hpoly_eq : (∑ j ∈ Finset.Icc (p + 2) (p ^ 2 - 2),
        (t ^ j / (j : ℝ)) * ‖symBchCoeffR p (j - 1) A B‖) +
      (1 / ((p + 1)! : ℝ)) * (∑ j ∈ Finset.Icc (p + 3) (p ^ 2 + p - 2),
        (t ^ j / (j : ℝ)) * ‖symBchCoeffF p p (j - 1) A B‖) +
      ((t ^ (p + 2) / (2 * ((p + 2 : ℕ) : ℝ) * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ +
        ∑ n ∈ Finset.Icc 1 (p + 1), (t ^ (p + 2) / (((p + 2 : ℕ) : ℝ) * (n ! : ℝ))) *
          ‖evalBinaryLieList (symC3TermExpr p n) A B‖) =
      ∑ j ∈ I, t ^ j * evalBinaryPolyNormComb (symBchPolyNormCoeffList p j) A B := by
    have hexp_j : ∀ j : ℕ, t ^ j * evalBinaryPolyNormComb (symBchPolyNormCoeffList p j) A B =
        (if j ≤ p ^ 2 - 2 then (t ^ j / (j : ℝ)) * ‖symBchCoeffR p (j - 1) A B‖ else 0) +
        (if j = p + 2 then (t ^ (p + 2) / (2 * ((p + 2 : ℕ) : ℝ) * ((p + 1)! : ℝ))) *
          ‖adPow B (p + 1) A‖ else 0) +
        (if p + 3 ≤ j then (1 / ((p + 1)! : ℝ)) *
          ((t ^ j / (j : ℝ)) * ‖symBchCoeffF p p (j - 1) A B‖) else 0) +
        ∑ n ∈ Finset.Icc 1 (p + 1), (if j = p + 2 then (t ^ (p + 2) /
          (((p + 2 : ℕ) : ℝ) * (n ! : ℝ))) * ‖evalBinaryLieList (symC3TermExpr p n) A B‖
          else 0) := fun j => by
      rw [symBchPolyNormCoeffList, evalBinaryPolyNormComb_def, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]
      have h1 : t ^ j * (((1 / (j : ℚ) : ℚ) : ℝ) * ‖evalBinaryLieList
          (if j ≤ p ^ 2 - 2 then symBchCoeffRExpr p (j - 1) else []) A B‖) =
          if j ≤ p ^ 2 - 2 then (t ^ j / (j : ℝ)) * ‖symBchCoeffR p (j - 1) A B‖ else 0 := by
        split_ifs
        · rw [evalBinaryLieList_symBchCoeffRExpr (by omega)]; push_cast; ring
        · simp [evalBinaryLieList_def]
      have h2 : t ^ j * (((1 / (2 * ((p + 2 : ℕ) : ℚ) * ((p + 1)! : ℚ)) : ℚ) : ℝ) *
          ‖evalBinaryLieList (if j = p + 2 then
            [(1, BinaryLieExpr.adPowExpr (p + 1) .genB .genA)] else []) A B‖) =
          if j = p + 2 then (t ^ (p + 2) / (2 * ((p + 2 : ℕ) : ℝ) * ((p + 1)! : ℝ))) *
            ‖adPow B (p + 1) A‖ else 0 := by
        split_ifs with hje
        · subst hje; simp [evalBinaryLieList_def, div_eq_mul_inv, mul_assoc]
        · simp [evalBinaryLieList_def]
      have h3 : t ^ j * (((1 / (((p + 1)! : ℚ) * (j : ℚ)) : ℚ) : ℝ) * ‖evalBinaryLieList
          (if p + 3 ≤ j then symBchCoeffFExpr p p (j - 1) else []) A B‖) =
          if p + 3 ≤ j then (1 / ((p + 1)! : ℝ)) *
            ((t ^ j / (j : ℝ)) * ‖symBchCoeffF p p (j - 1) A B‖) else 0 := by
        split_ifs
        · rw [evalBinaryLieList_symBchCoeffFExpr]; push_cast; ring
        · simp [evalBinaryLieList_def]
      have h4 : t ^ j * (((List.range' 1 (p + 1)).map fun n => (1 / (((p + 2 : ℕ) : ℚ) *
            (n ! : ℚ)), if j = p + 2 then symC3TermExpr p n else [])).map
            fun b => (b.1 : ℝ) * ‖evalBinaryLieList b.2 A B‖).sum =
          ∑ n ∈ Finset.Icc 1 (p + 1), (if j = p + 2 then (t ^ (p + 2) /
            (((p + 2 : ℕ) : ℝ) * (n ! : ℝ))) * ‖evalBinaryLieList (symC3TermExpr p n) A B‖
            else 0) := by
        rw [List.map_map, Function.comp_def, show p + 1 = p + 1 + 1 - 1 by omega,
          ← sum_Icc_eq_range'_sum 1 (p + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_; split_ifs with hje
        · subst hje; push_cast; ring
        · simp [evalBinaryLieList_def]
      rw [h1, h2, h3, h4]; ring
    have hmem : p + 2 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hR : (∑ j ∈ Finset.Icc (p + 2) (p ^ 2 - 2), (t ^ j / (j : ℝ)) *
        ‖symBchCoeffR p (j - 1) A B‖) = ∑ j ∈ I, if j ≤ p ^ 2 - 2 then
        (t ^ j / (j : ℝ)) * ‖symBchCoeffR p (j - 1) A B‖ else 0 := by
      rw [sum_Icc_subset_ite (le_rfl : p + 2 ≤ p + 2) (by omega : p ^ 2 - 2 ≤ p ^ 2 + p - 2)]
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Icc.mp hj).1]
    have hF : (1 / ((p + 1)! : ℝ)) * (∑ j ∈ Finset.Icc (p + 3) (p ^ 2 + p - 2),
        (t ^ j / (j : ℝ)) * ‖symBchCoeffF p p (j - 1) A B‖) = ∑ j ∈ I, if p + 3 ≤ j then
        (1 / ((p + 1)! : ℝ)) * ((t ^ j / (j : ℝ)) * ‖symBchCoeffF p p (j - 1) A B‖) else 0 := by
      rw [Finset.mul_sum, sum_Icc_subset_ite (by omega : p + 2 ≤ p + 3) le_rfl]
      exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Icc.mp hj).2]
    have hB : (t ^ (p + 2) / (2 * ((p + 2 : ℕ) : ℝ) * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ =
        ∑ j ∈ I, if j = p + 2 then (t ^ (p + 2) /
          (2 * ((p + 2 : ℕ) : ℝ) * ((p + 1)! : ℝ))) * ‖adPow B (p + 1) A‖ else 0 := by
      rw [Finset.sum_ite_eq' I (p + 2) _, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
    have hC : (∑ n ∈ Finset.Icc 1 (p + 1), (t ^ (p + 2) / (((p + 2 : ℕ) : ℝ) * (n ! : ℝ))) *
        ‖evalBinaryLieList (symC3TermExpr p n) A B‖) = ∑ j ∈ I, ∑ n ∈ Finset.Icc 1 (p + 1),
        if j = p + 2 then (t ^ (p + 2) / (((p + 2 : ℕ) : ℝ) * (n ! : ℝ))) *
          ‖evalBinaryLieList (symC3TermExpr p n) A B‖ else 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ => by
        rw [Finset.sum_ite_eq' I (p + 2) _, ite_eq_left_iff.mpr (fun h => absurd hmem h)]
    conv_lhs => rw [hR, hF, hB, hC]
    simp_rw [hexp_j, Finset.sum_add_distrib]; abel
  refine (hgen.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)).trans ?_
  rw [hpoly_eq]; refine Finset.sum_le_sum fun j hj => ?_
  rw [Finset.mem_Icc] at hj; rw [symBchBoundCoeff_def, symBchBoundCoeffList_def]
  exact mul_le_mul_of_nonneg_left (evalBinaryPolyNormComb_le_flatten _
    (fun b hb => (symBchPolyNormCoeffList_mem hj.1 b hb).1) A B) (pow_nonneg ht j)

end PolynomialBound

end Papers.arxiv_2607_07692
