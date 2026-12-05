module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild,
   "Weight-constrained universal sequences", arXiv:2607.22350 (v4),
   https://arxiv.org/abs/2607.22350v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22350.DigitSumSubgraph
public import Mathlib.Algebra.Polynomial.Basic

/-!
# Digit-Sum Edge Count Formula (Lemma 4.2)

This module formalizes Lemma 4.2 of Chris J Mitchell and Peter R Wild,
*Weight-constrained universal sequences* (arXiv:2607.22350v4):

- `digitSumCount`: number of $k$-ary $n$-tuples with digit sum $s$.
- `digitSumCount_eq_coeff`: generating-function coefficient identity
  $N_k(n, s) = [x^s](1 + x + \cdots + x^{k-1})^n$.
- `digitSumCount_eq_sum`: inclusion-exclusion formula
  $N_k(n, s) = \sum_{j=0}^{\lfloor s/k \rfloor} (-1)^j \binom{n}{j} \binom{s - jk + n - 1}{n - 1}$.
- `lemma_S_numbers`: both identities directly on `(digitSumSubgraph hn s s).coe.arcCount`.
- `witness_digitSumCounts`: concrete non-vacuity witness for $S_3^{2,2}(2)$ ($6$ edges).

## Source correspondence

Corresponds to Lemma 4.2 of `arXiv:2607.22350v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22350

open Finset Function Polynomial

section DigitSumHelpers

private def equivSnoc (k n : ℕ) : KTuple k (n + 1) ≃ KTuple k n × ZMod k where
  toFun a := (tupleOfFn fun i : Fin n ↦ coord a i.castSucc, coord a (Fin.last n))
  invFun p := tupleOfFn (Fin.snoc (coord p.1) p.2)
  left_inv a := by
    ext i
    simp only [coord_tupleOfFn]
    refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by
    rcases p with ⟨a, x⟩
    ext i <;> simp

private lemma card_ktuple (k n : ℕ) [NeZero k] : Fintype.card (KTuple k n) = k ^ n := by
  rw [Fintype.card_congr (DeBruijnVertex.equivTuple (ZMod k) n)]
  simp [ZMod.card]

private lemma card_filter_ktuple_succ {k n : ℕ} [NeZero k] (P : KTuple k (n + 1) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : KTuple k n × ZMod k ↦ P ((equivSnoc k n).symm p)).card :=
  Finset.card_bij (fun a _ ↦ equivSnoc k n a)
    (fun a ha ↦ by simpa using ha)
    (fun _ _ _ _ h ↦ (equivSnoc k n).injective h)
    (fun p hp ↦ ⟨(equivSnoc k n).symm p, by simpa using hp, Equiv.apply_symm_apply _ _⟩)

private lemma card_filter_prod_snd {α β : Type*} [Fintype α] [Fintype β]
    (Q : α → β → Prop) [DecidableRel Q] :
    (Finset.univ.filter fun p : α × β ↦ Q p.1 p.2).card =
      ∑ x : β, (Finset.univ.filter fun a : α ↦ Q a x).card := by
  classical
  have h : (Finset.univ.filter fun p : α × β ↦ Q p.1 p.2) =
      (Finset.univ : Finset β).biUnion fun x ↦ (Finset.univ.filter fun a : α ↦ Q a x) ×ˢ {x} := by
    ext ⟨a, x⟩; simp
  rw [h, Finset.card_biUnion]
  · simp
  · intro x _ y _ hxy
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_product, Finset.mem_singleton]
    rintro ⟨a, z⟩ ⟨_, rfl⟩ ⟨_, rfl⟩
    exact hxy rfl


private lemma digitSum_equivSnoc_symm {k n : ℕ} (p : KTuple k n × ZMod k) :
    digitSum ((equivSnoc k n).symm p) = digitSum p.1 + p.2.val := by
  rcases p with ⟨a, x⟩
  simp only [digitSum_def, Fin.sum_univ_castSucc, equivSnoc, Equiv.coe_fn_symm_mk, coord_tupleOfFn,
    Fin.snoc_castSucc, Fin.snoc_last]



private lemma weightSubgraph_arcCount_eq_card_filter_aux {k n : ℕ} [NeZero k] (hn : 2 ≤ n)
    (w : KTuple k n → ℚ) (r s : ℚ) :
    (weightSubgraph (k := k) hn w r s).coe.arcCount =
      (Finset.univ.filter fun a : KTuple k n ↦ r ≤ w a ∧ w a ≤ s).card := by
  classical
  let H := weightSubgraph (k := k) hn w r s
  change H.coe.arcCount = _
  rw [Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij (fun (p : H.verts × H.verts) _ ↦ edgeTuple hn p.1.1 p.2.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hp ⊢
    exact (weightSubgraph_adj hn w r s p.1.1 p.2.1 |>.mp hp).2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj] at hp₁ hp₂
    have hdb₁ := (weightSubgraph_adj hn w r s p₁.1.1 p₁.2.1 |>.mp hp₁).1
    have hdb₂ := (weightSubgraph_adj hn w r s p₂.1.1 p₂.2.1 |>.mp hp₂).1
    have hsrc : p₁.1.1 = p₂.1.1 := by
      simpa [tupleSrc_edgeTuple] using congrArg (tupleSrc hn) heq
    have hdst : p₁.2.1 = p₂.2.1 := by
      simpa [tupleDst_edgeTuple hn hdb₁,
        tupleDst_edgeTuple hn hdb₂] using congrArg (tupleDst hn) heq
    exact Prod.ext (Subtype.ext hsrc) (Subtype.ext hdst)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hadj : H.Adj (tupleSrc hn a) (tupleDst hn a) :=
      (weightSubgraph_adj_tupleSrc_tupleDst_iff hn w r s a).mpr ha
    refine ⟨(⟨tupleSrc hn a, H.head_vert hadj⟩, ⟨tupleDst hn a, H.tail_vert hadj⟩), ?_,
      edgeTuple_tupleSrc_tupleDst hn a⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Digraph.Subgraph.coe_adj]
    exact hadj


end DigitSumHelpers

section DigitSumEdgeCount

/-- The number of $k$-ary $n$-tuples whose digit sum equals `s`. -/
def digitSumCount (k n s : ℕ) [NeZero k] : ℕ :=
  (Finset.univ.filter fun a : KTuple k n ↦ digitSum a = s).card

/-- Definitional unfolding of `digitSumCount`. -/
lemma digitSumCount_def (k n s : ℕ) [NeZero k] :
    digitSumCount k n s = (Finset.univ.filter fun a : KTuple k n ↦ digitSum a = s).card := by
  unfold digitSumCount
  rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

private lemma digitSumCount_succ (k n s : ℕ) [NeZero k] :
    digitSumCount k (n + 1) s =
      ∑ i ∈ Finset.range k, if i ≤ s then digitSumCount k n (s - i) else 0 := by
  classical
  rw [digitSumCount_def, card_filter_ktuple_succ]
  simp_rw [digitSum_equivSnoc_symm]
  rw [card_filter_prod_snd (fun (a : KTuple k n) (x : ZMod k) ↦ digitSum a + x.val = s)]
  refine Finset.sum_bij (fun (x : ZMod k) _ ↦ x.val)
    (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
    (fun _ _ _ _ h ↦ ZMod.val_injective k h)
    (fun i hi ↦ ⟨(i : ZMod k), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩)
    fun x _ ↦ ?_
  by_cases hx : x.val ≤ s
  · simp only [hx, ↓reduceIte, digitSumCount_def]
    congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  · simp only [hx, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _; omega

/-- The digit-sum count equals the coefficient of $x^s$ in $(1 + x + \cdots + x^{k-1})^n$. -/
theorem digitSumCount_eq_coeff {k n s : ℕ} [NeZero k] :
    (digitSumCount k n s : ℤ) =
      ((∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ i) ^ n).coeff s := by
  let P : Polynomial ℤ := ∑ i ∈ Finset.range k, Polynomial.X ^ i
  have hP_coeff : ∀ i : ℕ, P.coeff i = if i < k then 1 else 0 := fun i ↦ by
    simp [P, Polynomial.coeff_X_pow]
  induction n generalizing s with
  | zero =>
    have h0 : ∀ a : KTuple k 0, digitSum a = 0 := fun a ↦ by simp [digitSum_def]
    rw [pow_zero, Polynomial.coeff_one]
    cases s with
    | zero => simp [digitSumCount_def, h0]
    | succ s => simp [digitSumCount_def, h0]
  | succ n ih =>
    rw [digitSumCount_succ, Nat.cast_sum]
    change (∑ i ∈ Finset.range k,
        ((if i ≤ s then digitSumCount k n (s - i) else 0 : ℕ) : ℤ)) =
      (P ^ (n + 1)).coeff s
    rw [pow_succ', Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ P.coeff i * (P ^ n).coeff j) s]
    have hsum1 :
        ∑ i ∈ Finset.range (s + 1), P.coeff i * (P ^ n).coeff (s - i) =
          ∑ i ∈ Finset.range (max (s + 1) k),
            if i ≤ s ∧ i < k then (P ^ n).coeff (s - i) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_left _ _))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have his : i ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hP_coeff i]
        by_cases hik : i < k <;> simp [his, hik]
      · intro i _ hi
        have hnot : ¬ i ≤ s := by simp only [Finset.mem_range] at hi; omega
        simp [hnot]
    have hsum2 :
        ∑ i ∈ Finset.range k, ((if i ≤ s then digitSumCount k n (s - i) else 0 : ℕ) : ℤ) =
          ∑ i ∈ Finset.range (max (s + 1) k),
            if i ≤ s ∧ i < k then (P ^ n).coeff (s - i) else 0 := by
      rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i < k := Finset.mem_range.mp hi
        by_cases his : i ≤ s
        · simp [his, hik, ih (s := s - i), P]
        · simp [his]
      · intro i _ hi
        have hnot : ¬ i < k := by simp only [Finset.mem_range] at hi; omega
        simp [hnot]
    rw [hsum2, ← hsum1]

private noncomputable def negBinomPoly (n s : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range (s + 1),
    Polynomial.C (((m + n - 1).choose (n - 1) : ℕ) : ℤ) * Polynomial.X ^ m

private lemma coeff_negBinomPoly (n s d : ℕ) :
    (negBinomPoly n s).coeff d =
      if d ≤ s then (((d + n - 1).choose (n - 1) : ℕ) : ℤ) else 0 := by
  simp only [negBinomPoly, coeff_finset_sum, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

private lemma coeff_mul_congr_le {A B C : Polynomial ℤ} {s : ℕ}
    (h : ∀ d ≤ s, A.coeff d = B.coeff d) :
    ∀ d ≤ s, (C * A).coeff d = (C * B).coeff d := by
  intro d hd
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp2 : p.2 ≤ d := by have := Finset.mem_antidiagonal.mp hp; omega
  rw [h p.2 (le_trans hp2 hd)]

private lemma coeff_one_sub_X_mul_negBinomPoly {n s d : ℕ} (hn : 1 ≤ n) (hd : d ≤ s) :
    ((1 - Polynomial.X) * negBinomPoly (n + 1) s).coeff d = (negBinomPoly n s).coeff d := by
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  cases d with
  | zero =>
    simp [coeff_negBinomPoly, Nat.choose_self]
  | succ d =>
    have hd_le : d ≤ s := by omega
    rw [Polynomial.coeff_X_mul, coeff_negBinomPoly, coeff_negBinomPoly, coeff_negBinomPoly]
    simp only [hd, hd_le, ↓reduceIte, Nat.add_sub_cancel]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : d + 1 + (m + 1 + 1) - 1 = (d + m + 1) + 1 := by omega
    have h2 : d + (m + 1 + 1) - 1 = d + m + 1 := by omega
    have h3 : d + 1 + (m + 1) - 1 = d + m + 1 := by omega
    have h5 : m + 1 - 1 = m := by omega
    rw [h1, h2, h3, h5, Nat.choose_succ_succ]
    push_cast
    ring

private lemma one_sub_X_mul_geomSum (k : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) * (∑ i ∈ Finset.range k, Polynomial.X ^ i) =
      1 - Polynomial.X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma coeff_one_sub_X_pow_mul_negBinomPoly {n s : ℕ} (hn : 1 ≤ n) :
    ∀ d ≤ s, ((1 - Polynomial.X) ^ n * negBinomPoly n s).coeff d = if d = 0 then 1 else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    intro d hd
    have hq1 : negBinomPoly 1 s = ∑ j ∈ Finset.range (s + 1), Polynomial.X ^ j := by
      simp [negBinomPoly]
    have hmul : (1 - Polynomial.X : Polynomial ℤ) * negBinomPoly 1 s =
        1 - Polynomial.X ^ (s + 1) := by
      rw [hq1, one_sub_X_mul_geomSum]
    rw [zero_add, pow_one, hmul, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X_pow]
    have hne : d ≠ s + 1 := by omega
    simp [hne]
  | succ m ih =>
    intro d hd
    rw [pow_succ, mul_assoc, coeff_mul_congr_le
      (fun t ht ↦ coeff_one_sub_X_mul_negBinomPoly (by omega) ht) d hd]
    exact ih d hd

private lemma one_sub_X_pow_pow (k n : ℕ) :
    (1 - Polynomial.X ^ k : Polynomial ℤ) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ (j * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, mul_sub, mul_one, Finset.sum_mul, Finset.sum_range_succ']
    have hsplit :
        ∑ j ∈ Finset.range (n + 1),
          Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ (j * k) *
            Polynomial.X ^ k =
        (∑ j ∈ Finset.range n,
          Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ ((j + 1) * k)) +
          Polynomial.C ((-1 : ℤ) ^ n * (n.choose n : ℤ)) * Polynomial.X ^ ((n + 1) * k) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← pow_add, Nat.succ_mul]
      · rw [mul_assoc, ← pow_add, Nat.succ_mul]
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid :
        (∑ j ∈ Finset.range n,
          Polynomial.C ((-1 : ℤ) ^ (j + 1) * (n.choose (j + 1) : ℤ)) *
            Polynomial.X ^ ((j + 1) * k)) -
        (∑ j ∈ Finset.range n,
          Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ ((j + 1) * k)) =
        ∑ j ∈ Finset.range n,
          Polynomial.C ((-1 : ℤ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℤ)) *
            Polynomial.X ^ ((j + 1) * k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_mul, ← map_sub, Nat.choose_succ_succ]
      congr 2
      push_cast
      rw [pow_succ]
      ring
    have hlast :
        -(Polynomial.C ((-1 : ℤ) ^ n * (n.choose n : ℤ)) * Polynomial.X ^ ((n + 1) * k)) =
          Polynomial.C ((-1 : ℤ) ^ (n + 1) * ((n + 1).choose (n + 1) : ℤ)) *
            Polynomial.X ^ ((n + 1) * k) := by
      rw [Nat.choose_self, Nat.choose_self, ← neg_mul, ← map_neg]
      congr 2
      rw [pow_succ]
      ring
    have hfirst :
        Polynomial.C ((-1 : ℤ) ^ 0 * (n.choose 0 : ℤ)) * Polynomial.X ^ (0 * k) =
          Polynomial.C ((-1 : ℤ) ^ 0 * ((n + 1).choose 0 : ℤ)) * Polynomial.X ^ (0 * k) := by
      simp
    have halg :
        ((∑ j ∈ Finset.range n,
            Polynomial.C ((-1 : ℤ) ^ (j + 1) * (n.choose (j + 1) : ℤ)) *
              Polynomial.X ^ ((j + 1) * k)) +
          Polynomial.C ((-1 : ℤ) ^ 0 * (n.choose 0 : ℤ)) * Polynomial.X ^ (0 * k)) -
        ((∑ j ∈ Finset.range n,
            Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ ((j + 1) * k)) +
          Polynomial.C ((-1 : ℤ) ^ n * (n.choose n : ℤ)) * Polynomial.X ^ ((n + 1) * k)) =
        ((∑ j ∈ Finset.range n,
            Polynomial.C ((-1 : ℤ) ^ (j + 1) * (n.choose (j + 1) : ℤ)) *
              Polynomial.X ^ ((j + 1) * k)) -
          (∑ j ∈ Finset.range n,
            Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ ((j + 1) * k))) +
          Polynomial.C ((-1 : ℤ) ^ 0 * (n.choose 0 : ℤ)) * Polynomial.X ^ (0 * k) +
          -(Polynomial.C ((-1 : ℤ) ^ n * (n.choose n : ℤ)) * Polynomial.X ^ ((n + 1) * k)) := by
      abel
    rw [halg, hmid, hfirst, hlast]

/-- Inclusion-exclusion formula for the number of $k$-ary $n$-tuples with digit sum `s`. -/
theorem digitSumCount_eq_sum {k n s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (digitSumCount k n s : ℤ) =
      ∑ j ∈ Finset.range (s / k + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ) := by
  rw [digitSumCount_eq_coeff]
  let P : Polynomial ℤ := ∑ i ∈ Finset.range k, Polynomial.X ^ i
  let Q : Polynomial ℤ := negBinomPoly n s
  change (P ^ n).coeff s = _
  have h1 : (P ^ n).coeff s = (P ^ n * ((1 - Polynomial.X) ^ n * Q)).coeff s := by
    have hcongr := coeff_mul_congr_le (C := P ^ n)
      (A := (1 - Polynomial.X) ^ n * Q) (B := 1) (s := s) (fun d hd ↦ by
        rw [coeff_one_sub_X_pow_mul_negBinomPoly hn d hd, Polynomial.coeff_one]) s le_rfl
    simpa using hcongr.symm
  have hgeom : (1 - Polynomial.X : Polynomial ℤ) * P = 1 - Polynomial.X ^ k :=
    one_sub_X_mul_geomSum k
  have h2 : P ^ n * ((1 - Polynomial.X) ^ n * Q) = (1 - Polynomial.X ^ k) ^ n * Q := by
    calc P ^ n * ((1 - Polynomial.X) ^ n * Q)
        = ((1 - Polynomial.X) * P) ^ n * Q := by rw [mul_pow]; ring
      _ = (1 - Polynomial.X ^ k) ^ n * Q := by rw [hgeom]
  rw [h1, h2, one_sub_X_pow_pow, Finset.sum_mul, coeff_finset_sum]
  have hterm : ∀ j : ℕ,
      (Polynomial.C ((-1 : ℤ) ^ j * (n.choose j : ℤ)) * Polynomial.X ^ (j * k) * Q).coeff s =
        if j * k ≤ s then
          (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ)
        else 0 := fun j ↦ by
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hjk
    · simp [Q, coeff_negBinomPoly]
    · simp
  simp_rw [hterm]
  have hle_iff : ∀ j : ℕ, j * k ≤ s ↔ j < s / k + 1 := fun j ↦ by
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega : 0 < k)]
  let M := max (n + 1) (s / k + 1)
  have hleft :
      (∑ j ∈ Finset.range (n + 1),
        if j * k ≤ s then
          (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ)
        else 0) =
      ∑ j ∈ Finset.range M,
        if j * k ≤ s then
          (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ)
        else 0 := by
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun j _ hj ↦ ?_
    have hgt : n < j := by simp only [Finset.mem_range] at hj; omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  have hright :
      (∑ j ∈ Finset.range (s / k + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ)) =
      ∑ j ∈ Finset.range M,
        if j * k ≤ s then
          (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ)
        else 0 := by
    rw [← Finset.sum_subset (Finset.range_mono (le_max_right _ _))]
    · refine Finset.sum_congr rfl fun j hj ↦ by
        simp [(hle_iff j).mpr (Finset.mem_range.mp hj)]
    · intro j _ hj
      have hnot : ¬ j * k ≤ s := by
        rw [hle_iff]; exact fun h ↦ hj (Finset.mem_range.mpr h)
      simp [hnot]
  rw [hleft, ← hright]

/-- Both the inclusion-exclusion formula and the generating-function coefficient formula for the
number of arcs in $S_k^{s,s}(n-1)$ ($n \ge 2$; see `digitSumCount_eq_sum` and
`digitSumCount_eq_coeff` for all $n \ge 1$ in the $n$-tuple edge representation). -/
theorem lemma_S_numbers {k n s : ℕ} [NeZero k] (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ((digitSumSubgraph (k := k) (n := n) hn s s).coe.arcCount : ℤ) =
      ∑ j ∈ Finset.range (s / k + 1),
        (-1 : ℤ) ^ j * (n.choose j : ℤ) * ((s - j * k + n - 1).choose (n - 1) : ℤ) ∧
    ((digitSumSubgraph (k := k) (n := n) hn s s).coe.arcCount : ℤ) =
      ((∑ i ∈ Finset.range k, (Polynomial.X : Polynomial ℤ) ^ i) ^ n).coeff s := by
  have harc : (digitSumSubgraph (k := k) (n := n) hn s s).coe.arcCount = digitSumCount k n s := by
    change (weightSubgraph (k := k) hn digitSumQ (s : ℚ) (s : ℚ)).coe.arcCount = _
    rw [weightSubgraph_arcCount_eq_card_filter_aux, digitSumCount_def]
    congr 1; ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, digitSumQ_def, Nat.cast_le]
    omega
  rw [harc]
  exact ⟨digitSumCount_eq_sum hk (by omega), digitSumCount_eq_coeff⟩

end DigitSumEdgeCount

/-- Concrete non-vacuity witness for Lemma 4.2: $S_3^{2,2}(2)$ has
$6$ directed arcs. -/
theorem witness_digitSumCounts :
    ((digitSumSubgraph (k := 3) (n := 3) (by omega) 2 2).coe.arcCount : ℤ) = 6 := by
  rw [(lemma_S_numbers (k := 3) (n := 3) (s := 2) (by omega) (by omega)).1]
  rw [show 2 / 3 + 1 = 1 by decide]
  simp [Nat.choose]

end Papers.arxiv_2607_22350
