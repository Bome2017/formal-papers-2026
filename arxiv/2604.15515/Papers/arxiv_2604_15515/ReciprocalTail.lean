module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2604_15515.SimplexCounting

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# $S$-Smooth Reciprocal Sums, Euler Product, and Tail Recursion

This module formalizes the $S$-smooth reciprocal Euler product, the reciprocal tail $T_S(X)$,
the recursive tail identity (Proposition 4.2, including the one-prime formula), and the upper
bound $T_S(X) = O_S((\log X)^{|S|-1}/X)$ from Section 4 of Nikola Veselinov,
*"Extremal densities for forbidden configurations in $S$-smooth numbers"* (`arXiv:2604.15515v1`).

## Main declarations

- `smoothReciprocalProd`, `smoothReciprocalProd_def`, `smoothReciprocalProd_pos`,
  `smoothReciprocalProd_empty`, `smoothReciprocalProd_insert`: the Euler product
  $\prod_{p \in S} (1 - 1/p)^{-1}$
- `summable_inv_factoredNumbers`, `tsum_inv_factoredNumbers`, `summable_inv_smoothSeq`,
  `tsum_inv_smoothSeq`: summability and evaluation of $\sum_{d \in M(S)} 1/d = \sum_{k \ge 1}
  1/d^{(S)}_k = \prod_{p \in S} (1 - 1/p)^{-1}$
- `reciprocalTail`, `reciprocalTail_def`, `reciprocalTail_nonneg`, `antitone_reciprocalTail`,
  `reciprocalTail_le_smoothReciprocalProd`, `reciprocalTail_empty`,
  `reciprocalTail_eq_tsum_smoothSeq`, `reciprocalTail_smoothSeq`,
  `reciprocalTail_add_finset_sum_smoothSeq`: the reciprocal tail $T_S(X) = \sum_{d \in M(S),\,
  d > X} 1/d$ and its bridges to `smoothSeq S`
- `reciprocalTail_recursion`, `reciprocalTail_singleton`: Proposition 4.2 (`prop:tail-recursion`)
  expressing $T_S(X)$ recursively in terms of $T_{S \setminus \{p_1\}}$ and the exact one-prime
  formula $T_{\{p\}}(X) = p^{-\lfloor \log_p X \rfloor}/(p - 1)$
- `reciprocalTail_isBigO`: asymptotic upper bound $T_S(X) = O_S((\log X)^{|S|-1}/X)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Section 4):
- Section 4 (Euler product for $\sum_{k \ge 1} 1/d^{(S)}_k$): `smoothReciprocalProd`,
  `summable_inv_factoredNumbers`, `tsum_inv_factoredNumbers`, `summable_inv_smoothSeq`,
  `tsum_inv_smoothSeq`
- Section 4 (reciprocal tail $T_S(X)$): `reciprocalTail`, `reciprocalTail_smoothSeq`,
  `reciprocalTail_add_finset_sum_smoothSeq`
- Proposition 4.2: `reciprocalTail_recursion`,
  `reciprocalTail_singleton`
- Upper bound used in Section 4: `reciprocalTail_isBigO`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15515

/-! ### Euler Product of Reciprocals of $S$-Smooth Numbers -/

section EulerProduct

/-- The Euler product $\prod_{p \in S} (1 - 1/p)^{-1}$ giving the sum of reciprocals of all
positive $S$-smooth integers. -/
noncomputable def smoothReciprocalProd (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹

/-- Explicit definition of `smoothReciprocalProd`. -/
theorem smoothReciprocalProd_def (S : Finset ℕ) :
    smoothReciprocalProd S = ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  rfl

/-- For any finite set `S` of primes, `smoothReciprocalProd S` is strictly positive. -/
theorem smoothReciprocalProd_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < smoothReciprocalProd S := by
  rw [smoothReciprocalProd_def]
  refine Finset.prod_pos fun p hp ↦ inv_pos.mpr (sub_pos.mpr ?_)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
  exact inv_lt_one_of_one_lt₀ hp1

/-- On the empty set, `smoothReciprocalProd ∅ = 1`. -/
@[simp]
theorem smoothReciprocalProd_empty : smoothReciprocalProd ∅ = 1 := by
  simp [smoothReciprocalProd_def]

/-- Recurrence for `smoothReciprocalProd` under inserting `p ∉ S`. -/
theorem smoothReciprocalProd_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) :
    smoothReciprocalProd (insert p S) =
      (1 - (p : ℝ)⁻¹)⁻¹ * smoothReciprocalProd S := by
  rw [smoothReciprocalProd_def, smoothReciprocalProd_def, Finset.prod_insert hp]

private lemma mem_factoredNumbers_empty_iff {n : ℕ} :
    n ∈ Nat.factoredNumbers ∅ ↔ n = 1 := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset, Finset.subset_empty,
    Nat.primeFactors_eq_empty]
  exact ⟨fun ⟨h0, h⟩ ↦ h.resolve_left h0, fun h ↦ by subst h; exact ⟨one_ne_zero, Or.inr rfl⟩⟩

private lemma one_mem_factoredNumbers (S : Finset ℕ) : (1 : ℕ) ∈ Nat.factoredNumbers S := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  exact ⟨one_ne_zero, by simp⟩

private lemma pos_of_mem_factoredNumbers {S : Finset ℕ} {n : ℕ}
    (hn : n ∈ Nat.factoredNumbers S) : 0 < n := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hn
  exact Nat.pos_of_ne_zero hn.1

private lemma prime_pow_mul_mem_factoredNumbers {S : Finset ℕ} {p a e : ℕ} (hp : p.Prime)
    (he : e ∈ Nat.factoredNumbers S) :
    p ^ a * e ∈ Nat.factoredNumbers (insert p S) := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at he ⊢
  refine ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) he.1, fun q hq ↦ ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hdvd | hdvd
  · have hpq : p = q := (hp.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow hdvd)
    exact hpq ▸ Finset.mem_insert_self p S
  · exact Finset.mem_insert_of_mem (he.2 (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, he.1⟩))

private lemma ordCompl_mem_factoredNumbers_of_insert {S : Finset ℕ} {p d : ℕ} (hp : p.Prime)
    (hd : d ∈ Nat.factoredNumbers (insert p S)) :
    d / p ^ (d.factorization p) ∈ Nat.factoredNumbers S := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset] at hd ⊢
  have hdvd : p ^ (d.factorization p) ∣ d := Nat.ordProj_dvd d p
  have hmul : p ^ (d.factorization p) * (d / p ^ (d.factorization p)) = d :=
    Nat.mul_div_cancel' hdvd
  have hne : d / p ^ (d.factorization p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hd.1 hmul.symm
  have hnot_dvd : ¬ p ∣ d / p ^ (d.factorization p) := Nat.not_dvd_ordCompl hp hd.1
  refine ⟨hne, fun q hq ↦ ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd_e : q ∣ d / p ^ (d.factorization p) := Nat.dvd_of_mem_primeFactors hq
  have hq_dvd_d : q ∣ d := hmul ▸ dvd_mul_of_dvd_right hq_dvd_e _
  have hq_mem : q ∈ insert p S := hd.2 (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_d, hd.1⟩)
  rcases Finset.mem_insert.mp hq_mem with rfl | hqS
  · exact absurd hq_dvd_e hnot_dvd
  · exact hqS

/-- Canonical factorization bijection `ℕ × M(S) ≃ M(insert p S)` for a prime `p ∉ S`,
sending `(a, e)` to `p ^ a * e`. -/
private noncomputable def factoredNumbersInsertEquiv {S : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpS : p ∉ S) :
    ℕ × Nat.factoredNumbers S ≃ Nat.factoredNumbers (insert p S) where
  toFun x := ⟨p ^ x.1 * x.2.1, prime_pow_mul_mem_factoredNumbers hp x.2.2⟩
  invFun d :=
    ⟨d.1.factorization p,
      ⟨d.1 / p ^ (d.1.factorization p), ordCompl_mem_factoredNumbers_of_insert hp d.2⟩⟩
  left_inv x := by
    rcases x with ⟨a, ⟨e, he⟩⟩
    have he_sub := (Nat.mem_factoredNumbers_iff_primeFactors_subset.mp he)
    have hpe : e.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact fun hp_mem ↦ hpS (he_sub.2 hp_mem)
    have hfac : (p ^ a * e).factorization p = a := by
      rw [Nat.factorization_mul (pow_ne_zero a hp.ne_zero) he_sub.1, Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        hp.factorization_self, mul_one, hpe, add_zero]
    ext
    · exact hfac
    · simp only [hfac, Nat.mul_div_cancel_left e (pow_pos hp.pos a)]
  right_inv d := by
    ext
    exact Nat.mul_div_cancel' (Nat.ordProj_dvd d.1 p)

private lemma summable_and_tsum_inv_factoredNumbers {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    Summable (fun d : Nat.factoredNumbers S ↦ ((d.1 : ℝ))⁻¹) ∧
      (∑' d : Nat.factoredNumbers S, ((d.1 : ℝ))⁻¹) = smoothReciprocalProd S := by
  induction S using Finset.induction_on with
  | empty =>
    let e : Unit ≃ Nat.factoredNumbers ∅ :=
      { toFun := fun _ ↦ ⟨1, one_mem_factoredNumbers ∅⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun d ↦ Subtype.ext (mem_factoredNumbers_empty_iff.mp d.2).symm }
    refine ⟨e.summable_iff.mp Summable.of_finite, ?_⟩
    rw [← e.tsum_eq]
    simp [e, smoothReciprocalProd_empty]
  | @insert p S' hpS' ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨hsumm', htsum'⟩ := ih hS'
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hinv_nonneg : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (zero_le_one.trans hp1.le)
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hgeom_summ : Summable (fun a : ℕ ↦ ((p : ℝ)⁻¹) ^ a) :=
      summable_geometric_of_lt_one hinv_nonneg hinv_lt
    have hgeom_tsum : (∑' a : ℕ, ((p : ℝ)⁻¹) ^ a) = (1 - (p : ℝ)⁻¹)⁻¹ :=
      tsum_geometric_of_lt_one hinv_nonneg hinv_lt
    let e := factoredNumbersInsertEquiv hp hpS'
    have hcomp : (fun x : ℕ × Nat.factoredNumbers S' ↦ (((e x).1 : ℝ))⁻¹) =
        fun x : ℕ × Nat.factoredNumbers S' ↦ ((p : ℝ)⁻¹) ^ x.1 * ((x.2.1 : ℝ))⁻¹ := by
      ext ⟨a, d⟩
      simp only [e, factoredNumbersInsertEquiv, Equiv.coe_fn_mk, Nat.cast_mul, Nat.cast_pow,
        mul_inv, inv_pow]
    have hprod_summ :
        Summable (fun x : ℕ × Nat.factoredNumbers S' ↦
          ((p : ℝ)⁻¹) ^ x.1 * ((x.2.1 : ℝ))⁻¹) :=
      hgeom_summ.mul_of_nonneg hsumm'
        (fun a ↦ pow_nonneg hinv_nonneg a)
        (fun d ↦ inv_nonneg.mpr (Nat.cast_nonneg d.1))
    have hsumm : Summable (fun d : Nat.factoredNumbers (insert p S') ↦ ((d.1 : ℝ))⁻¹) := by
      rw [← e.summable_iff]
      change Summable (fun x : ℕ × Nat.factoredNumbers S' ↦ (((e x).1 : ℝ))⁻¹)
      rwa [hcomp]
    refine ⟨hsumm, ?_⟩
    rw [← e.tsum_eq]
    change (∑' x : ℕ × Nat.factoredNumbers S', (((e x).1 : ℝ))⁻¹) =
      smoothReciprocalProd (insert p S')
    rw [hcomp, hprod_summ.tsum_prod]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, hgeom_tsum, htsum', smoothReciprocalProd_insert hpS']

/-- The reciprocals of all positive $S$-smooth integers are summable. -/
theorem summable_inv_factoredNumbers {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Summable (fun d : Nat.factoredNumbers S ↦ ((d.1 : ℝ))⁻¹) :=
  (summable_and_tsum_inv_factoredNumbers hS).1

/-- Euler product formula $\sum_{d \in M(S)} 1/d = \prod_{p \in S} (1 - 1/p)^{-1}$. -/
theorem tsum_inv_factoredNumbers {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∑' d : Nat.factoredNumbers S, ((d.1 : ℝ))⁻¹) = smoothReciprocalProd S :=
  (summable_and_tsum_inv_factoredNumbers hS).2

/-- Bijection `ℕ ≃ Nat.factoredNumbers S` sending `n` to `smoothSeq S (n + 1)`. -/
private noncomputable def natEquivFactoredNumbers {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    ℕ ≃ Nat.factoredNumbers S where
  toFun n := ⟨smoothSeq S (n + 1), smoothSeq_mem_factoredNumbers hS hS_ne (Nat.succ_pos n)⟩
  invFun d := Nat.count (· ∈ Nat.factoredNumbers S) d.1
  left_inv n := by
    dsimp only
    have hinf : (Set.ofPred fun m ↦ m ∈ Nat.factoredNumbers S).Infinite :=
      infinite_factoredNumbers hS hS_ne
    have hseq : smoothSeq S (n + 1) = Nat.nth (· ∈ Nat.factoredNumbers S) n := by
      rw [smoothSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        Nat.add_sub_cancel]
    rw [hseq, Nat.count_nth_of_infinite hinf]
  right_inv d := by
    ext
    dsimp only
    have hseq : smoothSeq S (Nat.count (· ∈ Nat.factoredNumbers S) d.1 + 1) =
        Nat.nth (· ∈ Nat.factoredNumbers S) (Nat.count (· ∈ Nat.factoredNumbers S) d.1) := by
      rw [smoothSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
        Nat.add_sub_cancel]
    rw [hseq]
    exact Nat.nth_count d.2

private lemma summable_ite_one_le_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (f : ℕ → ℝ) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then f (smoothSeq S k) else 0) ↔
      Summable (fun d : Nat.factoredNumbers S ↦ f d.1) := by
  let e := natEquivFactoredNumbers hS hS_ne
  rw [← summable_nat_add_iff 1, ← e.summable_iff]
  have hfn : (fun n : ℕ ↦ if 1 ≤ n + 1 then f (smoothSeq S (n + 1)) else 0) =
      fun n : ℕ ↦ f (e n).1 := by
    ext n
    simp [e, natEquivFactoredNumbers]
  rw [hfn]
  rfl

private lemma tsum_ite_one_le_eq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (f : ℕ → ℝ) :
    (∑' k : ℕ, if 1 ≤ k then f (smoothSeq S k) else 0) =
      ∑' d : Nat.factoredNumbers S, f d.1 := by
  let e := natEquivFactoredNumbers hS hS_ne
  by_cases hs : Summable (fun d : Nat.factoredNumbers S ↦ f d.1)
  · have hs' := (summable_ite_one_le_iff hS hS_ne f).mpr hs
    rw [hs'.tsum_eq_zero_add]
    have h0 : (if 1 ≤ (0 : ℕ) then f (smoothSeq S 0) else 0) = 0 := by simp
    rw [h0, zero_add, ← e.tsum_eq]
    exact tsum_congr fun n ↦ by simp [e, natEquivFactoredNumbers]
  · have hs' : ¬ Summable (fun k : ℕ ↦ if 1 ≤ k then f (smoothSeq S k) else 0) :=
      fun h ↦ hs ((summable_ite_one_le_iff hS hS_ne f).mp h)
    rw [tsum_eq_zero_of_not_summable hs', tsum_eq_zero_of_not_summable hs]

/-- The reciprocals along the increasing enumeration `smoothSeq S` are summable. -/
theorem summable_inv_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    Summable (fun k : ℕ ↦ if 1 ≤ k then ((smoothSeq S k : ℝ))⁻¹ else 0) :=
  (summable_ite_one_le_iff hS hS_ne (fun n : ℕ ↦ ((n : ℝ))⁻¹)).mpr
    (summable_inv_factoredNumbers hS)

/-- Euler product formula along the increasing enumeration:
$\sum_{k \ge 1} 1/d^{(S)}_k = \prod_{p \in S} (1 - 1/p)^{-1}$. -/
theorem tsum_inv_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    (∑' k : ℕ, if 1 ≤ k then ((smoothSeq S k : ℝ))⁻¹ else 0) = smoothReciprocalProd S := by
  rw [tsum_ite_one_le_eq hS hS_ne (fun n : ℕ ↦ ((n : ℝ))⁻¹), tsum_inv_factoredNumbers hS]

end EulerProduct

/-! ### The Reciprocal Tail $T_S(X)$ and Bridges to `smoothSeq` -/

section ReciprocalTail

/-- The $S$-smooth reciprocal tail
$T_S(X) = \sum_{d \in M(S),\, d > X} \frac{1}{d}$. -/
noncomputable def reciprocalTail (S : Finset ℕ) (X : ℝ) : ℝ :=
  ∑' d : Nat.factoredNumbers S, if X < (d.1 : ℝ) then ((d.1 : ℝ))⁻¹ else 0

/-- Explicit definition of `reciprocalTail`. -/
theorem reciprocalTail_def (S : Finset ℕ) (X : ℝ) :
    reciprocalTail S X =
      ∑' d : Nat.factoredNumbers S, if X < (d.1 : ℝ) then ((d.1 : ℝ))⁻¹ else 0 := by
  rfl

private lemma summable_reciprocalTail_term {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (X : ℝ) :
    Summable (fun d : Nat.factoredNumbers S ↦
      if X < (d.1 : ℝ) then ((d.1 : ℝ))⁻¹ else 0) := by
  refine (summable_inv_factoredNumbers hS).of_nonneg_of_le (fun d ↦ ?_) (fun d ↦ ?_)
  · split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg d.1)
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact inv_nonneg.mpr (Nat.cast_nonneg d.1)

/-- The reciprocal tail `reciprocalTail S X` is nonnegative for all `S` and `X`. -/
theorem reciprocalTail_nonneg (S : Finset ℕ) (X : ℝ) :
    0 ≤ reciprocalTail S X := by
  rw [reciprocalTail_def]
  refine tsum_nonneg fun d ↦ ?_
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg d.1)
  · exact le_rfl

/-- `reciprocalTail S` is antitone (non-increasing) in the threshold `X`. -/
theorem antitone_reciprocalTail {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Antitone (reciprocalTail S) := by
  intro X Y hXY
  rw [reciprocalTail_def, reciprocalTail_def]
  refine (summable_reciprocalTail_term hS Y).tsum_le_tsum (fun d ↦ ?_)
    (summable_reciprocalTail_term hS X)
  split_ifs with hY hX hX
  · exact le_rfl
  · exact absurd (lt_of_le_of_lt hXY hY) hX
  · exact inv_nonneg.mpr (Nat.cast_nonneg d.1)
  · exact le_rfl

/-- The reciprocal tail is bounded above by the full Euler product. -/
theorem reciprocalTail_le_smoothReciprocalProd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (X : ℝ) :
    reciprocalTail S X ≤ smoothReciprocalProd S := by
  rw [reciprocalTail_def, ← tsum_inv_factoredNumbers hS]
  refine (summable_reciprocalTail_term hS X).tsum_le_tsum (fun d ↦ ?_)
    (summable_inv_factoredNumbers hS)
  split_ifs
  · exact le_rfl
  · exact inv_nonneg.mpr (Nat.cast_nonneg d.1)

/-- For `1 ≤ X`, the reciprocal tail over the empty set of primes vanishes:
`reciprocalTail ∅ X = 0`. -/
@[simp]
theorem reciprocalTail_empty {X : ℝ} (hX : 1 ≤ X) :
    reciprocalTail ∅ X = 0 := by
  rw [reciprocalTail_def]
  have h0 : (fun d : Nat.factoredNumbers ∅ ↦
      if X < (d.1 : ℝ) then ((d.1 : ℝ))⁻¹ else 0) = fun _ ↦ 0 := by
    ext d
    have hd1 : d.1 = 1 := mem_factoredNumbers_empty_iff.mp d.2
    rw [hd1, Nat.cast_one, ite_eq_right_iff]
    intro hlt
    linarith
  rw [h0, tsum_zero]

/-- Bridge expressing `reciprocalTail S X` as a series over `smoothSeq S`. -/
theorem reciprocalTail_eq_tsum_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (X : ℝ) :
    reciprocalTail S X =
      ∑' k : ℕ, if 1 ≤ k ∧ X < (smoothSeq S k : ℝ) then ((smoothSeq S k : ℝ))⁻¹ else 0 := by
  rw [reciprocalTail_def,
    ← tsum_ite_one_le_eq hS hS_ne (fun n : ℕ ↦ if X < (n : ℝ) then ((n : ℝ))⁻¹ else 0)]
  congr 1
  ext k
  by_cases hk : 1 ≤ k <;> by_cases hlt : X < (smoothSeq S k : ℝ) <;> simp [hk, hlt]

/-- Evaluating the reciprocal tail at $X = d^{(S)}_N$ gives the tail series
$\sum_{k > N} 1/d^{(S)}_k$. -/
theorem reciprocalTail_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    (N : ℕ) :
    reciprocalTail S (smoothSeq S N) =
      ∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0 := by
  rw [reciprocalTail_eq_tsum_smoothSeq hS hS_ne]
  congr 1
  ext k
  have hiff : (1 ≤ k ∧ (smoothSeq S N : ℝ) < (smoothSeq S k : ℝ)) ↔ N < k := by
    rcases eq_or_ne N 0 with rfl | hN0
    · rw [smoothSeq_zero, Nat.cast_zero]
      refine ⟨fun ⟨hk1, _⟩ ↦ by omega, fun hk ↦ ?_⟩
      have hk1 : 1 ≤ k := by omega
      exact ⟨hk1, by exact_mod_cast smoothSeq_pos hS hS_ne hk1⟩
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      refine ⟨fun ⟨hk1, hlt⟩ ↦ ?_, fun hNk ↦ ?_⟩
      · have hlt_nat : smoothSeq S N < smoothSeq S k := by exact_mod_cast hlt
        exact ((strictMonoOn_smoothSeq hS hS_ne).lt_iff_lt hN1 hk1).mp hlt_nat
      · have hk1 : 1 ≤ k := by omega
        exact ⟨hk1, by exact_mod_cast strictMonoOn_smoothSeq hS hS_ne hN1 hk1 hNk⟩
  exact if_congr hiff rfl rfl

/-- Decomposition of the Euler product into the first `N` reciprocals and the tail beyond `N`:
$\sum_{k=1}^N 1/d^{(S)}_k + \sum_{k > N} 1/d^{(S)}_k = \prod_{p \in S} (1 - 1/p)^{-1}$. -/
theorem reciprocalTail_add_finset_sum_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, ((smoothSeq S k : ℝ))⁻¹) +
        (∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0) =
      smoothReciprocalProd S := by
  have hsumm := summable_inv_smoothSeq hS hS_ne
  have hsplit := hsumm.sum_add_tsum_nat_add (N + 1)
  rw [tsum_inv_smoothSeq hS hS_ne] at hsplit
  have hfin : (∑ k ∈ Finset.range (N + 1), if 1 ≤ k then ((smoothSeq S k : ℝ))⁻¹ else 0) =
      ∑ k ∈ Finset.Icc 1 N, ((smoothSeq S k : ℝ))⁻¹ := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  have htail : (∑' k : ℕ, if 1 ≤ k + (N + 1) then ((smoothSeq S (k + (N + 1)) : ℝ))⁻¹ else 0) =
      ∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0 := by
    have hsumm_tail : Summable (fun k : ℕ ↦ if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0) := by
      refine hsumm.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      · split_ifs
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · exact le_rfl
      · split_ifs with hNk hk1 hk1
        · exact le_rfl
        · omega
        · exact inv_nonneg.mpr (Nat.cast_nonneg _)
        · exact le_rfl
    have hsplit_tail := hsumm_tail.sum_add_tsum_nat_add (N + 1)
    have hzero : (∑ k ∈ Finset.range (N + 1), if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0) =
        0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    rw [hzero, zero_add] at hsplit_tail
    rw [← hsplit_tail]
    congr 1
    ext k
    have h1 : 1 ≤ k + (N + 1) := by omega
    have h2 : N < k + (N + 1) := by omega
    simp [h1, h2]
  rw [hfin, htail] at hsplit
  exact hsplit

end ReciprocalTail

/-! ### Recursive Tail Formula and One-Prime Case -/

section TailRecursion

private lemma prime_pow_le_of_le_floor_logb {p a : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X)
    (ha : a ≤ ⌊Real.logb (p : ℝ) X⌋₊) :
    (p : ℝ) ^ a ≤ X := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlog_nn : 0 ≤ Real.logb (p : ℝ) X := Real.logb_nonneg hp1 hX
  have ha_le : (a : ℝ) ≤ Real.logb (p : ℝ) X :=
    (Nat.cast_le.mpr ha).trans (Nat.floor_le hlog_nn)
  calc
    (p : ℝ) ^ a = (p : ℝ) ^ (a : ℝ) := (Real.rpow_natCast (p : ℝ) a).symm
    _ ≤ (p : ℝ) ^ (Real.logb (p : ℝ) X) := Real.rpow_le_rpow_of_exponent_le hp1.le ha_le
    _ = X := Real.rpow_logb (zero_lt_one.trans hp1) hp1.ne' (zero_lt_one.trans_le hX)

private lemma lt_prime_pow_of_floor_logb_lt {p a : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X)
    (ha : ⌊Real.logb (p : ℝ) X⌋₊ < a) :
    X < (p : ℝ) ^ a := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have ha_gt : Real.logb (p : ℝ) X < (a : ℝ) :=
    lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast ha)
  calc
    X = (p : ℝ) ^ (Real.logb (p : ℝ) X) :=
      (Real.rpow_logb (zero_lt_one.trans hp1) hp1.ne' (zero_lt_one.trans_le hX)).symm
    _ < (p : ℝ) ^ (a : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hp1 ha_gt
    _ = (p : ℝ) ^ a := Real.rpow_natCast (p : ℝ) a

private lemma tsum_inv_prime_pow_shift {p : ℕ} (hp : p.Prime) (A : ℕ) :
    (∑' k : ℕ, ((p : ℝ) ^ (k + (A + 1)))⁻¹) = (p : ℝ) ^ (-(A : ℤ)) / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp1
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hp_sub_ne : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr hp1).ne'
  have hinv_nn : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hrewrite : (fun k : ℕ ↦ ((p : ℝ) ^ (k + (A + 1)))⁻¹) =
      fun k : ℕ ↦ ((p : ℝ) ^ (A + 1))⁻¹ * ((p : ℝ)⁻¹) ^ k := by
    ext k
    rw [pow_add, mul_inv, inv_pow, mul_comm]
  rw [hrewrite, tsum_mul_left, tsum_geometric_of_lt_one hinv_nn hinv_lt, zpow_neg, zpow_natCast]
  field_simp [hp_ne, hp_sub_ne]
  rw [pow_succ']

/-- Recursive formula for the $S$-smooth reciprocal tail: for a prime `p₁ ∈ S`, letting
`S' = S.erase p₁` and `A = ⌊log_{p₁} X⌋`,
$$T_S(X) = \sum_{a=0}^A \frac{1}{p_1^a} T_{S'}\!\left(\frac{X}{p_1^a}\right)
  + \frac{p_1^{-A}}{p_1 - 1} \prod_{q \in S'} \left(1 - \frac{1}{q}\right)^{-1}.$$ -/
theorem reciprocalTail_recursion {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {p₁ : ℕ}
    (hp₁ : p₁ ∈ S) {X : ℝ} (hX : 1 ≤ X) :
    let S' := S.erase p₁
    let A := ⌊Real.logb (p₁ : ℝ) X⌋₊
    reciprocalTail S X =
      (∑ a ∈ Finset.range (A + 1),
        ((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a)) +
      ((p₁ : ℝ) ^ (-(A : ℤ)) / ((p₁ : ℝ) - 1)) * smoothReciprocalProd S' := by
  intro S' A
  have hp₁_prime : p₁.Prime := hS p₁ hp₁
  have hp₁_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁_prime.one_lt
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := zero_lt_one.trans hp₁_gt1
  have hp₁_not_mem : p₁ ∉ S' := Finset.notMem_erase p₁ S
  have hS_eq : insert p₁ S' = S := Finset.insert_erase hp₁
  have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
  let e₀ := factoredNumbersInsertEquiv hp₁_prime hp₁_not_mem
  have hmem₁ : ∀ {n}, n ∈ Nat.factoredNumbers (insert p₁ S') → n ∈ Nat.factoredNumbers S :=
    fun hn ↦ hS_eq ▸ hn
  have hmem₂ : ∀ {n}, n ∈ Nat.factoredNumbers S → n ∈ Nat.factoredNumbers (insert p₁ S') :=
    fun hn ↦ hS_eq.symm ▸ hn
  let eqv : ℕ × Nat.factoredNumbers S' ≃ Nat.factoredNumbers S :=
    { toFun := fun x ↦ ⟨(e₀ x).1, hmem₁ (e₀ x).2⟩
      invFun := fun d ↦ e₀.symm ⟨d.1, hmem₂ d.2⟩
      left_inv := fun x ↦ by
        have h : (⟨(e₀ x).1, hmem₂ (hmem₁ (e₀ x).2)⟩ :
            Nat.factoredNumbers (insert p₁ S')) = e₀ x := Subtype.ext rfl
        dsimp only
        rw [h, e₀.symm_apply_apply]
      right_inv := fun d ↦ Subtype.ext
        (congrArg (fun y : Nat.factoredNumbers (insert p₁ S') ↦ y.1)
          (e₀.apply_symm_apply ⟨d.1, hmem₂ d.2⟩)) }
  let g : ℕ × Nat.factoredNumbers S' → ℝ := fun x ↦
    if X < (p₁ : ℝ) ^ x.1 * (x.2.1 : ℝ) then ((p₁ : ℝ) ^ x.1)⁻¹ * ((x.2.1 : ℝ))⁻¹ else 0
  have hg_eq : (fun x : ℕ × Nat.factoredNumbers S' ↦
      if X < ((eqv x).1 : ℝ) then (((eqv x).1 : ℝ))⁻¹ else 0) = g := by
    ext ⟨a, e⟩
    simp only [eqv, e₀, g, factoredNumbersInsertEquiv, Equiv.coe_fn_mk, Nat.cast_mul,
      Nat.cast_pow, mul_inv]
  have hsumm_g : Summable g := by
    rw [← hg_eq]
    exact eqv.summable_iff.mpr (summable_reciprocalTail_term hS X)
  have htail_eq : reciprocalTail S X = ∑' a : ℕ, ∑' e : Nat.factoredNumbers S', g (a, e) := by
    rw [reciprocalTail_def, ← eqv.tsum_eq]
    change (∑' x : ℕ × Nat.factoredNumbers S',
      if X < ((eqv x).1 : ℝ) then (((eqv x).1 : ℝ))⁻¹ else 0) = _
    rw [hg_eq, hsumm_g.tsum_prod]
  have hterm_eq : ∀ a : ℕ, (∑' e : Nat.factoredNumbers S', g (a, e)) =
      ((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a) := by
    intro a
    have hpow_pos : (0 : ℝ) < (p₁ : ℝ) ^ a := pow_pos hp₁_pos a
    have hterm : (fun e : Nat.factoredNumbers S' ↦ g (a, e)) =
        fun e : Nat.factoredNumbers S' ↦
          ((p₁ : ℝ) ^ a)⁻¹ * (if X / (p₁ : ℝ) ^ a < (e.1 : ℝ) then ((e.1 : ℝ))⁻¹ else 0) := by
      ext e
      have hiff : X < (p₁ : ℝ) ^ a * (e.1 : ℝ) ↔ X / (p₁ : ℝ) ^ a < (e.1 : ℝ) := by
        rw [div_lt_iff₀ hpow_pos, mul_comm]
      simp only [g, hiff, mul_ite, mul_zero]
    rw [hterm, tsum_mul_left, reciprocalTail_def]
  have hsumm_outer : Summable (fun a : ℕ ↦ ∑' e : Nat.factoredNumbers S', g (a, e)) := by
    have hgeom : Summable (fun a : ℕ ↦ ((p₁ : ℝ)⁻¹) ^ a * smoothReciprocalProd S') :=
      (summable_geometric_of_lt_one (inv_nonneg.mpr hp₁_pos.le)
        (inv_lt_one_of_one_lt₀ hp₁_gt1)).mul_right _
    refine hgeom.of_nonneg_of_le (fun a ↦ ?_) (fun a ↦ ?_)
    · rw [hterm_eq]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hp₁_pos.le a)) (reciprocalTail_nonneg _ _)
    · rw [hterm_eq, inv_pow]
      exact mul_le_mul_of_nonneg_left
        (reciprocalTail_le_smoothReciprocalProd hS'_prime _)
        (inv_nonneg.mpr (pow_nonneg hp₁_pos.le a))
  rw [htail_eq, ← hsumm_outer.sum_add_tsum_nat_add (A + 1)]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ hterm_eq a
  · have hterm_ge : ∀ k : ℕ,
        (∑' e : Nat.factoredNumbers S', g (k + (A + 1), e)) =
          ((p₁ : ℝ) ^ (k + (A + 1)))⁻¹ * smoothReciprocalProd S' := by
      intro k
      have hgt : X < (p₁ : ℝ) ^ (k + (A + 1)) :=
        lt_prime_pow_of_floor_logb_lt hp₁_prime hX (by omega)
      have hcond : ∀ e : Nat.factoredNumbers S', X < (p₁ : ℝ) ^ (k + (A + 1)) * (e.1 : ℝ) := by
        intro e
        have he1 : (1 : ℝ) ≤ (e.1 : ℝ) := by
          exact_mod_cast pos_of_mem_factoredNumbers e.2
        calc
          X < (p₁ : ℝ) ^ (k + (A + 1)) := hgt
          _ = (p₁ : ℝ) ^ (k + (A + 1)) * 1 := (mul_one _).symm
          _ ≤ (p₁ : ℝ) ^ (k + (A + 1)) * (e.1 : ℝ) :=
            mul_le_mul_of_nonneg_left he1 (pow_nonneg hp₁_pos.le _)
      have hfn : (fun e : Nat.factoredNumbers S' ↦ g (k + (A + 1), e)) =
          fun e : Nat.factoredNumbers S' ↦
            ((p₁ : ℝ) ^ (k + (A + 1)))⁻¹ * ((e.1 : ℝ))⁻¹ := by
        ext e
        simp only [g, ite_eq_left_iff]
        exact fun h ↦ absurd (hcond e) h
      rw [hfn, tsum_mul_left, tsum_inv_factoredNumbers hS'_prime]
    simp_rw [hterm_ge]
    rw [tsum_mul_right, tsum_inv_prime_pow_shift hp₁_prime A]

/-- Exact one-prime formula for the reciprocal tail: for a single prime `p` and `1 ≤ X`,
$$T_{\{p\}}(X) = \frac{p^{-\lfloor \log_p X \rfloor}}{p - 1}.$$ -/
theorem reciprocalTail_singleton {p : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X) :
    reciprocalTail {p} X =
      (p : ℝ) ^ (-(⌊Real.logb (p : ℝ) X⌋₊ : ℤ)) / ((p : ℝ) - 1) := by
  have hS : ∀ q ∈ ({p} : Finset ℕ), q.Prime := by
    intro q hq
    rw [Finset.mem_singleton.mp hq]
    exact hp
  have hrec := reciprocalTail_recursion hS (Finset.mem_singleton_self p) hX
  simp only [Finset.erase_singleton, smoothReciprocalProd_empty, mul_one] at hrec
  rw [hrec]
  have hsum0 :
      (∑ a ∈ Finset.range (⌊Real.logb (p : ℝ) X⌋₊ + 1),
        ((p : ℝ) ^ a)⁻¹ * reciprocalTail ∅ (X / (p : ℝ) ^ a)) = 0 := by
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have ha_le : a ≤ ⌊Real.logb (p : ℝ) X⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (by exact_mod_cast hp.pos) a
    have hpow_le : (p : ℝ) ^ a ≤ X := prime_pow_le_of_le_floor_logb hp hX ha_le
    have hdiv_ge : 1 ≤ X / (p : ℝ) ^ a := (one_le_div hpow_pos).mpr hpow_le
    rw [reciprocalTail_empty hdiv_ge, mul_zero]
  rw [hsum0, zero_add]

end TailRecursion

/-! ### Asymptotic Upper Bound $T_S(X) = O_S((\log X)^{|S|-1} / X)$ -/

section TailUpperBound

private lemma mul_zpow_neg_floor_logb_le {p : ℕ} (hp : p.Prime) {X : ℝ} (hX : 1 ≤ X) :
    X * (p : ℝ) ^ (-(⌊Real.logb (p : ℝ) X⌋₊ : ℤ)) ≤ (p : ℝ) := by
  set A := ⌊Real.logb (p : ℝ) X⌋₊
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpow_pos : (0 : ℝ) < (p : ℝ) ^ A := pow_pos hp_pos A
  have hX_lt : X < (p : ℝ) ^ (A + 1) :=
    lt_prime_pow_of_floor_logb_lt hp hX (Nat.lt_succ_self A)
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_iff₀ hpow_pos]
  rw [pow_succ'] at hX_lt
  exact hX_lt.le

private lemma exists_reciprocalTail_bound_aux (n : ℕ) :
    ∀ S : Finset ℕ, S.card = n + 1 → (∀ p ∈ S, p.Prime) →
      ∃ C > 0, ∀ X : ℝ, 1 ≤ X →
        X * reciprocalTail S X ≤ C * (Real.log X + 1) ^ n := by
  induction n with
  | zero =>
    intro S hcard hS
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    have hp : p.Prime := hS p (Finset.mem_singleton_self p)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
    refine ⟨(p : ℝ) / ((p : ℝ) - 1), div_pos (zero_lt_one.trans hp1) hp_sub_pos, fun X hX ↦ ?_⟩
    rw [reciprocalTail_singleton hp hX, pow_zero, mul_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_zpow_neg_floor_logb_le hp hX) hp_sub_pos.le
  | succ k ih =>
    intro S hcard hS
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p₁, hp₁⟩ := hS_ne
    have hp₁_prime : p₁.Prime := hS p₁ hp₁
    have hp₁_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp₁_prime.one_lt
    have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := zero_lt_one.trans hp₁_gt1
    have hp₁_sub_pos : (0 : ℝ) < (p₁ : ℝ) - 1 := sub_pos.mpr hp₁_gt1
    have hlogp_pos : 0 < Real.log (p₁ : ℝ) := Real.log_pos hp₁_gt1
    let S' := S.erase p₁
    have hS'_card : S'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hp₁, hcard]
      omega
    have hS'_prime : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_of_mem_erase hq)
    obtain ⟨C', hC'_pos, hC'⟩ := ih S' hS'_card hS'_prime
    let M : ℝ := max (Real.log (p₁ : ℝ))⁻¹ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    let B : ℝ := ((p₁ : ℝ) / ((p₁ : ℝ) - 1)) * smoothReciprocalProd S'
    have hB_pos : 0 < B :=
      mul_pos (div_pos hp₁_pos hp₁_sub_pos) (smoothReciprocalProd_pos hS'_prime)
    refine ⟨M * C' + B, add_pos (mul_pos hM_pos hC'_pos) hB_pos, fun X hX ↦ ?_⟩
    have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
    have hlogX1_ge1 : 1 ≤ Real.log X + 1 := by linarith
    have hrec := reciprocalTail_recursion hS hp₁ hX
    dsimp only at hrec
    set A := ⌊Real.logb (p₁ : ℝ) X⌋₊
    rw [hrec, mul_add, Finset.mul_sum]
    have hsum_le :
        (∑ a ∈ Finset.range (A + 1),
          X * (((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a))) ≤
          M * C' * (Real.log X + 1) ^ (k + 1) := by
      have hterm_le : ∀ a ∈ Finset.range (A + 1),
          X * (((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a)) ≤
            C' * (Real.log X + 1) ^ k := by
        intro a ha
        have ha_le : a ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hpow_pos : (0 : ℝ) < (p₁ : ℝ) ^ a := pow_pos hp₁_pos a
        have hpow_ge1 : (1 : ℝ) ≤ (p₁ : ℝ) ^ a := one_le_pow₀ hp₁_gt1.le
        have hY_ge1 : 1 ≤ X / (p₁ : ℝ) ^ a :=
          (one_le_div hpow_pos).mpr (prime_pow_le_of_le_floor_logb hp₁_prime hX ha_le)
        have hY_leX : X / (p₁ : ℝ) ^ a ≤ X := div_le_self (zero_le_one.trans hX) hpow_ge1
        have hlogY_le : Real.log (X / (p₁ : ℝ) ^ a) + 1 ≤ Real.log X + 1 := by
          linarith [Real.log_le_log (zero_lt_one.trans_le hY_ge1) hY_leX]
        have hlogY_nn : 0 ≤ Real.log (X / (p₁ : ℝ) ^ a) + 1 := by
          linarith [Real.log_nonneg hY_ge1]
        have hrewrite : X * (((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a)) =
            (X / (p₁ : ℝ) ^ a) * reciprocalTail S' (X / (p₁ : ℝ) ^ a) := by
          rw [div_eq_mul_inv, mul_assoc]
        rw [hrewrite]
        exact (hC' (X / (p₁ : ℝ) ^ a) hY_ge1).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogY_nn hlogY_le k) hC'_pos.le)
      have hA_le : ((A + 1 : ℕ) : ℝ) ≤ M * (Real.log X + 1) := by
        have hA_floor : (A : ℝ) ≤ Real.log X / Real.log (p₁ : ℝ) := by
          have h := Nat.floor_le (Real.logb_nonneg hp₁_gt1 hX)
          rwa [Real.logb] at h
        have h1 : (A : ℝ) ≤ M * Real.log X := by
          calc
            (A : ℝ) ≤ (Real.log (p₁ : ℝ))⁻¹ * Real.log X := by
              rwa [div_eq_inv_mul] at hA_floor
            _ ≤ M * Real.log X := mul_le_mul_of_nonneg_right (le_max_left _ _) hlogX_nn
        have h2 : (1 : ℝ) ≤ M * 1 := by
          rw [mul_one]
          exact le_max_right _ _
        push_cast
        linarith
      calc
        (∑ a ∈ Finset.range (A + 1),
            X * (((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a)))
            ≤ ∑ _a ∈ Finset.range (A + 1), (C' * (Real.log X + 1) ^ k) :=
          Finset.sum_le_sum hterm_le
        _ = ((A + 1 : ℕ) : ℝ) * (C' * (Real.log X + 1) ^ k) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (M * (Real.log X + 1)) * (C' * (Real.log X + 1) ^ k) :=
          mul_le_mul_of_nonneg_right hA_le
            (mul_nonneg hC'_pos.le (pow_nonneg (zero_le_one.trans hlogX1_ge1) k))
        _ = M * C' * (Real.log X + 1) ^ (k + 1) := by
          rw [pow_succ']
          ring
    have hrem_le :
        X * (((p₁ : ℝ) ^ (-(A : ℤ)) / ((p₁ : ℝ) - 1)) * smoothReciprocalProd S') ≤
          B * (Real.log X + 1) ^ (k + 1) := by
      have h1 : X * (((p₁ : ℝ) ^ (-(A : ℤ)) / ((p₁ : ℝ) - 1)) * smoothReciprocalProd S') ≤ B := by
        dsimp only [B]
        rw [← mul_assoc, ← mul_div_assoc]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_zpow_neg_floor_logb_le hp₁_prime hX) hp₁_sub_pos.le)
          (smoothReciprocalProd_pos hS'_prime).le
      calc
        X * (((p₁ : ℝ) ^ (-(A : ℤ)) / ((p₁ : ℝ) - 1)) * smoothReciprocalProd S') ≤ B * 1 := by
          simpa using h1
        _ ≤ B * (Real.log X + 1) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ hlogX1_ge1) hB_pos.le
    calc
      (∑ a ∈ Finset.range (A + 1),
          X * (((p₁ : ℝ) ^ a)⁻¹ * reciprocalTail S' (X / (p₁ : ℝ) ^ a))) +
        X * (((p₁ : ℝ) ^ (-(A : ℤ)) / ((p₁ : ℝ) - 1)) * smoothReciprocalProd S')
          ≤ M * C' * (Real.log X + 1) ^ (k + 1) + B * (Real.log X + 1) ^ (k + 1) :=
        add_le_add hsum_le hrem_le
      _ = (M * C' + B) * (Real.log X + 1) ^ (k + 1) := by ring

/-- Upper bound for the $S$-smooth reciprocal tail:
$T_S(X) = O_S((\log X)^{|S|-1} / X)$ as $X \to \infty$. -/
theorem reciprocalTail_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) :
    (fun X : ℝ ↦ reciprocalTail S X) =O[Filter.atTop]
      fun X : ℝ ↦ (Real.log X) ^ (S.card - 1) / X := by
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS_ne.card_pos).symm
  obtain ⟨C, hC_pos, hC⟩ := exists_reciprocalTail_bound_aux (S.card - 1) S hcard hS
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * (2 : ℝ) ^ (S.card - 1), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with X hX
  have hX1 : 1 ≤ X := (Real.one_le_exp zero_le_one).trans hX
  have hX_pos : 0 < X := zero_lt_one.trans_le hX1
  have hlog_ge1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hX
  have hlog_nn : 0 ≤ Real.log X := zero_le_one.trans hlog_ge1
  have hadd_le : Real.log X + 1 ≤ 2 * Real.log X := by linarith
  have htail_le : reciprocalTail S X ≤
      (C * (2 : ℝ) ^ (S.card - 1)) * ((Real.log X) ^ (S.card - 1) / X) := by
    have h1 := hC X hX1
    have hpow : (Real.log X + 1) ^ (S.card - 1) ≤
        (2 : ℝ) ^ (S.card - 1) * (Real.log X) ^ (S.card - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hadd_le (S.card - 1)
    have h2 : X * reciprocalTail S X ≤
        (C * (2 : ℝ) ^ (S.card - 1)) * (Real.log X) ^ (S.card - 1) := by
      calc
        X * reciprocalTail S X ≤ C * (Real.log X + 1) ^ (S.card - 1) := h1
        _ ≤ C * ((2 : ℝ) ^ (S.card - 1) * (Real.log X) ^ (S.card - 1)) :=
          mul_le_mul_of_nonneg_left hpow hC_pos.le
        _ = (C * (2 : ℝ) ^ (S.card - 1)) * (Real.log X) ^ (S.card - 1) := by ring
    rw [mul_div_assoc', le_div_iff₀ hX_pos, mul_comm (reciprocalTail S X) X]
    exact h2
  rw [Real.norm_of_nonneg (reciprocalTail_nonneg S X),
    Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn _) hX_pos.le)]
  exact htail_le

end TailUpperBound

end Papers.arxiv_2604_15515
