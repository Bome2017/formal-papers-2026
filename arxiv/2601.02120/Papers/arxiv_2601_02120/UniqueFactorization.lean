module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pubali Sengupta, Amartya Goswami, Pronay
   Biswas, Sujit Kumar Sardar, "On the Subtractive Ideal Structure of Commutative Semirings",
   arXiv:2601.02120 (v2), https://arxiv.org/abs/2601.02120. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_02120.BasicResults
public import Papers.arxiv_2601_02120.Localization
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Tropical.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Subtractive Ideals in Unique Factorisation Semidomains

Section 6 (`paper.tex:771-870`) of Sengupta, Goswami, Biswas, and Sardar (`arXiv:2601.02120` v2),
over standard Lean axioms:
* Lemma 6.4 (`paper.tex:773-780`): `isKStronglyIrreducible_span_singleton_iff`,
  `isKStronglyIrreducible_span_singleton_iff_of_isLeftSubtractive`,
  `isKStronglyIrreducible_iff_forall_prime_pow_prod_mem`, `_pos`, `_of_isLeftSubtractive`, and
  sharpness witnesses (`TropLex`, `ℤ`).
* Theorem 6.5 (`paper.tex:792-818`):
  `isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem`, `_ufm`, `_ufm_of_isLeftSubtractive`,
  `IsKStronglyIrreducible.isKPrimary_of_principal_isSubtractive`, `_of_isLeftSubtractive`, and
  sharpness witnesses (`TropLex`).
* Corollary 6.6 (`paper.tex:823-843`):
  `isKStronglyIrreducible_iff_isKPrimary_of_span_singleton`, `_isPrincipal`,
  `exists_span_prime_pow_eq_of_isKStronglyIrreducible`, `_of_isLeftSubtractive`, and sharpness
  witness.
* Corollary 6.7(2) (`paper.tex:861-862, 869`):
  `mem_locContractedSet_of_isKStronglyIrreducible_of_principal_isSubtractive`,
  `ufsdLocalizationKStronglyIrreducibleOrderIso`, `_of_isLeftSubtractive`, and sharpness witness.

## Formalization notes

* `v2` adds the subtractive (`Semiring.IsLeftSubtractive S`) hypothesis to Lemma 6.4, Theorem 6.5,
  Corollary 6.6, and the UFSD case of Corollary 6.7(2). The `TropLex`
  (`MinTropical (WithTop (Lex (ℕ × ℕ)))`) examples show that this subtractive hypothesis cannot be
  dropped, while our general statements require only subtractivity of principal ideals.
* Lemma 6.4(1) (`paper.tex:777`): literal distinct primes are insufficient when primes can be
  associated (witnessed by `2` and `-2` for `(4)` in `ℤ` in
  `int_isKStronglyIrreducible_span_four_and_distinct_primes_associated`); the formalized
  characterizations assume pairwise non-associated primes.
-/

public section

namespace Papers.arxiv_2601_02120

open scoped Papers.arxiv_2601_02120

/-! ### Section 6.1: Unconditional Principal Subtractive Ideals in Semidomains and UFSDs -/

section UnconditionalPrincipalUFSD

private theorem span_eq_of_assoc {S : Type*} [CommSemiring S] {a b : S} (h : Associated a b) :
    Ideal.span ({a} : Set S) = Ideal.span ({b} : Set S) :=
  le_antisymm (Ideal.span_singleton_le_span_singleton.mpr h.dvd')
    (Ideal.span_singleton_le_span_singleton.mpr h.dvd)

/-- In a semidomain, if `u * v ≠ 0` and `Ideal.span {u * v}` is subtractive, then
`Ideal.span {u}` is also subtractive. -/
theorem isSubtractive_span_singleton_of_mul_isSubtractive {S : Type*} [CommSemiring S]
    [IsCancelMulZero S] {u v : S} (huv0 : u * v ≠ 0)
    (huv : (Ideal.span ({u * v} : Set S)).IsSubtractive) :
    (Ideal.span ({u} : Set S)).IsSubtractive where
  mem_of_add_mem {x y} hxy hy := by
    rw [Ideal.mem_span_singleton] at hxy hy ⊢; obtain ⟨r, hr⟩ := hxy; obtain ⟨s, hs⟩ := hy
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.mem_of_add_mem_right
      (Ideal.mem_span_singleton.mpr ⟨r, by rw [← add_mul, hr]; ring⟩ :
        x * v + y * v ∈ Ideal.span ({u * v} : Set S))
      (Ideal.mem_span_singleton.mpr ⟨s, by rw [hs]; ring⟩))
    exact ⟨t, mul_right_cancel₀ (right_ne_zero_of_mul huv0) (by rw [ht]; ring)⟩

/-- If `a ≠ 0`, `Ideal.span {a}` is subtractive, and `u ∣ a` in a semidomain, then
`Ideal.span {u}` is subtractive. -/
theorem isSubtractive_span_singleton_of_dvd_isSubtractive {S : Type*} [CommSemiring S]
    [IsCancelMulZero S] {a u : S} (ha : a ≠ 0)
    (ha_sub : (Ideal.span ({a} : Set S)).IsSubtractive) (hua : u ∣ a) :
    (Ideal.span ({u} : Set S)).IsSubtractive := by
  obtain ⟨v, rfl⟩ := hua; exact isSubtractive_span_singleton_of_mul_isSubtractive ha ha_sub

private theorem pow_dvd_left_of_dvd_mul {S : Type*} [CommSemiring S] [IsCancelMulZero S]
    {p : S} (hp : Prime p) {a b : S} (hnb : ¬ p ∣ b) : ∀ {k : ℕ}, p ^ k ∣ a * b → p ^ k ∣ a
  | 0, _ => by rw [pow_zero]; exact one_dvd a
  | k + 1, ⟨c, hc⟩ => by
    obtain ⟨a', rfl⟩ :=
      (hp.dvd_or_dvd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans ⟨c, hc⟩)).resolve_right hnb
    rw [pow_succ']
    exact mul_dvd_mul_left p (pow_dvd_left_of_dvd_mul hp hnb
      ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [← mul_assoc, hc, pow_succ', mul_assoc])⟩)

private theorem pow_dvd_or_pow_dvd {S : Type*} [CommSemiring S] [IsCancelMulZero S]
    {p : S} (hp : Prime p) :
    ∀ {n : ℕ} {x y : S}, (∀ c : S, x ∣ c → y ∣ c → p ^ n ∣ c) → p ^ n ∣ x ∨ p ^ n ∣ y
  | 0, _, _, _ => Or.inl (by simp)
  | n + 1, x, y, h => by
    by_cases hpx : p ∣ x
    · by_cases hpy : p ∣ y
      · obtain ⟨x', rfl⟩ := hpx; obtain ⟨y', rfl⟩ := hpy
        have ih := pow_dvd_or_pow_dvd hp (n := n) (x := x') (y := y') fun c hx hy ↦ by
          obtain ⟨d, hd⟩ := h (p * c) (mul_dvd_mul_left p hx) (mul_dvd_mul_left p hy)
          exact ⟨d, mul_left_cancel₀ hp.ne_zero (by rw [hd, pow_succ', mul_assoc])⟩
        rw [pow_succ']; exact ih.imp (mul_dvd_mul_left p) (mul_dvd_mul_left p)
      · exact Or.inl (pow_dvd_left_of_dvd_mul hp hpy
          (h (x * y) (dvd_mul_right _ _) (dvd_mul_left _ _)))
    · exact Or.inr (pow_dvd_left_of_dvd_mul hp hpx
        (h (y * x) (dvd_mul_left _ _) (dvd_mul_right _ _)))

private theorem span_prime_pow_ne_top {S : Type*} [CommSemiring S] {p : S}
    (hp : Prime p) {n : ℕ} (hn : 1 ≤ n) : Ideal.span ({p ^ n} : Set S) ≠ ⊤ := by
  rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
  exact fun h1 ↦ hp.not_isUnit (isUnit_of_dvd_one
    ((dvd_pow_self p (Nat.ne_zero_of_lt hn)).trans h1))

private theorem span_prime_pow_inf_le {S : Type*} [CommSemiring S] [IsCancelMulZero S]
    {p : S} (hp : Prime p) {n : ℕ} {A B : Ideal S}
    (hAB : A ⊓ B ≤ Ideal.span ({p ^ n} : Set S)) :
    A ≤ Ideal.span ({p ^ n} : Set S) ∨ B ≤ Ideal.span ({p ^ n} : Set S) := by
  by_contra! hnot
  obtain ⟨x, hxA, hx⟩ := Set.not_subset.mp hnot.1; obtain ⟨y, hyB, hy⟩ := Set.not_subset.mp hnot.2
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hx hy
  exact (pow_dvd_or_pow_dvd hp fun c ⟨a, ha⟩ ⟨b, hb⟩ ↦ Ideal.mem_span_singleton.mp
    (hAB ⟨ha ▸ A.mul_mem_right a hxA, hb ▸ B.mul_mem_right b hyB⟩)).elim hx hy

private theorem isRelPrime_pow_finset_prod {S ι : Type*} [CommMonoidWithZero S]
    [UniqueFactorizationMonoid S] {p : S} (hp : Prime p) (n : ℕ) {s : Finset ι} {q : ι → S}
    (m : ι → ℕ) (hq : ∀ i ∈ s, Prime (q i) ∧ ¬ Associated p (q i)) :
    IsRelPrime (p ^ n) (∏ i ∈ s, q i ^ m i) := fun d hdp hds ↦ by
  by_contra hnu
  obtain ⟨r, hri, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (ne_zero_of_dvd_ne_zero (pow_ne_zero n hp.ne_zero) hdp)
  have hr : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hri
  obtain ⟨j, hj, hrj⟩ := hr.exists_mem_finset_dvd (hrd.trans hds)
  exact (hq j hj).2 ((hr.associated_of_dvd hp (hr.dvd_of_dvd_pow (hrd.trans hdp))).symm.trans
    (hr.associated_of_dvd (hq j hj).1 (hr.dvd_of_dvd_pow hrj)))

private theorem prod_finset_subset_count_assoc {S : Type*} [CommMonoidWithZero S]
    [DecidableEq S] [NormalizationMonoid S] [UniqueFactorizationMonoid S] {x : S} (hx : x ≠ 0)
    {P : Finset S} (hsub : (UniqueFactorizationMonoid.normalizedFactors x).toFinset ⊆ P) :
    Associated (∏ p ∈ P, p ^ ((UniqueFactorizationMonoid.normalizedFactors x).count p)) x := by
  set fx := UniqueFactorizationMonoid.normalizedFactors x
  have h : (∏ p ∈ P, p ^ fx.count p) = fx.prod := by
    rw [← Finset.prod_subset hsub fun p _ hp ↦ by
      rw [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hp), pow_zero]]
    conv_rhs => rw [← Multiset.toFinset_sum_count_nsmul_eq fx]
    simp only [Multiset.prod_sum, Multiset.prod_nsmul, Multiset.prod_singleton]
  exact h ▸ UniqueFactorizationMonoid.prod_normalizedFactors hx

private theorem split_factor_of_prime {S : Type*} [CommSemiring S] [UniqueFactorizationMonoid S]
    {a : S} (ha : a ≠ 0) (hna : ¬ IsUnit a) :
    ∃ p v : S, ∃ n : ℕ, 1 ≤ n ∧ Prime p ∧ Associated (p ^ n * v) a ∧ IsRelPrime (p ^ n) v := by
  classical
  let _ : NormalizationMonoid S := Classical.arbitrary _
  let f := UniqueFactorizationMonoid.normalizedFactors a
  obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero
    ((UniqueFactorizationMonoid.normalizedFactors_pos a ha).mpr hna).ne'
  refine ⟨p, ∏ q ∈ f.toFinset.erase p, q ^ f.count q, f.count p, Multiset.count_pos.mpr hp_mem,
    UniqueFactorizationMonoid.prime_of_normalized_factor p hp_mem, ?_,
    isRelPrime_pow_finset_prod (UniqueFactorizationMonoid.prime_of_normalized_factor p hp_mem) _ _
      fun q hq ↦ ?_⟩
  · rw [Finset.mul_prod_erase f.toFinset (fun q ↦ q ^ f.count q)
      (Multiset.mem_toFinset.mpr hp_mem)]
    exact prod_finset_subset_count_assoc ha Finset.Subset.rfl
  · have hqf := Multiset.mem_toFinset.mp (Finset.mem_of_mem_erase hq)
    exact ⟨UniqueFactorizationMonoid.prime_of_normalized_factor q hqf, fun haq ↦
      (Finset.mem_erase.mp hq).1 (haq.symm.eq_of_normalized
        (UniqueFactorizationMonoid.normalize_normalized_factor q hqf)
        (UniqueFactorizationMonoid.normalize_normalized_factor p hp_mem))⟩

private theorem isUnit_right_of_dvd_left {S : Type*} [CommMonoidWithZero S] [IsCancelMulZero S]
    {u v a : S} (huv0 : u * v ≠ 0) (huv_a : Associated (u * v) a) (hau : a ∣ u) : IsUnit v := by
  obtain ⟨w, hw⟩ := huv_a.dvd.trans hau
  have h1 : 1 = v * w :=
    mul_left_cancel₀ (left_ne_zero_of_mul huv0) (by rw [mul_one, ← mul_assoc]; exact hw)
  exact ⟨⟨v, w, h1.symm, mul_comm v w ▸ h1.symm⟩, rfl⟩

/-- Unconditional Lemma 6.4(2) (`paper.tex:778`): in any UFSD `S`, a nonzero
principal subtractive ideal `Ideal.span {a}` is `k`-strongly irreducible if and only if `a` is
associated to `p ^ n` for some prime `p` and `1 ≤ n`. -/
theorem isKStronglyIrreducible_span_singleton_iff {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] {a : S} (ha : a ≠ 0)
    [(Ideal.span ({a} : Set S)).IsSubtractive] :
    IsKStronglyIrreducible (Ideal.span ({a} : Set S)) ↔
      ∃ p : S, ∃ n : ℕ, 1 ≤ n ∧ Prime p ∧ Associated a (p ^ n) := by
  constructor
  · intro hsi; obtain ⟨_, hne, hsi'⟩ := isKStronglyIrreducible_iff.mp hsi
    obtain ⟨p, v, n, hn, hp, huv_a, huv_rel⟩ :=
      split_factor_of_prime ha (fun hu ↦ hne (Ideal.span_singleton_eq_top.mpr hu))
    have hspan_eq := span_eq_of_assoc huv_a
    have huv0 : p ^ n * v ≠ 0 := huv_a.ne_zero_iff.mpr ha
    have huv_sub : (Ideal.span ({p ^ n * v} : Set S)).IsSubtractive := by rwa [hspan_eq]
    have hinf : Ideal.span ({p ^ n} : Set S) ⊓ Ideal.span ({v} : Set S) ≤
        Ideal.span ({a} : Set S) := fun x ⟨hxu, hxv⟩ ↦ by
      simp only [SetLike.mem_coe, Ideal.mem_span_singleton] at hxu hxv
      rw [← hspan_eq, Ideal.mem_span_singleton]; exact huv_rel.mul_dvd hxu hxv
    rcases hsi' (isSubtractive_span_singleton_of_mul_isSubtractive huv0 huv_sub)
        (isSubtractive_span_singleton_of_mul_isSubtractive (mul_comm (p ^ n) v ▸ huv0)
          (mul_comm (p ^ n) v ▸ huv_sub)) hinf with hu_le | hv_le
    · have hv_unit := isUnit_right_of_dvd_left huv0 huv_a
        (Ideal.mem_span_singleton.mp (hu_le (Ideal.subset_span rfl)))
      exact ⟨p, n, hn, hp, huv_a.symm.trans (associated_mul_unit_right (p ^ n) v hv_unit).symm⟩
    · have hu_unit := isUnit_right_of_dvd_left (mul_comm (p ^ n) v ▸ huv0)
        (mul_comm (p ^ n) v ▸ huv_a) (Ideal.mem_span_singleton.mp (hv_le (Ideal.subset_span rfl)))
      exact absurd (isUnit_of_dvd_unit (dvd_pow_self p (Nat.ne_zero_of_lt hn)) hu_unit)
        hp.not_isUnit
  · rintro ⟨p, n, hn, hp, hap⟩
    have hspan := span_eq_of_assoc hap
    have hsub : (Ideal.span ({p ^ n} : Set S)).IsSubtractive := by rw [← hspan]; infer_instance
    rw [hspan]; exact isKStronglyIrreducible_iff.mpr ⟨hsub, span_prime_pow_ne_top hp hn,
      fun _ _ _ _ hAB ↦ span_prime_pow_inf_le hp hAB⟩

/-- Lemma 6.4(2) (`paper.tex:778`): in a subtractive UFSD `S`, a nonzero
principal ideal `Ideal.span {a}` is `k`-strongly irreducible if and only if `a` is associated to
`p ^ n` for some prime `p` and `1 ≤ n`. -/
theorem isKStronglyIrreducible_span_singleton_iff_of_isLeftSubtractive {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    {a : S} (ha : a ≠ 0) :
    IsKStronglyIrreducible (Ideal.span ({a} : Set S)) ↔
      ∃ p : S, ∃ n : ℕ, 1 ≤ n ∧ Prime p ∧ Associated a (p ^ n) :=
  isKStronglyIrreducible_span_singleton_iff ha

/-- Unconditional Corollary 6.6(1) (`paper.tex:827-828`): in any UFSD `S`, a principal ideal
`Ideal.span {a}` is `k`-strongly irreducible if and only if it is `k`-primary. -/
theorem isKStronglyIrreducible_iff_isKPrimary_of_span_singleton {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] (a : S) :
    IsKStronglyIrreducible (Ideal.span ({a} : Set S)) ↔
      IsKPrimary (Ideal.span ({a} : Set S)) := by
  by_cases ha : a = 0
  · subst ha; rw [Ideal.span_singleton_zero]
    rcases subsingleton_or_nontrivial S with _ | _
    · rw [Subsingleton.elim (⊥ : Ideal S) ⊤]
      exact ⟨fun h ↦ ((isKStronglyIrreducible_iff.mp h).2.1 rfl).elim,
        fun h ↦ ((isKPrimary_iff.mp h).2.ne_top rfl).elim⟩
    · have hk : IsKPrime (⊥ : Ideal S) := isKPrime_iff.mpr ⟨inferInstance, ⟨bot_ne_top,
        fun {x y} hxy ↦ by rw [Submodule.mem_bot] at hxy ⊢; exact mul_eq_zero.mp hxy⟩⟩
      exact ⟨fun _ ↦ hk.isKPrimary, fun _ ↦ hk.isKStronglyIrreducible⟩
  · constructor
    · intro hsi
      have : (Ideal.span ({a} : Set S)).IsSubtractive := (isKStronglyIrreducible_iff.mp hsi).1
      obtain ⟨p, n, hn, hp, hap⟩ := (isKStronglyIrreducible_span_singleton_iff ha).mp hsi
      have hspan := span_eq_of_assoc hap
      have hsub : (Ideal.span ({p ^ n} : Set S)).IsSubtractive := by rw [← hspan]; infer_instance
      rw [hspan, isKPrimary_iff, Ideal.isPrimary_iff]
      refine ⟨hsub, span_prime_pow_ne_top hp hn, fun {x y} hxy ↦ ?_⟩
      by_cases hx : x ∈ Ideal.span ({p ^ n} : Set S); · exact Or.inl hx
      right; rw [Ideal.mem_span_singleton] at hx hxy; rw [Ideal.mem_radical_iff]
      exact ⟨n, Ideal.mem_span_singleton.mpr (pow_dvd_pow_of_dvd (by
        by_contra hny; exact hx (pow_dvd_left_of_dvd_mul hp hny hxy)) n)⟩
    · intro hp; obtain ⟨hsub, hprim⟩ := isKPrimary_iff.mp hp
      have : (Ideal.span ({a} : Set S)).IsSubtractive := hsub
      obtain ⟨p, v, n, hn, hprime, huv_a, huv_rel⟩ :=
        split_factor_of_prime ha (fun hu ↦ hprim.ne_top (Ideal.span_singleton_eq_top.mpr hu))
      rcases (Ideal.isPrimary_iff.mp hprim).2
          (Ideal.mem_span_singleton.mpr huv_a.symm.dvd) with hu_mem | hvm
      · have hv_unit := isUnit_right_of_dvd_left
          (huv_a.ne_zero_iff.mpr ha) huv_a (Ideal.mem_span_singleton.mp hu_mem)
        exact (isKStronglyIrreducible_span_singleton_iff ha).mpr ⟨p, n, hn, hprime,
          huv_a.symm.trans (associated_mul_unit_right (p ^ n) v hv_unit).symm⟩
      · obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hvm
        have hpu : p ∣ p ^ n := dvd_pow_self p (Nat.ne_zero_of_lt hn)
        have hpv : p ∣ v ^ m := hpu.trans
          ((dvd_mul_right (p ^ n) v).trans (huv_a.dvd.trans (Ideal.mem_span_singleton.mp hm)))
        exact absurd (huv_rel hpu (hprime.dvd_of_dvd_pow hpv)) hprime.not_isUnit

/-- Principal-ideal variant of unconditional Corollary 6.6(1) (`paper.tex:827-828`). -/
theorem isKStronglyIrreducible_iff_isKPrimary_of_isPrincipal {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] {I : Ideal S} (hI : I.IsPrincipal) :
    IsKStronglyIrreducible I ↔ IsKPrimary I := by
  obtain ⟨a, rfl⟩ := hI; exact isKStronglyIrreducible_iff_isKPrimary_of_span_singleton a

end UnconditionalPrincipalUFSD

/-! ### Section 6.2: Tropical Lex Sharpness Witnesses and `ℤ` Associate Witness -/

section CounterexamplesUFSD

private abbrev MinTropLex := MinTropical (WithTop (Lex (ℕ × ℕ)))
private structure TropLex where val : MinTropLex deriving DecidableEq
private theorem tropLex_ext : ∀ {a b : TropLex}, a.val = b.val → a = b
  | ⟨_⟩, ⟨_⟩, rfl => rfl
private instance : Zero TropLex := ⟨⟨0⟩⟩
private instance : One TropLex := ⟨⟨1⟩⟩
private instance : Add TropLex := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
private instance : Mul TropLex := ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

private instance instCommSemiringTropLex : CommSemiring TropLex where
  add_assoc _ _ _ := tropLex_ext (add_assoc _ _ _); zero_add _ := tropLex_ext (zero_add _)
  add_zero _ := tropLex_ext (add_zero _); nsmul := nsmulRec; npow := npowRec
  add_comm _ _ := tropLex_ext (add_comm _ _); mul_comm _ _ := tropLex_ext (mul_comm _ _)
  left_distrib _ _ _ := tropLex_ext (left_distrib _ _ _)
  right_distrib _ _ _ := tropLex_ext (right_distrib _ _ _)
  zero_mul _ := tropLex_ext (zero_mul _); mul_zero _ := tropLex_ext (mul_zero _)
  mul_assoc _ _ _ := tropLex_ext (mul_assoc _ _ _)
  one_mul _ := tropLex_ext (one_mul _); mul_one _ := tropLex_ext (mul_one _)

private instance instIdemCommSemiringTropLex : IdemCommSemiring TropLex :=
  { __ := IdemSemiring.ofSemiring fun a : TropLex ↦ tropLex_ext (MinTropical.add_self a.val),
    mul_comm := instCommSemiringTropLex.mul_comm }

private def cexEl (m n : ℕ) : TropLex :=
  ⟨MinTropical.trop ((toLex (m, n) : Lex (ℕ × ℕ)) : WithTop (Lex (ℕ × ℕ)))⟩
private def cexP : TropLex := cexEl 1 0
private def cexQ : TropLex := cexEl 0 1

private theorem cexEl_ne_zero (m n : ℕ) : cexEl m n ≠ 0 :=
  fun h ↦ MinTropical.trop_coe_ne_zero _ (congrArg TropLex.val h)
private theorem cexEl_inj {m₁ n₁ m₂ n₂ : ℕ} :
    cexEl m₁ n₁ = cexEl m₂ n₂ ↔ m₁ = m₂ ∧ n₁ = n₂ := by
  simp [cexEl]
private theorem cexEl_zero_zero : cexEl 0 0 = 1 := tropLex_ext (MinTropical.untrop_injective rfl)
private theorem cexEl_mul (m₁ n₁ m₂ n₂ : ℕ) :
    cexEl m₁ n₁ * cexEl m₂ n₂ = cexEl (m₁ + m₂) (n₁ + n₂) :=
  tropLex_ext (MinTropical.untrop_injective rfl)
private theorem cexEl_pow (m n k : ℕ) : cexEl m n ^ k = cexEl (k * m) (k * n) := by
  induction k <;> simp [pow_succ, cexEl_zero_zero, cexEl_mul, Nat.succ_mul, *]
private theorem cexP_pow (k : ℕ) : cexP ^ k = cexEl k 0 := by simp [cexP, cexEl_pow]
private theorem cexQ_pow (k : ℕ) : cexQ ^ k = cexEl 0 k := by simp [cexQ, cexEl_pow]

private theorem eq_zero_or_exists_cexEl (x : TropLex) : x = 0 ∨ ∃ m n : ℕ, x = cexEl m n := by
  cases h : MinTropical.untrop x.val with
  | top => exact Or.inl (tropLex_ext (MinTropical.untrop_injective h))
  | coe g => exact Or.inr ⟨(ofLex g).1, (ofLex g).2,
      tropLex_ext (MinTropical.untrop_injective (by simp [h, cexEl]))⟩

private theorem isUnit_iff_eq_one_tropLex {x : TropLex} : IsUnit x ↔ x = 1 := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h ▸ isUnit_one⟩
  rcases eq_zero_or_exists_cexEl x with rfl | ⟨m, n, rfl⟩
  · exact absurd (cexEl_zero_zero.trans (by rw [← u.mul_inv, hu, zero_mul])) (cexEl_ne_zero 0 0)
  rcases eq_zero_or_exists_cexEl (u⁻¹ : TropLexˣ).1 with hv0 | ⟨a, b, hv⟩
  · exact absurd (cexEl_zero_zero.trans (by rw [← u.mul_inv, hv0, mul_zero])) (cexEl_ne_zero 0 0)
  have h1 : cexEl (m + a) (n + b) = cexEl 0 0 := by
    rw [← cexEl_mul, ← hu, ← hv, Units.mul_inv, cexEl_zero_zero]
  rw [cexEl_inj] at h1; rw [show m = 0 by omega, show n = 0 by omega, cexEl_zero_zero]

private theorem cexEl_dvd_cexEl {m₁ n₁ m₂ n₂ : ℕ} :
    cexEl m₁ n₁ ∣ cexEl m₂ n₂ ↔ m₁ ≤ m₂ ∧ n₁ ≤ n₂ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨hm, hn⟩ ↦ ⟨cexEl (m₂ - m₁) (n₂ - n₁), by
    rw [cexEl_mul, Nat.add_sub_of_le hm, Nat.add_sub_of_le hn]⟩⟩
  rcases eq_zero_or_exists_cexEl c with rfl | ⟨a, b, rfl⟩
  · rw [mul_zero] at hc; exact absurd hc (cexEl_ne_zero m₂ n₂)
  · rw [cexEl_mul, cexEl_inj] at hc; omega

private theorem prime_cexEl_basis {a b : ℕ} (hab : a + b = 1) : Prime (cexEl a b) := by
  refine ⟨cexEl_ne_zero a b, fun hu ↦ ?_, fun x y hxy ↦ ?_⟩
  · have h := isUnit_iff_eq_one_tropLex.mp hu; rw [← cexEl_zero_zero, cexEl_inj] at h; omega
  · rcases eq_zero_or_exists_cexEl x with rfl | ⟨m₁, n₁, rfl⟩; · exact Or.inl (dvd_zero _)
    rcases eq_zero_or_exists_cexEl y with rfl | ⟨m₂, n₂, rfl⟩; · exact Or.inr (dvd_zero _)
    rw [cexEl_mul, cexEl_dvd_cexEl] at hxy
    rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      [refine (show 1 ≤ m₁ ∨ 1 ≤ m₂ by omega).imp (fun h ↦ ?_) (fun h ↦ ?_);
       refine (show 1 ≤ n₁ ∨ 1 ≤ n₂ by omega).imp (fun h ↦ ?_) (fun h ↦ ?_)] <;>
      exact cexEl_dvd_cexEl.mpr (by constructor <;> omega)

private instance instUniqueFactorizationMonoidTropLex : UniqueFactorizationMonoid TropLex := by
  have hcancel : ∀ {a b c : TropLex}, a ≠ 0 → a * b = a * c → b = c := fun {a b c} ha hab ↦ by
    rcases eq_zero_or_exists_cexEl a with rfl | ⟨_, _, rfl⟩; · exact absurd rfl ha
    rcases eq_zero_or_exists_cexEl b with rfl | ⟨_, _, rfl⟩ <;>
      rcases eq_zero_or_exists_cexEl c with rfl | ⟨_, _, rfl⟩
    · rfl
    · rw [mul_zero, cexEl_mul] at hab; exact absurd hab.symm (cexEl_ne_zero _ _)
    · rw [mul_zero, cexEl_mul] at hab; exact absurd hab (cexEl_ne_zero _ _)
    · simp only [cexEl_mul, cexEl_inj] at hab ⊢; omega
  let _ : IsCancelMulZero TropLex :=
    { mul_left_cancel_of_ne_zero := @fun _ ha _ _ hab ↦ hcancel ha hab
      mul_right_cancel_of_ne_zero := @fun b hb a c hab ↦
        hcancel hb (by dsimp only at hab; rwa [mul_comm a b, mul_comm c b] at hab) }
  refine UniqueFactorizationMonoid.of_exists_prime_factors fun a ha ↦ ?_
  rcases eq_zero_or_exists_cexEl a with rfl | ⟨m, n, rfl⟩; · exact absurd rfl ha
  refine ⟨Multiset.replicate m cexP + Multiset.replicate n cexQ, fun b hb ↦ ?_,
    by simp [cexP_pow, cexQ_pow, cexEl_mul]⟩
  rcases Multiset.mem_add.mp hb with h | h <;> rw [Multiset.eq_of_mem_replicate h] <;>
    exact prime_cexEl_basis rfl

private noncomputable instance instGCDMonoidTropLex : GCDMonoid TropLex :=
  UniqueFactorizationMonoid.toGCDMonoid TropLex

private theorem prime_cexP : Prime cexP := prime_cexEl_basis rfl
private theorem prime_cexQ : Prime cexQ := prime_cexEl_basis rfl

private theorem tropLex_le_iff (x y : TropLex) : x ≤ y ↔ y.val ≤ x.val := by
  rw [← add_eq_right_iff_le]
  exact ⟨fun h ↦ min_eq_right_iff.mp (congrArg TropLex.val h),
    fun h ↦ tropLex_ext (min_eq_right h)⟩

private theorem cexEl_le_cexEl_iff {m₁ n₁ m₂ n₂ : ℕ} :
    (cexEl m₁ n₁).val ≤ (cexEl m₂ n₂).val ↔ toLex (m₁, n₁) ≤ toLex (m₂, n₂) := by
  rw [cexEl, cexEl, ← MinTropical.untrop_le_iff]; simp

private def cexI : Ideal TropLex where
  carrier := {x : TropLex | x ≤ cexEl 1 1}
  zero_mem' := show (0 : TropLex) ≤ cexEl 1 1 from bot_le
  add_mem' {a b} ha hb := by change a + b ≤ cexEl 1 1; rw [add_eq_sup]; exact sup_le ha hb
  smul_mem' c x hx := by
    change c * x ≤ cexEl 1 1; refine le_trans ?_ hx
    rcases eq_zero_or_exists_cexEl c with rfl | ⟨m₁, n₁, rfl⟩; · rw [zero_mul]; exact bot_le
    rcases eq_zero_or_exists_cexEl x with rfl | ⟨m₂, n₂, rfl⟩; · rw [mul_zero]
    rw [cexEl_mul, tropLex_le_iff, cexEl_le_cexEl_iff]
    exact Prod.Lex.toLex_mono ⟨Nat.le_add_left m₂ m₁, Nat.le_add_left n₂ n₁⟩

private theorem cexEl_mem_cexI_iff {m n : ℕ} :
    cexEl m n ∈ cexI ↔ toLex (1, 1) ≤ toLex (m, n) := by
  change cexEl m n ≤ cexEl 1 1 ↔ _; exact (tropLex_le_iff _ _).trans cexEl_le_cexEl_iff

private theorem isSubtractive_cexI : cexI.IsSubtractive :=
  isSubtractive_iff_le_mem.mpr fun _ _ hx hyx ↦ show _ ≤ cexEl 1 1 from le_trans hyx hx

private theorem isKStronglyIrreducible_cexI : IsKStronglyIrreducible cexI := by
  refine isKStronglyIrreducible_iff.mpr ⟨isSubtractive_cexI, ?_, fun A B hA hB hAB ↦ ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, ← cexEl_zero_zero, cexEl_mem_cexI_iff]; decide
  · by_cases hAB_le : A ≤ B; · exact Or.inl (inf_eq_left.mpr hAB_le ▸ hAB)
    right; obtain ⟨a, haA, haB⟩ := Set.not_subset.mp hAB_le
    have hBA : B ≤ A := fun b hbB ↦ ((le_total b.val a.val).imp (tropLex_le_iff a b).mpr
      (tropLex_le_iff b a).mpr).elim (fun h ↦ False.elim
        (haB (isSubtractive_iff_le_mem.mp hB hbB h))) (isSubtractive_iff_le_mem.mp hA haA)
    exact inf_eq_right.mpr hBA ▸ hAB

private theorem cexP_not_mem_cexI : cexP ∉ cexI := by
  rw [cexP, cexEl_mem_cexI_iff, Prod.Lex.toLex_le_toLex]; omega
private theorem cexQ_pow_not_mem_cexI (n : ℕ) : cexQ ^ n ∉ cexI := by
  rw [cexQ_pow, cexEl_mem_cexI_iff, Prod.Lex.toLex_le_toLex]; omega
private theorem cexP_mul_cexQ_mem_cexI : cexP * cexQ ∈ cexI := by
  rw [cexP, cexQ, cexEl_mul, add_zero, zero_add, cexEl_mem_cexI_iff]

private theorem isSubtractive_span_cexP_pow (k : ℕ) :
    (Ideal.span ({cexP ^ k} : Set TropLex)).IsSubtractive := by
  rw [isSubtractive_iff_le_mem]; intro x y hx hyx
  rw [Ideal.mem_span_singleton, cexP_pow] at hx ⊢
  rcases eq_zero_or_exists_cexEl y with rfl | ⟨m', n', rfl⟩; · exact dvd_zero _
  rcases eq_zero_or_exists_cexEl x with rfl | ⟨m, n, rfl⟩
  · exact absurd (le_antisymm hyx bot_le) (cexEl_ne_zero m' n')
  rw [cexEl_dvd_cexEl] at hx ⊢
  exact ⟨hx.1.trans (Prod.Lex.monotone_fst _ _
    (cexEl_le_cexEl_iff.mp ((tropLex_le_iff _ _).mp hyx))), Nat.zero_le n'⟩

/-- Sharpness witness for `v2` Lemma 6.4(1) (`paper.tex:773-777`): the
subtractive (`Semiring.IsLeftSubtractive S`) hypothesis added in `v2` cannot be dropped, since
there exist an additively idempotent UFSD `S`, a `k`-strongly irreducible ideal `I`, and pairwise
non-associated primes with `(∏ i, p i ^ n i) ∈ I` yet `p j ^ n j ∉ I` for every `j`. -/
theorem exists_idemCommSemiring_ufsd_isKStronglyIrreducible_prime_pow_prod_mem :
    ∃ (S : Type) (_ : IdemCommSemiring S) (_ : UniqueFactorizationMonoid S) (I : Ideal S),
      IsKStronglyIrreducible I ∧
        ∃ (k : ℕ) (p : Fin k → S) (n : Fin k → ℕ),
          (∀ i, Prime (p i)) ∧ Pairwise (fun i j ↦ ¬ Associated (p i) (p j)) ∧
            (∏ i, p i ^ n i) ∈ I ∧ ∀ j, p j ^ n j ∉ I := by
  have hna : ¬ Associated cexP cexQ := fun h ↦ by
    have hd := h.dvd'; rw [cexQ, cexP, cexEl_dvd_cexEl] at hd; omega
  refine ⟨TropLex, instIdemCommSemiringTropLex, instUniqueFactorizationMonoidTropLex, cexI,
    isKStronglyIrreducible_cexI, 2, fun i ↦ if i = 0 then cexP else cexQ, fun _ ↦ 1,
    fun i ↦ by fin_cases i <;> [exact prime_cexP; exact prime_cexQ],
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | exact hna | exact fun h ↦ hna h.symm,
    by simpa using cexP_mul_cexQ_mem_cexI,
    fun j ↦ by fin_cases j <;> [simpa using cexP_not_mem_cexI;
      simpa using cexQ_pow_not_mem_cexI 1]⟩

/-- Sharpness witness for `v2` Theorem 6.5(1) (`paper.tex:792-795`): the
subtractive (`Semiring.IsLeftSubtractive S`) hypothesis added in `v2` cannot be dropped, since
there exist an additively idempotent UFSD `S` (with `GCDMonoid S`), a `k`-strongly irreducible
ideal `I`, and elements `x, y : S` with `GCDMonoid.lcm x y ∈ I` while `x ∉ I` and `y ∉ I`. -/
theorem exists_idemCommSemiring_ufsd_isKStronglyIrreducible_lcm_mem :
    ∃ (S : Type) (_ : IdemCommSemiring S) (_ : UniqueFactorizationMonoid S) (_ : GCDMonoid S)
      (I : Ideal S) (x y : S),
      IsKStronglyIrreducible I ∧ GCDMonoid.lcm x y ∈ I ∧ x ∉ I ∧ y ∉ I := by
  refine ⟨TropLex, instIdemCommSemiringTropLex, instUniqueFactorizationMonoidTropLex,
    instGCDMonoidTropLex, cexI, cexP, cexQ, isKStronglyIrreducible_cexI, ?_,
    cexP_not_mem_cexI, by simpa using cexQ_pow_not_mem_cexI 1⟩
  rcases eq_zero_or_exists_cexEl (GCDMonoid.lcm cexP cexQ) with h0 | ⟨m, n, hlcm⟩
  · exact h0 ▸ cexI.zero_mem
  · have hp := dvd_lcm_left cexP cexQ; have hq := dvd_lcm_right cexP cexQ
    rw [hlcm, cexP, cexEl_dvd_cexEl] at hp; rw [hlcm, cexQ, cexEl_dvd_cexEl] at hq
    rw [hlcm, cexEl_mem_cexI_iff]; exact Prod.Lex.toLex_mono ⟨hp.1, hq.2⟩

/-- Sharpness witness for `v2` Theorem 6.5(2) (`paper.tex:792-796`): the
subtractive (`Semiring.IsLeftSubtractive S`) hypothesis added in `v2` cannot be dropped, since
there exist an additively idempotent UFSD `S` and a `k`-strongly irreducible ideal `I` of `S`
that is not `k`-primary. -/
theorem exists_idemCommSemiring_ufsd_isKStronglyIrreducible_not_isKPrimary :
    ∃ (S : Type) (_ : IdemCommSemiring S) (_ : UniqueFactorizationMonoid S) (I : Ideal S),
      IsKStronglyIrreducible I ∧ ¬ IsKPrimary I := by
  refine ⟨TropLex, instIdemCommSemiringTropLex, instUniqueFactorizationMonoidTropLex, cexI,
    isKStronglyIrreducible_cexI, fun hp ↦ ?_⟩
  rw [isKPrimary_def] at hp
  obtain ⟨n, hn⟩ := hp.2.2 cexP_mul_cexQ_mem_cexI cexP_not_mem_cexI
  exact cexQ_pow_not_mem_cexI n hn

/-- Sharpness witness for `v2` Corollary 6.6(2) (`paper.tex:823-830`): the subtractive
(`Semiring.IsLeftSubtractive S`) hypothesis added in `v2` cannot be dropped, since there exist an
additively idempotent UFSD `S` and a `k`-strongly irreducible ideal `I` of `S` that cannot be
generated (even after `k`-closure) by any set of prime powers. -/
theorem exists_idemCommSemiring_ufsd_isKStronglyIrreducible_not_span_prime_pow :
    ∃ (S : Type) (_ : IdemCommSemiring S) (_ : UniqueFactorizationMonoid S) (I : Ideal S),
      IsKStronglyIrreducible I ∧
        ∀ A : Set S, (∀ q ∈ A, ∃ p : S, ∃ n : ℕ, Prime p ∧ q = p ^ n) →
          Ideal.span A ≠ I ∧ (Ideal.span A).subtractiveClosure ≠ I := by
  refine ⟨TropLex, instIdemCommSemiringTropLex, instUniqueFactorizationMonoidTropLex, cexI,
    isKStronglyIrreducible_cexI, fun A hA ↦ ?_⟩
  have hnot_sub : ¬ (Ideal.span A).subtractiveClosure = cexI := by
    intro hEq
    have hA_span : A ⊆ (Ideal.span ({cexP ^ 2} : Set TropLex) : Set TropLex) := by
      intro q hq; obtain ⟨π, n, hπ, rfl⟩ := hA q hq
      have hqI : π ^ n ∈ cexI := hEq ▸ Ideal.le_subtractiveClosure (Ideal.subset_span hq)
      rcases eq_zero_or_exists_cexEl π with rfl | ⟨m₁, n₁, hπ_eq⟩; · exact absurd rfl hπ.ne_zero
      have hm : 1 ≤ m₁ := by_contra fun hm0 ↦ by
        rw [show m₁ = 0 by omega] at hπ_eq
        rw [hπ_eq, cexEl_pow, mul_zero, cexEl_mem_cexI_iff, Prod.Lex.toLex_le_toLex] at hqI
        omega
      obtain ⟨c, hc⟩ := cexEl_dvd_cexEl.mpr ⟨hm, Nat.zero_le n₁⟩
      have hc1 := isUnit_iff_eq_one_tropLex.mp
        (((hπ_eq ▸ hπ).irreducible.isUnit_or_isUnit hc).resolve_left prime_cexP.not_isUnit)
      have hπP : π = cexP := hπ_eq.trans (by rw [hc, hc1, mul_one]; rfl)
      rw [hπP, cexP_pow, cexEl_mem_cexI_iff, Prod.Lex.toLex_le_toLex] at hqI
      rw [SetLike.mem_coe, Ideal.mem_span_singleton, hπP, cexP_pow, cexP_pow, cexEl_dvd_cexEl]
      exact ⟨by omega, Nat.zero_le _⟩
    have hpq := Ideal.subtractiveClosure_minimal (Ideal.span_le.mpr hA_span)
      (isSubtractive_span_cexP_pow 2) (hEq ▸ cexP_mul_cexQ_mem_cexI)
    rw [Ideal.mem_span_singleton, cexP_pow, cexP, cexQ, cexEl_mul, cexEl_dvd_cexEl] at hpq; omega
  have := isSubtractive_cexI
  exact ⟨fun hEq ↦ hnot_sub (by rw [hEq, Ideal.subtractiveClosure_eq_self]), hnot_sub⟩

/-- Sharpness witness for `v2` Corollary 6.7(2) (UFSD case, `paper.tex:861-862`):
the subtractive (`Semiring.IsLeftSubtractive S`) hypothesis added in `v2` cannot be dropped, since
there exist an additively idempotent UFSD `S`, a submonoid `T`, and distinct `k`-strongly
irreducible ideals `I₁ ≠ I₂` both disjoint from `T` such that `I₁ ∉ locContractedSet S T` and
`I₁, I₂` extend to the same ideal of `Localization T`. -/
theorem exists_idemCommSemiring_ufsd_isKStronglyIrreducible_disjoint_not_mem_locContractedSet :
    ∃ (S : Type) (_ : IdemCommSemiring S) (_ : UniqueFactorizationMonoid S)
      (T : Submonoid S) (I₁ I₂ : Ideal S),
      IsKStronglyIrreducible I₁ ∧ Disjoint (I₁ : Set S) (T : Set S) ∧
      IsKStronglyIrreducible I₂ ∧ Disjoint (I₂ : Set S) (T : Set S) ∧
      I₁ ≠ I₂ ∧
      I₁ ∉ locContractedSet S T ∧
      I₁.map (algebraMap S (Localization T)) = I₂.map (algebraMap S (Localization T)) := by
  let T : Submonoid TropLex := Submonoid.powers cexQ
  let I₂ : Ideal TropLex := Ideal.span ({cexP} : Set TropLex)
  have hI₂_prime : IsKPrime I₂ := isKPrime_iff.mpr
    ⟨by simpa [I₂] using isSubtractive_span_cexP_pow 1,
      (Ideal.span_singleton_prime (by rw [cexP]; exact cexEl_ne_zero 1 0)).mpr prime_cexP⟩
  have hcancel (K : Ideal (Localization T))
      (h : algebraMap TropLex (Localization T) (cexP * cexQ) ∈ K) :
      algebraMap TropLex (Localization T) cexP ∈ K := by
    obtain ⟨u, hu⟩ := IsLocalization.map_units (M := T) (Localization T)
      ⟨cexQ, Submonoid.mem_powers cexQ⟩
    rw [map_mul] at h
    simpa [mul_assoc, ← hu] using K.mul_mem_right (u⁻¹ : (Localization T)ˣ).1 h
  refine ⟨TropLex, instIdemCommSemiringTropLex, instUniqueFactorizationMonoidTropLex, T, cexI, I₂,
    isKStronglyIrreducible_cexI, Set.disjoint_left.mpr fun _ hx ⟨n, hn⟩ ↦ ?_,
    hI₂_prime.isKStronglyIrreducible, Set.disjoint_left.mpr fun _ hx ⟨n, hn⟩ ↦ ?_,
    fun hEq ↦ cexP_not_mem_cexI (hEq ▸ Ideal.subset_span rfl), fun hC ↦ ?_, le_antisymm ?_ ?_⟩
  · exact cexQ_pow_not_mem_cexI n (by dsimp only at hn; exact hn ▸ hx)
  · dsimp only at hn; rw [← hn, SetLike.mem_coe, Ideal.mem_span_singleton, cexP, cexQ_pow,
      cexEl_dvd_cexEl] at hx; omega
  · obtain ⟨J, _, hJ⟩ := mem_locContractedSet_iff.mp hC
    exact cexP_not_mem_cexI (hJ ▸ mem_kContract_iff.mpr
      (hcancel J (mem_kContract_iff.mp (hJ ▸ cexP_mul_cexQ_mem_cexI))))
  · exact Ideal.map_mono fun x hx ↦ by
      rcases eq_zero_or_exists_cexEl x with rfl | ⟨m, n, rfl⟩; · exact I₂.zero_mem
      rw [cexEl_mem_cexI_iff, Prod.Lex.toLex_le_toLex] at hx
      rw [Ideal.mem_span_singleton, cexP, cexEl_dvd_cexEl]; exact ⟨by omega, Nat.zero_le n⟩
  · rw [Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact hcancel _ (Ideal.mem_map_of_mem _ cexP_mul_cexQ_mem_cexI)

/-- Formalization note on `v2` Lemma 6.4(1) (`paper.tex:777`): `(4)` is
`k`-strongly irreducible in `ℤ`, and `2` and `-2` are literally distinct (though associated)
primes with `2 ^ 1 * (-2) ^ 1 ∈ (4)` yet `2 ∉ (4)` and `-2 ∉ (4)`, showing that pairwise
non-associated primes are required. -/
theorem int_isKStronglyIrreducible_span_four_and_distinct_primes_associated :
    IsKStronglyIrreducible (Ideal.span ({(4 : ℤ)} : Set ℤ)) ∧
      Prime (2 : ℤ) ∧ Prime (-2 : ℤ) ∧ (2 : ℤ) ≠ -2 ∧ Associated (2 : ℤ) (-2) ∧
      (2 : ℤ) ^ 1 * (-2 : ℤ) ^ 1 ∈ Ideal.span ({(4 : ℤ)} : Set ℤ) ∧
      (2 : ℤ) ∉ Ideal.span ({(4 : ℤ)} : Set ℤ) ∧
      (-2 : ℤ) ∉ Ideal.span ({(4 : ℤ)} : Set ℤ) := by
  have h2 : Prime (2 : ℤ) := Int.prime_two
  have hassoc : Associated (2 : ℤ) (-2) := ⟨-1, by decide⟩
  exact ⟨(isKStronglyIrreducible_span_singleton_iff (by decide : (4 : ℤ) ≠ 0)).mpr
      ⟨2, 2, by decide, h2, ⟨1, by decide⟩⟩, h2, hassoc.prime_iff.mp h2, by decide, hassoc,
    Ideal.mem_span_singleton.mpr ⟨-1, by decide⟩,
    by rw [Ideal.mem_span_singleton]; omega, by rw [Ideal.mem_span_singleton]; omega⟩

end CounterexamplesUFSD

/-! ### Section 6.3: UFSD Theorems under Principal Subtractivity and Subtractive UFSDs -/

section RepairedUFSD

/-- Helper for Section 6 (`paper.tex:804-806`): when every principal ideal of `S` is subtractive,
a proper subtractive ideal `I` is `k`-strongly irreducible if and only if
`Ideal.span {a} ⊓ Ideal.span {b} ≤ I` implies `a ∈ I ∨ b ∈ I` for all `a, b : S`. -/
theorem isKStronglyIrreducible_iff_span_singleton_inf {S : Type*} [CommSemiring S]
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ a b : S, Ideal.span ({a} : Set S) ⊓ Ideal.span ({b} : Set S) ≤ I → a ∈ I ∨ b ∈ I := by
  rw [isKStronglyIrreducible_iff]
  refine ⟨fun ⟨_, _, hsi⟩ a b hab ↦ (hsi (hprin a) (hprin b) hab).elim
      (fun ha ↦ Or.inl (ha (Ideal.subset_span rfl)))
      (fun hb ↦ Or.inr (hb (Ideal.subset_span rfl))),
    fun h ↦ ⟨inferInstance, hne, fun A B _ _ hAB ↦ ?_⟩⟩
  by_contra! hnot; obtain ⟨a, haA, haI⟩ := Set.not_subset.mp hnot.1
  obtain ⟨b, hbB, hbI⟩ := Set.not_subset.mp hnot.2
  exact (h a b ((inf_le_inf ((Ideal.span_singleton_le_iff_mem A).mpr haA)
    ((Ideal.span_singleton_le_iff_mem B).mpr hbB)).trans hAB)).elim haI hbI

/-- Theorem 6.5(1) under principal subtractivity (`paper.tex:795`): when every
principal ideal of a GCD semiring `S` is subtractive, a proper subtractive ideal `I` is
`k`-strongly irreducible if and only if `GCDMonoid.lcm x y ∈ I` implies `x ∈ I ∨ y ∈ I` for all
`x, y : S`. -/
theorem isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem {S : Type*} [CommSemiring S]
    [GCDMonoid S] (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔ ∀ x y : S, GCDMonoid.lcm x y ∈ I → x ∈ I ∨ y ∈ I := by
  rw [isKStronglyIrreducible_iff_span_singleton_inf hprin hne]
  refine forall₂_congr fun x y ↦ ?_
  have hinf : Ideal.span ({x} : Set S) ⊓ Ideal.span ({y} : Set S) =
      Ideal.span ({GCDMonoid.lcm x y} : Set S) := by
    ext z; simp only [Submodule.mem_inf, Ideal.mem_span_singleton, lcm_dvd_iff]
  rw [hinf, Ideal.span_singleton_le_iff_mem]

/-- UFSD specialization of Theorem 6.5(1) under principal subtractivity (`paper.tex:795`) using
`UniqueFactorizationMonoid.toGCDMonoid S` when no separate `[GCDMonoid S]`
instance is fixed. -/
theorem isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem_ufm {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ x y : S, @GCDMonoid.lcm S _ (UniqueFactorizationMonoid.toGCDMonoid S) x y ∈ I →
        x ∈ I ∨ y ∈ I := by
  let _ := UniqueFactorizationMonoid.toGCDMonoid S
  exact isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem hprin hne

/-- Theorem 6.5(1) (`paper.tex:795`): in a subtractive UFSD `S`, a proper ideal
`I` is `k`-strongly irreducible if and only if `lcm x y ∈ I` implies `x ∈ I ∨ y ∈ I` for all
`x, y : S`. -/
theorem isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem_ufm_of_isLeftSubtractive {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    {I : Ideal S} (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ x y : S, @GCDMonoid.lcm S _ (UniqueFactorizationMonoid.toGCDMonoid S) x y ∈ I →
        x ∈ I ∨ y ∈ I :=
  isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem_ufm
    (fun a ↦ Semiring.IsLeftSubtractive.isSubtractive (Ideal.span ({a} : Set S))) hne

private theorem ideal_mem_of_dvd {S : Type*} [CommSemiring S] {I : Ideal S} {a b : S}
    (hab : a ∣ b) (ha : a ∈ I) : b ∈ I := by
  obtain ⟨c, rfl⟩ := hab; exact I.mul_mem_right c ha

private theorem finset_prod_pow_prime_mem {S ι : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} (hI : IsKStronglyIrreducible I) (s : Finset ι) (p : ι → S) (n : ι → ℕ)
    (hp : ∀ i ∈ s, Prime (p i))
    (hpw : (s : Set ι).Pairwise fun i j ↦ ¬ Associated (p i) (p j))
    (hprod : (∏ i ∈ s, p i ^ n i) ∈ I) : ∃ j ∈ s, p j ^ n j ∈ I := by
  classical
  obtain ⟨_, hne, hsi⟩ := isKStronglyIrreducible_iff.mp hI
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hprod; exact absurd ((Ideal.eq_top_iff_one I).mpr hprod) hne
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod; rw [Finset.coe_insert, Set.pairwise_insert] at hpw
    have hrel := isRelPrime_pow_finset_prod (hp a (Finset.mem_insert_self a s)) (n a) n
      fun i hi ↦ ⟨hp i (Finset.mem_insert_of_mem hi), (hpw.2 i hi (fun h ↦ ha (h ▸ hi))).1⟩
    have hinf : Ideal.span ({p a ^ n a} : Set S) ⊓ Ideal.span ({∏ i ∈ s, p i ^ n i} : Set S) ≤
        I := fun x ⟨hx1, hx2⟩ ↦ by
      simp only [SetLike.mem_coe, Ideal.mem_span_singleton] at hx1 hx2
      exact ideal_mem_of_dvd (hrel.mul_dvd hx1 hx2) hprod
    rcases hsi (hprin _) (hprin _) hinf with ha_le | hs_le
    · exact ⟨a, Finset.mem_insert_self a s, ha_le (Ideal.subset_span rfl)⟩
    · obtain ⟨j, hj, hjm⟩ := ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)) hpw.1
        (hs_le (Ideal.subset_span rfl))
      exact ⟨j, Finset.mem_insert_of_mem hj, hjm⟩

private theorem exists_prime_pow_pair_decomp {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] {x y : S} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ (P : Finset S) (cx cy : S → ℕ),
      Associated (∏ q ∈ P, q ^ cx q) x ∧ Associated (∏ q ∈ P, q ^ cy q) y ∧
      (∀ q ∈ P, Prime q) ∧ (P : Set S).Pairwise (fun q₁ q₂ ↦ ¬ Associated q₁ q₂) ∧
      (∀ q ∈ P, 1 ≤ max (cx q) (cy q)) := by
  classical
  let _ : NormalizationMonoid S := Classical.arbitrary _
  let fx := UniqueFactorizationMonoid.normalizedFactors x
  let fy := UniqueFactorizationMonoid.normalizedFactors y
  let P := fx.toFinset ∪ fy.toFinset
  have hnorm : ∀ q ∈ P, normalize q = q := fun q hq ↦ by
    rcases Finset.mem_union.mp hq with h | h <;>
      exact UniqueFactorizationMonoid.normalize_normalized_factor q (Multiset.mem_toFinset.mp h)
  refine ⟨P, fx.count, fy.count,
    prod_finset_subset_count_assoc hx Finset.subset_union_left,
    prod_finset_subset_count_assoc hy Finset.subset_union_right, fun q hq ↦ ?_,
    fun _ h₁ _ h₂ hne ha ↦ hne (ha.eq_of_normalized
      (hnorm _ (Finset.mem_coe.mp h₁)) (hnorm _ (Finset.mem_coe.mp h₂))), fun q hq ↦ ?_⟩
  · rcases Finset.mem_union.mp hq with h | h <;>
      exact UniqueFactorizationMonoid.prime_of_normalized_factor q (Multiset.mem_toFinset.mp h)
  · rcases Finset.mem_union.mp hq with h | h
    · exact le_trans (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)) (le_max_left _ _)
    · exact le_trans (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp h)) (le_max_right _ _)

/-- Lemma 6.4(1) under principal subtractivity with positive exponents (`paper.tex:773-777`):
when every principal ideal of a UFSD `S` is subtractive, a proper subtractive
ideal `I` is `k`-strongly irreducible iff for any finite family of pairwise non-associated primes
`p i` and exponents `1 ≤ n i`, `(∏ i, p i ^ n i) ∈ I` implies `p j ^ n j ∈ I` for some `j`. -/
theorem isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_pos {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S]
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ (k : ℕ) (p : Fin k → S) (n : Fin k → ℕ),
        (∀ i, Prime (p i)) → Pairwise (fun i j ↦ ¬ Associated (p i) (p j)) →
        (∀ i, 1 ≤ n i) → (∏ i, p i ^ n i) ∈ I → ∃ j, p j ^ n j ∈ I := by
  constructor
  · intro hI k p n hp hpw _ hprod
    obtain ⟨j, _, hj⟩ := finset_prod_pow_prime_mem hprin hI Finset.univ p n (fun i _ ↦ hp i)
      (fun i _ j _ hij ↦ hpw hij) hprod
    exact ⟨j, hj⟩
  · intro hrhs; let _ := UniqueFactorizationMonoid.toGCDMonoid S
    rw [isKStronglyIrreducible_iff_mem_or_mem_of_lcm_mem hprin hne]; intro x y hlcm
    by_cases hx0 : x = 0; · exact Or.inl (hx0 ▸ I.zero_mem)
    by_cases hy0 : y = 0; · exact Or.inr (hy0 ▸ I.zero_mem)
    obtain ⟨P, cx, cy, hxa, hya, hprime, hpw, hpos⟩ := exists_prime_pow_pair_decomp hx0 hy0
    let e : S → ℕ := fun q ↦ max (cx q) (cy q)
    have hz_mem : (∏ q ∈ P, q ^ e q) ∈ I := ideal_mem_of_dvd (lcm_dvd
      (hxa.symm.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦
        pow_dvd_pow q (le_max_left _ _)))
      (hya.symm.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦
        pow_dvd_pow q (le_max_right _ _)))) hlcm
    let p : Fin P.card → S := fun i ↦ (P.equivFin.symm i : S)
    have heq : (∏ i, p i ^ e (p i)) = ∏ q ∈ P, q ^ e q := by
      rw [← Finset.prod_coe_sort P (fun q : S ↦ q ^ e q)]
      exact Fintype.prod_equiv P.equivFin.symm _ _ fun _ ↦ rfl
    obtain ⟨j, hj⟩ := hrhs P.card p (fun i ↦ e (p i)) (fun i ↦ hprime _ (P.equivFin.symm i).2)
      (fun i j hij ↦ hpw (P.equivFin.symm i).2 (P.equivFin.symm j).2
        (fun h ↦ hij (P.equivFin.symm.injective (Subtype.ext h))))
      (fun i ↦ hpos _ (P.equivFin.symm i).2) (heq.symm ▸ hz_mem)
    have hqP : p j ∈ P := (P.equivFin.symm j).2
    rcases le_total (cx (p j)) (cy (p j)) with hle | hle
    · exact Or.inr (ideal_mem_of_dvd ((Finset.dvd_prod_of_mem _ hqP).trans hya.dvd)
        ((show e (p j) = cy (p j) from max_eq_right hle) ▸ hj))
    · exact Or.inl (ideal_mem_of_dvd ((Finset.dvd_prod_of_mem _ hqP).trans hxa.dvd)
        ((show e (p j) = cx (p j) from max_eq_left hle) ▸ hj))

/-- Lemma 6.4(1) under principal subtractivity (`paper.tex:773-777`): when every
principal ideal of a UFSD `S` is subtractive, a proper subtractive ideal `I` is `k`-strongly
irreducible iff for any finite family of pairwise non-associated primes `p i`,
`(∏ i, p i ^ n i) ∈ I` implies `p j ^ n j ∈ I` for some `j`. -/
theorem isKStronglyIrreducible_iff_forall_prime_pow_prod_mem {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S]
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} [I.IsSubtractive] (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ (k : ℕ) (p : Fin k → S) (n : Fin k → ℕ),
        (∀ i, Prime (p i)) → Pairwise (fun i j ↦ ¬ Associated (p i) (p j)) →
        (∏ i, p i ^ n i) ∈ I → ∃ j, p j ^ n j ∈ I := by
  constructor
  · intro hI k p n hp hpw hprod
    obtain ⟨j, _, hj⟩ := finset_prod_pow_prime_mem hprin hI Finset.univ p n (fun i _ ↦ hp i)
      (fun i _ j _ hij ↦ hpw hij) hprod
    exact ⟨j, hj⟩
  · intro hrhs
    exact (isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_pos hprin hne).mpr
      fun k p n hp hpw _ hprod ↦ hrhs k p n hp hpw hprod

/-- Lemma 6.4(1) (`paper.tex:773-777`): in a subtractive UFSD `S`, a proper
ideal `I` is `k`-strongly irreducible iff for any finite family of pairwise non-associated primes
`p i` and exponents `1 ≤ n i`, `(∏ i, p i ^ n i) ∈ I` implies `p j ^ n j ∈ I` for some `j`. -/
theorem isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_of_isLeftSubtractive {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    {I : Ideal S} (hne : I ≠ ⊤) :
    IsKStronglyIrreducible I ↔
      ∀ (k : ℕ) (p : Fin k → S) (n : Fin k → ℕ),
        (∀ i, Prime (p i)) → Pairwise (fun i j ↦ ¬ Associated (p i) (p j)) →
        (∀ i, 1 ≤ n i) → (∏ i, p i ^ n i) ∈ I → ∃ j, p j ^ n j ∈ I :=
  isKStronglyIrreducible_iff_forall_prime_pow_prod_mem_pos
    (fun a ↦ Semiring.IsLeftSubtractive.isSubtractive (Ideal.span ({a} : Set S))) hne

/-- Theorem 6.5(2) under principal subtractivity (`paper.tex:796`): when every
principal ideal of a UFSD `S` is subtractive, every `k`-strongly irreducible ideal of `S` is
`k`-primary. -/
theorem IsKStronglyIrreducible.isKPrimary_of_principal_isSubtractive {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S]
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} (hI : IsKStronglyIrreducible I) : IsKPrimary I := by
  obtain ⟨hsub, hne, _⟩ := isKStronglyIrreducible_iff.mp hI
  refine isKPrimary_iff.mpr ⟨hsub, ?_⟩; rw [Ideal.isPrimary_iff]; refine ⟨hne, fun {a b} hab ↦ ?_⟩
  by_cases haI : a ∈ I; · exact Or.inl haI
  right; rw [Ideal.mem_radical_iff]
  by_cases hb0 : b = 0; · exact ⟨1, by simp [hb0]⟩
  have ha0 : a ≠ 0 := fun h0 ↦ haI (h0 ▸ I.zero_mem)
  obtain ⟨P, ca, cb, ha_assoc, hb_assoc, hprime, hpw, _⟩ := exists_prime_pow_pair_decomp ha0 hb0
  have hab_assoc : Associated (∏ q ∈ P, q ^ (ca q + cb q)) (a * b) := by
    simpa only [← Finset.prod_mul_distrib, pow_add] using ha_assoc.mul_mul hb_assoc
  obtain ⟨q, hqP, hq_mem⟩ := finset_prod_pow_prime_mem hprin hI P id
    (fun q ↦ ca q + cb q) hprime hpw (ideal_mem_of_dvd hab_assoc.symm.dvd hab)
  by_cases hcb0 : cb q = 0
  · exact absurd (ideal_mem_of_dvd ((Finset.dvd_prod_of_mem _ hqP).trans ha_assoc.dvd)
      (by simpa [hcb0] using hq_mem)) haI
  · let m := ca q + cb q
    exact ⟨m, ideal_mem_of_dvd ((pow_dvd_pow q (Nat.le_mul_of_pos_left m
      (Nat.pos_of_ne_zero hcb0))).trans (pow_mul q (cb q) m ▸ pow_dvd_pow_of_dvd
        ((Finset.dvd_prod_of_mem _ hqP).trans hb_assoc.dvd) m)) hq_mem⟩

/-- Theorem 6.5(2) (`paper.tex:796`): in a subtractive UFSD `S`, every
`k`-strongly irreducible ideal of `S` is `k`-primary. -/
theorem IsKStronglyIrreducible.isKPrimary_of_isLeftSubtractive {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S] {I : Ideal S}
    (hI : IsKStronglyIrreducible I) : IsKPrimary I :=
  hI.isKPrimary_of_principal_isSubtractive
    (fun a ↦ Semiring.IsLeftSubtractive.isSubtractive (Ideal.span ({a} : Set S)))

/-- Corollary 6.6(2) under principal subtractivity (`paper.tex:830`): when every principal ideal
of a UFSD `S` is subtractive, every `k`-strongly irreducible ideal `I` of `S` is generated by a
set of prime powers `p ^ n` (`1 ≤ n`). -/
theorem exists_span_prime_pow_eq_of_isKStronglyIrreducible {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S]
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    {I : Ideal S} (hI : IsKStronglyIrreducible I) :
    ∃ A : Set S, (∀ q ∈ A, ∃ p : S, ∃ n : ℕ, 1 ≤ n ∧ Prime p ∧ q = p ^ n) ∧
      Ideal.span A = I := by
  let A : Set S := {q : S | q ∈ I ∧ ∃ p : S, ∃ n : ℕ, 1 ≤ n ∧ Prime p ∧ q = p ^ n}
  refine ⟨A, fun _ hq ↦ hq.2, le_antisymm (Ideal.span_le.mpr fun _ hq ↦ hq.1) fun x hxI ↦ ?_⟩
  by_cases hx0 : x = 0; · exact hx0 ▸ Submodule.zero_mem _
  obtain ⟨P, cx, _, hx_assoc, _, hprime, hpw, _⟩ := exists_prime_pow_pair_decomp hx0 hx0
  obtain ⟨p, hpP, hp_mem⟩ := finset_prod_pow_prime_mem hprin hI P id cx hprime hpw
    (ideal_mem_of_dvd hx_assoc.symm.dvd hxI)
  have hpA : p ^ cx p ∈ A := ⟨hp_mem, p, cx p, Nat.pos_of_ne_zero fun h0 ↦
    (isKStronglyIrreducible_iff.mp hI).2.1 ((Ideal.eq_top_iff_one I).mpr
      (by simpa [h0] using hp_mem)), hprime p hpP, rfl⟩
  exact ideal_mem_of_dvd ((Finset.dvd_prod_of_mem _ hpP).trans hx_assoc.dvd)
    (Ideal.subset_span hpA)

/-- Corollary 6.6(2) (`paper.tex:830`): in a subtractive UFSD `S`, every `k`-strongly irreducible
ideal `I` of `S` is generated by a set of prime powers `p ^ n` (`1 ≤ n`). -/
theorem exists_span_prime_pow_eq_of_isKStronglyIrreducible_of_isLeftSubtractive {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    {I : Ideal S} (hI : IsKStronglyIrreducible I) :
    ∃ A : Set S, (∀ q ∈ A, ∃ p : S, ∃ n : ℕ, 1 ≤ n ∧ Prime p ∧ q = p ^ n) ∧
      Ideal.span A = I :=
  exists_span_prime_pow_eq_of_isKStronglyIrreducible
    (fun a ↦ Semiring.IsLeftSubtractive.isSubtractive (Ideal.span ({a} : Set S))) hI

/-- Contraction membership for Corollary 6.7(2) under principal subtractivity
(`paper.tex:861-862, 869`): when every principal ideal of a UFSD `S` is
subtractive, every `k`-strongly irreducible ideal `I` of `S` disjoint from `T` belongs to
`locContractedSet S T`. -/
theorem mem_locContractedSet_of_isKStronglyIrreducible_of_principal_isSubtractive {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S]
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    (T : Submonoid S) {I : Ideal S} (hI : IsKStronglyIrreducible I)
    (hdisj : Disjoint (I : Set S) (T : Set S)) :
    I ∈ locContractedSet S T := by
  have : I.IsSubtractive := (isKStronglyIrreducible_iff.mp hI).1
  exact mem_locContractedSet_iff.mpr ⟨I.map (algebraMap S (Localization T)), inferInstance,
    kContract_map_eq_of_isKPrimary_disjoint T (hI.isKPrimary_of_principal_isSubtractive hprin)
      (disjoint_kRadical_iff_disjoint_of_isSubtractive.mpr hdisj)⟩

variable (S) in
/-- Corollary 6.7(2) under principal subtractivity (UFSD case, `paper.tex:861-862, 869`): when
every principal ideal of a UFSD `S` is subtractive, localization at any
submonoid `T` induces an order isomorphism between the `k`-strongly irreducible ideals of
`Localization T` and the `k`-strongly irreducible ideals of `S` disjoint from `T`. -/
def ufsdLocalizationKStronglyIrreducibleOrderIso [CommSemiring S] [UniqueFactorizationMonoid S]
    (T : Submonoid S) (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive) :
    {J : Ideal (Localization T) // IsKStronglyIrreducible J} ≃o
      {I : Ideal S // IsKStronglyIrreducible I ∧ Disjoint (I : Set S) (T : Set S)} :=
  (localizationKStronglyIrreducibleOrderIso S T).trans
    { toFun := fun I ↦ ⟨I.1, I.2.1, I.2.2.2⟩
      invFun := fun I ↦ ⟨I.1, I.2.1,
        mem_locContractedSet_of_isKStronglyIrreducible_of_principal_isSubtractive hprin T
          I.2.1 I.2.2, I.2.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }

@[simp]
theorem ufsdLocalizationKStronglyIrreducibleOrderIso_apply {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] (T : Submonoid S)
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    (J : {J : Ideal (Localization T) // IsKStronglyIrreducible J}) :
    (ufsdLocalizationKStronglyIrreducibleOrderIso S T hprin J).1 =
      kContract (algebraMap S (Localization T)) J.1 :=
  localizationKStronglyIrreducibleOrderIso_apply T J

@[simp]
theorem ufsdLocalizationKStronglyIrreducibleOrderIso_symm_apply {S : Type*} [CommSemiring S]
    [UniqueFactorizationMonoid S] (T : Submonoid S)
    (hprin : ∀ a : S, (Ideal.span ({a} : Set S)).IsSubtractive)
    (I : {I : Ideal S // IsKStronglyIrreducible I ∧ Disjoint (I : Set S) (T : Set S)}) :
    ((ufsdLocalizationKStronglyIrreducibleOrderIso S T hprin).symm I).1 =
      I.1.map (algebraMap S (Localization T)) :=
  localizationKStronglyIrreducibleOrderIso_symm_apply T _

variable (S) in
/-- Corollary 6.7(2) (UFSD case, `paper.tex:861-862, 869`): in a subtractive UFSD
`S`, localization at any submonoid `T` induces an order isomorphism between the `k`-strongly
irreducible ideals of `Localization T` and the `k`-strongly irreducible ideals of `S` disjoint
from `T`. -/
def ufsdLocalizationKStronglyIrreducibleOrderIso_of_isLeftSubtractive [CommSemiring S]
    [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S] (T : Submonoid S) :
    {J : Ideal (Localization T) // IsKStronglyIrreducible J} ≃o
      {I : Ideal S // IsKStronglyIrreducible I ∧ Disjoint (I : Set S) (T : Set S)} :=
  ufsdLocalizationKStronglyIrreducibleOrderIso S T
    (fun a ↦ Semiring.IsLeftSubtractive.isSubtractive (Ideal.span ({a} : Set S)))

@[simp]
theorem ufsdLocalizationKStronglyIrreducibleOrderIso_of_isLeftSubtractive_apply {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    (T : Submonoid S) (J : {J : Ideal (Localization T) // IsKStronglyIrreducible J}) :
    (ufsdLocalizationKStronglyIrreducibleOrderIso_of_isLeftSubtractive S T J).1 =
      kContract (algebraMap S (Localization T)) J.1 :=
  ufsdLocalizationKStronglyIrreducibleOrderIso_apply T _ J

@[simp]
theorem ufsdLocalizationKStronglyIrreducibleOrderIso_of_isLeftSubtractive_symm_apply {S : Type*}
    [CommSemiring S] [UniqueFactorizationMonoid S] [Semiring.IsLeftSubtractive S]
    (T : Submonoid S)
    (I : {I : Ideal S // IsKStronglyIrreducible I ∧ Disjoint (I : Set S) (T : Set S)}) :
    ((ufsdLocalizationKStronglyIrreducibleOrderIso_of_isLeftSubtractive S T).symm I).1 =
      I.1.map (algebraMap S (Localization T)) :=
  ufsdLocalizationKStronglyIrreducibleOrderIso_symm_apply T _ I

end RepairedUFSD

end Papers.arxiv_2601_02120
