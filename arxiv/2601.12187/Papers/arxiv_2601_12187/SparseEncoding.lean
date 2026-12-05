module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Nat.Factorization.Defs
public import Papers.arxiv_2601_12187.Defs

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Prefix-Monotone Encodings and Very Sparse Powers of 4

This module provides the combinatorial encodings and sparse finite-sums uniqueness results needed
for the characterization of Ramsey-limit and IP-limit point sets under standard Lean axioms:

1. **Prefix-monotone encodings**: explicit bijections `natEquivListNat : ℕ ≃ List ℕ` and
   `infSetEquivListNat : D ≃ List ℕ` (for infinite `D ⊆ ℕ`) whose inverses preserve the
   list-prefix order `<+:`.
2. **Very sparse set of powers of `4`**: the infinite set `fourPowSet` of powers of `4`, base-`4`
   digit extraction, unique `fourPowSupport` representations of elements of `fourPowSet.finiteSums`,
   and the disjointness obstruction for sums with intersecting supports.

## Main declarations

- `Papers.arxiv_2601_12187.encodeListNat`, `Papers.arxiv_2601_12187.decodeListNat`,
  `Papers.arxiv_2601_12187.natEquivListNat`,
  `Papers.arxiv_2601_12187.natEquivListNat_symm_mono_prefix`,
  `Papers.arxiv_2601_12187.natEquivListNat_symm_strictMono_prefix`
- `Papers.arxiv_2601_12187.infSetEquivListNat`,
  `Papers.arxiv_2601_12187.infSetEquivListNat_symm_mono_prefix`,
  `Papers.arxiv_2601_12187.infSetEquivListNat_symm_strictMono_prefix`
- `Papers.arxiv_2601_12187.fourPowSet`, `Papers.arxiv_2601_12187.fourPowSet_infinite`,
  `Papers.arxiv_2601_12187.zero_notMem_fourPowSet`, `Papers.arxiv_2601_12187.fourPowSupport`,
  `Papers.arxiv_2601_12187.fourPowSupport_spec`,
  `Papers.arxiv_2601_12187.eq_fourPowSupport_of_sum_eq`,
  `Papers.arxiv_2601_12187.fourPowSupport_union_of_disjoint`,
  `Papers.arxiv_2601_12187.add_sum_notMem_finiteSums_fourPowSet_of_inter_nonempty`,
  `Papers.arxiv_2601_12187.disjoint_fourPowSupport_of_add_mem`

## Source correspondence

-  (encoding `f : ω → ω^{<ω}`):
  `Papers.arxiv_2601_12187.natEquivListNat`,
  `Papers.arxiv_2601_12187.natEquivListNat_symm_mono_prefix`,
  `Papers.arxiv_2601_12187.natEquivListNat_symm_strictMono_prefix`
-  (very sparse set `D` and encoding `f : D → ω^{<ω}`):
  `Papers.arxiv_2601_12187.infSetEquivListNat`,
  `Papers.arxiv_2601_12187.infSetEquivListNat_symm_mono_prefix`,
  `Papers.arxiv_2601_12187.infSetEquivListNat_symm_strictMono_prefix`,
  `Papers.arxiv_2601_12187.fourPowSet`, `Papers.arxiv_2601_12187.fourPowSupport`,
  `Papers.arxiv_2601_12187.fourPowSupport_spec`,
  `Papers.arxiv_2601_12187.eq_fourPowSupport_of_sum_eq`,
  `Papers.arxiv_2601_12187.fourPowSupport_union_of_disjoint`,
  `Papers.arxiv_2601_12187.add_sum_notMem_finiteSums_fourPowSet_of_inter_nonempty`,
  `Papers.arxiv_2601_12187.disjoint_fourPowSupport_of_add_mem`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

/-! ### Prefix-monotone bijections `ℕ ≃ List ℕ` and `D ≃ List ℕ` -/

section PrefixEquiv

/-- Explicit prefix-monotone encoding `List ℕ → ℕ`, sending `[] ↦ 0` and
`a :: s ↦ 2 ^ a * (2 * encodeListNat s + 1)`. -/
def encodeListNat : List ℕ → ℕ
  | [] => 0
  | a :: s => 2 ^ a * (2 * encodeListNat s + 1)

lemma encodeListNat_def :
    encodeListNat = fun s ↦ match s with
      | [] => 0 | a :: s => 2 ^ a * (2 * encodeListNat s + 1) := by
  funext s; cases s <;> rfl

@[simp, grind =] lemma encodeListNat_nil : encodeListNat [] = 0 := by rfl

@[simp, grind =] lemma encodeListNat_cons (a : ℕ) (s : List ℕ) :
    encodeListNat (a :: s) = 2 ^ a * (2 * encodeListNat s + 1) := by rfl

lemma encodeListNat_pos_of_ne_nil {s : List ℕ} (hs : s ≠ []) : 0 < encodeListNat s := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a s => exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

private lemma decodeListNat_term {n : ℕ} (hn : n ≠ 0) :
    (n / 2 ^ (n.factorization 2)) / 2 < n := by
  have hq_pos : 0 < n / 2 ^ (n.factorization 2) :=
    Nat.div_pos (Nat.ordProj_le 2 hn) (Nat.ordProj_pos n 2)
  exact (Nat.div_lt_self hq_pos Nat.one_lt_two).trans_le (Nat.div_le_self n _)

/-- Explicit inverse `ℕ → List ℕ` to `encodeListNat`, defined by well-founded recursion on `n > 0`
using the `2`-adic valuation `n.factorization 2`. -/
def decodeListNat : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    (n + 1).factorization 2 :: decodeListNat (((n + 1) / 2 ^ ((n + 1).factorization 2)) / 2)
termination_by n => n
decreasing_by exact decodeListNat_term (Nat.succ_ne_zero n)

@[simp, grind =] lemma decodeListNat_zero : decodeListNat 0 = [] := by simp [decodeListNat]

lemma decodeListNat_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    decodeListNat n =
      n.factorization 2 :: decodeListNat ((n / 2 ^ (n.factorization 2)) / 2) := by
  rcases Nat.exists_eq_succ_of_ne_zero hn with ⟨k, rfl⟩; rw [decodeListNat.eq_2]

/-- `encodeListNat` is a left inverse to `decodeListNat`. -/
lemma encodeListNat_decodeListNat (n : ℕ) : encodeListNat (decodeListNat n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [decodeListNat_of_ne_zero hn, encodeListNat_cons]
      have hm_lt : (n / 2 ^ (n.factorization 2)) / 2 < n := decodeListNat_term hn
      rw [ih _ hm_lt]
      have hndvd : ¬ 2 ∣ (n / 2 ^ (n.factorization 2)) :=
        Nat.not_dvd_ordCompl Nat.prime_two hn
      have hodd : 2 * ((n / 2 ^ (n.factorization 2)) / 2) + 1 =
          n / 2 ^ (n.factorization 2) := by omega
      rw [hodd]
      exact Nat.ordProj_mul_ordCompl_eq_self n 2

/-- `decodeListNat` is a left inverse to `encodeListNat`. -/
lemma decodeListNat_encodeListNat (s : List ℕ) : decodeListNat (encodeListNat s) = s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hpos : encodeListNat (a :: s) ≠ 0 :=
      (encodeListNat_pos_of_ne_nil (List.cons_ne_nil a s)).ne'
    rw [decodeListNat_of_ne_zero hpos, encodeListNat_cons]
    have hodd_ndvd : ¬ 2 ∣ (2 * encodeListNat s + 1) := by omega
    have hodd_ne : 2 * encodeListNat s + 1 ≠ 0 := Nat.succ_ne_zero _
    have hpow_ne : 2 ^ a ≠ 0 := pow_ne_zero a (by decide)
    have hfact : (2 ^ a * (2 * encodeListNat s + 1)).factorization 2 = a := by
      rw [Nat.factorization_mul hpow_ne hodd_ne, Finsupp.add_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hodd_ndvd, add_zero]
    rw [hfact, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
    have hdiv2 : (2 * encodeListNat s + 1) / 2 = encodeListNat s := by omega
    rw [hdiv2, ih]

/-- Bijection `ℕ ≃ List ℕ` whose inverse `natEquivListNat.symm` is monotone with respect to list
prefixes `<+:`. -/
def natEquivListNat : ℕ ≃ List ℕ where
  toFun := decodeListNat
  invFun := encodeListNat
  left_inv := encodeListNat_decodeListNat
  right_inv := decodeListNat_encodeListNat

lemma natEquivListNat_def : natEquivListNat =
    ⟨decodeListNat, encodeListNat, encodeListNat_decodeListNat, decodeListNat_encodeListNat⟩ := by
  rfl

lemma natEquivListNat_apply (n : ℕ) : natEquivListNat n = decodeListNat n := by rfl

lemma natEquivListNat_symm_apply (s : List ℕ) :
    natEquivListNat.symm s = encodeListNat s := by rfl

/-- The inverse of `natEquivListNat` is monotone with respect to list prefixes `<+:`. -/
theorem natEquivListNat_symm_mono_prefix :
    ∀ ⦃s t : List ℕ⦄, s <+: t → natEquivListNat.symm s ≤ natEquivListNat.symm t := by
  intro s t h
  simp only [natEquivListNat_symm_apply]
  induction s generalizing t with
  | nil => simp
  | cons a s ih =>
    obtain ⟨r, hr⟩ := h
    subst hr
    simp only [List.cons_append, encodeListNat_cons]
    have hle : encodeListNat s ≤ encodeListNat (s ++ r) := ih (List.prefix_append s r)
    exact Nat.mul_le_mul_left _ (by omega)

/-- The inverse of `natEquivListNat` is strictly monotone with respect to proper list
prefixes. -/
theorem natEquivListNat_symm_strictMono_prefix :
    ∀ ⦃s t : List ℕ⦄, s <+: t → s ≠ t → natEquivListNat.symm s < natEquivListNat.symm t := by
  intro s t h hne
  exact lt_of_le_of_ne (natEquivListNat_symm_mono_prefix h)
    (fun heq ↦ hne (natEquivListNat.symm.injective heq))

/-- Bijection `D ≃ List ℕ` for any infinite subset `D ⊆ ℕ`, obtained by composing the unique
order isomorphism `ℕ ≃o D` with `natEquivListNat`. -/
noncomputable def infSetEquivListNat {D : Set ℕ} (hD : D.Infinite) : D ≃ List ℕ :=
  have : Infinite D := hD.to_subtype
  (Nat.Subtype.orderIsoOfNat D).symm.toEquiv.trans natEquivListNat

lemma infSetEquivListNat_def {D : Set ℕ} (hD : D.Infinite) :
    infSetEquivListNat hD =
      have : Infinite D := hD.to_subtype
      (Nat.Subtype.orderIsoOfNat D).symm.toEquiv.trans natEquivListNat := by rfl

lemma infSetEquivListNat_apply {D : Set ℕ} (hD : D.Infinite) (x : D) :
    infSetEquivListNat hD x =
      natEquivListNat ((@Nat.Subtype.orderIsoOfNat D hD.to_subtype).symm x) := by rfl

lemma infSetEquivListNat_symm_apply {D : Set ℕ} (hD : D.Infinite) (s : List ℕ) :
    (infSetEquivListNat hD).symm s =
      @Nat.Subtype.orderIsoOfNat D hD.to_subtype (natEquivListNat.symm s) := by rfl

/-- For any infinite `D ⊆ ℕ`, the inverse of `infSetEquivListNat hD` is monotone with respect to
list prefixes `<+:`. -/
theorem infSetEquivListNat_symm_mono_prefix {D : Set ℕ} (hD : D.Infinite) :
    ∀ ⦃s t : List ℕ⦄, s <+: t →
      ((infSetEquivListNat hD).symm s : ℕ) ≤ ((infSetEquivListNat hD).symm t : ℕ) := by
  intro s t h
  have : Infinite D := hD.to_subtype
  rw [infSetEquivListNat_symm_apply, infSetEquivListNat_symm_apply]
  exact Subtype.coe_le_coe.mpr
    ((Nat.Subtype.orderIsoOfNat D).monotone (natEquivListNat_symm_mono_prefix h))

/-- For any infinite `D ⊆ ℕ`, the inverse of `infSetEquivListNat hD` is strictly monotone with
respect to proper list prefixes. -/
theorem infSetEquivListNat_symm_strictMono_prefix {D : Set ℕ} (hD : D.Infinite) :
    ∀ ⦃s t : List ℕ⦄, s <+: t → s ≠ t →
      ((infSetEquivListNat hD).symm s : ℕ) < ((infSetEquivListNat hD).symm t : ℕ) := by
  intro s t h hne
  have : Infinite D := hD.to_subtype
  rw [infSetEquivListNat_symm_apply, infSetEquivListNat_symm_apply]
  exact Subtype.coe_lt_coe.mpr
    ((Nat.Subtype.orderIsoOfNat D).strictMono (natEquivListNat_symm_strictMono_prefix h hne))

end PrefixEquiv

/-! ### Very sparse infinite set `fourPowSet` -/

section VerySparse

/-- The set `{4 ^ n | n : ℕ}` of powers of `4`. -/
def fourPowSet : Set ℕ := Set.range (fun n : ℕ ↦ 4 ^ n)

lemma fourPowSet_def : fourPowSet = Set.range (fun n : ℕ ↦ 4 ^ n) := by rfl

@[simp, grind =]
lemma mem_fourPowSet_iff {m : ℕ} : m ∈ fourPowSet ↔ ∃ n : ℕ, 4 ^ n = m := Iff.rfl

/-- `fourPowSet` is infinite. -/
theorem fourPowSet_infinite : fourPowSet.Infinite :=
  Set.infinite_range_of_injective (Nat.pow_right_injective (by norm_num : 1 < 4))

/-- `0` does not belong to `fourPowSet`. -/
theorem zero_notMem_fourPowSet : 0 ∉ fourPowSet := by
  rintro ⟨n, hn⟩
  exact (Nat.pow_pos (by decide : 0 < 4)).ne' hn

/-- Base-`4` digit-`1` support `α_D(a)` of `a : ℕ` in `fourPowSet`: the finset of `4 ^ n` with
`n ≤ a` whose base-`4` digit of `a` at position `n` is `1`. -/
def fourPowSupport (a : ℕ) : Finset ℕ :=
  ((Finset.range (a + 1)).filter (fun n ↦ (a / 4 ^ n) % 4 = 1)).image (fun n ↦ 4 ^ n)

lemma fourPowSupport_def (a : ℕ) :
    fourPowSupport a =
      ((Finset.range (a + 1)).filter (fun n ↦ (a / 4 ^ n) % 4 = 1)).image (fun n ↦ 4 ^ n) := by
  rfl

@[simp, grind =]
lemma fourPowSupport_zero : fourPowSupport 0 = ∅ := by rw [fourPowSupport_def]; ext x; simp

private lemma lt_fourPow (n : ℕ) : n < 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; omega

private lemma sum_three_mul_fourPow_lt (n : ℕ) : ∑ k ∈ Finset.range n, 3 * 4 ^ k < 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Nat.pow_succ]; omega

/-- Base-`4` digit extraction for a weighted sum `∑ k ∈ S, c k * 4 ^ k` with `∀ k ∈ S, c k < 4`. -/
theorem base4_digit_weighted_sum {S : Finset ℕ} {c : ℕ → ℕ}
    (hc : ∀ k ∈ S, c k < 4) (n : ℕ) :
    ((∑ k ∈ S, c k * 4 ^ k) / 4 ^ n) % 4 = if n ∈ S then c n else 0 := by
  classical
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not S (· ≤ n) (fun k ↦ c k * 4 ^ k)).symm
  have hsplit2 :=
    (Finset.sum_filter_add_sum_filter_not (S.filter (· ≤ n)) (· < n)
      (fun k ↦ c k * 4 ^ k)).symm
  have hlt_filt : (S.filter (· ≤ n)).filter (· < n) = S.filter (· < n) := by
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hS, _⟩, hk⟩ ↦ ⟨hS, hk⟩, fun ⟨hS, hk⟩ ↦ ⟨⟨hS, hk.le⟩, hk⟩⟩
  have heq_filt : (S.filter (· ≤ n)).filter (fun k ↦ ¬ k < n) = S.filter (· = n) := by
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hS, hle⟩, hnot⟩ ↦ ⟨hS, by omega⟩, fun ⟨hS, heq⟩ ↦ ⟨⟨hS, heq.le⟩, by omega⟩⟩
  have hgt_filt : S.filter (fun k ↦ ¬ k ≤ n) = S.filter (n < ·) := by
    ext k; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hS, hnot⟩ ↦ ⟨hS, by omega⟩, fun ⟨hS, hgt⟩ ↦ ⟨hS, by omega⟩⟩
  have hlt_bound : ∑ k ∈ S.filter (· < n), c k * 4 ^ k < 4 ^ n := by
    have hsub : S.filter (· < n) ⊆ Finset.range n := fun k hk ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    have hle1 : ∑ k ∈ S.filter (· < n), c k * 4 ^ k ≤ ∑ k ∈ S.filter (· < n), 3 * 4 ^ k :=
      Finset.sum_le_sum fun k hk ↦ Nat.mul_le_mul_right _ (by
        have := hc k (Finset.mem_filter.mp hk).1; omega)
    exact ((hle1.trans (Finset.sum_le_sum_of_subset hsub)).trans_lt
      (sum_three_mul_fourPow_lt n))
  have hmid : ∑ k ∈ S.filter (· = n), c k * 4 ^ k = (if n ∈ S then c n else 0) * 4 ^ n := by
    by_cases hn : n ∈ S
    · have hf : S.filter (· = n) = {n} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hk ↦ ⟨hk ▸ hn, hk⟩⟩
      simp [hf, hn]
    · have hf : S.filter (· = n) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hkS, rfl⟩; exact hn hkS
      simp [hf, hn]
  let Q : ℕ := ∑ k ∈ S.filter (n < ·), c k * 4 ^ (k - (n + 1))
  have hhi : ∑ k ∈ S.filter (n < ·), c k * 4 ^ k = 4 ^ n * (4 * Q) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : n < k := (Finset.mem_filter.mp hk).2
    have hpow : 4 ^ k = 4 ^ n * (4 * 4 ^ (k - (n + 1))) := by
      have hk_eq : k = n + (1 + (k - (n + 1))) := by omega
      conv_lhs => rw [hk_eq, pow_add, pow_add, pow_one]
    rw [hpow]; ring
  have hsum_eq : ∑ k ∈ S, c k * 4 ^ k =
      (∑ k ∈ S.filter (· < n), c k * 4 ^ k) +
        4 ^ n * ((if n ∈ S then c n else 0) + 4 * Q) := by
    rw [hsplit1, hsplit2, hlt_filt, heq_filt, hgt_filt, hmid, hhi]; ring
  rw [hsum_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt_bound,
    zero_add]
  have hd_lt : (if n ∈ S then c n else 0) < 4 := by
    split_ifs with hn
    · exact hc n hn
    · decide
  omega

private lemma fourPowSupport_of_weighted_sum {S : Finset ℕ} {c : ℕ → ℕ}
    (hc : ∀ k ∈ S, c k < 4) :
    fourPowSupport (∑ k ∈ S, c k * 4 ^ k) = (S.filter (fun k ↦ c k = 1)).image (fun k ↦ 4 ^ k) := by
  let A := ∑ k ∈ S, c k * 4 ^ k
  have hfilt : (Finset.range (A + 1)).filter (fun n ↦ (A / 4 ^ n) % 4 = 1) =
      S.filter (fun k ↦ c k = 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [base4_digit_weighted_sum hc n]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hn⟩
      by_cases hnS : n ∈ S
      · simp only [hnS, ↓reduceIte] at hn
        exact ⟨hnS, hn⟩
      · simp only [hnS, ↓reduceIte] at hn
        omega
    · rintro ⟨hnS, hcn⟩
      have hterm : 4 ^ n ≤ A := by
        have h1 : c n * 4 ^ n ≤ A :=
          Finset.single_le_sum (f := fun k ↦ c k * 4 ^ k) (fun _ _ ↦ Nat.zero_le _) hnS
        simpa [hcn] using h1
      refine ⟨(lt_fourPow n).trans_le (hterm.trans (Nat.le_succ A)), ?_⟩
      simp [hnS, hcn]
  rw [fourPowSupport_def, hfilt]

private lemma finset_image_fourPow_of_nonempty {α : Finset ℕ}
    (hα_ne : α.Nonempty) (hα_sub : (α : Set ℕ) ⊆ fourPowSet) :
    ((Finset.range (α.max' hα_ne + 1)).filter (fun n ↦ 4 ^ n ∈ α)).image (fun n ↦ 4 ^ n) =
      α := by
  ext i
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨_, ⟨_, hnα⟩, heq⟩ ↦ heq ▸ hnα, fun hi ↦ ?_⟩
  obtain ⟨n, hn⟩ := hα_sub hi
  have hle : 4 ^ n ≤ α.max' hα_ne := by simpa [hn] using Finset.le_max' α i hi
  exact ⟨n, ⟨(lt_fourPow n).trans_le (hle.trans (Nat.le_succ _)), by simpa [hn] using hi⟩, hn⟩

private lemma sum_filter_fourPow_eq {α : Finset ℕ}
    (hα_ne : α.Nonempty) (hα_sub : (α : Set ℕ) ⊆ fourPowSet) :
    ∑ n ∈ (Finset.range (α.max' hα_ne + 1)).filter (fun n ↦ 4 ^ n ∈ α), 4 ^ n =
      ∑ i ∈ α, i := by
  have himg := finset_image_fourPow_of_nonempty hα_ne hα_sub
  have hinj := Nat.pow_right_injective (by norm_num : 1 < 4)
  conv_rhs => rw [← himg]
  exact (Finset.sum_image (f := fun i : ℕ ↦ i) (fun x _ y _ hxy ↦ hinj hxy)).symm

private lemma sum_ite_fourPow_eq {S α : Finset ℕ}
    (hcov : ∀ i ∈ α, ∃ n ∈ S, 4 ^ n = i) :
    ∑ n ∈ S, (if 4 ^ n ∈ α then 1 else 0) * 4 ^ n = ∑ i ∈ α, i := by
  classical
  have hinj := Nat.pow_right_injective (by norm_num : 1 < 4)
  have himg : (S.filter (fun n ↦ 4 ^ n ∈ α)).image (fun n ↦ 4 ^ n) = α := by
    ext i; simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨_, ⟨_, hi⟩, heq⟩ ↦ heq ▸ hi, fun hi ↦
      let ⟨n, hnS, hneq⟩ := hcov i hi; ⟨n, ⟨hnS, hneq ▸ hi⟩, hneq⟩⟩
  calc
    ∑ n ∈ S, (if 4 ^ n ∈ α then 1 else 0) * 4 ^ n
        = ∑ n ∈ S.filter (fun n ↦ 4 ^ n ∈ α), 4 ^ n := by
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
    _ = ∑ i ∈ (S.filter (fun n ↦ 4 ^ n ∈ α)).image (fun n ↦ 4 ^ n), i :=
      (Finset.sum_image (f := fun i : ℕ ↦ i) (fun x _ y _ hxy ↦ hinj hxy)).symm
    _ = ∑ i ∈ α, i := by rw [himg]

/-- Uniqueness of the representation in `fourPowSet.finiteSums`: any nonempty finset
`α ⊆ fourPowSet` summing to `a` equals `fourPowSupport a`. -/
theorem eq_fourPowSupport_of_sum_eq {α : Finset ℕ} {a : ℕ}
    (hα_ne : α.Nonempty) (hα_sub : (α : Set ℕ) ⊆ fourPowSet) (hsum : ∑ i ∈ α, i = a) :
    α = fourPowSupport a := by
  let S := (Finset.range (α.max' hα_ne + 1)).filter (fun n ↦ 4 ^ n ∈ α)
  have himg : S.image (fun n ↦ 4 ^ n) = α := finset_image_fourPow_of_nonempty hα_ne hα_sub
  have hsum_S : ∑ k ∈ S, 1 * 4 ^ k = a := by
    simpa [one_mul, hsum] using sum_filter_fourPow_eq hα_ne hα_sub
  calc
    α = S.image (fun n ↦ 4 ^ n) := himg.symm
    _ = (S.filter (fun _ ↦ (1 : ℕ) = 1)).image (fun n ↦ 4 ^ n) := by simp
    _ = fourPowSupport (∑ k ∈ S, 1 * 4 ^ k) :=
      (fourPowSupport_of_weighted_sum (fun _ _ ↦ by decide)).symm
    _ = fourPowSupport a := by rw [hsum_S]

/-- Specification of `fourPowSupport a` for `a ∈ fourPowSet.finiteSums`: it is nonempty,
contained in `fourPowSet`, and sums to `a`. -/
theorem fourPowSupport_spec {a : ℕ} (ha : a ∈ fourPowSet.finiteSums) :
    (fourPowSupport a).Nonempty ∧ (fourPowSupport a : Set ℕ) ⊆ fourPowSet ∧
      ∑ i ∈ fourPowSupport a, i = a := by
  obtain ⟨α, hα_sub, hα_ne, hsum⟩ := Set.mem_finiteSums_iff.mp ha
  obtain rfl := eq_fourPowSupport_of_sum_eq hα_ne hα_sub hsum
  exact ⟨hα_ne, hα_sub, hsum⟩

/-- Disjointness additivity for `fourPowSupport`: if `α, β ⊆ fourPowSet` are nonempty and disjoint,
then `fourPowSupport ((∑ i ∈ α, i) + ∑ i ∈ β, i) = α ∪ β`. -/
theorem fourPowSupport_union_of_disjoint {α β : Finset ℕ}
    (hα_ne : α.Nonempty) (hβ_ne : β.Nonempty)
    (hα : (α : Set ℕ) ⊆ fourPowSet) (hβ : (β : Set ℕ) ⊆ fourPowSet) (hdisj : Disjoint α β) :
    fourPowSupport ((∑ i ∈ α, i) + (∑ i ∈ β, i)) = α ∪ β := by
  classical
  let Sα := (Finset.range (α.max' hα_ne + 1)).filter (fun n ↦ 4 ^ n ∈ α)
  let Sβ := (Finset.range (β.max' hβ_ne + 1)).filter (fun n ↦ 4 ^ n ∈ β)
  have himgα : Sα.image (fun n ↦ 4 ^ n) = α := finset_image_fourPow_of_nonempty hα_ne hα
  have himgβ : Sβ.image (fun n ↦ 4 ^ n) = β := finset_image_fourPow_of_nonempty hβ_ne hβ
  have hdisjS : Disjoint Sα Sβ := Finset.disjoint_left.mpr fun n hnα hnβ ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hnα).2 (Finset.mem_filter.mp hnβ).2
  have hsumS : ∑ n ∈ Sα ∪ Sβ, 1 * 4 ^ n = (∑ i ∈ α, i) + (∑ i ∈ β, i) := by
    simp only [one_mul, Finset.sum_union hdisjS]
    rw [sum_filter_fourPow_eq hα_ne hα, sum_filter_fourPow_eq hβ_ne hβ]
  calc
    fourPowSupport ((∑ i ∈ α, i) + (∑ i ∈ β, i)) =
        fourPowSupport (∑ n ∈ Sα ∪ Sβ, 1 * 4 ^ n) := by rw [hsumS]
    _ = ((Sα ∪ Sβ).filter (fun _ ↦ (1 : ℕ) = 1)).image (fun n ↦ 4 ^ n) :=
      fourPowSupport_of_weighted_sum (fun _ _ ↦ by decide)
    _ = Sα.image (fun n ↦ 4 ^ n) ∪ Sβ.image (fun n ↦ 4 ^ n) := by simp [Finset.image_union]
    _ = α ∪ β := by rw [himgα, himgβ]

/-- Very-sparse property of `fourPowSet`: if `G, H ⊆ fourPowSet` are finite and have nonempty
intersection, then `(∑ i ∈ G, i) + ∑ i ∈ H, i ∉ fourPowSet.finiteSums`. -/
theorem add_sum_notMem_finiteSums_fourPowSet_of_inter_nonempty {G H : Finset ℕ}
    (hG : (G : Set ℕ) ⊆ fourPowSet) (hH : (H : Set ℕ) ⊆ fourPowSet)
    (hinter : (G ∩ H).Nonempty) :
    (∑ i ∈ G, i) + (∑ i ∈ H, i) ∉ fourPowSet.finiteSums := by
  classical
  intro hmem
  let M : ℕ := (∑ i ∈ G, i) + (∑ i ∈ H, i)
  obtain ⟨_, hγ_sub, hγ_sum⟩ := fourPowSupport_spec hmem
  let γ := fourPowSupport M
  let S := (Finset.range (M + 1)).filter (fun n ↦ 4 ^ n ∈ G ∪ H ∪ γ)
  have hcov : ∀ {α : Finset ℕ}, (α : Set ℕ) ⊆ fourPowSet → α ⊆ G ∪ H ∪ γ →
      (∀ i ∈ α, i ≤ M) → ∀ i ∈ α, ∃ n ∈ S, 4 ^ n = i := by
    intro α hα_sub hα_union hα_le i hi
    obtain ⟨n, hn⟩ := hα_sub hi
    refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((lt_fourPow n).trans_le ?_), ?_⟩, hn⟩
    · simpa [hn] using (hα_le i hi).trans (Nat.le_succ M)
    · simpa [hn] using hα_union hi
  have hG_le : ∀ i ∈ G, i ≤ M := fun i hi ↦ (Finset.single_le_sum (f := fun j : ℕ ↦ j)
    (fun _ _ ↦ Nat.zero_le _) hi).trans (Nat.le_add_right _ _)
  have hH_le : ∀ i ∈ H, i ≤ M := fun i hi ↦ (Finset.single_le_sum (f := fun j : ℕ ↦ j)
    (fun _ _ ↦ Nat.zero_le _) hi).trans (Nat.le_add_left _ _)
  have hγ_le : ∀ i ∈ γ, i ≤ M := fun i hi ↦ (Finset.single_le_sum (f := fun j : ℕ ↦ j)
    (fun _ _ ↦ Nat.zero_le _) hi).trans hγ_sum.le
  let c₁ : ℕ → ℕ := fun n ↦ (if 4 ^ n ∈ G then 1 else 0) + (if 4 ^ n ∈ H then 1 else 0)
  let c₂ : ℕ → ℕ := fun n ↦ if 4 ^ n ∈ γ then 1 else 0
  have hc₁ : ∀ n ∈ S, c₁ n < 4 := fun n _ ↦ by dsimp [c₁]; split_ifs <;> decide
  have hc₂ : ∀ n ∈ S, c₂ n < 4 := fun n _ ↦ by dsimp [c₂]; split_ifs <;> decide
  have hM1 : ∑ n ∈ S, c₁ n * 4 ^ n = M := by
    have hGs := sum_ite_fourPow_eq (hcov hG (Finset.subset_union_left.trans
      Finset.subset_union_left) hG_le)
    have hHs := sum_ite_fourPow_eq (hcov hH (Finset.subset_union_right.trans
      Finset.subset_union_left) hH_le)
    simp only [c₁, add_mul, Finset.sum_add_distrib, hGs, hHs, M]
  have hM2 : ∑ n ∈ S, c₂ n * 4 ^ n = M :=
    (sum_ite_fourPow_eq (hcov hγ_sub Finset.subset_union_right hγ_le)).trans hγ_sum
  obtain ⟨x, hx⟩ := hinter
  rw [Finset.mem_inter] at hx
  obtain ⟨n₀, hn₀⟩ := hG hx.1
  dsimp only at hn₀
  have hn₀_mem : n₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((lt_fourPow n₀).trans_le
      (by simpa [hn₀] using (hG_le x hx.1).trans (Nat.le_succ M))),
      Finset.mem_union_left _ (Finset.mem_union_left _ (hn₀ ▸ hx.1))⟩
  have hd1 : (M / 4 ^ n₀) % 4 = c₁ n₀ := by
    simpa [hM1, hn₀_mem] using base4_digit_weighted_sum hc₁ n₀
  have hd2 : (M / 4 ^ n₀) % 4 = c₂ n₀ := by
    simpa [hM2, hn₀_mem] using base4_digit_weighted_sum hc₂ n₀
  have hc1_eq : c₁ n₀ = 2 := by simp [c₁, hn₀, hx.1, hx.2]
  have hc2_le : c₂ n₀ ≤ 1 := by dsimp [c₂]; split_ifs <;> decide
  omega

/-- If `a, b, a + b ∈ fourPowSet.finiteSums`, then `fourPowSupport a` and `fourPowSupport b`
are disjoint. -/
theorem disjoint_fourPowSupport_of_add_mem {a b : ℕ}
    (ha : a ∈ fourPowSet.finiteSums) (hb : b ∈ fourPowSet.finiteSums)
    (hab : a + b ∈ fourPowSet.finiteSums) :
    Disjoint (fourPowSupport a) (fourPowSupport b) := by
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨_, hGa, hsum_a⟩ := fourPowSupport_spec ha
  obtain ⟨_, hHb, hsum_b⟩ := fourPowSupport_spec hb
  have hnot := add_sum_notMem_finiteSums_fourPowSet_of_inter_nonempty hGa hHb
    (Finset.nonempty_iff_ne_empty.mpr hne)
  rw [hsum_a, hsum_b] at hnot
  exact hnot hab

end VerySparse

end Papers.arxiv_2601_12187
