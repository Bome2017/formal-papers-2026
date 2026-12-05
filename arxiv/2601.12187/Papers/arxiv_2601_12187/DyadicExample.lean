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

public import Mathlib.Data.Nat.Factorization.Basic
public import Papers.arxiv_2601_12187.Hindman

/-!
# Separation of Hindman-Ideal and Finite-Sums Limit Points via a Dyadic Sequence

This module constructs the explicit sequence `x : ℕ → [0, 1]` given by `x 0 = 1 / 3` and
`x (n + 1) = 2 ^ (-ν₂(n + 1))` (`Papers.arxiv_2601_12187.dyadicExampleSeq`), proving under
standard Lean axioms that `Λ_x(ℋ) = ∅` while `0 ∈ Λ_x(FS)`, hence `Λ_x(ℋ) ≠ Λ_x(FS)`
(Example 2.5).

## Main declarations

- `Papers.arxiv_2601_12187.dyadicExampleSeq`: the sequence `x : ℕ → Set.Icc (0 : ℝ) 1` defined
  by `x 0 = 1 / 3` and `x (n + 1) = 2 ^ (-ν₂(n + 1))`.
- `Papers.arxiv_2601_12187.limitPoints_hindmanIdeal_dyadicExampleSeq`: proof that
  `hindmanIdeal.limitPoints dyadicExampleSeq = ∅`.
- `Papers.arxiv_2601_12187.zero_mem_limitPoints_finiteSumsFun_dyadicExampleSeq`,
  `Papers.arxiv_2601_12187.nonempty_limitPoints_finiteSumsFun_dyadicExampleSeq`: proofs that `0`
  is an `FS`-limit point of `dyadicExampleSeq`, witnessed by `{2 ^ n | n : ℕ}`.
- Strict separation `Λ_x(ℋ) ≠ Λ_x(FS)`:
  `Papers.arxiv_2601_12187.limitPoints_hindmanIdeal_ne_limitPoints_finiteSumsFun_dyadicExampleSeq`

## Source correspondence

- , Example 2.5:
  `Papers.arxiv_2601_12187.dyadicExampleSeq`,
  `Papers.arxiv_2601_12187.limitPoints_hindmanIdeal_dyadicExampleSeq`,
  `Papers.arxiv_2601_12187.zero_mem_limitPoints_finiteSumsFun_dyadicExampleSeq`,
  `Papers.arxiv_2601_12187.nonempty_limitPoints_finiteSumsFun_dyadicExampleSeq`,
  `Papers.arxiv_2601_12187.limitPoints_hindmanIdeal_ne_limitPoints_finiteSumsFun_dyadicExampleSeq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_12187

open Topology

/-! ### Example separating `ℋ`-limit points and `FS`-limit points -/

/-- Sequence `x : ℕ → [0, 1]` given by `x 0 = 1 / 3` and `x (n + 1) = 2 ^ (-ν₂(n + 1))`, where
`ν₂` is the `2`-adic valuation. -/
noncomputable def dyadicExampleSeq : ℕ → Set.Icc (0 : ℝ) 1
  | 0 => ⟨1 / 3, by norm_num⟩
  | n + 1 => ⟨((2 : ℝ)⁻¹) ^ ((n + 1).factorization 2),
      ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩

@[simp] lemma dyadicExampleSeq_zero : dyadicExampleSeq 0 = ⟨1 / 3, by norm_num⟩ := by rfl

lemma dyadicExampleSeq_succ (n : ℕ) :
    dyadicExampleSeq (n + 1) = ⟨((2 : ℝ)⁻¹) ^ ((n + 1).factorization 2),
      ⟨pow_nonneg (by norm_num) _, pow_le_one₀ (by norm_num) (by norm_num)⟩⟩ := by rfl

/-- Evaluation of `dyadicExampleSeq n` at any nonzero index `n : ℕ`. -/
lemma dyadicExampleSeq_coe_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    (dyadicExampleSeq n : ℝ) = ((2 : ℝ)⁻¹) ^ (n.factorization 2) := by
  cases n with | zero => contradiction | succ m => rfl

private lemma succ_le_add_factorization_two_of_eq {a b m : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hfa : a.factorization 2 = m) (hfb : b.factorization 2 = m) :
    m + 1 ≤ (a + b).factorization 2 := by
  have hodd : ∀ {x : ℕ}, x ≠ 0 → x.factorization 2 = m → ∃ u, x = 2 ^ m * u ∧ u % 2 = 1 := by
    intro x hx hfx
    obtain ⟨u, hu⟩ := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mpr hfx.ge
    refine ⟨u, hu, ?_⟩
    by_contra hu'
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx).mp
      (by rw [hu, pow_succ]; exact mul_dvd_mul_left (2 ^ m) (Nat.dvd_of_mod_eq_zero (by omega)))
    omega
  obtain ⟨u, rfl, hu⟩ := hodd ha hfa; obtain ⟨v, rfl, hv⟩ := hodd hb hfb
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp (by
    rw [← mul_add, pow_succ]; exact mul_dvd_mul_left (2 ^ m) (Nat.dvd_of_mod_eq_zero (by omega)))

private lemma add_factorization_two_eq_left_of_lt {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hlt : a.factorization 2 < b.factorization 2) :
    (a + b).factorization 2 = a.factorization 2 := by
  set k := a.factorization 2
  have hdvd_a := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha).mpr le_rfl
  have hdvd_b1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hb).mpr hlt
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : a + b ≠ 0)).mp
    (dvd_add hdvd_a ((Nat.pow_dvd_pow 2 (Nat.le_succ k)).trans hdvd_b1))
  by_contra hne
  have ha1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha).mp
    ((Nat.dvd_add_left hdvd_b1).mp
      ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : a + b ≠ 0)).mpr
        (by omega : k + 1 ≤ (a + b).factorization 2)))
  omega

private lemma exists_gt_mem_sdiff_add {E : Set ℕ} (hE : E.Infinite) (K : Finset ℕ) (a : ℕ) :
    ∃ b ∈ E, b ∉ K ∧ a < b ∧ a + b ∉ K := by
  let L : Finset ℕ := K ∪ Finset.range (max a (K.sup id) + 1)
  obtain ⟨b, hb⟩ := (hE.sdiff (Finset.finite_toSet L)).nonempty
  have hb_not : b ∉ K ∧ ¬ b < max a (K.sup id) + 1 := by
    simpa [L, Finset.mem_union, Finset.mem_range, not_or] using hb.2
  have hb_gt : max a (K.sup id) < b := Nat.lt_of_not_ge fun h ↦ hb_not.2 (Nat.lt_succ_of_le h)
  have hab_notK : a + b ∉ K := fun hmem ↦ by
    have hle : a + b ≤ K.sup id := Finset.le_sup (f := id) hmem
    have hlt := lt_of_le_of_lt (le_max_right a (K.sup id)) (by omega : max a (K.sup id) < a + b)
    omega
  exact ⟨b, hb.1, hb_not.1, lt_of_le_of_lt (le_max_left _ _) hb_gt, hab_notK⟩

private lemma eq_of_abs_two_inv_pow_sub_lt {k m : ℕ}
    (h : |((2 : ℝ)⁻¹) ^ k - ((2 : ℝ)⁻¹) ^ m| < ((2 : ℝ)⁻¹) ^ (m + 1)) : k = m := by
  by_contra hne
  have hpow_lt : ((2 : ℝ)⁻¹) ^ (m + 1) < ((2 : ℝ)⁻¹) ^ m := by
    rw [pow_succ]; linarith [show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ m by positivity]
  rcases lt_or_gt_of_ne hne with hkm | hmk
  · have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
      (by omega : k ≤ m - 1)
    have hdouble : ((2 : ℝ)⁻¹) ^ (m - 1) = 2 * ((2 : ℝ)⁻¹) ^ m := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']
      ring
    have hdiff : ((2 : ℝ)⁻¹) ^ m < ((2 : ℝ)⁻¹) ^ k := by
      linarith [show (0 : ℝ) < ((2 : ℝ)⁻¹) ^ m by positivity]
    rw [abs_of_pos (sub_pos.mpr hdiff)] at h; linarith
  · have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
      (Nat.add_one_le_of_lt hmk)
    have hhalf : ((2 : ℝ)⁻¹) ^ m = 2 * ((2 : ℝ)⁻¹) ^ (m + 1) := by rw [pow_succ']; ring
    rw [abs_of_neg (sub_neg.mpr (lt_of_le_of_lt hle hpow_lt)), neg_sub] at h; linarith

/-- The sequence `dyadicExampleSeq` has no `ℋ`-limit points: `Λ_{dyadicExampleSeq}(ℋ) = ∅`. -/
theorem limitPoints_hindmanIdeal_dyadicExampleSeq :
    hindmanIdeal.limitPoints dyadicExampleSeq = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro η hη
  rw [SetIdeal.mem_limitPoints_iff] at hη; obtain ⟨S, hS, hSconv⟩ := hη
  obtain ⟨E, hE_inf, hE_sub⟩ := isIPSet_iff.mp (notMem_hindmanIdeal_iff.mp hS)
  let E' : Set ℕ := E \ {0}
  have hE'_inf : E'.Infinite := hE_inf.sdiff (Set.finite_singleton 0)
  have hE'_zero : 0 ∉ E' := fun h ↦ h.2 rfl
  have hFS_ne_zero : ∀ s ∈ E'.finiteSums, s ≠ 0 := by
    intro s hs hsum
    obtain ⟨α, hα, ⟨n₀, hn₀⟩, rfl⟩ := Set.mem_finiteSums_iff.mp hs
    have hn₀_pos : 0 < n₀ := Nat.pos_of_ne_zero fun h0 ↦ hE'_zero (h0 ▸ hα hn₀)
    have hle := Finset.single_le_sum (f := fun n : ℕ ↦ n) (fun _ _ ↦ Nat.zero_le _) hn₀; omega
  have hconv : ∀ U ∈ 𝓝 η, ∃ K : Finset ℕ,
      ∀ s ∈ E'.finiteSums \ (K : Set ℕ), dyadicExampleSeq s ∈ U := fun U hU ↦
    let ⟨K, hK⟩ := hSconv U hU
    ⟨K, fun s hs ↦ hK s ⟨(Set.finiteSums_mono Set.sdiff_subset).trans hE_sub hs.1, hs.2⟩⟩
  by_cases hη0 : (η : ℝ) = 0
  · obtain ⟨a, ha⟩ := hE'_inf.nonempty; let k := a.factorization 2
    obtain ⟨K, hK⟩ := hconv {y | (y : ℝ) < ((2 : ℝ)⁻¹) ^ k}
      ((isOpen_Iio.preimage continuous_subtype_val).mem_nhds
        (show (η : ℝ) < ((2 : ℝ)⁻¹) ^ k by rw [hη0]; positivity))
    have hgt_k : ∀ s ∈ E'.finiteSums \ (K : Set ℕ), k < s.factorization 2 := fun s hs ↦ by
      have hsU : (dyadicExampleSeq s : ℝ) < ((2 : ℝ)⁻¹) ^ k := hK s hs
      rw [dyadicExampleSeq_coe_of_ne_zero (hFS_ne_zero s hs.1)] at hsU
      by_contra hle
      have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
        (by omega : s.factorization 2 ≤ k)
      linarith
    obtain ⟨b, hbE', hb_notK, hab, hab_notK⟩ := exists_gt_mem_sdiff_add hE'_inf K a
    have hab_fact := hgt_k (a + b) ⟨Set.add_mem_finiteSums ha hbE' hab.ne, hab_notK⟩
    have hab_eq := add_factorization_two_eq_left_of_lt (fun h0 ↦ hE'_zero (h0 ▸ ha))
      (fun h0 ↦ hE'_zero (h0 ▸ hbE')) (hgt_k b ⟨Set.mem_finiteSums_of_mem hbE', hb_notK⟩)
    omega
  · by_cases hpow : ∃ m : ℕ, (η : ℝ) = ((2 : ℝ)⁻¹) ^ m
    · obtain ⟨m, hm⟩ := hpow
      have hopen : IsOpen {r : ℝ | |r - (η : ℝ)| < ((2 : ℝ)⁻¹) ^ (m + 1)} := by
        simpa only [Real.dist_eq, Metric.ball] using
          (Metric.isOpen_ball : IsOpen (Metric.ball (η : ℝ) (((2 : ℝ)⁻¹) ^ (m + 1))))
      obtain ⟨K, hK⟩ := hconv {y | |(y : ℝ) - (η : ℝ)| < ((2 : ℝ)⁻¹) ^ (m + 1)}
        ((hopen.preimage continuous_subtype_val).mem_nhds
          (by change |(η : ℝ) - (η : ℝ)| < ((2 : ℝ)⁻¹) ^ (m + 1); simp))
      have hfact_eq : ∀ s ∈ E'.finiteSums \ (K : Set ℕ), s.factorization 2 = m := fun s hs ↦
        eq_of_abs_two_inv_pow_sub_lt (by
          have hsU : |(dyadicExampleSeq s : ℝ) - (η : ℝ)| < ((2 : ℝ)⁻¹) ^ (m + 1) := hK s hs
          rwa [dyadicExampleSeq_coe_of_ne_zero (hFS_ne_zero s hs.1), hm] at hsU)
      obtain ⟨a, ha⟩ := (hE'_inf.sdiff (Finset.finite_toSet K)).nonempty
      obtain ⟨b, hbE', hb_notK, hab, hab_notK⟩ := exists_gt_mem_sdiff_add hE'_inf K a
      have hm1 := succ_le_add_factorization_two_of_eq (fun h0 ↦ hE'_zero (h0 ▸ ha.1))
        (fun h0 ↦ hE'_zero (h0 ▸ hbE')) (hfact_eq a ⟨Set.mem_finiteSums_of_mem ha.1, ha.2⟩)
        (hfact_eq b ⟨Set.mem_finiteSums_of_mem hbE', hb_notK⟩)
      have hab_m := hfact_eq (a + b) ⟨Set.add_mem_finiteSums ha.1 hbE' hab.ne, hab_notK⟩
      omega
    · have hη_pos : 0 < (η : ℝ) := lt_of_le_of_ne η.2.1 (Ne.symm hη0)
      obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hη_pos) (by norm_num : (2 : ℝ)⁻¹ < 1)
      let F_M : Set ℝ := ((Finset.range M).image (fun m : ℕ ↦ ((2 : ℝ)⁻¹) ^ m) : Finset ℝ)
      let V : Set ℝ := {r : ℝ | (η : ℝ) / 2 < r} \ F_M
      have hV_open : IsOpen V := isOpen_Ioi.sdiff (Finset.finite_toSet _).isClosed
      obtain ⟨K, hK⟩ := hconv (Subtype.val ⁻¹' V)
        ((hV_open.preimage continuous_subtype_val).mem_nhds ⟨half_lt_self hη_pos, fun hmem ↦ by
          simp only [F_M, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hmem
          obtain ⟨m, -, hm⟩ := hmem; exact hpow ⟨m, hm.symm⟩⟩)
      obtain ⟨s, hs⟩ := (hE'_inf.sdiff (Finset.finite_toSet K)).nonempty
      have hsU := hK s ⟨Set.mem_finiteSums_of_mem hs.1, hs.2⟩
      rw [Set.mem_preimage, dyadicExampleSeq_coe_of_ne_zero (fun h0 ↦ hE'_zero (h0 ▸ hs.1))] at hsU
      have hs_lt_M : s.factorization 2 < M := by
        by_contra hge
        have hle := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num)
          (by omega : M ≤ s.factorization 2)
        have hgt : (η : ℝ) / 2 < ((2 : ℝ)⁻¹) ^ s.factorization 2 := hsU.1; linarith
      apply hsU.2; simp only [F_M, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      exact ⟨s.factorization 2, hs_lt_M, rfl⟩

/-- `0` is an `FS`-limit point of `dyadicExampleSeq`, witnessed by `{2 ^ n | n : ℕ}`. -/
theorem zero_mem_limitPoints_finiteSumsFun_dyadicExampleSeq :
    (⟨0, by simp⟩ : Set.Icc (0 : ℝ) 1) ∈ finiteSumsFun.limitPoints dyadicExampleSeq := by
  rw [PartitionRegularFun.mem_limitPoints_iff]
  have hinj : Function.Injective (fun n : ℕ ↦ 2 ^ n) := Nat.pow_right_injective (by norm_num)
  refine ⟨⟨⟨Set.range (fun n : ℕ ↦ 2 ^ n), Set.infinite_range_of_injective hinj⟩,
    domain_finiteSumsFun.symm ▸ Set.mem_univ _⟩,
    PartitionRegularFun.tendstoSubseq_iff.mpr fun U hU ↦ ?_⟩
  rw [Metric.mem_nhds_iff] at hU; obtain ⟨ε, hε, hball⟩ := hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨Finset.range (2 ^ k), fun s hs ↦ hball ?_⟩
  rw [toFun_finiteSumsFun, mem_finiteSumsSetInf_iff, PartitionRegularFun.coe_sdiffSub,
    InfiniteSubset.coe_sdiffFinset] at hs
  obtain ⟨α, hα, ⟨m₀, hm₀⟩, rfl⟩ := hs
  have hdiv : ∀ m ∈ α, 2 ^ k ∣ m ∧ 0 < m := fun m hm ↦ by
    obtain ⟨⟨j, rfl⟩, hj_not⟩ := hα hm; rw [Finset.mem_coe, Finset.mem_range] at hj_not
    exact ⟨Nat.pow_dvd_pow 2 (by_contra fun hlt ↦
      hj_not (Nat.pow_lt_pow_right (by norm_num) (by omega))), by positivity⟩
  have hsum_pos : 0 < ∑ m ∈ α, m := lt_of_lt_of_le (hdiv m₀ hm₀).2
    (Finset.single_le_sum (f := fun m : ℕ ↦ m) (fun _ _ ↦ Nat.zero_le _) hm₀)
  have hk_le : k ≤ (∑ m ∈ α, m).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hsum_pos.ne').mp
      (Finset.dvd_sum fun m hm ↦ (hdiv m hm).1)
  have hpow_le := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (by norm_num) hk_le
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
    dyadicExampleSeq_coe_of_ne_zero hsum_pos.ne', abs_of_nonneg (pow_nonneg (by norm_num) _)]
  linarith

/-- The set `Λ_{dyadicExampleSeq}(FS)` of `FS`-limit points of `dyadicExampleSeq` is nonempty. -/
theorem nonempty_limitPoints_finiteSumsFun_dyadicExampleSeq :
    (finiteSumsFun.limitPoints dyadicExampleSeq).Nonempty :=
  ⟨⟨0, by simp⟩, zero_mem_limitPoints_finiteSumsFun_dyadicExampleSeq⟩

/-- `dyadicExampleSeq` separates `ℋ`-limit points and `FS`-limit points:
`Λ_{dyadicExampleSeq}(ℋ) ≠ Λ_{dyadicExampleSeq}(FS)`. -/
theorem limitPoints_hindmanIdeal_ne_limitPoints_finiteSumsFun_dyadicExampleSeq :
    hindmanIdeal.limitPoints dyadicExampleSeq ≠ finiteSumsFun.limitPoints dyadicExampleSeq := by
  rw [limitPoints_hindmanIdeal_dyadicExampleSeq]
  exact nonempty_limitPoints_finiteSumsFun_dyadicExampleSeq.ne_empty.symm

end Papers.arxiv_2601_12187
