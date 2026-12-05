module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "Restricted partition
   functions and additive complements", arXiv:2606.18027, https://arxiv.org/abs/2606.18027.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Data.ZMod.OrderOf

/-!
# Ruzsa's Additive Complement to Powers of Two and Lacunary Base Enumeration

This module formalizes Ruzsa's 1972 construction of a sparse additive complement to the positive
powers of `2` under standard Lean axioms, together with the complete additive-complement and
lacunary-enumeration ingredients applied to Dai and Chen's question on restricted partition
functions.

Using the fact that `2` is a primitive root modulo `3 ^ r` for every `r ≥ 1`, we construct an
explicit subset `ruzsaTwoPowComplement` of positive integers whose counting function satisfies
`S(x) = O(x / log x)` and such that every integer `n ≥ 5` can be written as `2 ^ k + s` with
`k ≥ 1` and `s ∈ ruzsaTwoPowComplement`. Adjoining finitely many small nonnegative integers yields
a complete additive complement `S` to `zeroUnionTwoPow = {0} ∪ {2 ^ k : k ∈ ℕ}` satisfying
`zeroUnionTwoPow + S = Set.univ`, `S(x) = O(x / log x)`, `B(x) S(x) = O(x)`, and `S.Infinite`,
while the increasing enumeration of `{2 ^ b : b ∈ zeroUnionTwoPow}` satisfies `a₀ = 1`,
`a_{m + 1} = 2 ^ (2 ^ m)`, and `(log a_{n + 1} - log a_n) / log n → +∞`.

## Main declarations

- `Papers.arxiv_2606_18027.ruzsaTwoPowComplement`,
  `Papers.arxiv_2606_18027.ruzsaTwoPowComplement_def`,
  `Papers.arxiv_2606_18027.mem_ruzsaTwoPowComplement`,
  `Papers.arxiv_2606_18027.pos_of_mem_ruzsaTwoPowComplement`,
  `Papers.arxiv_2606_18027.zero_notMem_ruzsaTwoPowComplement`: explicit subset of positive
  integers in Ruzsa's `3 ^ r` primitive-root construction.
- `Papers.arxiv_2606_18027.exists_two_pow_add_mem_ruzsaTwoPowComplement`: every integer `n ≥ 5`
  has the form `2 ^ k + s` with `k ≥ 1` and `s ∈ ruzsaTwoPowComplement`.
- `Papers.arxiv_2606_18027.exists_realCount_ruzsaTwoPowComplement_le`,
  `Papers.arxiv_2606_18027.isBigO_realCount_ruzsaTwoPowComplement`: explicit and asymptotic
  `O(x / log x)` upper bounds for the counting function of `ruzsaTwoPowComplement`.
- `Papers.arxiv_2606_18027.ruzsa_two_pow_additive_complement`: existence of a subset `S` of
  positive integers with `S(x) = O(x / log x)` such that every sufficiently large integer is of
  the form `2 ^ k + s` with `k ≥ 1` and `s ∈ S`.
- `Papers.arxiv_2606_18027.zeroUnionTwoPow`,
  `Papers.arxiv_2606_18027.realCount_zeroUnionTwoPow_isBigO`,
  `Papers.arxiv_2606_18027.exists_complete_complement_zeroUnionTwoPow`: the base set
  `{0} ∪ {2 ^ k : k ∈ ℕ}`, its `O(log x)` counting estimate, and its infinite complete additive
  complement `S` satisfying `B(x) S(x) = O(x)`.
- `Papers.arxiv_2606_18027.nth_image_two_pow_zeroUnionTwoPow_zero`,
  `Papers.arxiv_2606_18027.nth_image_two_pow_zeroUnionTwoPow_succ`,
  `Papers.arxiv_2606_18027.tendsto_log_nth_image_two_pow_zeroUnionTwoPow_zero_indexed`,
  `Papers.arxiv_2606_18027.tendsto_log_nth_image_two_pow_zeroUnionTwoPow_one_indexed`:
  increasing enumeration and super-polynomial consecutive logarithmic gap divergence for
  `{2 ^ b : b ∈ zeroUnionTwoPow}`.

## Source correspondence

Corresponds to `partition_additive_revised.tex` (arXiv:2606.18027):

- Proposition 1 (`\label{lem1}`, Ruzsa, 1972):
  `ruzsaTwoPowComplement`, `exists_two_pow_add_mem_ruzsaTwoPowComplement`,
  `isBigO_realCount_ruzsaTwoPowComplement`, `ruzsa_two_pow_additive_complement`.
- Proof of Corollary 1 (`\label{corollary}`, lines 202–225):
  `zeroUnionTwoPow`, `realCount_zeroUnionTwoPow_isBigO`,
  `exists_complete_complement_zeroUnionTwoPow`,
  `nth_image_two_pow_zeroUnionTwoPow_zero`, `nth_image_two_pow_zeroUnionTwoPow_succ`,
  `tendsto_log_nth_image_two_pow_zeroUnionTwoPow_zero_indexed`,
  `tendsto_log_nth_image_two_pow_zeroUnionTwoPow_one_indexed`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise
open Asymptotics

namespace Papers.arxiv_2606_18027

/-! ### 1. Ruzsa's explicit `3 ^ r` subset of positive integers -/

/-- Ruzsa's explicit subset of positive integers whose sumset with `{2 ^ k : k ≥ 1}` contains
every integer `n ≥ 5`, constructed from residues `0` and `1` modulo `3 ^ r` bounded by
`2 ^ (2 * 3 ^ r)`. -/
def ruzsaTwoPowComplement : Set ℕ :=
  {1} ∪ ⋃ r ≥ 1,
    {s : ℕ | 2 ≤ s ∧ s ≤ 2 ^ (2 * 3 ^ r) ∧ (s % 3 ^ r = 0 ∨ s % 3 ^ r = 1)}

/-- Definitional unfolding of `ruzsaTwoPowComplement`. -/
theorem ruzsaTwoPowComplement_def :
    ruzsaTwoPowComplement =
      {1} ∪ ⋃ r ≥ 1,
        {s : ℕ | 2 ≤ s ∧ s ≤ 2 ^ (2 * 3 ^ r) ∧ (s % 3 ^ r = 0 ∨ s % 3 ^ r = 1)} :=
  rfl

/-- Membership characterization for `ruzsaTwoPowComplement`. -/
theorem mem_ruzsaTwoPowComplement {s : ℕ} :
    s ∈ ruzsaTwoPowComplement ↔
      s = 1 ∨ ∃ r ≥ 1, 2 ≤ s ∧ s ≤ 2 ^ (2 * 3 ^ r) ∧ (s % 3 ^ r = 0 ∨ s % 3 ^ r = 1) := by
  simp only [ruzsaTwoPowComplement_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Set.mem_ofPred_eq, exists_prop]

@[simp]
theorem one_mem_ruzsaTwoPowComplement : 1 ∈ ruzsaTwoPowComplement :=
  mem_ruzsaTwoPowComplement.mpr (Or.inl rfl)

/-- Every element of `ruzsaTwoPowComplement` is at least `1`. -/
theorem pos_of_mem_ruzsaTwoPowComplement {s : ℕ} (hs : s ∈ ruzsaTwoPowComplement) : 1 ≤ s := by
  rcases mem_ruzsaTwoPowComplement.mp hs with rfl | ⟨_, _, hs2, _, _⟩ <;> omega

/-- `ruzsaTwoPowComplement` is a subset of `{n : ℕ | 1 ≤ n}`. -/
theorem ruzsaTwoPowComplement_subset_Ici_one :
    ruzsaTwoPowComplement ⊆ {n : ℕ | 1 ≤ n} :=
  fun _ hs ↦ pos_of_mem_ruzsaTwoPowComplement hs

@[simp]
theorem zero_notMem_ruzsaTwoPowComplement : 0 ∉ ruzsaTwoPowComplement := by
  intro h
  have := pos_of_mem_ruzsaTwoPowComplement h
  omega

/-! ### 2. Primitive root property of `2` modulo `3 ^ r` and additive representations -/

private lemma orderOf_two_zmod_nine : orderOf (2 : ZMod (3 ^ 2)) = (3 ^ 2).totient := by
  have htot : (3 ^ 2).totient = 6 := by
    rw [Nat.totient_prime_pow Nat.prime_three (by decide : 0 < 2)]
    decide
  rw [htot, orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨by decide, fun m hm6 hm0 ↦ ?_⟩
  interval_cases m <;> decide

private lemma orderOf_two_zmod_three_pow (r : ℕ) :
    orderOf (2 : ZMod (3 ^ r)) = (3 ^ r).totient :=
  ZMod.orderOf_natCast_prime_pow_eq_totient Nat.prime_three (by decide) orderOf_two_zmod_nine r

private lemma exists_two_pow_modEq_of_mod_three_ne_zero {r m : ℕ} (hr : 1 ≤ r) (hm : m % 3 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 * 3 ^ (r - 1) ∧
      ((2 ^ k : ℕ) : ZMod (3 ^ r)) = (m : ZMod (3 ^ r)) := by
  have hne : NeZero (3 ^ r) := ⟨pow_ne_zero r (by decide)⟩
  let L : ℕ := 2 * 3 ^ (r - 1)
  have htot : (3 ^ r).totient = L := by
    rw [Nat.totient_prime_pow Nat.prime_three (by omega)]
    ring
  have hcop2 : Nat.Coprime 2 (3 ^ r) :=
    Nat.Coprime.pow_right r (by decide : Nat.Coprime 2 3)
  have hndvd : ¬ 3 ∣ m := fun hdvd ↦ hm (Nat.mod_eq_zero_of_dvd hdvd)
  have hcopm : Nat.Coprime m (3 ^ r) :=
    Nat.Coprime.pow_right r ((Nat.prime_three.coprime_iff_not_dvd.mpr hndvd).symm)
  let u₂ : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime 2 hcop2
  let uₘ : (ZMod (3 ^ r))ˣ := ZMod.unitOfCoprime m hcopm
  have hu₂_ord : orderOf u₂ = L := by
    rw [← orderOf_units]
    simpa [u₂, htot] using orderOf_two_zmod_three_pow r
  have haux : ∀ {a b : ℕ}, 1 ≤ a → b ≤ L → a < b → u₂ ^ a ≠ u₂ ^ b := by
    intro a b ha hb hlt heq
    have hpow : u₂ ^ (b - a) = 1 := by
      apply mul_right_cancel (b := u₂ ^ a)
      rw [← pow_add, Nat.sub_add_cancel hlt.le, one_mul, heq.symm]
    have hdvd : L ∣ b - a := hu₂_ord ▸ orderOf_dvd_of_pow_eq_one hpow
    have hle : L ≤ b - a := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinj : Set.InjOn (fun k : ℕ ↦ u₂ ^ k) (Finset.Icc 1 L : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (haux hk₁.1 hk₂.2 hlt heq).elim
    · rfl
    · exact (haux hk₂.1 hk₁.2 hgt heq.symm).elim
  have hcard_img : ((Finset.Icc 1 L).image (fun k : ℕ ↦ u₂ ^ k)).card =
      Fintype.card (ZMod (3 ^ r))ˣ := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, ZMod.card_units_eq_totient, htot]
    omega
  have huniv : (Finset.Icc 1 L).image (fun k : ℕ ↦ u₂ ^ k) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard_img
  have hmem : uₘ ∈ (Finset.Icc 1 L).image (fun k : ℕ ↦ u₂ ^ k) := by
    rw [huniv]
    exact Finset.mem_univ uₘ
  rcases Finset.mem_image.mp hmem with ⟨k, hk, hk_eq⟩
  simp only [Finset.mem_Icc] at hk
  refine ⟨k, hk.1, hk.2, ?_⟩
  have hcoe := congrArg (fun u : (ZMod (3 ^ r))ˣ ↦ (u : ZMod (3 ^ r))) hk_eq
  simpa [u₂, uₘ] using hcoe

private lemma exists_three_pow_exponent_interval {n : ℕ} (hn : 5 ≤ n) :
    ∃ r : ℕ, 1 ≤ r ∧ 2 ^ (2 * 3 ^ (r - 1)) < n ∧ n ≤ 2 ^ (2 * 3 ^ r) := by
  classical
  have hex : ∃ r : ℕ, 1 ≤ r ∧ n ≤ 2 ^ (2 * 3 ^ r) := by
    refine ⟨n, by omega, ?_⟩
    have h1 : n < 3 ^ n := Nat.lt_pow_self (by decide : 1 < 3)
    have h2 : 2 * 3 ^ n < 2 ^ (2 * 3 ^ n) := Nat.lt_pow_self (by decide : 1 < 2)
    omega
  let r : ℕ := Nat.find hex
  obtain ⟨hr1, hr_ub⟩ := Nat.find_spec hex
  refine ⟨r, hr1, ?_, hr_ub⟩
  rcases eq_or_lt_of_le hr1 with hr_eq | hgt
  · change 2 ^ (2 * 3 ^ (Nat.find hex - 1)) < n
    rw [← hr_eq]
    omega
  · have hmin := Nat.find_min hex (m := r - 1) (by omega)
    push Not at hmin
    exact hmin (by omega)

/-- Every integer `n ≥ 5` can be represented as `2 ^ k + s` with `k ≥ 1` and
`s ∈ ruzsaTwoPowComplement`. -/
theorem exists_two_pow_add_mem_ruzsaTwoPowComplement {n : ℕ} (hn : 5 ≤ n) :
    ∃ k ≥ 1, ∃ s ∈ ruzsaTwoPowComplement, 2 ^ k + s = n := by
  obtain ⟨r, hr1, hgt, hle⟩ := exists_three_pow_exponent_interval hn
  by_cases hmod3 : n % 3 = 0
  · have hm3 : (n - 1) % 3 ≠ 0 := by omega
    obtain ⟨k, hk1, hkL, hk_mod⟩ := exists_two_pow_modEq_of_mod_three_ne_zero hr1 hm3
    have hpow_lt : 2 ^ k < n :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hkL) hgt
    let s : ℕ := n - 2 ^ k
    have hs_le : s ≤ 2 ^ (2 * 3 ^ r) := le_trans (Nat.sub_le n (2 ^ k)) hle
    refine ⟨k, hk1, s, ?_, Nat.add_sub_of_le hpow_lt.le⟩
    have hs1 : 1 ≤ s := Nat.sub_pos_of_lt hpow_lt
    rcases eq_or_lt_of_le hs1 with hseq | hs2
    · rw [← hseq]
      exact one_mem_ruzsaTwoPowComplement
    · refine mem_ruzsaTwoPowComplement.mpr (Or.inr ⟨r, hr1, hs2, hs_le, Or.inr ?_⟩)
      have heq_nat : 2 ^ k + s = (n - 1) + 1 := by
        have := Nat.add_sub_of_le hpow_lt.le
        omega
      have hz := congrArg (Nat.cast (R := ZMod (3 ^ r))) heq_nat
      rw [Nat.cast_add, Nat.cast_add, hk_mod] at hz
      have hs_zmod : (s : ZMod (3 ^ r)) = ((1 : ℕ) : ZMod (3 ^ r)) := add_left_cancel hz
      have hmod_eq : s ≡ 1 [MOD 3 ^ r] := (ZMod.natCast_eq_natCast_iff s 1 (3 ^ r)).mp hs_zmod
      have h3r : 3 ≤ 3 ^ r :=
        le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hr1)
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < 3 ^ r)] at hmod_eq
      exact hmod_eq
  · obtain ⟨k, hk1, hkL, hk_mod⟩ := exists_two_pow_modEq_of_mod_three_ne_zero hr1 hmod3
    have hpow_lt : 2 ^ k < n :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hkL) hgt
    let s : ℕ := n - 2 ^ k
    have hs_le : s ≤ 2 ^ (2 * 3 ^ r) := le_trans (Nat.sub_le n (2 ^ k)) hle
    refine ⟨k, hk1, s, ?_, Nat.add_sub_of_le hpow_lt.le⟩
    have hs1 : 1 ≤ s := Nat.sub_pos_of_lt hpow_lt
    rcases eq_or_lt_of_le hs1 with hseq | hs2
    · rw [← hseq]
      exact one_mem_ruzsaTwoPowComplement
    · refine mem_ruzsaTwoPowComplement.mpr (Or.inr ⟨r, hr1, hs2, hs_le, Or.inl ?_⟩)
      have heq_nat : 2 ^ k + s = n := Nat.add_sub_of_le hpow_lt.le
      have hz := congrArg (Nat.cast (R := ZMod (3 ^ r))) heq_nat
      rw [Nat.cast_add, hk_mod] at hz
      have hs_zmod : (s : ZMod (3 ^ r)) = 0 := by
        apply add_left_cancel (a := (n : ZMod (3 ^ r)))
        simpa using hz
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff s (3 ^ r)).mp hs_zmod)

/-! ### 3. Counting bound `S(x) = O(x / log x)` and Ruzsa's theorem -/

private def modZeroOneFinset (N M : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun s ↦ s % M = 0 ∨ s % M = 1

private lemma card_modZeroOneFinset_le {N M : ℕ} (hM : 3 ≤ M) :
    (modZeroOneFinset N M).card ≤ 2 * (N / M) := by
  let T : Finset (ℕ × ℕ) := Finset.Icc 1 (N / M) ×ˢ ({0, 1} : Finset ℕ)
  have hmaps : Set.MapsTo (fun s : ℕ ↦ (s / M, s % M))
      (modZeroOneFinset N M : Set ℕ) (T : Set (ℕ × ℕ)) := by
    intro s hs
    simp only [modZeroOneFinset, Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hs
    obtain ⟨⟨hs2, hsN⟩, hrem⟩ := hs
    have hdiv_pos : 1 ≤ s / M := by
      rcases Nat.eq_zero_or_pos (s / M) with hdiv0 | hpos
      · have hsm : s < M := (Nat.div_eq_zero_iff.mp hdiv0).resolve_left (by omega)
        rw [Nat.mod_eq_of_lt hsm] at hrem
        omega
      · exact hpos
    have hdiv_le : s / M ≤ N / M := Nat.div_le_div_right hsN
    simp only [T, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
    refine ⟨⟨hdiv_pos, hdiv_le⟩, ?_⟩
    rcases hrem with h0 | h1
    · simp [h0]
    · simp [h1]
  have hinj : Set.InjOn (fun s : ℕ ↦ (s / M, s % M)) (modZeroOneFinset N M : Set ℕ) := by
    intro s₁ _ s₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [← Nat.div_add_mod s₁ M, ← Nat.div_add_mod s₂ M, h1, h2]
  have hle := Finset.card_le_card_of_injOn (fun s : ℕ ↦ (s / M, s % M)) hmaps hinj
  have hcardT : T.card = 2 * (N / M) := by
    simp [T, Finset.card_product, Nat.card_Icc]
    omega
  omega

private noncomputable def ruzsaLevelTerm (r : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * 3 ^ r) / (3 : ℝ) ^ r

private lemma two_mul_ruzsaLevelTerm_le_succ (k : ℕ) :
    2 * ruzsaLevelTerm k ≤ ruzsaLevelTerm (k + 1) := by
  unfold ruzsaLevelTerm
  have hexp : 2 * 3 ^ (k + 1) = 2 * 3 ^ k + 4 * 3 ^ k := by ring
  have h4 : 4 ≤ 4 * 3 ^ k := by
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    omega
  have hpow4 : (16 : ℝ) ≤ (2 : ℝ) ^ (4 * 3 ^ k) := by
    calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (4 * 3 ^ k) := pow_le_pow_right₀ (by norm_num) h4
  have hpow_pos : 0 < (2 : ℝ) ^ (2 * 3 ^ k) := by positivity
  have h3_pos : 0 < (3 : ℝ) ^ k := by positivity
  rw [hexp, pow_add, pow_succ, ← mul_div_assoc, div_le_div_iff₀ h3_pos (by positivity)]
  nlinarith [mul_pos hpow_pos h3_pos]

private lemma sum_Icc_ruzsaLevelTerm_le (k : ℕ) :
    ∑ r ∈ Finset.Icc 1 k, ruzsaLevelTerm r ≤ 2 * ruzsaLevelTerm k := by
  induction k with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty]
    unfold ruzsaLevelTerm
    positivity
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hins, Finset.sum_insert hnot]
    have hstep := two_mul_ruzsaLevelTerm_le_succ m
    linarith

private lemma sum_range_inv_three_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((3 : ℝ) ^ j)⁻¹ ≤ 3 / 2 := by
  have hident : (∑ j ∈ Finset.range m, ((3 : ℝ) ^ j)⁻¹) * (2 / 3) = 1 - ((3 : ℝ) ^ m)⁻¹ := by
    induction m with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ, mul_inv]
      ring
  have hnonneg : 0 ≤ ((3 : ℝ) ^ m)⁻¹ := by positivity
  linarith

private lemma sum_Icc_inv_three_pow_le {R M : ℕ} (hR : 1 ≤ R) :
    ∑ r ∈ Finset.Icc R M, ((3 : ℝ) ^ r)⁻¹ ≤ 1 / (2 * (3 : ℝ) ^ (R - 1)) := by
  by_cases hRM : R ≤ M
  · have hmap : Finset.Icc R M =
        (Finset.range (M + 1 - R)).map ⟨fun j ↦ R + j, add_right_injective R⟩ := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨r - R, by omega, by omega⟩, fun ⟨j, hj, hr⟩ ↦ by omega⟩
    rw [hmap, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hpull : ∑ j ∈ Finset.range (M + 1 - R), ((3 : ℝ) ^ (R + j))⁻¹ =
        ((3 : ℝ) ^ R)⁻¹ * ∑ j ∈ Finset.range (M + 1 - R), ((3 : ℝ) ^ j)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add, mul_inv]
    rw [hpull]
    have hsum := sum_range_inv_three_pow_le (M + 1 - R)
    have hR_pow : (3 : ℝ) ^ R = 3 * (3 : ℝ) ^ (R - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hR]
      rw [pow_succ]
      ring
    have hpos : 0 < (3 : ℝ) ^ (R - 1) := by positivity
    calc ((3 : ℝ) ^ R)⁻¹ * ∑ j ∈ Finset.range (M + 1 - R), ((3 : ℝ) ^ j)⁻¹
        ≤ ((3 : ℝ) ^ R)⁻¹ * (3 / 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 / (2 * (3 : ℝ) ^ (R - 1)) := by
          rw [hR_pow]
          field_simp
  · have hempty : Finset.Icc R M = ∅ := Finset.Icc_eq_empty hRM
    rw [hempty, Finset.sum_empty]
    positivity

private lemma natCount_ruzsaTwoPowComplement_le {X : ℕ} (hX : 5 ≤ X) :
    ∃ R : ℕ, 1 ≤ R ∧ X ≤ 2 ^ (2 * 3 ^ R) ∧
      (ruzsaTwoPowComplement.natCount X : ℝ) ≤ 1 + 5 * (X : ℝ) / (3 : ℝ) ^ (R - 1) := by
  obtain ⟨R, hR1, hgt, hle⟩ := exists_three_pow_exponent_interval hX
  refine ⟨R, hR1, hle, ?_⟩
  let F₁ : Finset ℕ :=
    (Finset.Icc 1 (R - 1)).biUnion fun r ↦ modZeroOneFinset (2 ^ (2 * 3 ^ r)) (3 ^ r)
  let F₂ : Finset ℕ :=
    (Finset.Icc R X).biUnion fun r ↦ modZeroOneFinset X (3 ^ r)
  let F : Finset ℕ := ({1} : Finset ℕ) ∪ F₁ ∪ F₂
  have hsub : ruzsaTwoPowComplement ∩ Set.Iic X ⊆ (F : Set ℕ) := by
    intro s ⟨hs, hsX⟩
    simp only [Set.mem_Iic] at hsX
    rcases mem_ruzsaTwoPowComplement.mp hs with rfl | ⟨r, hr1, hs2, hsr, hrem⟩
    · simp [F]
    · by_cases hrR : r ≤ R - 1
      · have hmemF₁ : s ∈ F₁ := by
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrR⟩, ?_⟩
          simp only [modZeroOneFinset, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hs2, hsr⟩, hrem⟩
        simp [F, hmemF₁]
      · have hRr : R ≤ r := by omega
        have h3r_le_s : 3 ^ r ≤ s := by
          by_contra hslt
          rw [Nat.mod_eq_of_lt (Nat.lt_of_not_le hslt)] at hrem
          omega
        have hr_le_X : r ≤ X :=
          le_trans (Nat.lt_pow_self (by decide : 1 < 3)).le (le_trans h3r_le_s hsX)
        have hmemF₂ : s ∈ F₂ := by
          refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hRr, hr_le_X⟩, ?_⟩
          simp only [modZeroOneFinset, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hs2, hsX⟩, hrem⟩
        simp [F, hmemF₂]
  have hncard_le : ruzsaTwoPowComplement.natCount X ≤ F.card := by
    rw [Set.natCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub F.finite_toSet
  have hcardF : F.card ≤ 1 + F₁.card + F₂.card := by
    calc F.card ≤ (({1} : Finset ℕ) ∪ F₁).card + F₂.card := Finset.card_union_le _ _
      _ ≤ ({1} : Finset ℕ).card + F₁.card + F₂.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ = 1 + F₁.card + F₂.card := by simp
  have hF₁ : (F₁.card : ℝ) ≤ 4 * (X : ℝ) / (3 : ℝ) ^ (R - 1) := by
    have h1 : F₁.card ≤
        ∑ r ∈ Finset.Icc 1 (R - 1), (modZeroOneFinset (2 ^ (2 * 3 ^ r)) (3 ^ r)).card :=
      Finset.card_biUnion_le
    have h2 : (∑ r ∈ Finset.Icc 1 (R - 1),
          ((modZeroOneFinset (2 ^ (2 * 3 ^ r)) (3 ^ r)).card : ℝ)) ≤
        ∑ r ∈ Finset.Icc 1 (R - 1), 2 * ruzsaLevelTerm r := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have h3r : 3 ≤ 3 ^ r :=
        le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hr1)
      have hc : ((modZeroOneFinset (2 ^ (2 * 3 ^ r)) (3 ^ r)).card : ℝ) ≤
          2 * ((2 ^ (2 * 3 ^ r) / 3 ^ r : ℕ) : ℝ) := by
        exact_mod_cast card_modZeroOneFinset_le h3r
      have hdiv : ((2 ^ (2 * 3 ^ r) / 3 ^ r : ℕ) : ℝ) ≤ ruzsaLevelTerm r := by
        unfold ruzsaLevelTerm
        have h := Nat.cast_div_le (m := 2 ^ (2 * 3 ^ r)) (n := 3 ^ r) (α := ℝ)
        push_cast at h
        exact h
      linarith
    have h3 : ∑ r ∈ Finset.Icc 1 (R - 1), 2 * ruzsaLevelTerm r ≤
        4 * ruzsaLevelTerm (R - 1) := by
      rw [← Finset.mul_sum]
      linarith [sum_Icc_ruzsaLevelTerm_le (R - 1)]
    have h4 : 4 * ruzsaLevelTerm (R - 1) ≤ 4 * (X : ℝ) / (3 : ℝ) ^ (R - 1) := by
      unfold ruzsaLevelTerm
      have hpow_le : ((2 ^ (2 * 3 ^ (R - 1)) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hgt.le
      rw [Nat.cast_pow, Nat.cast_ofNat] at hpow_le
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h1r : (F₁.card : ℝ) ≤
        ∑ r ∈ Finset.Icc 1 (R - 1), ((modZeroOneFinset (2 ^ (2 * 3 ^ r)) (3 ^ r)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hF₂ : (F₂.card : ℝ) ≤ (X : ℝ) / (3 : ℝ) ^ (R - 1) := by
    have h1 : F₂.card ≤ ∑ r ∈ Finset.Icc R X, (modZeroOneFinset X (3 ^ r)).card :=
      Finset.card_biUnion_le
    have h2 : (∑ r ∈ Finset.Icc R X, ((modZeroOneFinset X (3 ^ r)).card : ℝ)) ≤
        ∑ r ∈ Finset.Icc R X, 2 * (X : ℝ) * ((3 : ℝ) ^ r)⁻¹ := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr1 : 1 ≤ r := le_trans hR1 (Finset.mem_Icc.mp hr).1
      have h3r : 3 ≤ 3 ^ r :=
        le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hr1)
      have hc : ((modZeroOneFinset X (3 ^ r)).card : ℝ) ≤ 2 * ((X / 3 ^ r : ℕ) : ℝ) := by
        exact_mod_cast card_modZeroOneFinset_le h3r
      have hdiv : ((X / 3 ^ r : ℕ) : ℝ) ≤ (X : ℝ) * ((3 : ℝ) ^ r)⁻¹ := by
        rw [← div_eq_mul_inv]
        have h := Nat.cast_div_le (m := X) (n := 3 ^ r) (α := ℝ)
        push_cast at h
        exact h
      linarith
    have h3 : ∑ r ∈ Finset.Icc R X, 2 * (X : ℝ) * ((3 : ℝ) ^ r)⁻¹ ≤
        (X : ℝ) / (3 : ℝ) ^ (R - 1) := by
      rw [← Finset.mul_sum]
      calc 2 * (X : ℝ) * ∑ r ∈ Finset.Icc R X, ((3 : ℝ) ^ r)⁻¹
          ≤ 2 * (X : ℝ) * (1 / (2 * (3 : ℝ) ^ (R - 1))) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_three_pow_le hR1) (by positivity)
        _ = (X : ℝ) / (3 : ℝ) ^ (R - 1) := by
            have : (3 : ℝ) ^ (R - 1) ≠ 0 := by positivity
            field_simp
    have h1r : (F₂.card : ℝ) ≤
        ∑ r ∈ Finset.Icc R X, ((modZeroOneFinset X (3 ^ r)).card : ℝ) := by
      exact_mod_cast h1
    linarith
  have htot : (ruzsaTwoPowComplement.natCount X : ℝ) ≤ 1 + (F₁.card : ℝ) + (F₂.card : ℝ) := by
    exact_mod_cast le_trans hncard_le hcardF
  calc (ruzsaTwoPowComplement.natCount X : ℝ)
      ≤ 1 + (4 * (X : ℝ) / (3 : ℝ) ^ (R - 1)) + (X : ℝ) / (3 : ℝ) ^ (R - 1) := by linarith
    _ = 1 + 5 * (X : ℝ) / (3 : ℝ) ^ (R - 1) := by ring

/-- Uniform `O(x / log x)` upper bound on the real counting function of
`ruzsaTwoPowComplement` for all `x ≥ 2`. -/
theorem exists_realCount_ruzsaTwoPowComplement_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (ruzsaTwoPowComplement.realCount x : ℝ) ≤ C * (x / Real.log x) := by
  let C : ℝ := max (1 + 45 * Real.log 2) (3 * Real.log 5)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hquot_nonneg : 0 ≤ x / Real.log x := by positivity
  by_cases hx5 : 5 ≤ x
  · rw [Set.realCount_eq_natCount_floor _ (by linarith)]
    let X : ℕ := ⌊x⌋₊
    have hX5 : 5 ≤ X := Nat.le_floor (by exact_mod_cast hx5)
    have hXx : (X : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt_X1 : x < (X : ℝ) + 1 := Nat.lt_floor_add_one x
    obtain ⟨R, hR1, hX_le, hcnt⟩ := natCount_ruzsaTwoPowComplement_le hX5
    have hx_le_pow : x ≤ (2 : ℝ) ^ (9 * 3 ^ (R - 1)) := by
      have hX_real : (X : ℝ) ≤ (2 : ℝ) ^ (2 * 3 ^ R) := by exact_mod_cast hX_le
      have h1 : x ≤ 2 * (X : ℝ) := by
        have : (5 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX5
        linarith
      have h2 : 2 * (2 : ℝ) ^ (2 * 3 ^ R) = (2 : ℝ) ^ (2 * 3 ^ R + 1) := by
        rw [pow_succ']
      have hexp : 2 * 3 ^ R + 1 ≤ 9 * 3 ^ (R - 1) := by
        have h3R : 3 ^ R = 3 * 3 ^ (R - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hR1]
          rw [pow_succ']
        have hpos : 1 ≤ 3 ^ (R - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      calc x ≤ 2 * (X : ℝ) := h1
        _ ≤ 2 * (2 : ℝ) ^ (2 * 3 ^ R) := by linarith
        _ = (2 : ℝ) ^ (2 * 3 ^ R + 1) := h2
        _ ≤ (2 : ℝ) ^ (9 * 3 ^ (R - 1)) := pow_le_pow_right₀ (by norm_num) hexp
    have hlog_bound : Real.log x ≤ 9 * (3 : ℝ) ^ (R - 1) * Real.log 2 := by
      have h := Real.log_le_log (by linarith) hx_le_pow
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have h3_pos : 0 < (3 : ℝ) ^ (R - 1) := by positivity
    have hterm : (X : ℝ) / (3 : ℝ) ^ (R - 1) ≤ 9 * Real.log 2 * (x / Real.log x) := by
      rw [div_le_iff₀ h3_pos]
      calc (X : ℝ) ≤ x := hXx
        _ = (x / Real.log x) * Real.log x := by field_simp
        _ ≤ (x / Real.log x) * (9 * (3 : ℝ) ^ (R - 1) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlog_bound hquot_nonneg
        _ = 9 * Real.log 2 * (x / Real.log x) * (3 : ℝ) ^ (R - 1) := by ring
    have hone : 1 ≤ x / Real.log x := by
      rw [one_le_div hlogx_pos]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    calc (ruzsaTwoPowComplement.natCount X : ℝ)
        ≤ 1 + 5 * ((X : ℝ) / (3 : ℝ) ^ (R - 1)) := by ring_nf at hcnt ⊢; linarith
      _ ≤ (x / Real.log x) + 5 * (9 * Real.log 2 * (x / Real.log x)) := by linarith
      _ = (1 + 45 * Real.log 2) * (x / Real.log x) := by ring
      _ ≤ C * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hquot_nonneg
  · have hx_lt5 : x < 5 := not_le.mp hx5
    have hcnt_le6 : (ruzsaTwoPowComplement.realCount x : ℝ) ≤ 6 := by
      have h1 : ruzsaTwoPowComplement.realCount x ≤ ruzsaTwoPowComplement.realCount (5 : ℕ) :=
        Set.realCount_mono _ (by norm_num; linarith)
      rw [Set.realCount_natCast] at h1
      have h2 : ruzsaTwoPowComplement.natCount 5 ≤ 6 := Set.natCount_le_add_one _ 5
      exact_mod_cast le_trans h1 h2
    have hlog_le : Real.log x ≤ Real.log 5 := Real.log_le_log (by linarith) hx_lt5.le
    have h6_le : 6 ≤ (3 * Real.log 5) * (x / Real.log x) := by
      rw [← mul_div_assoc, le_div_iff₀ hlogx_pos]
      nlinarith
    calc (ruzsaTwoPowComplement.realCount x : ℝ) ≤ 6 := hcnt_le6
      _ ≤ (3 * Real.log 5) * (x / Real.log x) := h6_le
      _ ≤ C * (x / Real.log x) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hquot_nonneg

/-- Asymptotic `O(x / log x)` upper bound for the counting function of `ruzsaTwoPowComplement`. -/
theorem isBigO_realCount_ruzsaTwoPowComplement :
    (fun x : ℝ ↦ (ruzsaTwoPowComplement.realCount x : ℝ)) =O[Filter.atTop]
      fun x : ℝ ↦ x / Real.log x := by
  obtain ⟨C, _, hC⟩ := exists_realCount_ruzsaTwoPowComplement_le
  refine IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hC x hx

/-- **Ruzsa's theorem on additive complements of powers of two.**
There exists a subset `S` of positive integers with counting function `S(x) = O(x / log x)` such
that every sufficiently large natural number has the form `2 ^ k + s` with `k ≥ 1` and `s ∈ S`. -/
theorem ruzsa_two_pow_additive_complement :
    ∃ S : Set ℕ, S ⊆ {n : ℕ | 1 ≤ n} ∧
      ((fun x : ℝ ↦ (S.realCount x : ℝ)) =O[Filter.atTop] fun x : ℝ ↦ x / Real.log x) ∧
      ∀ᶠ n : ℕ in Filter.atTop, ∃ k ≥ 1, ∃ s ∈ S, 2 ^ k + s = n := by
  refine ⟨ruzsaTwoPowComplement, ruzsaTwoPowComplement_subset_Ici_one,
    isBigO_realCount_ruzsaTwoPowComplement, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 5] with n hn
  exact exists_two_pow_add_mem_ruzsaTwoPowComplement hn

/-! ### 4. Complete complement to `{0} ∪ {2 ^ k : k ∈ ℕ}` and lacunary base enumeration -/

/-- The base set `{0} ∪ {2 ^ k : k ∈ ℕ}` consisting of `0` together with all powers of `2`. -/
def zeroUnionTwoPow : Set ℕ :=
  {0} ∪ {b : ℕ | ∃ k : ℕ, 2 ^ k = b}

/-- Definitional unfolding of `zeroUnionTwoPow`. -/
theorem zeroUnionTwoPow_def :
    zeroUnionTwoPow = {0} ∪ {b : ℕ | ∃ k : ℕ, 2 ^ k = b} :=
  rfl

/-- Membership characterization for `zeroUnionTwoPow`. -/
theorem mem_zeroUnionTwoPow {b : ℕ} :
    b ∈ zeroUnionTwoPow ↔ b = 0 ∨ ∃ k : ℕ, 2 ^ k = b := by
  simp [zeroUnionTwoPow_def]

@[simp]
theorem zero_mem_zeroUnionTwoPow : 0 ∈ zeroUnionTwoPow :=
  mem_zeroUnionTwoPow.mpr (Or.inl rfl)

@[simp]
theorem two_pow_mem_zeroUnionTwoPow (k : ℕ) : 2 ^ k ∈ zeroUnionTwoPow :=
  mem_zeroUnionTwoPow.mpr (Or.inr ⟨k, rfl⟩)

/-- `zeroUnionTwoPow` is infinite. -/
theorem infinite_zeroUnionTwoPow : zeroUnionTwoPow.Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by decide : 2 ≤ 2))
    two_pow_mem_zeroUnionTwoPow

/-- Uniform `O(log x)` upper bound on the counting function of `zeroUnionTwoPow` for `x ≥ 2`. -/
theorem exists_realCount_zeroUnionTwoPow_le :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x → (zeroUnionTwoPow.realCount x : ℝ) ≤ C * Real.log x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / Real.log 2, by positivity, fun x hx ↦ ?_⟩
  rw [Set.realCount_eq_natCount_floor _ (by linarith)]
  let K : ℕ := ⌊Real.log x / Real.log 2⌋₊
  let F : Finset ℕ := insert 0 ((Finset.range (K + 1)).image (fun k : ℕ ↦ 2 ^ k))
  have hsub : zeroUnionTwoPow ∩ Set.Iic ⌊x⌋₊ ⊆ (F : Set ℕ) := by
    intro b ⟨hb, hbx⟩
    simp only [Set.mem_Iic] at hbx
    rcases mem_zeroUnionTwoPow.mp hb with rfl | ⟨k, rfl⟩
    · simp [F]
    · have hpow_le : (2 : ℝ) ^ k ≤ x := by
        calc (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by norm_cast
          _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hbx
          _ ≤ x := Nat.floor_le (by linarith)
      have hk_real : (k : ℝ) ≤ Real.log x / Real.log 2 := by
        rw [le_div_iff₀ hlog2]
        have h := Real.log_le_log (by positivity) hpow_le
        rwa [Real.log_pow] at h
      have hkK : k < K + 1 := Nat.lt_succ_of_le (Nat.le_floor hk_real)
      simp only [F, Finset.coe_insert, Finset.coe_image, Finset.coe_range, Set.mem_insert_iff,
        Set.mem_image, Set.mem_Iio]
      exact Or.inr ⟨k, hkK, rfl⟩
  have hcnt : zeroUnionTwoPow.natCount ⌊x⌋₊ ≤ K + 2 := by
    have h1 : zeroUnionTwoPow.natCount ⌊x⌋₊ ≤ F.card := by
      rw [Set.natCount_def, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard hsub F.finite_toSet
    have h2 : F.card ≤ K + 2 := by
      calc F.card ≤ ((Finset.range (K + 1)).image (fun k : ℕ ↦ 2 ^ k)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (K + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = K + 2 := by rw [Finset.card_range]
    exact le_trans h1 h2
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hK_le : (K : ℝ) ≤ Real.log x / Real.log 2 :=
    Nat.floor_le (div_nonneg (le_trans hlog2.le hlogx_ge) hlog2.le)
  have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx_ge
  calc (zeroUnionTwoPow.natCount ⌊x⌋₊ : ℝ)
      ≤ (K : ℝ) + 2 := by exact_mod_cast hcnt
    _ ≤ Real.log x / Real.log 2 + 2 * (Real.log x / Real.log 2) := by linarith
    _ = (3 / Real.log 2) * Real.log x := by ring

/-- Asymptotic `O(log x)` bound on the counting function of `zeroUnionTwoPow`. -/
theorem realCount_zeroUnionTwoPow_isBigO :
    (fun x : ℝ ↦ (zeroUnionTwoPow.realCount x : ℝ)) =O[Filter.atTop] Real.log := by
  obtain ⟨C, _, hC⟩ := exists_realCount_zeroUnionTwoPow_le
  refine IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog.le]
  exact hC x hx

private lemma sq_le_two_pow {k : ℕ} (hk : 4 ≤ k) : k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hlin : 2 * m + 1 ≤ m ^ 2 := by nlinarith
    calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
      _ ≤ m ^ 2 + m ^ 2 := by omega
      _ = 2 * m ^ 2 := by ring
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by rw [pow_succ']

/-- Adjoining finitely many initial natural numbers to Ruzsa's set produces an infinite subset
`S ⊆ ℕ` forming a complete additive complement `zeroUnionTwoPow + S = Set.univ` with
`S(x) = O(x / log x)` and `B(x) S(x) = O(x)`. -/
theorem exists_complete_complement_zeroUnionTwoPow :
    ∃ S : Set ℕ,
      zeroUnionTwoPow + S = Set.univ ∧
      ((fun x : ℝ ↦ (S.realCount x : ℝ)) =O[Filter.atTop] fun x : ℝ ↦ x / Real.log x) ∧
      ((fun x : ℝ ↦ (zeroUnionTwoPow.realCount x : ℝ) * (S.realCount x : ℝ)) =O[Filter.atTop]
        fun x : ℝ ↦ x) ∧
      S.Infinite := by
  obtain ⟨S₀, _, hS₀_bigO, hS₀_ev⟩ := ruzsa_two_pow_additive_complement
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hS₀_ev
  let S : Set ℕ := S₀ ∪ Set.Iio N₀
  have hsum : zeroUnionTwoPow + S = Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true, Set.mem_add]
    by_cases hn : n < N₀
    · exact ⟨0, zero_mem_zeroUnionTwoPow, n, Or.inr hn, zero_add n⟩
    · obtain ⟨k, _, s, hs, hks⟩ := hN₀ n (not_lt.mp hn)
      exact ⟨2 ^ k, two_pow_mem_zeroUnionTwoPow k, s, Or.inl hs, hks⟩
  have hS_bigO :
      (fun x : ℝ ↦ (S.realCount x : ℝ)) =O[Filter.atTop] fun x : ℝ ↦ x / Real.log x := by
    obtain ⟨c₀, _, hc₀⟩ := hS₀_bigO.exists_pos
    rw [isBigOWith_iff] at hc₀
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hc₀
    refine IsBigO.of_bound (c₀ + (N₀ : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop (max X₀ 2)] with x hx
    have hxX₀ : X₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hS₀_le : (S₀.realCount x : ℝ) ≤ c₀ * (x / Real.log x) := by
      have h := hX₀ x hxX₀
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ x / Real.log x)] at h
    have hsub_cnt : S.realCount x ≤ S₀.realCount x + N₀ := by
      rw [Set.realCount_eq_natCount_floor S (by linarith),
        Set.realCount_eq_natCount_floor S₀ (by linarith), Set.natCount_def, Set.natCount_def]
      have hinc : S ∩ Set.Iic ⌊x⌋₊ ⊆ (S₀ ∩ Set.Iic ⌊x⌋₊) ∪ (Finset.range N₀ : Set ℕ) := by
        intro m ⟨hmS, hmx⟩
        rcases hmS with hmS₀ | hmN₀
        · exact Or.inl ⟨hmS₀, hmx⟩
        · exact Or.inr (by simpa using hmN₀)
      have hfin1 : (S₀ ∩ Set.Iic ⌊x⌋₊).Finite :=
        (Set.finite_Iic ⌊x⌋₊).subset Set.inter_subset_right
      have hfin2 : (Finset.range N₀ : Set ℕ).Finite := (Finset.range N₀).finite_toSet
      calc (S ∩ Set.Iic ⌊x⌋₊).ncard
          ≤ ((S₀ ∩ Set.Iic ⌊x⌋₊) ∪ (Finset.range N₀ : Set ℕ)).ncard :=
            Set.ncard_le_ncard hinc (hfin1.union hfin2)
        _ ≤ (S₀ ∩ Set.Iic ⌊x⌋₊).ncard + (Finset.range N₀ : Set ℕ).ncard :=
            Set.ncard_union_le _ _
        _ = (S₀ ∩ Set.Iic ⌊x⌋₊).ncard + N₀ := by rw [Set.ncard_coe_finset, Finset.card_range]
    have hone : 1 ≤ x / Real.log x := by
      rw [one_le_div hlog_pos]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    have hcnt_real : (S.realCount x : ℝ) ≤ (S₀.realCount x : ℝ) + (N₀ : ℝ) := by
      exact_mod_cast hsub_cnt
    calc (S.realCount x : ℝ)
        ≤ c₀ * (x / Real.log x) + (N₀ : ℝ) * 1 := by linarith
      _ ≤ c₀ * (x / Real.log x) + (N₀ : ℝ) * (x / Real.log x) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg N₀)) _
      _ = (c₀ + (N₀ : ℝ)) * (x / Real.log x) := by ring
  have hprod_bigO :
      (fun x : ℝ ↦ (zeroUnionTwoPow.realCount x : ℝ) * (S.realCount x : ℝ)) =O[Filter.atTop]
        fun x : ℝ ↦ x := by
    obtain ⟨cB, hcB_pos, hcB⟩ := exists_realCount_zeroUnionTwoPow_le
    obtain ⟨cS, hcS_pos, hcS⟩ := hS_bigO.exists_pos
    rw [isBigOWith_iff] at hcS
    obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hcS
    refine IsBigO.of_bound (cB * cS) ?_
    filter_upwards [Filter.eventually_ge_atTop (max X₁ 2)] with x hx
    have hxX₁ : X₁ ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    have hB : (zeroUnionTwoPow.realCount x : ℝ) ≤ cB * Real.log x := hcB x hx2
    have hS : (S.realCount x : ℝ) ≤ cS * (x / Real.log x) := by
      have h := hX₁ x hxX₁
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (by positivity : 0 ≤ x / Real.log x)] at h
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
    calc (zeroUnionTwoPow.realCount x : ℝ) * (S.realCount x : ℝ)
        ≤ (cB * Real.log x) * (cS * (x / Real.log x)) :=
          mul_le_mul hB hS (Nat.cast_nonneg _) (by positivity)
      _ = (cB * cS) * x := by
          have : Real.log x ≠ 0 := hlog_pos.ne'
          field_simp
  have hS_inf : S.Infinite := by
    intro hfin
    let K : ℕ := S.ncard
    let m : ℕ := K + 4
    let n : ℕ := 2 ^ m
    have hB_fin : (zeroUnionTwoPow ∩ Set.Iic n).Finite :=
      (Set.finite_Iic n).subset Set.inter_subset_right
    have himg : (Set.univ : Set ℕ) ∩ Set.Iic n ⊆
        (fun p : ℕ × ℕ ↦ p.1 + p.2) '' ((zeroUnionTwoPow ∩ Set.Iic n) ×ˢ S) := by
      rw [← hsum]
      intro y ⟨hy, hyn⟩
      rcases Set.mem_add.mp hy with ⟨b, hb, s, hs, rfl⟩
      simp only [Set.mem_Iic] at hyn
      exact ⟨(b, s), ⟨⟨hb, Nat.le_of_add_right_le hyn⟩, hs⟩, rfl⟩
    have hncard_le : n + 1 ≤ zeroUnionTwoPow.natCount n * K := by
      have h1 : ((Set.univ : Set ℕ) ∩ Set.Iic n).ncard = n + 1 := by
        simpa [Set.natCount_def] using Set.natCount_univ n
      rw [← h1, Set.natCount_def]
      calc ((Set.univ : Set ℕ) ∩ Set.Iic n).ncard
          ≤ ((fun p : ℕ × ℕ ↦ p.1 + p.2) '' ((zeroUnionTwoPow ∩ Set.Iic n) ×ˢ S)).ncard :=
            Set.ncard_le_ncard himg ((hB_fin.prod hfin).image _)
        _ ≤ ((zeroUnionTwoPow ∩ Set.Iic n) ×ˢ S).ncard :=
            Set.ncard_image_le (hB_fin.prod hfin)
        _ = (zeroUnionTwoPow ∩ Set.Iic n).ncard * K :=
            Set.ncard_prod
    have hB_cnt : zeroUnionTwoPow.natCount n ≤ m + 2 := by
      let FB : Finset ℕ := insert 0 ((Finset.range (m + 1)).image (fun k : ℕ ↦ 2 ^ k))
      have hsubB : zeroUnionTwoPow ∩ Set.Iic n ⊆ (FB : Set ℕ) := by
        intro b ⟨hb, hbn⟩
        simp only [Set.mem_Iic] at hbn
        rcases mem_zeroUnionTwoPow.mp hb with rfl | ⟨k, rfl⟩
        · simp [FB]
        · have hkm : k ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbn
          simp only [FB, Finset.coe_insert, Finset.coe_image, Finset.coe_range,
            Set.mem_insert_iff, Set.mem_image, Set.mem_Iio]
          exact Or.inr ⟨k, Nat.lt_succ_of_le hkm, rfl⟩
      calc zeroUnionTwoPow.natCount n ≤ FB.card := by
            rw [Set.natCount_def, ← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard hsubB FB.finite_toSet
        _ ≤ ((Finset.range (m + 1)).image (fun k : ℕ ↦ 2 ^ k)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (Finset.range (m + 1)).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = m + 2 := by rw [Finset.card_range]
    have hub : n + 1 ≤ (m + 2) * K :=
      le_trans hncard_le (Nat.mul_le_mul_right K hB_cnt)
    have hsq : m ^ 2 ≤ n := sq_le_two_pow (by omega : 4 ≤ m)
    have hstrict : (m + 2) * K < m ^ 2 := by
      change (K + 6) * K < (K + 4) ^ 2
      nlinarith
    omega
  exact ⟨S, hsum, hS_bigO, hprod_bigO, hS_inf⟩

/-! ### 5. Explicit increasing enumeration and gap divergence for `{2 ^ b : b ∈ zeroUnionTwoPow}` -/

private def twoPowTowerSeq : ℕ → ℕ
  | 0 => 1
  | m + 1 => 2 ^ (2 ^ m)

private lemma strictMono_twoPowTowerSeq : StrictMono twoPowTowerSeq := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  cases n with
  | zero => decide
  | succ m =>
    dsimp [twoPowTowerSeq]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))

private lemma range_twoPowTowerSeq :
    Set.range twoPowTowerSeq = (fun b ↦ 2 ^ b) '' zeroUnionTwoPow := by
  ext a
  simp only [Set.mem_range, Set.mem_image, mem_zeroUnionTwoPow]
  constructor
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨0, Or.inl rfl, rfl⟩
    | succ m => exact ⟨2 ^ m, Or.inr ⟨m, rfl⟩, rfl⟩
  · rintro ⟨b, rfl | ⟨m, rfl⟩, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨m + 1, rfl⟩

/-- The image `{2 ^ b : b ∈ zeroUnionTwoPow}` is infinite. -/
theorem infinite_image_two_pow_zeroUnionTwoPow :
    ((fun b ↦ 2 ^ b) '' zeroUnionTwoPow).Infinite := by
  rw [← range_twoPowTowerSeq]
  exact Set.infinite_range_of_injective strictMono_twoPowTowerSeq.injective

/-- Every element of `{2 ^ b : b ∈ zeroUnionTwoPow}` is positive (`1 ≤ a`). -/
theorem pos_of_mem_image_two_pow_zeroUnionTwoPow {a : ℕ}
    (ha : a ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) : 1 ≤ a := by
  rcases ha with ⟨b, _, rfl⟩
  exact Nat.one_le_pow b 2 (by decide)

private lemma twoPowTowerSeq_eq_nth (n : ℕ) :
    twoPowTowerSeq n = Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) n := by
  let p : ℕ → Prop := (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow)
  have hinf : (Set.ofPred p).Infinite := infinite_image_two_pow_zeroUnionTwoPow
  have hdom : {k : ℕ | ∀ hf : (Set.ofPred p).Finite, k < hf.toFinset.card} = Set.univ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hf
    exact (hinf hf).elim
  have hsurj : Set.SurjOn twoPowTowerSeq
      {k : ℕ | ∀ hf : (Set.ofPred p).Finite, k < hf.toFinset.card} (Set.ofPred p) := by
    rw [hdom, Set.SurjOn, Set.image_univ, range_twoPowTowerSeq]
    exact Set.Subset.rfl
  have hmaps : Set.MapsTo twoPowTowerSeq
      {k : ℕ | ∀ hf : (Set.ofPred p).Finite, k < hf.toFinset.card} (Set.ofPred p) := by
    intro k _
    change twoPowTowerSeq k ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow
    rw [← range_twoPowTowerSeq]
    exact Set.mem_range_self k
  have hmono : StrictMonoOn twoPowTowerSeq
      {k : ℕ | ∀ hf : (Set.ofPred p).Finite, k < hf.toFinset.card} :=
    strictMono_twoPowTowerSeq.strictMonoOn _
  have heq := Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn twoPowTowerSeq hsurj hmaps hmono
  exact heq (by rw [hdom]; trivial)

/-- The `0`-th element in the increasing enumeration of `{2 ^ b : b ∈ zeroUnionTwoPow}` is `1`. -/
theorem nth_image_two_pow_zeroUnionTwoPow_zero :
    Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) 0 = 1 :=
  (twoPowTowerSeq_eq_nth 0).symm

/-- For every `m : ℕ`, the `(m + 1)`-th element (`0`-indexed) in the increasing enumeration of
`{2 ^ b : b ∈ zeroUnionTwoPow}` is `2 ^ (2 ^ m)`. -/
theorem nth_image_two_pow_zeroUnionTwoPow_succ (m : ℕ) :
    Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) (m + 1) = 2 ^ (2 ^ m) :=
  (twoPowTowerSeq_eq_nth (m + 1)).symm

/-- `1`-indexed formula `a_n = 2 ^ (2 ^ (n - 2))` for `n ≥ 2` in the increasing enumeration of
`{2 ^ b : b ∈ zeroUnionTwoPow}`. -/
theorem nth_image_two_pow_zeroUnionTwoPow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) (n - 1) = 2 ^ (2 ^ (n - 2)) := by
  have hn1 : n - 1 = (n - 2) + 1 := by omega
  rw [hn1, nth_image_two_pow_zeroUnionTwoPow_succ]

/-- `1`-indexed super-polynomial consecutive gap divergence
`(log a_{n + 1} - log a_n) / log n → +∞` (where `a_n = Nat.nth ... (n - 1)`) for the increasing
enumeration of `{2 ^ b : b ∈ zeroUnionTwoPow}`. -/
theorem tendsto_log_nth_image_two_pow_zeroUnionTwoPow_one_indexed :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) n) -
          Real.log (Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) (n - 1))) /
        Real.log (n : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_ge (max 0 B / Real.log 2 + 5)
  refine ⟨max 6 M, fun n hn ↦ ?_⟩
  have hn6 : 6 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hn_eq : Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) n = 2 ^ (2 ^ (n - 1)) := by
    have hns : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hns]
    exact nth_image_two_pow_zeroUnionTwoPow_succ (n - 1)
  have hn1_eq : Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) (n - 1) = 2 ^ (2 ^ (n - 2)) :=
    nth_image_two_pow_zeroUnionTwoPow_sub_one (by omega)
  rw [hn_eq, hn1_eq]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hdiff : ((2 : ℝ) ^ (n - 1) * Real.log 2 - (2 : ℝ) ^ (n - 2) * Real.log 2) =
      (2 : ℝ) ^ (n - 2) * Real.log 2 := by
    have hns : n - 1 = (n - 2) + 1 := by omega
    have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
      rw [hns, pow_succ']
    rw [hpow]
    ring
  rw [hdiff]
  have hk_sq : ((n - 2 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n - 2) := by
    exact_mod_cast sq_le_two_pow (by omega : 4 ≤ n - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hk_sq
  have hquad : ((n : ℝ) - 4) * (n : ℝ) ≤ ((n : ℝ) - 2) ^ 2 := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogn_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hdiv_ge : ((n : ℝ) - 4) * Real.log 2 ≤
      ((2 : ℝ) ^ (n - 2) * Real.log 2) / Real.log (n : ℝ) := by
    calc ((n : ℝ) - 4) * Real.log 2
        = (((n : ℝ) - 4) * (n : ℝ) * Real.log 2) / (n : ℝ) := by field_simp
      _ ≤ ((2 : ℝ) ^ (n - 2) * Real.log 2) / (n : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hn_pos.le
          exact mul_le_mul_of_nonneg_right (le_trans hquad hk_sq) hlog2.le
      _ ≤ ((2 : ℝ) ^ (n - 2) * Real.log 2) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogn_pos hlogn_le
  have hB_le : B ≤ ((n : ℝ) - 4) * Real.log 2 := by
    have hn_ge_M : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
    have h1 : max 0 B / Real.log 2 ≤ (n : ℝ) - 4 := by linarith
    have h2 : max 0 B ≤ ((n : ℝ) - 4) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    exact le_trans (le_max_right 0 B) h2
  exact le_trans hB_le hdiv_ge

/-- `0`-indexed super-polynomial consecutive gap divergence
`(log a_{n + 1} - log a_n) / log (n + 1) → +∞` (where `a_n = Nat.nth ... n`) for the increasing
enumeration of `{2 ^ b : b ∈ zeroUnionTwoPow}`. -/
theorem tendsto_log_nth_image_two_pow_zeroUnionTwoPow_zero_indexed :
    Filter.Tendsto
      (fun n : ℕ ↦
        (Real.log (Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) (n + 1)) -
          Real.log (Nat.nth (· ∈ (fun b ↦ 2 ^ b) '' zeroUnionTwoPow) n)) /
        Real.log (n + 1 : ℝ))
      Filter.atTop Filter.atTop := by
  have hcomp :=
    tendsto_log_nth_image_two_pow_zeroUnionTwoPow_one_indexed.comp (Filter.tendsto_add_atTop_nat 1)
  refine hcomp.congr fun n ↦ ?_
  dsimp [Function.comp]
  push_cast
  rfl

end Papers.arxiv_2606_18027
