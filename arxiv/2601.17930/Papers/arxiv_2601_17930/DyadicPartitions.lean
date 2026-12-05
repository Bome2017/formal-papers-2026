module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Falco, Daniela Falco-Pomares,
   Hermann G. Matthies, "A Rigorous and Self--Contained Proof of the Grover--Rudolph State
   Preparation Algorithm", arXiv:2601.17930 (v2), https://arxiv.org/abs/2601.17930. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic Partitions, Binary Indexing, and Probability Masses

This module formalizes the binary indexing, dyadic partition geometry, suffix extraction,
and dyadic probability masses from Sections 2.1, 2.5, and 3.1 of Falco, Falco-Pomares, and
Matthies (`arXiv:2601.17930v2`).

## Main declarations

- `bitsToNat`, `bitsToNat_def`, `bitsToNat_zero`, `bitsToNat_fin_zero`, `bitsToNat_cons`,
  `bitsToNat_lt`: little-endian evaluation of binary words `Fin m → Fin 2`.
- `natToBits`, `natToBits_def`, `natToBits_apply`, `natToBits_zero`, `natToBits_bitsToNat`,
  `bitsToNat_natToBits`, `natToBits_inj`, `binaryEquiv`, `binaryEquiv_def`,
  `binaryEquiv_apply`, `binaryEquiv_symm_apply`: length-`m` binary representation and equivalence
  `Fin (2 ^ m) ≃ (Fin m → Fin 2)`.
- `binary_shift_even`, `binary_shift_odd`, `binary_shift_add_two`: binary shift identities
  under doubling and parity offsets.
- `suffixWord`, `suffixWord_def`, `suffixWord_apply`, `suffixWord_self`,
  `suffixWord_cons_cast`, `suffix_extraction_nat`, `suffix_extraction_bits`,
  `suffix_extraction_floor`, `suffix_extraction_bits_floor`: suffix extraction on bitstrings and
  dyadic scaling.
- `dyadicPoint`, `dyadicInterval`, `wordInterval`, `dyadicInterval_refinement`,
  `dyadicInterval_inter_eq_singleton`, `wordInterval_refinement`,
  `wordInterval_inter_eq_singleton`, `intervalIntegral_dyadicInterval_refinement`,
  `setIntegral_wordInterval_refinement`: dyadic grid points, closed intervals, and integral
  additivity under refinement.
- `wordMass`, `wordMass_def`, `wordMass_eq_setIntegral`, `wordMass_cast`, `wordMass_fin_zero`,
  `wordMass_nonneg`, `wordMass_eq_add`, `wordMass_cons_zero_eq_zero`,
  `wordMass_cons_one_eq_zero`, `dyadicProb`, `dyadicProb_def`,
  `dyadicProb_eq_intervalIntegral`, `dyadicProb_eq_setIntegral`, `dyadicProb_nonneg`,
  `sum_dyadicProb_eq_one`: dyadic probability masses and target distribution normalization.

## Source correspondence

- Section 2.1 (`subsec:dyadic`): binary representation (`bitsToNat`, `natToBits`, `binaryEquiv`),
  dyadic grid points `dyadicPoint`, and dyadic intervals `dyadicInterval`.
- Section 2.5 (`subsec:binary-dyadic`): binary shift identities (`lem:binary-shift`), dyadic
  refinement (`cor:dyadic-refinement`), and suffix extraction via scaling
  (`lem:suffix-extraction`).
- Section 3.1 (`subsec:factorization`): word-indexed dyadic intervals `wordInterval`, dyadic
  probability masses `wordMass`, and target basis probabilities `dyadicProb`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_17930

/-! ### Binary Representations and Shift Identities -/

/-- Natural number encoded by a little-endian binary word `z : Fin m → Fin 2`, namely
`∑ j : Fin m, (z j).val * 2 ^ (j : ℕ)`. -/
def bitsToNat {m : ℕ} (z : Fin m → Fin 2) : ℕ :=
  ∑ j : Fin m, (z j).val * 2 ^ (j : ℕ)

theorem bitsToNat_def {m : ℕ} (z : Fin m → Fin 2) :
    bitsToNat z = ∑ j : Fin m, (z j).val * 2 ^ (j : ℕ) := rfl

@[simp]
theorem bitsToNat_zero {m : ℕ} : bitsToNat (0 : Fin m → Fin 2) = 0 := by
  simp [bitsToNat_def]

@[simp]
theorem bitsToNat_fin_zero (z : Fin 0 → Fin 2) : bitsToNat z = 0 := by
  simp [bitsToNat_def]

@[simp]
theorem bitsToNat_cons {m : ℕ} (b : Fin 2) (z : Fin m → Fin 2) :
    bitsToNat (Fin.cons b z) = b.val + 2 * bitsToNat z := by
  rw [bitsToNat_def, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ,
    pow_succ']
  rw [bitsToNat_def, Finset.mul_sum]
  refine congrArg (b.val + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

@[simp]
theorem bitsToNat_cast {m k : ℕ} (h : k = m) (w : Fin m → Fin 2) :
    bitsToNat (w ∘ Fin.cast h) = bitsToNat w := by
  subst h
  rfl

/-- Any little-endian `m`-bit word encodes a natural number strictly less than `2 ^ m`. -/
theorem bitsToNat_lt {m : ℕ} (z : Fin m → Fin 2) : bitsToNat z < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Fin.cons_self_tail z, bitsToNat_cons, pow_succ']
    have hb : (z 0).val < 2 := (z 0).isLt
    have ht : bitsToNat (Fin.tail z) < 2 ^ m := ih (Fin.tail z)
    omega

/-- Little-endian `m`-bit binary representation of a natural number `k`. -/
def natToBits (m k : ℕ) : Fin m → Fin 2 :=
  fun j ↦ ⟨(k / 2 ^ (j : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩

theorem natToBits_def (m k : ℕ) :
    natToBits m k = fun j ↦ ⟨(k / 2 ^ (j : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩ := rfl

@[simp]
theorem natToBits_apply (m k : ℕ) (j : Fin m) :
    (natToBits m k j).val = (k / 2 ^ (j : ℕ)) % 2 := rfl

@[simp]
theorem natToBits_zero (m : ℕ) : natToBits m 0 = 0 := by
  ext j
  simp

/-- Binary shift identity for even integers (`b_{ℓ+1}(2k) = 0 b_ℓ(k)`). -/
theorem binary_shift_even (ℓ k : ℕ) :
    natToBits (ℓ + 1) (2 * k) = Fin.cons 0 (natToBits ℓ k) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp
  · simp only [natToBits_apply, Fin.val_succ, Fin.cons_succ]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by decide)]

/-- Binary shift identity for odd integers (`b_{ℓ+1}(2k+1) = 1 b_ℓ(k)`). -/
theorem binary_shift_odd (ℓ k : ℕ) :
    natToBits (ℓ + 1) (2 * k + 1) = Fin.cons 1 (natToBits ℓ k) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [Nat.add_mod]
  · simp only [natToBits_apply, Fin.val_succ, Fin.cons_succ]
    have hdiv : (2 * k + 1) / 2 = k := by omega
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]

/-- Binary shift identity for `2k + 2` (`b_{ℓ+1}(2k+2) = 0 b_ℓ(k+1)`). -/
theorem binary_shift_add_two (ℓ k : ℕ) :
    natToBits (ℓ + 1) (2 * k + 2) = Fin.cons 0 (natToBits ℓ (k + 1)) := by
  have h : 2 * k + 2 = 2 * (k + 1) := by ring
  rw [h, binary_shift_even]

@[simp]
theorem natToBits_bitsToNat {m : ℕ} (z : Fin m → Fin 2) :
    natToBits m (bitsToNat z) = z := by
  induction m with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    rw [← Fin.cons_self_tail z, bitsToNat_cons]
    have h0 : (z 0).val = 0 ∨ (z 0).val = 1 := by omega
    rcases h0 with hb | hb
    · have hzero : z 0 = 0 := Fin.ext hb
      rw [hb, zero_add, binary_shift_even, ih (Fin.tail z), hzero]
    · have hone : z 0 = 1 := Fin.ext hb
      rw [hb, add_comm 1, binary_shift_odd, ih (Fin.tail z), hone]

/-- Converting a natural number `k < 2 ^ m` to `m` bits and back recovers `k`. -/
theorem bitsToNat_natToBits {m k : ℕ} (hk : k < 2 ^ m) :
    bitsToNat (natToBits m k) = k := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst hk
    simp
  | succ m ih =>
    rw [pow_succ'] at hk
    have hk2 : k / 2 < 2 ^ m := by omega
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · have hk_eq : k = 2 * (k / 2) := by omega
      conv_lhs => rw [hk_eq, binary_shift_even]
      simp [ih hk2, ← hk_eq]
    · have hk_eq : k = 2 * (k / 2) + 1 := by omega
      conv_lhs => rw [hk_eq, binary_shift_odd]
      rw [bitsToNat_cons, ih hk2]
      simp only [Fin.val_one]
      omega

/-- `natToBits m` is injective on `{k | k < 2 ^ m}`. -/
theorem natToBits_inj {m k₁ k₂ : ℕ} (hk₁ : k₁ < 2 ^ m) (hk₂ : k₂ < 2 ^ m)
    (h : natToBits m k₁ = natToBits m k₂) : k₁ = k₂ := by
  rw [← bitsToNat_natToBits hk₁, h, bitsToNat_natToBits hk₂]

/-- `bitsToNat` is injective on `Fin m → Fin 2`. -/
theorem bitsToNat_inj {m : ℕ} : Function.Injective (@bitsToNat m) := by
  intro z₁ z₂ h
  rw [← natToBits_bitsToNat z₁, h, natToBits_bitsToNat z₂]

/-- Canonical bijection between `Fin (2 ^ m)` and little-endian `m`-bit words `Fin m → Fin 2`. -/
def binaryEquiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → Fin 2) :=
  ⟨fun k ↦ natToBits m k.val, fun z ↦ ⟨bitsToNat z, bitsToNat_lt z⟩,
    fun k ↦ Fin.ext (bitsToNat_natToBits k.isLt), fun z ↦ natToBits_bitsToNat z⟩

theorem binaryEquiv_def (m : ℕ) :
    binaryEquiv m = ⟨fun k ↦ natToBits m k.val, fun z ↦ ⟨bitsToNat z, bitsToNat_lt z⟩,
      fun k ↦ Fin.ext (bitsToNat_natToBits k.isLt), fun z ↦ natToBits_bitsToNat z⟩ := rfl

@[simp, grind =]
theorem binaryEquiv_apply (m : ℕ) (k : Fin (2 ^ m)) :
    binaryEquiv m k = natToBits m k.val := rfl

@[simp, grind =]
theorem binaryEquiv_symm_apply (m : ℕ) (z : Fin m → Fin 2) :
    (binaryEquiv m).symm z = ⟨bitsToNat z, bitsToNat_lt z⟩ := rfl

/-! ### Suffix Words and Scaling Extraction -/

/-- Suffix of a length-`n` binary word `z` obtained by dropping its first `r` bits. -/
def suffixWord {n : ℕ} (z : Fin n → Fin 2) (r : ℕ) (hr : r ≤ n) : Fin (n - r) → Fin 2 :=
  fun j ↦ z ⟨r + j.1, by omega⟩

theorem suffixWord_def {n : ℕ} (z : Fin n → Fin 2) (r : ℕ) (hr : r ≤ n) :
    suffixWord z r hr = fun j ↦ z ⟨r + j.1, by omega⟩ := rfl

@[simp]
theorem suffixWord_apply {n : ℕ} (z : Fin n → Fin 2) (r : ℕ) (hr : r ≤ n)
    (j : Fin (n - r)) :
    suffixWord z r hr j = z ⟨r + j.1, by omega⟩ := rfl

@[simp]
theorem suffixWord_self {n : ℕ} (z : Fin n → Fin 2) (hr : n ≤ n := le_rfl) :
    suffixWord z n hr = 0 := by
  ext j
  exact absurd j.isLt (by omega)

/-- Decomposition of a nonempty suffix `suffixWord z r _` into its leading bit `z ⟨r, hr⟩`
consed onto `suffixWord z (r + 1) hr`, up to the index cast `n - r = (n - (r + 1)) + 1`. -/
theorem suffixWord_cons_cast {n : ℕ} (z : Fin n → Fin 2) {r : ℕ} (hr : r + 1 ≤ n) :
    suffixWord z r (Nat.le_of_succ_le hr) =
      Fin.cons (z ⟨r, hr⟩) (suffixWord z (r + 1) hr) ∘
        Fin.cast (by omega : n - r = (n - (r + 1)) + 1) := by
  ext j
  rcases j with ⟨j, hj⟩
  cases j with
  | zero => simp [suffixWord_apply]
  | succ k =>
    have hsucc : Fin.cast (by omega : n - r = (n - (r + 1)) + 1) ⟨k + 1, hj⟩ =
        (⟨k, by omega⟩ : Fin (n - (r + 1))).succ := rfl
    rw [Function.comp_apply, hsucc, Fin.cons_succ, suffixWord_apply, suffixWord_apply]
    congr 2; ext; dsimp; omega

/-- Extracting the suffix of `natToBits n k` starting at bit `s` agrees with `natToBits (n - s)`
applied to `k / 2 ^ s`. -/
theorem suffix_extraction_bits {n : ℕ} (k s : ℕ) (hs : s ≤ n) :
    natToBits (n - s) (k / 2 ^ s) = suffixWord (natToBits n k) s hs := by
  ext j
  simp [natToBits_apply, suffixWord_apply, Nat.div_div_eq_div_mul, ← pow_add]

/-- Integer division `k / 2 ^ s` equals the value of the length-`(n - s)` suffix of
`natToBits n k` when `k < 2 ^ n` and `s ≤ n`. -/
theorem suffix_extraction_nat {n : ℕ} (k s : ℕ) (hk : k < 2 ^ n) (hs : s ≤ n) :
    k / 2 ^ s = bitsToNat (suffixWord (natToBits n k) s hs) := by
  have hlt : k / 2 ^ s < 2 ^ (n - s) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add, Nat.add_sub_of_le hs]
    exact hk
  rw [← suffix_extraction_bits k s hs, bitsToNat_natToBits hlt]

private theorem floor_nat_div_nat {k d : ℕ} (hd : 0 < d) :
    Nat.floor ((k : ℝ) / (d : ℝ)) = k / d := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨(le_div_iff₀ hd_pos).mpr ?_, (div_lt_iff₀ hd_pos).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self k d
  · rw [mul_comm]
    exact_mod_cast Nat.lt_mul_div_succ k hd

/-- Floor-scaling characterization of binary suffixes: `⌊2 ^ (-s) * k⌋₊` equals the value of
the length-`(n - s)` suffix of `natToBits n k` when `k < 2 ^ n` and `s ≤ n`. -/
theorem suffix_extraction_floor {n : ℕ} (k s : ℕ) (hk : k < 2 ^ n) (hs : s ≤ n) :
    Nat.floor ((2 : ℝ) ^ (-(s : ℤ)) * (k : ℝ)) =
      bitsToNat (suffixWord (natToBits n k) s hs) := by
  have hreal : (2 : ℝ) ^ (-(s : ℤ)) * (k : ℝ) = (k : ℝ) / ((2 ^ s : ℕ) : ℝ) := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, Nat.cast_pow, Nat.cast_ofNat]
  rw [hreal, floor_nat_div_nat (by positivity)]
  exact suffix_extraction_nat k s hk hs

/-- Floor-scaling bitstring characterization of binary suffixes (`lem:suffix-extraction`):
`b_{n - s}(⌊2 ^ (-s) * k⌋) = z_{s+1} ⋯ z_n` when `k < 2 ^ n` and `s ≤ n`. -/
theorem suffix_extraction_bits_floor {n : ℕ} (k s : ℕ) (hk : k < 2 ^ n) (hs : s ≤ n) :
    natToBits (n - s) (Nat.floor ((2 : ℝ) ^ (-(s : ℤ)) * (k : ℝ))) =
      suffixWord (natToBits n k) s hs := by
  rw [suffix_extraction_floor k s hk hs, natToBits_bitsToNat]

/-! ### Dyadic Grid Points and Intervals -/

/-- Dyadic grid point `k / 2 ^ ℓ` at resolution level `ℓ`. -/
noncomputable def dyadicPoint (ℓ k : ℕ) : ℝ := (k : ℝ) / (2 : ℝ) ^ ℓ

theorem dyadicPoint_def (ℓ k : ℕ) : dyadicPoint ℓ k = (k : ℝ) / (2 : ℝ) ^ ℓ := rfl

@[simp]
theorem dyadicPoint_zero (ℓ : ℕ) : dyadicPoint ℓ 0 = 0 := by
  simp [dyadicPoint_def]

@[simp]
theorem dyadicPoint_level_zero (k : ℕ) : dyadicPoint 0 k = k := by
  simp [dyadicPoint_def]

@[simp]
theorem dyadicPoint_two_pow (ℓ : ℕ) : dyadicPoint ℓ (2 ^ ℓ) = 1 := by
  simp [dyadicPoint_def]

theorem dyadicPoint_double (ℓ k : ℕ) : dyadicPoint (ℓ + 1) (2 * k) = dyadicPoint ℓ k := by
  rw [dyadicPoint_def, dyadicPoint_def, pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem dyadicPoint_nonneg (ℓ k : ℕ) : 0 ≤ dyadicPoint ℓ k := by
  rw [dyadicPoint_def]
  positivity

theorem dyadicPoint_le_one {ℓ k : ℕ} (hk : k ≤ 2 ^ ℓ) : dyadicPoint ℓ k ≤ 1 := by
  rw [dyadicPoint_def, div_le_one (by positivity)]
  exact_mod_cast hk

theorem dyadicPoint_le_iff (ℓ k₁ k₂ : ℕ) :
    dyadicPoint ℓ k₁ ≤ dyadicPoint ℓ k₂ ↔ k₁ ≤ k₂ := by
  rw [dyadicPoint_def, dyadicPoint_def, div_le_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_le

theorem dyadicPoint_lt_iff (ℓ k₁ k₂ : ℕ) :
    dyadicPoint ℓ k₁ < dyadicPoint ℓ k₂ ↔ k₁ < k₂ := by
  rw [dyadicPoint_def, dyadicPoint_def, div_lt_div_iff_of_pos_right (by positivity)]
  exact Nat.cast_lt

theorem dyadicPoint_le_succ (ℓ k : ℕ) :
    dyadicPoint ℓ k ≤ dyadicPoint ℓ (k + 1) :=
  (dyadicPoint_le_iff ℓ k (k + 1)).mpr (Nat.le_succ k)

/-- Dyadic closed interval `[k / 2 ^ ℓ, (k + 1) / 2 ^ ℓ]` at resolution level `ℓ`. -/
noncomputable def dyadicInterval (ℓ k : ℕ) : Set ℝ :=
  Set.Icc (dyadicPoint ℓ k) (dyadicPoint ℓ (k + 1))

theorem dyadicInterval_def (ℓ k : ℕ) :
    dyadicInterval ℓ k = Set.Icc (dyadicPoint ℓ k) (dyadicPoint ℓ (k + 1)) := rfl

@[simp]
theorem dyadicInterval_zero_zero : dyadicInterval 0 0 = Set.Icc (0 : ℝ) 1 := by
  simp [dyadicInterval_def]

theorem dyadicInterval_subset_Icc {ℓ k : ℕ} (hk : k < 2 ^ ℓ) :
    dyadicInterval ℓ k ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (dyadicPoint_nonneg ℓ k) (dyadicPoint_le_one hk)

/-- Dyadic interval `I_w = [bitsToNat w / 2 ^ m, (bitsToNat w + 1) / 2 ^ m]` associated to
a binary word `w : Fin m → Fin 2`. -/
noncomputable def wordInterval {m : ℕ} (w : Fin m → Fin 2) : Set ℝ :=
  dyadicInterval m (bitsToNat w)

theorem wordInterval_def {m : ℕ} (w : Fin m → Fin 2) :
    wordInterval w = dyadicInterval m (bitsToNat w) := rfl

@[simp]
theorem wordInterval_fin_zero (w : Fin 0 → Fin 2) :
    wordInterval w = Set.Icc (0 : ℝ) 1 := by
  simp [wordInterval_def]

@[simp]
theorem wordInterval_cast {m k : ℕ} (h : k = m) (w : Fin m → Fin 2) :
    wordInterval (w ∘ Fin.cast h) = wordInterval w := by
  subst h
  rfl

theorem wordInterval_natToBits {m k : ℕ} (hk : k < 2 ^ m) :
    wordInterval (natToBits m k) = dyadicInterval m k := by
  rw [wordInterval_def, bitsToNat_natToBits hk]

theorem wordInterval_subset_Icc {m : ℕ} (w : Fin m → Fin 2) :
    wordInterval w ⊆ Set.Icc (0 : ℝ) 1 :=
  dyadicInterval_subset_Icc (bitsToNat_lt w)

/-- Dyadic refinement of `dyadicInterval ℓ k` into its two level-`(ℓ + 1)` children. -/
theorem dyadicInterval_refinement (ℓ k : ℕ) :
    dyadicInterval ℓ k =
      dyadicInterval (ℓ + 1) (2 * k) ∪ dyadicInterval (ℓ + 1) (2 * k + 1) := by
  rw [dyadicInterval_def, dyadicInterval_def, dyadicInterval_def]
  have h1 : dyadicPoint ℓ k = dyadicPoint (ℓ + 1) (2 * k) := (dyadicPoint_double ℓ k).symm
  have h2 : dyadicPoint ℓ (k + 1) = dyadicPoint (ℓ + 1) (2 * k + 1 + 1) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, dyadicPoint_double]
  rw [h1, h2]
  exact (Set.Icc_union_Icc_eq_Icc
    ((dyadicPoint_le_iff (ℓ + 1) (2 * k) (2 * k + 1)).mpr (by omega))
    ((dyadicPoint_le_iff (ℓ + 1) (2 * k + 1) (2 * k + 1 + 1)).mpr (by omega))).symm

/-- The two level-`(ℓ + 1)` children of `dyadicInterval ℓ k` intersect solely at their common
midpoint `(2 * k + 1) / 2 ^ (ℓ + 1)`. -/
theorem dyadicInterval_inter_eq_singleton (ℓ k : ℕ) :
    dyadicInterval (ℓ + 1) (2 * k) ∩ dyadicInterval (ℓ + 1) (2 * k + 1) =
      {dyadicPoint (ℓ + 1) (2 * k + 1)} := by
  rw [dyadicInterval_def, dyadicInterval_def]
  exact Set.Icc_inter_Icc_eq_singleton
    ((dyadicPoint_le_iff (ℓ + 1) (2 * k) (2 * k + 1)).mpr (by omega))
    ((dyadicPoint_le_iff (ℓ + 1) (2 * k + 1) (2 * k + 1 + 1)).mpr (by omega))

/-- Dyadic refinement of `wordInterval w` into `wordInterval (Fin.cons 0 w)` and
`wordInterval (Fin.cons 1 w)`. -/
theorem wordInterval_refinement {m : ℕ} (w : Fin m → Fin 2) :
    wordInterval w = wordInterval (Fin.cons 0 w) ∪ wordInterval (Fin.cons 1 w) := by
  simp only [wordInterval_def, bitsToNat_cons, Fin.val_zero, zero_add, Fin.val_one]
  rw [add_comm 1 (2 * bitsToNat w)]
  exact dyadicInterval_refinement m (bitsToNat w)

/-- The two child intervals `wordInterval (Fin.cons 0 w)` and `wordInterval (Fin.cons 1 w)`
intersect solely at their common midpoint `(2 * bitsToNat w + 1) / 2 ^ (m + 1)`. -/
theorem wordInterval_inter_eq_singleton {m : ℕ} (w : Fin m → Fin 2) :
    wordInterval (Fin.cons 0 w) ∩ wordInterval (Fin.cons 1 w) =
      {dyadicPoint (m + 1) (2 * bitsToNat w + 1)} := by
  simp only [wordInterval_def, bitsToNat_cons, Fin.val_zero, zero_add, Fin.val_one]
  rw [add_comm 1 (2 * bitsToNat w)]
  exact dyadicInterval_inter_eq_singleton m (bitsToNat w)

/-- Interval-integral additivity across the dyadic refinement of `dyadicInterval ℓ k`. -/
theorem intervalIntegral_dyadicInterval_refinement (ϱ : ℝ → ℝ) (ℓ k : ℕ)
    (hϱ : IntervalIntegrable ϱ MeasureTheory.volume
      (dyadicPoint ℓ k) (dyadicPoint ℓ (k + 1))) :
    ∫ x in dyadicPoint ℓ k..dyadicPoint ℓ (k + 1), ϱ x =
      (∫ x in dyadicPoint (ℓ + 1) (2 * k)..dyadicPoint (ℓ + 1) (2 * k + 1), ϱ x) +
      (∫ x in dyadicPoint (ℓ + 1) (2 * k + 1)..dyadicPoint (ℓ + 1) (2 * k + 2), ϱ x) := by
  have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
  have hle1 : dyadicPoint ℓ k ≤ dyadicPoint (ℓ + 1) (2 * k + 1) := by
    rw [← dyadicPoint_double]
    exact (dyadicPoint_le_iff (ℓ + 1) (2 * k) (2 * k + 1)).mpr (by omega)
  have hle2 : dyadicPoint (ℓ + 1) (2 * k + 1) ≤ dyadicPoint ℓ (k + 1) := by
    rw [← dyadicPoint_double ℓ (k + 1), ← h2]
    exact (dyadicPoint_le_iff (ℓ + 1) (2 * k + 1) (2 * k + 2)).mpr (by omega)
  have h1 : IntervalIntegrable ϱ MeasureTheory.volume
      (dyadicPoint ℓ k) (dyadicPoint (ℓ + 1) (2 * k + 1)) :=
    hϱ.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hle1 hle2))
  have h2' : IntervalIntegrable ϱ MeasureTheory.volume
      (dyadicPoint (ℓ + 1) (2 * k + 1)) (dyadicPoint ℓ (k + 1)) :=
    hϱ.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hle1 hle2))
  rw [h2, dyadicPoint_double, dyadicPoint_double]
  exact (intervalIntegral.integral_add_adjacent_intervals h1 h2').symm

/-- Set-integral additivity across the dyadic refinement of `wordInterval w`. -/
theorem setIntegral_wordInterval_refinement (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2)
    (hϱ : MeasureTheory.IntegrableOn ϱ (wordInterval w)) :
    ∫ x in wordInterval w, ϱ x =
      (∫ x in wordInterval (Fin.cons 0 w), ϱ x) +
      (∫ x in wordInterval (Fin.cons 1 w), ϱ x) := by
  have hIcc_eq : ∀ {n : ℕ} (u : Fin n → Fin 2),
      ∫ x in wordInterval u, ϱ x =
        ∫ x in dyadicPoint n (bitsToNat u)..dyadicPoint n (bitsToNat u + 1), ϱ x := by
    intro n u
    rw [wordInterval_def, dyadicInterval_def,
      intervalIntegral.integral_of_le (dyadicPoint_le_succ n (bitsToNat u)),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [hIcc_eq w, hIcc_eq (Fin.cons 0 w), hIcc_eq (Fin.cons 1 w)]
  simp only [bitsToNat_cons, Fin.val_zero, zero_add, Fin.val_one]
  rw [add_comm 1 (2 * bitsToNat w)]
  have hint : IntervalIntegrable ϱ MeasureTheory.volume
      (dyadicPoint m (bitsToNat w)) (dyadicPoint m (bitsToNat w + 1)) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (dyadicPoint_le_succ m (bitsToNat w))]
    exact hϱ.mono_set (by rw [wordInterval_def, dyadicInterval_def]; exact Set.Ioc_subset_Icc_self)
  exact intervalIntegral_dyadicInterval_refinement ϱ m (bitsToNat w) hint

/-! ### Dyadic Probability Masses -/

/-- Dyadic probability mass `p_w = ∫_{I_w} ϱ(x) dx` associated to a binary word
`w : Fin m → Fin 2`. -/
noncomputable def wordMass (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) : ℝ :=
  ∫ x in dyadicPoint m (bitsToNat w)..dyadicPoint m (bitsToNat w + 1), ϱ x

theorem wordMass_def (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    wordMass ϱ w =
      ∫ x in dyadicPoint m (bitsToNat w)..dyadicPoint m (bitsToNat w + 1), ϱ x := rfl

theorem wordMass_eq_setIntegral (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2) :
    wordMass ϱ w = ∫ x in wordInterval w, ϱ x := by
  rw [wordMass_def, wordInterval_def, dyadicInterval_def,
    intervalIntegral.integral_of_le (dyadicPoint_le_succ m (bitsToNat w)),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

@[simp]
theorem wordMass_cast (ϱ : ℝ → ℝ) {m k : ℕ} (h : k = m) (w : Fin m → Fin 2) :
    wordMass ϱ (w ∘ Fin.cast h) = wordMass ϱ w := by
  subst h
  rfl

@[simp]
theorem wordMass_fin_zero (ϱ : ℝ → ℝ) (w : Fin 0 → Fin 2) :
    wordMass ϱ w = ∫ x in (0 : ℝ)..1, ϱ x := by
  simp [wordMass_def]

theorem wordMass_nonneg {ϱ : ℝ → ℝ} (hϱ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} (w : Fin m → Fin 2) : 0 ≤ wordMass ϱ w := by
  rw [wordMass_eq_setIntegral]
  exact MeasureTheory.setIntegral_nonneg measurableSet_Icc
    fun x hx ↦ hϱ x (wordInterval_subset_Icc w hx)

theorem wordMass_eq_add (ϱ : ℝ → ℝ) {m : ℕ} (w : Fin m → Fin 2)
    (hϱ : MeasureTheory.IntegrableOn ϱ (wordInterval w)) :
    wordMass ϱ w = wordMass ϱ (Fin.cons 0 w) + wordMass ϱ (Fin.cons 1 w) := by
  rw [wordMass_eq_setIntegral, wordMass_eq_setIntegral, wordMass_eq_setIntegral]
  exact setIntegral_wordInterval_refinement ϱ w hϱ

theorem wordMass_cons_zero_eq_zero {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} {w : Fin m → Fin 2}
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (wordInterval w))
    (hw : wordMass ϱ w = 0) :
    wordMass ϱ (Fin.cons 0 w) = 0 := by
  have hadd : wordMass ϱ (Fin.cons 0 w) + wordMass ϱ (Fin.cons 1 w) = 0 := by
    rw [← wordMass_eq_add ϱ w hϱ_int, hw]
  have h0 : 0 ≤ wordMass ϱ (Fin.cons 0 w) := wordMass_nonneg hϱ_nonneg (Fin.cons 0 w)
  have h1 : 0 ≤ wordMass ϱ (Fin.cons 1 w) := wordMass_nonneg hϱ_nonneg (Fin.cons 1 w)
  linarith

theorem wordMass_cons_one_eq_zero {ϱ : ℝ → ℝ}
    (hϱ_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    {m : ℕ} {w : Fin m → Fin 2}
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (wordInterval w))
    (hw : wordMass ϱ w = 0) :
    wordMass ϱ (Fin.cons 1 w) = 0 := by
  have hadd : wordMass ϱ (Fin.cons 0 w) + wordMass ϱ (Fin.cons 1 w) = 0 := by
    rw [← wordMass_eq_add ϱ w hϱ_int, hw]
  have h0 : 0 ≤ wordMass ϱ (Fin.cons 0 w) := wordMass_nonneg hϱ_nonneg (Fin.cons 0 w)
  have h1 : 0 ≤ wordMass ϱ (Fin.cons 1 w) := wordMass_nonneg hϱ_nonneg (Fin.cons 1 w)
  linarith

/-- Target computational-basis probability `p_k = ∫_{I_k} ϱ(x) dx` for `k : Fin (2 ^ n)`. -/
noncomputable def dyadicProb (ϱ : ℝ → ℝ) (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  wordMass ϱ (binaryEquiv n k)

theorem dyadicProb_def (ϱ : ℝ → ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicProb ϱ n k = wordMass ϱ (binaryEquiv n k) := rfl

theorem dyadicProb_eq_intervalIntegral (ϱ : ℝ → ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicProb ϱ n k = ∫ x in dyadicPoint n k.val..dyadicPoint n (k.val + 1), ϱ x := by
  rw [dyadicProb_def, wordMass_def, binaryEquiv_apply, bitsToNat_natToBits k.isLt]

theorem dyadicProb_eq_setIntegral (ϱ : ℝ → ℝ) (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicProb ϱ n k = ∫ x in dyadicInterval n k.val, ϱ x := by
  rw [dyadicProb_def, wordMass_eq_setIntegral, binaryEquiv_apply, wordInterval_natToBits k.isLt]

theorem dyadicProb_nonneg {ϱ : ℝ → ℝ} (hϱ : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ ϱ x)
    (n : ℕ) (k : Fin (2 ^ n)) : 0 ≤ dyadicProb ϱ n k :=
  wordMass_nonneg hϱ (binaryEquiv n k)

/-- The sum of `wordMass ϱ w` over all length-`m` binary words equals `∫ x in (0 : ℝ)..1, ϱ x`. -/
theorem sum_wordMass_eq (ϱ : ℝ → ℝ) (m : ℕ)
    (hϱ : MeasureTheory.IntegrableOn ϱ (Set.Icc (0 : ℝ) 1)) :
    ∑ w : Fin m → Fin 2, wordMass ϱ w = ∫ x in (0 : ℝ)..1, ϱ x := by
  induction m with
  | zero =>
    rw [Fintype.sum_unique]
    exact wordMass_fin_zero ϱ default
  | succ m ih =>
    let e : Fin 2 × (Fin m → Fin 2) ≃ (Fin (m + 1) → Fin 2) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun w ↦ (w 0, Fin.tail w)
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun w ↦ Fin.cons_self_tail w }
    rw [← Fintype.sum_equiv e (fun p ↦ wordMass ϱ (Fin.cons p.1 p.2)) (wordMass ϱ)
      (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    have hsum : ∑ w : Fin m → Fin 2, (wordMass ϱ (Fin.cons 0 w) + wordMass ϱ (Fin.cons 1 w)) =
        ∑ w : Fin m → Fin 2, wordMass ϱ w :=
      Finset.sum_congr rfl fun w _ ↦
        (wordMass_eq_add ϱ w (hϱ.mono_set (wordInterval_subset_Icc w))).symm
    rw [hsum, ih]

/-- Normalization of the dyadic target probabilities: `∑ k : Fin (2 ^ n), dyadicProb ϱ n k = 1`
whenever `ϱ` is integrable on `[0, 1]` with `∫ x in (0 : ℝ)..1, ϱ x = 1`. -/
theorem sum_dyadicProb_eq_one {ϱ : ℝ → ℝ}
    (hϱ_int : MeasureTheory.IntegrableOn ϱ (Set.Icc (0 : ℝ) 1))
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) (n : ℕ) :
    ∑ k : Fin (2 ^ n), dyadicProb ϱ n k = 1 := by
  rw [Fintype.sum_equiv (binaryEquiv n) (dyadicProb ϱ n) (wordMass ϱ) (fun _ ↦ rfl),
    sum_wordMass_eq ϱ n hϱ_int, hϱ_one]

/-- Any function `ϱ : ℝ → ℝ` satisfying `∫ x in (0 : ℝ)..1, ϱ x = 1` is Lebesgue integrable on
`[0, 1]`. -/
theorem integrableOn_Icc_of_intervalIntegral_eq_one {ϱ : ℝ → ℝ}
    (hϱ_one : ∫ x in (0 : ℝ)..1, ϱ x = 1) :
    MeasureTheory.IntegrableOn ϱ (Set.Icc (0 : ℝ) 1) := by
  by_contra hnot
  have hnot_ioc : ¬ MeasureTheory.IntegrableOn ϱ (Set.Ioc (0 : ℝ) 1) := by
    intro hioc
    exact hnot (hioc.congr_set_ae MeasureTheory.Ioc_ae_eq_Icc.symm)
  have hnot_int : ¬ IntervalIntegrable ϱ MeasureTheory.volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact hnot_ioc
  have hzero : ∫ x in (0 : ℝ)..1, ϱ x = 0 := intervalIntegral.integral_undef hnot_int
  linarith

end Papers.arxiv_2601_17930
