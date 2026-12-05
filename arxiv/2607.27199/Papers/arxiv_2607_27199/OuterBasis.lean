module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haowei Lin, Shanda Li, "Settling the
   Optimal Exponent Relating Sumsets and Difference Sets", arXiv:2607.27199,
   https://arxiv.org/abs/2607.27199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.ZMod.ValMinAbs

/-!
# Symmetric Additive Basis in a Cyclic Group

Formalizes the outer additive basis construction in $\mathbb{Z}/Q\mathbb{Z}$ from Section 2.2
("A symmetric additive basis in a cyclic group") of Haowei Lin and Shanda Li, *Settling the
Optimal Exponent Relating Sumsets and Difference Sets* (`main.tex`,
lines 370–416).

For a natural number $K$, define $s = 2^K + 1$, $Q = s^2$, and $m = \lfloor (s - 1)/2 \rfloor$
(which equals $2^{K-1}$ for $K > 0$, satisfying $2m + 1 = s$). Inside $\mathbb{Z}/Q\mathbb{Z}$,
consider the balanced horizontal segment $H = \{-m, \dots, m\}$, the vertical subgroup
$V = \{0, s, \dots, (s - 1)s\}$, their union $I = H \cup V$, and the punctured set
$B = I \setminus \{0\}$. For every $K > 0$, $H \cap V = \{0\}$, so $|I| = 2s - 1$ and
$|B| = 2s - 2$; both $I$ and $B$ are symmetric under negation, $I + I = \mathbb{Z}/Q\mathbb{Z}$,
and every $x \notin I$ lies in both $B + B$ and $B - B$.

## Main declarations

* `Additive.SumDiff.sParam`, `Additive.SumDiff.qOuter`, `Additive.SumDiff.mParam`: outer cyclic
  group parameters $s = 2^K + 1$, $Q = s^2$, and $m = (s - 1)/2$, together with positivity,
  lower-bound, parity, and exact arithmetic identities (`sParam_pos`, `three_le_sParam`,
  `five_le_sParam`, `qOuter_pos`, `odd_sParam`, `mParam_eq_two_pow`, `two_mul_mParam_add_one`,
  `mParam_lt_sParam`).
* `Additive.SumDiff.outerH`, `Additive.SumDiff.outerV`, `Additive.SumDiff.outerI`,
  `Additive.SumDiff.outerB`, `Additive.SumDiff.rhoParam`: the horizontal interval $H$, vertical
  subgroup $V$, symmetric additive basis $I = H \cup V$, punctured basis $B = I \setminus \{0\}$,
  and cardinality $\rho = |I|$ inside $\mathbb{Z}/Q\mathbb{Z}$.
* `Additive.SumDiff.zero_mem_outerH`, `Additive.SumDiff.zero_mem_outerV`,
  `Additive.SumDiff.zero_mem_outerI`, `Additive.SumDiff.outerH_inter_outerV`,
  `Additive.SumDiff.card_outerH`, `Additive.SumDiff.card_outerV`,
  `Additive.SumDiff.rhoParam_eq`, `Additive.SumDiff.card_outerB`: intersection and exact
  cardinality identities.
* `Additive.SumDiff.neg_outerH`, `Additive.SumDiff.neg_outerV`, `Additive.SumDiff.neg_outerI`,
  `Additive.SumDiff.neg_outerB`: symmetry of $H$, $V$, $I$, and $B$ under negation.
* `Additive.SumDiff.outerH_add_outerV_eq_univ`, `Additive.SumDiff.outerI_add_outerI`,
  `Additive.SumDiff.mem_outerB_add_and_sub`: the additive-basis property
  $I + I = \mathbb{Z}/Q\mathbb{Z}$ and simultaneous membership $x \in (B + B) \cap (B - B)$ for all
  $x \notin I$.

## Source correspondence

* `main.tex` (Section 2.2, lines 370–416):
  * `\label{eq:parameters1}`: `Additive.SumDiff.sParam`, `Additive.SumDiff.qOuter`,
    `Additive.SumDiff.mParam`, `Additive.SumDiff.mParam_eq_two_pow`,
    `Additive.SumDiff.two_mul_mParam_add_one`, `Additive.SumDiff.odd_sParam`.
  * Definition of $H$, $V$, $I$, $B$: `Additive.SumDiff.outerH`, `Additive.SumDiff.outerV`,
    `Additive.SumDiff.outerI`, `Additive.SumDiff.outerB`.
  * `\label{eq:I-size}`: `Additive.SumDiff.outerH_inter_outerV`, `Additive.SumDiff.card_outerH`,
    `Additive.SumDiff.card_outerV`, `Additive.SumDiff.rhoParam`, `Additive.SumDiff.rhoParam_eq`,
    `Additive.SumDiff.card_outerB`.
  * Symmetry ($I = -I$): `Additive.SumDiff.neg_outerH`, `Additive.SumDiff.neg_outerV`,
    `Additive.SumDiff.neg_outerI`, `Additive.SumDiff.neg_outerB`.
  * `\label{lem:outer-basis}`: `Additive.SumDiff.outerI_add_outerI`,
    `Additive.SumDiff.mem_outerB_add_and_sub`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Additive.SumDiff

/-! ### Parameters (`s`, `Q`, `m`) and elementary arithmetic -/

/-- The side-length parameter `s = 2 ^ K + 1` of the outer cyclic group `ZMod (qOuter K)`. -/
def sParam (K : ℕ) : ℕ :=
  2 ^ K + 1

/-- Definitional unfolding of `sParam`. -/
theorem sParam_def (K : ℕ) : sParam K = 2 ^ K + 1 :=
  rfl

/-- The outer modulus `Q = s ^ 2` for `s = sParam K`. -/
def qOuter (K : ℕ) : ℕ :=
  (sParam K) ^ 2

/-- Definitional unfolding of `qOuter`. -/
theorem qOuter_def (K : ℕ) : qOuter K = (sParam K) ^ 2 :=
  rfl

/-- The half-width parameter `m = (s - 1) / 2` of the balanced horizontal segment `outerH K`. -/
def mParam (K : ℕ) : ℕ :=
  (sParam K - 1) / 2

/-- Definitional unfolding of `mParam`. -/
theorem mParam_def (K : ℕ) : mParam K = (sParam K - 1) / 2 :=
  rfl

/-- The parameter `sParam K` is strictly positive for all `K`. -/
theorem sParam_pos (K : ℕ) : 0 < sParam K := by
  rw [sParam_def]
  exact Nat.succ_pos (2 ^ K)

/-- `NeZero (sParam K)` instance for modular arithmetic modulo `sParam K`. -/
instance instNeZeroSParam (K : ℕ) : NeZero (sParam K) :=
  ⟨(sParam_pos K).ne'⟩

/-- For `0 < K`, `3 ≤ sParam K`. -/
theorem three_le_sParam {K : ℕ} (hK : 0 < K) : 3 ≤ sParam K := by
  rw [sParam_def]
  have hpow : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  omega

/-- For `2 ≤ K`, `5 ≤ sParam K`. -/
theorem five_le_sParam {K : ℕ} (hK : 2 ≤ K) : 5 ≤ sParam K := by
  rw [sParam_def]
  have hpow : 2 ^ 2 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  omega

/-- The outer modulus `qOuter K` is strictly positive for all `K`. -/
theorem qOuter_pos (K : ℕ) : 0 < qOuter K := by
  rw [qOuter_def]
  exact Nat.pow_pos (sParam_pos K)

/-- `NeZero (qOuter K)` instance for `ZMod (qOuter K)`. -/
instance instNeZeroQOuter (K : ℕ) : NeZero (qOuter K) :=
  ⟨(qOuter_pos K).ne'⟩

/-- For `0 < K`, `sParam K` is odd. -/
theorem odd_sParam {K : ℕ} (hK : 0 < K) : Odd (sParam K) := by
  rw [sParam_def]
  exact (Nat.even_pow.mpr ⟨even_two, hK.ne'⟩).add_one

/-- For `0 < K`, `mParam K` equals `2 ^ (K - 1)`. -/
theorem mParam_eq_two_pow {K : ℕ} (hK : 0 < K) : mParam K = 2 ^ (K - 1) := by
  rw [mParam_def, sParam_def, Nat.add_sub_cancel]
  have hpow : 2 ^ K = 2 ^ (K - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hK]
    rw [pow_succ]
  rw [hpow, Nat.mul_div_left _ (by decide)]

/-- For `0 < K`, `2 * mParam K + 1 = sParam K`. -/
theorem two_mul_mParam_add_one {K : ℕ} (hK : 0 < K) : 2 * mParam K + 1 = sParam K := by
  rw [mParam_eq_two_pow hK, sParam_def]
  have hpow : 2 * 2 ^ (K - 1) = 2 ^ K := by
    conv_rhs => rw [← Nat.sub_add_cancel hK]
    rw [pow_succ']
  rw [hpow]

/-- For every `K`, `mParam K < sParam K`. -/
theorem mParam_lt_sParam (K : ℕ) : mParam K < sParam K := by
  rw [mParam_def]
  have hle : (sParam K - 1) / 2 ≤ sParam K - 1 := Nat.div_le_self _ 2
  have hpos : 0 < sParam K := sParam_pos K
  omega

/-- For `0 < K`, `sParam K < 2 ^ (K + 1)`. -/
theorem sParam_lt_two_pow_succ {K : ℕ} (hK : 0 < K) : sParam K < 2 ^ (K + 1) := by
  rw [sParam_def, pow_succ']
  have hpow : 2 ^ 1 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK
  omega

/-! ### Sets `outerH`, `outerV`, `outerI`, `outerB` in `ZMod (qOuter K)` -/

/-- The balanced horizontal segment `H = {-m, -m + 1, ..., m}` inside `ZMod (qOuter K)`. -/
def outerH (K : ℕ) : Finset (ZMod (qOuter K)) :=
  (Finset.Icc (-(mParam K : ℤ)) (mParam K)).image ((↑) : ℤ → ZMod (qOuter K))

/-- Definitional unfolding of `outerH`. -/
theorem outerH_def (K : ℕ) :
    outerH K = (Finset.Icc (-(mParam K : ℤ)) (mParam K)).image ((↑) : ℤ → ZMod (qOuter K)) :=
  rfl

/-- The vertical subgroup `V = {0, s, 2s, ..., (s - 1)s}` inside `ZMod (qOuter K)`. -/
def outerV (K : ℕ) : Finset (ZMod (qOuter K)) :=
  (Finset.range (sParam K)).image (fun k ↦ ((k * sParam K : ℕ) : ZMod (qOuter K)))

/-- Definitional unfolding of `outerV`. -/
theorem outerV_def (K : ℕ) :
    outerV K = (Finset.range (sParam K)).image (fun k ↦ ((k * sParam K : ℕ) : ZMod (qOuter K))) :=
  rfl

/-- The symmetric outer additive basis `I = H ∪ V` inside `ZMod (qOuter K)`. -/
def outerI (K : ℕ) : Finset (ZMod (qOuter K)) :=
  outerH K ∪ outerV K

/-- Definitional unfolding of `outerI`. -/
theorem outerI_def (K : ℕ) : outerI K = outerH K ∪ outerV K :=
  rfl

/-- The punctured outer basis `B = I \ {0}` inside `ZMod (qOuter K)`. -/
def outerB (K : ℕ) : Finset (ZMod (qOuter K)) :=
  (outerI K).erase 0

/-- Definitional unfolding of `outerB`. -/
theorem outerB_def (K : ℕ) : outerB K = (outerI K).erase 0 :=
  rfl

/-- The cardinality parameter `ρ = #(outerI K)`. -/
def rhoParam (K : ℕ) : ℕ :=
  #(outerI K)

/-- Definitional unfolding of `rhoParam`. -/
theorem rhoParam_def (K : ℕ) : rhoParam K = #(outerI K) :=
  rfl

/-- Membership characterization of `outerH K`. -/
theorem mem_outerH_iff {K : ℕ} {x : ZMod (qOuter K)} :
    x ∈ outerH K ↔ ∃ a : ℤ, -(mParam K : ℤ) ≤ a ∧ a ≤ mParam K ∧ (a : ZMod (qOuter K)) = x := by
  simp [outerH_def, and_assoc]

/-- Membership characterization of `outerV K`. -/
theorem mem_outerV_iff {K : ℕ} {x : ZMod (qOuter K)} :
    x ∈ outerV K ↔ ∃ k < sParam K, ((k * sParam K : ℕ) : ZMod (qOuter K)) = x := by
  simp [outerV_def]

/-- Membership characterization of `outerI K`. -/
theorem mem_outerI_iff {K : ℕ} {x : ZMod (qOuter K)} :
    x ∈ outerI K ↔ x ∈ outerH K ∨ x ∈ outerV K := by
  rw [outerI_def, mem_union]

/-- Membership characterization of `outerB K`. -/
theorem mem_outerB_iff {K : ℕ} {x : ZMod (qOuter K)} :
    x ∈ outerB K ↔ x ≠ 0 ∧ x ∈ outerI K := by
  rw [outerB_def, mem_erase]

/-- `outerH K` is contained in `outerI K`. -/
theorem outerH_subset_outerI (K : ℕ) : outerH K ⊆ outerI K := by
  rw [outerI_def]
  exact subset_union_left

/-- `outerV K` is contained in `outerI K`. -/
theorem outerV_subset_outerI (K : ℕ) : outerV K ⊆ outerI K := by
  rw [outerI_def]
  exact subset_union_right

/-- `outerB K` is contained in `outerI K`. -/
theorem outerB_subset_outerI (K : ℕ) : outerB K ⊆ outerI K := by
  rw [outerB_def]
  exact erase_subset 0 (outerI K)

/-- Zero belongs to `outerH K`. -/
@[simp]
theorem zero_mem_outerH (K : ℕ) : (0 : ZMod (qOuter K)) ∈ outerH K := by
  rw [mem_outerH_iff]
  refine ⟨0, ?_, ?_, by simp⟩
  · omega
  · omega

/-- Zero belongs to `outerV K`. -/
@[simp]
theorem zero_mem_outerV (K : ℕ) : (0 : ZMod (qOuter K)) ∈ outerV K := by
  rw [mem_outerV_iff]
  exact ⟨0, sParam_pos K, by simp⟩

/-- Zero belongs to `outerI K`. -/
@[simp]
theorem zero_mem_outerI (K : ℕ) : (0 : ZMod (qOuter K)) ∈ outerI K :=
  outerH_subset_outerI K (zero_mem_outerH K)

/-- Zero does not belong to `outerB K`. -/
theorem zero_notMem_outerB (K : ℕ) : (0 : ZMod (qOuter K)) ∉ outerB K := by
  rw [outerB_def]
  exact notMem_erase 0 (outerI K)

/-- Inserting `0` into `outerB K` recovers `outerI K`. -/
@[simp]
theorem insert_zero_outerB (K : ℕ) : insert (0 : ZMod (qOuter K)) (outerB K) = outerI K := by
  rw [outerB_def]
  exact insert_erase (zero_mem_outerI K)

/-! ### Intersection and cardinality formulas -/

/-- For `0 < K`, the intersection of `outerH K` and `outerV K` is `{0}`. -/
theorem outerH_inter_outerV {K : ℕ} (hK : 0 < K) : outerH K ∩ outerV K = {0} := by
  ext x
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hxH, hxV⟩
    rw [mem_outerH_iff] at hxH
    rw [mem_outerV_iff] at hxV
    rcases hxH with ⟨a, hlow, hhigh, rfl⟩
    rcases hxV with ⟨k, hk, hEq⟩
    have hdvdQ : ((qOuter K : ℕ) : ℤ) ∣ a - ((k * sParam K : ℕ) : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast, hEq, sub_self]
    have hs_dvd_Q : (sParam K : ℤ) ∣ ((qOuter K : ℕ) : ℤ) := by
      rw [qOuter_def]
      push_cast
      exact dvd_pow_self _ (by decide)
    have hdvdS : (sParam K : ℤ) ∣ a - ((k * sParam K : ℕ) : ℤ) :=
      dvd_trans hs_dvd_Q hdvdQ
    have hks : (sParam K : ℤ) ∣ ((k * sParam K : ℕ) : ℤ) := by
      push_cast
      exact dvd_mul_left _ _
    have ha_dvd : (sParam K : ℤ) ∣ a := (dvd_sub_left hks).mp hdvdS
    have hm : 2 * mParam K + 1 = sParam K := two_mul_mParam_add_one hK
    have ha_abs : |a| < (sParam K : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ha_dvd ha_abs
    simp [ha0]
  · rintro rfl
    exact ⟨zero_mem_outerH K, zero_mem_outerV K⟩

/-- For `0 < K`, `outerH K` has cardinality `sParam K`. -/
theorem card_outerH {K : ℕ} (hK : 0 < K) : #(outerH K) = sParam K := by
  have hm : 2 * mParam K + 1 = sParam K := two_mul_mParam_add_one hK
  have hs3 : 3 ≤ sParam K := three_le_sParam hK
  have hinj : Set.InjOn ((↑) : ℤ → ZMod (qOuter K))
      (Finset.Icc (-(mParam K : ℤ)) (mParam K) : Set ℤ) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hdvd : ((qOuter K : ℕ) : ℤ) ∣ a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hab, sub_self]
    have hQ : 2 * (mParam K : ℤ) < (qOuter K : ℤ) := by
      have hs_sq : (sParam K : ℤ) ≤ (sParam K : ℤ) ^ 2 := by
        rw [sq]
        calc
          (sParam K : ℤ) = (sParam K : ℤ) * 1 := (mul_one _).symm
          _ ≤ (sParam K : ℤ) * (sParam K : ℤ) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [qOuter_def]
      push_cast
      omega
    have hab_abs : |a - b| < ((qOuter K : ℕ) : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hab_abs)
  rw [outerH_def, Finset.card_image_of_injOn hinj, Int.card_Icc]
  omega

/-- For every `K`, `outerV K` has cardinality `sParam K`. -/
theorem card_outerV (K : ℕ) : #(outerV K) = sParam K := by
  have hs : 0 < sParam K := sParam_pos K
  have hinj : Set.InjOn (fun k ↦ ((k * sParam K : ℕ) : ZMod (qOuter K)))
      (Finset.range (sParam K) : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hEq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have h1 : k₁ * sParam K < qOuter K := by
      rw [qOuter_def, sq]
      exact Nat.mul_lt_mul_of_pos_right hk₁ hs
    have h2 : k₂ * sParam K < qOuter K := by
      rw [qOuter_def, sq]
      exact Nat.mul_lt_mul_of_pos_right hk₂ hs
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Nat.eq_of_mul_eq_mul_right hs hval
  rw [outerV_def, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- For `0 < K`, `rhoParam K = 2 * sParam K - 1`. -/
theorem rhoParam_eq {K : ℕ} (hK : 0 < K) : rhoParam K = 2 * sParam K - 1 := by
  have hcard := Finset.card_union_add_card_inter (outerH K) (outerV K)
  rw [← outerI_def, ← rhoParam_def, outerH_inter_outerV hK, Finset.card_singleton,
    card_outerH hK, card_outerV K] at hcard
  omega

/-- For every `K`, `#(outerB K) = rhoParam K - 1`. -/
theorem card_outerB_eq_rhoParam_sub_one (K : ℕ) : #(outerB K) = rhoParam K - 1 := by
  rw [outerB_def, Finset.card_erase_of_mem (zero_mem_outerI K), rhoParam_def]

/-- For `0 < K`, `#(outerB K) = 2 * sParam K - 2`. -/
theorem card_outerB {K : ℕ} (hK : 0 < K) : #(outerB K) = 2 * sParam K - 2 := by
  rw [card_outerB_eq_rhoParam_sub_one, rhoParam_eq hK]
  omega

/-- For `0 < K`, `rhoParam K < qOuter K`. -/
theorem rhoParam_lt_qOuter {K : ℕ} (hK : 0 < K) : rhoParam K < qOuter K := by
  have hs : 3 ≤ sParam K := three_le_sParam hK
  have hrho : rhoParam K = 2 * sParam K - 1 := rhoParam_eq hK
  have hsq : 2 * sParam K ≤ sParam K * sParam K := Nat.mul_le_mul_right (sParam K) (by omega)
  rw [qOuter_def, sq]
  omega

/-! ### Symmetry under negation -/

/-- `outerH K` is symmetric under negation in `ZMod (qOuter K)`. -/
@[simp]
theorem neg_outerH (K : ℕ) : -(outerH K) = outerH K := by
  ext x
  rw [Finset.mem_neg', mem_outerH_iff, mem_outerH_iff]
  constructor
  · rintro ⟨a, hlow, hhigh, ha⟩
    refine ⟨-a, by omega, by omega, ?_⟩
    rw [Int.cast_neg, ha, neg_neg]
  · rintro ⟨a, hlow, hhigh, ha⟩
    refine ⟨-a, by omega, by omega, ?_⟩
    rw [Int.cast_neg, ha]

/-- `outerV K` is symmetric under negation in `ZMod (qOuter K)`. -/
@[simp]
theorem neg_outerV (K : ℕ) : -(outerV K) = outerV K := by
  have hneg_mem : ∀ y ∈ outerV K, -y ∈ outerV K := by
    intro y hy
    rw [mem_outerV_iff] at hy
    rcases hy with ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rw [mem_outerV_iff]
      refine ⟨sParam K - k, by omega, ?_⟩
      have hsum : (sParam K - k) * sParam K + k * sParam K = qOuter K := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk.le, qOuter_def, sq]
      have hcast : (((sParam K - k) * sParam K : ℕ) : ZMod (qOuter K)) +
          ((k * sParam K : ℕ) : ZMod (qOuter K)) = 0 := by
        rw [← Nat.cast_add, hsum, ZMod.natCast_self]
      exact eq_neg_of_add_eq_zero_left hcast
  ext x
  rw [Finset.mem_neg']
  constructor
  · intro hx
    simpa using hneg_mem (-x) hx
  · exact hneg_mem x

/-- `outerI K` is symmetric under negation in `ZMod (qOuter K)`. -/
@[simp]
theorem neg_outerI (K : ℕ) : -(outerI K) = outerI K := by
  ext x
  rw [Finset.mem_neg', mem_outerI_iff, mem_outerI_iff]
  simp only [← Finset.mem_neg', neg_outerH, neg_outerV]

/-- `outerB K` is symmetric under negation in `ZMod (qOuter K)`. -/
@[simp]
theorem neg_outerB (K : ℕ) : -(outerB K) = outerB K := by
  ext x
  rw [Finset.mem_neg', mem_outerB_iff, mem_outerB_iff, neg_ne_zero, ← Finset.mem_neg',
    neg_outerI]

/-! ### Additive-basis property (`I + I = ℤ/Qℤ` and `x ∉ I → x ∈ (B + B) ∩ (B - B)`) -/

/-- Every `x : ZMod (qOuter K)` decomposes as `h + v` with `h ∈ outerH K` and `v ∈ outerV K`. -/
theorem exists_outerH_add_outerV_eq {K : ℕ} (hK : 0 < K) (x : ZMod (qOuter K)) :
    ∃ h ∈ outerH K, ∃ v ∈ outerV K, h + v = x := by
  have hdvd : sParam K ∣ qOuter K := by
    rw [qOuter_def]
    exact dvd_pow_self _ (by decide)
  let π : ZMod (qOuter K) →+* ZMod (sParam K) := ZMod.castHom hdvd (ZMod (sParam K))
  let a : ℤ := (π x).valMinAbs
  let h : ZMod (qOuter K) := (a : ZMod (qOuter K))
  let v : ZMod (qOuter K) := x - h
  have hm : 2 * mParam K + 1 = sParam K := two_mul_mParam_add_one hK
  have ha_natAbs : a.natAbs ≤ sParam K / 2 := ZMod.natAbs_valMinAbs_le (π x)
  have hh_mem : h ∈ outerH K := by
    rw [mem_outerH_iff]
    refine ⟨a, by omega, by omega, rfl⟩
  have hπv : π v = 0 := by
    dsimp [v, h]
    rw [map_sub, map_intCast, ZMod.coe_valMinAbs, sub_self]
  have hv_dvd : sParam K ∣ v.val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hv_val : (v.val : ZMod (qOuter K)) = v := ZMod.natCast_zmod_val v
    calc
      (v.val : ZMod (sParam K)) = π (v.val : ZMod (qOuter K)) := (map_natCast π v.val).symm
      _ = π v := by rw [hv_val]
      _ = 0 := hπv
  have hv_mem : v ∈ outerV K := by
    rw [mem_outerV_iff]
    let k : ℕ := v.val / sParam K
    have hk_mul : k * sParam K = v.val := Nat.div_mul_cancel hv_dvd
    have hv_lt : v.val < qOuter K := ZMod.val_lt v
    have hk_lt : k < sParam K := by
      have hmul_lt : k * sParam K < sParam K * sParam K := by
        rw [hk_mul, ← sq, ← qOuter_def]
        exact hv_lt
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    refine ⟨k, hk_lt, ?_⟩
    rw [hk_mul, ZMod.natCast_zmod_val]
  exact ⟨h, hh_mem, v, hv_mem, add_sub_cancel h x⟩

/-- For `0 < K`, `outerH K + outerV K = Finset.univ`. -/
theorem outerH_add_outerV_eq_univ {K : ℕ} (hK : 0 < K) :
    outerH K + outerV K = Finset.univ := by
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨h, hh, v, hv, rfl⟩ := exists_outerH_add_outerV_eq hK x
  exact Finset.add_mem_add hh hv

/-- For `0 < K`, `outerI K` is an additive basis of order `2` in `ZMod (qOuter K)`. -/
theorem outerI_add_outerI {K : ℕ} (hK : 0 < K) : outerI K + outerI K = Finset.univ := by
  apply Finset.Subset.antisymm (Finset.subset_univ _)
  calc
    Finset.univ = outerH K + outerV K := (outerH_add_outerV_eq_univ hK).symm
    _ ⊆ outerI K + outerI K :=
      Finset.add_subset_add (outerH_subset_outerI K) (outerV_subset_outerI K)

/-- For `0 < K`, every element `x ∉ outerI K` belongs to both `outerB K + outerB K` and
`outerB K - outerB K`. -/
theorem mem_outerB_add_and_sub {K : ℕ} (hK : 0 < K) {x : ZMod (qOuter K)} (hx : x ∉ outerI K) :
    x ∈ outerB K + outerB K ∧ x ∈ outerB K - outerB K := by
  obtain ⟨h, hh, v, hv, hadd⟩ := exists_outerH_add_outerV_eq hK x
  have hh_ne : h ≠ 0 := by
    intro hh0
    apply hx
    have hxv : x = v := by rw [← hadd, hh0, zero_add]
    rw [hxv]
    exact outerV_subset_outerI K hv
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hx
    have hxh : x = h := by rw [← hadd, hv0, add_zero]
    rw [hxh]
    exact outerH_subset_outerI K hh
  have hhB : h ∈ outerB K :=
    mem_outerB_iff.mpr ⟨hh_ne, outerH_subset_outerI K hh⟩
  have hvB : v ∈ outerB K :=
    mem_outerB_iff.mpr ⟨hv_ne, outerV_subset_outerI K hv⟩
  have hnegvB : -v ∈ outerB K := by
    rw [← neg_outerB K, Finset.mem_neg', neg_neg]
    exact hvB
  refine ⟨?_, ?_⟩
  · rw [← hadd]
    exact Finset.add_mem_add hhB hvB
  · have hsub : h - (-v) = x := by rw [sub_neg_eq_add, hadd]
    rw [← hsub]
    exact Finset.sub_mem_sub hhB hnegvB

/-- Membership in `outerI K` is preserved by negation. -/
theorem neg_mem_outerI_iff {K : ℕ} {x : ZMod (qOuter K)} :
    -x ∈ outerI K ↔ x ∈ outerI K := by
  rw [← Finset.mem_neg', neg_outerI]

/-- Membership in `outerB K` is preserved by negation. -/
theorem neg_mem_outerB_iff {K : ℕ} {x : ZMod (qOuter K)} :
    -x ∈ outerB K ↔ x ∈ outerB K := by
  rw [← Finset.mem_neg', neg_outerB]

/-- The complement of `outerI K` in `ZMod (qOuter K)` has cardinality `qOuter K - rhoParam K`. -/
theorem card_univ_sdiff_outerI (K : ℕ) :
    #(Finset.univ \ outerI K) = qOuter K - rhoParam K := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, rhoParam_def]

end Additive.SumDiff

end
