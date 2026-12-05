module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Fox, Zach Hunter, "Three-color van
   der Waerden numbers grow super-exponentially", arXiv:2606.02541,
   https://arxiv.org/abs/2606.02541. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Papers.arxiv_2606_02541.AnalyticPrimes
import Papers.arxiv_2606_02541.Basic

/-!
# Dense Interval Hitting Sets and Balanced Cyclic Rotations

This module formalizes the interval hitting set and balanced-interval rotation estimates from
Section 2.1 and the beginning of Section 2.2 of Jacob Fox and Zach Hunter, *Three-color van der
Waerden numbers grow super-exponentially* (`arXiv:2606.02541`), all proved under standard Lean
axioms:

1. **Cyclic distance and wrapping progressions**: `zmodDist`, `IsNonWrappingAP`,
   `WrapsAroundAP`, reversal invariance, and lift equivalence.
2. **Balanced intervals and rotation density bounds**: `balancedInterval`,
   `balancedInterval_ap_density_of_large_span`, `balancedInterval_ap_inter_card_of_large_span`,
   `balancedInterval_ap_density_of_wrapping`, and `balancedInterval_ap_inter_card_of_wrapping`.
3. **Dense interval hitting sets**: `exists_interval_dense_hittingSet`, constructing via random
   prime residue classes a subset $S \subseteq [N]$ of density $\le \varepsilon$ hitting every
   $k$-AP in $[N]$ in at least a $2^{-400/\varepsilon}$-fraction.

## Main declarations

- `Papers.arxiv_2606_02541.zmodDist`: cyclic Lee distance on `ZMod N`.
- `Papers.arxiv_2606_02541.IsNonWrappingAP`, `Papers.arxiv_2606_02541.WrapsAroundAP`:
  non-wrapping and wrapping $k$-term arithmetic progressions in `ZMod N`.
- `Papers.arxiv_2606_02541.balancedInterval`: symmetric interval $\{0,\dots,M-1\} \cup
  \{N-M,\dots,N-1\}$ in `ZMod N`.
- `Papers.arxiv_2606_02541.balancedInterval_ap_density_of_large_span`,
  `Papers.arxiv_2606_02541.balancedInterval_ap_inter_card_of_large_span`,
  `Papers.arxiv_2606_02541.balancedInterval_ap_density_of_wrapping`,
  `Papers.arxiv_2606_02541.balancedInterval_ap_inter_card_of_wrapping`: density and intersection
  cardinality of balanced intervals on arithmetic progressions.
- `Papers.arxiv_2606_02541.exists_interval_dense_hittingSet`: sparse interval hitting set.

## Source correspondence

- `main_5_.tex` (Sections 2.1–2.2, L339–416):
  - `\label{intervaldense}`: `Papers.arxiv_2606_02541.exists_interval_dense_hittingSet`.
  - `\label{simplemma3}`: `Papers.arxiv_2606_02541.balancedInterval_ap_density_of_large_span`,
    `Papers.arxiv_2606_02541.balancedInterval_ap_inter_card_of_large_span`,
    `Papers.arxiv_2606_02541.balancedInterval_ap_density_of_wrapping`, and
    `Papers.arxiv_2606_02541.balancedInterval_ap_inter_card_of_wrapping`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_02541

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Nat

/-! ### 1. Cyclic distance, wrapping progressions, and injectivity -/

section CyclicDistanceAndWrapping

/-- Cyclic (Lee) distance between two elements of `ZMod N`, defined as
`min (x - y).val (y - x).val`. -/
def zmodDist {N : ℕ} (x y : ZMod N) : ℕ := min (x - y).val (y - x).val

/-- Definitional formula for `zmodDist`. -/
theorem zmodDist_def {N : ℕ} (x y : ZMod N) :
    zmodDist x y = min (x - y).val (y - x).val := rfl

/-- Cyclic distance is symmetric. -/
theorem zmodDist_comm {N : ℕ} (x y : ZMod N) : zmodDist x y = zmodDist y x := by
  simp only [zmodDist_def, min_comm]

/-- Cyclic distance to itself is zero. -/
@[simp]
theorem zmodDist_self {N : ℕ} (x : ZMod N) : zmodDist x x = 0 := by simp [zmodDist_def]

/-- Cyclic distance to `0` is `min x.val (-x).val`. -/
theorem zmodDist_zero {N : ℕ} (x : ZMod N) : zmodDist x 0 = min x.val (-x).val := by
  simp [zmodDist_def]

/-- Cyclic distance vanishes iff the two elements are equal. -/
theorem zmodDist_eq_zero_iff {N : ℕ} {x y : ZMod N} :
    zmodDist x y = 0 ↔ x = y := by
  rw [zmodDist_def, Nat.min_eq_zero_iff]
  simp only [ZMod.val_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

/-- Cyclic distance is bounded by `N / 2`. -/
theorem zmodDist_le_half {N : ℕ} [NeZero N] (x y : ZMod N) : zmodDist x y ≤ N / 2 := by
  rw [zmodDist_def]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hnz : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hsum : (x - y).val + (y - x).val = N := by
      rw [← neg_sub x y, ZMod.neg_val, ite_eq_right hnz]
      exact Nat.add_sub_cancel' (ZMod.val_lt _).le
    omega

/-- Equivalence with the representative distance $\min(|x - y|, N - |x - y|)$. -/
theorem zmodDist_eq_min_natAbs {N : ℕ} [NeZero N] (x y : ZMod N) :
    zmodDist x y =
      min ((x.val : ℤ) - y.val).natAbs (N - ((x.val : ℤ) - y.val).natAbs) := by
  rw [zmodDist_def]
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · have hne : y - x ≠ 0 := fun h ↦ by have h1 := (sub_eq_zero.mp h).symm; subst h1; omega
    have hyx := ZMod.val_sub hlt.le
    have hxy : (x - y).val = N - (y.val - x.val) := by
      rw [← neg_sub y x, ZMod.neg_val, ite_eq_right hne, hyx]
    rw [hxy, hyx, show ((x.val : ℤ) - y.val).natAbs = y.val - x.val by omega, min_comm]
  · have h1 := ZMod.val_injective N heq; subst h1; simp
  · have hne : x - y ≠ 0 := fun h ↦ by have h1 := sub_eq_zero.mp h; subst h1; omega
    have hxy := ZMod.val_sub hgt.le
    have hyx : (y - x).val = N - (x.val - y.val) := by
      rw [← neg_sub x y, ZMod.neg_val, ite_eq_right hne, hxy]
    rw [hxy, hyx, show ((x.val : ℤ) - y.val).natAbs = x.val - y.val by omega]

/-- If `zmodDist x 0 = d`, then `x = (d : ZMod N)` or `x = -(d : ZMod N)`. -/
theorem eq_or_eq_neg_of_zmodDist_zero {N : ℕ} [NeZero N] (x : ZMod N) :
    x = (zmodDist x 0 : ZMod N) ∨ x = -(zmodDist x 0 : ZMod N) := by
  rw [zmodDist_zero]
  rcases le_total x.val (-x).val with h | h
  · left; rw [min_eq_left h, ZMod.natCast_zmod_val]
  · right; rw [min_eq_right h, ZMod.natCast_zmod_val, neg_neg]

/-- A $k$-term progression `(a + j • d)_{j < k}` in `ZMod N` is *non-wrapping* if its canonical
representatives in `{0, ..., N - 1}` form a $k$-term arithmetic progression in `ℤ` with nonzero
common difference. -/
def IsNonWrappingAP {N : ℕ} (k : ℕ) (a d : ZMod N) : Prop :=
  ∃ a₀ d₀ : ℤ, d₀ ≠ 0 ∧ ∀ j : Fin k, ((a + j.1 • d).val : ℤ) = a₀ + j.1 * d₀

/-- Definitional formula for `IsNonWrappingAP`. -/
theorem isNonWrappingAP_def {N : ℕ} (k : ℕ) (a d : ZMod N) :
    IsNonWrappingAP k a d ↔
      ∃ a₀ d₀ : ℤ, d₀ ≠ 0 ∧ ∀ j : Fin k, ((a + j.1 • d).val : ℤ) = a₀ + j.1 * d₀ := Iff.rfl

/-- A $k$-AP `(a, d)` with `d ≠ 0` *wraps around* in `ZMod N` if it is not non-wrapping. -/
def WrapsAroundAP {N : ℕ} (k : ℕ) (a d : ZMod N) : Prop :=
  d ≠ 0 ∧ ¬ IsNonWrappingAP k a d

/-- Definitional formula for `WrapsAroundAP`. -/
theorem wrapsAroundAP_def {N : ℕ} (k : ℕ) (a d : ZMod N) :
    WrapsAroundAP k a d ↔ d ≠ 0 ∧ ¬ IsNonWrappingAP k a d := Iff.rfl

private lemma reverse_ap_term {G : Type*} [AddCommGroup G] {k : ℕ} (a d : G) (j : Fin k) :
    (a + (k - 1) • d) + j.1 • (-d) = a + (k - 1 - j.1) • d := by
  have h1 : (k - 1 - j.1) • d + j.1 • d = (k - 1) • d := by
    rw [← add_nsmul, Nat.sub_add_cancel (by omega : j.1 ≤ k - 1)]
  rw [smul_neg, ← sub_eq_add_neg, add_sub_assoc, sub_eq_of_eq_add h1.symm]

/-- Reversing a $k$-AP preserves `IsNonWrappingAP`. -/
theorem isNonWrappingAP_reverse {N : ℕ} (k : ℕ) (a d : ZMod N) :
    IsNonWrappingAP k (a + (k - 1) • d) (-d) ↔ IsNonWrappingAP k a d := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [isNonWrappingAP_def]
  · have hfwd : ∀ a d : ZMod N,
        IsNonWrappingAP k a d → IsNonWrappingAP k (a + (k - 1) • d) (-d) := by
      rintro a d ⟨a₀, d₀, hd₀, h⟩
      refine ⟨a₀ + (k - 1 : ℤ) * d₀, -d₀, neg_ne_zero.mpr hd₀, fun j ↦ ?_⟩
      rw [reverse_ap_term, h ⟨k - 1 - j.1, by omega⟩,
        show ((k - 1 - j.1 : ℕ) : ℤ) = (k - 1 : ℤ) - j.1 by omega]; ring
    refine ⟨fun h ↦ ?_, hfwd a d⟩
    have h2 := hfwd _ _ h
    rwa [reverse_ap_term a d ⟨k - 1, by omega⟩, Nat.sub_self, zero_smul, add_zero, neg_neg] at h2

/-- Reversing a $k$-AP preserves `WrapsAroundAP`. -/
theorem wrapsAroundAP_reverse {N : ℕ} (k : ℕ) (a d : ZMod N) :
    WrapsAroundAP k (a + (k - 1) • d) (-d) ↔ WrapsAroundAP k a d := by
  simp only [wrapsAroundAP_def, neg_ne_zero, isNonWrappingAP_reverse]

/-- Any $k$-AP with `k ≤ 2` and `d ≠ 0` is non-wrapping. -/
theorem isNonWrappingAP_of_le_two {N : ℕ} [NeZero N] {k : ℕ} (hk : k ≤ 2) {a d : ZMod N}
    (hd : d ≠ 0) : IsNonWrappingAP k a d := by
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk1
  · have hk_zero : k = 0 := by omega
    subst hk_zero; exact ⟨0, 1, one_ne_zero, fun j ↦ Fin.elim0 j⟩
  · exact ⟨a.val, 1, one_ne_zero, fun j ↦ by simp⟩
  · have hk_two : k = 2 := by omega
    subst hk_two
    refine ⟨a.val, ((a + d).val : ℤ) - a.val, fun h0 ↦ hd (add_left_cancel (a := a) ?_),
      fun j ↦ by fin_cases j <;> simp⟩
    simpa using ZMod.val_injective N (by omega : (a + d).val = a.val)

/-- No $k$-AP with `k ≤ 2` wraps around. -/
theorem not_wrapsAroundAP_of_le_two {N : ℕ} [NeZero N] {k : ℕ} (hk : k ≤ 2) (a d : ZMod N) :
    ¬ WrapsAroundAP k a d := fun ⟨hd, hnw⟩ ↦ hnw (isNonWrappingAP_of_le_two hk hd)

/-- For `3 ≤ k` and `1 ≤ d.val ≤ N / 2`, a progression `(a, d)` is non-wrapping iff
`a.val + (k - 1) * d.val < N`. -/
theorem isNonWrappingAP_iff_add_lt {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    {a d : ZMod N} (hd : d ≠ 0) (hd_half : d.val ≤ N / 2) :
    IsNonWrappingAP k a d ↔ a.val + (k - 1) * d.val < N := by
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero fun h0 ↦ hd (ZMod.val_injective N (by simp [h0]))
  constructor
  · rintro ⟨a₀, d₀, _, h⟩
    have h0 := h ⟨0, by omega⟩; have h1 := h ⟨1, by omega⟩; have hlast := h ⟨k - 1, by omega⟩
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_smul, one_smul, Nat.cast_one, one_mul]
      at h0 h1
    have ha₀ : a₀ = a.val := h0.symm; subst ha₀
    have hlast_lt : ((a + (k - 1) • d).val : ℤ) < N := by exact_mod_cast ZMod.val_lt _
    have hlast_nn : 0 ≤ ((a + (k - 1) • d).val : ℤ) := Int.natCast_nonneg _
    have ha_lt : (a.val : ℤ) < N := by exact_mod_cast ZMod.val_lt a
    have ha_nn : (0 : ℤ) ≤ a.val := Int.natCast_nonneg _
    have hd₀_bound : 2 * |d₀| < N := by
      have hk2 : (2 : ℤ) ≤ (k - 1 : ℕ) := by omega
      have habs : ((k - 1 : ℕ) : ℤ) * |d₀| < N := by
        rw [← abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((k - 1 : ℕ) : ℤ)), ← abs_mul]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg d₀]
    have hd₀_cast : (d₀ : ZMod N) = d := by
      have h1' : (((a + d).val : ℤ) : ZMod N) = (((a.val : ℤ) + d₀ : ℤ) : ZMod N) := by rw [h1]
      simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h1'
      exact add_left_cancel h1'.symm
    have hd₀_eq : d₀ = d.val := by
      have hd_sub : ((d₀ - d.val : ℤ) : ZMod N) = 0 := by
        push_cast; rw [hd₀_cast, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hd_sub
      have hm0 : m = 0 := by
        by_contra hm_ne; rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt
        · have : 2 * (d.val : ℤ) ≤ N := by exact_mod_cast (by omega : 2 * d.val ≤ N)
          linarith [neg_le_abs d₀, (by nlinarith : d₀ ≤ (d.val : ℤ) - N)]
        · linarith [le_abs_self d₀, (by nlinarith : (N : ℤ) ≤ d₀), abs_nonneg d₀]
      rw [hm0, mul_zero] at hm; linarith
    rw [hd₀_eq] at hlast
    exact_mod_cast (by rw [Nat.cast_add, Nat.cast_mul, ← hlast]; exact hlast_lt :
      ((a.val + (k - 1) * d.val : ℕ) : ℤ) < N)
  · intro hlt; refine ⟨a.val, d.val, by exact_mod_cast hd_pos.ne', fun j ↦ ?_⟩
    have hj_lt : a.val + j.1 * d.val < N :=
      lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right d.val (by omega)) a.val) hlt
    have hval : (a + j.1 • d).val = a.val + j.1 * d.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val d, nsmul_eq_mul,
        ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt hj_lt]
    rw [hval]; push_cast; ring

/-- For `3 ≤ k` and `1 ≤ d.val ≤ N / 2`, a progression `(a, d)` wraps around iff
`N ≤ a.val + (k - 1) * d.val`. -/
theorem wrapsAroundAP_iff_le_add {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    {a d : ZMod N} (hd : d ≠ 0) (hd_half : d.val ≤ N / 2) :
    WrapsAroundAP k a d ↔ N ≤ a.val + (k - 1) * d.val := by
  rw [wrapsAroundAP_def, isNonWrappingAP_iff_add_lt hk hd hd_half, not_lt]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd, h⟩⟩

/-- Lift characterization of `IsNonWrappingAP`: `(a, d)` is non-wrapping iff it lifts to a $k$-AP
in `ℤ` contained in some interval `[(i - 1) * N, i * N - 1]`. -/
theorem isNonWrappingAP_iff_exists_lift {N : ℕ} [NeZero N] {k : ℕ} (a d : ZMod N) :
    IsNonWrappingAP k a d ↔
      ∃ i a₀ d₀ : ℤ, d₀ ≠ 0 ∧ ∀ j : Fin k, (i - 1) * N ≤ a₀ + j.1 * d₀ ∧
        a₀ + j.1 * d₀ ≤ i * N - 1 ∧ ((a₀ + j.1 * d₀ : ℤ) : ZMod N) = a + j.1 • d := by
  constructor
  · rintro ⟨a₀, d₀, hd₀, h⟩; refine ⟨1, a₀, d₀, hd₀, fun j ↦ ?_⟩
    have hlt : ((a + j.1 • d).val : ℤ) < N := by exact_mod_cast ZMod.val_lt _
    have hnn : (0 : ℤ) ≤ ((a + j.1 • d).val : ℤ) := Int.natCast_nonneg _
    rw [h j] at hlt hnn; refine ⟨by linarith, by linarith, ?_⟩; rw [← h j]; simp
  · rintro ⟨i, a₀, d₀, hd₀, h⟩; refine ⟨a₀ - (i - 1) * N, d₀, hd₀, fun j ↦ ?_⟩
    obtain ⟨hlo, hhi, hmod⟩ := h j
    have hshift : ((a₀ - (i - 1) * N + j.1 * d₀ : ℤ) : ZMod N) = a + j.1 • d := by
      rw [show a₀ - (i - 1) * N + j.1 * d₀ = (a₀ + j.1 * d₀) - (i - 1) * N by ring,
        Int.cast_sub, hmod, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, sub_zero]
    set m : ℕ := (a₀ - (i - 1) * N + j.1 * d₀).toNat
    have hm : (m : ℤ) = a₀ - (i - 1) * N + j.1 * d₀ := Int.toNat_of_nonneg (by linarith)
    have hm_lt : m < N := by
      exact_mod_cast hm.symm ▸ (by linarith : a₀ - (i - 1) * N + j.1 * d₀ < N)
    rw [show (a + j.1 • d).val = m by rw [← hshift, ← hm]; simp [Nat.mod_eq_of_lt hm_lt], hm]

/-- No-lift characterization of `WrapsAroundAP`. -/
theorem wrapsAroundAP_iff_no_lift {N : ℕ} [NeZero N] {k : ℕ} {a d : ZMod N} (hd : d ≠ 0) :
    WrapsAroundAP k a d ↔
      ¬ ∃ i a₀ d₀ : ℤ, d₀ ≠ 0 ∧ ∀ j : Fin k, (i - 1) * N ≤ a₀ + j.1 * d₀ ∧
        a₀ + j.1 * d₀ ≤ i * N - 1 ∧ ((a₀ + j.1 * d₀ : ℤ) : ZMod N) = a + j.1 • d := by
  rw [wrapsAroundAP_def, isNonWrappingAP_iff_exists_lift]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hd, h⟩⟩

end CyclicDistanceAndWrapping

/-! ### 2. Balanced intervals and rotation density bounds -/

section BalancedInterval

/-- The balanced interval `{0, ..., M - 1} ∪ {N - M, ..., N - 1}` in `ZMod N`, centered at the
cut between `N - 1` and `0`. -/
def balancedInterval (N M : ℕ) [NeZero N] : Finset (ZMod N) :=
  Finset.univ.filter fun x : ZMod N ↦ x.val < M ∨ N - M ≤ x.val

/-- Definitional formula for `balancedInterval`. -/
theorem balancedInterval_def (N M : ℕ) [NeZero N] :
    balancedInterval N M = Finset.univ.filter fun x : ZMod N ↦ x.val < M ∨ N - M ≤ x.val := rfl

/-- Membership characterization for `balancedInterval`. -/
@[simp]
theorem mem_balancedInterval_iff {N M : ℕ} [NeZero N] {x : ZMod N} :
    x ∈ balancedInterval N M ↔ x.val < M ∨ N - M ≤ x.val := by
  simp [balancedInterval_def]

/-- When `2 * M < N`, `balancedInterval N M` has cardinality `2 * M`. -/
theorem card_balancedInterval {N M : ℕ} [NeZero N] (hMN : 2 * M < N) :
    (balancedInterval N M).card = 2 * M := by
  conv_rhs => rw [← Finset.card_range (2 * M)]
  refine Finset.card_bij (fun (x : ZMod N) _ ↦ if x.val < M then x.val else M + (x.val - (N - M)))
    (fun x hx ↦ Finset.mem_range.mpr (by
      have := ZMod.val_lt x; rcases mem_balancedInterval_iff.mp hx with h | h <;> split_ifs <;>
        omega))
    (fun x₁ hx₁ x₂ hx₂ h ↦ by
      have h1 := mem_balancedInterval_iff.mp hx₁; have h2 := mem_balancedInterval_iff.mp hx₂
      by_cases hx1 : x₁.val < M <;> by_cases hx2 : x₂.val < M <;>
        simp only [hx1, hx2, ↓reduceIte] at h
      · exact ZMod.val_injective N h
      · omega
      · omega
      · exact ZMod.val_injective N (by omega))
    (fun r hr ↦ ?_)
  rw [Finset.mem_range] at hr
  by_cases hrM : r < M
  · refine ⟨(r : ZMod N), mem_balancedInterval_iff.mpr (Or.inl ?_), ?_⟩ <;>
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : r < N), hrM]
  · refine ⟨((N - M + (r - M) : ℕ) : ZMod N), mem_balancedInterval_iff.mpr (Or.inr ?_), ?_⟩ <;>
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]; (try split_ifs) <;> omega

/-- The reflection `x ↦ -1 - x` preserves `balancedInterval N M`. -/
theorem neg_one_sub_mem_balancedInterval_iff {N M : ℕ} [NeZero N] (hMN : M ≤ N) (x : ZMod N) :
    -1 - x ∈ balancedInterval N M ↔ x ∈ balancedInterval N M := by
  have hxlt : x.val < N := ZMod.val_lt x
  have hval : (-1 - x).val = N - 1 - x.val := by
    have hcast : ((N - 1 - x.val : ℕ) : ZMod N) = -1 - x := by
      have hsub : ((N - 1 - x.val : ℕ) : ZMod N) = (N : ZMod N) - 1 - (x.val : ZMod N) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      simpa [ZMod.natCast_self, ZMod.natCast_zmod_val] using hsub
    rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  simp only [mem_balancedInterval_iff, hval]; omega

/-- Any element within cyclic distance strictly less than `M` of `0` belongs to
`balancedInterval N M`. -/
theorem mem_balancedInterval_of_zmodDist_lt {N M : ℕ} [NeZero N] {x : ZMod N}
    (hx : zmodDist x 0 < M) : x ∈ balancedInterval N M := by
  rw [zmodDist_zero, min_lt_iff] at hx; rw [mem_balancedInterval_iff]
  rcases hx with h1 | h2
  · exact Or.inl h1
  · by_cases hx0 : x = 0
    · subst hx0; rw [ZMod.val_zero]; exact Or.inl (by omega)
    · rw [ZMod.neg_val, ite_eq_right hx0] at h2; have := ZMod.val_lt x; exact Or.inr (by omega)

private lemma nat_ceil_div_le_iff {a b j : ℕ} (hb : 0 < b) :
    (a + b - 1) / b ≤ j ↔ a ≤ j * b := by
  constructor
  · intro h
    have h1 : a + b - 1 < ((a + b - 1) / b + 1) * b := by
      nlinarith [Nat.div_add_mod (a + b - 1) b, Nat.mod_lt (a + b - 1) hb]
    have h2 : ((a + b - 1) / b + 1) * b ≤ (j + 1) * b := Nat.mul_le_mul_right b (Nat.succ_le_succ h)
    have h3 : (j + 1) * b = j * b + b := by ring
    omega
  · intro h
    have h1 : a + b - 1 < (j + 1) * b := by
      have : (j + 1) * b = j * b + b := by ring
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr h1)

private lemma count_ap_in_subinterval (N d₀ i L R : ℕ) (hd₀ : 0 < d₀) (hLR : L ≤ R) :
    ((R - L : ℤ) - (d₀ - 1 : ℤ)) ≤
      (((Finset.Ico ((i * N + L + d₀ - 1) / d₀) ((i * N + R + d₀ - 1) / d₀)).card : ℕ) : ℤ) *
        d₀ := by
  set j₁ := (i * N + L + d₀ - 1) / d₀; set j₂ := (i * N + R + d₀ - 1) / d₀
  have hj_le : j₁ ≤ j₂ := Nat.div_le_div_right (by omega)
  have h1 : j₁ * d₀ ≤ i * N + L + d₀ - 1 := by rw [mul_comm]; exact Nat.mul_div_le _ d₀
  have h2 : i * N + R + d₀ - 1 < (j₂ + 1) * d₀ := by
    have hmod : j₂ * d₀ + (i * N + R + d₀ - 1) % d₀ = i * N + R + d₀ - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod _ d₀
    nlinarith [Nat.mod_lt (i * N + R + d₀ - 1) hd₀]
  rw [Nat.card_Ico, show ((j₂ - j₁ : ℕ) : ℤ) = (j₂ : ℤ) - j₁ by omega]
  have h1' : ((j₁ * d₀ : ℕ) : ℤ) ≤ ((i * N + L + d₀ - 1 : ℕ) : ℤ) := by exact_mod_cast h1
  have h2' : ((i * N + R + d₀ - 1 : ℕ) : ℤ) < (((j₂ + 1) * d₀ : ℕ) : ℤ) := by exact_mod_cast h2
  have h1z : (j₁ : ℤ) * d₀ ≤ (i : ℤ) * N + L + d₀ - 1 := by push_cast at h1'; omega
  have h2z : (i : ℤ) * N + R + d₀ - 1 < ((j₂ : ℤ) + 1) * d₀ := by push_cast at h2'; omega
  nlinarith

private lemma balancedInterval_full_rotation_card {N M : ℕ} [NeZero N] (hMN : 2 * M < N)
    (a d : ZMod N) (hd_pos : 0 < d.val) (hd_le : d.val ≤ M) (i : ℕ) :
    2 * M / d.val - 1 ≤
      ((Finset.Ico ((i * N + d.val - 1) / d.val) (((i + 1) * N + d.val - 1) / d.val)).filter
        fun j : ℕ ↦ a + j • d ∈ balancedInterval N M).card := by
  set d₀ := d.val; set lo := (i * N + d₀ - 1) / d₀
  set hi := ((i + 1) * N + d₀ - 1) / d₀; set m := a.val
  have hm_lt : m < N := ZMod.val_lt a; have hiN_eq : (i + 1) * N = i * N + N := Nat.succ_mul i N
  let good : ℕ → Prop := fun y ↦ m + y < M ∨ (N - M ≤ m + y ∧ m + y < N + M) ∨ 2 * N - M ≤ m + y
  have hmem_of_bounds : ∀ j L R : ℕ, L ≤ R → R ≤ N →
      j ∈ Finset.Ico ((i * N + L + d₀ - 1) / d₀) ((i * N + R + d₀ - 1) / d₀) →
      j ∈ Finset.Ico lo hi ∧ i * N + L ≤ j * d₀ ∧ j * d₀ < i * N + R := by
    intro j L R hLR hRN hj; rw [Finset.mem_Ico] at hj ⊢
    have hj_hi : j * d₀ < i * N + R := by
      by_contra hnot; push Not at hnot; have := (nat_ceil_div_le_iff hd_pos).mpr hnot; omega
    refine ⟨⟨(nat_ceil_div_le_iff hd_pos).mpr
      (by have := (nat_ceil_div_le_iff hd_pos).mp hj.1; omega), ?_⟩,
      (nat_ceil_div_le_iff hd_pos).mp hj.1, hj_hi⟩
    by_contra hnot; push Not at hnot
    have := (nat_ceil_div_le_iff hd_pos).mp hnot; rw [hiN_eq] at this; omega
  have hS_sub : ∀ L R : ℕ, L ≤ R → R ≤ N → (∀ y, L ≤ y → y < R → good y) →
      Finset.Ico ((i * N + L + d₀ - 1) / d₀) ((i * N + R + d₀ - 1) / d₀) ⊆
        (Finset.Ico lo hi).filter fun j : ℕ ↦ a + j • d ∈ balancedInterval N M := by
    intro L R hLR hRN hcond j hj
    obtain ⟨hj_ico, hj1, hj2⟩ := hmem_of_bounds j L R hLR hRN hj
    refine Finset.mem_filter.mpr ⟨hj_ico, ?_⟩
    have heq : a + j • d = ((m + (j * d₀ - i * N) : ℕ) : ZMod N) := by
      have h1 : ((m + (j * d₀ - i * N) + i * N : ℕ) : ZMod N) = a + j • d := by
        rw [show m + (j * d₀ - i * N) + i * N = m + j * d₀ by omega, Nat.cast_add, Nat.cast_mul,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, nsmul_eq_mul]
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using h1.symm
    rw [mem_balancedInterval_iff, heq, ZMod.val_natCast]
    rcases hcond (j * d₀ - i * N) (by omega) (by omega) with h1 | ⟨h2a, h2b⟩ | h3
    · rw [Nat.mod_eq_of_lt (by omega)]; exact Or.inl h1
    · by_cases hltN : m + (j * d₀ - i * N) < N
      · rw [Nat.mod_eq_of_lt hltN]; exact Or.inr h2a
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; exact Or.inl (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; exact Or.inr (by omega)
  have hmod := Nat.div_add_mod (2 * M) d₀; have hmlt := Nat.mod_lt (2 * M) hd_pos
  have hq_ge : 1 ≤ 2 * M / d₀ := Nat.div_pos (by omega) hd_pos
  have hdiv_z : ((2 * M : ℕ) : ℤ) = ((2 * M / d₀ : ℕ) : ℤ) * d₀ + ((2 * M % d₀ : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, mul_comm (2 * M / d₀) d₀, hmod]
  have hsingle : ∀ L R : ℕ, L ≤ R → R ≤ N → R - L = 2 * M → (∀ y, L ≤ y → y < R → good y) →
      2 * M / d₀ - 1 ≤
        ((Finset.Ico lo hi).filter fun j : ℕ ↦ a + j • d ∈ balancedInterval N M).card := by
    intro L R hLR hRN hlen hcond
    have hc := count_ap_in_subinterval N d₀ i L R hd_pos hLR
    have hcard_le := Finset.card_le_card (hS_sub L R hLR hRN hcond)
    suffices h : ((2 * M / d₀ - 1 : ℕ) : ℤ) <
        ((Finset.Ico ((i * N + L + d₀ - 1) / d₀) ((i * N + R + d₀ - 1) / d₀)).card : ℤ) by omega
    by_contra hnot; push Not at hnot
    have := mul_le_mul_of_nonneg_right hnot (by positivity : (0 : ℤ) ≤ d₀)
    have : ((2 * M / d₀ - 1 : ℕ) : ℤ) = ((2 * M / d₀ : ℕ) : ℤ) - 1 := by omega
    have : (R : ℤ) - L = ((2 * M : ℕ) : ℤ) := by omega
    nlinarith
  have htwo : ∀ A B : ℕ, A ≤ B → B ≤ N → A + (N - B) = 2 * M →
      (∀ y, y < A → good y) → (∀ y, B ≤ y → y < N → good y) →
      2 * M / d₀ - 1 ≤
        ((Finset.Ico lo hi).filter fun j : ℕ ↦ a + j • d ∈ balancedInterval N M).card := by
    intro A B hAB hBN hlen hcondA hcondB
    set S₁ := Finset.Ico ((i * N + 0 + d₀ - 1) / d₀) ((i * N + A + d₀ - 1) / d₀)
    set S₂ := Finset.Ico ((i * N + B + d₀ - 1) / d₀) ((i * N + N + d₀ - 1) / d₀)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      obtain ⟨_, _, hjA⟩ := hmem_of_bounds j 0 A (Nat.zero_le A) (hAB.trans hBN) hj1
      obtain ⟨_, hjB, _⟩ := hmem_of_bounds j B N hBN le_rfl hj2; omega
    have hcard_sum : S₁.card + S₂.card ≤
        ((Finset.Ico lo hi).filter fun j : ℕ ↦ a + j • d ∈ balancedInterval N M).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset
        (hS_sub 0 A (Nat.zero_le A) (hAB.trans hBN) fun y _ hy ↦ hcondA y hy)
        (hS_sub B N hBN le_rfl hcondB))
    have hc1 := count_ap_in_subinterval N d₀ i 0 A hd_pos (Nat.zero_le A)
    have hc2 := count_ap_in_subinterval N d₀ i B N hd_pos hBN
    have hq_ge2 : 2 ≤ 2 * M / d₀ := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
    suffices h : ((2 * M / d₀ - 1 : ℕ) : ℤ) - 1 < (S₁.card : ℤ) + (S₂.card : ℤ) by omega
    by_contra hnot; push Not at hnot
    have := mul_le_mul_of_nonneg_right hnot (by positivity : (0 : ℤ) ≤ d₀)
    have : ((2 * M / d₀ - 1 : ℕ) : ℤ) = ((2 * M / d₀ : ℕ) : ℤ) - 1 := by omega
    have : ((A : ℤ) - (0 : ℕ)) + ((N : ℤ) - B) = ((2 * M : ℕ) : ℤ) := by omega
    nlinarith
  by_cases hm1 : m < M
  · exact htwo (M - m) (N - M - m) (by omega) (by omega) (by omega)
      (fun _ hy ↦ Or.inl (by omega)) (fun _ hy1 hy2 ↦ Or.inr (Or.inl ⟨by omega, by omega⟩))
  · by_cases hm2 : m ≤ N - M
    · exact hsingle (N - M - m) (N + M - m) (by omega) (by omega) (by omega)
        (fun _ hy1 hy2 ↦ Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact htwo (N + M - m) (2 * N - M - m) (by omega) (by omega) (by omega)
        (fun _ hy ↦ Or.inr (Or.inl ⟨by omega, by omega⟩))
        (fun _ hy1 hy2 ↦ Or.inr (Or.inr (by omega)))

private lemma card_filter_ge_of_rot_coeff {k N M : ℕ} [NeZero N] (hMN : 2 * M < N)
    {a d : ZMod N} (hd_pos : 0 < d.val) (hd_le : d.val ≤ M) {r q_div : ℝ} (hq_div : 0 < q_div)
    (hr : r * ((2 * M : ℝ) / d.val) ≤ ((2 * M / d.val - 1 : ℕ) : ℝ))
    (hC_ratio : (1 : ℝ) / q_div * (((k * d.val) / N : ℕ) + 1) ≤ ((k * d.val) / N : ℕ) * r) :
    (k : ℝ) * (2 * M : ℝ) / (q_div * N : ℝ) ≤
      ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card : ℝ) := by
  set d₀ := d.val; set C := (k * d₀) / N
  let rot : ℕ → Finset ℕ := fun i ↦
    (Finset.Ico ((i * N + d₀ - 1) / d₀) (((i + 1) * N + d₀ - 1) / d₀)).filter
      fun j : ℕ ↦ a + j • d ∈ balancedInterval N M
  have hrot_bds : ∀ i j : ℕ, j ∈ rot i → i * N ≤ j * d₀ ∧ j * d₀ < (i + 1) * N := by
    intro i j hj; rw [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨(nat_ceil_div_le_iff hd_pos).mp hj.1.1, ?_⟩
    by_contra hnot; push Not at hnot; have := (nat_ceil_div_le_iff hd_pos).mpr hnot; omega
  have hdisj : (Finset.range C : Set ℕ).PairwiseDisjoint rot := by
    intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro j hj1 hj2
    have h1 := hrot_bds i₁ j hj1; have h2 := hrot_bds i₂ j hj2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_right N (Nat.add_one_le_iff.mpr hlt); omega
    · have := Nat.mul_le_mul_right N (Nat.add_one_le_iff.mpr hgt); omega
  have hbi_sub : (Finset.range C).biUnion rot ⊆
      (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).image
        (fun j : Fin k ↦ j.1) := by
    intro j hj; rw [Finset.mem_biUnion] at hj; obtain ⟨i, hi, hj_mem⟩ := hj
    rw [Finset.mem_range] at hi; have hjb := (hrot_bds i j hj_mem).2
    have h1 := Nat.mul_le_mul_right N (Nat.add_one_le_iff.mpr hi)
    have h2 : C * N ≤ k * d₀ := Nat.div_mul_le_self (k * d₀) N
    have hj_k : j < k := (Nat.mul_lt_mul_right hd_pos).mp (by omega)
    exact Finset.mem_image.mpr
      ⟨⟨j, hj_k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj_mem).2⟩, rfl⟩
  have hcard_bi : C * (2 * M / d₀ - 1) ≤
      (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine le_trans ?_ (Finset.card_le_card hbi_sub)
    rw [Finset.card_biUnion hdisj]
    calc C * (2 * M / d₀ - 1) = ∑ _i ∈ Finset.range C, (2 * M / d₀ - 1) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range C, (rot i).card :=
          Finset.sum_le_sum fun i _ ↦ balancedInterval_full_rotation_card hMN a d hd_pos hd_le i
  have hcard_real : (C : ℝ) * ((2 * M / d₀ - 1 : ℕ) : ℝ) ≤
      ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card : ℝ) := by
    exact_mod_cast hcard_bi
  have hd_pos_r : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hk_lt : (k : ℝ) * d₀ < ((C : ℝ) + 1) * N := by
    have := Nat.div_add_mod (k * d₀) N; have := Nat.mod_lt (k * d₀) (NeZero.pos N)
    exact_mod_cast (by change k * d₀ < (k * d₀ / N + 1) * N; nlinarith : k * d₀ < (C + 1) * N)
  have hstep1 : ((k : ℝ) * d₀ / N) * ((2 * M : ℝ) / d₀) / q_div ≤
      (((C : ℝ) + 1) * N / N) * ((2 * M : ℝ) / d₀) / q_div :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hk_lt.le hN_pos.le) (by positivity)) hq_div.le
  calc (k : ℝ) * (2 * M : ℝ) / (q_div * N : ℝ)
      = ((k : ℝ) * d₀ / N) * ((2 * M : ℝ) / d₀) / q_div := by field_simp
    _ ≤ (((C : ℝ) + 1) * N / N) * ((2 * M : ℝ) / d₀) / q_div := hstep1
    _ = (1 / q_div * ((C : ℝ) + 1)) * ((2 * M : ℝ) / d₀) := by
        rw [mul_div_cancel_right₀ _ hN_pos.ne']; ring
    _ ≤ ((C : ℝ) * r) * ((2 * M : ℝ) / d₀) := mul_le_mul_of_nonneg_right hC_ratio (by positivity)
    _ = (C : ℝ) * (r * ((2 * M : ℝ) / d₀)) := by ring
    _ ≤ (C : ℝ) * ((2 * M / d₀ - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg C)
    _ ≤ _ := hcard_real

private lemma card_ap_inter_eq_filter {k N : ℕ} [NeZero N] (hN : N.Prime) (hkN : k ≤ N)
    {a d : ZMod N} (hd : d ≠ 0) (T : Finset (ZMod N)) :
    (Finset.univ.image fun j : Fin k ↦ a + j.1 • d).card = k ∧
      ((Finset.univ.image fun j : Fin k ↦ a + j.1 • d) ∩ T).card =
        (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ T).card := by
  have hfac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod N) → k ≤ p := by
    intro p hp hpdvd; rw [ZMod.card, hN.dvd_iff_eq hp.ne_one] at hpdvd; omega
  have hinj := ap_injective_of_no_small_prime_factor hfac a hd
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin], ?_⟩
  symm
  refine Finset.card_bij (fun (j : Fin k) _ ↦ a + j.1 • d)
    (fun j hj ↦ Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j),
      (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ heq ↦ hinj heq) (fun x hx ↦ ?_)
  obtain ⟨hj_img, hxT⟩ := Finset.mem_inter.mp hx
  obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp hj_img
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_eq.symm ▸ hxT⟩, hj_eq⟩

private lemma ap_image_eq_univ_of_prime_le {k N : ℕ} [NeZero N] (hN : N.Prime) (hNk : N ≤ k)
    (a : ZMod N) {d : ZMod N} (hd : d ≠ 0) :
    (Finset.univ.image fun j : Fin k ↦ a + j.1 • d) = Finset.univ := by
  have hfac : ∀ p : ℕ, p.Prime → p ∣ Fintype.card (ZMod N) → N ≤ p := by
    intro p hp hpdvd; rw [ZMod.card, hN.dvd_iff_eq hp.ne_one] at hpdvd; omega
  have hinj := ap_injective_of_no_small_prime_factor hfac a hd
  have hbij : Function.Bijective fun j : Fin N ↦ a + j.1 • d :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩
  ext x
  refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ?_⟩
  obtain ⟨j, hj⟩ := hbij.2 x
  exact Finset.mem_image.mpr ⟨⟨j.1, j.isLt.trans_le hNk⟩, Finset.mem_univ _, hj⟩

/-- Large-span balanced-interval density bound (sequence-index form): if `I = balancedInterval N M`
has size `2 * M < N`, `1 ≤ d.val ≤ M`, and `9 * N ≤ k * d.val`, then `I` contains at least a
`|I| / (5 * N)` fraction of the $k$-AP `(a, d)`. -/
theorem balancedInterval_ap_density_of_large_span {k N M : ℕ} [NeZero N]
    (hMN : 2 * M < N) {a d : ZMod N}
    (hd_pos : 0 < d.val) (hd_le : d.val ≤ M) (hspan : 9 * N ≤ k * d.val) :
    (k : ℝ) * ((balancedInterval N M).card : ℝ) / (5 * N : ℝ) ≤
      ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card : ℝ) := by
  rw [card_balancedInterval hMN]; push_cast
  have hd_pos_r : (0 : ℝ) < d.val := Nat.cast_pos.mpr hd_pos
  have hq2 : 2 ≤ 2 * M / d.val := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
  have hq_real : (2 * M : ℝ) / d.val < ((2 * M / d.val : ℕ) : ℝ) + 1 :=
    (div_lt_iff₀ hd_pos_r).mpr (by exact_mod_cast
      (by nlinarith [Nat.lt_div_mul_add hd_pos (a := 2 * M)] : 2 * M < (2 * M / d.val + 1) * d.val))
  have hthird : (1 / 3 : ℝ) * ((2 * M : ℝ) / d.val) ≤ ((2 * M / d.val - 1 : ℕ) : ℝ) := by
    have hq2r : (2 : ℝ) ≤ ((2 * M / d.val : ℕ) : ℝ) := by exact_mod_cast hq2
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hC9 : (9 : ℝ) ≤ ((k * d.val / N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_div_iff_mul_le (NeZero.pos N)).mpr hspan
  exact card_filter_ge_of_rot_coeff hMN hd_pos hd_le (by norm_num) hthird (by linarith)

/-- Set-intersection version of `balancedInterval_ap_density_of_large_span` when `N` is prime. -/
theorem balancedInterval_ap_inter_card_of_large_span {k N M : ℕ} [NeZero N] (hN : N.Prime)
    (hMN : 2 * M < N) {a d : ZMod N} (hd_pos : 0 < d.val) (hd_le : d.val ≤ M)
    (hspan : 9 * N ≤ k * d.val) :
    let P : Finset (ZMod N) := Finset.univ.image fun j : Fin k ↦ a + j.1 • d
    (P.card : ℝ) * ((balancedInterval N M).card : ℝ) / (5 * N : ℝ) ≤
      ((P ∩ balancedInterval N M).card : ℝ) := by
  have hd_ne : d ≠ 0 := fun h0 ↦ by subst h0; simp at hd_pos
  by_cases hkN : k ≤ N
  · obtain ⟨hP, hinter⟩ := card_ap_inter_eq_filter hN hkN hd_ne (balancedInterval N M)
    dsimp only; rw [hP, hinter]
    exact balancedInterval_ap_density_of_large_span hMN hd_pos hd_le hspan
  · have hP_univ := ap_image_eq_univ_of_prime_le hN (by omega : N ≤ k) a hd_ne
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
    dsimp only
    rw [hP_univ, Finset.univ_inter, Finset.card_univ, ZMod.card]
    have hdiv : (N : ℝ) * ((balancedInterval N M).card : ℝ) / (5 * N : ℝ) =
        ((balancedInterval N M).card : ℝ) / 5 := by field_simp
    rw [hdiv]
    linarith [Nat.cast_nonneg (α := ℝ) (balancedInterval N M).card]

/-- Wrapping balanced-interval density bound (sequence-index form): if `I = balancedInterval N M`
has size `2 * M < N`, `(a, d)` wraps around, `1 ≤ d.val`, and `4 * d.val ≤ M`, then `I` contains at
least a `|I| / (4 * N)` fraction of the $k$-AP `(a, d)`. -/
theorem balancedInterval_ap_density_of_wrapping {k N M : ℕ} [NeZero N]
    (hMN : 2 * M < N) {a d : ZMod N} (hd_pos : 0 < d.val) (hd_le : 4 * d.val ≤ M)
    (hwrap : WrapsAroundAP k a d) :
    (k : ℝ) * ((balancedInterval N M).card : ℝ) / (4 * N : ℝ) ≤
      ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card : ℝ) := by
  rw [card_balancedInterval hMN]; push_cast
  have hd_pos_r : (0 : ℝ) < d.val := Nat.cast_pos.mpr hd_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  by_cases hfull : N ≤ k * d.val
  · have hq8 : 8 ≤ 2 * M / d.val := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
    have hq_real : (2 * M : ℝ) / d.val < ((2 * M / d.val : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hd_pos_r).mpr (by exact_mod_cast
        (by nlinarith [Nat.lt_div_mul_add hd_pos (a := 2 * M)] :
          2 * M < (2 * M / d.val + 1) * d.val))
    have hsev : (7 / 9 : ℝ) * ((2 * M : ℝ) / d.val) ≤ ((2 * M / d.val - 1 : ℕ) : ℝ) := by
      have hq8r : (8 : ℝ) ≤ ((2 * M / d.val : ℕ) : ℝ) := by exact_mod_cast hq8
      rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hC1 : (1 : ℝ) ≤ ((k * d.val / N : ℕ) : ℝ) :=
      by exact_mod_cast (Nat.le_div_iff_mul_le (NeZero.pos N)).mpr (by simpa using hfull)
    exact card_filter_ge_of_rot_coeff hMN hd_pos (by omega) (by norm_num) hsev (by linarith)
  · push Not at hfull
    by_cases hall : ∀ j : Fin k, a + j.1 • d ∈ balancedInterval N M
    · have hfilt : (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M) =
          Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hall j
      rw [hfilt, Finset.card_univ, Fintype.card_fin]
      have hMN_real : (2 * M : ℝ) ≤ 4 * N := by exact_mod_cast (by omega : 2 * M ≤ 4 * N)
      calc (k : ℝ) * (2 * M : ℝ) / (4 * N : ℝ) ≤ (k : ℝ) * (4 * N : ℝ) / (4 * N : ℝ) := by gcongr
        _ = (k : ℝ) := mul_div_cancel_right₀ _ (by positivity)
    · push Not at hall; obtain ⟨j_out, hj_out⟩ := hall
      have hk3 : 3 ≤ k := by by_contra hlt; exact not_wrapsAroundAP_of_le_two (by omega) a d hwrap
      have hwrap_add := (wrapsAroundAP_iff_le_add hk3 hwrap.1 (by omega)).mp hwrap
      have ha_lt := ZMod.val_lt a
      have hk_mul_lt : (k - 1) * d.val < N :=
        lt_of_le_of_lt (Nat.mul_le_mul_right d.val (Nat.sub_le k 1)) hfull
      set j₀ := (N - 1 - a.val) / d.val
      have hj₀_lo : a.val + j₀ * d.val < N := by
        have : j₀ * d.val ≤ N - 1 - a.val := Nat.div_mul_le_self (N - 1 - a.val) d.val; omega
      have hj₀_hi : N ≤ a.val + (j₀ + 1) * d.val := by
        have hmod := Nat.div_add_mod (N - 1 - a.val) d.val
        have hmlt := Nat.mod_lt (N - 1 - a.val) hd_pos
        change d.val * j₀ + (N - 1 - a.val) % d.val = N - 1 - a.val at hmod
        have hsub : N - 1 - a.val + 1 + a.val = N := by omega
        nlinarith
      have hj₀_lt : j₀ + 1 < k := by
        by_contra hnot; have hle_k : k - 1 ≤ j₀ := by omega
        have := Nat.mul_le_mul_right d.val hle_k; omega
      have hval_le : ∀ j : Fin k, j.1 ≤ j₀ →
          (a + j.1 • d).val = a.val + j.1 * d.val := fun j hj ↦ by
        have := Nat.mul_le_mul_right d.val hj
        conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val d, nsmul_eq_mul,
          ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hval_ge : ∀ j : Fin k, j₀ + 1 ≤ j.1 →
          (a + j.1 • d).val = a.val + j.1 * d.val - N := fun j hj ↦ by
        have := Nat.mul_le_mul_right d.val hj
        have := Nat.mul_le_mul_right d.val (by omega : j.1 ≤ k - 1)
        conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val d, nsmul_eq_mul,
          ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast,
          Nat.mod_eq_sub_mod (by omega : N ≤ a.val + j.1 * d.val),
          Nat.mod_eq_of_lt (by omega : a.val + j.1 * d.val - N < N)]
      have hq_le_card : M / d.val ≤
          (Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card := by
        rw [← Finset.card_image_of_injective _ Fin.val_injective, ← Finset.card_range (M / d.val)]
        have hdiv := Nat.div_mul_le_self M d.val
        by_cases hjout : j₀ + 1 ≤ j_out.1
        · set b := a.val + (j₀ + 1) * d.val - N
          have hb_lt : b < d.val := by have : (j₀ + 1) * d.val = j₀ * d.val + d.val := by ring
                                       omega
          have hout_val : (a + j_out.1 • d).val = b + (j_out.1 - (j₀ + 1)) * d.val := by
            rw [hval_ge j_out hjout]
            have : j_out.1 * d.val = (j₀ + 1) * d.val + (j_out.1 - (j₀ + 1)) * d.val := by
              rw [← add_mul, Nat.add_sub_cancel' hjout]
            omega
          have hM_le_out : M ≤ b + (j_out.1 - (j₀ + 1)) * d.val := by
            rw [← hout_val]; by_contra hlt
            exact hj_out (mem_balancedInterval_iff.mpr (Or.inl (by omega)))
          refine Finset.card_le_card_of_injOn (fun s ↦ j₀ + 1 + s) (fun s hs ↦ ?_)
            (fun _ _ _ _ h ↦ by dsimp only at h; omega)
          rw [Finset.mem_coe, Finset.mem_range] at hs
          have hs_mul := Nat.mul_le_mul_right d.val (Nat.add_one_le_iff.mpr hs)
          have hs_mul' : (s + 1) * d.val = s * d.val + d.val := by ring
          have hbs_lt : b + s * d.val < M := by omega
          have hs_lt_diff : s < j_out.1 - (j₀ + 1) := by
            by_contra hnot; have := Nat.mul_le_mul_right d.val (by omega : j_out.1 - (j₀ + 1) ≤ s)
            omega
          have hj_k : j₀ + 1 + s < k := by omega
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j₀ + 1 + s, hj_k⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, mem_balancedInterval_iff.mpr (Or.inl ?_)⟩, rfl⟩)
          have hval_s := hval_ge ⟨j₀ + 1 + s, hj_k⟩ (by dsimp only; omega)
          change (a + (j₀ + 1 + s) • d).val = a.val + (j₀ + 1 + s) * d.val - N at hval_s
          have : (j₀ + 1 + s) * d.val = (j₀ + 1) * d.val + s * d.val := by ring
          change (a + (j₀ + 1 + s) • d).val < M; omega
        · have hjout_le : j_out.1 ≤ j₀ := by omega
          set b' := N - 1 - (a.val + j₀ * d.val)
          have hb'_lt : b' < d.val := by have : (j₀ + 1) * d.val = j₀ * d.val + d.val := by ring
                                         omega
          have hout_val : (a + j_out.1 • d).val = N - 1 - (b' + (j₀ - j_out.1) * d.val) := by
            rw [hval_le j_out hjout_le]
            have : j₀ * d.val = j_out.1 * d.val + (j₀ - j_out.1) * d.val := by
              rw [← add_mul, Nat.add_sub_cancel' hjout_le]
            omega
          have hM_le_out : M ≤ b' + (j₀ - j_out.1) * d.val := by
            have : (a + j_out.1 • d).val < N - M := by
              by_contra hge; exact hj_out (mem_balancedInterval_iff.mpr (Or.inr (by omega)))
            omega
          have hs_lt_j₀ : ∀ s ∈ Finset.range (M / d.val), s < j₀ - j_out.1 := by
            intro s hs; rw [Finset.mem_range] at hs
            have hs_mul := Nat.mul_le_mul_right d.val (Nat.add_one_le_iff.mpr hs)
            have hs_mul' : (s + 1) * d.val = s * d.val + d.val := by ring
            have hbs_lt : b' + s * d.val < M := by omega
            by_contra hnot; have := Nat.mul_le_mul_right d.val (by omega : j₀ - j_out.1 ≤ s)
            omega
          refine Finset.card_le_card_of_injOn (fun s ↦ j₀ - s) (fun s hs ↦ ?_)
            (fun s₁ hs₁ s₂ hs₂ h ↦ by
              have := hs_lt_j₀ s₁ (Finset.mem_coe.mp hs₁)
              have := hs_lt_j₀ s₂ (Finset.mem_coe.mp hs₂)
              dsimp only at h; omega)
          have hs_lt_diff := hs_lt_j₀ s hs; have hs0 : s ≤ j₀ := by omega
          have hj_k : j₀ - s < k := by omega
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j₀ - s, hj_k⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, mem_balancedInterval_iff.mpr (Or.inr ?_)⟩, rfl⟩)
          have hval_s := hval_le ⟨j₀ - s, hj_k⟩ (by dsimp only; omega)
          change (a + (j₀ - s) • d).val = a.val + (j₀ - s) * d.val at hval_s
          have : j₀ * d.val = (j₀ - s) * d.val + s * d.val := by
            rw [← add_mul, Nat.sub_add_cancel hs0]
          have hs_mul :=
            Nat.mul_le_mul_right d.val (Nat.add_one_le_iff.mpr (Finset.mem_range.mp hs))
          have hs_mul' : (s + 1) * d.val = s * d.val + d.val := by ring
          change N - M ≤ (a + (j₀ - s) • d).val; omega
      have hq_real : (M : ℝ) / (2 * d.val) ≤ ((M / d.val : ℕ) : ℝ) := by
        have h1 : (M : ℝ) / d.val < ((M / d.val : ℕ) : ℝ) + 1 :=
          (div_lt_iff₀ hd_pos_r).mpr (by exact_mod_cast
            (by nlinarith [Nat.lt_div_mul_add hd_pos (a := M)] : M < (M / d.val + 1) * d.val))
        have h4 : (4 : ℝ) ≤ (M : ℝ) / d.val := (le_div_iff₀ hd_pos_r).mpr (by exact_mod_cast hd_le)
        linarith [show (M : ℝ) / (2 * d.val) = (1 / 2 : ℝ) * ((M : ℝ) / d.val) by ring]
      have hk_lt_real : (k : ℝ) < (N : ℝ) / d.val :=
        (lt_div_iff₀ hd_pos_r).mpr (by exact_mod_cast hfull)
      have hq_cast : ((M / d.val : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun j : Fin k ↦ a + j.1 • d ∈ balancedInterval N M).card : ℝ) := by
        exact_mod_cast hq_le_card
      calc (k : ℝ) * (2 * M : ℝ) / (4 * N : ℝ)
          ≤ ((N : ℝ) / d.val) * (2 * M : ℝ) / (4 * N : ℝ) := by
            have : (0 : ℝ) ≤ M := by positivity
            gcongr
        _ = (M : ℝ) / (2 * d.val) := by field_simp; norm_num; ring
        _ ≤ ((M / d.val : ℕ) : ℝ) := hq_real
        _ ≤ _ := hq_cast

/-- Set-intersection version of `balancedInterval_ap_density_of_wrapping` when `N` is prime. -/
theorem balancedInterval_ap_inter_card_of_wrapping {k N M : ℕ} [NeZero N] (hN : N.Prime)
    (hMN : 2 * M < N) {a d : ZMod N} (hd_pos : 0 < d.val) (hd_le : 4 * d.val ≤ M)
    (hwrap : WrapsAroundAP k a d) :
    let P : Finset (ZMod N) := Finset.univ.image fun j : Fin k ↦ a + j.1 • d
    (P.card : ℝ) * ((balancedInterval N M).card : ℝ) / (4 * N : ℝ) ≤
      ((P ∩ balancedInterval N M).card : ℝ) := by
  by_cases hkN : k ≤ N
  · obtain ⟨hP, hinter⟩ := card_ap_inter_eq_filter hN hkN hwrap.1 (balancedInterval N M)
    dsimp only; rw [hP, hinter]
    exact balancedInterval_ap_density_of_wrapping hMN hd_pos hd_le hwrap
  · have hP_univ := ap_image_eq_univ_of_prime_le hN (by omega : N ≤ k) a hwrap.1
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN.pos
    dsimp only
    rw [hP_univ, Finset.univ_inter, Finset.card_univ, ZMod.card]
    have hdiv : (N : ℝ) * ((balancedInterval N M).card : ℝ) / (4 * N : ℝ) =
        ((balancedInterval N M).card : ℝ) / 4 := by field_simp
    rw [hdiv]
    linarith [Nat.cast_nonneg (α := ℝ) (balancedInterval N M).card]

end BalancedInterval

/-! ### 3. Dense interval hitting sets -/

section IntervalDense

private def finSubsetFinset (p t : ℕ) : Finset (Finset (Fin p)) :=
  (Finset.univ : Finset (Fin p)).powersetCard t

private lemma card_finSubsetFinset (p t : ℕ) : (finSubsetFinset p t).card = p.choose t := by
  simp [finSubsetFinset]

private noncomputable def uniformFinSubsetPMF (p t : ℕ) (htp : t ≤ p) :
    PMF (Fin (finSubsetFinset p t).card) :=
  PMF.ofFintype (fun _ ↦ ((finSubsetFinset p t).card : ℝ≥0∞)⁻¹) (by
    have hpos : 0 < (finSubsetFinset p t).card := by
      rw [card_finSubsetFinset]; exact Nat.choose_pos htp
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)])

private lemma real_uniformFinSubsetPMF_subset_le {p t : ℕ} (hp : 0 < p) (htp : t ≤ p)
    (B : Finset (Fin p)) (e : finSubsetFinset p t ≃ Fin (finSubsetFinset p t).card) :
    (uniformFinSubsetPMF p t htp).toMeasure.real {x | (e.symm x).1 ⊆ B} ≤
      ((B.card : ℝ) / p) ^ t := by
  have hterm : ∀ x : Fin (finSubsetFinset p t).card,
      ({x : Fin (finSubsetFinset p t).card | (e.symm x).1 ⊆ B}.indicator
        (uniformFinSubsetPMF p t htp) x) =
        if (e.symm x).1 ⊆ B then ((finSubsetFinset p t).card : ℝ≥0∞)⁻¹ else 0 := fun x ↦ by
    by_cases hx : (e.symm x).1 ⊆ B <;>
      simp [Set.mem_ofPred_eq, hx, uniformFinSubsetPMF, PMF.ofFintype_apply]
  have hsum : (∑ x : Fin (finSubsetFinset p t).card,
      ({x : Fin (finSubsetFinset p t).card | (e.symm x).1 ⊆ B}.indicator
        (uniformFinSubsetPMF p t htp) x)) =
      (((Finset.univ.filter fun x : Fin (finSubsetFinset p t).card ↦
          (e.symm x).1 ⊆ B).card : ℕ) : ℝ≥0∞) * ((finSubsetFinset p t).card : ℝ≥0∞)⁻¹ := by
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_eq : (Finset.univ.filter fun x : Fin (finSubsetFinset p t).card ↦
      (e.symm x).1 ⊆ B).card = B.card.choose t := by
    rw [← Finset.card_powersetCard t B]
    refine Finset.card_bij (fun x _ ↦ (e.symm x).1)
      (fun x hx ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hx).2,
        (Finset.mem_powersetCard.mp (e.symm x).2).2⟩)
      (fun _ _ _ _ h ↦ e.symm.injective (Subtype.ext h)) fun T hT ↦ by
        rw [Finset.mem_powersetCard] at hT
        exact ⟨e ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT.2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [e.symm_apply_apply, hT.1]⟩,
          by simp [e.symm_apply_apply]⟩
  rw [measureReal_def, PMF.toMeasure_apply_fintype, hsum, hcard_eq, card_finSubsetFinset,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    ← div_eq_mul_inv]
  by_cases hBt : B.card < t
  · rw [Nat.choose_eq_zero_of_lt hBt, Nat.cast_zero, zero_div]; positivity
  · have htB : t ≤ B.card := not_lt.mp hBt
    have hBp : B.card ≤ p := by simpa using Finset.card_le_univ B
    have htfac : (0 : ℝ) < (t ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    have hdesc : ∀ n : ℕ, (n.choose t : ℝ) = (n.descFactorial t : ℝ) / (t ! : ℝ) := fun n ↦ by
      rw [eq_div_iff htfac.ne', mul_comm]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n t).symm
    rw [hdesc B.card, hdesc p, div_div_div_cancel_right₀ htfac.ne', Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    calc ∏ i ∈ Finset.range t, ((B.card - i : ℕ) : ℝ) / ((p - i : ℕ) : ℝ)
        ≤ ∏ _i ∈ Finset.range t, (B.card : ℝ) / (p : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          have hpi_pos : (0 : ℝ) < ((p - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hpi_pos hp_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have : (B.card : ℝ) ≤ p := by exact_mod_cast hBp
          nlinarith [Nat.cast_nonneg (α := ℝ) i]
      _ = ((B.card : ℝ) / p) ^ t := by rw [Finset.prod_const, Finset.card_range]

private lemma card_Icc_mod_mem_le {p N : ℕ} (hp : 0 < p) (C : Finset (Fin p)) :
    ((Finset.Icc 1 N).filter fun n ↦ (⟨n % p, Nat.mod_lt n hp⟩ : Fin p) ∈ C).card ≤
      C.card * (N / p + 1) := by
  have hsub : (Finset.Icc 1 N).filter (fun n ↦ (⟨n % p, Nat.mod_lt n hp⟩ : Fin p) ∈ C) ⊆
      C.biUnion fun r ↦
        (Finset.Icc 1 N).filter fun n ↦ (⟨n % p, Nat.mod_lt n hp⟩ : Fin p) = r := fun n hn ↦ by
    rw [Finset.mem_filter] at hn
    exact Finset.mem_biUnion.mpr ⟨⟨n % p, Nat.mod_lt n hp⟩, hn.2, Finset.mem_filter.mpr ⟨hn.1, rfl⟩⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  rw [← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← Finset.card_range (N / p + 1)]
  refine Finset.card_le_card_of_injOn (fun n ↦ n / p)
    (fun n hn ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hn)).1).2))))
    fun n₁ hn₁ n₂ hn₂ hdiv ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
      have hmod : n₁ % p = n₂ % p := (congrArg Fin.val hn₁.2).trans (congrArg Fin.val hn₂.2).symm
      dsimp only at hdiv; nlinarith [Nat.div_add_mod n₁ p, Nat.div_add_mod n₂ p]

private lemma card_ap_mod_eq_ge {p k a d : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ d) (i : Fin p) :
    k / p ≤
      (Finset.univ.filter fun j : Fin k ↦
        (⟨(a + j.1 * d) % p, Nat.mod_lt _ hp.pos⟩ : Fin p) = i).card := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hgcd : Nat.gcd (d : ZMod p).val p = 1 := by
    rw [ZMod.val_natCast, ← Nat.gcd_rec]; exact (hp.coprime_iff_not_dvd.mpr hnd).gcd_eq_one
  set s : ℕ := (((i.1 : ZMod p) - (a : ZMod p)) * (d : ZMod p)⁻¹).val
  have hinv : (d : ZMod p)⁻¹ * (d : ZMod p) = 1 := by
    rw [mul_comm, ZMod.mul_inv_eq_gcd, hgcd, Nat.cast_one]
  have hmod_eq : ((a + s * d : ℕ) : ZMod p) = (i.1 : ZMod p) := by
    push_cast; rw [show (s : ZMod p) = ((i.1 : ZMod p) - (a : ZMod p)) * (d : ZMod p)⁻¹ from
      ZMod.natCast_zmod_val _, mul_assoc, hinv, mul_one, add_sub_cancel]
  rw [← Finset.card_fin (k / p)]
  refine Finset.card_le_card_of_injOn
    (fun r : Fin (k / p) ↦ ⟨r.1 * p + s, by
      have h1 := Nat.mul_le_mul_right p (Nat.add_one_le_iff.mpr r.isLt)
      have h2 := Nat.div_mul_le_self k p; have h3 : (r.1 + 1) * p = r.1 * p + p := by ring
      have hs_lt : s < p := ZMod.val_lt _; omega⟩)
    (fun r _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by
      have hz : ((a + (r.1 * p + s) * d : ℕ) : ZMod p) = (i.1 : ZMod p) := by
        calc ((a + (r.1 * p + s) * d : ℕ) : ZMod p)
            = (a : ZMod p) + ((r.1 : ZMod p) * (p : ZMod p) + (s : ZMod p)) * (d : ZMod p) := by
                push_cast; ring
          _ = (a : ZMod p) + (s : ZMod p) * (d : ZMod p) := by simp
          _ = ((a + s * d : ℕ) : ZMod p) := by push_cast; ring
          _ = (i.1 : ZMod p) := hmod_eq
      have hval := congrArg ZMod.val hz
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt] at hval)⟩))
    fun r₁ _ r₂ _ h ↦ by
      simp only [Fin.mk.injEq] at h; ext; have hs_lt : s < p := ZMod.val_lt _
      have hlt1 : r₁.1 * p + s < (r₁.1 + 1) * p := by nlinarith
      have hlt2 : r₂.1 * p + s < (r₂.1 + 1) * p := by nlinarith
      nlinarith [hp.pos]

private lemma intervalDense_notDiv_card_ge {k N d : ℕ} (hk : 1000000 ≤ k)
    (hlog : 10800 ≤ Real.log k) (hQ_lo : 0.99 * k / Real.log k ≤ (denseIntervalPrimes k).card)
    (hd1 : 1 ≤ d) (hdN : d < N) (hN_ub : (N : ℝ) ≤ (2.5 : ℝ) ^ k) :
    (k : ℝ) / (14 * Real.log k) ≤ (((denseIntervalPrimes k).filter fun p ↦ ¬ p ∣ d).card : ℝ) := by
  set Q := denseIntervalPrimes k; set Q_div := Q.filter (· ∣ d)
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog_pos : 0 < Real.log k := by linarith
  have hQdiv_dvd : (∏ p ∈ Q_div, p) ∣ d := Finset.prod_primes_dvd d
    (fun p hp ↦ Nat.prime_iff.mp (mem_denseIntervalPrimes.mp (Finset.mem_filter.mp hp).1).2.2)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have hprod_le_d : (∏ p ∈ Q_div, (p : ℝ)) ≤ d := by
    simpa [Nat.cast_prod] using (by exact_mod_cast Nat.le_of_dvd hd1 hQdiv_dvd :
      ((∏ p ∈ Q_div, p : ℕ) : ℝ) ≤ d)
  have hpow_le_prod : ((k : ℝ) / 101) ^ Q_div.card ≤ ∏ p ∈ Q_div, (p : ℝ) := by
    calc ((k : ℝ) / 101) ^ Q_div.card = ∏ _p ∈ Q_div, ((k : ℝ) / 101) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ Q_div, (p : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun p hp ↦
          le_trans (Nat.le_ceil _)
            (by exact_mod_cast (mem_denseIntervalPrimes.mp (Finset.mem_filter.mp hp).1).1.le)
  have hlog101_lt5 : Real.log (101 : ℝ) < 5 := by
    have hpow : (2.71 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hpow
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by norm_num at hpow; linarith)
  have hlog25_lt : Real.log (2.5 : ℝ) < (0.9163 : ℝ) := by
    rw [show (2.5 : ℝ) = 5 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_five_lt_d9, Real.log_two_gt_d9]
  have hlog_k101 : (1 - 5 / 10800 : ℝ) * Real.log k ≤ Real.log ((k : ℝ) / 101) := by
    rw [Real.log_div hk_pos.ne' (by norm_num)]; linarith
  have hQdiv_log : (Q_div.card : ℝ) * Real.log ((k : ℝ) / 101) ≤ k * Real.log (2.5 : ℝ) := by
    have hlog_le := Real.log_le_log (pow_pos (by positivity) _) (le_trans hpow_le_prod
      (le_trans hprod_le_d (le_trans (by exact_mod_cast hdN.le) hN_ub)))
    rwa [Real.log_pow, Real.log_pow] at hlog_le
  have hQdiv_card : (Q_div.card : ℝ) ≤ (0.918 : ℝ) * (k : ℝ) / Real.log k := by
    have h1 : (Q_div.card : ℝ) * ((1 - 5 / 10800 : ℝ) * Real.log k) ≤ k * (0.9163 : ℝ) :=
      (mul_le_mul_of_nonneg_left hlog_k101 (Nat.cast_nonneg _)).trans
        (hQdiv_log.trans (mul_le_mul_of_nonneg_left hlog25_lt.le hk_pos.le))
    rw [le_div_iff₀ hlog_pos]; nlinarith
  have hQ_part : Q_div.card + (Q.filter fun p ↦ ¬ p ∣ d).card = Q.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)]
    congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hsub_r : ((Q.filter fun p ↦ ¬ p ∣ d).card : ℝ) = (Q.card : ℝ) - Q_div.card := by
    have := congrArg (Nat.cast (R := ℝ)) hQ_part; push_cast at this; linarith
  have hdiv_r : (k : ℝ) / (14 * Real.log k) ≤ (0.99 - 0.918 : ℝ) * (k : ℝ) / Real.log k := by
    rw [show (k : ℝ) / (14 * Real.log k) = (1 / 14 : ℝ) * ((k : ℝ) / Real.log k) by ring,
      show (0.99 - 0.918 : ℝ) * (k : ℝ) / Real.log k =
        (0.99 - 0.918 : ℝ) * ((k : ℝ) / Real.log k) by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [hsub_r]; linarith [show (0.99 - 0.918 : ℝ) * (k : ℝ) / Real.log k =
    (0.99 : ℝ) * (k : ℝ) / Real.log k - (0.918 : ℝ) * (k : ℝ) / Real.log k by ring]

private lemma intervalDense_union_lt_one {ε : ℝ} (hε : 0 < ε) (hε300 : ε ≤ 1 / 300)
    {k N : ℕ} (hk2 : 2 ≤ k) (hN_ub : (N : ℝ) ≤ (2.5 : ℝ) ^ k) (u : ℕ) :
    (N : ℝ) ^ 2 * (k.choose u : ℝ) * ((2 : ℝ) * (2 : ℝ) ^ (-400 / ε)) ^ (ε * k / 98) < 1 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hN2 : (N : ℝ) ^ 2 ≤ ((2.5 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) hN_ub 2
  have hleft_lt : (N : ℝ) ^ 2 * (k.choose u : ℝ) < (2 : ℝ) ^ (4 * k : ℕ) := by
    have hch : (k.choose u : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.choose_le_two_pow k u
    have h1 : (N : ℝ) ^ 2 * (k.choose u : ℝ) ≤ (12.5 : ℝ) ^ k := calc
      (N : ℝ) ^ 2 * (k.choose u : ℝ) ≤ ((2.5 : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ k :=
            mul_le_mul hN2 hch (by positivity) (by positivity)
      _ = ((2.5 : ℝ) ^ 2) ^ k * (2 : ℝ) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
      _ = (12.5 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have h125 : (12.5 : ℝ) ^ k < (16 : ℝ) ^ k :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul] at h125; linarith
  have h2δ : (2 : ℝ) * (2 : ℝ) ^ (-400 / ε) = (2 : ℝ) ^ (1 - 400 / ε) := by
    rw [show (1 - 400 / ε) = 1 + (-400 / ε) by ring, Real.rpow_add zero_lt_two, Real.rpow_one]
  rw [h2δ, ← Real.rpow_mul zero_lt_two.le,
    show (1 - 400 / ε) * (ε * k / 98) = (ε / 98 - 400 / 98) * k by field_simp]
  have hcomb : (2 : ℝ) ^ (4 * k : ℕ) * (2 : ℝ) ^ ((ε / 98 - 400 / 98) * k) < 1 := by
    rw [← Real.rpow_natCast (2 : ℝ) (4 * k), ← Real.rpow_add zero_lt_two]
    have hexp_neg : ((4 * k : ℕ) : ℝ) + (ε / 98 - 400 / 98) * k < 0 := by
      push_cast; have : (4 : ℝ) + (ε / 98 - 400 / 98) < 0 := by linarith
      nlinarith
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hexp_neg
  exact (mul_lt_mul_of_pos_right hleft_lt (Real.rpow_pos_of_pos zero_lt_two _)).trans hcomb

private lemma intervalDense_badEvent_prob_le {Q : Finset ℕ} {t k : ℕ}
    (htp : ∀ p : {p : ℕ // p ∈ Q}, t ≤ p.1)
    (e : ∀ p : {p : ℕ // p ∈ Q}, finSubsetFinset p.1 t ≃ Fin (finSubsetFinset p.1 t).card)
    (hQ_pr : ∀ p ∈ Q, p.Prime ∧ p ≤ k) (hk_pos : 0 < k)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : 2 * δ < 1)
    {a d : ℕ} {D : Finset (Fin k)} {exp_lb : ℝ} (hD_card : (D.card : ℝ) ≤ δ * k)
    (hexp : exp_lb ≤ (t : ℝ) * ((Q.filter fun p ↦ ¬ p ∣ d).card : ℝ)) :
    (Measure.infinitePi fun p : {p : ℕ // p ∈ Q} ↦
      (uniformFinSubsetPMF p.1 t (htp p)).toMeasure).real
      {ω | ∀ p : {p : ℕ // p ∈ Q}, ¬ p.1 ∣ d → ∀ j : Fin k, j ∉ D →
        (⟨(a + j.1 * d) % p.1, Nat.mod_lt _ (hQ_pr p.1 p.2).1.pos⟩ : Fin p.1) ∉
          ((e p).symm (ω p)).1} ≤ (2 * δ) ^ exp_lb := by
  let ι := {p : ℕ // p ∈ Q}
  let μ : ∀ p : ι, Measure (Fin (finSubsetFinset p.1 t).card) :=
    fun p ↦ (uniformFinSubsetPMF p.1 t (htp p)).toMeasure
  let P : Measure ((p : ι) → Fin (finSubsetFinset p.1 t).card) := Measure.infinitePi μ
  let Ξ : (p : ι) → ((p : ι) → Fin (finSubsetFinset p.1 t).card) →
      Fin (finSubsetFinset p.1 t).card := fun p ω ↦ ω p
  have hind : iIndepFun Ξ P := iIndepFun_infinitePi fun _ ↦ measurable_id
  set Q' : Finset ι := Finset.univ.filter fun p : ι ↦ ¬ p.1 ∣ d
  have hQ'_card_eq : Q'.card = (Q.filter fun p ↦ ¬ p ∣ d).card :=
    Finset.card_bij (fun (p : ι) _ ↦ p.1)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨p.2, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun p hp ↦ by
        rw [Finset.mem_filter] at hp
        exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩
  let B : ∀ p : ι, Finset (Fin p.1) := fun p ↦ Finset.univ.filter fun i : Fin p.1 ↦
    Finset.univ.filter (fun j : Fin k ↦
      (⟨(a + j.1 * d) % p.1, Nat.mod_lt _ (hQ_pr p.1 p.2).1.pos⟩ : Fin p.1) = i) ⊆ D
  have hE_sub : {ω | ∀ p : ι, ¬ p.1 ∣ d → ∀ j : Fin k, j ∉ D →
      (⟨(a + j.1 * d) % p.1, Nat.mod_lt _ (hQ_pr p.1 p.2).1.pos⟩ : Fin p.1) ∉
        ((e p).symm (ω p)).1} ⊆ ⋂ p ∈ Q', Ξ p ⁻¹' {x | ((e p).symm x).1 ⊆ B p} := by
    intro ω hω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    intro p hp i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
    rw [Finset.mem_filter] at hj; by_contra hjD
    have := hω p (Finset.mem_filter.mp hp).2 j hjD; rw [← hj.2] at hi; exact this hi
  have hB_bound : ∀ p ∈ Q', (((B p).card : ℝ) / p.1) ≤ 2 * δ := fun p hp ↦ by
    obtain ⟨hp_pr, hp_le⟩ := hQ_pr p.1 p.2
    have hp_pos_r : (0 : ℝ) < p.1 := Nat.cast_pos.mpr hp_pr.pos
    have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hdisj : (B p : Set (Fin p.1)).PairwiseDisjoint fun i : Fin p.1 ↦
        Finset.univ.filter fun j : Fin k ↦
          (⟨(a + j.1 * d) % p.1, Nat.mod_lt _ hp_pr.pos⟩ : Fin p.1) = i := by
      intro i₁ _ i₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro j hj1 hj2; rw [Finset.mem_filter] at hj1 hj2; exact hne (hj1.2.symm.trans hj2.2)
    have hbi_sub : (B p).biUnion (fun i : Fin p.1 ↦ Finset.univ.filter fun j : Fin k ↦
          (⟨(a + j.1 * d) % p.1, Nat.mod_lt _ hp_pr.pos⟩ : Fin p.1) = i) ⊆ D := by
      intro j hj; rw [Finset.mem_biUnion] at hj; obtain ⟨i, hiB, hj_mem⟩ := hj
      exact (Finset.mem_filter.mp hiB).2 hj_mem
    have hsum_le : ∑ _i ∈ B p, (k / p.1) ≤ D.card := by
      refine le_trans ?_ (Finset.card_le_card hbi_sub)
      rw [Finset.card_biUnion hdisj]
      exact Finset.sum_le_sum fun i _ ↦ card_ap_mod_eq_ge hp_pr (Finset.mem_filter.mp hp).2 i
    have hdiv_ge : (k : ℝ) / (2 * p.1) ≤ ((k / p.1 : ℕ) : ℝ) := by
      have h1 : 1 ≤ k / p.1 := Nat.div_pos hp_le hp_pr.pos
      have := Nat.div_add_mod k p.1; have := Nat.mod_lt k hp_pr.pos
      have := Nat.le_mul_of_pos_left p.1 h1; rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by nlinarith : k ≤ (k / p.1) * (2 * p.1))
    have hmul_le : ((B p).card : ℝ) * ((k : ℝ) / (2 * p.1)) ≤ δ * k := by
      have h1 : ((B p).card : ℝ) * ((k / p.1 : ℕ) : ℝ) ≤ D.card := by
        exact_mod_cast (by simpa [Finset.sum_const, smul_eq_mul] using hsum_le)
      exact le_trans (mul_le_mul_of_nonneg_left hdiv_ge (Nat.cast_nonneg _)) (h1.trans hD_card)
    rw [div_le_iff₀ hp_pos_r]; refine le_of_mul_le_mul_right ?_ hk_pos_r
    calc ((B p).card : ℝ) * k = (((B p).card : ℝ) * ((k : ℝ) / (2 * p.1))) * (2 * p.1) := by
          field_simp
      _ ≤ (δ * k) * (2 * p.1) := mul_le_mul_of_nonneg_right hmul_le (by positivity)
      _ = (2 * δ * p.1) * k := by ring
  have hprod_meas : P (⋂ p ∈ Q', Ξ p ⁻¹' {x | ((e p).symm x).1 ⊆ B p}) =
      ∏ p ∈ Q', P (Ξ p ⁻¹' {x | ((e p).symm x).1 ⊆ B p}) :=
    hind.measure_inter_preimage_eq_mul Q' (fun _ _ ↦ trivial)
  have hmeas_E : P.real {ω | ∀ p : ι, ¬ p.1 ∣ d → ∀ j : Fin k, j ∉ D →
      (⟨(a + j.1 * d) % p.1, Nat.mod_lt _ (hQ_pr p.1 p.2).1.pos⟩ : Fin p.1) ∉
        ((e p).symm (ω p)).1} ≤ ∏ p ∈ Q', (μ p).real {x | ((e p).symm x).1 ⊆ B p} := by
    refine le_trans (measureReal_mono hE_sub) ?_
    rw [measureReal_def, hprod_meas, ENNReal.toReal_prod]
    refine le_of_eq (Finset.prod_congr rfl fun p _ ↦ ?_)
    have hset : MeasurableSet {x | ((e p).symm x).1 ⊆ B p} := trivial
    have hmap : P (Ξ p ⁻¹' {x | ((e p).symm x).1 ⊆ B p}) = (μ p) {x | ((e p).symm x).1 ⊆ B p} := by
      rw [← Measure.map_apply (measurable_pi_apply p) hset, Measure.infinitePi_map_eval]
    rw [hmap, ← measureReal_def]
  have hpow_le : (∏ p ∈ Q', (μ p).real {x | ((e p).symm x).1 ⊆ B p}) ≤
      ((2 * δ) ^ t) ^ Q'.card := calc
    ∏ p ∈ Q', (μ p).real {x | ((e p).symm x).1 ⊆ B p}
        ≤ ∏ _p ∈ Q', (2 * δ) ^ t := Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg)
            fun p hp ↦ le_trans (real_uniformFinSubsetPMF_subset_le (hQ_pr p.1 p.2).1.pos
              (htp p) (B p) (e p)) (pow_le_pow_left₀ (by positivity) (hB_bound p hp) t)
    _ = ((2 * δ) ^ t) ^ Q'.card := by rw [Finset.prod_const]
  have hexp_ge : exp_lb ≤ ((t * Q'.card : ℕ) : ℝ) := by push_cast; rwa [hQ'_card_eq]
  rw [← pow_mul, ← Real.rpow_natCast] at hpow_le
  exact hmeas_E.trans (hpow_le.trans (Real.rpow_le_rpow_of_exponent_ge (by positivity)
    hδ_half.le hexp_ge))

/-- **Interval dense hitting set**: for all sufficiently small `ε > 0`, any
`k ≥ exp(36 / ε)`, and any `N` with `k ≤ N ≤ 2.5 ^ k`, there exists `S ⊆ [1, N]` with
`S.card ≤ ε * N` such that every $k$-AP in `[1, N]` contains at least `2 ^ (-400 / ε) * k`
elements of `S`. -/
theorem exists_interval_dense_hittingSet :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (k N : ℕ), Real.exp (36 / ε) ≤ (k : ℝ) → k ≤ N → (N : ℝ) ≤ (2.5 : ℝ) ^ k →
        ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S.card : ℝ) ≤ ε * N ∧
          ∀ a d : ℕ, 1 ≤ a → 0 < d → a + (k - 1) * d ≤ N →
            (2 : ℝ) ^ (-400 / ε) * k ≤
              ((Finset.univ.filter fun j : Fin k ↦ a + j.1 * d ∈ S).card : ℝ) := by
  classical
  obtain ⟨k₀_p, hk₀_p⟩ := eventually_denseIntervalPrimes_bounds
  let K₀ : ℕ := max k₀_p 1000000
  have hK₀_ge : (1000000 : ℝ) ≤ K₀ := by exact_mod_cast le_max_right k₀_p 1000000
  have hlogK₀_pos : 0 < Real.log K₀ := Real.log_pos (by linarith)
  refine ⟨min (1 / 300) (36 / Real.log K₀), lt_min (by norm_num) (by positivity),
    fun ε hε hε₀ k N hk_exp hkN hN_ub ↦ ?_⟩
  have hε_300 : ε ≤ 1 / 300 := le_trans hε₀ (min_le_left _ _)
  have hε_logK : Real.log K₀ ≤ 36 / ε := (le_div_iff₀ hε).mpr (by
    have := (le_div_iff₀ hlogK₀_pos).mp (le_trans hε₀ (min_le_right _ _)); linarith)
  have hk_K₀ : K₀ ≤ k := by exact_mod_cast
    (calc (K₀ : ℝ) = Real.exp (Real.log K₀) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (36 / ε) := Real.exp_le_exp.mpr hε_logK
      _ ≤ k := hk_exp)
  have hk_p : k₀_p ≤ k := le_trans (le_max_left _ _) hk_K₀
  have hk_106 : 1000000 ≤ k := le_trans (le_max_right _ _) hk_K₀
  have hk_pos : (0 : ℝ) < k := by positivity
  have hlog_ge_36 : 36 / ε ≤ Real.log k := by
    have := Real.log_le_log (Real.exp_pos _) hk_exp; rwa [Real.log_exp] at this
  have hlog_ge_10800 : (10800 : ℝ) ≤ Real.log k := by
    have := (le_div_iff₀ hε).mpr (by linarith : (10800 : ℝ) * ε ≤ 36); linarith
  obtain ⟨hQ_lo, hQ_hi, hQ_sum⟩ := hk₀_p k hk_p
  set Q := denseIntervalPrimes k; set t : ℕ := ⌊ε * Real.log k / 6⌋₊
  have ht_ge6 : 6 ≤ t := Nat.le_floor (by have := (div_le_iff₀ hε).mp hlog_ge_36; linarith)
  have ht_lo : ε * Real.log k / 7 ≤ (t : ℝ) := by
    by_cases h7 : ε * Real.log k / 6 < 7
    · have : (6 : ℝ) ≤ t := by exact_mod_cast ht_ge6
      linarith
    · push Not at h7; have := Nat.lt_floor_add_one (ε * Real.log k / 6); linarith
  have ht_hi : (t : ℝ) ≤ ε * Real.log k / 6 := Nat.floor_le (by positivity)
  have ht_lt_p : ∀ p ∈ Q, t < p := fun p hp ↦ by
    have hlog_sq : Real.log k ≤ 2 * Real.sqrt k := by
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hk_pos)
      have h2 : Real.log k = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt k) := by
        rw [← Real.log_pow, Real.sq_sqrt hk_pos.le]
      norm_num at h2; linarith
    have hsq_1000 : (1000 : ℝ) ≤ Real.sqrt k := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1000 ^ 2 ≤ k))
    have hsq_sq := Real.mul_self_sqrt hk_pos.le
    have hp_r : (⌈(k : ℝ) / 101⌉₊ : ℝ) < p := by exact_mod_cast (mem_denseIntervalPrimes.mp hp).1
    have hceil : (k : ℝ) / 101 ≤ ⌈(k : ℝ) / 101⌉₊ := Nat.le_ceil _
    exact_mod_cast (by nlinarith : (t : ℝ) < p)
  let ι := {p : ℕ // p ∈ Q}
  have htp : ∀ p : ι, t ≤ p.1 := fun p ↦ (ht_lt_p p.1 p.2).le
  let e : ∀ p : ι, finSubsetFinset p.1 t ≃ Fin (finSubsetFinset p.1 t).card :=
    fun p ↦ (finSubsetFinset p.1 t).equivFin
  let μ : ∀ p : ι, Measure (Fin (finSubsetFinset p.1 t).card) :=
    fun p ↦ (uniformFinSubsetPMF p.1 t (htp p)).toMeasure
  let P : Measure ((p : ι) → Fin (finSubsetFinset p.1 t).card) := Measure.infinitePi μ
  let S : ((p : ι) → Fin (finSubsetFinset p.1 t).card) → Finset ℕ := fun ω ↦
    (Finset.Icc 1 N).filter fun n ↦ ∃ p : ι,
      (⟨n % p.1, Nat.mod_lt n (mem_denseIntervalPrimes.mp p.2).2.2.pos⟩ : Fin p.1) ∈
        ((e p).symm (ω p)).1
  have hS_card : ∀ ω, ((S ω).card : ℝ) ≤ ε * N := fun ω ↦ by
    have hsub_u : S ω ⊆ Finset.univ.biUnion fun p : ι ↦ (Finset.Icc 1 N).filter fun n ↦
        (⟨n % p.1, Nat.mod_lt n (mem_denseIntervalPrimes.mp p.2).2.2.pos⟩ : Fin p.1) ∈
          ((e p).symm (ω p)).1 := fun n hn ↦ by
      rw [Finset.mem_filter] at hn
      exact Finset.mem_biUnion.mpr ⟨hn.2.choose, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hn.1, hn.2.choose_spec⟩⟩
    have hcard_le : (S ω).card ≤ ∑ p : ι, t * (N / p.1 + 1) :=
      le_trans (Finset.card_le_card hsub_u) (le_trans Finset.card_biUnion_le
        (Finset.sum_le_sum fun p _ ↦ le_trans (card_Icc_mod_mem_le
          (mem_denseIntervalPrimes.mp p.2).2.2.pos _)
          (Nat.mul_le_mul_right _ (Finset.mem_powersetCard.mp ((e p).symm (ω p)).2).2.le)))
    have hcard_r : ((S ω).card : ℝ) ≤ ∑ p ∈ Q, (t : ℝ) * ((N : ℝ) / p + 1) := by
      have h1 : ((S ω).card : ℝ) ≤ ∑ p : ι, (t : ℝ) * ((N / p.1 : ℕ) + 1 : ℝ) := by
        exact_mod_cast hcard_le
      rw [Finset.sum_coe_sort Q (fun p ↦ (t : ℝ) * ((N / p : ℕ) + 1 : ℝ))] at h1
      refine le_trans h1 (Finset.sum_le_sum fun p hp ↦ ?_)
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (mem_denseIntervalPrimes.mp hp).2.2.pos
      have hdiv_le : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p :=
        (le_div_iff₀ hp_pos).mpr (by exact_mod_cast Nat.div_mul_le_self N p)
      gcongr
    have hsplit : ∑ p ∈ Q, (t : ℝ) * ((N : ℝ) / p + 1) =
        (t : ℝ) * (Q.card : ℝ) + (t : ℝ) * (N : ℝ) * ∑ p ∈ Q, (1 : ℝ) / p := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.mul_sum,
        ← one_div, Finset.sum_const, nsmul_eq_mul]; ring
    have hlog_pos : 0 < Real.log k := by linarith
    have hkN_r : (k : ℝ) ≤ N := by exact_mod_cast hkN
    have hterm1 : (t : ℝ) * (Q.card : ℝ) ≤ ε * N / 6 := calc
      (t : ℝ) * (Q.card : ℝ) ≤ (ε * Real.log k / 6) * ((k : ℝ) / Real.log k) :=
          mul_le_mul ht_hi hQ_hi (by positivity) (by positivity)
      _ = ε * k / 6 := by field_simp
      _ ≤ ε * N / 6 := by gcongr
    have hterm2 : (t : ℝ) * (N : ℝ) * ∑ p ∈ Q, (1 : ℝ) / p ≤ (4.7 : ℝ) * ε * N / 6 := calc
      (t : ℝ) * (N : ℝ) * ∑ p ∈ Q, (1 : ℝ) / p ≤ (ε * Real.log k / 6) * N * (4.7 / Real.log k) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ht_hi (by positivity)) hQ_sum.le
            (by positivity) (by positivity)
      _ = (4.7 : ℝ) * ε * N / 6 := by field_simp
    linarith [hcard_r, hsplit]
  set δ : ℝ := (2 : ℝ) ^ (-400 / ε)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos zero_lt_two _
  have hδ_lt_half : 2 * δ < 1 := by
    have h2 : δ < (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_iff₀ hε).mpr (by linarith))
    rw [show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num [Real.rpow_neg_one]] at h2; linarith
  set u : ℕ := ⌊δ * k⌋₊
  have hu_le : u ≤ k := by exact_mod_cast
    (Nat.floor_le (by positivity)).trans (by nlinarith [show δ ≤ 1 by linarith] : δ * k ≤ k)
  let APs := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun ad ↦ ad.1 + (k - 1) * ad.2 ≤ N
  let Subs := (Finset.univ : Finset (Fin k)).powersetCard u
  let E : ℕ × ℕ → Finset (Fin k) → Set ((p : ι) → Fin (finSubsetFinset p.1 t).card) :=
    fun ad D ↦ {ω | ∀ p : ι, ¬ p.1 ∣ ad.2 → ∀ j : Fin k, j ∉ D →
      (⟨(ad.1 + j.1 * ad.2) % p.1,
        Nat.mod_lt _ (mem_denseIntervalPrimes.mp p.2).2.2.pos⟩ : Fin p.1) ∉ ((e p).symm (ω p)).1}
  have hE_meas : ∀ ad ∈ APs, ∀ D ∈ Subs, P.real (E ad D) ≤ (2 * δ) ^ (ε * k / 98) := by
    intro ⟨a, d⟩ had D hD
    simp only [APs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at had
    have hd_lt_N : d < N := by have := Nat.mul_le_mul_right d (by omega : 1 ≤ k - 1); omega
    have hQ'_ge := intervalDense_notDiv_card_ge hk_106 hlog_ge_10800 hQ_lo had.1.2.1 hd_lt_N hN_ub
    have hexp_ge : ε * k / 98 ≤ (t : ℝ) * ((Q.filter fun p ↦ ¬ p ∣ d).card : ℝ) := calc
      ε * k / 98 = (ε * Real.log k / 7) * (k / (14 * Real.log k)) := by field_simp; norm_num
      _ ≤ (t : ℝ) * ((Q.filter fun p ↦ ¬ p ∣ d).card : ℝ) :=
          mul_le_mul ht_lo hQ'_ge (by positivity) (by positivity)
    exact intervalDense_badEvent_prob_le htp e
      (fun p hp ↦ ⟨(mem_denseIntervalPrimes.mp hp).2.2, (mem_denseIntervalPrimes.mp hp).2.1⟩)
      (by omega) hδ_pos hδ_lt_half
      (by rw [(Finset.mem_powersetCard.mp hD).2]; exact Nat.floor_le (by positivity)) hexp_ge
  let Bad : Set ((p : ι) → Fin (finSubsetFinset p.1 t).card) := ⋃ ad ∈ APs, ⋃ D ∈ Subs, E ad D
  have hBad_lt : P.real Bad < 1 := by
    have hsum_le : P.real Bad ≤ (APs.card : ℝ) * (Subs.card : ℝ) * (2 * δ) ^ (ε * k / 98) := calc
      P.real Bad ≤ ∑ ad ∈ APs, P.real (⋃ D ∈ Subs, E ad D) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ ad ∈ APs, ∑ D ∈ Subs, P.real (E ad D) :=
          Finset.sum_le_sum fun ad _ ↦ measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _ad ∈ APs, ∑ _D ∈ Subs, (2 * δ) ^ (ε * k / 98) :=
          Finset.sum_le_sum fun ad had ↦ Finset.sum_le_sum fun D hD ↦ hE_meas ad had D hD
      _ = (APs.card : ℝ) * (Subs.card : ℝ) * (2 * δ) ^ (ε * k / 98) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hAPs_card : (APs.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hcard : APs.card ≤ N * N := by
        simpa [Finset.card_product, Nat.card_Icc] using
          Finset.card_le_card (Finset.filter_subset _ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N))
      exact_mod_cast (by simpa [sq] using hcard : APs.card ≤ N ^ 2)
    have hlt_one := intervalDense_union_lt_one hε hε_300 (by omega : 2 ≤ k) hN_ub u
    have hmul_le : (APs.card : ℝ) * (Subs.card : ℝ) * (2 * δ) ^ (ε * k / 98) ≤
        (N : ℝ) ^ 2 * (k.choose u : ℝ) * (2 * δ) ^ (ε * k / 98) := by
      rw [show (Subs.card : ℝ) = (k.choose u : ℝ) by simp [Subs]]; gcongr
    linarith [hsum_le, hmul_le, hlt_one]
  have hBad_ne_univ : Bad ≠ Set.univ := fun heq ↦ by
    rw [heq, measureReal_def, measure_univ, ENNReal.toReal_one] at hBad_lt; linarith
  obtain ⟨ω, hω_not⟩ := Set.nonempty_compl.mpr hBad_ne_univ
  refine ⟨S ω, Finset.filter_subset _ _, hS_card ω, fun a d ha1 hd0 had_ub ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hfilt_le : (Finset.univ.filter fun j : Fin k ↦ a + j.1 * d ∈ S ω).card ≤ u := by
    by_contra hgt; push Not at hgt
    have h1 : (u + 1 : ℝ) ≤ (Finset.univ.filter fun j : Fin k ↦ a + j.1 * d ∈ S ω).card := by
      exact_mod_cast hgt
    linarith [Nat.lt_floor_add_one (δ * k)]
  have hk2 : 2 ≤ k := by omega
  have hdN : d ≤ N := by have := Nat.mul_le_mul_right d (by omega : 1 ≤ k - 1); omega
  have had_mem : (a, d) ∈ APs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩, Finset.mem_Icc.mpr ⟨hd0, hdN⟩⟩, had_ub⟩
  set F := Finset.univ.filter fun j : Fin k ↦ a + j.1 * d ∈ S ω
  have hcompl_card : u - F.card ≤ (Finset.univ \ F).card := by
    have : F.card ≤ k := by simpa using Finset.card_le_univ F
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]; omega
  obtain ⟨G, hG_sub, hG_card⟩ := Finset.exists_subset_card_eq hcompl_card
  have hD_mem : F ∪ G ∈ Subs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun j hjF hjG ↦ (Finset.mem_sdiff.mp (hG_sub hjG)).2 hjF), hG_card]
    omega⟩
  apply hω_not
  refine Set.mem_iUnion₂.mpr ⟨(a, d), had_mem, Set.mem_iUnion₂.mpr ⟨F ∪ G, hD_mem, ?_⟩⟩
  intro p hnd j hjD hmem_p
  have hjF : j ∉ F := fun h ↦ hjD (Finset.mem_union_left G h)
  rw [Finset.mem_filter] at hjF
  have hj_Icc : a + j.1 * d ∈ Finset.Icc 1 N := by
    have := Nat.mul_le_mul_right d (by omega : j.1 ≤ k - 1)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact hjF ⟨Finset.mem_univ j, Finset.mem_filter.mpr ⟨hj_Icc, ⟨p, hmem_p⟩⟩⟩

end IntervalDense

end Papers.arxiv_2606_02541
