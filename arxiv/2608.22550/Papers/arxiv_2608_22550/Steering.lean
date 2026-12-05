module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Snellman, "On the directions occurring
   in lattice-line coverings of the integer plane", arXiv:2608.22550,
   https://arxiv.org/abs/2608.22550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22550.Defs
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Separation.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steering Lemma and Tail-Density Bounds

This module formalizes the short-interval coprimality sieve, the 1-Lipschitz slope-to-angle
bridge on `AddCircle Real.pi`, the Steering lemma (`lem:steering`), and the tail-density remark
(`rem:tail-density`) for *On the directions occurring in lattice-line coverings of the integer
plane* (`arXiv:2608.22550`).

## Main declarations

- `card_coprime_Ico_ge`, `card_coprime_Ico_mul_prime_ge`: Legendre short-interval coprimality
  sieve (`eq:steering-sieve`).
- `abs_arctan_sub_arctan_le`, `dist_dirAngle_coe_le_slope`, `dist_dirAngle_coe_half_pi_le`:
  1-Lipschitz bridge from slope approximation to `AddCircle Real.pi`.
- `steering_slope_nonneg`, `steering_slope`, `steering_reciprocal_slope`, `steering`,
  `steering_addCircle`: the Steering lemma (`lem:steering`).
- `tail_dense_of_t1_no_isolated`, `dense_tail_range_addCircle`,
  `not_dense_tail_isolated_example`: tail density in `T₁` spaces without isolated points and its
  sharpness counterexample (`rem:tail-density`).

## Source correspondence

- `eq:steering-sieve`: `card_coprime_Ico_ge`, `card_coprime_Ico_mul_prime_ge`.
- `lem:steering`, `eq:steering-constants`, `eq:steering-L0`, `eq:steering-p-choice`,
  `eq:steering-t0`, `eq:steering-final-bound`: `steering_slope_nonneg`, `steering_slope`,
  `steering_reciprocal_slope`, `steering`, `steering_addCircle`.
- `rem:tail-density`: `tail_dense_of_t1_no_isolated`, `dense_tail_range_addCircle`,
  `not_dense_tail_isolated_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22550

open Finset
open scoped Topology

/-! ## Legendre short-interval coprimality sieve -/

section Sieve

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma sum_moebius_ite_dvd {m : ℕ} (hm : m ≠ 0) (t : ℤ) :
    (∑ d ∈ m.divisors, if (d : ℤ) ∣ t then ((μ d : ℤ) : ℚ) else 0) =
      if Nat.Coprime t.natAbs m then (1 : ℚ) else 0 := by
  classical
  have hgne : Nat.gcd t.natAbs m ≠ 0 := fun h ↦ hm (Nat.eq_zero_of_gcd_eq_zero_right h)
  have hfil : Finset.filter (fun d : ℕ ↦ (d : ℤ) ∣ t) m.divisors =
      (Nat.gcd t.natAbs m).divisors := by
    ext d
    constructor
    · intro h
      rw [Finset.mem_filter, Nat.mem_divisors] at h
      rw [Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨⟨Int.ofNat_dvd_left.mp h.2, h.1.1⟩, hgne⟩
    · intro h
      rw [Nat.mem_divisors, Nat.dvd_gcd_iff] at h
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨h.1.2, hm⟩, Int.ofNat_dvd_left.mpr h.1.1⟩
  rw [← Finset.sum_filter, hfil]
  have key : (∑ i ∈ (Nat.gcd t.natAbs m).divisors, ((μ i : ℤ) : ℚ)) =
      if Nat.gcd t.natAbs m = 1 then (1 : ℚ) else 0 := by
    have h1 : ((μ : ArithmeticFunction ℚ) * ζ) (Nat.gcd t.natAbs m) =
        ∑ i ∈ (Nat.gcd t.natAbs m).divisors, ((μ i : ℤ) : ℚ) := by
      rw [coe_mul_zeta_apply]
      simp
    rw [← h1, coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [key]

private lemma card_coprime_Ico_eq {m : ℕ} (hm : m ≠ 0) (a : ℤ) (L : ℕ) :
    (#{t ∈ Finset.Ico a (a + L) | Nat.Coprime t.natAbs m} : ℚ) =
      ∑ d ∈ m.divisors,
        ((μ d : ℤ) : ℚ) * (#{t ∈ Finset.Ico a (a + L) | (d : ℤ) ∣ t} : ℚ) := by
  classical
  rw [← Finset.sum_boole]
  simp only [← sum_moebius_ite_dvd hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma abs_card_dvd_Ico_sub_lt_one (a : ℤ) (L : ℕ) {d : ℕ} (hd : 0 < d) :
    |(#{t ∈ Finset.Ico a (a + L) | (d : ℤ) ∣ t} : ℚ) - (L : ℚ) / (d : ℚ)| < 1 := by
  have hd' : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hcard := Int.Ico_filter_dvd_card a (a + (L : ℤ)) hd'
  push_cast at hcard
  have hL0 : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
  have hdiff : ((a : ℚ) + (L : ℚ)) / (d : ℚ) - (a : ℚ) / (d : ℚ) = (L : ℚ) / (d : ℚ) := by
    field_simp
    ring
  have hxy : (a : ℚ) / (d : ℚ) ≤ ((a : ℚ) + (L : ℚ)) / (d : ℚ) := by
    have : (0 : ℚ) ≤ (L : ℚ) / (d : ℚ) := div_nonneg hL0 hdQ.le
    linarith
  have hceil : (0 : ℤ) ≤ ⌈((a : ℚ) + (L : ℚ)) / (d : ℚ)⌉ - ⌈(a : ℚ) / (d : ℚ)⌉ := by
    have := Int.ceil_le_ceil hxy
    omega
  rw [max_eq_left hceil] at hcard
  have hQ : (#{t ∈ Finset.Ico a (a + (L : ℤ)) | (d : ℤ) ∣ t} : ℚ) =
      ((⌈((a : ℚ) + (L : ℚ)) / (d : ℚ)⌉ : ℤ) : ℚ) - ((⌈(a : ℚ) / (d : ℚ)⌉ : ℤ) : ℚ) := by
    exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℚ)) hcard
  rw [hQ]
  have h1 : (a : ℚ) / (d : ℚ) ≤ ((⌈(a : ℚ) / (d : ℚ)⌉ : ℤ) : ℚ) := Int.le_ceil _
  have h2 : ((⌈(a : ℚ) / (d : ℚ)⌉ : ℤ) : ℚ) < (a : ℚ) / (d : ℚ) + 1 := Int.ceil_lt_add_one _
  have h3 : ((a : ℚ) + (L : ℚ)) / (d : ℚ) ≤ ((⌈((a : ℚ) + (L : ℚ)) / (d : ℚ)⌉ : ℤ) : ℚ) :=
    Int.le_ceil _
  have h4 :
      ((⌈((a : ℚ) + (L : ℚ)) / (d : ℚ)⌉ : ℤ) : ℚ) < ((a : ℚ) + (L : ℚ)) / (d : ℚ) + 1 :=
    Int.ceil_lt_add_one _
  rw [abs_lt]
  constructor <;> linarith

private lemma sum_moebius_div {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, ((μ d : ℤ) : ℚ) / (d : ℚ)) =
      ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) := by
  have hmQ : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hinv : ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, ((μ x.1 : ℤ) : ℚ) * (x.2 : ℚ) =
      (n.totient : ℚ) := by
    rw [← ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
      (f := fun n ↦ (n.totient : ℚ)) (g := fun n ↦ (n : ℚ))]
    intro n _
    exact_mod_cast congrArg (Nat.cast : ℕ → ℚ) (Nat.sum_totient n)
  have h1 := hinv m (Nat.pos_of_ne_zero hm)
  rw [Nat.sum_divisorsAntidiagonal (f := fun i j ↦ ((μ i : ℤ) : ℚ) * (j : ℚ))] at h1
  have h2 : ∀ i ∈ m.divisors, ((μ i : ℤ) : ℚ) * ((m / i : ℕ) : ℚ) =
      (m : ℚ) * (((μ i : ℤ) : ℚ) / (i : ℚ)) := by
    intro i hi
    have hidvd : i ∣ m := Nat.dvd_of_mem_divisors hi
    have hi0 : (i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hi).ne'
    rw [Nat.cast_div hidvd hi0]
    field_simp
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum] at h1
  have h3 := Nat.totient_eq_mul_prod_factors m
  rw [h3] at h1
  exact mul_left_cancel₀ hmQ h1

private lemma sum_abs_moebius_divisors {m : ℕ} (hm : m ≠ 0) :
    (∑ d ∈ m.divisors, |((μ d : ℤ) : ℚ)|) = 2 ^ (#m.primeFactors) := by
  classical
  have hstep : ∀ d : ℕ, |((μ d : ℤ) : ℚ)| = if Squarefree d then (1 : ℚ) else 0 := by
    intro d
    rw [← Int.cast_abs, abs_moebius]
    split <;> simp
  have hpf : (UniqueFactorizationMonoid.normalizedFactors m).toFinset = m.primeFactors := by
    rw [Nat.factors_eq]
    rfl
  simp only [hstep]
  rw [← Finset.sum_filter, Nat.sum_divisors_filter_squarefree hm (f := fun _ ↦ (1 : ℚ)),
    Finset.sum_const, Finset.card_powerset, hpf, nsmul_eq_mul, mul_one]
  norm_cast

/-- Short-interval Legendre coprimality sieve bound (`eq:steering-sieve`). -/
theorem card_coprime_Ico_ge {m : ℕ} (hm : m ≠ 0) (a : ℤ) (L : ℕ) :
    (L : ℚ) * (∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)) - 2 ^ (#m.primeFactors) ≤
      (#{t ∈ Finset.Ico a (a + L) | Nat.Coprime t.natAbs m} : ℚ) := by
  classical
  set N : ℕ → ℚ := fun d ↦ (#{t ∈ Finset.Ico a (a + L) | (d : ℤ) ∣ t} : ℚ) with hN
  have hsplit : (#{t ∈ Finset.Ico a (a + L) | Nat.Coprime t.natAbs m} : ℚ) =
      (L : ℚ) * (∑ d ∈ m.divisors, ((μ d : ℤ) : ℚ) / (d : ℚ)) +
        ∑ d ∈ m.divisors, ((μ d : ℤ) : ℚ) * (N d - (L : ℚ) / (d : ℚ)) := by
    rw [card_coprime_Ico_eq hm a L, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [hN]; ring
  have herr : |∑ d ∈ m.divisors, ((μ d : ℤ) : ℚ) * (N d - (L : ℚ) / (d : ℚ))| ≤
      2 ^ (#m.primeFactors) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [← sum_abs_moebius_divisors hm]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have := (abs_card_dvd_Ico_sub_lt_one a L hdpos).le
    calc |((μ d : ℤ) : ℚ) * (N d - (L : ℚ) / (d : ℚ))|
        = |((μ d : ℤ) : ℚ)| * |N d - (L : ℚ) / (d : ℚ)| := abs_mul _ _
      _ ≤ |((μ d : ℤ) : ℚ)| * 1 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |((μ d : ℤ) : ℚ)| := mul_one _
  rw [hsplit, sum_moebius_div hm]
  have := abs_le.mp herr
  linarith [this.1]

/-- Specialization of the Legendre sieve to `m = n * p` with `p` prime not dividing `n`, yielding
constants independent of `p` (`eq:steering-sieve`). -/
theorem card_coprime_Ico_mul_prime_ge {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : ¬p ∣ n)
    (a : ℤ) (L : ℕ) :
    (L : ℚ) * ((1 / 2 : ℚ) * (n.totient : ℚ) / (n : ℚ)) - 2 ^ (#n.primeFactors + 1) ≤
      (#{t ∈ Finset.Ico a (a + L) | Nat.Coprime t.natAbs (n * p)} : ℚ) := by
  have hp0 : p ≠ 0 := hp.pos.ne'
  have hm : n * p ≠ 0 := Nat.mul_ne_zero hn hp0
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hdisj : Disjoint n.primeFactors p.primeFactors := by
    rw [hp.primeFactors, Finset.disjoint_singleton_right, Nat.mem_primeFactors]
    tauto
  have hpf : (n * p).primeFactors = n.primeFactors ∪ p.primeFactors :=
    Nat.primeFactors_mul hn hp0
  have hcard : #(n * p).primeFactors = #n.primeFactors + 1 := by
    rw [hpf, Finset.card_union_of_disjoint hdisj, hp.primeFactors, Finset.card_singleton]
  have hprod : ∏ q ∈ (n * p).primeFactors, (1 - (q : ℚ)⁻¹) =
      (∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹)) * (1 - (p : ℚ)⁻¹) := by
    rw [hpf, Finset.prod_union hdisj, hp.primeFactors, Finset.prod_singleton]
  set P : ℚ := ∏ q ∈ n.primeFactors, (1 - (q : ℚ)⁻¹) with hP
  have hP0 : 0 ≤ P := by
    refine Finset.prod_nonneg fun q hq ↦ ?_
    have hq2 : (2 : ℚ) ≤ (q : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
    have : (q : ℚ)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]
      right
      linarith
    linarith
  have hPtot : (n.totient : ℚ) = (n : ℚ) * P := Nat.totient_eq_mul_prod_factors n
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hphalf : (1 / 2 : ℚ) ≤ 1 - (p : ℚ)⁻¹ := by
    have hppos : (0 : ℚ) < (p : ℚ) := by linarith
    have hnn : (0 : ℚ) ≤ (p : ℚ)⁻¹ * ((p : ℚ) - 2) :=
      mul_nonneg (inv_nonneg.mpr hppos.le) (by linarith)
    have hpi : (p : ℚ)⁻¹ * (p : ℚ) = 1 := inv_mul_cancel₀ (by linarith)
    nlinarith [hnn, hpi]
  have hLQ : (0 : ℚ) ≤ (L : ℚ) := Nat.cast_nonneg L
  have hmain := card_coprime_Ico_ge hm a L
  rw [hcard, hprod] at hmain
  refine le_trans ?_ hmain
  have : (1 / 2 : ℚ) * (n.totient : ℚ) / (n : ℚ) = P * (1 / 2 : ℚ) := by
    rw [hPtot]
    field_simp
  rw [this]
  have : P * (1 / 2 : ℚ) ≤ P * (1 - (p : ℚ)⁻¹) := by nlinarith
  nlinarith

end Sieve

/-! ## Slope-to-`AddCircle Real.pi` 1-Lipschitz bridge -/

/-- `Real.arctan` is 1-Lipschitz on `ℝ`. -/
theorem abs_arctan_sub_arctan_le (x y : ℝ) :
    |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have hbound : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv Real.arctan z‖ ≤ 1 := by
    intro z _
    rw [Real.deriv_arctan]
    have h1 : (0 : ℝ) < 1 + z ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_one h1]
    nlinarith [sq_nonneg z]
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := Real.arctan) (s := (Set.univ : Set ℝ)) (C := 1)
    (fun z _ ↦ Real.differentiable_arctan z) hbound convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

private lemma coe_addCircle_arctan_tan {θ : ℝ} (hθ : θ ∈ Set.Ico 0 Real.pi)
    (hne : θ ≠ Real.pi / 2) :
    (θ : AddCircle Real.pi) = ((Real.arctan (Real.tan θ) : ℝ) : AddCircle Real.pi) := by
  rcases lt_or_gt_of_ne hne with h | h
  · have harc : Real.arctan (Real.tan θ) = θ :=
      Real.arctan_tan (by linarith [hθ.1, Real.pi_pos]) h
    rw [harc]
  · have harc : Real.arctan (Real.tan θ) = θ - Real.pi := by
      rw [← Real.tan_sub_pi θ]
      exact Real.arctan_tan (by linarith) (by linarith [hθ.2])
    rw [harc, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨-1, ?_⟩
    rw [zsmul_eq_mul]
    ring

/-- The angle of a non-vertical primitive direction in `AddCircle Real.pi` is within the slope
difference `|q / p - tan θ|` of `(θ : AddCircle Real.pi)`. -/
theorem dist_dirAngle_coe_le_slope {d : PrimitiveDir} (hp : d.p ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 Real.pi) (hne : θ ≠ Real.pi / 2) :
    dist (dirAngle d) (θ : AddCircle Real.pi) ≤ |(d.q : ℝ) / (d.p : ℝ) - Real.tan θ| := by
  rw [dirAngle_of_p_ne_zero hp, coe_addCircle_arctan_tan hθ hne]
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  refine le_trans ?_ (abs_arctan_sub_arctan_le ((d.q : ℝ) / (d.p : ℝ)) (Real.tan θ))
  simpa [Real.norm_eq_abs] using
    QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples Real.pi)
      (m := Real.arctan ((d.q : ℝ) / (d.p : ℝ)) - Real.arctan (Real.tan θ))

/-- The angle of a primitive direction with `q ≠ 0` is within the reciprocal slope `|p / q|` of
the vertical direction `(π / 2 : AddCircle Real.pi)`. -/
theorem dist_dirAngle_coe_half_pi_le {d : PrimitiveDir} (hq : d.q ≠ 0) :
    dist (dirAngle d) ((Real.pi / 2 : ℝ) : AddCircle Real.pi) ≤ |(d.p : ℝ) / (d.q : ℝ)| := by
  by_cases hp : d.p = 0
  · rw [dirAngle_of_p_eq_zero hp, dist_self]
    exact abs_nonneg _
  · rw [dirAngle_of_p_ne_zero hp]
    set r : ℝ := (d.p : ℝ) / (d.q : ℝ)
    have hpR : (d.p : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hp
    have hqR : (d.q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hr : r ≠ 0 := div_ne_zero hpR hqR
    have hinv : (d.q : ℝ) / (d.p : ℝ) = r⁻¹ := by
      rw [inv_div]
    have hcoe : ((Real.arctan ((d.q : ℝ) / (d.p : ℝ)) : ℝ) : AddCircle Real.pi) =
        ((Real.pi / 2 - Real.arctan r : ℝ) : AddCircle Real.pi) := by
      rw [hinv]
      rcases lt_or_gt_of_ne hr with hrneg | hrpos
      · rw [Real.arctan_inv_of_neg hrneg, QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        refine ⟨1, ?_⟩
        rw [zsmul_eq_mul]
        ring
      · rw [Real.arctan_inv_of_pos hrpos]
    rw [hcoe, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    refine le_trans ?_ (by simpa [Real.arctan_zero] using abs_arctan_sub_arctan_le r 0)
    have hnorm : ‖((Real.pi / 2 - Real.arctan r - Real.pi / 2 : ℝ) : AddCircle Real.pi)‖ ≤
        |Real.arctan r| := by
      have hle := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples Real.pi)
        (m := Real.pi / 2 - Real.arctan r - Real.pi / 2)
      have heq : Real.pi / 2 - Real.arctan r - Real.pi / 2 = -Real.arctan r := by ring
      simpa [Real.norm_eq_abs, heq] using hle
    exact hnorm

/-! ## Steering lemma (`lem:steering`) -/

private lemma gcd_mul_mul_eq_one {n₁ n₂ s t : ℤ} (hn : Int.gcd n₁ n₂ = 1)
    (hsn₂ : Int.gcd s n₂ = 1) (htn₁ : Int.gcd t n₁ = 1) (hst : Int.gcd s t = 1) :
    Int.gcd (n₁ * s) (n₂ * t) = 1 := by
  have hn' : IsCoprime n₁ n₂ := Int.isCoprime_iff_gcd_eq_one.mpr hn
  have hsn₂' : IsCoprime s n₂ := Int.isCoprime_iff_gcd_eq_one.mpr hsn₂
  have htn₁' : IsCoprime t n₁ := Int.isCoprime_iff_gcd_eq_one.mpr htn₁
  have hst' : IsCoprime s t := Int.isCoprime_iff_gcd_eq_one.mpr hst
  exact Int.isCoprime_iff_gcd_eq_one.mp
    ((hn'.mul_right htn₁'.symm).mul_left (hsn₂'.mul_right hst'))

/-- Steering lemma for finite nonnegative target slopes `μ ≥ 0`. -/
theorem steering_slope_nonneg (n₁ n₂ : ℤ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (μ ε : ℝ) (hμ : 0 ≤ μ) (hε : 0 < ε) :
    ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ≤ |s| ∧ 2 ≤ |t| ∧
      Int.gcd s n₂ = 1 ∧ Int.gcd t n₁ = 1 ∧ Int.gcd s t = 1 ∧
      |((n₂ : ℝ) * (t : ℝ)) / ((n₁ : ℝ) * (s : ℝ)) - μ| < ε := by
  obtain ⟨n₁', hn₁c⟩ : ∃ m : ℕ, (m : ℤ) = n₁ := ⟨n₁.toNat, Int.toNat_of_nonneg hn₁.le⟩
  obtain ⟨n₂', hn₂c⟩ : ∃ m : ℕ, (m : ℤ) = n₂ := ⟨n₂.toNat, Int.toNat_of_nonneg hn₂.le⟩
  have hn₁pos : 0 < n₁' := by omega
  have hn₂pos : 0 < n₂' := by omega
  have hn₁ne : n₁' ≠ 0 := hn₁pos.ne'
  have hn₁R : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn₂R : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
  set L : ℕ := 2 * n₁' * (2 ^ (#n₁'.primeFactors + 1) + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt
    (max ((n₂ : ℝ) * ((L : ℝ) + 2) / (ε * (n₁ : ℝ))) (max (n₁' : ℝ) (n₂' : ℝ)))
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  obtain ⟨hNthr, hNn⟩ := max_lt_iff.mp hN
  obtain ⟨hNn₁, hNn₂⟩ := max_lt_iff.mp hNn
  have hNp : (N : ℝ) < (p : ℝ) := by
    have : N < p := by omega
    exact_mod_cast this
  have hppos : (0 : ℝ) < (p : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg N) hNp
  have hn₁ltp : n₁' < p := by
    have h : n₁' < N := by exact_mod_cast hNn₁
    omega
  have hn₂ltp : n₂' < p := by
    have h : n₂' < N := by exact_mod_cast hNn₂
    omega
  have hpdvd₁ : ¬p ∣ n₁' := fun h ↦ absurd (Nat.le_of_dvd hn₁pos h) (by omega)
  have hpdvd₂ : ¬p ∣ n₂' := fun h ↦ absurd (Nat.le_of_dvd hn₂pos h) (by omega)
  have hthr : (n₂ : ℝ) * ((L : ℝ) + 2) < ε * ((n₁ : ℝ) * (p : ℝ)) := by
    have h0 : (n₂ : ℝ) * ((L : ℝ) + 2) / (ε * (n₁ : ℝ)) < (p : ℝ) := lt_trans hNthr hNp
    have hd : (0 : ℝ) < ε * (n₁ : ℝ) := mul_pos hε hn₁R
    rw [div_lt_iff₀ hd] at h0
    have hcomm : (p : ℝ) * (ε * (n₁ : ℝ)) = ε * ((n₁ : ℝ) * (p : ℝ)) := by ring
    linarith
  set T : ℝ := μ * (n₁ : ℝ) * (p : ℝ) / (n₂ : ℝ)
  have hT0 : 0 ≤ T :=
    div_nonneg (mul_nonneg (mul_nonneg hμ hn₁R.le) hppos.le) hn₂R.le
  have hfl0 : 0 ≤ ⌊T⌋ := Int.floor_nonneg.mpr hT0
  set a : ℤ := ⌊T⌋ + 2
  have hcard := card_coprime_Ico_mul_prime_ge hn₁ne hp hpdvd₁ a L
  have hphi : (1 : ℚ) ≤ (n₁'.totient : ℚ) := by
    exact_mod_cast Nat.totient_pos.mpr hn₁pos
  have hX0 : (0 : ℚ) ≤ (2 : ℚ) ^ (#n₁'.primeFactors + 1) := by positivity
  have hLQ : (L : ℚ) = 2 * (n₁' : ℚ) * ((2 : ℚ) ^ (#n₁'.primeFactors + 1) + 1) := by
    dsimp [L]
    push_cast
    ring
  have hmain : (1 : ℚ) ≤
      (L : ℚ) * ((1 / 2 : ℚ) * (n₁'.totient : ℚ) / (n₁' : ℚ)) -
        2 ^ (#n₁'.primeFactors + 1) := by
    have hx : (L : ℚ) * ((1 / 2 : ℚ) * (n₁'.totient : ℚ) / (n₁' : ℚ)) =
        ((2 : ℚ) ^ (#n₁'.primeFactors + 1) + 1) * (n₁'.totient : ℚ) := by
      rw [hLQ]
      field_simp
    rw [hx]
    nlinarith [hphi, hX0, mul_le_mul_of_nonneg_left hphi hX0]
  have hge1 := le_trans hmain hcard
  have hSpos : 0 < #{u ∈ Finset.Ico a (a + (L : ℤ)) | Nat.Coprime u.natAbs (n₁' * p)} := by
    have h := lt_of_lt_of_le zero_lt_one hge1
    exact_mod_cast h
  obtain ⟨t, htS⟩ := Finset.card_pos.mp hSpos
  simp only [Finset.mem_filter, Finset.mem_Ico] at htS
  obtain ⟨⟨hta, htL⟩, htcop⟩ := htS
  have hc₁ : Nat.Coprime t.natAbs n₁' :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right n₁' p) htcop
  have hc₂ : Nat.Coprime t.natAbs p :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left p n₁') htcop
  have hnat₁ : n₁.natAbs = n₁' := by rw [← hn₁c]; simp
  have hnat₂ : n₂.natAbs = n₂' := by rw [← hn₂c]; simp
  have htn₁ : Int.gcd t n₁ = 1 := by
    rw [Int.gcd_def, hnat₁]
    exact hc₁
  have hst : Int.gcd (p : ℤ) t = 1 := by
    rw [Int.gcd_def]
    simpa using hc₂.symm
  have hsn₂ : Int.gcd (p : ℤ) n₂ = 1 := by
    rw [Int.gcd_def, hnat₂]
    simpa using hp.coprime_iff_not_dvd.mpr hpdvd₂
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨(p : ℤ), t, by omega, by omega, ?_, ?_, hsn₂, htn₁, hst, ?_⟩
  · rw [abs_of_nonneg (Int.natCast_nonneg p)]
    exact_mod_cast hp2
  · rw [abs_of_pos (by omega : (0 : ℤ) < t)]
    omega
  · have htR₁ : ((⌊T⌋ : ℤ) : ℝ) + 2 ≤ (t : ℝ) := by
      have h : (⌊T⌋ + 2 : ℤ) ≤ t := by omega
      exact_mod_cast h
    have htR₂ : (t : ℝ) < ((⌊T⌋ : ℤ) : ℝ) + 2 + (L : ℝ) := by
      have h : t < ⌊T⌋ + 2 + (L : ℤ) := by omega
      exact_mod_cast h
    have hfl₁ : ((⌊T⌋ : ℤ) : ℝ) ≤ T := Int.floor_le T
    have hfl₂ : T < ((⌊T⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one T
    have habs : |(t : ℝ) - T| < (L : ℝ) + 2 := by
      rw [abs_lt]
      constructor <;> linarith
    have hd : (0 : ℝ) < (n₁ : ℝ) * (p : ℝ) := mul_pos hn₁R hppos
    have heq : ((n₂ : ℝ) * (t : ℝ)) / ((n₁ : ℝ) * ((p : ℤ) : ℝ)) - μ =
        ((n₂ : ℝ) / ((n₁ : ℝ) * (p : ℝ))) * ((t : ℝ) - T) := by
      dsimp [T]
      push_cast
      field_simp
    rw [heq, abs_mul, abs_of_pos (div_pos hn₂R hd)]
    calc (n₂ : ℝ) / ((n₁ : ℝ) * (p : ℝ)) * |(t : ℝ) - T|
        < (n₂ : ℝ) / ((n₁ : ℝ) * (p : ℝ)) * ((L : ℝ) + 2) :=
          mul_lt_mul_of_pos_left habs (div_pos hn₂R hd)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
          linarith

/-- Steering lemma for arbitrary finite target slopes `μ : ℝ`. -/
theorem steering_slope (n₁ n₂ : ℤ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (μ ε : ℝ) (hε : 0 < ε) :
    ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ≤ |s| ∧ 2 ≤ |t| ∧
      Int.gcd s n₂ = 1 ∧ Int.gcd t n₁ = 1 ∧ Int.gcd s t = 1 ∧
      |((n₂ : ℝ) * (t : ℝ)) / ((n₁ : ℝ) * (s : ℝ)) - μ| < ε := by
  rcases le_or_gt 0 μ with hμ | hμ
  · exact steering_slope_nonneg n₁ n₂ hn₁ hn₂ μ ε hμ hε
  · obtain ⟨s, t, hs0, ht0, hs2, ht2, hsn₂, htn₁, hst, hslope⟩ :=
      steering_slope_nonneg n₁ n₂ hn₁ hn₂ (-μ) ε (by linarith) hε
    refine ⟨s, -t, hs0, neg_ne_zero.mpr ht0, hs2, by rwa [abs_neg], hsn₂, ?_, ?_, ?_⟩
    · simpa [Int.gcd_def] using htn₁
    · simpa [Int.gcd_def] using hst
    · have hrw : ((n₂ : ℝ) * ((-t : ℤ) : ℝ)) / ((n₁ : ℝ) * (s : ℝ)) - μ =
          -(((n₂ : ℝ) * (t : ℝ)) / ((n₁ : ℝ) * (s : ℝ)) - -μ) := by
        push_cast
        ring
      rw [hrw, abs_neg]
      exact hslope

/-- Steering lemma for the vertical direction `θ = π / 2`, bounding the reciprocal slope. -/
theorem steering_reciprocal_slope (n₁ n₂ : ℤ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ≤ |s| ∧ 2 ≤ |t| ∧
      Int.gcd s n₂ = 1 ∧ Int.gcd t n₁ = 1 ∧ Int.gcd s t = 1 ∧
      |((n₁ : ℝ) * (s : ℝ)) / ((n₂ : ℝ) * (t : ℝ))| < ε := by
  obtain ⟨s₁, t₁, hs₁0, ht₁0, hs₁2, ht₁2, hs₁n₁, ht₁n₂, hst₁, hbound⟩ :=
    steering_slope n₂ n₁ hn₂ hn₁ 0 ε hε
  refine ⟨t₁, s₁, ht₁0, hs₁0, ht₁2, hs₁2, ht₁n₂, hs₁n₁, ?_, ?_⟩
  · rwa [Int.gcd_comm]
  · simpa using hbound

/-- Steering lemma (`lem:steering`): for coprime positive `n₁, n₂`, any `θ ∈ [0, π)`, and `ε > 0`,
there exist `s, t` with `|s|, |t| ≥ 2` and `gcd(s, n₂) = gcd(t, n₁) = gcd(s, t) = 1` such that
the primitive direction `(n₁ s, n₂ t)` is within `ε` of `(θ : AddCircle Real.pi)`. -/
theorem steering (n₁ n₂ : ℤ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : Int.gcd n₁ n₂ = 1)
    (θ ε : ℝ) (hθ : θ ∈ Set.Ico 0 Real.pi) (hε : 0 < ε) :
    ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ≤ |s| ∧ 2 ≤ |t| ∧
      Int.gcd s n₂ = 1 ∧ Int.gcd t n₁ = 1 ∧ Int.gcd s t = 1 ∧
      ∃ hcop : Int.gcd (n₁ * s) (n₂ * t) = 1,
        dist (dirAngle ⟨n₁ * s, n₂ * t, hcop⟩) (θ : AddCircle Real.pi) < ε := by
  by_cases hmid : θ = Real.pi / 2
  · obtain ⟨s, t, hs0, ht0, hs2, ht2, hsn₂, htn₁, hst, hbound⟩ :=
      steering_reciprocal_slope n₁ n₂ hn₁ hn₂ ε hε
    have hcop : Int.gcd (n₁ * s) (n₂ * t) = 1 := gcd_mul_mul_eq_one hn hsn₂ htn₁ hst
    refine ⟨s, t, hs0, ht0, hs2, ht2, hsn₂, htn₁, hst, hcop, ?_⟩
    have hq : n₂ * t ≠ 0 := mul_ne_zero hn₂.ne' ht0
    have hdist := dist_dirAngle_coe_half_pi_le (d := ⟨n₁ * s, n₂ * t, hcop⟩) hq
    rw [hmid]
    refine lt_of_le_of_lt hdist ?_
    simpa [Int.cast_mul] using hbound
  · obtain ⟨s, t, hs0, ht0, hs2, ht2, hsn₂, htn₁, hst, hbound⟩ :=
      steering_slope n₁ n₂ hn₁ hn₂ (Real.tan θ) ε hε
    have hcop : Int.gcd (n₁ * s) (n₂ * t) = 1 := gcd_mul_mul_eq_one hn hsn₂ htn₁ hst
    refine ⟨s, t, hs0, ht0, hs2, ht2, hsn₂, htn₁, hst, hcop, ?_⟩
    have hp : n₁ * s ≠ 0 := mul_ne_zero hn₁.ne' hs0
    have hdist := dist_dirAngle_coe_le_slope (d := ⟨n₁ * s, n₂ * t, hcop⟩) hp hθ hmid
    refine lt_of_le_of_lt hdist ?_
    simpa [Int.cast_mul] using hbound

/-- Steering lemma for an arbitrary target angle `θ : AddCircle Real.pi` (`lem:steering`). -/
theorem steering_addCircle (n₁ n₂ : ℤ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : Int.gcd n₁ n₂ = 1)
    (θ : AddCircle Real.pi) (ε : ℝ) (hε : 0 < ε) :
    ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ 2 ≤ |s| ∧ 2 ≤ |t| ∧
      Int.gcd s n₂ = 1 ∧ Int.gcd t n₁ = 1 ∧ Int.gcd s t = 1 ∧
      ∃ hcop : Int.gcd (n₁ * s) (n₂ * t) = 1,
        dist (dirAngle ⟨n₁ * s, n₂ * t, hcop⟩) θ < ε := by
  have : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hsurj : ((↑) : ℝ → AddCircle Real.pi) '' Set.Ico 0 Real.pi = Set.univ := by
    simpa using AddCircle.coe_image_Ico_eq Real.pi (0 : ℝ)
  have hx : θ ∈ Set.univ := Set.mem_univ θ
  rw [← hsurj] at hx
  rcases hx with ⟨θ₀, hθ₀, rfl⟩
  exact steering n₁ n₂ hn₁ hn₂ hn θ₀ ε hθ₀ hε

/-! ## Tail-density remark (`rem:tail-density`) -/

/-- In a `T₁` topological space with no isolated points, removing a finite set from a dense
subset leaves a dense subset (`rem:tail-density`). -/
theorem tail_dense_of_t1_no_isolated {X : Type*} [TopologicalSpace X] [T1Space X]
    [∀ x : X, (𝓝[≠] x).NeBot] {D : Set X} (hD : Dense D) {F : Set X} (hF : F.Finite) :
    Dense (D \ F) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  have hUF : IsOpen (U \ F) := hU.sdiff hF.isClosed
  have hUFne : (U \ F).Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hcon
    obtain ⟨x, hx⟩ := hUne
    have hFx : (F \ {x}).Finite := hF.sdiff
    have hopen : IsOpen (U \ (F \ {x})) := hU.sdiff hFx.isClosed
    have heq : U \ (F \ {x}) = {x} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hx, fun hc ↦ hc.2 rfl⟩, fun y hy ↦ ?_⟩
      by_contra hne
      exact hy.2 ⟨hcon hy.1, hne⟩
    rw [heq] at hopen
    have h1 : ({x} : Set X) ∈ 𝓝[≠] x := nhdsWithin_le_nhds (hopen.mem_nhds rfl)
    have h2 : ({x}ᶜ : Set X) ∈ 𝓝[≠] x := self_mem_nhdsWithin
    have h3 : (∅ : Set X) ∈ 𝓝[≠] x := by simpa using Filter.inter_mem h1 h2
    exact (inferInstance : (𝓝[≠] x).NeBot).ne (Filter.empty_mem_iff_bot.mp h3)
  obtain ⟨y, hy1, hy2⟩ := (dense_iff_inter_open.mp hD) (U \ F) hUF hUFne
  exact ⟨y, hy1.1, hy2, hy1.2⟩

private lemma addCircle_pi_nhdsWithin_neBot (x : AddCircle Real.pi) : (𝓝[≠] x).NeBot := by
  rw [nhdsWithin_neBot]
  intro s hs
  rw [Metric.mem_nhds_iff] at hs
  rcases hs with ⟨ε, hε, hball⟩
  rcases QuotientAddGroup.mk_surjective x with ⟨θ, rfl⟩
  set δ : ℝ := min (ε / 2) (Real.pi / 2)
  have hδpos : 0 < δ := lt_min (half_pos hε) (half_pos Real.pi_pos)
  have hδle₁ : δ ≤ ε / 2 := min_le_left _ _
  have hδle₂ : δ ≤ Real.pi / 2 := min_le_right _ _
  set y : AddCircle Real.pi := ((θ + δ : ℝ) : AddCircle Real.pi)
  refine ⟨y, hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub]
    have hsub : θ + δ - θ = δ := by ring
    rw [hsub]
    have hle := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples Real.pi) (m := δ)
    rw [Real.norm_eq_abs, abs_of_pos hδpos] at hle
    linarith
  · intro heq
    rw [Set.mem_singleton_iff] at heq
    have hsub : (δ : AddCircle Real.pi) = 0 := by
      have : ((θ + δ : ℝ) : AddCircle Real.pi) - (θ : AddCircle Real.pi) =
          (δ : AddCircle Real.pi) := by
        rw [← QuotientAddGroup.mk_sub]
        ring_nf
      change ((θ + δ : ℝ) : AddCircle Real.pi) = (θ : AddCircle Real.pi) at heq
      rw [← this, heq, sub_self]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hsub
    rcases hsub with ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    rcases le_or_gt k 0 with hk0 | hk1
    · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
      have : (k : ℝ) * Real.pi ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this Real.pi_pos.le
      linarith
    · have hk1' : (1 : ℤ) ≤ k := by omega
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1'
      have : Real.pi ≤ (k : ℝ) * Real.pi := by nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]

/-- Every tail of a dense sequence in `AddCircle Real.pi` remains dense (`rem:tail-density`). -/
theorem dense_tail_range_addCircle (f : ℕ → AddCircle Real.pi)
    (hf : Dense (Set.range f)) (N : ℕ) :
    Dense (Set.range fun k : ℕ ↦ f (N + k)) := by
  have : ∀ x : AddCircle Real.pi, (𝓝[≠] x).NeBot := addCircle_pi_nhdsWithin_neBot
  set F : Set (AddCircle Real.pi) := f '' Set.Iio N
  have hF : F.Finite := (Set.finite_Iio N).image f
  have hdiff : Dense (Set.range f \ F) := tail_dense_of_t1_no_isolated hf hF
  refine hdiff.mono ?_
  rintro y ⟨⟨m, rfl⟩, hmF⟩
  have hmN : N ≤ m := by
    by_contra hlt
    exact hmF ⟨m, Nat.lt_of_not_ge hlt, rfl⟩
  refine ⟨m - N, ?_⟩
  dsimp only
  rw [Nat.add_sub_cancel' hmN]

private noncomputable def isolatedCounterexampleSeq
    (n : ℕ) : Subtype (fun x : ℝ ↦ x = 0 ∨ x ∈ Set.Icc (1 : ℝ) 2) :=
  match n with
  | 0 => ⟨0, Or.inl rfl⟩
  | k + 1 =>
      let m := Nat.sqrt k
      let a := k - m * m
      if h : a ≤ m ∧ 0 < m then
        ⟨1 + (a : ℝ) / (m : ℝ), Or.inr
          ⟨by
            have : (0 : ℝ) ≤ (a : ℝ) / (m : ℝ) := by positivity
            linarith,
          by
            have ha : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h.1
            have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast h.2
            have : (a : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm).mpr ha
            linarith⟩⟩
      else ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩

/-- Sharpness counterexample for `rem:tail-density`: on `{0} ∪ [1, 2]`, where `0` is isolated, a
sequence visiting `0` once has dense range while removing `{0}` (or passing to its tail) breaks
density. -/
theorem not_dense_tail_isolated_example :
    ∃ f : ℕ → Subtype (fun x : ℝ ↦ x = 0 ∨ x ∈ Set.Icc (1 : ℝ) 2),
      Dense (Set.range f) ∧
      ¬ Dense (Set.range f \ {⟨0, Or.inl rfl⟩}) ∧
      ¬ Dense (Set.range fun k : ℕ ↦ f (1 + k)) := by
  refine ⟨isolatedCounterexampleSeq, ?_, ?_, ?_⟩
  · rw [dense_iff_inter_open]
    rintro U hU ⟨y, hyU⟩
    rw [isOpen_induced_iff] at hU
    rcases hU with ⟨V, hV, rfl⟩
    change y.1 ∈ V at hyU
    rcases y.2 with hy0 | hyIcc
    · have heq : y = isolatedCounterexampleSeq 0 := Subtype.ext hy0
      refine ⟨y, hyU, 0, heq.symm⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV y.1 hyU
      have hab : max (1 : ℝ) (y.1 - ε) < min 2 (y.1 + ε) :=
        max_lt (lt_min (by norm_num) (by linarith [hyIcc.1, hε]))
          (lt_min (by linarith [hyIcc.2, hε]) (by linarith [hε]))
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab
      have hqgt1 : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq1
      have hqlt2 : (q : ℝ) < 2 := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hqy : |(q : ℝ) - y.1| < ε := by
        rw [abs_lt]
        constructor
        · linarith [le_max_right (1 : ℝ) (y.1 - ε)]
        · linarith [min_le_right (2 : ℝ) (y.1 + ε)]
      have hqV : (q : ℝ) ∈ V := hball (by simpa [Real.dist_eq] using hqy)
      have hq1_rat : (1 : ℚ) < q := by exact_mod_cast hqgt1
      have hq2_rat : q < 2 := by exact_mod_cast hqlt2
      set r : ℚ := q - 1
      have hr0 : 0 < r := sub_pos.mpr hq1_rat
      have hr1 : r < 1 := by linarith
      set m : ℕ := r.den
      set a : ℕ := r.num.toNat
      have hmpos : 0 < m := r.den_pos
      have hrnum : (0 : ℤ) < r.num := Rat.num_pos.mpr hr0
      have ham : a ≤ m := by
        have hlt : r.num < (r.den : ℤ) := by
          have : (r.num : ℚ) / (r.den : ℚ) < 1 := by simpa [Rat.num_div_den] using hr1
          have hmQ : (0 : ℚ) < (r.den : ℚ) := by exact_mod_cast hmpos
          rw [div_lt_one hmQ] at this
          exact_mod_cast this
        omega
      set k : ℕ := m * m + a
      have hsqrt : Nat.sqrt k = m := by
        refine Nat.le_antisymm ?_
          (Nat.le_sqrt'.mpr (by dsimp [k]; rw [sq]; exact Nat.le_add_right _ _))
        refine Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr ?_)
        dsimp [k]
        nlinarith
      have hsub : k - m * m = a := Nat.add_sub_cancel_left (m * m) a
      have hval : (isolatedCounterexampleSeq (k + 1)).1 = (q : ℝ) := by
        simp only [isolatedCounterexampleSeq, hsqrt, hsub]
        split_ifs with hc
        · have haZ : (a : ℤ) = r.num := Int.toNat_of_nonneg hrnum.le
          have hqeq : (q : ℝ) = 1 + (r : ℝ) := by dsimp [r]; push_cast; ring
          have hreq : (r : ℝ) = (a : ℝ) / (m : ℝ) := by
            have hnum : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
            have hR : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by exact_mod_cast hnum
            rw [hR, ← haZ]
            push_cast
            rfl
          rw [hqeq, hreq]
        · exact absurd ⟨ham, hmpos⟩ hc
      refine ⟨isolatedCounterexampleSeq (k + 1), ?_, k + 1, rfl⟩
      change (isolatedCounterexampleSeq (k + 1)).1 ∈ V
      rwa [hval]
  · intro hdense
    rw [dense_iff_inter_open] at hdense
    set U : Set (Subtype (fun x : ℝ ↦ x = 0 ∨ x ∈ Set.Icc (1 : ℝ) 2)) :=
      Subtype.val ⁻¹' Set.Ioo (-1 : ℝ) 1
    have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hUne : U.Nonempty := ⟨⟨0, Or.inl rfl⟩, by simp [U]⟩
    obtain ⟨z, hzU, -, hzne⟩ := hdense U hUopen hUne
    change z.1 ∈ Set.Ioo (-1 : ℝ) 1 at hzU
    rcases z.2 with hz0 | hzIcc
    · exact hzne (Subtype.ext hz0)
    · linarith [hzU.1, hzU.2, hzIcc.1]
  · intro hdense
    rw [dense_iff_inter_open] at hdense
    set U : Set (Subtype (fun x : ℝ ↦ x = 0 ∨ x ∈ Set.Icc (1 : ℝ) 2)) :=
      Subtype.val ⁻¹' Set.Ioo (-1 : ℝ) 1
    have hUopen : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
    have hUne : U.Nonempty := ⟨⟨0, Or.inl rfl⟩, by simp [U]⟩
    obtain ⟨z, hzU, k, hk⟩ := hdense U hUopen hUne
    change z.1 ∈ Set.Ioo (-1 : ℝ) 1 at hzU
    have hk1 : (1 : ℝ) ≤ (isolatedCounterexampleSeq (1 + k)).1 := by
      rw [Nat.add_comm]
      dsimp [isolatedCounterexampleSeq]
      split_ifs with h
      · have : (0 : ℝ) ≤ ((k - Nat.sqrt k * Nat.sqrt k : ℕ) : ℝ) / (Nat.sqrt k : ℝ) := by
          positivity
        linarith
      · exact le_rfl
    have hz1 : (1 : ℝ) ≤ z.1 := by rw [← hk]; exact hk1
    linarith [hzU.2]

end Papers.arxiv_2608_22550
