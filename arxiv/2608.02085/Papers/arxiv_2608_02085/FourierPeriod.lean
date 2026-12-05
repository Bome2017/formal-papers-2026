module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.AffineStep
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Periodic Functions on `ℤ` and Discrete Fourier Expansions on `μ_N`

This module formalizes periodic functions on `ℤ`, minimal positive periods, the finite group
`μ_N ⊆ ℂ` of `N`-th roots of unity, discrete Fourier expansions on `ℤ / Nℤ`, and the exact
characterization of the minimum period of a periodic function `f : ℤ → ℂ` as the least common
multiple of the multiplicative orders in its Fourier support.

## Main declarations

* `Papers.arxiv_2608_02085.IsPeriodicZ`, `isPeriodicZ_def`, `isPeriodicZ_iff`,
  `periodic_natCast_iff_nat`, `periodic_natCast_gcd`: periodicity on `ℤ` and transfer bridges to
  `ℕ`-indexed periodicity.
* `Papers.arxiv_2608_02085.IsLeastPosPeriodZ`, `isLeastPosPeriodZ_def`, `isLeastPosPeriodZ_iff`,
  `IsLeastPosPeriodZ.pos`, `IsLeastPosPeriodZ.periodic`, `IsLeastPosPeriodZ.le_of_periodic`,
  `IsLeastPosPeriodZ.unique`, `IsLeastPosPeriodZ.dvd_of_periodic`,
  `isLeastPosPeriodZ_iff_periodic_and_not_proper_dvd`, `isLeastPosPeriodZ_const`,
  `isLeastPosPeriodZ_zero_fun`: least positive period predicate on `ℤ` and divisibility theory.
* `Papers.arxiv_2608_02085.minPeriodZ`, `minPeriodZ_def`, `minPeriodZ_eq_zero_of_not`,
  `minPeriodZ_eq_zero_iff`, `isLeastPosPeriodZ_minPeriodZ`, `minPeriodZ_eq_of_isLeastPosPeriodZ`,
  `minPeriodZ_dvd_of_periodic`, `minPeriodZ_eq_iff`, `minPeriodZ_const`, `minPeriodZ_zero`:
  minimum positive period function on `ℤ` (defaulting to `0` when non-periodic, and equal to `1` on
  constants and the zero function).
* `Papers.arxiv_2608_02085.muFinset`, `muFinset_def`, `muFinset_zero`, `mem_muFinset_iff`,
  `ne_zero_of_mem_muFinset`, `card_muFinset`, `isOfFinOrder_of_mem_muFinset`,
  `orderOf_dvd_of_mem_muFinset`, `orderOf_pos_of_mem_muFinset`, `orderOf_neg_one_complex`,
  `eq_neg_one_of_orderOf_eq_two`, `sq_add_self_add_one_eq_zero_of_orderOf_eq_three`,
  `rootOfUnity_orthogonality`, `sum_muFinset_pow_eq`: finite set of `N`-th roots of unity in `ℂ`,
  orders, low-order characterizations, and orthogonality identities.
* `Papers.arxiv_2608_02085.discreteFourierCoeff`, `discreteFourierCoeff_def`,
  `fourier_inversion_of_periodic`, `fourier_expansion_unique`,
  `discreteFourierCoeff_eq_of_expansion`: discrete Fourier inversion and uniqueness on `μ_N`.
* `Papers.arxiv_2608_02085.minPeriodZ_eq_lcm_orderOf_fourierCoeff`,
  `minPeriodZ_eq_lcm_orderOf_of_expansion`, `minPeriodZ_neg_one_pow`: characterization of
  `minPeriodZ` as the LCM of multiplicative orders in the Fourier support, together with concrete
  witnesses.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex` (Section 1.2, lines
164–166, and Section 2 , lines 282–370):

* Section 1.2 (periodic functions on `ℤ` and `\per(f)`): `IsPeriodicZ`, `IsLeastPosPeriodZ`,
  `minPeriodZ`, `isLeastPosPeriodZ_zero_fun`, `minPeriodZ_zero`.
* : `rootOfUnity_orthogonality`.
*  and : `discreteFourierCoeff`,
  `fourier_inversion_of_periodic`, `fourier_expansion_unique`,
  `discreteFourierCoeff_eq_of_expansion`.
* : `minPeriodZ_eq_lcm_orderOf_fourierCoeff`,
  `minPeriodZ_eq_lcm_orderOf_of_expansion`, `minPeriodZ_neg_one_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

open Function

section IntPeriod

variable {α : Type*}

/-- Predicate asserting that `f : ℤ → α` has a positive integer period `T > 0`. -/
def IsPeriodicZ (f : ℤ → α) : Prop :=
  ∃ T : ℕ, 0 < T ∧ Periodic f (T : ℤ)

/-- Definitional equality for `IsPeriodicZ`. -/
theorem isPeriodicZ_def (f : ℤ → α) :
    IsPeriodicZ f = (∃ T : ℕ, 0 < T ∧ Periodic f (T : ℤ)) :=
  rfl

/-- Characterization of `IsPeriodicZ` by existence of a positive natural period. -/
@[simp, grind =]
theorem isPeriodicZ_iff (f : ℤ → α) :
    IsPeriodicZ f ↔ ∃ T : ℕ, 0 < T ∧ Periodic f (T : ℤ) :=
  Iff.rfl

/-- Given a positive period `N > 0` of `f : ℤ → α`, a natural number `T` is a period of `f` on `ℤ`
if and only if `T` is a period of `n ↦ f n` on `ℕ`. -/
theorem periodic_natCast_iff_nat {f : ℤ → α} {N : ℕ}
    (hN : Periodic f (N : ℤ)) (hN_pos : 0 < N) (T : ℕ) :
    Periodic f (T : ℤ) ↔ Periodic (fun n : ℕ ↦ f n) T := by
  constructor
  · intro hT n
    simpa only [Nat.cast_add] using hT (n : ℤ)
  · intro hT k
    have hm : 0 ≤ k + (k.natAbs : ℤ) * (N : ℤ) := by
      have hneg : -k ≤ (k.natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact neg_le_abs k
      have hmul : (k.natAbs : ℤ) ≤ (k.natAbs : ℤ) * (N : ℤ) := by
        have hN1 : (1 : ℤ) ≤ N := Int.ofNat_le.mpr hN_pos
        nlinarith [Int.natCast_nonneg k.natAbs]
      linarith
    lift k + (k.natAbs : ℤ) * (N : ℤ) to ℕ using hm with a ha
    have hshift1 : f (k + (T : ℤ)) = f ((k + (T : ℤ)) + (k.natAbs : ℤ) * (N : ℤ)) := by
      simpa [nsmul_eq_mul] using (hN.nat_mul k.natAbs (k + (T : ℤ))).symm
    have hshift2 : f k = f (k + (k.natAbs : ℤ) * (N : ℤ)) := by
      simpa [nsmul_eq_mul] using (hN.nat_mul k.natAbs k).symm
    have hidx1 : (k + (T : ℤ)) + (k.natAbs : ℤ) * (N : ℤ) = ((a + T : ℕ) : ℤ) := by
      rw [Nat.cast_add, ha]
      ring
    have hTa : f ((a + T : ℕ) : ℤ) = f (a : ℤ) := hT a
    rw [hshift1, hidx1, hTa, ha, ← hshift2]

/-- If `f : ℤ → α` has natural periods `a` and `b`, then `Nat.gcd a b` is also a period of `f`. -/
theorem periodic_natCast_gcd {f : ℤ → α} {a b : ℕ}
    (ha : Periodic f (a : ℤ)) (hb : Periodic f (b : ℤ)) :
    Periodic f ((Nat.gcd a b : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simpa using hb
  · rw [periodic_natCast_iff_nat ha ha_pos]
    exact ((periodic_natCast_iff_nat ha ha_pos a).mp ha).nat_gcd
      ((periodic_natCast_iff_nat ha ha_pos b).mp hb)

/-- Predicate asserting that `p : ℕ` is the least positive period of `f : ℤ → α`. -/
def IsLeastPosPeriodZ (f : ℤ → α) (p : ℕ) : Prop :=
  0 < p ∧ Periodic f (p : ℤ) ∧ ∀ q : ℕ, 0 < q → Periodic f (q : ℤ) → p ≤ q

/-- Definitional equality for `IsLeastPosPeriodZ`. -/
theorem isLeastPosPeriodZ_def (f : ℤ → α) (p : ℕ) :
    IsLeastPosPeriodZ f p =
      (0 < p ∧ Periodic f (p : ℤ) ∧ ∀ q : ℕ, 0 < q → Periodic f (q : ℤ) → p ≤ q) :=
  rfl

/-- Characterization of `IsLeastPosPeriodZ` by positivity, periodicity, and minimality. -/
@[simp, grind =]
theorem isLeastPosPeriodZ_iff (f : ℤ → α) (p : ℕ) :
    IsLeastPosPeriodZ f p ↔
      0 < p ∧ Periodic f (p : ℤ) ∧ ∀ q : ℕ, 0 < q → Periodic f (q : ℤ) → p ≤ q :=
  Iff.rfl

/-- A least positive period of `f : ℤ → α` is strictly positive. -/
theorem IsLeastPosPeriodZ.pos {f : ℤ → α} {p : ℕ} (hp : IsLeastPosPeriodZ f p) : 0 < p :=
  hp.1

/-- A least positive period of `f : ℤ → α` is in particular a period of `f`. -/
theorem IsLeastPosPeriodZ.periodic {f : ℤ → α} {p : ℕ} (hp : IsLeastPosPeriodZ f p) :
    Periodic f (p : ℤ) :=
  hp.2.1

/-- A least positive period `p` of `f : ℤ → α` is at most any positive period `q`. -/
theorem IsLeastPosPeriodZ.le_of_periodic {f : ℤ → α} {p q : ℕ}
    (hp : IsLeastPosPeriodZ f p) (hq_pos : 0 < q) (hq : Periodic f (q : ℤ)) : p ≤ q :=
  hp.2.2 q hq_pos hq

/-- Uniqueness of the least positive period of `f : ℤ → α`. -/
theorem IsLeastPosPeriodZ.unique {f : ℤ → α} {p₁ p₂ : ℕ}
    (h₁ : IsLeastPosPeriodZ f p₁) (h₂ : IsLeastPosPeriodZ f p₂) : p₁ = p₂ :=
  le_antisymm (h₁.le_of_periodic h₂.pos h₂.periodic) (h₂.le_of_periodic h₁.pos h₁.periodic)

/-- Transfer of `IsLeastPosPeriodZ f p` on `ℤ` to `IsLeastPosPeriod (fun n : ℕ ↦ f n) p` on `ℕ`. -/
theorem IsLeastPosPeriodZ.to_nat {f : ℤ → α} {p : ℕ} (hp : IsLeastPosPeriodZ f p) :
    IsLeastPosPeriod (fun n : ℕ ↦ f n) p := by
  refine (isLeastPosPeriod_iff _ p).mpr ⟨hp.pos,
    (periodic_natCast_iff_nat hp.periodic hp.pos p).mp hp.periodic, ?_⟩
  intro q hq_pos hq
  exact hp.le_of_periodic hq_pos ((periodic_natCast_iff_nat hp.periodic hp.pos q).mpr hq)

/-- Every natural period `d : ℕ` (including `d = 0`) of `f : ℤ → α` is divisible by the least
positive period `p`. -/
theorem IsLeastPosPeriodZ.dvd_of_periodic {f : ℤ → α} {p d : ℕ}
    (hp : IsLeastPosPeriodZ f p) (hd : Periodic f (d : ℤ)) : p ∣ d :=
  hp.to_nat.dvd_of_periodic ((periodic_natCast_iff_nat hp.periodic hp.pos d).mp hd)

/-- A positive integer `d` is the least positive period of `f : ℤ → α` if and only if `d` is a
period of `f` and no proper divisor `q ∣ d` (`q < d`) is a period of `f`. -/
theorem isLeastPosPeriodZ_iff_periodic_and_not_proper_dvd {f : ℤ → α} {d : ℕ} (hd_pos : 0 < d) :
    IsLeastPosPeriodZ f d ↔
      Periodic f (d : ℤ) ∧ ∀ q : ℕ, q ∣ d → q < d → ¬ Periodic f (q : ℤ) := by
  by_cases hd : Periodic f (d : ℤ)
  · have hnat := isLeastPosPeriod_iff_periodic_and_not_proper_dvd (f := fun n : ℕ ↦ f n) hd_pos
    constructor
    · intro h
      refine ⟨hd, fun q hqd hqlt hqper ↦ ?_⟩
      exact ((hnat.mp h.to_nat).2 q hqd hqlt) ((periodic_natCast_iff_nat hd hd_pos q).mp hqper)
    · rintro ⟨_, hno⟩
      have hnat_is : IsLeastPosPeriod (fun n : ℕ ↦ f n) d := by
        refine hnat.mpr ⟨(periodic_natCast_iff_nat hd hd_pos d).mp hd, fun q hqd hqlt hqper ↦ ?_⟩
        exact hno q hqd hqlt ((periodic_natCast_iff_nat hd hd_pos q).mpr hqper)
      refine ⟨hd_pos, hd, fun q hq_pos hq ↦ ?_⟩
      exact hnat_is.le_of_periodic hq_pos ((periodic_natCast_iff_nat hd hd_pos q).mp hq)
  · constructor
    · intro h
      exact absurd h.periodic hd
    · rintro ⟨hper, _⟩
      exact absurd hper hd

/-- Any constant function `ℤ → α` has least positive period `1`. -/
theorem isLeastPosPeriodZ_const (c : α) : IsLeastPosPeriodZ (fun _ : ℤ ↦ c) 1 :=
  ⟨Nat.one_pos, fun _ ↦ rfl, fun _ hq _ ↦ hq⟩

/-- By the standard period convention, the zero function `0 : ℤ → ℂ` has least positive period
`1`. -/
theorem isLeastPosPeriodZ_zero_fun : IsLeastPosPeriodZ (0 : ℤ → ℂ) 1 :=
  isLeastPosPeriodZ_const (0 : ℂ)

/-- The minimum positive period of `f : ℤ → α` when `f` is periodic on `ℤ`, defaulting to `0`
when `f` is not periodic on `ℤ`. -/
noncomputable def minPeriodZ (f : ℤ → α) : ℕ := by
  classical exact if h : IsPeriodicZ f then Nat.find h else 0

/-- Definitional formula for `minPeriodZ`. -/
theorem minPeriodZ_def (f : ℤ → α) :
    minPeriodZ f = by classical exact if h : IsPeriodicZ f then Nat.find h else 0 :=
  rfl

/-- If `f : ℤ → α` is not periodic on `ℤ`, then `minPeriodZ f = 0`. -/
theorem minPeriodZ_eq_zero_of_not {f : ℤ → α} (h : ¬ IsPeriodicZ f) : minPeriodZ f = 0 := by
  classical
  simp only [minPeriodZ_def, dite_eq_right h]

/-- If `f : ℤ → α` is periodic on `ℤ`, then `minPeriodZ f` is its least positive period. -/
theorem isLeastPosPeriodZ_minPeriodZ {f : ℤ → α} (h : IsPeriodicZ f) :
    IsLeastPosPeriodZ f (minPeriodZ f) := by
  classical
  rw [minPeriodZ_def, dite_eq_left h]
  have hspec := Nat.find_spec h
  exact ⟨hspec.1, hspec.2, fun q hq_pos hq ↦ Nat.find_min' h ⟨hq_pos, hq⟩⟩

/-- `minPeriodZ f = 0` if and only if `f : ℤ → α` is not periodic on `ℤ`. -/
theorem minPeriodZ_eq_zero_iff {f : ℤ → α} : minPeriodZ f = 0 ↔ ¬ IsPeriodicZ f := by
  constructor
  · intro hz hper
    exact (isLeastPosPeriodZ_minPeriodZ hper).pos.ne' hz
  · exact minPeriodZ_eq_zero_of_not

/-- If `p` is the least positive period of `f : ℤ → α`, then `minPeriodZ f = p`. -/
theorem minPeriodZ_eq_of_isLeastPosPeriodZ {f : ℤ → α} {p : ℕ}
    (hp : IsLeastPosPeriodZ f p) : minPeriodZ f = p :=
  (isLeastPosPeriodZ_minPeriodZ ⟨p, hp.pos, hp.periodic⟩).unique hp

/-- Any natural period `d : ℕ` (including `d = 0`) of `f : ℤ → α` is divisible by
`minPeriodZ f`. -/
theorem minPeriodZ_dvd_of_periodic {f : ℤ → α} {d : ℕ} (hd : Periodic f (d : ℤ)) :
    minPeriodZ f ∣ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact dvd_zero _
  · exact (isLeastPosPeriodZ_minPeriodZ ⟨d, hd_pos, hd⟩).dvd_of_periodic hd

/-- Characterization of `minPeriodZ f = p` for positive `p > 0`. -/
theorem minPeriodZ_eq_iff {f : ℤ → α} {p : ℕ} (hp : 0 < p) :
    minPeriodZ f = p ↔ IsLeastPosPeriodZ f p := by
  constructor
  · intro h
    by_cases hper : IsPeriodicZ f
    · rw [← h]
      exact isLeastPosPeriodZ_minPeriodZ hper
    · rw [minPeriodZ_eq_zero_of_not hper] at h
      exact absurd h hp.ne
  · exact minPeriodZ_eq_of_isLeastPosPeriodZ

/-- The minimum positive period of any constant function `ℤ → α` is `1`. -/
@[simp]
theorem minPeriodZ_const (c : α) : minPeriodZ (fun _ : ℤ ↦ c) = 1 :=
  minPeriodZ_eq_of_isLeastPosPeriodZ (isLeastPosPeriodZ_const c)

/-- By convention, the minimum positive period of the zero function `0 : ℤ → ℂ` is `1`. -/
@[simp]
theorem minPeriodZ_zero : minPeriodZ (0 : ℤ → ℂ) = 1 :=
  minPeriodZ_eq_of_isLeastPosPeriodZ isLeastPosPeriodZ_zero_fun

end IntPeriod

section RootsOfUnityFinset

/-- The finite set `μ_N ⊆ ℂ` of `N`-th roots of unity (empty when `N = 0`). -/
noncomputable def muFinset (N : ℕ) : Finset ℂ :=
  Polynomial.nthRootsFinset N (1 : ℂ)

/-- Definitional formula for `muFinset`. -/
theorem muFinset_def (N : ℕ) : muFinset N = Polynomial.nthRootsFinset N (1 : ℂ) :=
  rfl

/-- For `N = 0`, `muFinset 0` is empty. -/
@[simp]
theorem muFinset_zero : muFinset 0 = ∅ :=
  Polynomial.nthRootsFinset_zero (1 : ℂ)

/-- Membership characterization for `muFinset` when `0 < N`: `ζ ∈ μ_N ↔ ζ ^ N = 1`. -/
theorem mem_muFinset_iff {N : ℕ} (hN : 0 < N) {ζ : ℂ} : ζ ∈ muFinset N ↔ ζ ^ N = 1 :=
  Polynomial.mem_nthRootsFinset hN (1 : ℂ)

/-- Every `N`-th root of unity (`0 < N`) is nonzero. -/
theorem ne_zero_of_mem_muFinset {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : ζ ∈ muFinset N) : ζ ≠ 0 := by
  have hpow : ζ ^ N = 1 := (mem_muFinset_iff hN).mp hζ
  intro h0
  rw [h0, zero_pow hN.ne'] at hpow
  exact one_ne_zero hpow.symm

/-- For `0 < N`, there are exactly `N` complex `N`-th roots of unity. -/
theorem card_muFinset {N : ℕ} (hN : 0 < N) : (muFinset N).card = N :=
  (Complex.isPrimitiveRoot_exp N hN.ne').card_nthRootsFinset

/-- Every `ζ ∈ μ_N` (`0 < N`) has finite multiplicative order. -/
theorem isOfFinOrder_of_mem_muFinset {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : ζ ∈ muFinset N) :
    IsOfFinOrder ζ :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, (mem_muFinset_iff hN).mp hζ⟩

/-- The multiplicative order of any `ζ ∈ μ_N` (`0 < N`) divides `N`. -/
theorem orderOf_dvd_of_mem_muFinset {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : ζ ∈ muFinset N) :
    orderOf ζ ∣ N :=
  orderOf_dvd_of_pow_eq_one ((mem_muFinset_iff hN).mp hζ)

/-- The multiplicative order of any `ζ ∈ μ_N` (`0 < N`) is strictly positive. -/
theorem orderOf_pos_of_mem_muFinset {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : ζ ∈ muFinset N) :
    0 < orderOf ζ :=
  (isOfFinOrder_of_mem_muFinset hN hζ).orderOf_pos

/-- The multiplicative order of `-1 : ℂ` equals `2`. -/
theorem orderOf_neg_one_complex : orderOf (-1 : ℂ) = 2 :=
  orderOf_eq_prime (by norm_num) (by norm_num)

/-- Any complex number of multiplicative order `2` equals `-1`. -/
theorem eq_neg_one_of_orderOf_eq_two {ζ : ℂ} (hord : orderOf ζ = 2) : ζ = -1 := by
  have hsq : ζ ^ 2 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one ζ
  have hne1 : ζ ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    norm_num at hord
  have hfac : (ζ + 1) * (ζ - 1) = 0 := by linear_combination hsq
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_right (sub_ne_zero.mpr hne1))

/-- Any complex number of multiplicative order `3` satisfies `ζ ^ 2 + ζ + 1 = 0`. -/
theorem sq_add_self_add_one_eq_zero_of_orderOf_eq_three {ζ : ℂ} (hord : orderOf ζ = 3) :
    ζ ^ 2 + ζ + 1 = 0 := by
  have hcube : ζ ^ 3 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one ζ
  have hne1 : ζ ≠ 1 := fun h1 ↦ by
    rw [h1, orderOf_one] at hord
    norm_num at hord
  have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hcube
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

/-- Orthogonality relation for `N`-th roots of unity (`0 < N`):
`N⁻¹ ∑_{r=0}^{N-1} (ζ / ξ)^r = 1` if `ζ = ξ` and `0` otherwise. -/
theorem rootOfUnity_orthogonality {N : ℕ} (hN : 0 < N) {ξ ζ : ℂ}
    (hξ : ξ ∈ muFinset N) (hζ : ζ ∈ muFinset N) :
    (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (ζ / ξ) ^ r = if ζ = ξ then 1 else 0 := by
  have hξ_ne : ξ ≠ 0 := ne_zero_of_mem_muFinset hN hξ
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hEq : ζ = ξ
  · subst hEq
    simp [div_self hξ_ne, hN_ne]
  · simp only [hEq, ↓reduceIte]
    have hpow : (ζ / ξ) ^ N = 1 := by
      rw [div_pow, (mem_muFinset_iff hN).mp hζ, (mem_muFinset_iff hN).mp hξ, div_one]
    have hw_ne : ζ / ξ ≠ 1 := fun hw ↦ hEq ((div_eq_one_iff_eq hξ_ne).mp hw)
    have hgeom : (ζ / ξ - 1) * ∑ r ∈ Finset.range N, (ζ / ξ) ^ r = 0 := by
      rw [mul_comm, geom_sum_mul, hpow, sub_self]
    have hsum_zero : ∑ r ∈ Finset.range N, (ζ / ξ) ^ r = 0 :=
      (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hw_ne)
    rw [hsum_zero, mul_zero]

/-- Character sum over `μ_N` (`0 < N`): for any `m : ℤ`, `∑_{ζ ∈ μ_N} ζ^m` equals `N` if
`N ∣ m` and `0` otherwise. -/
theorem sum_muFinset_pow_eq {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ ζ ∈ muFinset N, ζ ^ m = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  split_ifs with hdiv
  · obtain ⟨k, rfl⟩ := hdiv
    have hcongr : ∑ ζ ∈ muFinset N, ζ ^ ((N : ℤ) * k) = ∑ _ζ ∈ muFinset N, (1 : ℂ) := by
      refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
      rw [zpow_mul, zpow_natCast, (mem_muFinset_iff hN).mp hζ, one_zpow]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, card_muFinset hN]
  · let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    have hω : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN.ne'
    have hω_ne : ω ≠ 0 := hω.ne_zero hN.ne'
    have hωm_ne : ω ^ m ≠ 1 := mt (hω.zpow_eq_one_iff_dvd m).mp hdiv
    have hshift :
        ∑ ζ ∈ muFinset N, (ω * ζ) ^ m = ∑ ζ ∈ muFinset N, ζ ^ m := by
      refine Finset.sum_bij (fun ζ _ ↦ ω * ζ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro ζ hζ
        rw [mem_muFinset_iff hN, mul_pow, hω.pow_eq_one, (mem_muFinset_iff hN).mp hζ, one_mul]
      · intro ζ₁ _ ζ₂ _ h
        exact mul_left_cancel₀ hω_ne h
      · intro η hη
        refine ⟨ω⁻¹ * η, ?_, ?_⟩
        · rw [mem_muFinset_iff hN, mul_pow, inv_pow, hω.pow_eq_one, inv_one, one_mul,
            (mem_muFinset_iff hN).mp hη]
        · rw [← mul_assoc, mul_inv_cancel₀ hω_ne, one_mul]
    have hmul : ∑ ζ ∈ muFinset N, ζ ^ m = ω ^ m * ∑ ζ ∈ muFinset N, ζ ^ m := by
      conv_lhs => rw [← hshift]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ζ _ ↦ ?_
      exact mul_zpow ω ζ m
    have hfac : (1 - ω ^ m) * ∑ ζ ∈ muFinset N, ζ ^ m = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hωm_ne.symm)

end RootsOfUnityFinset

section DiscreteFourier

/-- Discrete Fourier coefficient `\widehat{f}(\zeta) = N⁻¹ ∑_{r=0}^{N-1} f(r) \zeta^r`
of `f : ℤ → ℂ` at `\zeta ∈ ℂ`. -/
noncomputable def discreteFourierCoeff (N : ℕ) (f : ℤ → ℂ) (ζ : ℂ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, f r * ζ ^ r

/-- Definitional formula for `discreteFourierCoeff`. -/
theorem discreteFourierCoeff_def (N : ℕ) (f : ℤ → ℂ) (ζ : ℂ) :
    discreteFourierCoeff N f ζ = (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, f r * ζ ^ r :=
  rfl

/-- Discrete Fourier inversion on `μ_N`: if `f : ℤ → ℂ` is periodic with period `N > 0`, then
`f(k) = ∑_{ζ ∈ μ_N} \widehat{f}(ζ) ζ^{-k}` for all `k : ℤ`. -/
theorem fourier_inversion_of_periodic {N : ℕ} (hN : 0 < N) {f : ℤ → ℂ}
    (hf : Periodic f (N : ℤ)) (k : ℤ) :
    f k = ∑ ζ ∈ muFinset N, discreteFourierCoeff N f ζ * ζ ^ (-k) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hswap :
      ∑ ζ ∈ muFinset N, discreteFourierCoeff N f ζ * ζ ^ (-k) =
        (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, f r * ∑ ζ ∈ muFinset N, ζ ^ ((r : ℤ) - k) := by
    calc
      ∑ ζ ∈ muFinset N, discreteFourierCoeff N f ζ * ζ ^ (-k)
          = ∑ ζ ∈ muFinset N, (N : ℂ)⁻¹ * ((∑ r ∈ Finset.range N, f r * ζ ^ r) * ζ ^ (-k)) := by
            refine Finset.sum_congr rfl fun ζ _ ↦ ?_
            rw [discreteFourierCoeff_def, mul_assoc]
      _ = (N : ℂ)⁻¹ * ∑ ζ ∈ muFinset N, ∑ r ∈ Finset.range N, f r * (ζ ^ r * ζ ^ (-k)) := by
            rw [← Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ζ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, ∑ ζ ∈ muFinset N, f r * ζ ^ ((r : ℤ) - k) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun ζ hζ ↦ ?_
            have hζ_ne : ζ ≠ 0 := ne_zero_of_mem_muFinset hN hζ
            rw [← zpow_natCast ζ r, ← zpow_add₀ hζ_ne, sub_eq_add_neg]
      _ = (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, f r * ∑ ζ ∈ muFinset N, ζ ^ ((r : ℤ) - k) := by
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hswap]
  have hN_int_pos : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  have hmod_nonneg : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN_int_pos.ne'
  have hmod_lt : k % (N : ℤ) < N := Int.emod_lt_of_pos k hN_int_pos
  lift k % (N : ℤ) to ℕ using hmod_nonneg with r₀ hr₀
  have hr₀_lt : r₀ < N := Int.ofNat_lt.mp (by simpa [hr₀] using hmod_lt)
  have hdvd0 : (N : ℤ) ∣ (r₀ : ℤ) - k := by
    refine ⟨-(k / (N : ℤ)), ?_⟩
    have hdiv := Int.emod_add_mul_ediv k (N : ℤ)
    rw [← hr₀] at hdiv
    linarith
  have hcollapse :
      ∑ r ∈ Finset.range N, f r * ∑ ζ ∈ muFinset N, ζ ^ ((r : ℤ) - k) = f r₀ * (N : ℂ) := by
    rw [Finset.sum_eq_single r₀]
    · rw [sum_muFinset_pow_eq hN ((r₀ : ℤ) - k), ite_eq_left hdvd0]
    · intro r hr hne
      have hr_lt : r < N := Finset.mem_range.mp hr
      have hndvd : ¬ (N : ℤ) ∣ (r : ℤ) - k := by
        intro hdvd
        have hdvd_diff : (N : ℤ) ∣ (r : ℤ) - (r₀ : ℤ) := by
          simpa using hdvd.sub hdvd0
        obtain ⟨q, hq⟩ := hdvd_diff
        have hq0 : q = 0 := by nlinarith
        rw [hq0, mul_zero] at hq
        have hrr0 : (r : ℤ) = r₀ := by linarith
        exact hne (Int.ofNat.inj hrr0)
      rw [sum_muFinset_pow_eq hN ((r : ℤ) - k), ite_eq_right hndvd, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hr₀_lt) hnot
  have hfr₀ : f r₀ = f k := by
    have hk_eq : k = (r₀ : ℤ) + (k / (N : ℤ)) * (N : ℤ) := by
      have hdiv := Int.emod_add_mul_ediv k (N : ℤ)
      rw [← hr₀] at hdiv
      linarith
    conv_rhs => rw [hk_eq]
    exact (hf.int_mul (k / (N : ℤ)) r₀).symm
  rw [hcollapse, hfr₀, mul_comm (f k) (N : ℂ), ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

/-- Uniqueness of discrete Fourier expansions on `μ_N` (`0 < N`): if
`∑_{ζ ∈ μ_N} A(ζ) ζ^{-k} = 0` for all `k : ℤ`, then `A(ζ) = 0` for every `ζ ∈ μ_N`. -/
theorem fourier_expansion_unique {N : ℕ} (hN : 0 < N) {A : ℂ → ℂ}
    (hA : ∀ k : ℤ, ∑ ζ ∈ muFinset N, A ζ * ζ ^ (-k) = 0) {ξ : ℂ} (hξ : ξ ∈ muFinset N) :
    A ξ = 0 := by
  have hsum :
      (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (∑ ζ ∈ muFinset N, A ζ * ζ ^ (-(r : ℤ))) * ξ ^ r = 0 := by
    have hzero :
        ∀ r ∈ Finset.range N, (∑ ζ ∈ muFinset N, A ζ * ζ ^ (-(r : ℤ))) * ξ ^ r = 0 := by
      intro r _
      rw [hA (r : ℤ), zero_mul]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  have hswap :
      (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (∑ ζ ∈ muFinset N, A ζ * ζ ^ (-(r : ℤ))) * ξ ^ r =
        ∑ ζ ∈ muFinset N, A ζ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (ξ / ζ) ^ r) := by
    calc
      (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (∑ ζ ∈ muFinset N, A ζ * ζ ^ (-(r : ℤ))) * ξ ^ r
          = (N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, ∑ ζ ∈ muFinset N, A ζ * (ξ / ζ) ^ r := by
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ζ _ ↦ ?_
            rw [zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]
            ring
      _ = (N : ℂ)⁻¹ * ∑ ζ ∈ muFinset N, ∑ r ∈ Finset.range N, A ζ * (ξ / ζ) ^ r := by
            rw [Finset.sum_comm]
      _ = ∑ ζ ∈ muFinset N, A ζ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (ξ / ζ) ^ r) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ζ _ ↦ ?_
            rw [← Finset.mul_sum]
            ring
  rw [hswap] at hsum
  have hdiag :
      ∑ ζ ∈ muFinset N, A ζ * ((N : ℂ)⁻¹ * ∑ r ∈ Finset.range N, (ξ / ζ) ^ r) = A ξ := by
    rw [Finset.sum_eq_single ξ]
    · rw [rootOfUnity_orthogonality hN hξ hξ, ite_eq_left rfl, mul_one]
    · intro ζ hζ hne
      rw [rootOfUnity_orthogonality hN hζ hξ, ite_eq_right (Ne.symm hne), mul_zero]
    · intro hnot
      exact absurd hξ hnot
  rwa [hdiag] at hsum

/-- Any function `f : ℤ → ℂ` admitting a finite root-of-unity expansion
`f(k) = ∑_{ζ ∈ μ_N} A(ζ) ζ^{-k}` (`0 < N`) is `N`-periodic, and its coefficients coincide with
`discreteFourierCoeff N f` on `μ_N`. -/
theorem discreteFourierCoeff_eq_of_expansion {N : ℕ} (hN : 0 < N) {f : ℤ → ℂ} {A : ℂ → ℂ}
    (hf : ∀ k : ℤ, f k = ∑ ζ ∈ muFinset N, A ζ * ζ ^ (-k)) :
    Periodic f (N : ℤ) ∧ ∀ ζ ∈ muFinset N, A ζ = discreteFourierCoeff N f ζ := by
  have hf_per : Periodic f (N : ℤ) := by
    intro k
    rw [hf (k + (N : ℤ)), hf k]
    refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    have hζ_ne : ζ ≠ 0 := ne_zero_of_mem_muFinset hN hζ
    have hζN : ζ ^ N = 1 := (mem_muFinset_iff hN).mp hζ
    have hzpow : ζ ^ (-(k + (N : ℤ))) = ζ ^ (-k) := by
      rw [neg_add, zpow_add₀ hζ_ne, zpow_neg ζ (N : ℤ), zpow_natCast, hζN, inv_one, mul_one]
    rw [hzpow]
  refine ⟨hf_per, fun ζ hζ ↦ ?_⟩
  have hdiff : ∀ k : ℤ, ∑ η ∈ muFinset N, (A η - discreteFourierCoeff N f η) * η ^ (-k) = 0 := by
    intro k
    have h1 := hf k
    have h2 := fourier_inversion_of_periodic hN hf_per k
    have hsub :
        ∑ η ∈ muFinset N, A η * η ^ (-k) -
          ∑ η ∈ muFinset N, discreteFourierCoeff N f η * η ^ (-k) = 0 := by
      rw [← h1, ← h2, sub_self]
    rw [← Finset.sum_sub_distrib] at hsub
    simpa [sub_mul] using hsub
  exact sub_eq_zero.mp (fourier_expansion_unique hN hdiff hζ)

end DiscreteFourier

section PeriodFromFourier

/-- If `f : ℤ → ℂ` has period `N > 0`, then its minimum positive period `minPeriodZ f`
equals the least common multiple of the multiplicative orders `orderOf ζ` over the Fourier support
`{ζ ∈ μ_N | discreteFourierCoeff N f ζ ≠ 0}`. -/
theorem minPeriodZ_eq_lcm_orderOf_fourierCoeff {N : ℕ} (hN : 0 < N) {f : ℤ → ℂ}
    (hf : Periodic f (N : ℤ)) :
    minPeriodZ f =
      ((muFinset N).filter (fun ζ ↦ discreteFourierCoeff N f ζ ≠ 0)).lcm orderOf := by
  set S : Finset ℂ := (muFinset N).filter (fun ζ ↦ discreteFourierCoeff N f ζ ≠ 0)
  set L : ℕ := S.lcm orderOf
  have hL_pos : 0 < L := by
    rw [Nat.pos_iff_ne_zero]
    exact Finset.lcm_ne_zero_iff.mpr fun ζ hζ ↦
      (orderOf_pos_of_mem_muFinset hN (Finset.mem_filter.mp hζ).1).ne'
  have hL_per : Periodic f (L : ℤ) := by
    intro k
    rw [fourier_inversion_of_periodic hN hf (k + (L : ℤ)), fourier_inversion_of_periodic hN hf k]
    refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
    by_cases hcoeff : discreteFourierCoeff N f ζ = 0
    · simp [hcoeff]
    · have hζS : ζ ∈ S := Finset.mem_filter.mpr ⟨hζ, hcoeff⟩
      have hdvd : orderOf ζ ∣ L := Finset.dvd_lcm hζS
      have hpowL : ζ ^ L = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
      have hζ_ne : ζ ≠ 0 := ne_zero_of_mem_muFinset hN hζ
      rw [neg_add, zpow_add₀ hζ_ne, zpow_neg ζ (L : ℤ), zpow_natCast, hpowL, inv_one, mul_one]
  have hL_least : IsLeastPosPeriodZ f L := by
    refine ⟨hL_pos, hL_per, fun q hq_pos hq ↦ ?_⟩
    have hdiff :
        ∀ k : ℤ,
          ∑ ζ ∈ muFinset N, (discreteFourierCoeff N f ζ * (ζ ^ (-(q : ℤ)) - 1)) * ζ ^ (-k) = 0 := by
      intro k
      have h1 := fourier_inversion_of_periodic hN hf (k + (q : ℤ))
      have h2 := fourier_inversion_of_periodic hN hf k
      have hfk : f (k + (q : ℤ)) - f k = 0 := sub_eq_zero.mpr (hq k)
      rw [h1, h2, ← Finset.sum_sub_distrib] at hfk
      rw [← hfk]
      refine Finset.sum_congr rfl fun ζ hζ ↦ ?_
      have hζ_ne : ζ ≠ 0 := ne_zero_of_mem_muFinset hN hζ
      rw [neg_add, zpow_add₀ hζ_ne]
      ring
    have hLdvd : L ∣ q := by
      refine Finset.lcm_dvd fun ζ hζS ↦ ?_
      obtain ⟨hζ, hcoeff⟩ := Finset.mem_filter.mp hζS
      have hvanish := fourier_expansion_unique hN hdiff hζ
      have hsub0 : ζ ^ (-(q : ℤ)) - 1 = 0 := (mul_eq_zero.mp hvanish).resolve_left hcoeff
      have hpow_neg : ζ ^ (-(q : ℤ)) = 1 := sub_eq_zero.mp hsub0
      have hpow : ζ ^ q = 1 := by
        rw [zpow_neg, zpow_natCast, inv_eq_one] at hpow_neg
        exact hpow_neg
      exact orderOf_dvd_iff_pow_eq_one.mpr hpow
    exact Nat.le_of_dvd hq_pos hLdvd
  exact minPeriodZ_eq_of_isLeastPosPeriodZ hL_least

/-- If `f : ℤ → ℂ` admits an expansion `f(k) = ∑_{ζ ∈ μ_N} A(ζ) ζ^{-k}` (`0 < N`), then
`minPeriodZ f` equals the LCM of the orders of the nonzero coefficients `A(ζ) ≠ 0`. -/
theorem minPeriodZ_eq_lcm_orderOf_of_expansion {N : ℕ} (hN : 0 < N) {f : ℤ → ℂ} {A : ℂ → ℂ}
    (hf : ∀ k : ℤ, f k = ∑ ζ ∈ muFinset N, A ζ * ζ ^ (-k)) :
    minPeriodZ f = ((muFinset N).filter (fun ζ ↦ A ζ ≠ 0)).lcm orderOf := by
  obtain ⟨hf_per, hA⟩ := discreteFourierCoeff_eq_of_expansion hN hf
  rw [minPeriodZ_eq_lcm_orderOf_fourierCoeff hN hf_per]
  refine Finset.lcm_congr ?_ (fun _ _ ↦ rfl)
  ext ζ
  simp only [Finset.mem_filter]
  exact and_congr_right fun hζ ↦ by rw [hA ζ hζ]

/-- Concrete witness: the alternating sequence `k ↦ (-1 : ℂ) ^ k` on `ℤ` has minimum positive
period `2`. -/
theorem minPeriodZ_neg_one_pow : minPeriodZ (fun k : ℤ ↦ (-1 : ℂ) ^ k) = 2 := by
  let A : ℂ → ℂ := fun ζ ↦ if ζ = -1 then 1 else 0
  have hneg1 : (-1 : ℂ) ∈ muFinset 2 := by
    rw [mem_muFinset_iff (by decide : 0 < 2)]
    norm_num
  have hexp : ∀ k : ℤ, (-1 : ℂ) ^ k = ∑ ζ ∈ muFinset 2, A ζ * ζ ^ (-k) := by
    intro k
    rw [Finset.sum_eq_single (-1 : ℂ)]
    · dsimp only [A]
      rw [ite_eq_left rfl, one_mul, zpow_neg, ← inv_zpow, inv_neg, inv_one]
    · intro ζ _ hne
      dsimp only [A]
      rw [ite_eq_right hne, zero_mul]
    · intro hnot
      exact absurd hneg1 hnot
  rw [minPeriodZ_eq_lcm_orderOf_of_expansion (by decide : 0 < 2) hexp]
  have hsupp : (muFinset 2).filter (fun ζ ↦ A ζ ≠ 0) = {(-1 : ℂ)} := by
    ext ζ
    simp only [Finset.mem_filter, Finset.mem_singleton, A]
    constructor
    · rintro ⟨_, hne⟩
      by_contra h
      exact hne (ite_eq_right h)
    · rintro rfl
      exact ⟨hneg1, by simp⟩
  rw [hsupp, Finset.lcm_singleton, normalize_eq]
  exact (orderOf_eq_iff (by decide : 0 < 2)).mpr ⟨by norm_num, fun m hm2 hm0 ↦ by
    interval_cases m
    norm_num⟩

end PeriodFromFourier

end Papers.arxiv_2608_02085
