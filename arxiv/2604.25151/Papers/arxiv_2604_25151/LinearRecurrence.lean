module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rivin, "Linear recurrences and
   rational Lambert series", arXiv:2604.25151v1, https://arxiv.org/abs/2604.25151v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Basic.Complex.Basic

import PaperLib.Algebra.LinearRecurrence.Closure

/-!
# Eventual Linear Recurrences and Backward-Solving Decompositions

This module formalizes eventual constant-coefficient linear recurrences with nonzero trailing
coefficient, their equivalence with C-finiteness over fields, closure under sequence operations,
and the backward-solving decomposition `u = v + f` into a sequence linearly recurrent from the
start plus a finitely supported sequence.

## Main declarations

* `Papers.«arxiv-2604.25151».IsRecurrentFromStart`,
  `Papers.«arxiv-2604.25151».IsEventuallyRecurrent`: predicates for sequences satisfying a
  positive-order linear recurrence with nonzero trailing coefficient from `n = 0` onward or from
  some threshold `N` onward, together with reversed-indexing equivalences, finite-modification
  invariance, equivalence with `LinearRecurrence.IsCFinite` over fields, and closure under
  pointwise operations.
* `Papers.«arxiv-2604.25151».exists_isSolution_add_eq_zero_of_ge`,
  `Papers.«arxiv-2604.25151».IsEventuallyRecurrent.exists_eq_add_support_finite`,
  `Papers.«arxiv-2604.25151».IsEventuallyRecurrent.exists_eq_add_support_finite_complex`,
  `Papers.«arxiv-2604.25151».IsEventuallyRecurrent.exists_eq_add_zero_at_zero_of_ge_one`:
  backward-solving decompositions `u = v + f` with `f` finitely supported and `v` linearly
  recurrent from the start.

## Source correspondence

* `\eqref{eq:recurrence-start}`: `IsRecurrentFromStart`,
  `isRecurrentFromStart_iff_exists_coeffs`, `IsEventuallyRecurrent`,
  `isEventuallyRecurrent_iff_exists_coeffs`
* `\label{lem:rational-recurrence}` (backward-solving decomposition):
  `exists_isSolution_add_eq_zero_of_ge`,
  `IsEventuallyRecurrent.exists_eq_add_support_finite`,
  `IsEventuallyRecurrent.exists_eq_add_support_finite_complex`,
  `IsEventuallyRecurrent.exists_eq_add_zero_at_zero_of_ge_one`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial

/-! ### 1. Linear recurrences from the start and eventual linear recurrences -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A sequence `u : ℕ → R` is linearly recurrent from the start if it satisfies a homogeneous
constant-coefficient linear recurrence `E` of positive order `1 ≤ E.order` whose trailing
coefficient `E.coeffs ⟨0, hr⟩` is nonzero. -/
def IsRecurrentFromStart (u : ℕ → R) : Prop :=
  ∃ (E : LinearRecurrence R) (hr : 1 ≤ E.order), E.coeffs ⟨0, hr⟩ ≠ 0 ∧ E.IsSolution u

/-- Definitional unfolding of `IsRecurrentFromStart`. -/
theorem isRecurrentFromStart_def (u : ℕ → R) :
    IsRecurrentFromStart u =
      ∃ (E : LinearRecurrence R) (hr : 1 ≤ E.order), E.coeffs ⟨0, hr⟩ ≠ 0 ∧ E.IsSolution u := by
  rfl

@[simp, grind =]
theorem isRecurrentFromStart_iff (u : ℕ → R) :
    IsRecurrentFromStart u ↔
      ∃ (E : LinearRecurrence R) (hr : 1 ≤ E.order), E.coeffs ⟨0, hr⟩ ≠ 0 ∧ E.IsSolution u := by
  rfl

/-- Characterization of `IsRecurrentFromStart` in reversed-index notation
`u (n + r) = ∑ j : Fin r, c j * u (n + (r - 1 - j))` with `1 ≤ r` and `c ⟨r - 1, _⟩ ≠ 0`. -/
theorem isRecurrentFromStart_iff_exists_coeffs (u : ℕ → R) :
    IsRecurrentFromStart u ↔
      ∃ (r : ℕ) (hr : 1 ≤ r) (c : Fin r → R),
        c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≠ 0 ∧
          ∀ n : ℕ, u (n + r) = ∑ j : Fin r, c j * u (n + (r - 1 - j)) := by
  constructor
  · rintro ⟨E, hr, hc0, hsol⟩
    refine ⟨E.order, hr, fun j ↦ E.coeffs j.rev, ?_, fun n ↦ ?_⟩
    · dsimp only
      have hrev : (⟨E.order - 1, Nat.sub_lt hr zero_lt_one⟩ : Fin E.order).rev = ⟨0, hr⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      rwa [hrev]
    · rw [hsol n, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [Fin.revPerm_apply]
      congr 2
      rw [Fin.val_rev]
      omega
  · rintro ⟨r, hr, c, hcr, hrec⟩
    refine ⟨⟨r, fun i ↦ c i.rev⟩, hr, ?_, fun n ↦ ?_⟩
    · dsimp only
      have hrev : (⟨0, hr⟩ : Fin r).rev = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      rwa [hrev]
    · dsimp only
      rw [hrec n, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.revPerm_apply]
      congr 2
      rw [Fin.val_rev]
      have := i.isLt
      omega

/-- A sequence `u : ℕ → R` is eventually linearly recurrent if there exist a linear recurrence `E`
of positive order `1 ≤ E.order` with nonzero trailing coefficient `E.coeffs ⟨0, hr⟩ ≠ 0` and a
threshold `N : ℕ` such that `u` satisfies `E` for all `n ≥ N`. -/
def IsEventuallyRecurrent (u : ℕ → R) : Prop :=
  ∃ (E : LinearRecurrence R) (hr : 1 ≤ E.order) (N : ℕ),
    E.coeffs ⟨0, hr⟩ ≠ 0 ∧
      ∀ n ≥ N, u (n + E.order) = ∑ i : Fin E.order, E.coeffs i * u (n + i)

/-- Definitional unfolding of `IsEventuallyRecurrent`. -/
theorem isEventuallyRecurrent_def (u : ℕ → R) :
    IsEventuallyRecurrent u =
      ∃ (E : LinearRecurrence R) (hr : 1 ≤ E.order) (N : ℕ),
        E.coeffs ⟨0, hr⟩ ≠ 0 ∧
          ∀ n ≥ N, u (n + E.order) = ∑ i : Fin E.order, E.coeffs i * u (n + i) := by
  rfl

@[grind =]
theorem isEventuallyRecurrent_iff (u : ℕ → R) :
    IsEventuallyRecurrent u ↔
      ∃ (E : LinearRecurrence R) (hr : 1 ≤ E.order) (N : ℕ),
        E.coeffs ⟨0, hr⟩ ≠ 0 ∧
          ∀ n ≥ N, u (n + E.order) = ∑ i : Fin E.order, E.coeffs i * u (n + i) := by
  rfl

/-- Characterization of `IsEventuallyRecurrent` in reversed-index notation
`u (n + r) = ∑ j : Fin r, c j * u (n + (r - 1 - j))` for all `n ≥ N`, with `1 ≤ r` and
`c ⟨r - 1, _⟩ ≠ 0`. -/
theorem isEventuallyRecurrent_iff_exists_coeffs (u : ℕ → R) :
    IsEventuallyRecurrent u ↔
      ∃ (r : ℕ) (hr : 1 ≤ r) (c : Fin r → R) (N : ℕ),
        c ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≠ 0 ∧
          ∀ n ≥ N, u (n + r) = ∑ j : Fin r, c j * u (n + (r - 1 - j)) := by
  constructor
  · rintro ⟨E, hr, N, hc0, hrec⟩
    refine ⟨E.order, hr, fun j ↦ E.coeffs j.rev, N, ?_, fun n hn ↦ ?_⟩
    · dsimp only
      have hrev : (⟨E.order - 1, Nat.sub_lt hr zero_lt_one⟩ : Fin E.order).rev = ⟨0, hr⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      rwa [hrev]
    · rw [hrec n hn, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only
      rw [Fin.revPerm_apply]
      congr 2
      rw [Fin.val_rev]
      omega
  · rintro ⟨r, hr, c, N, hcr, hrec⟩
    refine ⟨⟨r, fun i ↦ c i.rev⟩, hr, N, ?_, fun n hn ↦ ?_⟩
    · dsimp only
      have hrev : (⟨0, hr⟩ : Fin r).rev = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
        ext
        simp only [Fin.val_rev]
        omega
      rwa [hrev]
    · dsimp only
      rw [hrec n hn, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.revPerm_apply]
      congr 2
      rw [Fin.val_rev]
      have := i.isLt
      omega

/-- The `N`-shifted sequence `n ↦ u (n + N)` solves `E` if and only if `u` satisfies the
recurrence relation of `E` for all `n ≥ N`. -/
theorem isSolution_shift_iff {E : LinearRecurrence R} {u : ℕ → R} {N : ℕ} :
    E.IsSolution (fun n ↦ u (n + N)) ↔
      ∀ n ≥ N, u (n + E.order) = ∑ i : Fin E.order, E.coeffs i * u (n + i) := by
  constructor
  · intro hsol n hn
    have h := hsol (n - N)
    dsimp only at h
    have hnE : n - N + E.order + N = n + E.order := by omega
    rw [hnE] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hni : n - N + (i : ℕ) + N = n + i := by omega
    rw [hni]
  · intro hrec m
    dsimp only
    have hmE : m + E.order + N = (m + N) + E.order := by omega
    rw [hmE, hrec (m + N) (Nat.le_add_left N m)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmi : m + (i : ℕ) + N = (m + N) + i := by omega
    rw [hmi]

/-- Every sequence that is linearly recurrent from the start is eventually linearly recurrent
(with threshold `N = 0`). -/
theorem IsRecurrentFromStart.isEventuallyRecurrent {u : ℕ → R} (hu : IsRecurrentFromStart u) :
    IsEventuallyRecurrent u := by
  obtain ⟨E, hr, hc0, hsol⟩ := hu
  exact ⟨E, hr, 0, hc0, fun n _ ↦ hsol n⟩

/-- Every sequence that is linearly recurrent from the start is C-finite. -/
theorem IsRecurrentFromStart.isCFinite {u : ℕ → R} (hu : IsRecurrentFromStart u) :
    IsCFinite u := by
  obtain ⟨E, _, _, hsol⟩ := hu
  exact hsol.isCFinite

/-- A sequence `u : ℕ → R` is eventually linearly recurrent if and only if some forward shift
`n ↦ u (n + N)` is linearly recurrent from the start. -/
theorem isEventuallyRecurrent_iff_shift (u : ℕ → R) :
    IsEventuallyRecurrent u ↔ ∃ N : ℕ, IsRecurrentFromStart (fun n ↦ u (n + N)) := by
  rw [isEventuallyRecurrent_iff]
  constructor
  · rintro ⟨E, hr, N, hc0, hrec⟩
    exact ⟨N, E, hr, hc0, isSolution_shift_iff.mpr hrec⟩
  · rintro ⟨N, E, hr, hc0, hsol⟩
    exact ⟨E, hr, N, hc0, isSolution_shift_iff.mp hsol⟩

/-- Shifting a sequence that is linearly recurrent from the start preserves
`IsRecurrentFromStart`. -/
theorem IsRecurrentFromStart.shift {u : ℕ → R} (hu : IsRecurrentFromStart u) (k : ℕ) :
    IsRecurrentFromStart (fun n ↦ u (n + k)) := by
  obtain ⟨E, hr, hc0, hsol⟩ := hu
  exact ⟨E, hr, hc0, hsol.shift k⟩

/-- Shifting an eventually linearly recurrent sequence preserves `IsEventuallyRecurrent`. -/
theorem IsEventuallyRecurrent.shift {u : ℕ → R} (hu : IsEventuallyRecurrent u) (k : ℕ) :
    IsEventuallyRecurrent (fun n ↦ u (n + k)) := by
  rw [isEventuallyRecurrent_iff_shift] at hu ⊢
  obtain ⟨N, hN⟩ := hu
  refine ⟨N, ?_⟩
  have heq : (fun n ↦ u (n + k + N)) = (fun n ↦ u (n + N + k)) := by
    ext n
    exact congrArg u (by omega)
  rw [← heq]
  exact hN.shift k

/-- If `u` and `v` agree from `N₀` onward and `u` is eventually linearly recurrent, then `v` is
eventually linearly recurrent. -/
theorem IsEventuallyRecurrent.congr_of_forall_ge {u v : ℕ → R} {N₀ : ℕ}
    (huv : ∀ n ≥ N₀, u n = v n) (hu : IsEventuallyRecurrent u) :
    IsEventuallyRecurrent v := by
  obtain ⟨E, hr, N, hc0, hrec⟩ := hu
  refine ⟨E, hr, max N N₀, hc0, fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N N₀).trans hn
  have hnN₀ : N₀ ≤ n := (le_max_right N N₀).trans hn
  rw [← huv (n + E.order) (hnN₀.trans (Nat.le_add_right n E.order)), hrec n hnN]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [huv (n + i) (hnN₀.trans (Nat.le_add_right n i))]

/-- Two sequences that agree from some index `N₀` onward have equivalent
`IsEventuallyRecurrent` predicates. -/
theorem isEventuallyRecurrent_congr_of_forall_ge {u v : ℕ → R} {N₀ : ℕ}
    (huv : ∀ n ≥ N₀, u n = v n) :
    IsEventuallyRecurrent u ↔ IsEventuallyRecurrent v :=
  ⟨fun hu ↦ hu.congr_of_forall_ge huv,
    fun hv ↦ hv.congr_of_forall_ge fun n hn ↦ (huv n hn).symm⟩

/-- Eventual linear recurrence is invariant under finite modifications (`u =ᶠ[Filter.atTop] v`). -/
theorem isEventuallyRecurrent_congr {u v : ℕ → R} (huv : ∀ᶠ n in Filter.atTop, u n = v n) :
    IsEventuallyRecurrent u ↔ IsEventuallyRecurrent v := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp huv
  exact isEventuallyRecurrent_congr_of_forall_ge hN₀

/-- Modifying the initial value `u 0` does not affect `IsEventuallyRecurrent`. -/
@[simp]
theorem isEventuallyRecurrent_update_zero (u : ℕ → R) (c : R) :
    IsEventuallyRecurrent (Function.update u 0 c) ↔ IsEventuallyRecurrent u :=
  isEventuallyRecurrent_congr_of_forall_ge (N₀ := 1) fun _ hn ↦
    Function.update_of_ne (by omega) c u

section Nontrivial

variable [Nontrivial R]

/-- Over a nontrivial commutative semiring, every constant sequence is linearly recurrent from the
start (via the order-`1` recurrence `u (n + 1) = 1 * u n`). -/
theorem IsRecurrentFromStart.const (c : R) : IsRecurrentFromStart (fun _ : ℕ ↦ c) :=
  ⟨⟨1, ![1]⟩, le_rfl, by simp, fun _ ↦ by simp⟩

/-- Over a nontrivial commutative semiring, the zero sequence is linearly recurrent from the
start. -/
theorem IsRecurrentFromStart.zero : IsRecurrentFromStart (0 : ℕ → R) :=
  IsRecurrentFromStart.const 0

/-- Over a nontrivial commutative semiring, the constant-one sequence is linearly recurrent from
the start. -/
theorem IsRecurrentFromStart.one : IsRecurrentFromStart (1 : ℕ → R) :=
  IsRecurrentFromStart.const 1

/-- Over a nontrivial commutative semiring, every constant sequence is eventually linearly
recurrent. -/
theorem IsEventuallyRecurrent.const (c : R) : IsEventuallyRecurrent (fun _ : ℕ ↦ c) :=
  (IsRecurrentFromStart.const c).isEventuallyRecurrent

/-- Over a nontrivial commutative semiring, the zero sequence is eventually linearly recurrent. -/
theorem IsEventuallyRecurrent.zero : IsEventuallyRecurrent (0 : ℕ → R) :=
  IsRecurrentFromStart.zero.isEventuallyRecurrent

/-- Over a nontrivial commutative semiring, the constant-one sequence is eventually linearly
recurrent. -/
theorem IsEventuallyRecurrent.one : IsEventuallyRecurrent (1 : ℕ → R) :=
  IsRecurrentFromStart.one.isEventuallyRecurrent

/-- Over a nontrivial commutative semiring, every finitely supported sequence is eventually
linearly recurrent. -/
theorem IsEventuallyRecurrent.of_support_finite {u : ℕ → R} (hu : (Function.support u).Finite) :
    IsEventuallyRecurrent u := by
  let N₀ : ℕ := hu.toFinset.sup id + 1
  refine (isEventuallyRecurrent_congr_of_forall_ge (v := 0) (N₀ := N₀) fun n hn ↦ ?_).mpr
    IsEventuallyRecurrent.zero
  by_contra hne
  have hmem : n ∈ hu.toFinset := hu.mem_toFinset.mpr hne
  have hle : n ≤ hu.toFinset.sup id := Finset.le_sup (f := id) hmem
  omega

end Nontrivial

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R] [Nontrivial R]

/-- Over a nontrivial commutative ring, every `p`-periodic sequence with positive period `0 < p` is
linearly recurrent from the start (annihilated by `X ^ p - 1`). -/
theorem IsRecurrentFromStart.of_periodic {p : ℕ} (hp : 0 < p) {u : ℕ → R}
    (hu : Function.Periodic u p) :
    IsRecurrentFromStart u := by
  have hdeg : (Polynomial.X ^ p - 1 : R[X]).natDegree = p := by
    simpa using natDegree_X_pow_sub_C (n := p) (a := (1 : R))
  have hr : 1 ≤ (ofMonic (Polynomial.X ^ p - 1 : R[X])).order := by
    rw [ofMonic_order, hdeg]
    exact hp
  refine ⟨ofMonic (Polynomial.X ^ p - 1 : R[X]), hr, ?_, (isSolution_periodic_iff hp).mpr hu⟩
  rw [ofMonic_coeffs]
  simp only [coeff_sub, coeff_X_pow, coeff_one, ite_eq_right hp.ne, zero_sub, neg_neg]
  exact one_ne_zero (α := R)

/-- Over a nontrivial commutative ring, every `p`-periodic sequence with positive period `0 < p` is
eventually linearly recurrent. -/
theorem IsEventuallyRecurrent.of_periodic {p : ℕ} (hp : 0 < p) {u : ℕ → R}
    (hu : Function.Periodic u p) :
    IsEventuallyRecurrent u :=
  (IsRecurrentFromStart.of_periodic hp hu).isEventuallyRecurrent

end CommRing

section Field

variable {K : Type*} [Field K]

/-- Over a field `K`, a sequence `u : ℕ → K` is eventually linearly recurrent (with positive order
and nonzero trailing coefficient) if and only if it is C-finite. -/
@[simp, grind =]
theorem isEventuallyRecurrent_iff_isCFinite {u : ℕ → K} :
    IsEventuallyRecurrent u ↔ IsCFinite u := by
  constructor
  · intro hu
    obtain ⟨N, E, _, _, hsol⟩ := (isEventuallyRecurrent_iff_shift u).mp hu
    let P : K[X] := Polynomial.X ^ N * E.charPoly
    have hP_monic : P.Monic := (monic_X_pow N).mul E.charPoly_monic
    have hchar : (ofMonic P).charPoly = Polynomial.X ^ N * E.charPoly := charPoly_ofMonic hP_monic
    have hsol' : (ofMonic E.charPoly).IsSolution (fun n ↦ u (n + N)) := by
      rwa [ofMonic_charPoly E]
    exact ((isSolution_iff_shift_of_charPoly_eq_X_pow_mul E.charPoly_monic hchar).mpr
      hsol').isCFinite
  · intro hu
    obtain ⟨E', hE'⟩ := (isCFinite_iff u).mp hu
    have hne : E'.charPoly ≠ 0 := E'.charPoly_monic.ne_zero
    set k := E'.charPoly.rootMultiplicity 0
    obtain ⟨Q, hchar, hndvd⟩ := E'.charPoly.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hne 0
    simp only [map_zero, sub_zero] at hchar hndvd
    have hQ_monic : Q.Monic := (monic_X_pow k).of_mul_monic_left (hchar ▸ E'.charPoly_monic)
    have hQ0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hndvd (X_dvd_iff.mpr h0)
    have hshift : (ofMonic Q).IsSolution (fun n ↦ u (n + k)) :=
      (isSolution_iff_shift_of_charPoly_eq_X_pow_mul hQ_monic hchar).mp hE'
    rcases Nat.eq_zero_or_pos Q.natDegree with hdeg0 | hdeg_pos
    · have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hdeg0
      rw [hQ1] at hshift
      refine (isEventuallyRecurrent_congr_of_forall_ge (v := 0) (N₀ := k) fun n hn ↦ ?_).mpr
        IsEventuallyRecurrent.zero
      have h := hshift (n - k)
      have hord : (ofMonic (1 : K[X])).order = 0 := by simp
      have : IsEmpty (Fin (ofMonic (1 : K[X])).order) := hord ▸ inferInstance
      change u (n - k + (ofMonic (1 : K[X])).order + k) = _ at h
      simp only [Finset.univ_eq_empty, Finset.sum_empty, hord, add_zero,
        Nat.sub_add_cancel hn] at h
      exact h
    · refine (isEventuallyRecurrent_iff_shift u).mpr ⟨k, ofMonic Q, ?_, ?_, hshift⟩
      · rwa [ofMonic_order]
      · rw [ofMonic_coeffs, neg_ne_zero]
        exact hQ0

/-- Over a field, the pointwise sum of two eventually linearly recurrent sequences is eventually
linearly recurrent. -/
theorem IsEventuallyRecurrent.add {u v : ℕ → K} (hu : IsEventuallyRecurrent u)
    (hv : IsEventuallyRecurrent v) :
    IsEventuallyRecurrent (u + v) := by
  rw [isEventuallyRecurrent_iff_isCFinite] at hu hv ⊢
  exact hu.add hv

/-- Over a field, the pointwise difference of two eventually linearly recurrent sequences is
eventually linearly recurrent. -/
theorem IsEventuallyRecurrent.sub {u v : ℕ → K} (hu : IsEventuallyRecurrent u)
    (hv : IsEventuallyRecurrent v) :
    IsEventuallyRecurrent (u - v) := by
  rw [isEventuallyRecurrent_iff_isCFinite] at hu hv ⊢
  exact hu.sub hv

/-- Over a field, the negation of an eventually linearly recurrent sequence is eventually linearly
recurrent. -/
theorem IsEventuallyRecurrent.neg {u : ℕ → K} (hu : IsEventuallyRecurrent u) :
    IsEventuallyRecurrent (-u) := by
  rw [isEventuallyRecurrent_iff_isCFinite] at hu ⊢
  exact hu.neg

/-- Over a field, any scalar multiple of an eventually linearly recurrent sequence is eventually
linearly recurrent. -/
theorem IsEventuallyRecurrent.smul (c : K) {u : ℕ → K} (hu : IsEventuallyRecurrent u) :
    IsEventuallyRecurrent (c • u) := by
  rw [isEventuallyRecurrent_iff_isCFinite] at hu ⊢
  exact hu.smul c

/-- Over a field, the Hadamard product of two eventually linearly recurrent sequences is eventually
linearly recurrent. -/
theorem IsEventuallyRecurrent.mul {u v : ℕ → K} (hu : IsEventuallyRecurrent u)
    (hv : IsEventuallyRecurrent v) :
    IsEventuallyRecurrent (u * v) := by
  rw [isEventuallyRecurrent_iff_isCFinite] at hu hv ⊢
  exact hu.mul hv

/-! ### 2. Backward-solving decompositions -/

private lemma backward_step {E : LinearRecurrence K} (hr : 1 ≤ E.order)
    (hc : E.coeffs ⟨0, hr⟩ ≠ 0) {w : ℕ → K} {M : ℕ}
    (hw : ∀ n ≥ M + 1, w (n + E.order) = ∑ i : Fin E.order, E.coeffs i * w (n + i)) :
    ∃ w' : ℕ → K, (∀ k ≥ M + 1, w' k = w k) ∧
      ∀ n ≥ M, w' (n + E.order) = ∑ i : Fin E.order, E.coeffs i * w' (n + i) := by
  classical
  let i₀ : Fin E.order := ⟨0, hr⟩
  let val : K := (E.coeffs i₀)⁻¹ *
    (w (M + E.order) - ∑ i ∈ Finset.univ.erase i₀, E.coeffs i * w (M + i))
  let w' : ℕ → K := Function.update w M val
  refine ⟨w', fun k hk ↦ Function.update_of_ne (by omega) val w, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hgt
  · have hlhs : w' (M + E.order) = w (M + E.order) :=
      Function.update_of_ne (by omega) val w
    have herase : ∑ i ∈ Finset.univ.erase i₀, E.coeffs i * w' (M + i) =
        ∑ i ∈ Finset.univ.erase i₀, E.coeffs i * w (M + i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_ne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
      dsimp only [w']
      rw [Function.update_of_ne (by omega) val w]
    rw [hlhs, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), herase]
    have hi₀ : w' (M + (i₀ : ℕ)) = val := by
      change Function.update w M val (M + 0) = val
      rw [add_zero, Function.update_self]
    rw [hi₀, show E.coeffs i₀ * val =
      w (M + E.order) - ∑ i ∈ Finset.univ.erase i₀, E.coeffs i * w (M + i) from
      mul_inv_cancel_left₀ hc _]
    ring
  · have hM1 : M + 1 ≤ n := hgt
    dsimp only [w']
    rw [Function.update_of_ne (by omega) val w, hw n hM1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.update_of_ne (by omega) val w]

/-- **Backward solving of an eventual linear recurrence.** If `u : ℕ → K` over a field `K`
satisfies a positive-order linear recurrence `E` with `E.coeffs ⟨0, hr⟩ ≠ 0` for all `n ≥ N`, then
`u` decomposes as `u = v + f` where `v` solves `E` from `n = 0` onward and `f` vanishes for all
`n ≥ N` (hence has finite support). -/
theorem exists_isSolution_add_eq_zero_of_ge {E : LinearRecurrence K} (hr : 1 ≤ E.order)
    (hc : E.coeffs ⟨0, hr⟩ ≠ 0) {u : ℕ → K} {N : ℕ}
    (hu : ∀ n ≥ N, u (n + E.order) = ∑ i : Fin E.order, E.coeffs i * u (n + i)) :
    ∃ v f : ℕ → K, u = v + f ∧ (∀ n ≥ N, f n = 0) ∧ (Function.support f).Finite ∧
      E.IsSolution v := by
  have hex : ∃ v : ℕ → K, (∀ k ≥ N, v k = u k) ∧ E.IsSolution v := by
    induction N generalizing u with
    | zero =>
      exact ⟨u, fun _ _ ↦ rfl, fun n ↦ hu n (Nat.zero_le n)⟩
    | succ M ih =>
      obtain ⟨w', hw'_eq, hw'_rec⟩ := backward_step hr hc hu
      obtain ⟨v, hv_eq, hv_sol⟩ := ih hw'_rec
      exact ⟨v, fun k hk ↦ (hv_eq k (by omega)).trans (hw'_eq k hk), hv_sol⟩
  obtain ⟨v, hv_eq, hv_sol⟩ := hex
  refine ⟨v, u - v, (add_sub_cancel v u).symm, fun n hn ↦ ?_, ?_, hv_sol⟩
  · simp [hv_eq n hn]
  · refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    exact hn (by simp [hv_eq n (Nat.le_of_not_lt hge)])

/-- Every eventually linearly recurrent sequence `u : ℕ → K` over a field `K` decomposes as
`u = v + f` where `f` is finitely supported and `v` is linearly recurrent from the start. -/
theorem IsEventuallyRecurrent.exists_eq_add_support_finite {u : ℕ → K}
    (hu : IsEventuallyRecurrent u) :
    ∃ v f : ℕ → K, u = v + f ∧ (Function.support f).Finite ∧ IsRecurrentFromStart v := by
  obtain ⟨E, hr, N, hc, hrec⟩ := (isEventuallyRecurrent_iff u).mp hu
  obtain ⟨v, f, huv, -, hfin, hv_sol⟩ := exists_isSolution_add_eq_zero_of_ge hr hc hrec
  exact ⟨v, f, huv, hfin, E, hr, hc, hv_sol⟩

/-- Every eventually linearly recurrent complex sequence `u : ℕ → ℂ` decomposes as `u = v + f`
where `f` is finitely supported and `v` is linearly recurrent from the start. -/
theorem IsEventuallyRecurrent.exists_eq_add_support_finite_complex {u : ℕ → ℂ}
    (hu : IsEventuallyRecurrent u) :
    ∃ v f : ℕ → ℂ, u = v + f ∧ (Function.support f).Finite ∧ IsRecurrentFromStart v :=
  hu.exists_eq_add_support_finite

/-- One-indexed backward-solving decomposition: every eventually linearly recurrent sequence
`u : ℕ → K` over a field `K` decomposes as `u = v + f` with `v 0 = 0`, `f` finitely supported,
and `v` satisfying a positive-order linear recurrence with nonzero trailing coefficient for all
`n ≥ 1`. -/
theorem IsEventuallyRecurrent.exists_eq_add_zero_at_zero_of_ge_one {u : ℕ → K}
    (hu : IsEventuallyRecurrent u) :
    ∃ (v f : ℕ → K) (E : LinearRecurrence K) (hr : 1 ≤ E.order),
      u = v + f ∧ v 0 = 0 ∧ (Function.support f).Finite ∧ E.coeffs ⟨0, hr⟩ ≠ 0 ∧
        ∀ n ≥ 1, v (n + E.order) = ∑ i : Fin E.order, E.coeffs i * v (n + i) := by
  classical
  obtain ⟨E, hr, N, hc, hrec⟩ := (isEventuallyRecurrent_iff u).mp hu
  obtain ⟨v', f', huv', -, hfin', hv'_sol⟩ := exists_isSolution_add_eq_zero_of_ge hr hc hrec
  let v : ℕ → K := Function.update v' 0 0
  let f : ℕ → K := u - v
  refine ⟨v, f, E, hr, (add_sub_cancel v u).symm, Function.update_self 0 0 v', ?_, hc,
    fun n hn ↦ ?_⟩
  · refine (hfin'.union (Set.finite_singleton 0)).subset fun k hk ↦ ?_
    by_cases hk0 : k = 0
    · exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr hk0)
    · refine Set.mem_union_left _ ?_
      have hvk : v k = v' k := Function.update_of_ne hk0 0 v'
      have hfk : f k = f' k := by
        change u k - v k = f' k
        rw [hvk, huv', Pi.add_apply, add_sub_cancel_left]
      rwa [Function.mem_support, ← hfk]
  · dsimp only [v]
    rw [Function.update_of_ne (by omega) 0 v', hv'_sol n]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Function.update_of_ne (by omega) 0 v']

end Field

end Papers.arxiv_2604_25151

end
