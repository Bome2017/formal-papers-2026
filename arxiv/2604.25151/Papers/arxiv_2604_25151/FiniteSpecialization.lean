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

public import PaperLib.Algebra.LinearRecurrence.AffineStep
public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.Away.Basic

import PaperLib.Algebra.LinearRecurrence.Basic
import PaperLib.Algebra.LinearRecurrence.Companion
import PaperLib.RingTheory.Spectrum.Maximal
import Mathlib.RingTheory.Ideal.Int
import TauCeti.RingTheory.Jacobson.FiniteType

/-!
# Finite Specialization and Periodicity of Linear Recurrences over Finite Fields

This module formalizes Section 4 (*Finite specialization and periodicity over finite fields*) of
Igor Rivin, *Zero coefficients of rational power series and rational Lambert series*
(`arXiv:2604.25151`).

Given a finitely generated integral domain `A` over `ℤ` and a nonzero element `s : A`, the
localization `Localization.Away s` is a nontrivial finite-type `ℤ`-algebra, so the quotient by any
maximal ideal `𝔪` is a finite field admitting a ring homomorphism `Localization.Away s →+* k`
(and hence a homomorphism `φ : A →+* k` with `φ s ≠ 0`). Over any finite field `k`, homogeneous
linear recurrences with nonzero trailing coefficient produce purely periodic sequences, whereas
arbitrary homogeneous linear recurrences holding from some index onward produce eventually periodic
sequences.

## Main declarations

* `Papers.«arxiv-2604.25151».exists_ringHom_away_finite_field`,
  `Papers.«arxiv-2604.25151».exists_ringHom_finite_field_map_ne_zero`: finite-field specialization
  of `Localization.Away s` and nonzero-image reduction `φ : A →+* k` (`φ s ≠ 0`) for any finitely
  generated integral domain `A` over `ℤ` and `s ≠ 0`.
* `Papers.«arxiv-2604.25151».exists_ringHom_away_complex_finite_field`,
  `Papers.«arxiv-2604.25151».exists_ringHom_complex_finite_field_map_ne_zero`,
  `Papers.«arxiv-2604.25151».exists_ringHom_adjoin_I_away_finite_field`: specialization to finitely
  generated `ℤ`-subalgebras `A : Subalgebra ℤ ℂ` and concrete non-vacuity witness on `ℤ[i] ⊂ ℂ`.
* `Papers.«arxiv-2604.25151».exists_pos_periodic_of_isSolution_coeffs_zero_ne_zero`,
  `Papers.«arxiv-2604.25151».exists_pos_periodic_of_isSolution_finite`,
  `Papers.«arxiv-2604.25151».exists_pos_periodic_of_rev_recurrence`,
  `Papers.«arxiv-2604.25151».exists_pos_periodic_from_one_of_recurrence`,
  `Papers.«arxiv-2604.25151».exists_pos_periodic_from_one_of_rev_recurrence`: pure periodicity
  over finite fields for recurrences with nonzero trailing coefficient (`0`-indexed and `1`-indexed,
  in both forward-lag and reversed-lag coefficient conventions).
* `Papers.«arxiv-2604.25151».exists_pos_eventually_periodic_of_recurrence`,
  `Papers.«arxiv-2604.25151».exists_pos_eventually_periodic_of_rev_recurrence`: eventual
  periodicity over finite fields for arbitrary constant-coefficient linear recurrences holding from
  `N` onward.
* `Papers.«arxiv-2604.25151».isLeastPosPeriod_mkSol_zmod_two`,
  `Papers.«arxiv-2604.25151».exists_eventually_periodic_not_periodic_zmod_two`: concrete witnesses
  over `ZMod 2` (exact least positive period `3` for `u_{n+2} = u_{n+1} + u_n`, and sharpness of
  the nonzero trailing-coefficient condition).

## Source correspondence

* `\label{lem:finite-specialization}`: `exists_ringHom_away_finite_field`,
  `exists_ringHom_finite_field_map_ne_zero`, `exists_ringHom_away_complex_finite_field`,
  `exists_ringHom_complex_finite_field_map_ne_zero`
* `\label{lem:periodicity-finite-field}`:
  `exists_pos_periodic_of_isSolution_coeffs_zero_ne_zero`,
  `exists_pos_periodic_of_isSolution_finite`, `exists_pos_periodic_of_rev_recurrence`,
  `exists_pos_periodic_from_one_of_recurrence`, `exists_pos_periodic_from_one_of_rev_recurrence`,
  `exists_pos_eventually_periodic_of_recurrence`,
  `exists_pos_eventually_periodic_of_rev_recurrence`
-/

public section

namespace Papers.arxiv_2604_25151

open Finset LinearRecurrence Polynomial

universe u

/-! ### 1. Finite Specialization of Finitely Generated `ℤ`-Domains -/

section FiniteSpecializationHelpers

private lemma finite_zmod_quotient_of_isMaximal (𝔪 : Ideal ℤ) [h𝔪 : 𝔪.IsMaximal] :
    Finite (ℤ ⧸ 𝔪) := by
  have hne : 𝔪 ≠ ⊥ :=
    fun h ↦ Int.not_isField (Ring.isField_iff_maximal_bot.mpr (h ▸ h𝔪))
  obtain ⟨x, hx𝔪, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have : NeZero x.natAbs := ⟨Int.natAbs_ne_zero.mpr hx0⟩
  have : Finite (ℤ ⧸ Ideal.span {x}) :=
    Finite.of_equiv _ (Int.quotientSpanEquivZMod x).symm.toEquiv
  exact Finite.of_surjective
    (Ideal.quotientMap 𝔪 (.id ℤ) ((Ideal.span_singleton_le_iff_mem 𝔪).mpr hx𝔪))
    (Ideal.quotientMap_surjective Function.surjective_id)

private lemma finite_quotient_maximal_of_finiteType {R : Type*} [CommRing R] [IsJacobsonRing R]
    (hfin : ∀ (𝔭 : Ideal R) [𝔭.IsMaximal], Finite (R ⧸ 𝔭))
    {B : Type u} [CommRing B] [Algebra R B] [Algebra.FiniteType R B]
    (𝔪 : Ideal B) [𝔪.IsMaximal] :
    Finite (B ⧸ 𝔪) := by
  let 𝔭 : Ideal R := 𝔪.under R
  have : 𝔭.IsMaximal := Ideal.isMaximal_under_of_finiteType R 𝔪
  have : Finite (R ⧸ 𝔭) := hfin 𝔭
  let _ : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite R (B ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing R (B ⧸ 𝔪)
  let φ : R ⧸ 𝔭 →+* B ⧸ 𝔪 := Ideal.Quotient.lift 𝔭 (algebraMap R (B ⧸ 𝔪)) fun z hz ↦ by
    rw [IsScalarTower.algebraMap_apply R B (B ⧸ 𝔪), Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hz
  let _ : Algebra (R ⧸ 𝔭) (B ⧸ 𝔪) := φ.toAlgebra
  have : IsScalarTower R (R ⧸ 𝔭) (B ⧸ 𝔪) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (R ⧸ 𝔭) (B ⧸ 𝔪) := .of_restrictScalars_finite R (R ⧸ 𝔭) (B ⧸ 𝔪)
  exact Module.finite_of_finite (R ⧸ 𝔭)

end FiniteSpecializationHelpers

/-- Let `A` be a finitely generated integral domain over `ℤ` and `s : A` be nonzero. Then there
exist a finite field `k` and a ring homomorphism `Localization.Away s →+* k`. -/
theorem exists_ringHom_away_finite_field {A : Type u} [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] {s : A} (hs : s ≠ 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k), Nonempty (Localization.Away s →+* k) := by
  have : Nontrivial (Localization.Away s) := by
    refine ⟨1, 0, fun h10 ↦ ?_⟩
    have heq : algebraMap A (Localization.Away s) 1 = algebraMap A (Localization.Away s) 0 := by
      simpa only [map_one, map_zero] using h10
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq s heq
    simp only [mul_one, mul_zero] at hn
    exact pow_ne_zero n hs hn
  have : Algebra.FiniteType ℤ (Localization.Away s) := by
    classical
    obtain ⟨t, ht⟩ := ‹Algebra.FiniteType ℤ A›.out
    let gens : Finset (Localization.Away s) :=
      insert (IsLocalization.Away.invSelf s) (t.image (algebraMap A (Localization.Away s)))
    have hmap : ∀ a : A, algebraMap A (Localization.Away s) a ∈
        Algebra.adjoin ℤ (gens : Set (Localization.Away s)) := fun a ↦ by
      have ha : a ∈ Algebra.adjoin ℤ (t : Set A) := ht.symm ▸ Algebra.mem_top
      induction ha using Algebra.adjoin_induction with
      | mem x hx =>
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ hx)))
      | algebraMap m => simp
      | add x y _ _ ihx ihy =>
        rw [map_add]
        exact Subalgebra.add_mem _ ihx ihy
      | mul x y _ _ ihx ihy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ ihx ihy
    refine ⟨⟨gens, ?_⟩⟩
    rw [eq_top_iff]
    rintro z -
    obtain ⟨n, a, hna⟩ := IsLocalization.Away.surj s z
    have hz : z = algebraMap A (Localization.Away s) a *
        (IsLocalization.Away.invSelf s) ^ n := by
      calc z = z * (algebraMap A (Localization.Away s) s * IsLocalization.Away.invSelf s) ^ n := by
            rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
        _ = (z * algebraMap A (Localization.Away s) s ^ n) *
            (IsLocalization.Away.invSelf s) ^ n := by ring
        _ = algebraMap A (Localization.Away s) a * (IsLocalization.Away.invSelf s) ^ n := by
            rw [hna]
    rw [hz]
    exact Subalgebra.mul_mem _ (hmap a) (Subalgebra.pow_mem _
      (Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))) n)
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal (Localization.Away s)
  exact ⟨Localization.Away s ⧸ 𝔪, Ideal.Quotient.field 𝔪,
    finite_quotient_maximal_of_finiteType (fun 𝔭 _ ↦ finite_zmod_quotient_of_isMaximal 𝔭) 𝔪,
    ⟨Ideal.Quotient.mk 𝔪⟩⟩

/-- Let `A` be a finitely generated integral domain over `ℤ` and `s : A` be nonzero. Then there
exist a finite field `k` and a ring homomorphism `φ : A →+* k` such that `φ s ≠ 0`. -/
theorem exists_ringHom_finite_field_map_ne_zero {A : Type u} [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] {s : A} (hs : s ≠ 0) :
    ∃ (k : Type u) (_ : Field k) (_ : Finite k) (φ : A →+* k), φ s ≠ 0 := by
  obtain ⟨k, hk, hfin, ⟨ψ⟩⟩ := exists_ringHom_away_finite_field hs
  let _ : Field k := hk
  refine ⟨k, hk, hfin, ψ.comp (algebraMap A (Localization.Away s)), ?_⟩
  exact ((IsLocalization.Away.algebraMap_isUnit s).map ψ).ne_zero

/-- For any finitely generated `ℤ`-subalgebra `A` of `ℂ` and any nonzero `s : A`, there exist a
finite field `k` and a ring homomorphism `Localization.Away s →+* k`. -/
theorem exists_ringHom_away_complex_finite_field (A : Subalgebra ℤ ℂ) [Algebra.FiniteType ℤ A]
    {s : A} (hs : s ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k), Nonempty (Localization.Away s →+* k) :=
  exists_ringHom_away_finite_field hs

/-- For any finitely generated `ℤ`-subalgebra `A` of `ℂ` and any nonzero `s : A`, there exist a
finite field `k` and a ring homomorphism `φ : A →+* k` keeping `φ s ≠ 0`. -/
theorem exists_ringHom_complex_finite_field_map_ne_zero (A : Subalgebra ℤ ℂ)
    [Algebra.FiniteType ℤ A] {s : A} (hs : s ≠ 0) :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (φ : A →+* k), φ s ≠ 0 :=
  exists_ringHom_finite_field_map_ne_zero hs

/-- Concrete non-vacuity witness on the Gaussian integer subalgebra `ℤ[i] ⊂ ℂ`: localizing away
from `1 + i ≠ 0` admits a specialization homomorphism into a finite field keeping `1 + i`
invertible. -/
theorem exists_ringHom_adjoin_I_away_finite_field :
    let A : Subalgebra ℤ ℂ := Algebra.adjoin ℤ ({Complex.I} : Set ℂ)
    let s : A := ⟨1 + Complex.I,
      A.add_mem A.one_mem (Algebra.subset_adjoin (Set.mem_singleton Complex.I))⟩
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (φ : A →+* k),
      φ s ≠ 0 ∧ Nonempty (Localization.Away s →+* k) := by
  intro A s
  have : Algebra.FiniteType ℤ A :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton Complex.I)
  have hs : s ≠ 0 := by
    intro h0
    have hre : (s : ℂ).re = 0 := by rw [h0]; rfl
    have hre1 : (s : ℂ).re = 1 := by simp [s]
    linarith
  obtain ⟨k, hk, hfin, ⟨ψ⟩⟩ := exists_ringHom_away_complex_finite_field A hs
  let _ : Field k := hk
  exact ⟨k, hk, hfin, ψ.comp (algebraMap A (Localization.Away s)),
    ((IsLocalization.Away.algebraMap_isUnit s).map ψ).ne_zero, ⟨ψ⟩⟩

/-! ### 2. Periodicity and Eventual Periodicity over Finite Fields -/

section FiniteFieldPeriodicity

variable {k : Type*} [Field k] [Finite k]

/-- Over a finite field `k`, if every order-`0` lag coefficient of `E : LinearRecurrence k` is
nonzero (vacuously true when `E.order = 0`, and requiring `E.coeffs ⟨0, _⟩ ≠ 0` when
`1 ≤ E.order`), then every solution `u` of `E` is periodic with a positive period. -/
theorem exists_pos_periodic_of_isSolution_coeffs_zero_ne_zero {E : LinearRecurrence k}
    (h0 : ∀ i : Fin E.order, (i : ℕ) = 0 → E.coeffs i ≠ 0) {u : ℕ → k} (hu : E.IsSolution u) :
    ∃ T : ℕ, 0 < T ∧ Function.Periodic u T := by
  rcases E with ⟨_ | r, c⟩
  · refine ⟨1, Nat.zero_lt_one, fun n ↦ ?_⟩
    have hz : ∀ m : ℕ, u m = 0 := fun m ↦ by simpa using hu m
    rw [hz (n + 1), hz n]
  · set E : LinearRecurrence k := ⟨r + 1, c⟩
    have hpos : 0 < E.order := Nat.succ_pos r
    have hc0 : IsUnit (E.charPoly.coeff 0) := by
      rw [E.charPoly_coeff_zero_of_order_pos hpos, isUnit_iff_ne_zero, neg_ne_zero]
      exact h0 ⟨0, hpos⟩ rfl
    have hinj : Function.Injective E.tupleSucc :=
      (E.bijective_tupleSucc_iff.mpr hc0).injective
    let U : ℕ → (Fin E.order → k) := fun m ↦ (E.tupleSucc ^ m) (fun j ↦ u j)
    have hstep : ∀ m : ℕ, (E.tupleSucc ^ m) (fun j ↦ u j) = (⇑E.tupleSucc)^[m] (fun j ↦ u j) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite U
    have hex : ∃ a b : ℕ, a < b ∧ U a = U b := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨i, j, hij, hij_eq⟩
      · exact absurd rfl hij_ne
      · exact ⟨j, i, hji, hij_eq.symm⟩
    obtain ⟨a, b, hab, hab_eq⟩ := hex
    refine ⟨b - a, Nat.sub_pos_of_lt hab, fun n ↦ ?_⟩
    have hUT : U (b - a) = U 0 := by
      apply hinj.iterate a
      dsimp only [U]
      rw [hstep (b - a), ← Function.iterate_add_apply, hstep 0, Function.iterate_zero_apply,
        ← hstep a, Nat.add_sub_of_le hab.le, ← hstep b]
      exact hab_eq.symm
    have hn1 := hu.tupleSucc_pow_apply (n + (b - a)) ⟨0, hpos⟩
    have hn2 := hu.tupleSucc_pow_apply n ⟨0, hpos⟩
    simp only [add_zero] at hn1 hn2
    rw [← hn1, ← hn2]
    have hpow : (E.tupleSucc ^ (n + (b - a))) (fun j ↦ u j) =
        (E.tupleSucc ^ n) (U (b - a)) := by
      rw [pow_add, mul_apply_eq_comp]
    rw [hpow, hUT]
    dsimp only [U]
    rw [pow_zero]
    rfl

/-- Over a finite field `k`, every solution `u` of a positive-order linear recurrence `E` whose
trailing coefficient `E.coeffs ⟨0, hr⟩` is nonzero is periodic with a positive period. -/
theorem exists_pos_periodic_of_isSolution_finite {E : LinearRecurrence k} (hr : 1 ≤ E.order)
    (ha : E.coeffs ⟨0, hr⟩ ≠ 0) {u : ℕ → k} (hu : E.IsSolution u) :
    ∃ T : ℕ, 0 < T ∧ Function.Periodic u T := by
  refine exists_pos_periodic_of_isSolution_coeffs_zero_ne_zero (fun i hi ↦ ?_) hu
  convert ha

/-- Over a finite field `k`, if `u : ℕ → k` satisfies the reversed-index recurrence
`u (n + r) = ∑ j : Fin r, a j * u (n + (r - 1 - j))` for all `n` with `1 ≤ r` and trailing
coefficient `a ⟨r - 1, _⟩ ≠ 0`, then `u` is periodic with a positive period. -/
theorem exists_pos_periodic_of_rev_recurrence {r : ℕ} (hr : 1 ≤ r) {a : Fin r → k}
    (ha : a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≠ 0) {u : ℕ → k}
    (hu : ∀ n : ℕ, u (n + r) = ∑ j : Fin r, a j * u (n + (r - 1 - j))) :
    ∃ T : ℕ, 0 < T ∧ Function.Periodic u T := by
  let E : LinearRecurrence k := ⟨r, fun i ↦ a i.rev⟩
  have ha0 : E.coeffs ⟨0, hr⟩ ≠ 0 := by
    change a (⟨0, hr⟩ : Fin r).rev ≠ 0
    have hrev : (⟨0, hr⟩ : Fin r).rev = ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ := by
      ext
      simp [Fin.rev]
    exact hrev ▸ ha
  have hsol : E.IsSolution u := fun n ↦ by
    rw [hu n]
    refine (Equiv.sum_comp Fin.revPerm (fun j : Fin r ↦ a j * u (n + (r - 1 - j)))).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hidx : r - 1 - (i.rev : ℕ) = i := by
      simp only [Fin.val_rev]
      omega
    change a i.rev * u (n + (r - 1 - (i.rev : ℕ))) = a i.rev * u (n + i)
    rw [hidx]
  exact exists_pos_periodic_of_isSolution_finite hr ha0 hsol

/-- Over a finite field `k`, if `u : ℕ → k` satisfies the `1`-indexed recurrence
`u (n + r) = ∑ i : Fin r, a i * u (n + i)` for all `n ≥ 1` with `1 ≤ r` and `a ⟨0, hr⟩ ≠ 0`, then
there exists `T > 0` such that `u (n + T) = u n` for all `n ≥ 1`. -/
theorem exists_pos_periodic_from_one_of_recurrence {r : ℕ} (hr : 1 ≤ r) {a : Fin r → k}
    (ha : a ⟨0, hr⟩ ≠ 0) {u : ℕ → k}
    (hu : ∀ n ≥ 1, u (n + r) = ∑ i : Fin r, a i * u (n + i)) :
    ∃ T : ℕ, 0 < T ∧ ∀ n ≥ 1, u (n + T) = u n := by
  let E : LinearRecurrence k := ⟨r, a⟩
  have hv : E.IsSolution (fun m ↦ u (m + 1)) := fun m ↦ by
    have hm := hu (m + 1) (Nat.le_add_left 1 m)
    simpa only [Nat.add_right_comm m 1] using hm
  obtain ⟨T, hT, hper⟩ := exists_pos_periodic_of_isSolution_finite hr ha hv
  refine ⟨T, hT, fun n hn ↦ ?_⟩
  simpa only [show n - 1 + T + 1 = n + T by omega, show n - 1 + 1 = n by omega] using hper (n - 1)

/-- Over a finite field `k`, if `u : ℕ → k` satisfies the `1`-indexed reversed-lag recurrence
`u (n + r) = ∑ j : Fin r, a j * u (n + (r - 1 - j))` for all `n ≥ 1` with `1 ≤ r` and trailing
coefficient `a ⟨r - 1, _⟩ ≠ 0`, then there exists `T > 0` such that `u (n + T) = u n` for all
`n ≥ 1`. -/
theorem exists_pos_periodic_from_one_of_rev_recurrence {r : ℕ} (hr : 1 ≤ r) {a : Fin r → k}
    (ha : a ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ ≠ 0) {u : ℕ → k}
    (hu : ∀ n ≥ 1, u (n + r) = ∑ j : Fin r, a j * u (n + (r - 1 - j))) :
    ∃ T : ℕ, 0 < T ∧ ∀ n ≥ 1, u (n + T) = u n := by
  have hv : ∀ m : ℕ, u (m + r + 1) = ∑ j : Fin r, a j * u (m + (r - 1 - j) + 1) := fun m ↦ by
    have hm := hu (m + 1) (Nat.le_add_left 1 m)
    simpa only [Nat.add_right_comm m 1] using hm
  obtain ⟨T, hT, hper⟩ := exists_pos_periodic_of_rev_recurrence hr ha (u := fun m ↦ u (m + 1)) hv
  refine ⟨T, hT, fun n hn ↦ ?_⟩
  simpa only [show n - 1 + T + 1 = n + T by omega, show n - 1 + 1 = n by omega] using hper (n - 1)

/-- Over a finite field `k`, any sequence `w : ℕ → k` satisfying a homogeneous linear recurrence
`w (n + s) = ∑ i : Fin s, d i * w (n + i)` for all `n ≥ N` is eventually periodic. -/
theorem exists_pos_eventually_periodic_of_recurrence {s N : ℕ} {d : Fin s → k} {w : ℕ → k}
    (hw : ∀ n ≥ N, w (n + s) = ∑ i : Fin s, d i * w (n + i)) :
    ∃ T N₀ : ℕ, 0 < T ∧ ∀ n ≥ N₀, w (n + T) = w n := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨1, N, Nat.zero_lt_one, fun n hn ↦ ?_⟩
    have hz : ∀ m ≥ N, w m = 0 := fun m hm ↦ by
      simpa using hw m hm
    rw [hz (n + 1) (by omega), hz n hn]
  · let E : LinearRecurrence k := ⟨s, d⟩
    let W : ℕ → (Fin s → k) := fun m i ↦ w (N + m + i)
    have hstep : ∀ m : ℕ, W (m + 1) = E.tupleSucc (W m) := by
      intro m
      ext i
      by_cases hi : (i : ℕ) + 1 < s
      · rw [E.tupleSucc_apply_of_lt (W m) hi]
        change w (N + (m + 1) + i) = w (N + m + (i + 1))
        exact congrArg w (by omega)
      · rw [E.tupleSucc_apply_of_not_lt (W m) hi]
        have hi_eq : (i : ℕ) + 1 = s := Nat.le_antisymm i.isLt (Nat.not_lt.mp hi)
        have hwm := hw (N + m) (Nat.le_add_right N m)
        change w (N + (m + 1) + i) = ∑ j : Fin s, d j * w (N + m + j)
        rw [← hwm]
        exact congrArg w (by omega)
    have hiter : ∀ m : ℕ, W m = (⇑E.tupleSucc)^[m] (W 0) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [hstep m, ih, Function.iterate_succ_apply']
    obtain ⟨i, j, hij_ne, hij_eq⟩ := Finite.exists_ne_map_eq_of_infinite W
    have hex : ∃ a b : ℕ, a < b ∧ W a = W b := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact ⟨i, j, hij, hij_eq⟩
      · exact absurd rfl hij_ne
      · exact ⟨j, i, hji, hij_eq.symm⟩
    obtain ⟨a, b, hab, hab_eq⟩ := hex
    refine ⟨b - a, N + a, Nat.sub_pos_of_lt hab, fun n hn ↦ ?_⟩
    have hWT : ∀ r : ℕ, W (a + r + (b - a)) = W (a + r) := fun r ↦ by
      rw [hiter (a + r + (b - a)), show a + r + (b - a) = r + b by omega,
        Function.iterate_add_apply, ← hiter b, ← hab_eq, hiter a,
        ← Function.iterate_add_apply, show r + a = a + r by omega, ← hiter (a + r)]
    have heval := congrFun (hWT (n - (N + a))) ⟨0, hs⟩
    dsimp only [W] at heval
    simpa only [show N + (a + (n - (N + a)) + (b - a)) + 0 = n + (b - a) by omega,
      show N + (a + (n - (N + a))) + 0 = n by omega] using heval

/-- Over a finite field `k`, any sequence `w : ℕ → k` satisfying a reversed-index homogeneous
linear recurrence `w (n + s) = ∑ j : Fin s, d j * w (n + (s - 1 - j))` for all `n ≥ N` is
eventually periodic. -/
theorem exists_pos_eventually_periodic_of_rev_recurrence {s N : ℕ} {d : Fin s → k} {w : ℕ → k}
    (hw : ∀ n ≥ N, w (n + s) = ∑ j : Fin s, d j * w (n + (s - 1 - j))) :
    ∃ T N₀ : ℕ, 0 < T ∧ ∀ n ≥ N₀, w (n + T) = w n := by
  refine exists_pos_eventually_periodic_of_recurrence (N := N)
      (d := fun i : Fin s ↦ d i.rev) fun n hn ↦ ?_
  rw [hw n hn]
  refine (Equiv.sum_comp Fin.revPerm (fun j : Fin s ↦ d j * w (n + (s - 1 - j)))).symm.trans ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hidx : s - 1 - (i.rev : ℕ) = i := by
    simp only [Fin.val_rev]
    omega
  change d i.rev * w (n + (s - 1 - (i.rev : ℕ))) = d i.rev * w (n + i)
  rw [hidx]

end FiniteFieldPeriodicity

/-! ### 3. Concrete Non-Vacuity and Sharpness Witnesses over `ZMod 2` -/

/-- Concrete witness over `ZMod 2`: the binary Fibonacci sequence solving `u_{n+2} = u_{n+1} + u_n`
with initial values `u_0 = 0, u_1 = 1` has exact least positive period `3`. -/
theorem isLeastPosPeriod_mkSol_zmod_two :
    Function.IsLeastPosPeriod ((⟨2, ![1, 1]⟩ : LinearRecurrence (ZMod 2)).mkSol ![0, 1]) 3 := by
  set E : LinearRecurrence (ZMod 2) := ⟨2, ![1, 1]⟩
  set u : ℕ → ZMod 2 := E.mkSol ![0, 1]
  have hu : E.IsSolution u := E.is_sol_mkSol ![0, 1]
  have hu0 : u 0 = 0 := E.mkSol_eq_init ![0, 1] 0
  have hu1 : u 1 = 1 := E.mkSol_eq_init ![0, 1] 1
  have hu2 : u 2 = 1 := by
    simpa [E, u, Fin.sum_univ_two, hu0, hu1] using hu 0
  have hu3 : u 3 = 0 := by
    have h1 := hu 1
    simp only [E, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1
    change u 3 = u 1 + u 2 at h1
    rw [h1, hu1, hu2]
    decide
  have hu4 : u 4 = 1 := by
    have h2 := hu 2
    simp only [E, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h2
    change u 4 = u 2 + u 3 at h2
    rw [h2, hu2, hu3, add_zero]
  have hper3 : Function.Periodic u 3 := by
    have heq : (fun n ↦ u (n + 3)) = u := by
      rw [E.eq_iff_eqOn_range_order _ _ (hu.shift 3) hu]
      intro i hi
      simp only [E, Finset.coe_range, Set.mem_Iio] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact hu3.trans hu0.symm
      · exact hu4.trans hu1.symm
    exact congrFun heq
  rw [Function.isLeastPosPeriod_iff_periodic_and_not_proper_dvd (by omega)]
  refine ⟨hper3, fun q hqdvd hqlt hperq ↦ ?_⟩
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqdvd (by omega)
  have hq1 : q = 1 := by
    rcases (by omega : q = 1 ∨ q = 2) with rfl | rfl
    · rfl
    · omega
  subst hq1
  have h01 : u 1 = u 0 := by simpa using hperq 0
  rw [hu1, hu0] at h01
  exact one_ne_zero h01

/-- Sharpness and eventual-periodicity witness over `ZMod 2`: when the trailing coefficient of a
homogeneous linear recurrence vanishes (`w_{n+2} = w_{n+1} + 0 * w_n`), a solution over `ZMod 2`
is eventually periodic without necessarily having any positive pure period. -/
theorem exists_eventually_periodic_not_periodic_zmod_two :
    ∃ w : ℕ → ZMod 2,
      (∀ n : ℕ, w (n + 2) = ∑ i : Fin 2, (![(0 : ZMod 2), 1] : Fin 2 → ZMod 2) i * w (n + i)) ∧
      (∃ T N₀ : ℕ, 0 < T ∧ ∀ n ≥ N₀, w (n + T) = w n) ∧
      ¬ ∃ T : ℕ, 0 < T ∧ Function.Periodic w T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let w : ℕ → ZMod 2 := fun n ↦ if n = 0 then 0 else 1
  have hw : ∀ n : ℕ,
      w (n + 2) = ∑ i : Fin 2, (![(0 : ZMod 2), 1] : Fin 2 → ZMod 2) i * w (n + i) := by
    intro n
    simp [w, Fin.sum_univ_two]
  refine ⟨w, hw, exists_pos_eventually_periodic_of_recurrence (N := 0) (fun n _ ↦ hw n), ?_⟩
  rintro ⟨T, hT, hper⟩
  have h := hper 0
  simp only [w, zero_add, Nat.ne_of_gt hT, ↓reduceIte] at h
  exact one_ne_zero h

end Papers.arxiv_2604_25151

end
