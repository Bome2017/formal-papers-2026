/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Caviglia, Amartya Goswami, "A
   Mayer-Vietoris calculus for regular denominators", arXiv:2608.21102,
   https://arxiv.org/abs/2608.21102. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21102.LocalLength
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.Length

/-!
# Complete Local Bivariate Power Series Example for the Alternating Length Formula

This module formalizes the complete local bivariate formal power series calculation in Section 3
(Example 3.13, illustrating Proposition 3.12 `propformula`) of Caviglia and Goswami, *A
Mayer-Vietoris calculus for regular denominators* (`arXiv:2608.21102`), under standard Lean axioms.

Working over a field `k` in `A = MvPowerSeries (Fin 2) k` (`k⟦x, y⟧`) with coordinate ideals
`I = (x)`, `J = (y)`, maximal ideal `m = (x, y)`, and element `a = x + y`, we establish:
* Noetherianity of `MvPowerSeries (Fin n) R` over any Noetherian commutative ring `R`, and
  identification `IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) = Ideal.span {X 0, X 1}`;
* the intersection `I ⊓ J = Ideal.span {X 0 * X 1}` and the ring isomorphism
  `(A ⧸ ((I ⊓ J) ⊔ Ideal.span {X 0 + X 1})) ≃+* (PowerSeries k ⧸ Ideal.span {PowerSeries.X ^ 2})`,
  confirming that `(I ⊓ J) ⊔ Ideal.span {X 0 + X 1}` is `m`-primary;
* regularity of `X 0 + X 1` modulo `I ⊓ J`, `I`, and `J`, vanishing of multiplication by
  `X 0 + X 1` on `A ⧸ (I ⊔ J)`, the four kernel lengths `0, 0, 0, 1`, the four cokernel lengths
  `2, 1, 1, 1`, and the resulting alternating length identity `0 - 0 - 0 + 1 = 2 - 1 - 1 + 1 = 1`
  instantiating `length_mayerVietoris_alternating_sum`.

## Main declarations

* `Papers.arxiv_2608_21102.isNoetherianRing_mvPowerSeries_fin`: Noetherianity of multivariate
  formal power series in `Fin n` variables over a Noetherian commutative ring.
* `Papers.arxiv_2608_21102.maximalIdeal_mvPowerSeries_fin2_eq`: identification of the maximal
  ideal of `MvPowerSeries (Fin 2) k` with `Ideal.span {X 0, X 1}`.
* `Papers.arxiv_2608_21102.powerSeriesEx_inf_eq`: coordinate intersection
  `Ideal.span {X 0} ⊓ Ideal.span {X 1} = Ideal.span {X 0 * X 1}`.
* `Papers.arxiv_2608_21102.powerSeriesExCokerInfEquiv`: explicit ring isomorphism
  `(MvPowerSeries (Fin 2) k ⧸ ((I ⊓ J) ⊔ Ideal.span {X 0 + X 1})) ≃+*`
  `(PowerSeries k ⧸ Ideal.span {PowerSeries.X ^ 2})`.
* `Papers.arxiv_2608_21102.powerSeriesEx_radical_eq_maximalIdeal`,
  `Papers.arxiv_2608_21102.powerSeriesEx_isPrimary`: `m`-primarity of
  `(I ⊓ J) ⊔ Ideal.span {X 0 + X 1}`.
* `Papers.arxiv_2608_21102.powerSeriesEx_length_ker_inf`,
  `Papers.arxiv_2608_21102.powerSeriesEx_length_ker_span_X0`,
  `Papers.arxiv_2608_21102.powerSeriesEx_length_ker_span_X1`,
  `Papers.arxiv_2608_21102.powerSeriesEx_length_ker_sup`: the four kernel lengths `0, 0, 0, 1`.
* `Papers.arxiv_2608_21102.powerSeriesEx_length_coker_inf`,
  `Papers.arxiv_2608_21102.powerSeriesEx_length_coker_span_X0`,
  `Papers.arxiv_2608_21102.powerSeriesEx_length_coker_span_X1`,
  `Papers.arxiv_2608_21102.powerSeriesEx_length_coker_sup`: the four cokernel lengths
  `2, 1, 1, 1`.
* `Papers.arxiv_2608_21102.powerSeriesEx_mayerVietoris_alternating_sum`,
  `Papers.arxiv_2608_21102.powerSeriesEx_ker_alternating_sum_eq_one`,
  `Papers.arxiv_2608_21102.powerSeriesEx_coker_alternating_sum_eq_one`: instantiation of the
  local alternating sum formula and evaluation of both sides to `1`.

## Source correspondence

* Section 3, Example 3.13 (instantiating Proposition 3.12 `propformula`):
  `isNoetherianRing_mvPowerSeries_fin`, `maximalIdeal_mvPowerSeries_fin2_eq`,
  `powerSeriesEx_inf_eq`, `powerSeriesExCokerInfEquiv`, `powerSeriesEx_radical_eq_maximalIdeal`,
  `powerSeriesEx_isPrimary`, `powerSeriesEx_mem_regDenomSet_span_X0`,
  `powerSeriesEx_mem_regDenomSet_span_X1`, `powerSeriesEx_mem_regDenomSet_inf`,
  `powerSeriesEx_mulModMap_sup_eq_zero`, `powerSeriesEx_length_ker_inf`,
  `powerSeriesEx_length_ker_span_X0`, `powerSeriesEx_length_ker_span_X1`,
  `powerSeriesEx_length_ker_sup`, `powerSeriesEx_length_coker_inf`,
  `powerSeriesEx_length_coker_span_X0`, `powerSeriesEx_length_coker_span_X1`,
  `powerSeriesEx_length_coker_sup`, `powerSeriesEx_mayerVietoris_alternating_sum`,
  `powerSeriesEx_ker_alternating_sum_eq_one`, `powerSeriesEx_coker_alternating_sum_eq_one`.
-/

namespace Papers.arxiv_2608_21102

open MvPowerSeries

section NoetherianMvPowerSeries

public section

/-- Multivariate formal power series in `n` variables over a Noetherian commutative ring form a
Noetherian ring. -/
theorem isNoetherianRing_mvPowerSeries_fin (n : ℕ) (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (MvPowerSeries (Fin n) R) := by
  induction n with
  | zero =>
    exact isNoetherianRing_of_ringEquiv R (MvPowerSeries.isEmptyEquiv (Fin 0) R).symm.toRingEquiv
  | succ n ih =>
    have hprev : IsNoetherianRing (MvPowerSeries (Fin n) R) := ih
    exact isNoetherianRing_of_ringEquiv (PowerSeries (MvPowerSeries (Fin n) R))
      (MvPowerSeries.finSuccEquiv R n).symm.toRingEquiv

end

end NoetherianMvPowerSeries

section BivariatePowerSeriesExample

public section

variable {k : Type*} [Field k]

private noncomputable abbrev e0 : Fin 2 →₀ ℕ := Finsupp.single 0 1
private noncomputable abbrev e1 : Fin 2 →₀ ℕ := Finsupp.single 1 1

private lemma tsub_add_cancel_of_le_finsupp {σ : Type*} {d m : σ →₀ ℕ} (h : d ≤ m) :
    m - d + d = m := by
  ext i
  exact Nat.sub_add_cancel (h i)

private lemma fin2_finsupp_ext_iff (m n : Fin 2 →₀ ℕ) :
    m = n ↔ m 0 = n 0 ∧ m 1 = n 1 := by
  rw [DFunLike.ext_iff, Fin.forall_fin_two]

private lemma fin2_finsupp_le_iff (m n : Fin 2 →₀ ℕ) :
    m ≤ n ↔ m 0 ≤ n 0 ∧ m 1 ≤ n 1 := by
  rw [Finsupp.le_def, Fin.forall_fin_two]

private lemma mem_span_monomial_one_iff {σ R : Type*} [CommRing R] (d : σ →₀ ℕ)
    (f : MvPowerSeries σ R) :
    f ∈ Ideal.span {monomial d (1 : R)} ↔ ∀ m : σ →₀ ℕ, ¬ d ≤ m → coeff m f = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨g, rfl⟩ m hm
    rw [coeff_monomial_mul]
    simp only [hm, ↓reduceIte]
  · intro hf
    let g : MvPowerSeries σ R := fun n ↦ coeff (n + d) f
    have hg : ∀ n, coeff n g = coeff (n + d) f := fun _ ↦ rfl
    refine ⟨g, MvPowerSeries.ext fun m ↦ ?_⟩
    rw [coeff_monomial_mul]
    by_cases hm : d ≤ m
    · simp only [hm, ↓reduceIte, one_mul, hg, tsub_add_cancel_of_le_finsupp hm]
    · simp only [hm, ↓reduceIte, hf m hm]

private lemma mem_span_X_iff_coeff {σ R : Type*} [CommRing R] (i : σ) (f : MvPowerSeries σ R) :
    f ∈ Ideal.span {(X i : MvPowerSeries σ R)} ↔ ∀ m : σ →₀ ℕ, m i = 0 → coeff m f = 0 := by
  rw [X_def, mem_span_monomial_one_iff]
  refine ⟨fun h m hm ↦ h m (by rw [Finsupp.single_le_iff]; omega),
    fun h m hm ↦ h m (by rw [Finsupp.single_le_iff] at hm; omega)⟩

private lemma X0_mul_X1_eq_monomial {R : Type*} [CommRing R] :
    (X 0 * X 1 : MvPowerSeries (Fin 2) R) = monomial (e0 + e1) 1 := by
  rw [X_def, X_def, monomial_mul_monomial, mul_one]

private lemma mem_span_X0_mul_X1_iff {R : Type*} [CommRing R] (f : MvPowerSeries (Fin 2) R) :
    f ∈ Ideal.span {(X 0 * X 1 : MvPowerSeries (Fin 2) R)} ↔
      ∀ m : Fin 2 →₀ ℕ, m 0 = 0 ∨ m 1 = 0 → coeff m f = 0 := by
  rw [X0_mul_X1_eq_monomial, mem_span_monomial_one_iff]
  have hle : ∀ m : Fin 2 →₀ ℕ, e0 + e1 ≤ m ↔ 1 ≤ m 0 ∧ 1 ≤ m 1 := by
    intro m
    rw [fin2_finsupp_le_iff]
    simp [e0, e1]
  refine ⟨fun h m hm ↦ h m (by rw [hle]; omega), fun h m hm ↦ h m (by rw [hle] at hm; omega)⟩

private lemma mem_maximalIdeal_fin2_iff (f : MvPowerSeries (Fin 2) k) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) ↔ coeff 0 f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    isUnit_iff_ne_zero, not_not, ← coeff_zero_eq_constantCoeff_apply]

private lemma eq_X0_mul_add_X1_mul_of_coeff_zero (f : MvPowerSeries (Fin 2) k)
    (hf : coeff 0 f = 0) :
    ∃ f₀ f₁ : MvPowerSeries (Fin 2) k,
      coeff 0 f₀ = coeff e0 f ∧ coeff 0 f₁ = coeff e1 f ∧ f = X 0 * f₀ + X 1 * f₁ := by
  let f₀ : MvPowerSeries (Fin 2) k := fun m ↦ coeff (m + e0) f
  let f₁ : MvPowerSeries (Fin 2) k := fun m ↦ if m 0 = 0 then coeff (m + e1) f else 0
  have hf₀ : ∀ n, coeff n f₀ = coeff (n + e0) f := fun _ ↦ rfl
  have hf₁ : ∀ n, coeff n f₁ = if n 0 = 0 then coeff (n + e1) f else 0 := fun _ ↦ rfl
  refine ⟨f₀, f₁, by rw [hf₀, zero_add], by simp [hf₁], MvPowerSeries.ext fun m ↦ ?_⟩
  rw [map_add, X_def, X_def, coeff_monomial_mul, coeff_monomial_mul]
  change coeff m f =
    (if e0 ≤ m then 1 * coeff (m - e0) f₀ else 0) +
      (if e1 ≤ m then 1 * coeff (m - e1) f₁ else 0)
  by_cases hm0 : 1 ≤ m 0
  · have hs0 : e0 ≤ m := Finsupp.single_le_iff.mpr hm0
    simp only [hs0, ↓reduceIte, one_mul, hf₀, tsub_add_cancel_of_le_finsupp hs0]
    by_cases hs1 : e1 ≤ m
    · have hm0' : (m - e1) 0 ≠ 0 := by
        simp only [e1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      simp only [hs1, ↓reduceIte, hf₁, hm0', add_zero]
    · simp only [hs1, ↓reduceIte, add_zero]
  · have hs0 : ¬ e0 ≤ m := by rw [Finsupp.single_le_iff]; omega
    simp only [hs0, ↓reduceIte, zero_add]
    by_cases hm1 : 1 ≤ m 1
    · have hs1 : e1 ≤ m := Finsupp.single_le_iff.mpr hm1
      have hm0' : (m - e1) 0 = 0 := by
        simp only [e1, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      simp only [hs1, ↓reduceIte, one_mul, hf₁, hm0', tsub_add_cancel_of_le_finsupp hs1]
    · have hs1 : ¬ e1 ≤ m := by rw [Finsupp.single_le_iff]; omega
      have hm_zero : m = 0 := by
        rw [fin2_finsupp_ext_iff]
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        omega
      simp only [hs1, ↓reduceIte]
      rw [hm_zero, hf]

/-- Over a field `k`, the maximal ideal of `MvPowerSeries (Fin 2) k` is generated by the two
variables `X 0` and `X 1`. -/
theorem maximalIdeal_mvPowerSeries_fin2_eq :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) =
      Ideal.span {(X 0 : MvPowerSeries (Fin 2) k), X 1} := by
  refine le_antisymm ?_ ?_
  · intro f hf
    obtain ⟨f₀, f₁, -, -, rfl⟩ :=
      eq_X0_mul_add_X1_mul_of_coeff_zero f ((mem_maximalIdeal_fin2_iff f).mp hf)
    exact Ideal.add_mem _
      (Ideal.mul_mem_right f₀ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right f₁ _ (Ideal.subset_span (by simp)))
  · rw [Ideal.span_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · rw [SetLike.mem_coe, mem_maximalIdeal_fin2_iff, coeff_zero_X]
    · rcases Set.mem_singleton_iff.mp hg with rfl
      rw [SetLike.mem_coe, mem_maximalIdeal_fin2_iff, coeff_zero_X]

/-- In `MvPowerSeries (Fin 2) k`, the intersection of the coordinate principal ideals `(X 0)` and
`(X 1)` is the principal ideal `(X 0 * X 1)`. -/
theorem powerSeriesEx_inf_eq :
    Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1} =
      Ideal.span {X 0 * X 1} := by
  ext f
  rw [Ideal.mem_inf, mem_span_X_iff_coeff, mem_span_X_iff_coeff, mem_span_X0_mul_X1_iff]
  exact ⟨fun ⟨h0, h1⟩ m hm ↦ hm.elim (h0 m) (h1 m),
    fun h ↦ ⟨fun m hm ↦ h m (Or.inl hm), fun m hm ↦ h m (Or.inr hm)⟩⟩

private lemma powerSeries_decomp_mod_X_sq (g : PowerSeries k) :
    g - (PowerSeries.C (PowerSeries.coeff 0 g) +
        PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X) ∈
      Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2} := by
  rw [Ideal.mem_span_singleton]
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 2) g, PowerSeries.ext fun n ↦ ?_⟩
  rcases n with _ | _ | n <;> simp [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]

private lemma mem_span_powerSeries_X_sq_iff (g : PowerSeries k) :
    g ∈ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2} ↔
      PowerSeries.coeff 0 g = 0 ∧ PowerSeries.coeff 1 g = 0 := by
  constructor
  · rw [Ideal.mem_span_singleton]
    rintro ⟨h, rfl⟩
    refine ⟨by simp [sq, mul_assoc], by simp [sq, mul_assoc, PowerSeries.coeff_succ_X_mul]⟩
  · rintro ⟨h0, h1⟩
    simpa [h0, h1] using powerSeries_decomp_mod_X_sq g

private noncomputable abbrev exIdealQ (R : Type*) [CommRing R] : Ideal (MvPowerSeries (Fin 2) R) :=
  (Ideal.span {X 0} ⊓ Ideal.span {X 1}) ⊔ Ideal.span {X 0 + X 1}

private lemma X0_mul_X1_mem_exIdealQ :
    (X 0 * X 1 : MvPowerSeries (Fin 2) k) ∈ exIdealQ k := by
  change _ ∈ (Ideal.span {X 0} ⊓ Ideal.span {X 1}) ⊔ Ideal.span {X 0 + X 1}
  rw [powerSeriesEx_inf_eq]
  exact Ideal.mem_sup_left (Ideal.subset_span rfl)

private lemma X0_sq_mem_exIdealQ :
    (X 0 ^ 2 : MvPowerSeries (Fin 2) k) ∈ exIdealQ k := by
  have hadd : (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈ exIdealQ k :=
    Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hid : (X 0 ^ 2 : MvPowerSeries (Fin 2) k) = X 0 * (X 0 + X 1) - X 0 * X 1 := by ring
  rw [hid]
  exact (exIdealQ k).sub_mem ((exIdealQ k).mul_mem_left (X 0) hadd) X0_mul_X1_mem_exIdealQ

private lemma X1_sq_mem_exIdealQ :
    (X 1 ^ 2 : MvPowerSeries (Fin 2) k) ∈ exIdealQ k := by
  have hadd : (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈ exIdealQ k :=
    Ideal.mem_sup_right (Ideal.subset_span rfl)
  have hid : (X 1 ^ 2 : MvPowerSeries (Fin 2) k) = X 1 * (X 0 + X 1) - X 0 * X 1 := by ring
  rw [hid]
  exact (exIdealQ k).sub_mem ((exIdealQ k).mul_mem_left (X 1) hadd) X0_mul_X1_mem_exIdealQ

private lemma mem_exIdealQ_of_low_coeff_zero (r : MvPowerSeries (Fin 2) k)
    (h0 : coeff 0 r = 0) (he0 : coeff e0 r = 0) (he1 : coeff e1 r = 0) :
    r ∈ exIdealQ k := by
  obtain ⟨r₀, r₁, hr₀, hr₁, hr⟩ := eq_X0_mul_add_X1_mul_of_coeff_zero r h0
  obtain ⟨u₀, u₁, -, -, hu⟩ := eq_X0_mul_add_X1_mul_of_coeff_zero r₀ (hr₀.trans he0)
  obtain ⟨v₀, v₁, -, -, hv⟩ := eq_X0_mul_add_X1_mul_of_coeff_zero r₁ (hr₁.trans he1)
  have hid : r = X 0 ^ 2 * u₀ + (X 0 * X 1) * (u₁ + v₀) + X 1 ^ 2 * v₁ := by
    rw [hr, hu, hv]
    ring
  rw [hid]
  exact (exIdealQ k).add_mem
    ((exIdealQ k).add_mem ((exIdealQ k).mul_mem_right u₀ X0_sq_mem_exIdealQ)
      ((exIdealQ k).mul_mem_right (u₁ + v₀) X0_mul_X1_mem_exIdealQ))
    ((exIdealQ k).mul_mem_right v₁ X1_sq_mem_exIdealQ)

private lemma sub_linear_part_mem_exIdealQ (f : MvPowerSeries (Fin 2) k) :
    f - (C (coeff 0 f) + C (coeff e0 f - coeff e1 f) * X 0) ∈ exIdealQ k := by
  let p : MvPowerSeries (Fin 2) k :=
    C (coeff 0 f) + C (coeff e0 f) * X 0 + C (coeff e1 f) * X 1
  have hr : f - p ∈ exIdealQ k := by
    refine mem_exIdealQ_of_low_coeff_zero (f - p) ?_ ?_ ?_
    · simp [p]
    · simp [p, e0, e1, coeff_C_mul, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
        coeff_index_single_self_X, coeff_index_single_X]
    · simp [p, e0, e1, coeff_C_mul, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero),
        coeff_index_single_self_X, coeff_index_single_X]
  have hadd : C (coeff e1 f) * (X 0 + X 1) ∈ exIdealQ k :=
    (exIdealQ k).mul_mem_left _ (Ideal.mem_sup_right (Ideal.subset_span rfl))
  have hid :
      f - (C (coeff 0 f) + C (coeff e0 f - coeff e1 f) * X 0) =
        (f - p) + C (coeff e1 f) * (X 0 + X 1) := by
    simp only [p, map_sub]
    ring
  rw [hid]
  exact (exIdealQ k).add_mem hr hadd

private lemma coeff_single_one_mul_eq (i : Fin 2) (f g : MvPowerSeries (Fin 2) k) :
    coeff (Finsupp.single i 1) (f * g) =
      coeff 0 f * coeff (Finsupp.single i 1) g + coeff (Finsupp.single i 1) f * coeff 0 g := by
  have hant : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
  rw [coeff_mul, Finsupp.antidiagonal_single, hant]
  simp

private noncomputable def powerSeriesExEvalHom :
    MvPowerSeries (Fin 2) k →+*
      (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2}) where
  toFun f :=
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2})
      (PowerSeries.C (coeff 0 f) + PowerSeries.C (coeff e0 f - coeff e1 f) * PowerSeries.X)
  map_one' := by
    have h10 : coeff e0 (1 : MvPowerSeries (Fin 2) k) = 0 := by
      rw [coeff_one]; simp [e0]
    have h11 : coeff e1 (1 : MvPowerSeries (Fin 2) k) = 0 := by
      rw [coeff_one]; simp [e1]
    simp [coeff_zero_one, h10, h11]
  map_mul' f g := by
    have h0 : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
      simp only [coeff_zero_eq_constantCoeff_apply, map_mul]
    rw [h0, coeff_single_one_mul_eq 0, coeff_single_one_mul_eq 1,
      ← map_mul (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    have hdiff :
        PowerSeries.C (coeff 0 f * coeff 0 g) +
            PowerSeries.C
              ((coeff 0 f * coeff e0 g + coeff e0 f * coeff 0 g) -
                (coeff 0 f * coeff e1 g + coeff e1 f * coeff 0 g)) * PowerSeries.X -
          (PowerSeries.C (coeff 0 f) + PowerSeries.C (coeff e0 f - coeff e1 f) * PowerSeries.X) *
            (PowerSeries.C (coeff 0 g) + PowerSeries.C (coeff e0 g - coeff e1 g) * PowerSeries.X) =
          -(PowerSeries.C (coeff e0 f - coeff e1 f) *
              PowerSeries.C (coeff e0 g - coeff e1 g)) * PowerSeries.X ^ 2 := by
      simp only [map_add, map_sub, map_mul]
      ring
    rw [hdiff]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  map_zero' := by simp
  map_add' f g := by
    rw [← map_add (Ideal.Quotient.mk _)]
    congr 1
    simp only [map_add, map_sub]
    ring

private lemma ker_powerSeriesExEvalHom :
    RingHom.ker (powerSeriesExEvalHom (k := k)) = exIdealQ k := by
  refine le_antisymm ?_ ?_
  · intro f hf
    rw [RingHom.mem_ker] at hf
    change Ideal.Quotient.mk _ _ = 0 at hf
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_powerSeries_X_sq_iff] at hf
    have h0 : coeff 0 f = 0 := by simpa using hf.1
    have h1 : coeff e0 f - coeff e1 f = 0 := by simpa using hf.2
    simpa [h0, h1] using sub_linear_part_mem_exIdealQ f
  · change (Ideal.span {X 0} ⊓ Ideal.span {X 1}) ⊔ Ideal.span {X 0 + X 1} ≤ _
    rw [powerSeriesEx_inf_eq]
    refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      have hc0 : coeff 0 (X 0 * X 1 : MvPowerSeries (Fin 2) k) = 0 := by
        rw [X0_mul_X1_eq_monomial, coeff_monomial_ne]
        intro h; have h' := congrArg (fun d ↦ d 0) h; simp [e0, e1] at h'
      have hce0 : coeff e0 (X 0 * X 1 : MvPowerSeries (Fin 2) k) = 0 := by
        rw [X0_mul_X1_eq_monomial, coeff_monomial_ne]
        intro h; have h' := congrArg (fun d ↦ d 1) h; simp [e0, e1] at h'
      have hce1 : coeff e1 (X 0 * X 1 : MvPowerSeries (Fin 2) k) = 0 := by
        rw [X0_mul_X1_eq_monomial, coeff_monomial_ne]
        intro h; have h' := congrArg (fun d ↦ d 0) h; simp [e0, e1] at h'
      change Ideal.Quotient.mk _ _ = 0
      simp [hc0, hce0, hce1]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      change Ideal.Quotient.mk _ _ = 0
      simp [e0, e1, coeff_index_single_self_X, coeff_index_single_X]

private lemma powerSeriesExEvalHom_surjective :
    Function.Surjective (powerSeriesExEvalHom (k := k)) := by
  intro z
  induction z using Quotient.inductionOn' with
  | h g =>
    refine ⟨C (PowerSeries.coeff 0 g) + C (PowerSeries.coeff 1 g) * X 0, ?_⟩
    have hc0 :
        coeff 0 (C (PowerSeries.coeff 0 g) + C (PowerSeries.coeff 1 g) * X 0 :
          MvPowerSeries (Fin 2) k) = PowerSeries.coeff 0 g := by simp
    have hce0 :
        coeff e0 (C (PowerSeries.coeff 0 g) + C (PowerSeries.coeff 1 g) * X 0 :
          MvPowerSeries (Fin 2) k) = PowerSeries.coeff 1 g := by
      simp [e0, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_C_mul,
        coeff_index_single_self_X]
    have hce1 :
        coeff e1 (C (PowerSeries.coeff 0 g) + C (PowerSeries.coeff 1 g) * X 0 :
          MvPowerSeries (Fin 2) k) = 0 := by
      simp [e1, coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_C_mul,
        coeff_index_single_X]
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ g
    rw [hc0, hce0, hce1, sub_zero, Ideal.Quotient.eq]
    have hmem := powerSeries_decomp_mod_X_sq g
    have hneg :
        (PowerSeries.C (PowerSeries.coeff 0 g) +
            PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X) - g =
          -(g - (PowerSeries.C (PowerSeries.coeff 0 g) +
            PowerSeries.C (PowerSeries.coeff 1 g) * PowerSeries.X)) := by ring
    rw [hneg]
    exact Submodule.neg_mem _ hmem

/-- Ring isomorphism between `k⟦x, y⟧ ⧸ (((x) ⊓ (y)) ⊔ (x + y))` and `k⟦x⟧ ⧸ (x ^ 2)`, induced by
substituting `x ↦ x` and `y ↦ -x` modulo `x ^ 2`. -/
noncomputable def powerSeriesExCokerInfEquiv :
    (MvPowerSeries (Fin 2) k ⧸
        ((Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1}) ⊔
          Ideal.span {X 0 + X 1})) ≃+*
      (PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2}) :=
  (Ideal.quotEquivOfEq (ker_powerSeriesExEvalHom (k := k)).symm).trans
    (RingHom.quotientKerEquivOfSurjective (powerSeriesExEvalHom_surjective (k := k)))

@[simp]
theorem powerSeriesExCokerInfEquiv_mk (f : MvPowerSeries (Fin 2) k) :
    powerSeriesExCokerInfEquiv
      (Ideal.Quotient.mk
        ((Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1}) ⊔
          Ideal.span {X 0 + X 1}) f) =
      Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ 2})
        (PowerSeries.C (coeff 0 f) +
          PowerSeries.C (coeff (Finsupp.single 0 1) f - coeff (Finsupp.single 1 1) f) *
            PowerSeries.X) := by
  rfl

private lemma mem_exIdealQ_iff (f : MvPowerSeries (Fin 2) k) :
    f ∈ exIdealQ k ↔ coeff 0 f = 0 ∧ coeff e0 f = coeff e1 f := by
  rw [← ker_powerSeriesExEvalHom, RingHom.mem_ker]
  change Ideal.Quotient.mk _ _ = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_span_powerSeries_X_sq_iff]
  simp [sub_eq_zero]

private lemma exIdealQ_le_maximalIdeal :
    exIdealQ k ≤ IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
  intro f hf
  rw [mem_maximalIdeal_fin2_iff]
  exact ((mem_exIdealQ_iff f).mp hf).1

/-- The radical of `((X 0) ⊓ (X 1)) ⊔ (X 0 + X 1)` in `MvPowerSeries (Fin 2) k` equals the
maximal ideal. -/
theorem powerSeriesEx_radical_eq_maximalIdeal :
    ((Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1}) ⊔
        Ideal.span {X 0 + X 1}).radical =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
  refine le_antisymm ?_ ?_
  · exact (Ideal.radical_mono exIdealQ_le_maximalIdeal).trans
      (IsLocalRing.maximalIdeal.isMaximal (MvPowerSeries (Fin 2) k)).isPrime.radical.le
  · rw [maximalIdeal_mvPowerSeries_fin2_eq, Ideal.span_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact ⟨2, X0_sq_mem_exIdealQ⟩
    · rcases Set.mem_singleton_iff.mp hg with rfl
      exact ⟨2, X1_sq_mem_exIdealQ⟩

/-- The ideal `((X 0) ⊓ (X 1)) ⊔ (X 0 + X 1)` in `MvPowerSeries (Fin 2) k` is primary. -/
theorem powerSeriesEx_isPrimary :
    ((Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1}) ⊔
        Ideal.span {X 0 + X 1}).IsPrimary :=
  (isPrimary_and_radical_eq_maximalIdeal_iff.mpr powerSeriesEx_radical_eq_maximalIdeal).1

/-- Multiplication by `X 0 + X 1` is injective modulo `(X 0)` in `MvPowerSeries (Fin 2) k`. -/
theorem powerSeriesEx_mem_regDenomSet_span_X0 :
    (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈ regDenomSet (Ideal.span {X 0}) := by
  rw [mem_regDenomSet_iff_colon_eq]
  refine le_antisymm ?_ (fun f hf ↦ Submodule.mem_colon_singleton.mpr
    (Ideal.mul_mem_right _ _ hf))
  intro f hf
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
  have hx0 : X 0 * f ∈ Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} :=
    Ideal.mul_mem_right f _ (Ideal.subset_span rfl)
  have hx1 : X 1 * f ∈ Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} := by
    have hsub := Ideal.sub_mem _ hf hx0
    have hid : f * (X 0 + X 1) - X 0 * f = X 1 * f := by ring
    rwa [hid] at hsub
  rw [mem_span_X_iff_coeff] at hx1 ⊢
  intro m hm0
  have hm' : (e1 + m) 0 = 0 := by simp [e1, hm0]
  have h0 := hx1 (e1 + m) hm'
  rw [X_def, coeff_add_monomial_mul, one_mul] at h0
  exact h0

/-- Multiplication by `X 0 + X 1` is injective modulo `(X 1)` in `MvPowerSeries (Fin 2) k`. -/
theorem powerSeriesEx_mem_regDenomSet_span_X1 :
    (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈ regDenomSet (Ideal.span {X 1}) := by
  rw [mem_regDenomSet_iff_colon_eq]
  refine le_antisymm ?_ (fun f hf ↦ Submodule.mem_colon_singleton.mpr
    (Ideal.mul_mem_right _ _ hf))
  intro f hf
  rw [Submodule.mem_colon_singleton, smul_eq_mul] at hf
  have hx1 : X 1 * f ∈ Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)} :=
    Ideal.mul_mem_right f _ (Ideal.subset_span rfl)
  have hx0 : X 0 * f ∈ Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)} := by
    have hsub := Ideal.sub_mem _ hf hx1
    have hid : f * (X 0 + X 1) - X 1 * f = X 0 * f := by ring
    rwa [hid] at hsub
  rw [mem_span_X_iff_coeff] at hx0 ⊢
  intro m hm1
  have hm' : (e0 + m) 1 = 0 := by simp [e0, hm1]
  have h0 := hx0 (e0 + m) hm'
  rw [X_def, coeff_add_monomial_mul, one_mul] at h0
  exact h0

/-- Multiplication by `X 0 + X 1` is injective modulo `(X 0) ⊓ (X 1)` in `MvPowerSeries (Fin 2) k`.
-/
theorem powerSeriesEx_mem_regDenomSet_inf :
    (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈
      regDenomSet (Ideal.span {X 0} ⊓ Ideal.span {X 1}) :=
  regDenomSet_inter_subset_regDenomSet_inf (Ideal.span {X 0}) (Ideal.span {X 1})
    ⟨powerSeriesEx_mem_regDenomSet_span_X0, powerSeriesEx_mem_regDenomSet_span_X1⟩

private lemma span_X0_sup_span_X1_eq_maximalIdeal :
    Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1} =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
  rw [maximalIdeal_mvPowerSeries_fin2_eq, ← Ideal.span_insert]

/-- Multiplication by `X 0 + X 1` induces the zero endomorphism on
`MvPowerSeries (Fin 2) k ⧸ ((X 0) ⊔ (X 1))`. -/
theorem powerSeriesEx_mulModMap_sup_eq_zero :
    mulModMap (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1}) (X 0 + X 1) =
      0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using Submodule.Quotient.induction_on with
  | H r =>
    rw [mulModMap_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero]
    have hmem : (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈
        Ideal.span {X 0} ⊔ Ideal.span {X 1} :=
      Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.subset_span rfl))
        (Ideal.mem_sup_right (Ideal.subset_span rfl))
    exact Ideal.mul_mem_right r _ hmem

/-- The kernel of multiplication by `X 0 + X 1` modulo `(X 0) ⊓ (X 1)` has module length `0`. -/
theorem powerSeriesEx_length_ker_inf :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1})
        (X 0 + X 1)) = 0 := by
  rw [(mem_regDenomSet_iff_ker_eq_bot _ _).mp powerSeriesEx_mem_regDenomSet_inf]
  exact Module.length_eq_zero

/-- The kernel of multiplication by `X 0 + X 1` modulo `(X 0)` has module length `0`. -/
theorem powerSeriesEx_length_ker_span_X0 :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1)) = 0 := by
  rw [(mem_regDenomSet_iff_ker_eq_bot _ _).mp powerSeriesEx_mem_regDenomSet_span_X0]
  exact Module.length_eq_zero

/-- The kernel of multiplication by `X 0 + X 1` modulo `(X 1)` has module length `0`. -/
theorem powerSeriesEx_length_ker_span_X1 :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomKer (Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1)) = 0 := by
  rw [(mem_regDenomSet_iff_ker_eq_bot _ _).mp powerSeriesEx_mem_regDenomSet_span_X1]
  exact Module.length_eq_zero

/-- The kernel of multiplication by `X 0 + X 1` modulo `(X 0) ⊔ (X 1)` has module length `1`. -/
theorem powerSeriesEx_length_ker_sup :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
        (X 0 + X 1)) = 1 := by
  have htop : regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
      (X 0 + X 1) = ⊤ := by
    rw [regDenomKer_def, powerSeriesEx_mulModMap_sup_eq_zero, LinearMap.ker_zero]
  rw [htop, LinearEquiv.length_eq Submodule.topEquiv,
    LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ span_X0_sup_span_X1_eq_maximalIdeal)]
  exact Ideal.length_quotient_eq_one _

private lemma span_X0_sup_span_add_eq_maximalIdeal :
    Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 0 + X 1} =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
  rw [maximalIdeal_mvPowerSeries_fin2_eq]
  refine le_antisymm (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
  · exact Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp))
  · exact Set.singleton_subset_iff.mpr
      (Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  · rintro g (rfl | rfl)
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)
    · simpa using Submodule.sub_mem _
        (Ideal.mem_sup_right (Ideal.subset_span rfl) :
          (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈ Ideal.span {X 0} ⊔ Ideal.span {X 0 + X 1})
        (Ideal.mem_sup_left (Ideal.subset_span rfl))

private lemma span_X1_sup_span_add_eq_maximalIdeal :
    Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 0 + X 1} =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
  rw [maximalIdeal_mvPowerSeries_fin2_eq]
  refine le_antisymm (sup_le (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)) (Ideal.span_le.mpr ?_)
  · exact Set.singleton_subset_iff.mpr (Ideal.subset_span (by simp))
  · exact Set.singleton_subset_iff.mpr
      (Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  · rintro g (rfl | rfl)
    · simpa using Submodule.sub_mem _
        (Ideal.mem_sup_right (Ideal.subset_span rfl) :
          (X 0 + X 1 : MvPowerSeries (Fin 2) k) ∈ Ideal.span {X 1} ⊔ Ideal.span {X 0 + X 1})
        (Ideal.mem_sup_left (Ideal.subset_span rfl))
    · exact Ideal.mem_sup_left (Ideal.subset_span rfl)

private lemma sup_sup_span_add_eq_maximalIdeal :
    (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1}) ⊔
        Ideal.span {X 0 + X 1} =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin 2) k) := by
  rw [span_X0_sup_span_X1_eq_maximalIdeal, sup_eq_left, Ideal.span_singleton_le_iff_mem,
    maximalIdeal_mvPowerSeries_fin2_eq]
  exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- The cokernel of multiplication by `X 0 + X 1` modulo `(X 0)` has module length `1`. -/
theorem powerSeriesEx_length_coker_span_X0 :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1)) = 1 := by
  rw [LinearEquiv.length_eq (regDenomCokerEquivQuot _ _),
    LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ span_X0_sup_span_add_eq_maximalIdeal)]
  exact Ideal.length_quotient_eq_one _

/-- The cokernel of multiplication by `X 0 + X 1` modulo `(X 1)` has module length `1`. -/
theorem powerSeriesEx_length_coker_span_X1 :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomCoker (Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1)) = 1 := by
  rw [LinearEquiv.length_eq (regDenomCokerEquivQuot _ _),
    LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ span_X1_sup_span_add_eq_maximalIdeal)]
  exact Ideal.length_quotient_eq_one _

/-- The cokernel of multiplication by `X 0 + X 1` modulo `(X 0) ⊔ (X 1)` has module length `1`. -/
theorem powerSeriesEx_length_coker_sup :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
        (X 0 + X 1)) = 1 := by
  rw [LinearEquiv.length_eq (regDenomCokerEquivQuot _ _),
    LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ sup_sup_span_add_eq_maximalIdeal)]
  exact Ideal.length_quotient_eq_one _

/-- The cokernel of multiplication by `X 0 + X 1` modulo `(X 0) ⊓ (X 1)` has module length `2`. -/
theorem powerSeriesEx_length_coker_inf :
    Module.length (MvPowerSeries (Fin 2) k)
      (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1})
        (X 0 + X 1)) = 2 := by
  let A := MvPowerSeries (Fin 2) k
  let m : Ideal A := IsLocalRing.maximalIdeal A
  let Q : Ideal A := exIdealQ k
  rw [LinearEquiv.length_eq (regDenomCokerEquivQuot _ _)]
  change Module.length A (A ⧸ Q) = 2
  rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup m Q]
  have hQ_sup_m : Q ⊔ m = m := sup_eq_right.mpr exIdealQ_le_maximalIdeal
  have hX0_m : (X 0 : A) ∈ m := (mem_maximalIdeal_fin2_iff _).mpr (coeff_zero_X 0)
  let ψ : A →ₗ[A] Submodule.map Q.mkQ m :=
    LinearMap.codRestrict (Submodule.map Q.mkQ m)
      (Q.mkQ.comp (LinearMap.mulRight A (X 0))) fun f ↦
        Submodule.mem_map_of_mem (m.mul_mem_left f hX0_m)
  have hψ_surj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rcases Submodule.mem_map.mp hy with ⟨g, hg, rfl⟩
    have hg0 : coeff 0 g = 0 := (mem_maximalIdeal_fin2_iff g).mp hg
    refine ⟨C (coeff e0 g - coeff e1 g), Subtype.ext ?_⟩
    change Q.mkQ (C (coeff e0 g - coeff e1 g) * X 0) = Q.mkQ g
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have hmem := sub_linear_part_mem_exIdealQ g
    rw [hg0, map_zero, zero_add] at hmem
    have hneg : C (coeff e0 g - coeff e1 g) * X 0 - g =
        -(g - C (coeff e0 g - coeff e1 g) * X 0) := by ring
    exact hneg ▸ Q.neg_mem hmem
  have hψ_ker : LinearMap.ker ψ = m := by
    ext f
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    change Q.mkQ (f * X 0) = 0 ↔ f ∈ m
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_exIdealQ_iff,
      mem_maximalIdeal_fin2_iff, coeff_zero_mul_X f 0, coeff_single_one_mul_eq,
      coeff_single_one_mul_eq, coeff_index_single_self_X, coeff_index_single_X, coeff_zero_X]
    simp
  have hequiv : (A ⧸ m) ≃ₗ[A] Submodule.map Q.mkQ m :=
    (Submodule.quotEquivOfEq m (LinearMap.ker ψ) hψ_ker.symm).trans
      (LinearMap.quotKerEquivOfSurjective ψ hψ_surj)
  rw [← LinearEquiv.length_eq hequiv, LinearEquiv.length_eq (Submodule.quotEquivOfEq _ _ hQ_sup_m),
    Ideal.length_quotient_eq_one]
  rfl

/-- Instantiation of the local Mayer–Vietoris alternating length sum formula on
`MvPowerSeries (Fin 2) k` for `(X 0)`, `(X 1)`, and `X 0 + X 1`. -/
theorem powerSeriesEx_mayerVietoris_alternating_sum :
    ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) +
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) =
    ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) +
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) := by
  have hnoeth : IsNoetherianRing (MvPowerSeries (Fin 2) k) := isNoetherianRing_mvPowerSeries_fin 2 k
  exact length_mayerVietoris_alternating_sum_of_isPrimary
    (Ideal.span {X 0}) (Ideal.span {X 1}) (X 0 + X 1)
    ⟨powerSeriesEx_isPrimary, powerSeriesEx_radical_eq_maximalIdeal⟩

/-- The alternating sum `0 - 0 - 0 + 1` of the four kernel lengths in `MvPowerSeries (Fin 2) k`
equals `1`. -/
theorem powerSeriesEx_ker_alternating_sum_eq_one :
    ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) +
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomKer (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) = 1 := by
  rw [powerSeriesEx_length_ker_inf, powerSeriesEx_length_ker_span_X0,
    powerSeriesEx_length_ker_span_X1, powerSeriesEx_length_ker_sup]
  rfl

/-- The alternating sum `2 - 1 - 1 + 1` of the four cokernel lengths in `MvPowerSeries (Fin 2) k`
equals `1`. -/
theorem powerSeriesEx_coker_alternating_sum_eq_one :
    ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊓ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) -
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 1 : MvPowerSeries (Fin 2) k)}) (X 0 + X 1))).toNat : ℤ) +
      ((Module.length (MvPowerSeries (Fin 2) k)
        (regDenomCoker (Ideal.span {(X 0 : MvPowerSeries (Fin 2) k)} ⊔ Ideal.span {X 1})
          (X 0 + X 1))).toNat : ℤ) = 1 := by
  rw [powerSeriesEx_length_coker_inf, powerSeriesEx_length_coker_span_X0,
    powerSeriesEx_length_coker_span_X1, powerSeriesEx_length_coker_sup]
  rfl

end

end BivariatePowerSeriesExample

end Papers.arxiv_2608_21102
