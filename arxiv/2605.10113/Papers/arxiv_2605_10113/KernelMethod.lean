module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Motzkin paths with two
   variants of level steps on odd levels -- a kernel method approach", arXiv:2605.10113,
   https://arxiv.org/abs/2605.10113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2605_10113.Automaton
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Kernel Method Solution for Two-Layer Parity-Weighted Motzkin Paths

Formalization of the kernel method analysis from Section 1 of Helmut Prodinger, *Motzkin paths
with two variants of level steps on odd levels --- a kernel method approach* (`arXiv:2605.10113`).

## Main declarations

- `kernelDiscriminant`, `kernelDiscriminant_eq`, `kernelRadical`, `kernelRadical_sq`,
  `constantCoeff_kernelRadical`, `eq_or_eq_neg_kernelRadical`: the discriminant
  `(1 - z)(1 - 2z)(1 - 3z - 2z^2)` and its canonical power-series square root `W` with `W(0) = 1`.
- `kernelSqrtAlpha`, `kernelSmallRoot`, `kernelRoot₁`, `kernelRoot₂`, `kernelRoot₃`,
  `kernelRoot₄`, `kernelRoot₂_eq`, `kernelRoot₃_eq`, `kernelRoot₄_eq`,
  `sub_kernelRoot₁_mul_sub_kernelRoot₂`, `kernelDenom_factorization_poly`,
  `kernelDenom_factorization_series`: the four kernel roots `s₁, s₂, s₃, s₄` in `K⸨X⸩` and the
  quartic factorization `z^2 + z^2 u^4 - u^2 + 3 z u^2 = z^2 (u - s₁)(u - s₂)(u - s₃)(u - s₄)`.
- `evalSeries_kernelSmallRoot_bivarDenom`, `one_sub_mul_topWalkSeries_zero`,
  `topWalkSeries_one_two_zero_laurent`: cancellation of the power-series root `s₃` and closed-form
  expression `f₀(z) = (1 - 3z + 2z^2 - W) / (2(1 - z)z^2)`.
- `bivarTopLaurent`, `bivarBotLaurent`, `bivarTopLaurent_def`, `bivarBotLaurent_def`,
  `bivarBotLaurent_eq`, `bivarTopLaurent_one_two_eq`, `botWalkSeries_odd_laurent`,
  `topWalkSeries_one_two_even_laurent`, `openWalkSeries_one_two_laurent_eq_s1`,
  `openWalkSeries_one_two_laurent_eq_radical`, `main_theorem_oddVariant`: cancelled bivariate
  rational generating functions and explicit closed-form generating functions for level `2k`,
  level `2k + 1`, and open Motzkin paths.

## Source correspondence

- `A176677-neu.tex` (`arXiv:2605.10113v2`), Section 1 (Theorem 1).
-/

public section

namespace Papers.arxiv_2605_10113

open scoped PowerSeries LaurentSeries

/-! ### Discriminant radical and the four kernel roots -/

/-- Discriminant polynomial `(1 - z)(1 - 2z)(1 - 3z - 2z^2)` in `R⟦X⟧`. -/
noncomputable def kernelDiscriminant (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 - PowerSeries.X) * (1 - 2 * PowerSeries.X) *
    (1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2)

theorem kernelDiscriminant_eq (R : Type*) [CommRing R] :
    kernelDiscriminant R = (1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4 := by
  rw [kernelDiscriminant]; ring

@[simp] theorem constantCoeff_kernelDiscriminant (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (kernelDiscriminant R) = 1 := by
  simp [kernelDiscriminant]

private lemma exists_kernelRadical (K : Type*) [Field K] [CharZero K] :
    ∃ w : K⟦X⟧, w ^ 2 = kernelDiscriminant K ∧ PowerSeries.constantCoeff w = 1 :=
  PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow (n := 2) (by norm_num) one_ne_zero
    (by simp)

/-- Canonical square root `W = √((1 - z)(1 - 2z)(1 - 3z - 2z^2))` in `K⟦X⟧` with `W(0) = 1`. -/
noncomputable def kernelRadical (K : Type*) [Field K] [CharZero K] : K⟦X⟧ :=
  Classical.choose (exists_kernelRadical K)

@[simp] theorem kernelRadical_sq (K : Type*) [Field K] [CharZero K] :
    kernelRadical K ^ 2 = kernelDiscriminant K :=
  (Classical.choose_spec (exists_kernelRadical K)).1

@[simp] theorem constantCoeff_kernelRadical (K : Type*) [Field K] [CharZero K] :
    PowerSeries.constantCoeff (kernelRadical K) = 1 :=
  (Classical.choose_spec (exists_kernelRadical K)).2

/-- Any square root of `kernelDiscriminant K` in `K⟦X⟧` is `±kernelRadical K`. -/
theorem eq_or_eq_neg_kernelRadical {K : Type*} [Field K] [CharZero K] {w : K⟦X⟧}
    (hw : w ^ 2 = kernelDiscriminant K) :
    w = kernelRadical K ∨ w = -kernelRadical K :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans (kernelRadical_sq K).symm)

private lemma exists_kernelSqrtAlpha (K : Type*) [Field K] [CharZero K] :
    ∃ a : K⟦X⟧,
      a ^ 2 = PowerSeries.C (1 / 2 : K) * (1 - 3 * PowerSeries.X + kernelRadical K) ∧
      PowerSeries.constantCoeff a = 1 := by
  refine PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow (n := 2) (by norm_num) one_ne_zero ?_
  simp only [map_mul, map_add, map_sub, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_one,
    PowerSeries.constantCoeff_X, constantCoeff_kernelRadical]
  norm_num

/-- Square root `A(z) = √((1 - 3z + W)/2)` in `K⟦X⟧` with `A(0) = 1`. -/
noncomputable def kernelSqrtAlpha (K : Type*) [Field K] [CharZero K] : K⟦X⟧ :=
  Classical.choose (exists_kernelSqrtAlpha K)

@[simp] theorem kernelSqrtAlpha_sq (K : Type*) [Field K] [CharZero K] :
    kernelSqrtAlpha K ^ 2 =
      PowerSeries.C (1 / 2 : K) * (1 - 3 * PowerSeries.X + kernelRadical K) :=
  (Classical.choose_spec (exists_kernelSqrtAlpha K)).1

@[simp] theorem constantCoeff_kernelSqrtAlpha (K : Type*) [Field K] [CharZero K] :
    PowerSeries.constantCoeff (kernelSqrtAlpha K) = 1 :=
  (Classical.choose_spec (exists_kernelSqrtAlpha K)).2

/-- Power-series kernel root `s₃(z) = z / A(z)` in `K⟦X⟧` vanishing at `z = 0`. -/
noncomputable def kernelSmallRoot (K : Type*) [Field K] [CharZero K] : K⟦X⟧ :=
  PowerSeries.X * (kernelSqrtAlpha K)⁻¹

@[simp] theorem constantCoeff_kernelSmallRoot (K : Type*) [Field K] [CharZero K] :
    PowerSeries.constantCoeff (kernelSmallRoot K) = 0 := by
  simp [kernelSmallRoot]

private lemma isUnit_kernelSqrtAlpha (K : Type*) [Field K] [CharZero K] :
    IsUnit (kernelSqrtAlpha K) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

private lemma powerSeries_C_ne_zero {R : Type*} [Ring R] {a : R} (ha : a ≠ 0) :
    PowerSeries.C a ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg PowerSeries.constantCoeff h)

/-- Identity `2 z^2 s₃(z)^2 = 1 - 3z - W` in `K⟦X⟧`. -/
theorem two_mul_X_sq_mul_kernelSmallRoot_sq (K : Type*) [Field K] [CharZero K] :
    2 * PowerSeries.X ^ 2 * kernelSmallRoot K ^ 2 =
      1 - 3 * PowerSeries.X - kernelRadical K := by
  have h2A : (2 : K⟦X⟧) * kernelSqrtAlpha K ^ 2 =
      1 - 3 * PowerSeries.X + kernelRadical K := by
    rw [kernelSqrtAlpha_sq, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
    norm_num
  have hmul2 : (2 : K⟦X⟧) * ((1 - 3 * PowerSeries.X - kernelRadical K) * kernelSqrtAlpha K ^ 2) =
      (2 : K⟦X⟧) * (2 * PowerSeries.X ^ 4) := by
    have hW := kernelRadical_sq K
    rw [kernelDiscriminant_eq] at hW
    linear_combination (1 - 3 * PowerSeries.X - kernelRadical K) * h2A - hW
  have h2ne : (2 : K⟦X⟧) ≠ 0 := by
    rw [← map_ofNat PowerSeries.C 2]
    exact powerSeries_C_ne_zero (by norm_num)
  have hmul : (1 - 3 * PowerSeries.X - kernelRadical K) * kernelSqrtAlpha K ^ 2 =
      2 * PowerSeries.X ^ 4 :=
    mul_left_cancel₀ h2ne hmul2
  have hinv : kernelSqrtAlpha K ^ 2 * (kernelSqrtAlpha K)⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, PowerSeries.mul_inv_cancel _ (by simp), one_pow]
  calc
    2 * PowerSeries.X ^ 2 * kernelSmallRoot K ^ 2
        = 2 * PowerSeries.X ^ 4 * (kernelSqrtAlpha K)⁻¹ ^ 2 := by
          rw [kernelSmallRoot]; ring
    _ = (1 - 3 * PowerSeries.X - kernelRadical K) *
          (kernelSqrtAlpha K ^ 2 * (kernelSqrtAlpha K)⁻¹ ^ 2) := by
          rw [← hmul]; ring
    _ = 1 - 3 * PowerSeries.X - kernelRadical K := by rw [hinv, mul_one]

/-- Indeterminate `z` embedded in `LaurentSeries K` (`K⸨X⸩`). -/
@[expose] noncomputable def laurentX (K : Type*) [Field K] : K⸨X⸩ :=
  HahnSeries.ofPowerSeries ℤ K PowerSeries.X

@[simp] theorem laurentX_eq (K : Type*) [Field K] :
    HahnSeries.ofPowerSeries ℤ K PowerSeries.X = laurentX K := rfl

theorem laurentX_ne_zero (K : Type*) [Field K] : laurentX K ≠ 0 := fun h ↦
  PowerSeries.X_ne_zero
    (HahnSeries.ofPowerSeries_injective
      (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ K)).symm))

private lemma powerSeries_coe_injective (K : Type*) [Field K] :
    Function.Injective (fun f : K⟦X⟧ ↦ (f : K⸨X⸩)) :=
  HahnSeries.ofPowerSeries_injective

private lemma coe_powerSeries_ne_zero_of_constantCoeff {K : Type*} [Field K] (f : K⟦X⟧)
    (hf : PowerSeries.constantCoeff f ≠ 0) : (f : K⸨X⸩) ≠ 0 :=
  fun h ↦ hf (by rw [HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm), map_zero])

private lemma natCast_laurent_ne_zero (K : Type*) [Field K] [CharZero K] (n : ℕ) (hn : n ≠ 0) :
    (n : K⸨X⸩) ≠ 0 := by
  have h : (n : K⸨X⸩) = (((n : K⟦X⟧)) : K⸨X⸩) := by simp
  rw [h]
  exact coe_powerSeries_ne_zero_of_constantCoeff (n : K⟦X⟧) (by simp [hn])

private lemma one_sub_laurentX_ne_zero (K : Type*) [Field K] : 1 - laurentX K ≠ 0 := by
  have h : (1 - laurentX K : K⸨X⸩) = (((1 - PowerSeries.X : K⟦X⟧)) : K⸨X⸩) := by
    simp only [map_sub, map_one, laurentX_eq]
  rw [h]
  exact coe_powerSeries_ne_zero_of_constantCoeff (1 - PowerSeries.X) (by simp)

private lemma one_sub_three_sub_two_laurentX_ne_zero (K : Type*) [Field K] :
    1 - 3 * laurentX K - 2 * laurentX K ^ 2 ≠ 0 := by
  have h : (1 - 3 * laurentX K - 2 * laurentX K ^ 2 : K⸨X⸩) =
      (((1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 : K⟦X⟧)) : K⸨X⸩) := by
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, laurentX_eq]
  rw [h]
  exact coe_powerSeries_ne_zero_of_constantCoeff
    (1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2) (by simp)

private lemma laurent_kernelRadical_sq (K : Type*) [Field K] [CharZero K] :
    (kernelRadical K : K⸨X⸩) ^ 2 =
      (1 - laurentX K) * (1 - 2 * laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (kernelRadical_sq K)
  rw [kernelDiscriminant] at h
  simp only [map_pow, map_mul, map_sub, map_one, map_ofNat, laurentX_eq] at h
  exact h

/-- First kernel root `s₁ = A(z) / z` in `K⸨X⸩`. -/
@[expose] noncomputable def kernelRoot₁ (K : Type*) [Field K] [CharZero K] : K⸨X⸩ :=
  ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) / laurentX K

/-- Second kernel root `s₂ = -s₁` in `K⸨X⸩`. -/
@[expose] noncomputable def kernelRoot₂ (K : Type*) [Field K] [CharZero K] : K⸨X⸩ :=
  -kernelRoot₁ K

/-- Third kernel root `s₃ = z / A(z)` in `K⸨X⸩`. -/
@[expose] noncomputable def kernelRoot₃ (K : Type*) [Field K] [CharZero K] : K⸨X⸩ :=
  ((kernelSmallRoot K : K⟦X⟧) : K⸨X⸩)

/-- Fourth kernel root `s₄ = -s₃` in `K⸨X⸩`. -/
@[expose] noncomputable def kernelRoot₄ (K : Type*) [Field K] [CharZero K] : K⸨X⸩ :=
  -kernelRoot₃ K

theorem kernelRoot₂_eq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₂ K = -kernelRoot₁ K := rfl

theorem kernelRoot₃_eq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₃ K = ((kernelSmallRoot K : K⟦X⟧) : K⸨X⸩) := rfl

theorem kernelRoot₄_eq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₄ K = -kernelRoot₃ K := rfl

private lemma coe_kernelSqrtAlpha_ne_zero (K : Type*) [Field K] [CharZero K] :
    ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) ≠ 0 :=
  coe_powerSeries_ne_zero_of_constantCoeff (kernelSqrtAlpha K) (by simp)

theorem kernelRoot₁_ne_zero (K : Type*) [Field K] [CharZero K] : kernelRoot₁ K ≠ 0 :=
  div_ne_zero (coe_kernelSqrtAlpha_ne_zero K) (laurentX_ne_zero K)

theorem kernelRoot₃_ne_zero (K : Type*) [Field K] [CharZero K] : kernelRoot₃ K ≠ 0 := by
  have h1 : kernelRoot₃ K = laurentX K / ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) := by
    have hmul : (kernelSqrtAlpha K : K⟦X⟧) * (kernelSqrtAlpha K)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp)
    have hmulL : ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) *
        (((kernelSqrtAlpha K)⁻¹ : K⟦X⟧) : K⸨X⸩) = 1 := by
      have h := congrArg (HahnSeries.ofPowerSeries ℤ K) hmul
      rwa [map_mul, map_one] at h
    rw [kernelRoot₃, kernelSmallRoot, map_mul, laurentX_eq]
    rw [eq_div_iff (coe_kernelSqrtAlpha_ne_zero K)]
    calc
      laurentX K * (((kernelSqrtAlpha K)⁻¹ : K⟦X⟧) : K⸨X⸩) *
          ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩)
          = laurentX K * (((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) *
              (((kernelSqrtAlpha K)⁻¹ : K⟦X⟧) : K⸨X⸩)) := by ring
      _ = laurentX K := by rw [hmulL, mul_one]
  rw [h1]
  exact div_ne_zero (laurentX_ne_zero K) (coe_kernelSqrtAlpha_ne_zero K)

/-- `s₁^2 = (1 - 3z + W) / (2 z^2)` in `K⸨X⸩`. -/
theorem kernelRoot₁_sq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₁ K ^ 2 =
      (1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩)) / (2 * laurentX K ^ 2) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have h2A : (2 : K⟦X⟧) * kernelSqrtAlpha K ^ 2 =
      1 - 3 * PowerSeries.X + kernelRadical K := by
    rw [kernelSqrtAlpha_sq, ← mul_assoc, ← map_ofNat PowerSeries.C 2, ← map_mul]
    norm_num
  have h2AL : (2 : K⸨X⸩) * ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) ^ 2 =
      1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) h2A
    simp only [map_mul, map_pow, map_add, map_sub, map_one, map_ofNat, laurentX_eq] at h
    exact h
  rw [kernelRoot₁, div_pow,
    div_eq_div_iff (pow_ne_zero 2 hz) (mul_ne_zero h2 (pow_ne_zero 2 hz))]
  linear_combination laurentX K ^ 2 * h2AL

/-- `s₂^2 = (1 - 3z + W) / (2 z^2)` in `K⸨X⸩`. -/
theorem kernelRoot₂_sq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₂ K ^ 2 =
      (1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩)) / (2 * laurentX K ^ 2) := by
  rw [kernelRoot₂, neg_sq, kernelRoot₁_sq]

/-- `s₃^2 = (1 - 3z - W) / (2 z^2)` in `K⸨X⸩`. -/
theorem kernelRoot₃_sq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₃ K ^ 2 =
      (1 - 3 * laurentX K - (kernelRadical K : K⸨X⸩)) / (2 * laurentX K ^ 2) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have hs3 : (2 : K⸨X⸩) * laurentX K ^ 2 * kernelRoot₃ K ^ 2 =
      1 - 3 * laurentX K - (kernelRadical K : K⸨X⸩) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) (two_mul_X_sq_mul_kernelSmallRoot_sq K)
    rw [kernelRoot₃]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, laurentX_eq] at h
    exact h
  rw [eq_div_iff (mul_ne_zero h2 (pow_ne_zero 2 hz))]
  linear_combination hs3

/-- `s₄^2 = (1 - 3z - W) / (2 z^2)` in `K⸨X⸩`. -/
theorem kernelRoot₄_sq (K : Type*) [Field K] [CharZero K] :
    kernelRoot₄ K ^ 2 =
      (1 - 3 * laurentX K - (kernelRadical K : K⸨X⸩)) / (2 * laurentX K ^ 2) := by
  rw [kernelRoot₄, neg_sq, kernelRoot₃_sq]

/-- `s₁ * s₃ = 1` in `K⸨X⸩`. -/
theorem kernelRoot₁_mul_kernelRoot₃ (K : Type*) [Field K] [CharZero K] :
    kernelRoot₁ K * kernelRoot₃ K = 1 := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have hmul : ((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) *
      (((kernelSqrtAlpha K)⁻¹ : K⟦X⟧) : K⸨X⸩) = 1 := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
      (PowerSeries.mul_inv_cancel (kernelSqrtAlpha K) (by simp))
    rwa [map_mul, map_one] at h
  rw [kernelRoot₁, kernelRoot₃, kernelSmallRoot, map_mul, laurentX_eq]
  calc
    (((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) / laurentX K) *
        (laurentX K * (((kernelSqrtAlpha K)⁻¹ : K⟦X⟧) : K⸨X⸩))
        = (laurentX K / laurentX K) * (((kernelSqrtAlpha K : K⟦X⟧) : K⸨X⸩) *
            (((kernelSqrtAlpha K)⁻¹ : K⟦X⟧) : K⸨X⸩)) := by ring
    _ = 1 := by rw [div_self hz, hmul, mul_one]

/-- `s₃^2 = (s₁^2)⁻¹` in `K⸨X⸩`. -/
theorem kernelRoot₃_sq_eq_inv (K : Type*) [Field K] [CharZero K] :
    kernelRoot₃ K ^ 2 = (kernelRoot₁ K ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← mul_pow, kernelRoot₁_mul_kernelRoot₃, one_pow])

/-- `(u - s₁)(u - s₂) = u^2 - s₁^2` in `(K⸨X⸩)⟦X⟧`. -/
theorem sub_kernelRoot₁_mul_sub_kernelRoot₂ (K : Type*) [Field K] [CharZero K]
    (u : (K⸨X⸩)⟦X⟧) :
    (u - PowerSeries.C (kernelRoot₁ K)) * (u - PowerSeries.C (kernelRoot₂ K)) =
      u ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2) := by
  rw [kernelRoot₂, map_neg, map_pow]; ring

private lemma laurentX_sq_mul_root_sq_sum (K : Type*) [Field K] [CharZero K] :
    laurentX K ^ 2 * (kernelRoot₁ K ^ 2 + kernelRoot₃ K ^ 2) = 1 - 3 * laurentX K := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have h1 : (2 : K⸨X⸩) * laurentX K ^ 2 * kernelRoot₁ K ^ 2 =
      1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩) := by
    rw [kernelRoot₁_sq]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hz))
  have h3 : (2 : K⸨X⸩) * laurentX K ^ 2 * kernelRoot₃ K ^ 2 =
      1 - 3 * laurentX K - (kernelRadical K : K⸨X⸩) := by
    rw [kernelRoot₃_sq]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hz))
  have h2eq : (2 : K⸨X⸩) * (laurentX K ^ 2 * (kernelRoot₁ K ^ 2 + kernelRoot₃ K ^ 2)) =
      2 * (1 - 3 * laurentX K) := by
    linear_combination h1 + h3
  exact mul_left_cancel₀ h2 h2eq

/-- Quartic factorization of the kernel denominator in `(K⸨X⸩)[X]`:
`z^2 + z^2 u^4 - u^2 + 3 z u^2 = z^2 (u - s₁)(u - s₂)(u - s₃)(u - s₄)`. -/
theorem kernelDenom_factorization_poly (K : Type*) [Field K] [CharZero K] :
    Polynomial.C (laurentX K ^ 2) + Polynomial.C (laurentX K ^ 2) * Polynomial.X ^ 4 -
        Polynomial.X ^ 2 + Polynomial.C (3 * laurentX K) * Polynomial.X ^ 2 =
      Polynomial.C (laurentX K ^ 2) *
        (Polynomial.X - Polynomial.C (kernelRoot₁ K)) *
        (Polynomial.X - Polynomial.C (kernelRoot₂ K)) *
        (Polynomial.X - Polynomial.C (kernelRoot₃ K)) *
        (Polynomial.X - Polynomial.C (kernelRoot₄ K)) := by
  have hsum := laurentX_sq_mul_root_sq_sum K
  have hprod : laurentX K ^ 2 * (kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2) = laurentX K ^ 2 := by
    rw [← mul_pow, kernelRoot₁_mul_kernelRoot₃, one_pow, mul_one]
  rw [kernelRoot₂, kernelRoot₄]
  have h1 :
      Polynomial.C (laurentX K ^ 2) *
          (Polynomial.X - Polynomial.C (kernelRoot₁ K)) *
          (Polynomial.X - Polynomial.C (-kernelRoot₁ K)) *
          (Polynomial.X - Polynomial.C (kernelRoot₃ K)) *
          (Polynomial.X - Polynomial.C (-kernelRoot₃ K)) =
        Polynomial.C (laurentX K ^ 2) +
          Polynomial.C (laurentX K ^ 2) * Polynomial.X ^ 4 -
          Polynomial.C (laurentX K ^ 2 * (kernelRoot₁ K ^ 2 + kernelRoot₃ K ^ 2)) *
            Polynomial.X ^ 2 -
          Polynomial.C (laurentX K ^ 2) +
          Polynomial.C (laurentX K ^ 2 * (kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2)) := by
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  rw [h1, hsum, hprod]
  simp only [map_sub, map_one, map_mul, map_ofNat]
  ring

/-- Quartic factorization of the kernel denominator in `(K⸨X⸩)⟦X⟧`:
`z^2 + z^2 u^4 - u^2 + 3 z u^2 = z^2 (u - s₁)(u - s₂)(u - s₃)(u - s₄)`. -/
theorem kernelDenom_factorization_series (K : Type*) [Field K] [CharZero K] :
    PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2 =
      PowerSeries.C (laurentX K ^ 2) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) := by
  have hsum := laurentX_sq_mul_root_sq_sum K
  have hprod : laurentX K ^ 2 * (kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2) = laurentX K ^ 2 := by
    rw [← mul_pow, kernelRoot₁_mul_kernelRoot₃, one_pow, mul_one]
  rw [kernelRoot₂, kernelRoot₄]
  have h1 :
      PowerSeries.C (laurentX K ^ 2) *
          (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
          (PowerSeries.X - PowerSeries.C (-kernelRoot₁ K)) *
          (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
          (PowerSeries.X - PowerSeries.C (-kernelRoot₃ K)) =
        PowerSeries.C (laurentX K ^ 2) +
          PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
          PowerSeries.C (laurentX K ^ 2 * (kernelRoot₁ K ^ 2 + kernelRoot₃ K ^ 2)) *
            PowerSeries.X ^ 2 -
          PowerSeries.C (laurentX K ^ 2) +
          PowerSeries.C (laurentX K ^ 2 * (kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2)) := by
    simp only [map_neg, map_add, map_mul, map_pow]
    ring
  rw [h1, hsum, hprod]
  simp only [map_sub, map_one, map_mul, map_ofNat]
  ring

/-! ### Kernel root substitution and cancellation of bad factors -/

private lemma bivarDenom_of_sum_prod (R : Type*) [CommRing R] {wTop wBot : ℕ}
    (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) :
    bivarDenom R wTop wBot =
      PowerSeries.C (PowerSeries.X ^ 2) + PowerSeries.C (PowerSeries.X ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * PowerSeries.X) * PowerSeries.X ^ 2 := by
  have hcase : (wTop = 1 ∧ wBot = 2) ∨ (wTop = 2 ∧ wBot = 1) := by
    rcases wTop with _ | _ | _ | w <;> rcases wBot with _ | _ | _ | w' <;> omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact bivarDenom_one_two R
  · exact bivarDenom_two_one R

/-- Substituting `u = s₃(z)` annihilates the cleared kernel denominator `bivarDenom`. -/
theorem evalSeries_kernelSmallRoot_bivarDenom {K : Type*} [Field K] [CharZero K]
    {wTop wBot : ℕ} (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) :
    evalSeries (kernelSmallRoot K) (constantCoeff_kernelSmallRoot K)
        (bivarDenom K wTop wBot) = 0 := by
  rw [bivarDenom_of_sum_prod K hsum hprod]
  simp only [map_add, map_sub, map_mul, map_pow, evalSeries_C, evalSeries_X]
  have hsq := two_mul_X_sq_mul_kernelSmallRoot_sq K
  have hW := kernelRadical_sq K
  rw [kernelDiscriminant_eq] at hW
  have hmul : (4 : K⟦X⟧) * PowerSeries.X ^ 2 *
      (PowerSeries.X ^ 2 + PowerSeries.X ^ 2 * kernelSmallRoot K ^ 4 -
        kernelSmallRoot K ^ 2 + 3 * PowerSeries.X * kernelSmallRoot K ^ 2) = 0 := by
    linear_combination
      (2 * PowerSeries.X ^ 2 * kernelSmallRoot K ^ 2 - (1 - 3 * PowerSeries.X) -
        kernelRadical K) * hsq + hW
  have h4ne : (4 : K⟦X⟧) ≠ 0 := by
    rw [← map_ofNat PowerSeries.C 4]
    exact powerSeries_C_ne_zero (by norm_num)
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero h4ne (pow_ne_zero 2 PowerSeries.X_ne_zero))

/-- Kernel identity `(1 - wTop * z) f₀(z) = 1 + s₃(z)^2` for `(wTop, wBot) = (1, 2)` or `(2, 1)`. -/
theorem one_sub_mul_topWalkSeries_zero {K : Type*} [Field K] [CharZero K]
    {wTop wBot : ℕ} (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) :
    (1 - (wTop : K⟦X⟧) * PowerSeries.X) * topWalkSeries K wTop wBot 0 =
      1 + kernelSmallRoot K ^ 2 := by
  have heq := congrArg (evalSeries (kernelSmallRoot K) (constantCoeff_kernelSmallRoot K))
    (bivarDenom_mul_bivarBotSeries K wTop wBot)
  rw [map_mul, evalSeries_kernelSmallRoot_bivarDenom hsum hprod, zero_mul] at heq
  simp only [map_neg, map_mul, map_add, map_pow, evalSeries_C, evalSeries_X] at heq
  have hinv_ne : (kernelSqrtAlpha K)⁻¹ ≠ 0 := fun h ↦ by
    have hmul := PowerSeries.mul_inv_cancel (kernelSqrtAlpha K) (by simp)
    rw [h, mul_zero] at hmul
    exact zero_ne_one hmul
  have hs3_ne : kernelSmallRoot K ≠ 0 := by
    rw [kernelSmallRoot]
    exact mul_ne_zero PowerSeries.X_ne_zero hinv_ne
  have hxz_ne : -(PowerSeries.X * kernelSmallRoot K) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero PowerSeries.X_ne_zero hs3_ne)
  have hfac : -(PowerSeries.X * kernelSmallRoot K) *
      (1 - (1 - (wTop : K⟦X⟧) * PowerSeries.X) * topWalkSeries K wTop wBot 0 +
        kernelSmallRoot K ^ 2) = 0 := by
    linear_combination -heq
  have hzero := (mul_eq_zero.mp hfac).resolve_left hxz_ne
  linear_combination -hzero

/-- Cleared closed-form identity for `f₀(z)` in `K⟦X⟧`:
`2(1 - z)z^2 f₀(z) = 1 - 3z + 2z^2 - W`. -/
theorem two_mul_one_sub_X_mul_X_sq_mul_topWalkSeries_one_two (K : Type*) [Field K] [CharZero K] :
    2 * (1 - PowerSeries.X) * PowerSeries.X ^ 2 * topWalkSeries K 1 2 0 =
      1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 - kernelRadical K := by
  have h1 := one_sub_mul_topWalkSeries_zero (K := K) (wTop := 1) (wBot := 2) rfl rfl
  have hsq := two_mul_X_sq_mul_kernelSmallRoot_sq K
  push_cast at h1
  linear_combination 2 * PowerSeries.X ^ 2 * h1 + hsq

private lemma two_mul_one_sub_laurentX_mul_sq_mul_f0 (K : Type*) [Field K] [CharZero K] :
    (2 : K⸨X⸩) * (1 - laurentX K) * laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩) =
      1 - 3 * laurentX K + 2 * laurentX K ^ 2 - (kernelRadical K : K⸨X⸩) := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
    (two_mul_one_sub_X_mul_X_sq_mul_topWalkSeries_one_two K)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, laurentX_eq] at h
  exact h

/-- Closed-form expression `f₀(z) = (1 - 3z + 2z^2 - W) / (2(1 - z)z^2)` in `K⸨X⸩`. -/
theorem topWalkSeries_one_two_zero_laurent (K : Type*) [Field K] [CharZero K] :
    (topWalkSeries K 1 2 0 : K⸨X⸩) =
      (1 - 3 * laurentX K + 2 * laurentX K ^ 2 - (kernelRadical K : K⸨X⸩)) /
        (2 * (1 - laurentX K) * laurentX K ^ 2) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have h1z : 1 - laurentX K ≠ 0 := one_sub_laurentX_ne_zero K
  rw [eq_div_iff (mul_ne_zero (mul_ne_zero h2 h1z) (pow_ne_zero 2 hz))]
  linear_combination two_mul_one_sub_laurentX_mul_sq_mul_f0 K

/-! ### Cancelled bivariate series and Theorem 1 -/

/-- Bivariate top-layer series lifted to `(K⸨X⸩)⟦X⟧`. -/
@[expose] noncomputable def bivarTopLaurent (K : Type*) [Field K] (wTop wBot : ℕ) :
    (K⸨X⸩)⟦X⟧ :=
  PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivarTopSeries K wTop wBot)

theorem bivarTopLaurent_def (K : Type*) [Field K] (wTop wBot : ℕ) :
    bivarTopLaurent K wTop wBot =
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivarTopSeries K wTop wBot) := rfl

/-- Bivariate bottom-layer series lifted to `(K⸨X⸩)⟦X⟧`. -/
@[expose] noncomputable def bivarBotLaurent (K : Type*) [Field K] (wTop wBot : ℕ) :
    (K⸨X⸩)⟦X⟧ :=
  PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivarBotSeries K wTop wBot)

theorem bivarBotLaurent_def (K : Type*) [Field K] (wTop wBot : ℕ) :
    bivarBotLaurent K wTop wBot =
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivarBotSeries K wTop wBot) := rfl

@[simp] theorem coeff_bivarTopLaurent (K : Type*) [Field K] (wTop wBot i : ℕ) :
    PowerSeries.coeff i (bivarTopLaurent K wTop wBot) =
      (topWalkSeries K wTop wBot i : K⸨X⸩) := by
  simp [bivarTopLaurent]

@[simp] theorem coeff_bivarBotLaurent (K : Type*) [Field K] (wTop wBot i : ℕ) :
    PowerSeries.coeff i (bivarBotLaurent K wTop wBot) =
      (botWalkSeries K wTop wBot i : K⸨X⸩) := by
  simp [bivarBotLaurent]

/-- Even-power geometric series `∑_{k ≥ 0} a^k u^{2k}` in `R⟦X⟧`. -/
def evenPowSeries (R : Type*) [Semiring R] (a : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then a ^ (n / 2) else 0

@[simp] theorem coeff_evenPowSeries (R : Type*) [Semiring R] (a : R) (n : ℕ) :
    PowerSeries.coeff n (evenPowSeries R a) = if Even n then a ^ (n / 2) else 0 :=
  PowerSeries.coeff_mk n _

theorem one_sub_C_mul_X_sq_mul_evenPowSeries (R : Type*) [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X ^ 2) * evenPowSeries R a = 1 := by
  ext n
  have hmul : (1 - PowerSeries.C a * PowerSeries.X ^ 2) * evenPowSeries R a =
      evenPowSeries R a - PowerSeries.C a * (PowerSeries.X ^ 2 * evenPowSeries R a) := by
    ring
  rw [hmul, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  rcases n with _ | _ | m
  · simp
  · simp
  · have hone : PowerSeries.coeff (m + 2) (1 : R⟦X⟧) = 0 := by simp
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, coeff_evenPowSeries, hone]
    by_cases hm : Even m
    · have hm2 : Even (m + 2) := hm.add (by decide)
      have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
      simp [hm, hm2, hdiv, pow_succ']
    · have hm2 : ¬ Even (m + 2) := by
        rintro ⟨k, hk⟩
        exact hm ⟨k - 1, by omega⟩
      simp [hm, hm2]

private lemma bad_factors_ne_zero (K : Type*) [Field K] [CharZero K] :
    (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
      (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp only [map_mul, map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
    zero_sub, map_zero, mul_eq_zero, neg_eq_zero] at h0
  rcases h0 with h3 | h4
  · exact kernelRoot₃_ne_zero K h3
  · rw [kernelRoot₄, neg_eq_zero] at h4
    exact kernelRoot₃_ne_zero K h4

private lemma map_bivarDenom_of_sum_prod (K : Type*) [Field K] {wTop wBot : ℕ}
    (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) :
    PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) (bivarDenom K wTop wBot) =
      PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2 := by
  rw [bivarDenom_of_sum_prod K hsum hprod]
  simp only [map_add, map_sub, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    map_ofNat, laurentX_eq]

/-- Cancelled denominator identity for `G(u)` in `(K⸨X⸩)⟦X⟧`:
`(u - s₁)(u - s₂) G(u) = -u / z`. -/
theorem bivarBotLaurent_mul_good_factors (K : Type*) [Field K] [CharZero K]
    {wTop wBot : ℕ} (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) :
    (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarBotLaurent K wTop wBot =
      -(PowerSeries.C (laurentX K)⁻¹ * PowerSeries.X) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h0_K : (1 - (wTop : K⟦X⟧) * PowerSeries.X) * topWalkSeries K wTop wBot 0 =
      1 + kernelSmallRoot K ^ 2 :=
    one_sub_mul_topWalkSeries_zero hsum hprod
  have h0_L : (1 - (wTop : K⸨X⸩) * laurentX K) * (topWalkSeries K wTop wBot 0 : K⸨X⸩) =
      1 + kernelRoot₃ K ^ 2 := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) h0_K
    rw [kernelRoot₃]
    simp only [map_mul, map_sub, map_add, map_pow, map_one, map_natCast, laurentX_eq] at h
    exact h
  have hbot := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
    (bivarDenom_mul_bivarBotSeries K wTop wBot)
  rw [map_mul, map_bivarDenom_of_sum_prod K hsum hprod] at hbot
  simp only [map_neg, map_mul, map_add, PowerSeries.map_C, PowerSeries.map_X, map_pow,
    map_sub, map_one, map_natCast, laurentX_eq] at hbot
  have hbot' :
      (PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2) *
          bivarBotLaurent K wTop wBot =
        -(PowerSeries.C (laurentX K) * PowerSeries.X *
          (PowerSeries.C (1 - (1 - (wTop : K⸨X⸩) * laurentX K) *
            (topWalkSeries K wTop wBot 0 : K⸨X⸩)) + PowerSeries.X ^ 2)) := by
    simpa [bivarBotLaurent] using hbot
  rw [kernelDenom_factorization_series] at hbot'
  have hrhs : PowerSeries.C (1 - (1 - (wTop : K⸨X⸩) * laurentX K) *
        (topWalkSeries K wTop wBot 0 : K⸨X⸩)) + PowerSeries.X ^ 2 =
      (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) := by
    rw [h0_L, kernelRoot₄]
    have hc : (1 : K⸨X⸩) - (1 + kernelRoot₃ K ^ 2) = -(kernelRoot₃ K ^ 2) := by ring
    rw [hc, map_neg, map_neg, map_pow]
    ring
  rw [hrhs] at hbot'
  have hinv : PowerSeries.C (laurentX K ^ 2) * PowerSeries.C (laurentX K)⁻¹ =
      PowerSeries.C (laurentX K) := by
    rw [← map_mul, pow_two, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  have hfac_z : PowerSeries.C (laurentX K ^ 2) *
      (((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
      ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarBotLaurent K wTop wBot +
        PowerSeries.C (laurentX K)⁻¹ * PowerSeries.X)) = 0 := by
    calc
      PowerSeries.C (laurentX K ^ 2) *
          (((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
            (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
          ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
            (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
            bivarBotLaurent K wTop wBot +
            PowerSeries.C (laurentX K)⁻¹ * PowerSeries.X))
          = (PowerSeries.C (laurentX K ^ 2) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) *
              bivarBotLaurent K wTop wBot) +
            (PowerSeries.C (laurentX K ^ 2) * PowerSeries.C (laurentX K)⁻¹) *
              PowerSeries.X *
              ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
                (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) := by ring
      _ = -(PowerSeries.C (laurentX K) * PowerSeries.X *
              ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
                (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)))) +
            PowerSeries.C (laurentX K) * PowerSeries.X *
              ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
                (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) := by
            rw [hbot', hinv]
      _ = 0 := by ring
  have hfac :
      ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
      ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarBotLaurent K wTop wBot +
        PowerSeries.C (laurentX K)⁻¹ * PowerSeries.X) = 0 :=
    (mul_eq_zero.mp hfac_z).resolve_left (powerSeries_C_ne_zero (pow_ne_zero 2 hz))
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (bad_factors_ne_zero K))

/-- Geometric series representation of `G(u)` in `(K⸨X⸩)⟦X⟧`:
`G(u) = (u / (z s₁^2)) / (1 - u^2 / s₁^2)`. -/
theorem bivarBotLaurent_eq (K : Type*) [Field K] [CharZero K]
    {wTop wBot : ℕ} (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) :
    bivarBotLaurent K wTop wBot =
      PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X *
        evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹) := by
  have hs1 : kernelRoot₁ K ^ 2 ≠ 0 := pow_ne_zero 2 (kernelRoot₁_ne_zero K)
  have hbot := bivarBotLaurent_mul_good_factors K hsum hprod
  rw [sub_kernelRoot₁_mul_sub_kernelRoot₂] at hbot
  have h1 : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
      (PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X *
        evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) =
      -(PowerSeries.C (laurentX K)⁻¹ * PowerSeries.X) := by
    have hgeom := one_sub_C_mul_X_sq_mul_evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)
    have h1' : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
        PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) =
        -(PowerSeries.C (laurentX K)⁻¹) *
          (1 - PowerSeries.C ((kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2) := by
      have hc : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
          PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) =
          PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2 -
            PowerSeries.C (kernelRoot₁ K ^ 2 * (laurentX K * kernelRoot₁ K ^ 2)⁻¹) := by
        rw [map_mul]; ring
      have hc1 : kernelRoot₁ K ^ 2 * (laurentX K * kernelRoot₁ K ^ 2)⁻¹ = (laurentX K)⁻¹ := by
        rw [mul_inv, mul_comm (laurentX K)⁻¹, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]
      have hc2 : (laurentX K)⁻¹ * (kernelRoot₁ K ^ 2)⁻¹ = (laurentX K * kernelRoot₁ K ^ 2)⁻¹ := by
        rw [mul_inv, mul_comm]
      rw [hc, hc1, ← hc2, map_mul]
      ring
    calc
      (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
          (PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X *
            evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹))
          = ((PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
              PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹)) * PowerSeries.X *
              evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹) := by ring
      _ = -(PowerSeries.C (laurentX K)⁻¹) * PowerSeries.X *
            ((1 - PowerSeries.C ((kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2) *
              evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) := by
            rw [h1']; ring
      _ = -(PowerSeries.C (laurentX K)⁻¹ * PowerSeries.X) := by rw [hgeom]; ring
  have hdiff : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
      (bivarBotLaurent K wTop wBot -
        PowerSeries.C ((laurentX K * kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X *
          evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) = 0 := by
    rw [mul_sub, hbot, h1, sub_self]
  have hunit : PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2) ≠ 0 := by
    intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp [hs1] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hunit)

/-- Odd-level generating function formula (`Theorem 1`, odd levels):
`g_{2k+1}(z) = 1 / (z s₁^{2k+2})` in `K⸨X⸩` for `(wTop, wBot) = (1, 2)` or `(2, 1)`. -/
theorem botWalkSeries_odd_laurent (K : Type*) [Field K] [CharZero K]
    {wTop wBot : ℕ} (hsum : wTop + wBot = 3) (hprod : wTop * wBot = 2) (k : ℕ) :
    (botWalkSeries K wTop wBot (2 * k + 1) : K⸨X⸩) =
      1 / (laurentX K * kernelRoot₁ K ^ (2 * k + 2)) := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * k + 1)) (bivarBotLaurent_eq K hsum hprod)
  rw [coeff_bivarBotLaurent, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    coeff_evenPowSeries] at hcoeff
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [hev, ↓reduceIte, hdiv] at hcoeff
  rw [hcoeff, one_div, inv_pow, ← pow_mul, ← mul_inv, mul_assoc (laurentX K), ← pow_add,
    add_comm 2 (2 * k)]

/-- Cancelled denominator identity for `F(u)` when `(wTop, wBot) = (1, 2)`:
`(u - s₁)(u - s₂) F(u) = -(1 + s₁^2) / (1 - z)`. -/
theorem bivarTopLaurent_one_two_mul_good_factors (K : Type*) [Field K] [CharZero K] :
    (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarTopLaurent K 1 2 =
      -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have h1z : 1 - laurentX K ≠ 0 := one_sub_laurentX_ne_zero K
  have hf0_cl := two_mul_one_sub_laurentX_mul_sq_mul_f0 K
  have hs1_cl : (2 : K⸨X⸩) * laurentX K ^ 2 * kernelRoot₁ K ^ 2 =
      1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩) := by
    rw [kernelRoot₁_sq]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hz))
  have hnum_cl :
      (2 : K⸨X⸩) * (1 - laurentX K) *
        (2 * laurentX K - 1 + laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) =
      -(2 * laurentX K ^ 2 * (1 + kernelRoot₁ K ^ 2)) := by
    linear_combination hf0_cl + hs1_cl
  have hnum_eq :
      2 * laurentX K - 1 + laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩) =
        -(laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))) := by
    have hdiv : 2 * laurentX K - 1 + laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩) =
        (-(laurentX K ^ 2 * (1 + kernelRoot₁ K ^ 2))) / (1 - laurentX K) := by
      rw [eq_div_iff h1z]
      exact mul_left_cancel₀ h2 (by linear_combination hnum_cl)
    rw [hdiv, neg_div, mul_div_assoc]
  have htop := congrArg (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K))
    (bivarDenom_mul_bivarTopSeries K 1 2)
  rw [map_mul, map_bivarDenom_of_sum_prod K rfl rfl] at htop
  simp only [map_sub, map_mul, map_add, PowerSeries.map_C, PowerSeries.map_X, map_pow,
    map_one, map_natCast, laurentX_eq] at htop
  have htop' :
      (PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2) *
          bivarTopLaurent K 1 2 =
        PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) *
            (PowerSeries.X ^ 2 + 1) -
          PowerSeries.C (1 - 2 * laurentX K) * PowerSeries.X ^ 2 := by
    have hl : PowerSeries.C (laurentX K ^ 2) + PowerSeries.C (laurentX K ^ 2) * PowerSeries.X ^ 4 -
        PowerSeries.X ^ 2 + PowerSeries.C (3 * laurentX K) * PowerSeries.X ^ 2 =
        PowerSeries.C (laurentX K) ^ 2 + PowerSeries.C (laurentX K) ^ 2 * PowerSeries.X ^ 4 -
          PowerSeries.X ^ 2 + PowerSeries.C 3 * PowerSeries.C (laurentX K) * PowerSeries.X ^ 2 := by
      simp only [map_pow, map_mul, map_ofNat]
    have hr : PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) *
          (PowerSeries.X ^ 2 + 1) -
        PowerSeries.C (1 - 2 * laurentX K) * PowerSeries.X ^ 2 =
        PowerSeries.C (laurentX K) ^ 2 * PowerSeries.C (topWalkSeries K 1 2 0 : K⸨X⸩) *
            (PowerSeries.X ^ 2 + 1) -
          (1 - PowerSeries.C (2 : K⸨X⸩) * PowerSeries.C (laurentX K)) * PowerSeries.X ^ 2 := by
      simp only [map_mul, map_pow, map_sub, map_one]
    have htop2 := htop
    rw [← bivarTopLaurent, Nat.cast_ofNat] at htop2
    have h2' : (2 : K⸨X⸩⟦X⟧) = PowerSeries.C (2 : K⸨X⸩) := (map_ofNat PowerSeries.C 2).symm
    rw [h2'] at htop2
    rw [hl, hr, htop2]
  rw [kernelDenom_factorization_series] at htop'
  have hrhs_L :
      PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) * (PowerSeries.X ^ 2 + 1) -
        PowerSeries.C (1 - 2 * laurentX K) * PowerSeries.X ^ 2 =
      -(PowerSeries.C (laurentX K ^ 2) *
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) *
        ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
          (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)))) := by
    have h34 : (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) =
        PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₃ K ^ 2) := by
      rw [kernelRoot₄, map_neg, map_pow]; ring
    have hcoeff_bot :
        laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) * kernelRoot₃ K ^ 2 =
          laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩) := by
      have hs13 : kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2 = 1 := by
        rw [← mul_pow, kernelRoot₁_mul_kernelRoot₃, one_pow]
      have h0_L : (1 - laurentX K) * (topWalkSeries K 1 2 0 : K⸨X⸩) =
          1 + kernelRoot₃ K ^ 2 := by
        have h := congrArg (HahnSeries.ofPowerSeries ℤ K)
          (one_sub_mul_topWalkSeries_zero (K := K) (wTop := 1) (wBot := 2) rfl rfl)
        rw [kernelRoot₃]
        simp only [map_mul, map_sub, map_add, map_pow, map_one, Nat.cast_one, one_mul,
          laurentX_eq] at h
        exact h
      calc
        laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) * kernelRoot₃ K ^ 2
            = laurentX K ^ 2 * ((kernelRoot₃ K ^ 2 + kernelRoot₁ K ^ 2 * kernelRoot₃ K ^ 2) /
                (1 - laurentX K)) := by ring
        _ = laurentX K ^ 2 * ((1 + kernelRoot₃ K ^ 2) / (1 - laurentX K)) := by
              rw [hs13, add_comm]
        _ = laurentX K ^ 2 * (((1 - laurentX K) * (topWalkSeries K 1 2 0 : K⸨X⸩)) /
                (1 - laurentX K)) := by rw [← h0_L]
        _ = laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩) := by
              rw [mul_div_cancel_left₀ _ h1z]
    have hnum_C :
        PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) -
          PowerSeries.C (1 - 2 * laurentX K) =
        -(PowerSeries.C (laurentX K ^ 2) *
          PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))) := by
      rw [← map_sub, ← map_mul, ← map_neg]
      congr 1
      linear_combination hnum_eq
    rw [h34]
    calc
      PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) * (PowerSeries.X ^ 2 + 1) -
          PowerSeries.C (1 - 2 * laurentX K) * PowerSeries.X ^ 2
          = (PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) -
              PowerSeries.C (1 - 2 * laurentX K)) * PowerSeries.X ^ 2 +
            PowerSeries.C (laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) := by ring
      _ = -(PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))) * PowerSeries.X ^ 2 +
            PowerSeries.C (laurentX K ^ 2 * ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) *
              kernelRoot₃ K ^ 2) := by rw [hnum_C, hcoeff_bot]
      _ = -(PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))) * PowerSeries.X ^ 2 +
            (PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))) *
              PowerSeries.C (kernelRoot₃ K ^ 2) := by simp only [map_mul]
      _ = -(PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) *
              (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₃ K ^ 2))) := by ring
  rw [hrhs_L] at htop'
  have hfac_z : PowerSeries.C (laurentX K ^ 2) *
      (((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
      ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarTopLaurent K 1 2 +
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)))) = 0 := by
    calc
      PowerSeries.C (laurentX K ^ 2) *
          (((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
            (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
          ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
            (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
            bivarTopLaurent K 1 2 +
            PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))))
          = (PowerSeries.C (laurentX K ^ 2) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
              (PowerSeries.X - PowerSeries.C (kernelRoot₄ K)) *
              bivarTopLaurent K 1 2) +
            PowerSeries.C (laurentX K ^ 2) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) *
              ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
                (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) := by ring
      _ = 0 := by rw [htop']; ring
  have hfac :
      ((PowerSeries.X - PowerSeries.C (kernelRoot₃ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₄ K))) *
      ((PowerSeries.X - PowerSeries.C (kernelRoot₁ K)) *
        (PowerSeries.X - PowerSeries.C (kernelRoot₂ K)) *
        bivarTopLaurent K 1 2 +
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K))) = 0 :=
    (mul_eq_zero.mp hfac_z).resolve_left (powerSeries_C_ne_zero (pow_ne_zero 2 hz))
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left (bad_factors_ne_zero K))

/-- Geometric series representation of `F(u)` when `(wTop, wBot) = (1, 2)` in `(K⸨X⸩)⟦X⟧`:
`F(u) = ((1 + s₁^2) / ((1 - z) s₁^2)) / (1 - u^2 / s₁^2)`. -/
theorem bivarTopLaurent_one_two_eq (K : Type*) [Field K] [CharZero K] :
    bivarTopLaurent K 1 2 =
      PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) *
        evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹) := by
  have hs1' : kernelRoot₁ K ≠ 0 := kernelRoot₁_ne_zero K
  have hs1 : kernelRoot₁ K ^ 2 ≠ 0 := pow_ne_zero 2 hs1'
  have htop := bivarTopLaurent_one_two_mul_good_factors K
  rw [sub_kernelRoot₁_mul_sub_kernelRoot₂] at htop
  have h1 : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
      (PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) *
        evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) =
      -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) := by
    have hgeom := one_sub_C_mul_X_sq_mul_evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)
    have h1' : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) =
        -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) *
          (1 - PowerSeries.C ((kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2) := by
      have hc : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
          PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) =
          PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) *
            PowerSeries.X ^ 2 -
          PowerSeries.C (kernelRoot₁ K ^ 2 *
            ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2))) := by
        rw [map_mul]; ring
      have hc1 : kernelRoot₁ K ^ 2 *
          ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) =
          (1 + kernelRoot₁ K ^ 2) / (1 - laurentX K) := by
        calc
          kernelRoot₁ K ^ 2 *
              ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2))
              = ((1 + kernelRoot₁ K ^ 2) * kernelRoot₁ K ^ 2) /
                  ((1 - laurentX K) * kernelRoot₁ K ^ 2) := by ring
          _ = (1 + kernelRoot₁ K ^ 2) / (1 - laurentX K) := mul_div_mul_right _ _ hs1
      have hc2 : ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) * (kernelRoot₁ K ^ 2)⁻¹ =
          (1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
      rw [hc, hc1, ← hc2, map_mul]
      ring
    calc
      (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
          (PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) *
            evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹))
          = ((PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
              PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2))) *
              evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹) := by ring
      _ = -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) *
            ((1 - PowerSeries.C ((kernelRoot₁ K ^ 2)⁻¹) * PowerSeries.X ^ 2) *
              evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) := by rw [h1', mul_assoc]
      _ = -PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / (1 - laurentX K)) := by rw [hgeom, mul_one]
  have hdiff : (PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2)) *
      (bivarTopLaurent K 1 2 -
        PowerSeries.C ((1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ 2)) *
          evenPowSeries (K⸨X⸩) ((kernelRoot₁ K ^ 2)⁻¹)) = 0 := by
    rw [mul_sub, htop, h1, sub_self]
  have hunit : PowerSeries.X ^ 2 - PowerSeries.C (kernelRoot₁ K ^ 2) ≠ 0 := by
    intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp [hs1] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hunit)

/-- Even-level generating function formula (`Theorem 1`, even levels):
`f_{2k}(z) = (1 + s₁^2) / ((1 - z) s₁^{2k+2})` in `K⸨X⸩`. -/
theorem topWalkSeries_one_two_even_laurent (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    (topWalkSeries K 1 2 (2 * k) : K⸨X⸩) =
      (1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ (2 * k + 2)) := by
  have hcoeff := congrArg (PowerSeries.coeff (2 * k)) (bivarTopLaurent_one_two_eq K)
  rw [coeff_bivarTopLaurent, PowerSeries.coeff_C_mul, coeff_evenPowSeries] at hcoeff
  have hev : Even (2 * k) := ⟨k, by ring⟩
  have hdiv : (2 * k) / 2 = k := by omega
  simp only [hev, ↓reduceIte, hdiv] at hcoeff
  rw [hcoeff, inv_pow, ← pow_mul, ← div_eq_mul_inv, div_div, mul_assoc (1 - laurentX K),
    ← pow_add, add_comm 2 (2 * k)]

/-- Closed-form generating function for open Motzkin paths in terms of `W`:
`F(1) + G(1) = (-1 + 4z - z^2 - 2z^3 + (1 + z) W) / (2 z (1 - z)(1 - 3z - 2z^2))`. -/
theorem openWalkSeries_one_two_laurent_eq_radical (K : Type*) [Field K] [CharZero K] :
    (openWalkSeries K 1 2 : K⸨X⸩) =
      (-1 + 4 * laurentX K - laurentX K ^ 2 - 2 * laurentX K ^ 3 +
        (1 + laurentX K) * (kernelRadical K : K⸨X⸩)) /
        (2 * laurentX K * (1 - laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2)) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have h1z : 1 - laurentX K ≠ 0 := one_sub_laurentX_ne_zero K
  have hquad : 1 - 3 * laurentX K - 2 * laurentX K ^ 2 ≠ 0 :=
    one_sub_three_sub_two_laurentX_ne_zero K
  have hfeq_K := openWalkSeries_functional_eq K 1 2
  have hfeq_L : (1 - 3 * laurentX K - 2 * laurentX K ^ 2) * (openWalkSeries K 1 2 : K⸨X⸩) =
      1 - laurentX K * (1 + laurentX K) * (topWalkSeries K 1 2 0 : K⸨X⸩) := by
    have h := congrArg (HahnSeries.ofPowerSeries ℤ K) hfeq_K
    simp only [map_mul, map_add, map_sub, map_one, map_natCast, map_ofNat, map_pow,
      laurentX_eq] at h
    have hl : (1 - ((1 + 2 : ℕ) : K⸨X⸩) * laurentX K +
        (((1 * 2 : ℕ) : K⸨X⸩) - 4) * laurentX K ^ 2) =
        1 - 3 * laurentX K - 2 * laurentX K ^ 2 := by
      push_cast; ring
    have hr : 1 + ((2 : K⸨X⸩) - ((2 : ℕ) : K⸨X⸩)) * laurentX K -
        laurentX K * (1 + (2 - ((1 : ℕ) : K⸨X⸩)) * laurentX K) *
          (topWalkSeries K 1 2 0 : K⸨X⸩) =
        1 - laurentX K * (1 + laurentX K) * (topWalkSeries K 1 2 0 : K⸨X⸩) := by
      push_cast; ring
    rwa [hl, hr] at h
  have hf0_cl := two_mul_one_sub_laurentX_mul_sq_mul_f0 K
  have hdenom : 2 * laurentX K * (1 - laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hz) h1z) hquad
  rw [eq_div_iff hdenom]
  have hcl : laurentX K *
      ((openWalkSeries K 1 2 : K⸨X⸩) *
        (2 * laurentX K * (1 - laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2))) =
      laurentX K *
        (-1 + 4 * laurentX K - laurentX K ^ 2 - 2 * laurentX K ^ 3 +
          (1 + laurentX K) * (kernelRadical K : K⸨X⸩)) := by
    calc
      laurentX K *
          ((openWalkSeries K 1 2 : K⸨X⸩) *
            (2 * laurentX K * (1 - laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2)))
          = 2 * (1 - laurentX K) * laurentX K ^ 2 *
              ((1 - 3 * laurentX K - 2 * laurentX K ^ 2) * (openWalkSeries K 1 2 : K⸨X⸩)) := by
            ring
      _ = 2 * (1 - laurentX K) * laurentX K ^ 2 *
            (1 - laurentX K * (1 + laurentX K) * (topWalkSeries K 1 2 0 : K⸨X⸩)) := by
            rw [hfeq_L]
      _ = 2 * (1 - laurentX K) * laurentX K ^ 2 -
            laurentX K * (1 + laurentX K) *
              (2 * (1 - laurentX K) * laurentX K ^ 2 * (topWalkSeries K 1 2 0 : K⸨X⸩)) := by
            ring
      _ = 2 * (1 - laurentX K) * laurentX K ^ 2 -
            laurentX K * (1 + laurentX K) *
              (1 - 3 * laurentX K + 2 * laurentX K ^ 2 - (kernelRadical K : K⸨X⸩)) := by
            rw [hf0_cl]
      _ = laurentX K *
            (-1 + 4 * laurentX K - laurentX K ^ 2 - 2 * laurentX K ^ 3 +
              (1 + laurentX K) * (kernelRadical K : K⸨X⸩)) := by
            ring
  exact mul_left_cancel₀ hz hcl

/-- Closed-form generating function for open Motzkin paths in terms of `s₁^2` (`Theorem 1`):
`F(1) + G(1) = (1 + z s₁^2) / (z (1 - z) (s₁^2 - 1))` in `K⸨X⸩`. -/
theorem openWalkSeries_one_two_laurent_eq_s1 (K : Type*) [Field K] [CharZero K] :
    (openWalkSeries K 1 2 : K⸨X⸩) =
      (1 + laurentX K * kernelRoot₁ K ^ 2) /
        (laurentX K * (1 - laurentX K) * (kernelRoot₁ K ^ 2 - 1)) := by
  have hz : laurentX K ≠ 0 := laurentX_ne_zero K
  have h2 : (2 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 2 (by decide)
  have h4 : (4 : K⸨X⸩) ≠ 0 := natCast_laurent_ne_zero K 4 (by decide)
  have h1z : 1 - laurentX K ≠ 0 := one_sub_laurentX_ne_zero K
  have hquad : 1 - 3 * laurentX K - 2 * laurentX K ^ 2 ≠ 0 :=
    one_sub_three_sub_two_laurentX_ne_zero K
  have hs1_cl : (2 : K⸨X⸩) * laurentX K ^ 2 * kernelRoot₁ K ^ 2 =
      1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩) := by
    rw [kernelRoot₁_sq]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hz))
  have hs1_ne_one : kernelRoot₁ K ^ 2 - 1 ≠ 0 := by
    intro h
    have h1 : kernelRoot₁ K ^ 2 = 1 := sub_eq_zero.mp h
    rw [h1, mul_one] at hs1_cl
    have hW : (kernelRadical K : K⸨X⸩) = 2 * laurentX K ^ 2 + 3 * laurentX K - 1 := by
      calc
        (kernelRadical K : K⸨X⸩)
            = (1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩)) - (1 - 3 * laurentX K) := by ring
        _ = 2 * laurentX K ^ 2 - (1 - 3 * laurentX K) := by rw [← hs1_cl]
        _ = 2 * laurentX K ^ 2 + 3 * laurentX K - 1 := by ring
    have hW2 := laurent_kernelRadical_sq K
    rw [hW] at hW2
    have hdiff : 4 * laurentX K ^ 2 * (1 - 3 * laurentX K - 2 * laurentX K ^ 2) = 0 := by
      linear_combination -hW2
    exact (mul_eq_zero.mp hdiff).elim (mul_ne_zero h4 (pow_ne_zero 2 hz)) hquad
  rw [openWalkSeries_one_two_laurent_eq_radical]
  have hdenom₁ :
      2 * laurentX K * (1 - laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hz) h1z) hquad
  have hdenom₂ : laurentX K * (1 - laurentX K) * (kernelRoot₁ K ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hz h1z) hs1_ne_one
  rw [div_eq_div_iff hdenom₁ hdenom₂]
  have hW2 := laurent_kernelRadical_sq K
  have hcl : (2 : K⸨X⸩) * laurentX K ^ 2 *
      ((-1 + 4 * laurentX K - laurentX K ^ 2 - 2 * laurentX K ^ 3 +
          (1 + laurentX K) * (kernelRadical K : K⸨X⸩)) *
        (laurentX K * (1 - laurentX K) * (kernelRoot₁ K ^ 2 - 1))) =
      (2 : K⸨X⸩) * laurentX K ^ 2 *
        ((1 + laurentX K * kernelRoot₁ K ^ 2) *
          (2 * laurentX K * (1 - laurentX K) * (1 - 3 * laurentX K - 2 * laurentX K ^ 2))) := by
    linear_combination
      (laurentX K * (1 - laurentX K) * (-1 + 4 * laurentX K - laurentX K ^ 2 -
        2 * laurentX K ^ 3 + (1 + laurentX K) * (kernelRadical K : K⸨X⸩) -
        2 * laurentX K * (1 - 3 * laurentX K - 2 * laurentX K ^ 2))) * hs1_cl +
      (laurentX K * (1 - laurentX K) * (1 + laurentX K)) * hW2
  exact mul_left_cancel₀ (mul_ne_zero h2 (pow_ne_zero 2 hz)) hcl

/-- Combined Theorem 1 (`arXiv:2605.10113`, Section 1): closed-form generating functions for
odd-variant Motzkin paths ending at level `2k`, ending at level `2k + 1`, and open paths. -/
theorem main_theorem_oddVariant (K : Type*) [Field K] [CharZero K] :
    (kernelRoot₁ K ^ 2 =
        (1 - 3 * laurentX K + (kernelRadical K : K⸨X⸩)) / (2 * laurentX K ^ 2)) ∧
    (∀ k : ℕ, (topWalkSeries K 1 2 (2 * k) : K⸨X⸩) =
        (1 + kernelRoot₁ K ^ 2) / ((1 - laurentX K) * kernelRoot₁ K ^ (2 * k + 2))) ∧
    (∀ k : ℕ, (botWalkSeries K 1 2 (2 * k + 1) : K⸨X⸩) =
        1 / (laurentX K * kernelRoot₁ K ^ (2 * k + 2))) ∧
    ((openWalkSeries K 1 2 : K⸨X⸩) =
        (1 + laurentX K * kernelRoot₁ K ^ 2) /
          (laurentX K * (1 - laurentX K) * (kernelRoot₁ K ^ 2 - 1))) :=
  ⟨kernelRoot₁_sq K, topWalkSeries_one_two_even_laurent K,
    botWalkSeries_odd_laurent K rfl rfl, openWalkSeries_one_two_laurent_eq_s1 K⟩

end Papers.arxiv_2605_10113
